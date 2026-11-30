#!/usr/bin/env python3
"""Rank problems by how close they are to closing, from `reductions/` and `proofs/`.

Everything this reads is already in the repository: a reduction `reductions/<X>.R<n>.lean` declares
two to four hypotheses `H1 … Hk` (as `def Hk : Prop := …`), each of which is a step `<X>.R<n>.H<k>`;
`proofs/<id>.lean` proves the problem or step `<id>`; and a step may be reduced again by
`reductions/<id>.R<m>.lean`. So the two directory listings plus the hypotheses each reduction file
declares are a complete reduction tree, and "how far is this problem from closing" is how many leaves of
that tree nobody has proved yet.

Usage (anywhere, from the repository root or a fresh archive of upstream main):

    python3 -I tools/closure.py                      # the problems nearest to closing, first
    python3 -I tools/closure.py --limit 40            # more rows
    python3 -I tools/closure.py --src /tmp/main      # a checkout or extracted archive to read
    python3 -I tools/closure.py --root Erdos1052      # one problem's tree, leaf by leaf
    python3 -I tools/closure.py --json rank.json      # machine-readable, for the site or a batch

Two numbers, not one, because a distance alone lies: the row shows how many leaves are missing and how
long the shortest of them is, and the ranking sorts by the leaves first and then by that length. A
problem with one leaf left is one file from a result nobody has, but that file can be a six-hypothesis
volume estimate from a paper (`Erdos352.erdos_352.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1`, which sorts low)
or a fourteen-character statement (`oeis-a001438.R1.H2`, `¬ HasMOLS 10 3`, which sorts high). The
length is not difficulty: the short leaf at the top of this ranking is the smallest open case of Euler's
36 officers problem. It only says which leaves to read first.

Two more warnings. It trusts the file names: a hypothesis that no proof and no reduction mentions is
counted as missing, which is right, but a reduction file that declares no `Hk` in the shape above (an
older or hand-written split) is counted as a single missing leaf of unknown length. And a step can be
false: `Erdos366.erdos_366.variants.weaker.R1.H1` has no witness below 10^15, so a low row is a target
to check, not a promise (see FINDINGS.md).
"""
import argparse
import json
import os
import re
import sys

HYP = re.compile(r"^(?:def|lemma)\s+(H[1-4])\s*:\s*Prop\s*:=(.*?)"
                 r"(?=^(?:def|lemma|theorem|end|namespace|open|section|variable)\b|\Z)",
                 re.M | re.S)
RED = re.compile(r"\.R\d+$")
UNKNOWN = 10 ** 9            # the length of a leaf whose statement could not be read


def listing(directory, suffix=".lean"):
    try:
        return {name[:-len(suffix)] for name in os.listdir(directory) if name.endswith(suffix)}
    except FileNotFoundError:
        sys.exit(f"no {directory}/ here: run from the repository root, or pass --src")


def hypotheses(src, reductions):
    """For every reduction id, its hypotheses as (name, length of the statement in characters)."""
    out = {}
    for rid in reductions:
        try:
            with open(os.path.join(src, "reductions", rid + ".lean"), encoding="utf-8") as f:
                out[rid] = [(name, UNKNOWN if body.strip().startswith(("hole", "sorry"))
                             else len(re.sub(r"\s+", " ", body).strip()))
                            for name, body in HYP.findall(f.read())]
        except OSError:
            out[rid] = []
    return out


def rank(src, limit, json_out, root_id):
    reductions = listing(os.path.join(src, "reductions"))
    proofs = listing(os.path.join(src, "proofs"))
    hyps = hypotheses(src, reductions)

    # A step's parent reduction: `X.R1.H2.R3` was sent to split `X.R1.H2`.
    children = {}
    for rid in reductions:
        children.setdefault(RED.sub("", rid), []).append(rid)

    memo = {}

    def walk(node):
        """(leaves missing, tree nodes below, shortest missing leaf, its name) for `node`."""
        if node in memo:
            return memo[node]
        memo[node] = (0, 1, UNKNOWN, "")           # guards a malformed cycle, which cannot exist
        if node in proofs:
            result = (0, 1, UNKNOWN, "")
        elif node in reductions:                   # a split: every hypothesis is needed
            seen = hyps.get(node) or []
            missing = nodes = 0
            shortest, which = UNKNOWN, ""
            for name, length in seen:
                leaf, size, cols, leaf_name = walk(f"{node}.{name}")
                missing += leaf
                nodes += size
                cols = length if cols == UNKNOWN else cols   # read from this file, not the child
                if leaf and cols < shortest:
                    shortest, which = cols, leaf_name or f"{node}.{name}"
            result = ((1, 0, UNKNOWN, f"{node}.H?") if not seen
                      else (missing, nodes + 1, shortest, which))
        elif node in children:                     # several splits of one node: take the cheapest
            result = min((walk(c) for c in children[node]),
                         key=lambda r: (r[0], r[2], r[1]))
        else:                                      # an open step, of a length read by its parent
            result = (1, 1, UNKNOWN, node)
        memo[node] = result
        return result

    def length_of(node):
        """The statement length of an open step, from the reduction file that declares it."""
        for name, length in hyps.get(RED.sub("", node)) or []:
            if node.endswith("." + name):
                return length
        return UNKNOWN

    roots = sorted({rid.split(".R")[0] for rid in reductions})
    rows = []
    for root in roots:
        missing, nodes, shortest, leaf = walk(root)
        if missing == 0:
            continue
        if shortest == UNKNOWN and leaf:
            shortest = length_of(leaf)
        rows.append({"root": root, "missing": missing, "nodes": nodes,
                     "leaf": leaf, "leaf_len": shortest})
    rows.sort(key=lambda r: (r["missing"], r["leaf_len"], -r["nodes"], r["root"]))

    if root_id:
        inside = [n for n in memo if n == root_id or n.startswith(root_id + ".")]
        print(f"{root_id}: {len(inside)} nodes walked")
        for name in sorted(inside):
            leaf, size, cols, which = memo[name]
            state = ("proved" if name in proofs
                     else "split" if name in reductions or name in children
                     else "MISSING")
            extra = f"  leaf len {cols}" if cols != UNKNOWN else ""
            print(f"  {leaf:4d} left  {size:5d} nodes  {name}  [{state}]{extra}")
        return 0

    if json_out:
        json.dump({"roots": rows}, open(json_out, "w"), indent=1)
        print(f"{len(rows)} problems with at least one step missing → {json_out}")
        return 0

    print(f"{len(rows)} problems have a step nobody has proved; "
          f"{sum(r['missing'] for r in rows)} leaves in all.\n")
    for row in rows[:limit]:
        leaf_len = row["leaf_len"] if row["leaf_len"] != UNKNOWN else "?"
        print(f"{row['missing']:4d} left  len {leaf_len:>5}  {row['nodes']:5d} nodes  {row['root']}")
        if row["leaf"]:
            print(f"                 leaf  {row['leaf']}")
    return 0


def main(argv):
    p = argparse.ArgumentParser(add_help=True)
    p.add_argument("--src", default=os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
    p.add_argument("--limit", type=int, default=25)
    p.add_argument("--json", default=None)
    p.add_argument("--root", default=None)
    a = p.parse_args(argv[1:])
    return rank(a.src, a.limit, a.json, a.root)


if __name__ == "__main__":
    sys.exit(main(sys.argv))
