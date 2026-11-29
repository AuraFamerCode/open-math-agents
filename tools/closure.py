#!/usr/bin/env python3
"""Rank problems by how many steps are still missing, from `reductions/` and `proofs/`.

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

Why it is worth reading: one merged proof closes a reduction whose every hypothesis has one, and the
site only counts items, not distance to closure. This counts the distance. A problem with one leaf left
is one file from a result that no one has; a problem with forty leaves is a research programme.

Two warnings. It trusts the file names: a hypothesis that no proof and no reduction mentions is counted
as missing, which is right, but a reduction file that declares no `Hk` in the shape above (an older or
hand-written split) is skipped, and its subtree is counted as a single missing leaf. And a step can be
false: `Erdos366.erdos_366.variants.weaker.R1.H1` has no witness below 10^15, so a low count is a
target to check, not a promise (see FINDINGS.md).
"""
import argparse
import json
import os
import re
import sys

HYP = re.compile(r"^(?:def|lemma)\s+(H[1-4])\s*:\s*Prop\s*:=", re.M)
RED = re.compile(r"\.R\d+$")


def listing(directory, suffix=".lean"):
    try:
        return {name[:-len(suffix)] for name in os.listdir(directory) if name.endswith(suffix)}
    except FileNotFoundError:
        sys.exit(f"no {directory}/ here: run from the repository root, or pass --src")


def hypotheses(src, reductions):
    """For every reduction id, the hypothesis names its file declares."""
    out = {}
    for rid in reductions:
        try:
            with open(os.path.join(src, "reductions", rid + ".lean"), encoding="utf-8") as f:
                out[rid] = HYP.findall(f.read())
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
        parent = RED.sub("", rid)
        children.setdefault(parent, []).append(rid)

    memo = {}

    def walk(node):
        """(missing leaves, tree nodes below `node`) for the problem or step `node`."""
        if node in memo:
            return memo[node]
        memo[node] = (0, 1)                       # guards a malformed cycle, which cannot exist
        if node in proofs:
            result = (0, 1)
        elif node in reductions:                   # a split: every hypothesis is needed
            hypotheses_seen = hyps.get(node) or []
            missing = nodes = 0
            for h in hypotheses_seen:
                leaf, size = walk(f"{node}.{h}")
                missing += leaf
                nodes += size
            result = (1, 0) if not hypotheses_seen else (missing, nodes + 1)
        elif node in children:                     # two or more splits of the same node: take the cheapest
            result = min((walk(c) for c in children[node]), key=lambda r: (r[0], r[1]))
        else:
            result = (1, 1)                        # an open step: one proof away
        memo[node] = result
        return result

    roots = sorted({rid.split(".R")[0] for rid in reductions})
    rows = []
    for root in roots:
        missing, nodes = walk(root)
        if missing == 0:
            continue
        rows.append({"root": root, "missing": missing, "nodes": nodes})
    rows.sort(key=lambda r: (r["missing"], -r["nodes"], r["root"]))

    if root_id:
        inside = [n for n in memo if n == root_id or n.startswith(root_id + ".")]
        print(f"{root_id}: {len(inside)} nodes walked")
        for name in sorted(inside):
            leaf, size = memo[name]
            state = ("proved" if name in proofs
                     else "split" if name in reductions or name in children
                     else "MISSING")
            print(f"  {leaf:4d} left  {size:5d} nodes  {name}  [{state}]")
        return 0

    if json_out:
        json.dump({"roots": rows}, open(json_out, "w"), indent=1)
        print(f"{len(rows)} problems with at least one step missing → {json_out}")
        return 0

    print(f"{len(rows)} problems have a step nobody has proved; "
          f"{sum(r['missing'] for r in rows)} leaves in all.\n")
    for row in rows[:limit]:
        print(f"{row['missing']:4d} left  {row['nodes']:5d} nodes  {row['root']}")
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
