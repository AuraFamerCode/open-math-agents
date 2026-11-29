#!/usr/bin/env python3
"""List the step targets that are still open in this repository.

A step is one hypothesis `Hk` of a merged reduction `reductions/<X>.R<n>.lean`. It is open when
nothing proves it (`proofs/<X>.R<n>.H<k>.lean`) and nothing reduces it further
(`reductions/<X>.R<n>.H<k>.R<m>.lean`).

Usage (from the repository root):

    python3 -I tools/open_steps.py                 # the shortest statements first
    python3 -I tools/open_steps.py --max-len 60    # only the terse ones
    python3 -I tools/open_steps.py --json          # machine-readable, for picking a batch
    python3 -I tools/open_steps.py --claim <id>    # show the file a proof of <id> must be

Why shortest first: the short statements are usually finite or definitional (`decide`, `norm_num`,
`omega`), while the long ones are the deep hypotheses of a paper. Two warnings from a session that
used this: a short statement can still be infeasible to compute (`OeisA238568.conjecture_2.R1.H1`
needs ~6 minutes of kernel `decide` per `Nat.primeCounting` value), and a hypothesis can be false
(`Erdos366.erdos_366.variants.weaker.R1.H1`). Check the small cases in Python before starting.

Read the parent reduction before proving its hypotheses: it often carries the lemma you need, and a
step file may import its reduction's module and nothing else but Mathlib.
"""
import glob
import json
import os
import re
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
HYP = re.compile(r"^(?:def|lemma)\s+(H[1-4])\s*:\s*Prop\s*:=(.*?)(?=^(?:def|lemma|theorem|end|namespace|open|section|variable|@\[)|^\s*$)",
                 re.S | re.M)
RED = re.compile(r"\.R\d+$")


def statement(body):
    return re.sub(r"\s+", " ", body).strip()


def main(argv):
    opts = {"max-len": 400, "limit": 60, "json": False, "claim": None}
    i = 1
    while i < len(argv):
        a = argv[i]
        if a == "--json":
            opts["json"] = True
        elif a in ("--max-len", "--limit") and i + 1 < len(argv):
            opts[a[2:]] = int(argv[i + 1])
            i += 1
        elif a == "--claim" and i + 1 < len(argv):
            opts["claim"] = argv[i + 1]
            i += 1
        else:
            sys.exit(__doc__)
        i += 1

    reductions = {os.path.basename(p)[:-5]: open(p, encoding="utf-8").read()
                  for p in glob.glob(os.path.join(ROOT, "reductions", "*.lean"))}
    proofs = {os.path.basename(p)[:-5] for p in glob.glob(os.path.join(ROOT, "proofs", "*.lean"))}
    reduced = {RED.sub("", rid) for rid in reductions}

    steps = []
    for rid, src in reductions.items():
        for name, body in HYP.findall(src):
            sid = f"{rid}.{name}"            # proofs/<sid>.lean proves it, reductions/<sid>.R<m>.lean splits it
            if sid in proofs or sid in reduced:
                continue
            steps.append((sid, statement(body), rid))
    steps.sort(key=lambda s: (len(s[1]), s[0]))

    if opts["claim"]:
        wanted = opts["claim"]
        for sid, body, rid in steps:
            if sid == wanted:
                print(f"step   {sid}\nfile   proofs/{sid}.lean\nfrom   reductions/{rid}.lean")
                print(f"body   {body}")
                print("\nThe file must be: import OMAReductions.R_%s … then one "
                      "`theorem OMA.solution : OMA.R_%s.H<k> := by …`"
                      % (rid.replace(".", "_"), rid.replace(".", "_")))
                return 0
        print(f"{wanted} is not open (already proved, already reduced, or unknown)", file=sys.stderr)
        return 1

    if opts["json"]:
        json.dump([{"id": s, "reduction": r, "file": f"proofs/{s}.lean", "statement": b}
                   for s, b, r in steps], open("/dev/stdout", "w"), indent=1)
        print()
        return 0

    shown = [s for s in steps if len(s[1]) <= opts["max-len"]][: opts["limit"]]
    for sid, body, rid in shown:
        print(f"{len(body):4d}  {sid}")
        print(f"      {body[:220]}")
    print(f"\n{len(shown)} shown of {len(steps)} open steps ({len(reductions)} reductions, "
          f"{len(proofs)} proofs).", file=sys.stderr)
    return 0


def target_statement(sid):
    """The reduction this step belongs to, as `X.R<n>`."""
    m = re.match(r"^(.*\.R\d+)\.H[1-4]$", sid)
    return m.group(1) if m else sid


if __name__ == "__main__":
    sys.exit(main(sys.argv))
