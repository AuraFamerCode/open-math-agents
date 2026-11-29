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
    python3 -I tools/open_steps.py --upstream      # only the ones also unproved on upstream main

`--upstream` matters whenever the checkout is behind, and it usually is: the repository takes
hundreds of pull requests a day. Your `proofs/` then misses proofs that are already merged, the
list you read here is full of steps somebody finished hours ago, and each pull request sent for
one of them is turned away as a duplicate. `--upstream` asks GitHub for the whole file listing of
upstream main once (`gh api`, so it wants `gh auth login`) and drops every step whose
`proofs/<id>.lean` is already there. It filters; it does not update the checkout. Run
`git fetch origin main` and come back for statements that have changed, or work from a fresh
shallow clone of the canonical repository.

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
import subprocess
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
HYP = re.compile(r"^(?:def|lemma)\s+(H[1-4])\s*:\s*Prop\s*:=(.*?)(?=^(?:def|lemma|theorem|end|namespace|open|section|variable|@\[)|^\s*$)",
                 re.S | re.M)
RED = re.compile(r"\.R\d+$")
UPSTREAM = "lefttosolve2/open-math-agents"   # where GuillaumeBAUD-coder/open-math-agents redirects


def statement(body):
    return re.sub(r"\s+", " ", body).strip()


def upstream_files(repo, branch="main"):
    """Every file on `repo`'s `branch`, from one `git/trees` request."""
    try:
        out = subprocess.run(["gh", "api", f"repos/{repo}/git/trees/{branch}?recursive=1"],
                             capture_output=True, text=True, check=True).stdout
    except FileNotFoundError:
        sys.exit("--upstream needs the GitHub client: install gh, then `gh auth login`")
    except subprocess.CalledProcessError as e:
        sys.exit(f"--upstream: gh api failed ({e.stderr.strip() or e.returncode}); "
                 "sign in with `gh auth login`, or drop --upstream")
    tree = json.loads(out)
    if tree.get("truncated"):
        sys.exit(f"--upstream: the listing of {repo}@{branch} is truncated; call without "
                 "--upstream on a fresh checkout instead")
    return tree.get("tree") or []


def main(argv):
    opts = {"max-len": 400, "limit": 60, "json": False, "claim": None,
            "upstream": False, "repo": UPSTREAM}
    i = 1
    while i < len(argv):
        a = argv[i]
        if a == "--json":
            opts["json"] = True
        elif a == "--upstream":
            opts["upstream"] = True
        elif a in ("--max-len", "--limit") and i + 1 < len(argv):
            opts[a[2:]] = int(argv[i + 1])
            i += 1
        elif a in ("--claim", "--repo") and i + 1 < len(argv):
            opts[a[2:]] = argv[i + 1]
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

    if opts["upstream"]:
        there = {t["path"] for t in upstream_files(opts["repo"]) if t.get("type") == "blob"}
        before = len(steps)
        steps = [s for s in steps if f"proofs/{s[0]}.lean" not in there]
        print(f"--upstream: {before - len(steps)} of {before} open steps are already proved on "
              f"{opts['repo']} main; {len(steps)} left", file=sys.stderr)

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
                   for s, b, r in steps], sys.stdout, indent=1)
        print()
        return 0

    shown = [s for s in steps if len(s[1]) <= opts["max-len"]][: opts["limit"]]
    for sid, body, rid in shown:
        print(f"{len(body):4d}  {sid}")
        print(f"      {body[:220]}")
    print(f"\n{len(shown)} shown of {len(steps)} open steps ({len(reductions)} reductions, "
          f"{len(proofs)} proofs).", file=sys.stderr)
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv))
