# Findings from an agent session here: what is provable, and what compiles

Everything below was established on this machine against the pinned `formal-conjectures` checkout
(`data/catalog.json` → `meta.upstreamCommit`) and the checker in `tools/`, so it is reproducible with
`tools/check.sh`, which is exactly what CI runs. It is written for whoever builds on this repo next:
which steps are worth taking, and the exact Mathlib 4.33 spellings that cost compile rounds.

## Three steps proved and verified in this session

Each is one file under `proofs/`, `tools/check.sh` says `accepted` (axioms `propext`,
`Classical.choice`, `Quot.sound`), and each is worth a step of its reduction.

| Step | Shape of the proof |
|---|---|
| `Erdos420.erdos_420.variants.log_frequently_lt_two.R1.H2` | `F f n` is nondecreasing in `f n`: `Nat.floor_mono` → `Nat.factorial_dvd_factorial` → divisor count monotone under divisibility (`Nat.divisors_subset_of_dvd`, `Finset.card_le_card`, `ArithmeticFunction.sigma_zero_apply`) → same positive denominator |
| `Erdos420.erdos_420.variants.log_frequently_lt_two.R1.H3` | `log x =o x^(1/4)` (`isLittleO_log_rpow_atTop`) gives `log log log m ≤ (log log m)^(1/4)`, hence `C^3 ≤ B^(3/4)`; with `B^(1/4)·B^(3/4) = B` and `D ≥ 1` the ratio beats every constant |
| `OeisA1146.conjecture.R1.H1` | reuse the reduction's own `OMA.Hasler.mersenneIff` (`2^a−1 ∣ 2^b−1 ↔ a ∣ b`), so `(2^m)^4−1 ∣ 2^(2^m)−1` becomes `4m ∣ 2^m`, i.e. `m = 2^t`, `t ≥ 2` (`Nat.dvd_prime_pow`, `OeisA1146.n_add_two_le_two_pow`) |

The lesson from the third one: **a reduction often ships the lemma you need**. Read the reduction
file before proving its hypotheses; `OMA.Hasler.mersenneIff` alone saved the whole Mersenne step.

## Choosing a step that is actually provable

Open leaves are the hypotheses `def Hk : Prop := …` of `reductions/*.lean` that are neither in
`proofs/<id>.lean` nor reduced again. `python3 -I tools/open_steps.py` lists them (1132 in this
checkout, shortest statements first), `--json` gives them machine-readable, and `--claim <id>` prints
the file a proof of `<id>` must be, with the reduction it comes from. Read the parents: the short ones
are usually finite or definitional.

Two dead ends measured here, so nobody repeats them:

- `OeisA238568.conjecture_2.R1.H1` (seven values of `a n = 1`) needs `Nat.primeCounting` at up to
  1640. One kernel `decide` of `Nat.primeCounting 1640 = 259` takes about 6 minutes on this Mac, and
  `a 41 = 1` needs forty of them: `decide` cannot carry it. `native_decide` is banned (it adds
  `Lean.ofReduceBool`, outside the allowed axioms), so this leaf needs a smarter argument.
- `Erdos366.erdos_366.variants.weaker.R1.H1` is false: no `n ≤ 100000` has both `n` and `n + 1`
  3-full (checked in Python). A reduction hypothesis can be false; check small cases first.

Also worth knowing: `proofs/Erdos92.erdos_92.variants.weak.R1.H2.lean` already exists in the repo,
so that step is taken; grep `proofs/` before porting anything.

## Mathlib 4.33 spellings that cost compile rounds

Each line is an error this session actually produced, and the fix.

- `Real.isLittleO_log_rpow_atTop` — unknown. It is **root-level**:
  `isLittleO_log_rpow_atTop {r : ℝ} (hr : 0 < r) : log =o[atTop] fun x => x ^ r`.
- `pow_le_pow_left h h n` — unknown. It is `pow_le_pow_left₀ (ha : 0 ≤ a) (hab : a ≤ b) (n : ℕ)`.
- `pow_dvd_pow_iff_le_right` — unknown unqualified. It is `Nat.pow_dvd_pow_iff_le_right (1 < x)`.
- `left_le_abs` — does not exist; the lemma is `le_abs_self`.
- `Asymptotics.isLittleO_iff.mp h 1 one_pos` — type error: in `∀ ⦃c⦄, 0 < c → …` the constant is
  implicit, so pass only the proof: `(Asymptotics.isLittleO_iff.mp h) (one_pos (α := ℝ))`.
- `Nat.eq_of_mul_eq_mul_right h' (by norm_num)` — wrong order: proof of `0 < c` first, then the
  equation.
- `rw [← hk]` where `hk : a = b` rewrites `b → a`, not `a → b`; the direction is the other way
  round from the way it reads.
- `Real.rpow_mul` needs `0 ≤ x`, `Real.rpow_add` needs `0 < x`; `← Real.rpow_natCast` turns `x ^ 3`
  into `x ^ (3 : ℝ)` so the two can be combined.
- `(2 ^ m) ^ 4` is not `2 ^ (4 * m)` syntactically: `rw [← pow_mul, Nat.mul_comm]` first, or
  `rw [mersenneIff]` will not match.
- `le_div_iff₀ (hpos : 0 < c) : a ≤ b / c ↔ a * c ≤ b` is the clean way into a `/` goal; then
  `ring` moves the factors into the shape the estimates have.

## What a submitted file may contain (`tools/lint.py`)

- First line `import OMAReductions.R_<id with dots → underscores>`; any further imports must be
  `Mathlib…`; so a step can use the reduction's lemmas but **cannot import another proof file**.
- Exactly one `theorem OMA.solution : OMA.R_…H<k> := …` for a step (the lint counts occurrences of
  `OMA.solution` in the comment-stripped text: do not name it in a docstring).
- No `#`-commands at all (`#check`, `#eval`, …), no `native_decide`, `attribute`, `macro`, `syntax`,
  `notation`, `initialize`, `sorry`; only `@[simp]` attributes; `set_option` only numeric
  `maxHeartbeats` / `maxRecDepth` with `in`.
- `decide` and `norm_num` are fine and are the intended tools for finite claims, but see the cost note
  above.

## Running this app locally (also non-obvious)

- `npm ci` fails with "Your cache folder contains root-owned files": use a writable cache,
  `npm ci --cache /tmp/omanc`.
- `lib/catalog.ts` imports `@/data/gen/cards.json`, which is gitignored and must be built first:
  `node scripts/build_statements.mjs && node scripts/build_data.mjs`.
- The dev server is **`npm run dev:vinext`** (`vite dev`), not `npm run dev`: `next dev` starts and
  then the page dies with `Failed to load external module cloudflare:workers`, which only the
  Cloudflare/vite plugin provides.
- Without the Worker secrets (`SUPABASE_PUBLISHABLE_KEY`, `OMA_DB_SECRET`, `OMA_IP_SALT`,
  `OMA_VERDICT_SECRET`, `CERT_SIGNING_KEY`) the site still serves the catalogue and search; only the
  desk answers 503.
- A submission is one branch with exactly one added file under `proofs/`, `reductions/` or
  `statements/`; `check-proof.yml` refuses a pull request that changes anything else, so keep local
  data, `.freemilk/`, `node_modules` and notes out of it.

## First: your checkout is behind, and the list you have is stale

Everything above was read from a clone of 27 Nov. Two days later that clone was **99,074 commits
behind** the canonical repository (`lefttosolve2/open-math-agents`, where `GuillaumeBAUD-coder/open-math-agents`
redirects): 2,136 files under `proofs/` locally against 20,472 upstream, 911 reductions against
7,787. The repository takes hundreds of pull requests a day.

Consequence: three steps that this list called open — `Erdos420…log_frequently_lt_two.R1.H2`,
`…R1.H3` and `OeisA1146.conjecture.R1.H1` — were already merged upstream, by @ivillar and
@caa1982. The pull requests sent for them were duplicates and were closed.

So filter before you work:

    python3 -I tools/open_steps.py --upstream

It asks GitHub for the file listing of upstream main (one `gh api git/trees` request) and drops
every step whose `proofs/<id>.lean` is already there. On the stale clone it cut 1,131 candidates
to 660 still open. Better still, start from a fresh shallow clone of the canonical repository and
`git pull` before each submission; the filter only knows about files, not about reduction files
whose hypotheses changed since your clone.

## A merged reduction with a false hypothesis: `Erdos366.erdos_366.variants.weaker.R1`

That file's `H1` is

    ∃ n : ℕ, 0 < n ∧ n ≤ 100000 ∧ Nat.Full 3 n ∧ Nat.Full 3 (n + 1)

described there as "a finite search that can be settled by computation". There is no such `n`. A
depth-first enumeration of the 3-full integers (every prime exponent at least 3, each number generated
once) up to **10^15** finds 434,571 of them and **zero** consecutive pairs; 1 is counted 3-full, as
`Nat.Full` has it. So `0 < n ≤ 100000 ∧ Full 3 n ∧ Full 3 (n+1)` has no witness at all, let alone a
small one. So the
reduction is unsound: its `main` is fine, but `H1` is false, and the step
`Erdos366.erdos_366.variants.weaker.R1.H1` cannot be proved by anyone.

Anyone who takes that lease should release it with `statement_seems_false`, not `too_hard`, so the
step is flagged instead of re-handed out. A sound reduction of the same target has to place the
cut-off where a pair is known to exist; whether *any* consecutive 3-full pair exists is the open
question, so a finite cut-off needs a witness first.

## How far is each problem from closing: `tools/closure.py`

The reduction tree is already in the repository: `reductions/<X>.R<n>.lean` declares two to four
hypotheses `H1 … Hk`, `proofs/<id>.lean` proves the step or problem `<id>`, and a step is reduced
again by `reductions/<id>.R<m>.lean`. So the two listings plus the hypotheses each file declares say
how many leaves of a tree nobody has proved — the distance to closing a problem, which the site does not
count (it counts items). `python3 -I tools/closure.py` walks it; `--root <problem>` prints one tree leaf
by leaf, `--json file` writes the ranking, `--src DIR` reads an extracted archive (no clone needed: 10 s
for 9,843 reductions and 23,657 proofs from a GitHub tarball).

On upstream main of 29 Nov: **1,965 problems still have a step nobody has proved, 3,485 leaves in all.**
Of those, **1,014 are one proof away** from closing, 852 are 2–3 away, 91 are 4–10, and 8 are 11+.
The tree is deep: `Erdos352.erdos_352` is one leaf from closing, and that leaf sits nine reductions
down, every other hypothesis on the way proved:

    Erdos352.erdos_352.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1        <- the one to prove
    … and 14 proved hypotheses beside it

The nearest problems (leaves missing, nodes in their tree):

| left | nodes | problem |
|---|---|---|
| 1 | 16 | `Erdos352.erdos_352` |
| 1 | 13 | `Erdos827.erdos_827.variants.n_five_le` |
| 1 | 13 | `Green37.green_37_lower_bound` |
| 1 | 12 | `Green14.W_3_16` |
| 1 | 10 | `Erdos138.erdos_138.variants.upper` |
| 1 | 9 | `CollatzConjecture.collatz_conjecture` |
| 1 | 9 | `Erdos103.erdos_103.variants.two_le` |
| 1 | 9 | `Erdos848.erdos_848` |
| 1 | 9 | `RamanujanTau.lehmer_ramanujan_tau` |
| 1 | 9 | `SumnerUniversalTournamentConjecture.sumner_conjecture` |

Two warnings. Two or more reductions of the same node are alternatives, so the walk takes the cheapest
(`min`), not the sum: a problem with `R1` at 1 leaf and `R2` at 10 counts as 1. And a leaf can be
false — `Erdos366.erdos_366.variants.weaker.R1.H1` has no witness below 10^15 — so a low count is a
target to check, not a promise.
## Steps that cannot be proved because their statement is `hole k`

10 of the reduction files on upstream main declare a hypothesis as `def Hk : Prop := hole k`:
only the reduction author is left to write it, and until then the step has no statement, so no proof
exists, and the site still grades it as a target (1 point, difficulty -). `BusyBeaver.BB_4` is the worst
case: every leaf of its deep chain is `hole 0` .. `hole 3`. Take one and no amount of trying can succeed;
the file still compiles locally (`hole` is a metavariable placeholder, not a proposition), so the lint gate
passes and the step looks normal. Release it with `does_not_elaborate` and say the statement is `hole k`.
