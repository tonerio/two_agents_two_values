# Two agents, two values: when truthful, EF1 and Pareto optimal mechanisms exist

**tonerio** ([@tonerio](https://github.com/tonerio), research@tonerio.org, https://tonerio.org)
· Apache-2.0 · Lean `v4.36.0` · Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`

Indivisible goods are allocated without payments. Every agent values every good at one of two values
`p > q ≥ 0` and reports which goods it values at `p`. Bu and Tao [1, Section 9] ask whether a
deterministic truthful mechanism can be envy-free up to one good (EF1) and Pareto optimal. They
conjecture that the answer is no.

**This package confirms the conjecture.** For two agents and every pair `0 < q < p` no such
mechanism exists once there are enough goods. For two agents and at most eight goods such mechanisms
do exist, so the number of goods matters.

## Results

All statements are repeated, with every definition they use, in [`Challenge.lean`](Challenge.lean).
`Admissible q p M` means that `M` is truthful and that all its outputs are EF1 and Pareto optimal.
In all four theorems there are two agents, and `m` is the number of goods.

| Theorem | Statement |
|---|---|
| `no_mechanism_of_large` | For all `0 < q < p` in an archimedean ordered field there is a number `m₀` such that no admissible mechanism exists for any `m ≥ m₀`. |
| `no_mechanism_of_large_odd` | For `0 < 3q < p` no admissible mechanism exists for odd `m ≥ 17`. |
| `no_mechanism_of_large_even` | For `0 < 2q < p` no admissible mechanism exists for even `m ≥ 26`. |
| `exists_mechanism_of_le_eight` | For `m ≤ 8` one mechanism is admissible at all prices `0 < q < p`. |

## Scope

- **Open numbers of goods.** For `3q < p` the package does not decide the numbers of goods from 9 to
  16 and 18, 20, 22, 24. For other prices the general theorem gives no explicit bound.
- **Three or more agents.** The question is about all numbers of agents, so one number of agents is
  enough for the negative answer. This package does not say for which numbers of goods mechanisms
  exist when there are three or more agents.
- **The case `q = 0` is different.** For two agents and `q = 0` the rule `alternatingRule` is
  admissible for every number of goods, so the hypothesis `0 < q` cannot be dropped
  (`scripts/NonVacuity.lean`). For any number of agents, truthful, EF1 and Pareto optimal mechanisms
  for `q = 0` are known [2, 3], but they leave goods unassigned that nobody values. Here every good
  has to be assigned. When every good must be assigned at `q = 0`, Halpern et al. [2, Appendix B]
  reported a rule for two agents and six goods, Gowda [8] found rules for seven and eight goods, and
  `alternatingRule` in [5] covers every number of goods; `exists_mechanism_of_le_eight` here settles
  strictly positive values `0 < q < p` across all `m ≤ 8`.
- **The model.** Mechanisms are deterministic, there are no payments, and the two values are fixed. A
  mechanism with these properties for a larger class of valuations would also have them here, so the
  impossibility holds for larger classes as well.

## The proof

[`PROOF.md`](PROOF.md) gives the full argument. In short: truthfulness and Pareto optimality fix the
bundle sizes, so only the numbers of wanted goods matter. If an agent holds all but one of its
goods, the choice of its last good is governed by three goods that beat each other cyclically and
beat everything else, unless some good is secured for the agent or forced on it. For a suitable
bundle these triples are disjoint for its different goods. This costs three of the `m` goods for
each good of the agent, but the agent receives about `m/2` goods. EF1 removes the exception: once
the agent holds a suitable set of goods, whose size is logarithmic in `m`, no good is secured or
forced.

| File in `BivaluedImpossibility/` | Content |
|---|---|
| `Rule.lean` | rules with fixed bundle sizes, stability |
| `OneSlot.lean` | the dominating 3-cycle |
| `Checker.lean`, `Sound.lean`, `Certificates.lean`, `Local.lean` | a verified certificate checker and the local lemmas |
| `Slots.lean`, `Theory.lean` | the hypotheses of the local lemmas hold for every rule |
| `Critical.lean` | critical bundles and the count |
| `Thinning.lean` | EF1 removes secured and forced goods |
| `UniqueSink.lean`, `Sharper.lean` | sharper bounds when only one good is secured |
| `Mechanism.lean`, `Impossible.lean` | from mechanisms to rules, the impossibility theorems |
| `Table.lean`, `TableSound.lean`, `FromTable.lean`, `SmallCases.lean` | mechanisms for at most eight goods |
| `Solution.lean` | imports the four theorems |

`BivaluedMatroidRigidity/` contains seven unchanged modules of the maintainer's earlier package [5].
They supply the definitions (`Model.lean`), a form of Pareto optimality that does not mention prices
(`Efficiency.lean`), the constant bundle sizes (`Rigidity/TwoAgent.lean`) and `alternatingRule`. That
form of Pareto optimality is a variant of Lemma 5 of Aziz et al. [4].

`explicit/explicit_rule.py` states the rule for seven and eight goods as a short table. It checks the
rule at all profiles without Lean and compares it with the numbers in `SmallCases.lean`.

## What has to be trusted

Read [`Challenge.lean`](Challenge.lean): it imports only Mathlib and contains all definitions and
statements. The proofs use no `sorry`, no `native_decide` and only the axioms `propext`,
`Classical.choice` and `Quot.sound`.

Two parts were found by computer search: the eight case analyses behind the local lemmas
(`Certificates.lean`) and the rules for at most eight goods (`SmallCases.lean`). Both are stored as
data, and the Lean kernel checks them (`decide +kernel`). The search programs and the SAT solvers
that they call are not trusted.

## Verification

```sh
lake exe cache get
bash scripts/check.sh
```

This builds the package with warnings as errors, audits the axioms, runs sanity checks on the
statements, checks the explicit rule, replays every module with `leanchecker` and runs
`lake comparator --paranoid`. Comparator compares the statements with `Challenge.lean` and checks the
proofs with Lean's default kernel, the paranoid kernel, `lean4lean`, `nanoda`, `con-leche` and
`con-ron`.

`exists_mechanism_of_le_eight` has its own configuration, `comparator_small_cases.json`, because
`con-ron` needs several hours for its tables. `SMALL_CASES=1 bash scripts/check.sh` runs it as well.

Comparator needs `bubblewrap` with user namespaces. On a machine without them, pass
`--inadvisably-no-sandbox`, which is reasonable only for code that you trust to build.

## Relation to earlier work

- A search of arXiv, Zenodo, GitHub and the papers that cite [1] on 2026-12-26 found no earlier answer
  to the question of [1].
- The package [5] proves that admissible mechanisms exist whenever the number of goods is at most the
  number of agents plus two. The package [6] of the same maintainer, which shares no proof code with
  this one, treats two agents with four or six goods. For two agents and `0 < q < p` the theorem
  `exists_mechanism_of_le_eight` covers these numbers of goods and adds five, seven and eight.
- The collection OpenProblems by Boundless Research [7] states the positive side of the question in
  Lean, for all numbers of agents and goods and all `0 ≤ q < p` (problem `CS-J-MECH-0137`). The
  theorem `no_mechanism_of_large_odd` with 17 goods, `q = 1` and `p = 4` shows that this statement is
  false. A single-file version of the proof of this theorem was merged there on 2026-12-25 as pull
  request [1054](https://github.com/BoundlessResearch/OpenProblems/pull/1054). No file of that
  collection is part of this package.

## Computational certificates

The case analyses in `Certificates.lean` were generated by Python programs that call the SAT solver
Glucose 4 through PySAT. The rules for seven and eight goods were found with the SAT solver CaDiCaL
through PySAT, with rotations of the two triples as prescribed symmetries. SAT runs on other numbers
of goods were only used for exploration.

No human or peer review of the statements or proofs is claimed.

## References

1. X. Bu and B. Tao. *Truthful and Almost Envy-Free Mechanism of Allocating Indivisible Goods: the
   Power of Randomness.* FOCS 2025. [arXiv:2407.13634](https://arxiv.org/abs/2407.13634) (section
   numbers refer to version 3).
2. D. Halpern, A. D. Procaccia, A. Psomas and N. Shah. *Fair Division with Binary Valuations: One
   Rule to Rule Them All.* WINE 2020. [arXiv:2007.06073](https://arxiv.org/abs/2007.06073)
3. M. Babaioff, T. Ezra and U. Feige. *Fair and Truthful Mechanisms for Dichotomous Valuations.*
   AAAI 2021. [arXiv:2002.10704](https://arxiv.org/abs/2002.10704)
4. H. Aziz, P. Biró, J. Lang, J. Lesca and J. Monnot. *Efficient Reallocation under Additive and
   Responsive Preferences.* Theoretical Computer Science 790, 2019.
   [arXiv:1604.01091](https://arxiv.org/abs/1604.01091)
5. tonerio. *Truthful allocation with two values: menus, efficiency and quota rigidity.*
   https://github.com/tonerio/bivalued_matroid_menu_rigidity
6. tonerio. *Neutrality impossibility and recovery results for bi-valued deterministic DSIC, EF1 and
   PO allocation.* https://github.com/tonerio/bivalued_ef1_po_neutrality_split
7. Boundless Research. *OpenProblems.* https://github.com/BoundlessResearch/OpenProblems
8. N. O. Gowda. *Truthful, Pareto-optimal and EF1 rules that allocate all goods exist for two
   agents with binary valuations and up to eight goods.* Zenodo, 4 December 2026.
   [doi:10.5281/zenodo.24831822](https://doi.org/10.5281/zenodo.24831822)

## License

Apache License 2.0. See [`LICENSE`](LICENSE). Copyright 2026 Tonerio Research.
