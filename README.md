# Exactly which first-run length sets preserve P-recursiveness?

**A fixed set works exactly when membership eventually repeats.** This holds for standard Young tableaux with three rows of equal length and no conditions on later runs.

Fix a set $S$ of positive integers once and for all. For every $n\ge 1$, count the tableaux of shape $(n,n,n)$ whose first run length belongs to $S$. A run is a maximal consecutive block of labels in one row. A count is P-recursive if it satisfies an eventual nontrivial linear recurrence with polynomial coefficients in $n$.

| Test on the first run | Consequence | Checked theorem |
| --- | --- | --- |
| Even length | P-recursive | `First.even_first` |
| Odd length | P-recursive | `First.odd_first` |
| Perfect square | No polynomial recurrence on any tail | `First.square_first` |
| An arbitrary fixed set | P-recursive iff membership is eventually periodic | `First.first_run_boundary` |

At width three, 21 of the 42 tableaux begin with one top-row entry, 16 begin with two, and five begin with three. Only the first group has square first length. At width four the square test also accepts the group beginning with four.

| Width | All tableaux | Odd first | Even first | Square first |
| ---: | ---: | ---: | ---: | ---: |
| 1 | 1 | 1 | 0 | 1 |
| 2 | 5 | 3 | 2 | 3 |
| 3 | 42 | 26 | 16 | 21 |
| 4 | 462 | 280 | 182 | 224 |
| 5 | 6,006 | 3,606 | 2,400 | 2,862 |

For squares the gaps between successive allowed lengths grow without bound. More strongly, **no finite initial observations decide this question**. Whatever the original rule and cutoff, two rules agreeing with it through the cutoff reproduce all those counts and have opposite recurrence behaviour (`First.opposite_extensions`).

## Why this addresses Question 16

[Tong Niu, Question 16, p. 11](https://arxiv.org/pdf/2610.03038#page=11) asks where the boundary lies between restrictions on the first run and on all runs. [Niu's Theorem 2](https://arxiv.org/pdf/2610.03038#page=2) treats an even first run. A count of the runs inspected cannot be the whole boundary. A single test already gives both behaviours.

There is also a general reduction. Take **any fixed Boolean rule on the entire ordered list of run lengths**. There is a uniform construction of a set of square first lengths that preserves the answer to the recurrence question. The new set is finite exactly in the P-recursive case. Each membership query in the construction uses only finitely many evaluations of the original rule.

The reduction searches through finite lists of candidate recurrences. It preserves the answer, with no guarantee of preserving counts or efficiency. In particular it gives no simple structural criterion for a new rule applied to every run. The all-runs examples in [Vincent Zhu's paper](https://arxiv.org/abs/2612.33707) are external results. The present proof neither uses them nor verifies them. This repository makes no claim of priority or of a complete structural classification for all variations of Question 16.

## What Lean checks

The source [FirstBoundary.lean](FirstBoundary.lean) uses only Lean's implicit Init library. It constructs duplicate-free lists of ballot words, proves the first-run counting formula by induction and proves both directions of the recurrence theorem. The ballot word lists, in increasing label order, the rows containing each label. See [the proof guide](Proof.md) for the bijection and the operator argument. [The literature note](Notes.md) gives an independent classical derivation of the same first-run theorem and identifies prior ingredients.

~~~lean
theorem first_run_boundary (u : Nat → Bool) :
    PRec (fun n => (selected u n : Int)) ↔ Periodic u

theorem all_to_first (R : Rule) :
    PRec (byRuns R) ↔ PRec (byRuns (onlyFirst (firstTest R)))

theorem firstTest_finite (R : Rule) :
    PRec (byRuns R) ↔ ∃ N, ∀ n, N ≤ n → firstTest R n = false
~~~

Here `Periodic` means eventual periodicity, with positive period. `PRec` uses integer polynomial coefficients and allows any finite number of lags and any starting index. Rational coefficients are equivalent by clearing denominators. At width zero the empty word is included according to the value of the predicate at zero. This convention has no effect on the result.

`First.upper` and `First.lower` give matching quantifier formulations. For an arbitrary run-list rule, recurrence is equivalent to an explicit test of the form $\exists b\,\forall i,\ a(b,i)$. Conversely **every** Boolean predicate $a$ of two natural numbers gives a first-run rule whose count is P-recursive exactly when this formula holds. The finite transformations are Lean definitions. The project does not assume a machine model or assert a running-time bound.

## Reproduce the verification

Use stock Lean 4.24.0, pinned by [lean-toolchain](lean-toolchain), and Python 3 with only its standard library. The reference build uses the arm64 macOS release at commit `797c613eb9b6d4ec95db23e3e00af9ac6657f24b`. No mathlib version or download is required.

~~~sh
set -e
lean --version
lean -j1 -M 1400 -o FirstBoundary.olean FirstBoundary.lean > local-check.txt 2>&1
python3 -B audit.py local-check.txt
python3 -B check_small.py
shasum -a 256 -c SHA256SUMS
~~~

The single source contains 219 named proofs. The inspection section pairs each with a `#print axioms` check. [Lean-check.txt](Lean-check.txt) records the stock build. The audit allows only `propext`, `Classical.choice` and `Quot.sound` and checks every named theorem against its report.

The Python checks are independent finite tests. They enumerate increasing row fillings through width five, compare all first-run counts through width 32, check 37 masks and test the transform identities on a basis through degree 32. Lean does not use these tests as evidence. The explicit two-sided inverse in Python is an additional finite check. Lean uses injectivity and operator identities.

## Credit and licence

Project by @Fierthraix, released under the [MIT licence](LICENSE). OpenAI Codex generated the research argument, Lean source, tests and documentation. The finite-memory proof adapts MIT-licensed work from [irrational-run-budgets](https://github.com/Fierthraix/irrational-run-budgets). The notes distinguish the Lean proof from the independent literature-based explanation.
