# Which run restrictions preserve polynomial recurrences?

## How large can the response be at the corner?

[Proof and open steps](Lattice.md) · [Green estimates and criterion](GreenEstimate.lean) · [Corner bounds](CornerResponse.lean) · [Verification](Lattice-check.txt)

**Version 1.8.0 proves two uniform bounds for the actual walk.** Put $T=(\sqrt3-1)/2$, let $y=T-t>0$, and weight each array entry by $(1+i)(1+j)$. For small $y$ the reflected Green pairing is bounded by 52 times the product of the two weighted norms. This holds for every pair of rapidly decreasing arrays. The same pairing evaluated at two copies of the origin vector equals the tableau generating function. Two quantities needed to show the corner contribution survives are bounded below by $1/2$ and $1/1000$.

**Nonrecurrence for the common pair $d,2d$ remains unresolved here.** The theorem `First.OneTwo.Lattice.Point.Model.budget_test` reduces it to an approximation at every order and bijectivity of one constant operator. The theorem `First.OneTwo.Lattice.Point.Model.test` replaces bijectivity with sufficient inequalities and off-diagonal decay. Neither theorem assumes an inverse for the walk at the critical parameter. The [exact finite experiment](check_endpoint.py) also shows how truncating the wave at side three can reverse a sign.

[Quadrant space](QuadrantSpace.lean) · [Test arrays](RapidArrays.lean) · [Alternative column test](ColumnTest.lean) · [Weighted inversion](WeightedInverse.lean) · [Matrix estimates](MatrixDecay.lean)

## What would rule out every recurrence for lengths $d$ and $2d$?

[Proof and remaining work](Transfer.md) · [Scalar theorem](LogTransfer.lean) · [Infinite corner sums](CornerSums.lean) · [Operator division](Inversion.lean) · [Walk theorem](WalkTest.lean) · [Verification](Transfer-check.txt)

**The nonrecurrence problem for this pair remains open in this library.** Version 1.7.0 proves a sufficient condition. If the ordinary generating function in the label variable has an expansion at the positive endpoint with unbounded powers of the logarithm, every eventual polynomial recurrence fails. The theorem covers every positive integer $d$, every starting index and coefficients in any field of characteristic zero. The argument uses positivity and two short secants to control the moments without differentiating the error term.

Lean also proves the two infinite sums for the explicit corner arrays. `First.OneTwo.Transfer.Walk.test` derives the sufficient expansion from separate estimates for two operators. The newer [local criterion](Lattice.md) removes several of those hypotheses.

## How far does the series converge for lengths $d$ and $2d$?

[Proof and scope](Subcritical.md) · [Convergence at the endpoint](Endpoint.lean) · [Inverse below it](Subcritical.lean) · [Origin calculation](JetProof.lean) · [Finite corner values](CornerJet.lean) · [Verification](Subcritical-check.txt)

Let $a_j^{(d)}$ count three-row rectangular tableaux of width $j$ with each run of length $d$ or $2d$, where $d$ is a positive integer. Put $T=(\sqrt3-1)/2$. The series $\sum_j a_j^{(d)} x^j$ converges to a value at most 2 whenever $x\ge0$ and $x^d\le T^3$. The bound includes equality. For each error tolerance, one cutoff $N$ works for every such $d,x$ when widths below $dN$ are retained.

The proof uses a feature of the corner. Only the top row can move first. That leaves room for the empty tableau even when the usual geometric bound diverges. Strictly below the endpoint, Lean also gives an explicit error estimate and a formula using an inverse operator under stated hypotheses. The critical expansion and nonrecurrence remain open in this formalization.

## What if every run has length one or two?

[Proof guide and limits](OneTwo.md) · [Signed walks and scaling](SignedWalk.lean) · [Fourier bounds](Coercive.lean) · [Reflection](Reflection.lean) · [Corner inequalities](CornerBounds.lean) · [Formal log series](LogObstruction.lean) · [Equation at zero](OriginEuler.lean) · [Leading coefficients](LeadingTerms.lean) · [Verification](OneTwo-check.txt)

A tableau with all runs of length one or two can be counted by a scalar walk with signed weights $1,0,-1$ repeating by step length. Lean proves that the walk has a unique formal solution. Its origin coefficient at step $3n$ is exactly the tableau count at width $n$.

**Scaling applies to every triple of finite lists.** Multiply all permitted lengths by any positive integer $d$. The new counts are the old counts with $d-1$ zeros inserted between successive terms. Existence of a polynomial recurrence is unchanged, and the minimum order, when it exists, is multiplied by $d$. This reduces every common set $\{d,2d\}$ to $\{1,2\}$.

**A separate formal theorem** over any characteristic-zero field shows that unbounded logarithmic degrees exclude every nontrivial formal local Euler equation. The library also verifies the two-wall algebra, scalar symbol estimates and a conditional criterion for obtaining unbounded logarithmic degrees. Applying the criterion to the tableau series requires analytic results outside this Lean development. **The Lean theorems leave nonrecurrence of this family unresolved.**

## What can be decided from three finite lists?

[Proof guide](Finite-lists.md) · [Count algorithm and recurrence bounds](FiniteLists.lean) · [Block walks](RunBlocks.lean) · [Trace arithmetic](TraceTest.lean) · [Verification](Finite-check.txt) · [Exact checks](List-tests.txt)

Suppose each row has its own finite set of allowed run lengths. Ignore zero and duplicates. If at least one positive width works, set $D$ to the lcm of the three row gcds.

* **Which widths work?** Exactly the multiples of $D$ except a computable finite list. `First.Sizes.schedule_correct` verifies the output at every width. `First.Sizes.DP.count_correct` verifies an array algorithm for the actual counts.
* **How fast do counts grow?** They eventually exceed every fixed polynomial along these multiples. Adding any one feasible positive width at least doubles the count at any positive width.
* **How short can a recurrence be?** Sampling only the multiples of $D$ preserves P-recursiveness and divides the minimum order by $D$. For the original counts the minimum, if finite, is at least $D$. A nonzero polynomial right side requires span at least $2D-1$.

For the lists $\{4,8\},\{3,9\},\{5,10\}$ these lower bounds are 60 and 119. [Lean evaluations](ListExamples.lean) and independent Python checks agree on [15,311,118,770,430 tableaux at width 60](List-examples.txt).

The block decomposition supplies an exact walk model and injective comparisons at fixed interior endpoints. The trace file proves separate arithmetic facts. **Deciding P-recursiveness of the sampled counts for general finite lists remains open in this work.** No result about P-recursiveness is inferred from the trace tests.

## What can a finite test decide?

[Proof and scope](Decisions.md) · [Lean source](Decisions.lean) · [Verification](Decision-check.txt) · [Exact tests](Support-tests.txt)

**Existence has a simple arithmetic test.** Given three nonempty finite sets of allowed positive lengths, let $a,b,c$ be their minima in row order and $A,M,C$ their maxima. Some positive width admits a tableau exactly when

$$ A\ge b,\qquad C\ge b,\qquad M(a+c)>ac. $$

An empty set makes every positive width impossible. `First.Sizes.feasible_iff` verifies the finite test. `First.Sizes.support_iff` extends the result to arbitrary sets using threshold witnesses. Whenever any positive width works, the supported widths eventually consist of all multiples of their greatest common divisor.

**General recognition of P-recursiveness fails.** `First.Decision.no_positive_recognizer` gives a concrete family of rules specified by one integer. No binary-tape Turing machine recognizes exactly its successful indices. Each membership query terminates. Every width has a positive count, and only square lengths above an arbitrary cutoff can be forbidden. This leaves open the decision problem for restricted input formats such as finite lists.

## Generating successful rules

**An exact way to generate the run restrictions whose three-row tableau counts satisfy polynomial recurrences.** Start with a finite prefix. Learn a list of linear tests by integer elimination. Then try each possible extension of the allowed lengths, one width at a time.

[Proof and scope](Uniform-runs.md) · [Lean source](UniformRuns.lean) · [Verification report](Uniform-check.txt) · [Exact experiments](Mask-tests.txt)

* **One common allowed set.** Every successful set comes from a finite seed that leaves exactly one possible next bit forever. The successful sets are exactly countably infinite. The odd/even counts alone recover the entire set. On any infinite set of positions, even just the squares, there is a pattern of decisions that forces failure despite finitely many mistakes and arbitrary choices elsewhere.
* **Three separate row sets.** Every successful triple follows a path in one of a family of trees indexed by four integers. The eight choices at each width give at most five different totals. After training, at most one total passes, and all choices giving it stay available at that step.
* **A quantitative bound.** Fix a prefix through $B$ and order and degree bounds $r,d$. At most $2^{(r+1)(d+1)-1}$ common sets can satisfy such a recurrence with a nonzero leading coefficient at every width after $B$. This holds with no bound on coefficient sizes.

See `First.Uniform.Capacity.generator_classification`, `First.RowSteps.row_classification` and `First.Uniform.Capacity.coefficient_free_bound`. This answers [Niu’s Question 16](https://arxiv.org/pdf/2610.03038#page=11) in terms of generation from finite information. Each step is finite, but a seed must work at **every** subsequent width. A finite prefix cannot certify success. For arbitrary run predicates there is also an exact criterion on their totals.

## Rank growth for arbitrary run rules

**A rank criterion for any rule on the runs of a three-row rectangular standard Young tableau.** The rule may compare runs, inspect their order or treat the three rows differently.

[Main argument](Multi-run.md) · [Lean proof](MultiBoundary.lean) · [Verification report](Multi-check.txt) · [Exact experiments](Rank-tests.txt)

For a fixed rule, let $a_n$ count the accepted tableaux of width $n$. P-recursive means that the counts satisfy a nontrivial linear recurrence with polynomial coefficients for all sufficiently large widths.

Build columns $n^k a_{n+j}$ for nonnegative $j,k$, using rows $0\le n\le N$. Start with $a_n$, then add columns in groups of increasing total degree $d=j+k$. Let the **gain** be the number of new independent columns contributed by a group.

* **P-recursive** if and only if one constant bounds the gain for every finite table. At every sufficiently high degree the gain settles, as more rows are included, at a value independent of the degree. This value may be smaller than the uniform bound.
* **Non-P-recursive** if and only if each degree $d$ eventually contributes all $d+1$ possible columns as more rows are included.

These are `First.Gap.labelled_boundary`, `labelled_flat` and `labelled_full`. The criterion requires statements about arbitrarily large tables. Lean also proves that finite interrogation of an unrestricted rule cannot decide the answer, and that a P-recursive example can imitate maximum gains for arbitrarily long finite windows.

## Two direct multi-run classifications

1. Require **every run length to be divisible by $q$**, with $q>0$, and the first length to belong to a fixed set $S$. The count is P-recursive exactly when membership in $S$ along $q,2q,3q,\ldots$ eventually repeats. Every run even works. Every run even with the first twice a square fails.
2. Fix a base width and allow a different collection of templates at each positive integer scale. Stretch every letter of each accepted template by that scale. The counts are P-recursive exactly when **the numbers of accepted base tableaux** eventually repeat.

These results address [Niu’s Question 16](https://arxiv.org/pdf/2610.03038#page=11). The general theorem classifies the resulting sequences by rank growth. The finite-seed approach above adds explicit tests on the choices of lengths. A simpler arithmetic description remains open. See the [scope and prior work](Multi-run.md#prior-work-and-limits).

## The first-run classification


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

### First-run context

[Tong Niu, Question 16, p. 11](https://arxiv.org/pdf/2610.03038#page=11) asks where the boundary lies between restrictions on the first run and on all runs. [Niu's Theorem 2](https://arxiv.org/pdf/2610.03038#page=2) treats an even first run. A count of the runs inspected cannot be the whole boundary. A single test already gives both behaviours.

There is also a general reduction. Take **any fixed Boolean rule on the entire ordered list of run lengths**. There is a uniform construction of a set of square first lengths that preserves the answer to the recurrence question. The new set is finite exactly in the P-recursive case. Each membership query in the construction uses only finitely many evaluations of the original rule.

The reduction searches through finite lists of candidate recurrences. It preserves the answer, with no guarantee of preserving counts or efficiency. In particular it gives no simple structural criterion for a new rule applied to every run. The all-runs examples in [Vincent Zhu's paper](https://arxiv.org/abs/2612.33707) are external results. The present proof neither uses them nor verifies them. This repository makes no claim of priority or of a complete structural classification for all variations of Question 16.

### What the first file checks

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

Use stock Lean 4.36.0, pinned by [lean-toolchain](lean-toolchain), and Python 3.9 or later on macOS or Linux. The reference build uses the arm64 macOS release at commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`. All thirty-two library files use only Lean's bundled Init and this repository. No mathlib dependency is needed. Run `lake build` for the standard package build. The commands below also check each theorem report and reproduce the numerical experiments.

~~~sh
set -e
lean --version
mkdir -p build
lean -j1 -M 1350 -o build/FirstBoundary.olean FirstBoundary.lean > build/first.log 2>&1
LEAN_PATH="$PWD/build" lean -j1 -M 1350 -o build/MultiBoundary.olean MultiBoundary.lean > build/multi.log 2>&1
LEAN_PATH="$PWD/build" lean -j1 -M 1350 -o build/UniformRuns.olean UniformRuns.lean > build/uniform.log 2>&1
LEAN_PATH="$PWD/build" lean -j1 -M 1350 -o build/Decisions.olean Decisions.lean > build/decision.log 2>&1
LEAN_PATH="$PWD/build" lean -j1 -M 1350 -o build/FiniteLists.olean FiniteLists.lean > build/lists.log 2>&1
LEAN_PATH="$PWD/build" lean -j1 -M 1350 -o build/RunBlocks.olean RunBlocks.lean > build/blocks.log 2>&1
LEAN_PATH="$PWD/build" lean -j1 -M 1350 -o build/TraceTest.olean TraceTest.lean > build/trace.log 2>&1
LEAN_PATH="$PWD/build" lean -j1 -M 1350 -o build/SignedWalk.olean SignedWalk.lean > build/SignedWalk.log 2>&1
LEAN_PATH="$PWD/build" lean -j1 -M 1350 -o build/Coercive.olean Coercive.lean > build/Coercive.log 2>&1
LEAN_PATH="$PWD/build" lean -j1 -M 1350 -o build/Reflection.olean Reflection.lean > build/Reflection.log 2>&1
LEAN_PATH="$PWD/build" lean -j1 -M 1350 -o build/CornerBounds.olean CornerBounds.lean > build/CornerBounds.log 2>&1
LEAN_PATH="$PWD/build" lean -j1 -M 1350 -o build/LogObstruction.olean LogObstruction.lean > build/LogObstruction.log 2>&1
LEAN_PATH="$PWD/build" lean -j1 -M 1350 -o build/LeadingTerms.olean LeadingTerms.lean > build/LeadingTerms.log 2>&1
LEAN_PATH="$PWD/build" lean -j1 -M 1350 -o build/OriginEuler.olean OriginEuler.lean > build/OriginEuler.log 2>&1
LEAN_PATH="$PWD/build" lean -j1 -M 1350 -o build/Subcritical.olean Subcritical.lean > build/Subcritical.log 2>&1
LEAN_PATH="$PWD/build" lean -j1 -M 1350 -o build/JetProof.olean JetProof.lean > build/JetProof.log 2>&1
LEAN_PATH="$PWD/build" lean -j1 -M 1350 -o build/CornerJet.olean CornerJet.lean > build/CornerJet.log 2>&1
LEAN_PATH="$PWD/build" lean -j1 -M 1350 -o build/Endpoint.olean Endpoint.lean > build/Endpoint.log 2>&1
LEAN_PATH="$PWD/build" lean -j1 -M 1350 -o build/MomentEquation.olean MomentEquation.lean > build/MomentEquation.log 2>&1
LEAN_PATH="$PWD/build" lean -j1 -M 1350 -o build/AsymptoticScale.olean AsymptoticScale.lean > build/AsymptoticScale.log 2>&1
LEAN_PATH="$PWD/build" lean -j1 -M 1350 -o build/LogTransfer.olean LogTransfer.lean > build/LogTransfer.log 2>&1
LEAN_PATH="$PWD/build" lean -j1 -M 1350 -o build/CornerSums.olean CornerSums.lean > build/CornerSums.log 2>&1
LEAN_PATH="$PWD/build" lean -j1 -M 1350 -o build/EndpointTest.olean EndpointTest.lean > build/EndpointTest.log 2>&1
LEAN_PATH="$PWD/build" lean -j1 -M 1350 -o build/Inversion.olean Inversion.lean > build/Inversion.log 2>&1
LEAN_PATH="$PWD/build" lean -j1 -M 1350 -o build/WalkTest.olean WalkTest.lean > build/WalkTest.log 2>&1
LEAN_PATH="$PWD/build" lean -j1 -M 1350 -o build/QuadrantSpace.olean QuadrantSpace.lean > build/QuadrantSpace.log 2>&1
LEAN_PATH="$PWD/build" lean -j1 -M 1350 -o build/RapidArrays.olean RapidArrays.lean > build/RapidArrays.log 2>&1
LEAN_PATH="$PWD/build" lean -j1 -M 1350 -o build/CornerResponse.olean CornerResponse.lean > build/CornerResponse.log 2>&1
LEAN_PATH="$PWD/build" lean -j1 -M 1350 -o build/ColumnTest.olean ColumnTest.lean > build/ColumnTest.log 2>&1
LEAN_PATH="$PWD/build" lean -j1 -M 1350 -o build/WeightedInverse.olean WeightedInverse.lean > build/WeightedInverse.log 2>&1
LEAN_PATH="$PWD/build" lean -j1 -M 1350 -o build/MatrixDecay.olean MatrixDecay.lean > build/MatrixDecay.log 2>&1
LEAN_PATH="$PWD/build" lean -j1 -M 1350 -o build/GreenEstimate.olean GreenEstimate.lean > build/GreenEstimate.log 2>&1
python3 -B audit.py build/first.log
python3 -B audit.py build/multi.log MultiBoundary
python3 -B audit.py build/uniform.log UniformRuns
python3 -B audit.py build/decision.log Decisions
python3 -B audit.py build/lists.log FiniteLists
python3 -B audit.py build/blocks.log RunBlocks
python3 -B audit.py build/trace.log TraceTest
python3 -B audit.py build/SignedWalk.log SignedWalk
python3 -B audit.py build/Coercive.log Coercive
python3 -B audit.py build/Reflection.log Reflection
python3 -B audit.py build/CornerBounds.log CornerBounds
python3 -B audit.py build/LogObstruction.log LogObstruction
python3 -B audit.py build/LeadingTerms.log LeadingTerms
python3 -B audit.py build/OriginEuler.log OriginEuler
python3 -B audit.py build/Subcritical.log Subcritical
python3 -B audit.py build/JetProof.log JetProof
python3 -B audit.py build/CornerJet.log CornerJet
python3 -B audit.py build/Endpoint.log Endpoint
python3 -B audit.py build/MomentEquation.log MomentEquation
python3 -B audit.py build/AsymptoticScale.log AsymptoticScale
python3 -B audit.py build/LogTransfer.log LogTransfer
python3 -B audit.py build/CornerSums.log CornerSums
python3 -B audit.py build/EndpointTest.log EndpointTest
python3 -B audit.py build/Inversion.log Inversion
python3 -B audit.py build/WalkTest.log WalkTest
python3 -B audit.py build/QuadrantSpace.log QuadrantSpace
python3 -B audit.py build/RapidArrays.log RapidArrays
python3 -B audit.py build/CornerResponse.log CornerResponse
python3 -B audit.py build/ColumnTest.log ColumnTest
python3 -B audit.py build/WeightedInverse.log WeightedInverse
python3 -B audit.py build/MatrixDecay.log MatrixDecay
python3 -B audit.py build/GreenEstimate.log GreenEstimate
LEAN_PATH="$PWD/build" lean -j1 -M 1350 ListExamples.lean > build/examples.txt
cmp build/examples.txt List-examples.txt
python3 -B check_lists.py > build/lists.txt
cmp build/lists.txt List-tests.txt
python3 -B check_series.py
python3 -B check_corner.py
python3 -B check_transfer.py
python3 -B check_endpoint.py
python3 -B check_small.py
python3 -B check_rank.py
python3 -B check_rank.py --json > build/ranks.json
cmp build/ranks.json Rank-certificates.json
{ python3 -B check_masks.py && python3 -B check_rows.py && python3 -B check_training.py; } > build/masks.txt
cmp build/masks.txt Mask-tests.txt
python3 -B check_support.py > build/support.txt
cmp build/support.txt Support-tests.txt
shasum -a 256 -c SHA256SUMS
~~~

[Lean-check.txt](Lean-check.txt), [Multi-check.txt](Multi-check.txt), [Uniform-check.txt](Uniform-check.txt) and [Decision-check.txt](Decision-check.txt) record 219, 175, 166 and 101 theorem reports respectively. [Finite-check.txt](Finite-check.txt) records 99, 59 and 13 more for the finite-list libraries. [OneTwo-check.txt](OneTwo-check.txt) records 142 further inspections through v1.5.0. [Subcritical-check.txt](Subcritical-check.txt) adds 252. [Transfer-check.txt](Transfer-check.txt) adds 392. [Lattice-check.txt](Lattice-check.txt) adds 294, bringing the total to 1,912. The audit pairs every named theorem with its `#print axioms` output and permits only `propext`, `Classical.choice` and `Quot.sound`.

The finite-list tests cover all 32,768 triples of subsets of lengths one through five. The eight cases needing more than the initial computation through width 60 were checked separately through width 120. A certificate using additive closure confirms the tail in every feasible case. The program also checks 24,824 instances of the doubling inequality.

The independent Python checks enumerate increasing row fillings through width five, compare all first-run counts through width 32, check 37 masks and test the transform identities through degree 32. They also verify [finite rank certificates](Rank-certificates.json) for eleven run restrictions at six degrees. Lean uses no numerical tests as premises. The explicit two-sided inverse in Python is an additional finite check. The first-run Lean argument uses injectivity and operator identities instead.

## Credit and licence

Project by @Fierthraix, released under the [MIT licence](LICENSE). OpenAI Codex generated the research argument, Lean source, tests and documentation. The finite-memory proof adapts MIT-licensed work from [irrational-run-budgets](https://github.com/Fierthraix/irrational-run-budgets). The notes distinguish the Lean proof from the independent literature-based explanation.
