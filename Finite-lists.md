# Three finite lists of allowed run lengths

OpenAI Codex generated this argument and the Lean code for @Fierthraix. The [source](FiniteLists.lean), [block decomposition](RunBlocks.lean), [arithmetic tests](TraceTest.lean) and [axiom reports](Finite-check.txt) accompany this note. This is a partial result on [Tong Niu’s Question 16, page 11](https://arxiv.org/pdf/2610.03038#page=11). We make no priority claim.

## Problem and results

Choose three finite lists of **allowed** positive lengths, one per row, independent of the width. Duplicates and zeros are ignored. The distinction from a finite list of **forbidden** lengths, as in some models in [Kauers and Zeilberger](https://arxiv.org/pdf/2006.10205#page=3), matters.

For every $n\ge 0$ let $a_n$ be the number of standard Young tableaux of shape $(n,n,n)$ that obey the restrictions. Reading labels in increasing order gives a word on top, middle and bottom, with $n$ occurrences of each letter and weakly decreasing letter counts in every prefix. Conversely put each new label in the next available cell of its indicated row. The prefix inequalities ensure that a cell in a lower row has its upper neighbor filled already. A run is a maximal nonempty block of equal letters. Lean works directly with the ballot words. The empty word contributes $a_0=1$.

A sequence is P-recursive here if there are integer polynomials $p_0,\ldots,p_r$ with $p_0$ nonzero and

$$
\sum_{j=0}^r p_j(n)a_{n-j}=0
$$

for every sufficiently large $n$. The least possible $r$ is the order. Rational coefficients give the same condition by clearing denominators.

If the [feasibility test](Decisions.md) fails then all positive-width counts are zero, giving order zero. Otherwise let

$$
D=\operatorname{lcm}(\gcd T,\gcd M,\gcd Z)
$$

where $T,M,Z$ are the positive allowed lengths in row order. The following statements hold for **every** feasible input.

1. The positive counts occur exactly at multiples of $D$ with finitely many exceptions. An algorithm returns $D$ and the complete list of missing indices. The least eventual period of the indicator of positive counts is $D$.
2. For any natural $C,j$, at all sufficiently large widths $n$ we have $a_n>C(n+1)^j$ exactly when $D\mid n$.
3. Put $b_k=a_{Dk}$. For every natural $r$, the original sequence has order at most $r$ if and only if $b$ has order at most $\lfloor r/D\rfloor$. When an order exists, its minimum is $D$ times the positive minimum for $b$.
4. Even if the right side of the displayed recurrence is replaced by an arbitrary **nonzero polynomial**, the span must satisfy $r\ge 2D-1$. There is no degree bound on any coefficient or on the right side.

For example take $T=\{4,8\}, M=\{3,9\}, Z=\{5,10\}$. Then $D=60$. Theorems `wide_order` and `wide_forcing` exclude homogeneous recurrences of order below 60 and nonzero polynomial right sides with span below 119. Neither statement asserts existence at the bound.

## Why the three gcds suffice

Every width with a positive count is a sum of permitted lengths separately in each row. Thus $D$ divides every such width. Write $S$ for the supported widths and $U$ for the widths representable by three independent sums, with empty sums allowed.

Both sets are closed under addition. For $S$, concatenate two tableau words. A nonempty one starts in the top row and ends in the bottom row, so no runs merge. A nontrivial additive submonoid of the natural numbers contains all sufficiently large multiples of its gcd. One proof takes the least positive difference $g$ of two members. Division with remainder shows that $g$ divides every member, since if $y=kg+r$ and $x,x+g$ are members, $kx+y$ and $k(x+g)$ differ by $r$. After scaling, two consecutive members $j,j+1$ generate all integers from $j(j-1)$ on by division by $j$ when $j>0$. If $j=0$, the monoid contains 1. Applying this in each row shows that $U$ has gcd $D$.

The prefix inequalities might conceivably force a larger gcd for $S$. The key step is `First.Sizes.lift_lists`. Fix a legal word $w$ of width $n>0$ and three lists of permitted summands with the same sum $m$. We construct a word with width

$$
m+kn,\qquad k=\#\text{top parts}+2\#\text{middle parts}+\#\text{bottom parts}.
$$

* For each top part insert that many top letters just before the final bottom run in a fresh copy of $w$.
* For each middle part put the corresponding middle run between two fresh copies of $w$.
* For each bottom part insert the bottom run just after the initial top run in a fresh copy of $w$.

Concatenate these segments in the indicated order. The first two runs of $w$ are top and middle. Its last two are middle and bottom. Each insertion therefore stays separate. The first stage builds $m$ units of top-minus-middle surplus. The second converts that surplus into middle-minus-bottom surplus. The last stage spends the latter. Inside a copy of the original word the original prefix inequalities apply, and an inserted run never spends more than the available surplus. The end totals are equal.

Thus $\gcd S$ divides both $m+kn$ and $kn$, so it divides every $m$ in $U$. This proves $\gcd S=D$. In fact there are at most $4m$ copies in the construction. Adding unused copies of $w$ proves $(4n+1)m\in S$ for all $m\in U$. See `lift_linear`, `period_exact` and `period_minimal` in `First.Sizes`.

## Computing the exceptions and counts

`First.Sizes.schedule` uses `feasible` to handle the all-zero positive tail first. In that case the stored step is zero and the only supported natural number is zero. Otherwise search for $j$ with both $Dj,D(j+1)$ supported. The previous theorem proves termination. Every index $k\ge j(j-1)$ then works. Scan the finite prefix to find the last missing index. If there is none, the cutoff is zero. `cutoff_iff` proves minimality and `schedule_correct` proves exact membership at every width, including zero. Missing indices refer to $k$, so a missing index 2 at step 3 denotes width 6.

`First.Sizes.DP.count` tabulates the number of completions by the three remaining row counts and the open run. A change of row checks the run being closed. At the last position, the final open run must be allowed. A run longer than its row maximum cannot be completed. Because the three remaining counts sum to the remaining time, two coordinates suffice per layer. `DP.count_correct` equates the returned integer with direct enumeration of ballot words for every input. The search recomputes layers for successive widths and can be expensive for large cutoffs or large individual lengths.

[Examples](ListExamples.lean) and [their output](List-examples.txt) include the lists $\{2\},\{1,3\},\{2\}$. The step is two and indices 1 and 2 are missing, so the supported widths are zero and every even width from six on. For the order-60 example the two independent programs both give 15,311,118,770,430 tableaux at width 60. Evaluations are checks of the implementation. The general theorems have no numerical premises.

## Growth on the supported widths

For any supported $n>0$ and any $m>0$ we have

$$
a_{n+m}\ge 2a_m .
$$

Fix one width-$n$ word $w$. Given a width-$m$ word $v$, concatenate $wv$, or move the entire initial top run of $v$ into $w$ just before the final bottom run. The move makes top letters available earlier. The neighbors of the inserted run are middle and bottom, and the remaining suffix of $v$ starts with middle. All runs stay distinct. To decode either output, cut just after the $n$th bottom letter. The excess over $n$ in the top count of that prefix is exactly the number of moved letters, including zero. Prepend those letters to the remaining suffix to recover $v$. Thus the two constructions give disjoint injections. See `double_count` and `double_iterate`.

For any large supported multiple $m$ subtract as many copies of $n$ as possible while keeping a positive remainder above the eventual support cutoff. The remainder is still divisible by $D$ and hence supported. Iterated doubling gives an exponential lower bound with exponent growing linearly in $m$. The Lean proof groups $j+1$ doublings at a time and uses $q<2^q$ to dominate an arbitrary degree-$j$ polynomial. Consequently `above_polynomial`, `polynomial_iff` and `bounded_iff` decide two growth questions directly from feasibility.

## Recurrence order

`First.Lags.Window` bounds the permitted positive lags in `First.Past`. The theorem `prec_iff` proves equivalence with the project's original `PRec` after taking the union of all finite windows.

For **any** sequence zero away from multiples of $D>0$, substitute $n=Dk$ in the recurrence. For sufficiently large $k$ every lag that is not a multiple of $D$ disappears. The leading coefficient remains a nonzero polynomial after substitution. Conversely replace the compressed argument $k$ by $n/D$ and multiply every lag by $D$. Clear denominators in the polynomials. At indices outside the multiples of $D$ all terms vanish once the indices are beyond the largest lag. This gives `First.Lags.exact_bound` and `minimal_sample` without any boundedness assumption. The positive eventual support excludes order zero on the compressed sequence. See `First.Sizes.order_test`, `least_order` and `finite_reduction`.

For a polynomial right side $Q$, suppose $r+1<2D$ and use the residue $n=m+D-1$ with $D\mid m$. Among $0,\ldots,r$ only lag $D-1$ could contribute. Consequently $a_m$ divides $Q(m+D-1)$. For large multiples $m$, the growth theorem gives $a_m>|Q(m+D-1)|$. An integer divisible by a larger positive integer in absolute value must vanish. A nonzero polynomial cannot vanish at all these arguments. This proves `forcing_bound` and `homogeneous_below`. The latter proves that the whole polynomial is zero, even if the recurrence starts late.

## Reduction to walks

[RunBlocks.lean](RunBlocks.lean) works with a first top run of length $t$ followed by blocks. Each block starts with one middle run of length $m$ and continues with a nonempty alternating list of top and bottom runs. The list retains its order and individual lengths. Equal totals can correspond to several different blocks. `First.Sizes.Walk.expansion_iff` proves unique parsing and reconstruction.

Let $x,y$ be the top-minus-middle and middle-minus-bottom gaps. If the outer totals of a block are $u,v$, then its displacement is $(u-m,m-v)$. Both endpoints must be in the quadrant and $x\ge m$ at entry. These tests suffice because only the middle run decreases the first gap, and the second gap decreases only during the outer list. A valid walk starts at $(t,0)$, ends at $(0,0)$ and has total middle length $n$. This is `path_expansion`. A walk checking only endpoints becomes safe after increasing the first coordinate by the maximum middle length $B$ throughout, by `finite_margin`.

Theorems `lattice_upper` and `lattice_bridge` give comparisons to walks whose fixed endpoints can be chosen arbitrarily far from both axes. The endpoints belong to the additive subgroup generated by legal step displacements. The upper map records each word by its initial length and steps. For the lower map choose a legal prefix and suffix once. To reach the interior, use repeated middle-top blocks to build second-gap credit and then middle-top-bottom-top blocks to increase the first gap. Reverse the construction with the outer rows exchanged for the exit. Translation of an interior walk and insertion between these fixed ends produces a legal word. `Bridge.recover_steps` proves injectivity and `Bridge.lower` bounds its width between the fixed overhead plus the number of steps and that overhead plus $B$ times this number.

## Scope of the auxiliary arithmetic

[TraceTest.lean](TraceTest.lean) is independent arithmetic. For integers $x,y$ with $y>0$, an integral sequence $u$ with $u_0>0$, $2yu_1=xu_0$ and $y(u_n+u_{n+2})=xu_{n+1}$ exists exactly when $y$ divides $x$. For necessity take a sequence with smallest positive $u_0$. Subtract $\lfloor x/y\rfloor u$ from the neighboring sums, using $2u_1$ at zero. The result is an integer sequence satisfying the same equations and scaled by the fractional part of $x/y$, contradicting minimality unless this part is zero. For sufficiency use the recurrence starting at $2,x/y$.

The file checks particular rational expressions, including the divisibility equivalence in `First.Angle.symmetric` and the unequal triples in `First.Angle.exceptional`. It does not infer a recurrence or its failure from those tests. No cone limit theorem, generating-function singularity analysis or transcendence argument is included in the Lean results.

## Unresolved

The support algorithm determines exactly when a tableau exists at each width. It does not decide if the sequence of counts $b_k$ on the supported lattice satisfies a polynomial recurrence. Even a common allowed set $\{1,2\}$ is left open by this development. Large growth alone cannot rule out P-recursiveness.
