# Runs of length one or two in a three-row tableau

These seven Lean modules study [Question 16 of Tong Niu](https://arxiv.org/pdf/2610.03038#page=11). The question asks which restrictions on runs preserve polynomial recurrences. [Kauers and Zeilberger](https://arxiv.org/pdf/2006.10205#page=6) singled out two different restrictions. [Vincent Zhu](https://arxiv.org/pdf/2612.33707) treats those two infinite sets of allowed lengths. Sections 2–6 of his preprint motivate the operator, reflection, energy and logarithm calculations here. Our Lean proofs use only this repository and Lean's bundled Init.

**Scope.** The exact counting reduction, the scaling theorem for all triples of finite lists, the scalar estimates, the two-wall algebra and the formal logarithm obstruction are verified. There is no Lean proof here that the particular counting series has the required analytic expansion. The existence of a polynomial recurrence for this family is therefore left open by these modules. [Theorem statements and axiom reports](OneTwo-check.txt) give the precise scope.

OpenAI Codex generated the research, code and explanations for @Fierthraix. MIT licence. No claim of priority.

## Which sequence?

For each $n\ge0$, fill a three-row rectangle of width $n$ with $1,\ldots,3n$ in increasing row and column order. Record the row containing each successive label. A word determines its tableau since each label must be placed in the next available cell of its row. Column order is equivalent to every prefix having weakly decreasing letter counts from top to bottom. A run is a maximal nonempty string of one letter.

Use $a_n$ for the number of such words in which **every** run has length one or two. The empty word contributes one. The code uses integer-polynomial homogeneous recurrences valid on a tail, with arbitrary order and arbitrary starting index. See the [definition guide](Finite-lists.md). The three row lists contain allowed lengths.

## Exact signed walks

[SignedWalk.lean](SignedWalk.lean) encodes the gaps between successive prefix counts as $(i,j)$. A top, middle or bottom letter gives the step $(1,0),(-1,1)$ or $(0,-1)$ respectively. Moves leaving the nonnegative quadrant contribute zero. Use $S_b$ for the shift in direction $b$ together with one step in the series variable. Let $F$ count valid continuations to the origin. For each direction let $R_b$ count those starting with $b$. Then $F$ is the unit source plus the three $R_b$.

The continuation after two consecutive copies of $b$ must stop or switch, so its count is $F-R_b$. After one copy an extra copy is optional. Consequently

$$
 R_b=(S_b+S_b^2)(F-R_b).
$$

Multiplication by $1-S_b$ gives $R_b=S_bF-S_b^3F+S_b^3R_b$. Iteration takes only finitely many terms at each coefficient. The resulting weights for lengths $1,2,3,\ldots$ repeat $1,0,-1$. Their ordinary series is

$$
 r(w)=\frac{w-w^3}{1-w^3}=\frac{w+w^2}{1+w+w^2}.
$$

The proof first identifies the continuations with the existing ballot-word counts. With $m$ steps left, the remaining row sizes from top to bottom must be $z,z+i,z+i+j$, so $m=3z+2i+j$. When no nonnegative integer $z$ works, the count is zero. This also handles both walls and the empty word. Every weighted term uses an earlier time, so induction gives uniqueness.

In namespace First.OneTwo, theorems fresh_resolves, resolves_iff and origin_series show that the unique scalar solution satisfies

$$
 F(m,0,0)=
 \begin{cases}a_{m/3}& 3\mid m,\\0&3\nmid m.\end{cases}
$$

Theorems recurrence_iff and order_iff transfer recurrence and exact order bounds between the origin coefficients and the width sequence.

## Scaling all three lists

Let $d\ge1$. Multiply every length in every row list by $d$. The rows may have different lists. Zero entries and duplicates are harmless. Then the new count at width $n$ equals the original at $n/d$ if $d\mid n$, and vanishes otherwise.

Replace each letter by $d$ copies. Prefix gaps are multiplied by $d$ at block boundaries and vary linearly inside a block. Conversely every word satisfying the new lists splits uniquely into constant blocks of length $d$, since each maximal run has length divisible by $d$. Contracting them gives the inverse. The Lean proof compares the actual lists of accepted words up to permutation. It also verifies preservation of the row attached to each maximal block.

Theorems counted_perm, scaled_total, scaled_recurrence, scaled_order and scaled_minimal in First.Sizes.Scaling combine this bijection with the [sparse-sequence theorem](FiniteLists.lean). Existence of a recurrence is unchanged. If a least order exists, it is multiplied by $d$. No feasibility or positive-count assumption is needed.

Thus for **all** $d\ge1$, the common list $\{d,2d\}$ has a polynomial recurrence exactly when $\{1,2\}$ does. Theorem First.OneTwo.family_iff reduces nonrecurrence of the entire family to nonrecurrence of the signed origin sequence.

## Estimates for the Fourier symbol

[Coercive.lean](Coercive.lean) works over any linearly ordered field, using pairs of coordinates for unit complex numbers. For $t>0$ with $2(t+t^2)\le1$, let $u_j$ be any three unit inputs. Write $\lambda=1-\sum_jr(tu_j)$ and $\delta=1-3r(t)$. Theorems subcritical_mass_pos and subcritical_coercivity give $\delta>0$ for strict inequality and

$$
\operatorname{Re}\lambda \ge \delta + \frac t9\sum_j |1-u_j|^2 .
$$

For $u=q+is$ let $D=|1+tu+t^2u^2|^2$, $H=1+t+t^2$. The calculation factors $HD(r(t)-\operatorname{Re} r(tu))$ as

$$
 (1-q)\left[t(1-t+t^2)+2t^2(1-t-t^2)(1+q)\right].
$$

The bracket is at least $3t/4$ and $HD\le27/8$. At $2(t+t^2)=1$, critical_sharp proves the stronger one-direction estimate $4t(1-q)\le3-9\operatorname{Re} r(tu)$. Theorem critical_coercivity gives the convenient constant $13$ in

$$
 \sum_j|1-u_j|^2 \le 13\operatorname{Re}\lambda.
$$

Passing from scalar bounds to an operator estimate by Fourier analysis is an additional step.

## Reflection at both walls

[Reflection.lean](Reflection.lean) works over a field. Write $D(w)=1+w+w^2$ and $d_t(u)=u/D(tu)$. For a direction stopped after $n$ steps, let $C_n$ be the signed sum through degree $n$. Theorem wall_remainder proves

$$
 r(tu)-C_n(tu)=(tu)^n d_t(u) L_n(u),\qquad
 L_n(u)=\begin{cases}
 t+t^2u & n\equiv0,\\
 -t^2u & n\equiv1,\\
 -t & n\equiv2
 \end{cases}\pmod3 .
$$

This is a finite identity valid even when $|tu|>1$, subject to the nonzero denominator. The factor $L_n$ is affine. For a third multiplier $b$ with $d_t(b)\ne0$, the weights

$$
 H(u,b)=d_t(u)(u-b),\qquad A(u,v,b)=d_t(u)d_t(v)(v-u)/d_t(b)
$$

give $H(u,b)d_t(v)L_n(v)-H(v,b)d_t(u)L_n(u)+A(u,v,b)d_t(b)L_n(b)=0$. This is wall_cancel.

To preserve the symbol take $R=2-r(tu)-r(tv)$ and $p=t^2uv$. The possible scaled sums $q=t(u+v)$ solve

$$
 (R-1)q^2+[R(1+p)-1]q+R(1-p+p^2)-2+2p=0 .
$$

Theorem symbol_reflection proves equality of the symbols for any pair $(a,b)$ with the same product whose sum obeys the second-root relation. All nonzero denominator conditions are explicit.

For $xyz=1$ the wave $x^i z^{-j}$ has multipliers $x,y,z$. Its two truncated directions give the two terms in action_eq. For each even permutation combine the ordinary term, the negated term with the first two entries swapped, and two reflected terms. Theorem two_walls proves at every $(i,j)$ that the sum of these twelve contributions to the residual reduces to the six opposite-wall corrections. It requires three suitable pairs of multipliers. Selecting analytic branches and bounding the residual in a function space require separate arguments.

## From an eventual recurrence to an exact equation

[OriginEuler.lean](OriginEuler.lean) uses the same Euler action as the logarithm theorem, now centered at zero. For any integer sequence $f$ with a recurrence of span at most $r$, let $G(t)=\sum_n f_n t^n$. Over any field of characteristic zero the theorem gives an equation

$$
 \sum_{j=0}^r t^j b_j(t\,d/dt)G=0,\qquad b_0\ne0
$$

holding at every coefficient. Indeed a lag $j$ with coefficient $p(n)$ contributes $t^j p(E+j)$ where $E=t\,d/dt$. Combine terms at each lag. If the recurrence is valid only from $N$ on, take $M=N+r$ and multiply on the left by $\prod_{i=0}^{M-1}(E-i)$. This kills each of the exceptional rows and keeps the nonzero polynomial at shift zero nonzero. The Lean proof constructs the shifted polynomials and proves the identity using their actual coefficient lists.

Theorem First.OneTwo.OriginEuler.at_origin applies this to the signed walk. A recurrence for any common set $\{d,2d\}$, with $d>0$, gives a nontrivial equation at the origin of the generating series with coefficient $a_n$ at $3n$ and zero between these indices. The passage to a different center of expansion is a further analytic step.

## Formal logarithmic obstruction

[LogObstruction.lean](LogObstruction.lean) proves a result over any field of characteristic zero. Let

$$
 F=\sum_{n\ge0}\delta^n q_n(L),\qquad E(\delta^n q)=\delta^n(nq+\partial_L q)
$$

with each row a polynomial in $L$. If their degrees are unbounded, **every** equation $\sum_{j\ge0}\delta^j b_j(E)F=0$ has all $b_j=0$. Even the degrees of the $b_j$ need no uniform bound.

Choose rows whose degree $k$ strictly exceeds every earlier degree. These occur at unbounded indices $n$. The coefficient at $(n,k)$ is $b_0(n)[L^k]q_n$, since a derivative with respect to $L$ can only lower degree and earlier rows cannot contribute. Synthetic division shows a polynomial vanishing at these distinct indices must be zero. Remove that shift and repeat. See First.OneTwo.LogSeries.log_obstruction. This algebraic theorem presupposes formal coefficient identities when used in an analytic argument.

## A conditional criterion using a corner estimate

[CornerBounds.lean](CornerBounds.lean) treats three explicit candidate scalars $p,g,b$ in the basis $1,h,k,hk$, where $h,k$ are positive and $h^2=3$, $k^2=24+6h$. CornerValues lists the exact rational coordinates. Bounding each radical and their product by squaring rational endpoints gives

$$
909<1000p<910,\qquad 544<10^5g<545,\qquad147<10^6b<148.
$$

In particular $169b<2p^2$ and $13b<g$. These conclusions use the displayed algebraic data. Identifying the three scalars with an origin value, a pairing and a squared tail norm is outside the verified claim.

[LeadingTerms.lean](LeadingTerms.lean) combines the inequalities with a formal recursion. The data include a set of test objects, two distinguished elements $o,e$, functions $U,V$ and a nonzero factor $c$. At powers $3m$ and log degrees $m$, the coefficients must be $D_m(o,o)$. Suppose

$$
 D_1(x,y)=cU(x)V(y),\qquad
 D_{m+1}(x,y)=-cD_m(x,e)V(y)\quad(m\ge1).
$$

Assume $V$ is nonzero and $D_1(o,x)=D_1(x,o)$. The three energy estimates in corner_obstruction are $A^2\le169bA$, $2(U(o)-p)^2\le A$, $(g-U(e))^2\le bA$. The inequalities above force $U(o)$ and $U(e)$ to be nonzero. Symmetry gives the same for $V(o)$ and $V(e)$. Thus $D_m=(-cV(e))^{m-1}D_1$ has a nonzero origin entry at every level. The formal obstruction now applies.

This last implication is conditional. The Lean package does not construct an asymptotic expansion of the signed walk, establish the pairing identities, or pass an analytic differential equation to formal coefficients.
