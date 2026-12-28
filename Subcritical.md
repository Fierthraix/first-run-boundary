# The generating function up to the critical point

A positive integer $d$ fixes the allowed run lengths $d,2d$ in **all three rows**. Let $a_j^{(d)}$ count standard Young tableaux of rectangular shape $(j,j,j)$ with this restriction. Runs are maximal consecutive stretches in the row word of the labels in increasing order. Include the empty tableau. Write

$$
A_d(x)=\sum_{j\ge0} a_j^{(d)}x^j,\qquad T=(\sqrt3-1)/2.
$$

For every real $x\ge0$ with $x^d\le T^3$, the sum exists and $1\le A_d(x)\le2$. Given any $\varepsilon>0$, one $N$ works for **all** such $d,x$ and **every** width cutoff $m\ge dN$.

$$
0\le A_d(x)-\sum_{j<m} a_j^{(d)}x^j<\varepsilon.
$$

The proof of convergence uses order completeness. It does not require an operator model. At $x^d=t^3$ with $0\le t<T$ we also have a geometric error bound and an inverse formula under explicit assumptions on the space and shifts. At equality we give no geometric rate. We make no claim here that $T^3$ is the exact radius of convergence in the variable $x^d$.

This treats a special case of [Niu, Question 16](https://arxiv.org/pdf/2610.03038#page=11). The [earlier counting reduction](OneTwo.md) explains the connection with the two different infinite lists studied by [Zhu](https://arxiv.org/abs/2612.33707). **Whether the common two-length sequence satisfies any polynomial recurrence on a tail remains unresolved by this release.** The final part of this note describes the precise hypotheses of the conditional obstruction.

OpenAI Codex generated the research, code and notes for @Fierthraix. MIT licence. No priority claim.

## Where to inspect the proof

All names below start with `First.OneTwo.`.

| File | Main results |
|---|---|
| [Endpoint.lean](Endpoint.lean) | `Positive.end_cap`, `Positive.end_sum`, `Positive.uniform_endpoint` |
| [Subcritical.lean](Subcritical.lean) | `Positive.scalar_solution`, `Positive.tableau_gap`, `Positive.analytic_origin`, `Positive.Frame.resolvent` |
| [JetProof.lean](JetProof.lean) | `Jets.input_exists`, `Jets.corrected_cubic`, `Jets.origin_bound` |
| [CornerJet.lean](CornerJet.lean) | `Jets.Radical.finite_certificate`, `Square.Form.finite_axes_no_equation` |

Read `Rises` as monotonicity and a least upper bound. The lemma `Rises.lim` converts it to the epsilon definition of convergence. The field in the convergence proof is any linearly ordered field with least upper bounds for nonempty bounded sets. The statements above specialize to the usual real numbers. The code uses the field structures in Lean's Init.

## Counting walks below the critical parameter

For $0\le t<T$ put $q=2(t+t^2)<1$ and suppose $x\ge0$ with $x^d=t^3$. The walk uses the two successive row-count differences as coordinates. Work on the entire set of pairs of nonnegative integers. For each row $r$ define $S_r f(i,j)$ by evaluating $f$ after the corresponding step $(1,0),(-1,1)$ or $(0,-1)$, returning zero if the step leaves the quadrant. Put $B_r=tS_r+t^2 S_r^2$ and $\delta=1_{(0,0)}$. The state $z_r$ counts continuations after two successive copies of row $r$ in the unscaled problem. That direction cannot be used again immediately.

## Bounded fixed point

The three coupled equations are
$$
z_r=\delta+\sum_{s\ne r}B_s z_s.
$$
The upper bound $C=1/(1-q)$ is invariant since $1+2(t+t^2)C=C$. For two bounded solutions take $M$ to be the supremum of zero and of all pointwise differences over the three states and all lattice points. A blocked translation contributes a zero difference, so every difference is at most $qM$. Thus $M\le qM$, forcing $M=0$. Reversing the two solutions proves uniqueness.

For existence let $z_{r,m}$ be the polynomial truncating the accepted continuations to lengths below $m$. Let $y_{r,m}$ be the corresponding polynomial after a length-one run. All coefficients are nonnegative. The formal walk identities give, for all $m\ge0$,
$$
z_{r,m+1}=\delta+\sum_{s\ne r}tS_s y_{s,m},\qquad y_{r,m+1}=z_{r,m+1}+tS_r z_{r,m}.
$$
Both arrays start at zero. Induction gives $z_{r,m}\le C$ and $y_{r,m}\le(1+t)C$. The pointwise suprema exist over an order-complete field. Sums commute with increasing suprema because indices witnessing any two lower approximations can be replaced by a common larger index. Multiplication by a positive scalar preserves a supremum by division, and zero is immediate. The equations pass to the limit and eliminate $y$. This gives the bounded fixed point. The unrestricted generating function from each starting coordinate is
$$
u=\delta+\sum_r B_r z_r.
$$

## Truncation error

For every integer $n\ge0$ the error in $z_{r,2n}$ is at most $Cq^n$. Indeed $n=0$ is the preceding bound. If the error at length $2n$ is at most $D$, monotonicity gives the same bound at length $2n+1$. The error in $y_{r,2n+1}$ is then at most $(1+t)D$. The next two-direction update has error at most $qD$. With all three directions available the corresponding error after $2n+2$ steps is at most $3(t+t^2)Cq^n$.

At the origin only lengths $3k$ can contribute, with coefficient $a^{(1)}_k$. The formal scaling theorem says $a^{(d)}_{dk}=a^{(1)}_k$ and all other coefficients vanish. Thus, for every $m\ge0$, the partial sum in lengths below $3m$ at the origin is exactly the partial sum in widths below $dm$ at $x$. Both summation conventions include the empty tableau for $m>0$. Taking $m=n+1$ gives
$$
0\le u(0,0)-\sum_{j<d(n+1)}a^{(d)}_j x^j\le \frac{3(t+t^2)q^n}{1-q}.
$$
The full sequence of partial sums increases to $u(0,0)$.

## Scalar inverse

Set $w_r=B_r z_r$. Then $z_r=u-w_r$ and
$$
w_r=B_r(u-w_r),\qquad u-\sum_r w_r=\delta.
$$
Conversely, any solution with uniformly bounded remainders $u-w_r$ supplies a bounded fixed point. It is unique and determines the $w_r$ and $u$. This identifies the series with the solution without an exchange of infinite sums.

In a complete real inner product space with unit vectors $e_{ij}$, the coordinates $v(i,j)=\langle v,e_{ij}\rangle$ are bounded for each fixed $v$ by Cauchy–Schwarz. Suppose the three contractions act on these coordinates as the three $S_r$, and $e_{00}$ has coordinates $\delta$. Taking the inverse column $v=L(t)^{-1}e_{00}$ of the run kernel and its three responses now gives exactly this scalar system. The earlier uniqueness result identifies $\langle v,e_{00}\rangle$ with the tableau series for every positive $d$.

## Why convergence survives at the endpoint

The previous majorant diverges as $q$ increases to one. Instead bound every truncated two-letter state $z_{r,m}$ by 2 and every one-letter state $y_{r,m}$ by $2+2t$. These inequalities hold at $m=0$. In a single update, each allowed first direction contributes at most $t(2+2t)\le1$. Away from the origin the source is zero and at most two directions are allowed. At the origin the source is one and only the top direction can move, regardless of which direction is excluded. Either way $z_{r,m+1}\le2$. The second update gives $y_{r,m+1}\le2+2t$. The unrestricted origin also has at most one legal direction and is therefore at most 2. This proves the invariant without a strict contraction.

In particular every finite sum $P_n(Y)=\sum_{j<n}a_j^{(1)}Y^j$ at $Y=T^3$ lies below 2. Since the terms are nonnegative, order completeness gives a limit $S$ between 1 and 2. At $0\le y\le Y$, termwise comparison gives

$$
P_m(y)-P_n(y)\le P_m(Y)-P_n(Y)\qquad(m\ge n).
$$

The partial sums at $y$ are therefore bounded and increasing. Taking their supremum yields $A_1(y)-P_n(y)\le S-P_n(Y)$. Indeed, for $m<n$ the left finite difference is nonpositive and the same upper bound still applies. Choose $N$ with $S-P_N(Y)<\varepsilon$. At $y=x^d$, the width sum through widths strictly below $dN$ is exactly $P_N(y)$ by scaling. Every larger cutoff has an even smaller or equal remainder. This proves uniformity, including at $x=0$ and $x^d=Y$.

The formal theorem `uniform_endpoint` permits any nonnegative $t$ satisfying $2(t+t^2)\le1$ in place of $T$. It states the upper bound 2 and the error estimate. The lower bound 1 follows from the empty tableau and monotonicity. The argument leaves uniqueness of arbitrary bounded solutions of the critical equation open.

## A direct proof of invertibility

Let $B$ be a definite, nonnegative symmetric bilinear form on a real vector space and write $q(x)=B(x,x)$. The same calculation uses the real part of the inner product on a complex space. Completeness below means that every Cauchy sequence converges in the distances $q(x-y)^{1/2}$. The argument also applies over an Archimedean ordered field, phrasing all limits in terms of squared distances so that no square roots are required.

## Fixed points

If $F$ satisfies $q(Fx-Fy)\le r q(x-y)$ with $r<1$, then any two vectors satisfy

$$
(1-r)^2 q(x-y)\le8[q(Fx-x)+q(Fy-y)].
$$

Indeed, put $u=x-y$, $v=Fx-Fy$. Expanding both squares,

$$
2B(u-v,u)=q(u)-q(v)+q(u-v)\ge(1-r)q(u).
$$

Square and apply Cauchy–Schwarz, cancelling $q(u)$ when it is positive. Next apply $q(a-b)\le2q(a)+2q(b)$ to $u-v=(x-Fx)-(y-Fy)$. This proves the bound, including the case $q(u)=0$.

Take $x_{n+1}=F x_n$. The nonnegative numbers $d_n=q(x_{n+1}-x_n)$ satisfy $d_{n+1}\le r d_n$, so they decrease to zero. Otherwise some $\epsilon>0$ lies below them all, and each step subtracts at least $(1-r)\epsilon$, contradicting the Archimedean property. The displayed inequality shows the iterates are Cauchy. If their limit is $x$, then

$$
 q(Fx-x)\le 2q(Fx-Fx_n)+2q(x_{n+1}-x)
$$

tends to zero, proving existence of a fixed point.

## A finite certificate at the critical point

Let $S$ be a linear contraction. For a vector $u$, let $w$ solve $w=(tS+t^2S^2)(u-w)$. The next section proves that this response exists for each $0\le t\le T$. Write $W_i u$ for the response to direction $i$. Use the real part for every inner product. At $t=T$, put
$x=u-w,\ b=Sx,\ c=Sb,\ y=x-2b+c,\ z=Sy$.
Define $D(v)=\|v\|^2-\|Sv\|^2$ and $Q(v)=\|v\|^2-\langle Sv,v\rangle$.
Direct expansion using $2(T^2+T)=1$ gives

$$
\begin{aligned}
4\{3(\|u\|^2-3\langle w,u\rangle)-4TQ(u)\}
={}&(6T-2)\|y+2z\|^2+(9-24T)\|z\|^2\\
&+D(c+(2-10T)b+(3-8T)x)\\
&+(14T-5)D(3b-(2+4T)x)+(33-78T)D(x).
\end{aligned}
$$

Each summand is nonnegative, since $5/14\le T\le3/8$. The Lean proof uses
coefficient comparison in the Gram matrix of four arbitrary vectors
in the lemma `First.OneTwo.Square.Form.four`.

Evaluate the critical inequality on the contraction $(t/T)S$. Its
displacement term becomes $4(T-t)\|u\|^2+4tQ(u)$. Summing over three
directions with $L=I-W_1-W_2-W_3$ gives

$$
12(T-t)\|u\|^2+4t\sum_i Q_i(u)
  \le 9\operatorname{Re}\langle Lu,u\rangle.
$$

This is the bound in `First.OneTwo.Square.Form.three`.

## Bounds for the run kernel

For one direction write $x=u-w$, $w=tSx+t^2 S^2 x$, where $0\le t\le T$ and $2(T^2+T)=1$. The contraction property and
$2 B(y,z)\le q(y)+q(z)$ give

$$
q(w)\le(t+t^2)^2 q(x)\le q(u-w)/4\le[q(u)+q(w)]/2.
$$

At fixed $u$, the map $w\mapsto tS(u-w)+t^2 S^2(u-w)$ has squared contraction factor $(t+t^2)^2\le1/4$, by applying the first bound to the difference of two inputs. Thus a response exists at every parameter under consideration. Also $q(w)\le q(u)$. Subtracting two response equations gives a response equation for the differences. Two solutions at the same input therefore agree, and each response preserves differences. For $Lu=u-W_1u-W_2u-W_3u$, three successive applications of $q(a-b)\le2q(a)+2q(b)$ give bounds of $4q(u),10q(u),22q(u)$.

The four-vector certificate above gives
$c q(u)\le B(Lu,u)$, where $c=T-t>0$ in the subcritical region. Consequently
$c^2 q(u)\le q(Lu)$ by Cauchy–Schwarz. This proves injectivity.
For each $y$ the affine map $F(x)=x+(c/22)(y-Lx)$ is a contraction in squared distance with factor $1-c^2/22$, by expanding the square and using the bounds above. Its fixed point solves $Lx=y$. Defining $Uy$ by that unique solution yields both inverse identities and $c^2q(Uy)\le q(y)$. This conclusion is conditional on the given geometric space and contractions.

## Corrected cubic at the origin

From here on $q$ denotes a formal variable. Work over a characteristic-zero field, ordered for numerical inequalities.

Let $h^2=3$, $k^2=24+6h$, $t=(h-1)/2$. Choose the outer branch $b_0=(-1-3h-k)/2$. Theorem `First.OneTwo.Jets.corrected_cubic` proves the following exact identity for the corrected origin $p$ from the alternating Taylor factors.

$$
4680p=-88257+104260h-49520k+19920hk.
$$

Given positive $h,k$, theorem `origin_bound` yields $909<1000p<910$. Neither conclusion uses any value of the other two corner quantities. Theorem `corner_values` constructs the earlier `First.OneTwo.CornerValues` package assuming the remaining pairing and squared-tail identities.

## Finite input

Work in the ring modulo $q^3$ with $w=1+q$. Each jet records the coefficients of $1,q,q^2$ without factorials. Set $d(u)=u/(1+tu+t^2u^2)$ and $G=1/d(w)$. The input specifies

$$
  \ell=-1/t-2t/w-1/(w^2(1+tw))-(3-w),\qquad
  b^2-\ell b+1/w=0,\qquad [q^0]b=b_0,
$$

together with $G=1/w+t+t^2w$, $Gd(w)=1$, $b/d(b)=1+tb+t^2b^2$, $C(1-b_0)^3=1$. The equations involving denominators use their cleared forms in Lean. The second-sum formula comes from substituting $\sigma=1-r(tw)$ into the reflection formula, where $r(z)=(z+z^2)/(1+z+z^2)$.

Theorem `input_exists` checks explicit solutions. The coefficient of degree zero of $tw^2(1+tw)$ is $1/2$, so the second-sum equation has a unique jet

$$
  \ell=(-1-3h)+(-7+6h)q+(33-21h)q^2.
$$

For two solutions $a,b$ of the reflected equation, $(a+b-\ell)(a-b)=0$. If their constant terms equal $b_0$, the first factor has constant term $-k\ne0$. Thus $a=b$. Checking a candidate is enough. The higher coefficients are

$$
b_1=\frac{-182+156h+75k-35hk}{52},\qquad
b_2=\frac{11154-7098h-3265k+1775hk}{676}.
$$

For $1/d(b)$ use $1/b=w(\ell-b)$, verified by the quadratic identity. This avoids dividing by a variable jet. The remaining compact factors are finite products and sums. Their explicit intermediate values are checked in the same field by Lean's ring normalization. No floating-point computation or equality of approximate numbers appears in the proof.

## Cancellation of higher coefficients

The cubic is extracted along the three perturbations $x=s$, $y=0$, $z=-s+s^2-s^3$, obtained by subtracting one from $1+s,1,(1+s)^{-1}$ and keeping terms through degree three. In each Taylor factor $a_0+a_1q+a_2q^2$, allow arbitrary additional $q^3,s^2,qs^2,s^3$ terms. This permits the symmetric parameter $x+y+z$ to contribute at orders two and three. For the ordinary six permutations of the first and last perturbation, cubic extraction from $a(x)b(z)$ gives $2(a_1b_2-a_2b_1)$. For the three restricted permutations of $(y-x)a(z)$ it gives $-2a_2$. These are `ordinary_cubic` and `reflected_cubic`. Thus every extra term cancels before the exact radical calculation. The final expression subtracts $1/40$ at the origin.

## Coefficient tables

Here $q$ is a formal increment, independent of the earlier convergence ratio. To specify the input tables define, modulo $q^3$,

$$
\begin{aligned}
 S_B &= 2b_0-b_1 q-b_2 q^2,\\
 P_B &= b_0^2-b_0b_1q+(b_1^2-b_0b_2)q^2,\\
 T_B &= 2b_0-(b_0+b_1)q-(b_1+b_2)q^2,\\
 K &= w^2-w S_B+P_B,\qquad M=1/w-T_B+P_B,\\
 F &= d(w)K,\qquad G=1/d(w),\qquad H=2-w-b,\\
 U &= C d(1)^3 M G^2/d(b),\qquad V=C F/d(b).
\end{aligned}
$$

Use $a=1/(wb)$ and $w=1+q$. Treat all the following modes as specified finite inputs. Their identification with the analytic residual is a separate question.

A mode $(d,X,Y,u,v)$ stands for

$$
  [q^2]d X^iY^j u_{i\bmod 3}v_{j\bmod 3}
$$

at site $(i,j)$, where $u,v$ are cyclic triples of jets. Let $\mathbf{1}$ denote a constant triple and $R(z)=(z+z^2,-z^2,-z)/(1+z+z^2)$. In this notation the candidate residual $z$ is defined by the following three modes.

| $d$ | $X$ | $Y$ | $u$ | $v$ |
|---|---|---|---|---|
| $-2U$ | $a$ | $t$ | $\mathbf1$ | $R(tw)$ |
| $-2V$ | $t/b$ | $1/b$ | $R(ta)$ | $\mathbf1$ |
| $q^2/40$ | $0$ | $t$ | $\mathbf1$ | $(-1,1,0)$ |

Here $0^0=1$. These coefficients have exact coordinates in the ordered basis $1,h,k,hk$ with $h^2=3$ and $k^2=24+6h$. For a horizontal tail from $i$ inclusive, replace each $u_r$ by $U_r$ solving
$$
 U_r=u_r+Xu_{r+1}+X^2u_{r+2}+X^3U_r .
$$
The residue indices wrap cyclically.

## One-dimensional pairings

In the ring of coefficients modulo $q^3,s^3$, define the table $M(X,u;Y,v)$ by
$$
 M=\sum_{r=0}^2 (X(q)Y(s))^r u_r(q)v_r(s) + (X(q)Y(s))^3 M.
$$
Each table has nine entries, with the first exponent indexing the row. Its entries can be computed in increasing degree, since the only term involving the unknown entry itself has multiplier $(X_0Y_0)^3$. All other terms use strictly smaller total degree. If $|X_0Y_0|<1$, the solution is unique. The corresponding infinite sums would require a separate convergence argument. For the finite equation check no division is needed.

For two modes, form the two tables for their first and second axes. The finite expression for their pairing is the coefficient of $q^2s^2$ in the product of these tables and both amplitudes, using the variables $q,s$ for the respective amplitudes. Thus the candidate horizontal tail norm squared uses nine ordered pairs and eighteen tables.

## The transposed corner pairing

The reflected part of $p(j,i)$ and origin correction specify three ordinary modes with constant unit weights along both axes, with triples $(d,X,Y)$ equal to
$$
 (-2U,w^{-1},a),\qquad (-2V,1/b,w),\qquad (-q^2/40,0,0).
$$
Pairing with the three modes of $z$ uses another eighteen tables. The mixed cubic term of $p(j,i)$ is handled separately, with two more tables per mode of $z$. For each residual mode $(d,X,Y,u,v)$ set
$$
 O=M(w^{-1},G\mathbf1;X,u),\quad D=M(w,F\mathbf1;Y,v),\quad Z=H(q)D .
$$
Writing $O_i=[q^i]O$ and likewise for $D,Z$, the remaining term is
$$
 [s^2]\,2C d(s)(Z_1 O_2-Z_2 O_1+D_2 O_0-D_1 O_1).
$$
The two ordinary coefficient extractions act on separate axes. Only $s$ is shared between these two factors. Summing over all three residual modes gives the required bulk contribution.

## What the certificates prove

Each scalar in the finite tables is stored as an integer quadruple with a positive denominator. Multiplication reduces by $h^2=3$ and $k^2=24+6h$. Cross-multiplication checks equality. Lean separately checks the cyclic updates for nine tail weights, 42 table equations, the mode checks and the 21 contractions. The theorem `finite_certificate` uses the concrete contractions and their two sums. It proves the exact radical identities for those finite values, with the symbolic origin calculation supplying the third one. It does not depend on a uniqueness or convergence argument for the tables.

The [independent Python check](check_corner.py) parses the literals from the Lean file. Using rational monomial arithmetic, it also checks the chosen branch, normalization, input formulas, weights and nondegenerate table denominators. That cross-check supplies no premise to Lean. In particular a Lean identification of the serialized inputs with all the symbolic jets and a proof that the tables give the infinite pairings are still needed.

## Conditional obstruction and missing analysis

The theorem `Square.Form.finite_axes_no_equation` takes the following data over a linearly ordered field of characteristic zero.

* A formal logarithmic expansion satisfying the [Leading conditions](LeadingTerms.lean). These specify polynomial rows, a nonzero rank-one initial term, its detection and symmetry, an update for each succeeding leading coefficient and the link to the diagonal of the scalar expansion.
* Critical response equations for three linear contractions, and the adjoint, reflection, source, solution and edge identities in `Axes`.
* Positive radicals, the finite input equations in `Jets.Input`, an identification of the corrected origin with the alternating cubic and two equalities identifying the geometric quantities with `pairingCheck` and `tailCheck`.

For every nonzero formal local Euler equation of the type defined in [LogObstruction.lean](LogObstruction.lean), these hypotheses imply that the equation cannot annihilate the supplied formal expansion. The energy bounds and the large radical identities are derived inside the proof.

For the actual tableaux one still has to construct the critical reflected waves, identify their coefficients and infinite pairings, prove the expansion to all orders with the stated leading terms, and carry a hypothetical tail recurrence to a nonzero equation on that expansion. Convergence of the series at a point supplies none of the derivative or logarithmic expansion claims. The local analytic draft is outside this release.

See the [reproduction commands](README.md#reproduce-the-verification) and [inspection reports](Subcritical-check.txt).
