# A test for polynomial recurrences at a logarithmic singularity

**Status.** This is a verified reduction for one family in [Tong Niu's Question 16, page 11](https://arxiv.org/pdf/2610.03038#page=11). Whether the family actually fails to satisfy a recurrence remains unresolved here. The proofs below also give a general theorem about nonnegative series, an exact invariance result for coefficient fields and explicit infinite sums. OpenAI Codex generated the research, code and exposition for @Fierthraix. MIT licence. No priority claim.

## The problem and the conclusion

For an integer $d\ge1$, let $a_n^{(d)}$ count standard Young tableaux of rectangular shape $(n,n,n)$, with every maximal run in each row of length $d$ or $2d$. A run is a maximal interval of consecutive labels all lying in the same row. Count the empty tableau once. In the statement below $C$ is **any** field of characteristic zero and $r,N$ are arbitrary nonnegative integers. The desired conclusion is that for every $q_0,\ldots,q_r\in C[X]$ with at least one nonzero coefficient, there exists $n\ge N$ such that
$$
\sum_{j=0}^r q_j(n)a_{n+j}^{(d)}\ne0.
$$
The order may be zero. Zero polynomials at either end are allowed. The field $C$ can differ from the complete ordered field used for estimates. In Lean the coefficients are lists in ascending powers, with a separate list for each shift. The witness of nontriviality is explicitly restricted to $0\le j\le r$.

There are two ways to use this release.

* `Transfer.family_test` gives the conclusion if the ordinary scalar series has the expansion described below with unbounded logarithmic degree.
* `Transfer.Walk.test` gives the same conclusion from a factorization in a neighborhood of the endpoint and identifications of its critical columns. It derives the scalar expansion and its unbounded degrees. **Constructing this factorization and checking those identifications for the walk are outstanding.**

All names in this guide start with `First.OneTwo.` unless indicated otherwise. The [counting and scaling proof](OneTwo.md) shows that $a_{dn}^{(d)}=a_n^{(1)}$ and all intermediate entries vanish. The proof there transfers recurrences in both directions. Hence it suffices to study the series
$$
F(t)=\sum_{n\ge0} a_n^{(1)} t^{3n}.
$$
This is the origin series of `fresh`. Degrees outside multiples of three vanish. The [endpoint theorem](Subcritical.md) bounds $F(T)$ by 2 at $T=(\sqrt3-1)/2$. The new theorems `Transfer.counts_exist` and `Transfer.counts_widths` connect its sum near $T$ to the width series at $x^d=(T-y)^3$ for $x\ge0$ and $y$ small and positive.

## A general scalar theorem

Let $f_i$ be nonnegative integers indexed by $i\ge0$. Suppose $\sum_i f_i T^i$ has bounded finite sums at some $T>0$. Put $G(y)=\sum_i f_i(T-y)^i$ for $0<y<T$. Suppose that for every nonnegative integer $N$,
$$
G(y)=\sum_{i=0}^N y^i P_i(L(y))+o(y^N),\qquad y\downarrow0,
$$
where the same polynomials $P_i$ are used at every truncation. Assume that for every $D$ some $P_i$ has a nonzero coefficient in degree $>D$. For positive $x,y$ assume
$$
 y(L(y)-L(x))\ge y-x,\qquad x(L(y)-L(x))\le y-x.
$$
These are the usual inequalities for $L(y)=\log y$. Values away from the positive half-line are irrelevant. Then $(f_i)$ has no eventual polynomial recurrence. This is `Transfer.scalar_test` together with `Transfer.field_failure`. Lean takes the ordered field to be order complete and of characteristic zero. `Rises` specifies a nondecreasing sequence and its supremum. `Near` means throughout some sufficiently small punctured right neighborhood of zero.

### 1. Descending the coefficients

[MomentEquation.lean](MomentEquation.lean) proves `Transfer.fieldAtMost_iff` for any integer sequence and fixed order bound. Shift the forward recurrence so the last nonzero shift becomes the current term. Its multiplier is nonzero at arbitrarily large indices by the polynomial root bound. Expand the finitely many field coefficients as weights on integer expressions $R_i(m)=p_i(m)f_m+g_i(m)$, where $g_i$ uses only the preceding $r$ indices. Suppose $\sum_i w_i R_i=0$ on the given tail. If $R_1(s)\ne0$ there, eliminate the first row by replacing each other row with
$$
R_1(s)R_i(m)-R_i(s)R_1(m).
$$
The new weighted sum is zero, its leading multiplier is the old one times the nonzero integer $R_1(s)$, and one row has disappeared. If $R_1$ vanishes throughout the tail, it either supplies an integer recurrence itself or its leading multiplier eventually vanishes and the row can be dropped. Induction gives an integer recurrence with no increase in order. The converse shifts integer polynomials into forward form and casts coefficients into $C$. In particular the minimum order, whenever it exists, is independent of $C$.

### 2. Convergent moment equations

Write $M_k(x)=\sum_i f_i i^k x^i$, taking $0^0=1$. For $0\le x<T$ one has $i x^i\le x T^i/(T-x)$ by induction on $i$. Applying this successively through intermediate radii between $x$ and $T$ bounds $i^k x^i$ by a constant times $T^i$. Hence every $M_k$ exists in the interior.

The earlier [origin equation](OriginEuler.lean) converts an integer recurrence on a tail to a coefficient identity
$$
\sum_{j=0}^r X^j b_j(E)\sum_i f_i X^i=0,\qquad E=X\,d/dX,\quad b_0\ne0,
$$
with finitely many polynomial rows $b_j$. The parameter $r$ here bounds the powers in this identity. It need not equal the original recurrence order. `Transfer.combo_zero` proves the resulting equation on actual sums by splitting signed finite combinations into differences of increasing sums. No interchange of arbitrary series is involved.

Set $A_k(y)=y^k M_k(T-y)$. Choose $m$ larger than the degrees of all nonzero $b_j$. Multiplication by $y^m$ gives $\sum_{k<m}p_k(y)A_k(y)=0$ with
$$
p_k(y)=y^{m-k}\sum_j [Z^k]b_j(Z)(T-y)^j.
$$
Some $p_k(T)$ is nonzero since $b_0\ne0$ and $T>0$. Evaluating these polynomials at $T$ uses no asymptotics there.

### 3. Recovering moments without differentiating errors

[AsymptoticScale.lean](AsymptoticScale.lean) and [LogTransfer.lean](LogTransfer.lean) prove the passage from $A_0$ to every $A_k$. The secant inequalities give $L(y)\to-\infty$ by applying the upper bound at $y=x/2$ and using completeness. They also give $yL(y)^j\to0$ for every fixed $j$. For $s=\pm1$, $z=y(1+s y^M)$ and $0\le N<M$, the error in $y^{-M}(L(z)-L(y))$ relative to $s$ is $O(y^M)$. The error is $o(y^N)$ even after multiplication by a fixed power of $L(y)$. Expanding finite products proves for every polynomial model $P$ in $y,L$ that
$$
y^{-M}(P(z)-P(y))=sDP(y)+o(y^N),\qquad
D(y^iL^j)=i y^i L^j+j y^i L^{j-1},
$$
with zero second term at $j=0$.

For $x=T-y$ and $h=y^{M+1}$, compare individual monomials by the two secants. Nonnegative coefficients give
$$
x(M_k(x)-M_k(x-h))\le h M_{k+1}(x)\le x(M_k(x+h)-M_k(x)).
$$
Suppose $A_k=P+o(y^{N+M})$. Substitute $M_k(T-z)=A_k(z)/z^k$ in the comparison. After rescaling, both bounds for $A_{k+1}$ are
$$
 (T-y)\big(kP(y)-DP(y)\big)+o(y^N).
$$
Indeed $z/y\to1$, the errors at $z,y$ are divided by $y^M$ and the factor $(1+s y^M)^k$ contributes the $kP$ term. Taking $M=N+1$ needs precision $2N+1$ at the preceding step. This works for each finite number of steps because the input gives all orders. An ordinary little-o estimate alone would not justify differentiating its remainder.

### 4. The contradiction

Take any record $(n,d)$, meaning that $P_n$ has degree $d$ and all earlier polynomials have degree $<d$. Let $c=[Z^d]P_n(Z)\ne0$. Such $n$ are unbounded. Multiplication by $y$ cannot contribute to this record, and $D$ multiplies its coefficient by $n$. Step 3 therefore gives the coefficient
$$
 c(-T)^k n(n-1)\cdots(n-k+1)
$$
in $A_k$, with the empty product equal to one. The predicate `Tracks` records the earlier lower-degree rows and the leading normalized limit. These coefficients are unique because a polynomial tending to zero as its argument tends to $-\infty$ vanishes identically, and $y L^j\to0$ at every fixed degree.

The equation forces $\sum_{k<m}p_k(0)(-T)^k n^{\underline{k}}=0$ for unbounded $n$. This polynomial is identically zero. Successive evaluation at $0,1,\ldots,m-1$ gives a triangular system with nonzero diagonal, hence $p_k(0)=0$ for every $k$. Divide the equation by $y$ and repeat, decreasing the degree bound at each step. All $p_k$ vanish, contradicting the nonzero evaluation at $T$.

## The two infinite sums

The arrays used here are explicit algebraic expressions. The [finite formulas](Subcritical.md) specify their modes and all their entries. Let $h,k>0$ satisfy $h^2=3$ and $k^2=24+6h$. Put $p(j,i)=$ `Corner.transpose h k i j` and $z(i,j)=$ `Corner.residual h k i j`. [CornerSums.lean](CornerSums.lean) proves `Corner.bounds` with no additional hypotheses on the tables, the tails or any of the sums. Define
$$
\tau(i,j)=\lim_{m\to\infty}\sum_{s<m}z(i+s,j),\qquad
b=\lim_{n\to\infty}\sum_{i,j<n}\tau(i,j)^2,\qquad
g=\lim_{n\to\infty}\sum_{i,j<n}p(j,i)z(i,j).
$$
All these limits exist in the specified order and
$$
0.909<p(0,0)<0.910,\quad 0.00544<g<0.00545,\quad 0.000147<b<0.000148.
$$

Each basic axis is a sequence $X^i U_{i\bmod3}$ in polynomials truncated after degree two. Its finite sums satisfy $S_{n+3}=S_3+X^3 S_n$. For products on one axis, keep two independent variables and use multiplier $X^3\otimes Y^3$. The constant terms of the relevant multipliers have absolute value below one. Successive coefficient equations are triangular, ordered by total degree. The scalar fact needed at every stage is that $v_{n+3}=c_n+r v_n$ converges to $v$ when $c_n\to c$, $|r|<1$ and $v=c+rv$. Iterating in each of the three residue classes bounds the old error by a geometrically decreasing term and the new errors by a geometric series times their eventual bound. This proves convergence through all $n$.

The encoded tables solve exactly these equations. For each fixed starting site, the cyclic equations for the tail weights give the corresponding shifted sums. At finite rectangular cutoffs the pairings separate into products of the two one-axis sums. Taking equal side lengths tending to infinity and extracting the indicated coefficients proves the displayed limits. No unrestricted interchange of infinite sums is needed. The one-step difference of two consecutive tails is $z(i,j)$.

The independent [finite check](check_transfer.py) uses exact rational arithmetic and outward enclosures for the radicals. The mixed sum is positive for side 2, negative for side 4 and positive again for side 8. This illustrates the danger of inferring its limiting sign from a small square. The check supplies no premise to Lean.

## Why the operator test suffices

This section explains [EndpointTest.lean](EndpointTest.lean), [Inversion.lean](Inversion.lean) and [WalkTest.lean](WalkTest.lean). All operator claims below have the hypotheses in `Transfer.KernelData`, `Transfer.Walk`, `Walk.LocalFactors` and `Walk.Critical` within the transfer namespace. We give the argument in real inner-product notation. Lean states the needed pairing identities directly.

### Below the endpoint

Take $t=T-y$ for small positive $y$. Let $S_i$ be the three quadrant shifts from [the walk](OneTwo.md), acting on a complete space $V$. Let $J$ reflect the two coordinates. The embedding of a test space $X$ into $V$ preserves the tested linear operations and takes $o$ to the unit vector at the origin, fixed by $J$. The reflected pairing $\langle u,Jv\rangle$ is symmetric. Under this pairing top and bottom are adjoint shifts and middle is self-adjoint. The three contractions have responses
$$
 W_i u=(t S_i+t^2 S_i^2)(u-W_i u),\qquad D_y=I-\sum_i W_i.
$$
For an opposite pair $i,j$ the two expressions $\langle W_i u,J(v-W_jv)\rangle$ and $\langle u-W_i u,J W_j v\rangle$ coincide by moving the one-step and two-step terms across. Cancelling the common term proves the same reflected adjoint relation for the responses. Hence $D_y$ is symmetric for this pairing.

The earlier frame theorem produces the inverse and identifies its origin with $F(t)$. Applying the symmetry identity to the two inverse images gives the symmetric scalar family
$$
 G(x,z,y)=\langle D_y^{-1}z,Jx\rangle=\langle z,JD_y^{-1}x\rangle,
$$
where the embedding is suppressed. Its second argument is linear.

Suppose there are operators $A_y:X\to V$ and $H_y:X\to X$ with $D_y A_y=H_y$. For every sufficiently small $y$ and every $z$ assume there exists $u$ with $H_y u=z$ and $\|A_y u\|^2\le C\,s(z)^2$ for one uniform nonnegative $C$ and nonnegative size function $s$. Then $\|D_y^{-1}z\|^2$ has that same bound. Thus for each fixed $x$, $|G(x,z,y)|\le C_x s(z)$ uniformly in $z,y$.

### Division with controlled errors

Suppose $\langle A_y z,Jx\rangle$ and $H_y z$ have coefficient arrays $A_{n,q}(x,z)$ and $H_{n,q}z$ in $y^n L(y)^q$. The operator named $H$ here is the field `T` in `KernelData`. Only $q=0,1$ occur and $n\ge3q$. For each fixed test and each $N$ the errors through order $N$, multiplied by any fixed power of $L$, must be $o(y^N)$. Use the absolute value for a scalar and $s$ for a column. An extra order and the subpower growth of $L$ allow these weights in the usual norm setting. Assume the constant $H_{0,0}$ has a two-sided inverse $S$ on tests. The columns and the tested rows take zero input to zero.

Lean constructs $R_{n,d}$ by solving the finite convolution equation
$$
 \sum_{j=0}^n\sum_{q=0}^d R_{n-j,d-q}(x,H_{j,q}z)=A_{n,d}(x,z).
$$
At $j=0$ only $q=0$ survives. Insert $S z$ and use induction on $n$. This also gives $R_{n,d}=0$ for $n<3d$. No coefficients of the inverse are input.

For the actual function use $G(x,H_y u,y)=\langle A_y u,Jx\rangle$. The uniform tested bound controls the error when replacing $H_y u$ by its truncation. Set $u=S z$. The sole power-zero term on the left is $G(x,z,y)$. Every other term has the form $y^j L^q G(x,H_{j,q}S z,y)$ with $1\le j\le N$. Inductively replace each of these finitely many functions through order $N-j$. The weighted error bound absorbs the factor $L^q$. Finite triangular reindexing gives exactly the coefficients above through order $N$. This proves the expansion of $G$ for every fixed pair of tests. Uniqueness transfers its symmetry and scalar linearity to the coefficients.

### The first logarithm and its repetitions

Assume $H_{3,1}z=c W(z)e$ and $A_{3,1}(x,z)=c P(x)W(z)$ with $c\ne0$ and $W$ nonzero on some test. Define
$$
 U(x)=P(x)-A_{0,0}(x,S e),\quad V(z)=W(S z),\quad D_m=R_{3m,m}.
$$
Here $D_m$ denotes a coefficient, distinct from the walk operator $D_y$. The support bound leaves just the constant and $(3,1)$ terms on the leading diagonal. They give
$$
 D_1(x,z)=c U(x)V(z),\qquad
 D_{m+1}(x,z)=-c D_m(x,e)V(z)\quad(m\ge1).
$$
If $U(o)$ and $U(e)$ are nonzero, symmetry at $o$ implies $V(o)\ne0$ and then $V(e)\ne0$. Indeed $V$ is nonzero somewhere by invertibility of $H_{0,0}$, and $U(o)V(z)=U(z)V(o)$. Thus $D_m(o,o)\ne0$ for every $m\ge1$. This gives the required unbounded logarithmic degrees.

### How the corner enters

Use the endpoint operator $D_0$. Assume that $D_0 A_0 z=H_{0,0}z$ and $A_{0,0}(x,z)=\langle A_0 z,Jx\rangle$. Write $r=A_0 S e$, so $D_0r=e$. The hypotheses in `Walk.Critical` identify a correction $w$ and the horizontal-tail vector with the arrays above. In particular they specify
$$
 p(0,0)=P(o)-\langle o,w\rangle,\quad z=e-D_0w,\quad
 g=P(e)-\langle e,Jw\rangle-\langle z,Jw\rangle.
$$
The squared norm of the tail vector is its square-cutoff pairing. Faithful coordinate readout and the difference of consecutive tails give $z=\tau-S_{\rm top}\tau$. With the specified edge adjoint, boundary values, reflection and symmetry, $D_0(r-w)=z$. Subtracting the two pairs of values gives
$$
 p(0,0)-U(o)=\langle o,r-w\rangle,\qquad g-U(e)=\langle Jz,r-w\rangle.
$$
For the discrete energy $E$ of $r-w$, the [axis estimates](Subcritical.lean) give
$$
 E^2\le169b E,\qquad 2(U(o)-p(0,0))^2\le E,\qquad (g-U(e))^2\le b E.
$$
Hence $E\le169b$, $U(o)\ne0$ and $U(e)\ge g-13b>0$. This finishes the implication.

## Remaining work

The [reflection method of Vincent Zhu](https://arxiv.org/abs/2612.33707) treats two different infinite sets of permitted run lengths. This release uses no code from that formalization. The sufficient conditions above are motivated by that analysis. A full proof for the finite pair still needs the following work.

1. Realize the test space, its embedding and the shifts with all the frame and edge identities. Build the reflected columns for this kernel and prove the factorization and the uniform preimage estimate.
2. Prove the two separate expansions to every order with the stated norms, support and common rank-one leading term. The Lean parameter is $y=T-t$. A construction using $\delta=1-3(t+t^2)/(1+t+t^2)$ would need to re-expand in $y$. The positive linear coefficient is $4\sqrt3/3$. The difference $\log\delta-\log y$ is regular near zero and the common leading coefficient rescales by $(4\sqrt3/3)^3$. The code does not identify $\log\delta$ with the scale $L(y)$.
3. Identify the endpoint columns with the explicit arrays, including the reflected functional $P(x)$, the mixed pairing and the horizontal tails. The finite and infinite array evaluations alone do not provide this identification.

The full classification in Question 16 is broader than this common pair. See the [reproduction commands](README.md) and the [compiler and arithmetic reports](Transfer-check.txt).
