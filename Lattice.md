# A uniform estimate for the quadrant walk and a local test for recurrences

**Status.** The estimates in Sections 1–3 are unconditional for the specified walk and arrays. Sections 4–6 prove sufficient conditions for nonrecurrence. The existence of the required approximations is open in this library. This is one family in [Tong Niu's Question 16](https://arxiv.org/pdf/2610.03038#page=11). The broader classification is also unresolved here.

OpenAI Codex generated this research, formalization and exposition for @Fierthraix. MIT licence. No priority claim. The strategy draws on [Vincent Zhu's reflection analysis](https://arxiv.org/abs/2612.33707) for two other run restrictions, forbidding runs of length one and permitting only odd runs. The Lean code here was written for this project.

## 1. The actual walk

For each positive integer $d$, let $a_n^{(d)}$ count standard Young tableaux of rectangular shape $(n,n,n)$ in which every maximal interval of consecutive labels lying in a common row has length $d$ or $2d$. Count the empty tableau once. The [scaling theorem](OneTwo.md) gives $a_{dn}^{(d)}=a_n^{(1)}$, with zero counts at widths not divisible by $d$. Set
$$
 T=(\sqrt 3-1)/2,\qquad y=T-t,\qquad
 F(t)=\sum_{n\ge0}a_n^{(1)}t^{3n}.
$$
All estimates can be read over the reals. The stock Lean theorems use a complete linearly ordered field, with characteristic zero specified where needed. A point consists of two positive elements $h,k$ satisfying $h^2=3$ and $k^2=24+6h$. In these terms $T=(h-1)/2$. The word “near” means for every $y$ in some interval $0<y<\epsilon$. Names below start with `First.OneTwo.Lattice.` unless qualified otherwise.

For arrays on $\mathbb N^2$ use zero values outside the quadrant. Write $Q(v)=\sum v_{ij}^2$ and let $o$ be the vector at $(0,0)$ of mass one. Define
$$
 (S_1v)_{ij}=v_{i+1,j},\quad (S_2v)_{ij}=v_{i-1,j+1},\quad
 (S_3v)_{ij}=v_{i,j-1},\quad (Jv)_{ij}=v_{ji}.
$$
Write $D=S_1^*$, the right shift inserting a zero first column. For $0\le t\le T$, define $W_s v$ by the equation
$$
 W_s v=(t S_s+t^2 S_s^2)(v-W_s v),\qquad L_t=I-W_1-W_2-W_3.
$$
The subscript on $W_s$ indicates the direction. The parameter is implicit. Each shift contracts the norm. The map taking a proposed response $w$ to $(t S_s+t^2 S_s^2)(v-w)$ contracts distances by at most $t+t^2\le1/2$, so it has a unique fixed point. The identities $J S_1 J=S_3^*$ and $J S_2 J=S_2^*$ imply symmetry of $\langle L_t v,Jw\rangle$ in the two vectors.

[QuadrantSpace.lean](QuadrantSpace.lean) constructs this space, its completeness, the pairing, shifts, adjoints and boundary terms. Squared norm is the supremum over finite rectangles. A Cauchy sequence has a limit at each coordinate. Passing the uniform Cauchy estimate to each finite rectangle gives the same bound at the limit, then taking the supremum gives norm convergence. Polarization yields the bilinear pairing as a limit over squares. The proof of the adjoint formula uses finite rectangles with one edge shifted before taking the limit.

For $0\le t<T$ let $R_y=L_t^{-1}$. The theorem `Positive.Frame.invert_and_sum` gives an inverse throughout this range. The chosen Lean function `Point.R` is specified by its inverse properties only near $y=0^+$, which suffices for the limit arguments. The [subcritical inverse proof](Subcritical.md) now applies to these concrete operators. In particular, with
$$
 G_y(x,z)=\langle z,JR_y x\rangle=\langle R_y z,Jx\rangle,
$$
the identities $G_y(x,z)=G_y(z,x)$ and $G_y(o,o)=F(T-y)$ hold near zero. The latter follows from the finite tableau recursion, its convergent iteration on square-summable arrays and evaluation at the origin. See `Point.green_counts` in [ColumnTest.lean](ColumnTest.lean). No critical inverse is used.

## 2. A bound independent of the distance to the endpoint

A test is an array $x$ for which $((i+1)(j+1))^m x_{ij}$ is square summable for every integer $m\ge0$. Put $(Wx)_{ij}=(i+1)(j+1)x_{ij}$ for the first weight. The symbol $W$ without a directional subscript denotes only this weight.

**Theorem** ([GreenEstimate.lean](GreenEstimate.lean), `Point.sharp`). For all sufficiently small $y>0$, simultaneously for every two tests $x,z$,
$$
 y Q(R_yx)\le39Q(Wx),\qquad
 |G_y(x,z)|^2\le2704 Q(Wx) Q(Wz).
$$
Thus each such pairing stays bounded. This is stronger than using the squared inverse bound $y^2 Q(R_yx)\le Q(x)$ alone. It does not imply the existence of a limiting vector in unweighted $\ell^2$.

**Proof.** Fix one horizontal line and set $w_i=v_i/(i+1)$, $d_i=v_i-v_{i-1}$ and $B_i=2(i+1)w_i^2$, with $v_{-1}=w_{-1}=B_{-1}=0$. Direct expansion gives
$$
 4d_i^2+B_{i-1}-B_i-w_i^2=(2d_i-w_i)^2+2i(w_{i-1}-w_i)^2.
$$
Summing over finite rectangles and dropping the nonnegative last boundary term gives $Q(w)\le4Q(v-Dv)$. A further division by $j+1$ can only lower the norm. Moving the weight in the pairing and applying Cauchy–Schwarz yields
$$
 \langle x,v\rangle^2\le4Q(Wx)Q(v-Dv).
$$
Set $E(v)=2\sum_s\langle v-S_sv,v\rangle$. The contraction inequalities and the adjoint relation give
$$
 Q(v-Dv)+Q(Jv-DJv)\le E(v).
$$
The [three-direction bound](Subcritical.lean) gives $12yQ(v)+2tE(v)\le9\langle L_tv,v\rangle$. For $26t\ge9$ this implies $E(v)\le13\langle L_tv,v\rangle$. Put $v=R_yx$ and $b=\langle x,v\rangle$. Then $b\ge0$ and
$$
 b^2\le4Q(Wx)E(v)\le52Q(Wx)b.
$$
Consequently $b\le52Q(Wx)$, also when $b=0$. The previous inequalities give $yQ(v)\le39Q(Wx)$ and $E(v)\le676Q(Wx)$. Applying the weighted pairing estimate to $z,Jv$ proves the theorem.

## 3. Two strictly positive tests

Use the arrays in [RapidArrays.lean](RapidArrays.lean). Let $e$ be `raw h k`, the sum of the two residual modes before the correction at the origin. Define $P(x)$ as the limit of the square pairings of `rawTranspose h k` with $x$. The exact formulas for the modes and their coefficients are in [CornerJet.lean](CornerJet.lean) and the [corner guide](Subcritical.md). These are definitions of specific arrays. There is no assumption that a yet-to-be-constructed integral has those coefficients.

Here is why the pairings exist. On each axis, the decaying modes satisfy triangular recurrences with stride three. At each step a scalar coefficient satisfies $f_{n+3}=r f_n+g_n$ where $|r|<1$ and the forcing has all polynomial weights square summable. At weight zero, squaring the recurrence, absorbing the cross term with a factor strictly below one on the previous square and summing over the three residue classes gives the bound. For the induction set $u_i=(i+1)f_i$. Now $u_{i+3}=r u_i+3r f_i+(i+4)g_i$. The new forcing requires only the previous weight of $f$ and one additional weight of $g$. Induction gives all orders. Products of two axes give the rectangle estimates. The same reasoning applies to the tail weights. The growing factors of the transpose have at most quadratic growth on each axis. Dividing the transpose by $((i+1)(j+1))^3$ gives a square-summable array, by comparison with the product of two inverse squares after squaring. Moving those weights onto $x$ proves existence of $P(x)$.

**Theorem** ([CornerResponse.lean](CornerResponse.lean), `Point.interval_margins`). For $T-1/10000\le t\le T$ and **every** $r\in\ell^2$ satisfying $L_t r=e$,
$$
 P(o)-\langle o,r\rangle\ge\tfrac12,\qquad
 P(e)-\langle r,Je\rangle\ge\tfrac1{1000}.
$$
For $t<T$ we can take the unique subcritical solution, which near the endpoint is `Point.R` applied to $e$. At $t=T$ this theorem makes no assertion that $r$ exists.

**Proof.** Take $b=o/40$, $z_t=e-L_tb$. The array $-L_tb$ is supported at $i=0$ with entries $t^j(-1,1,0)_{j\bmod3}/40$. In particular $z_t(0,0)$ is constant. At $T$ the horizontal tails $\tau_T$ of $z_T$ and the two scalar tests have the [certified bounds](Transfer.md)
$$
 Q(\tau_T)\le148/10^6,\quad
 p=P(o)-\langle o,b\rangle\ge909/1000,\quad
 g=P(e)-\langle e,Jb\rangle-\langle z_T,Jb\rangle\ge544/100000.
$$
The mixed identity uses the exact pairing of the uncorrected transpose with $-L_Tb$, equal to $-e(0,0)/40$. This is proved in `transposed_fix` by evaluation of the three contractions, including the sign.

Put $\tau_t=\tau_T+(W_3(t)-W_3(T))b$. The added vector lies on $i=0$, so $(I-S_1)\tau_t=z_t$. The response equations give $Q((W_3(t)-W_3(T))b)\le200(T-t)^2Q(b)$ by subtracting them, using contraction on the unknown difference and bounding the change of $tS+t^2S^2$. With $Q(b)\le1$ we get $Q(\tau_t)\le32/10^5$. The scalar $g$ is unchanged upon using $z_t$ in place of $z_T$.

Write $u,v$ for the respective left sides of the two claimed inequalities, and $s=r-b$. Then $L_ts=z_t$. Symmetry of the reflected pairing gives
$$
 p-u=\langle o,s\rangle,\qquad g-v=\langle s,Jz_t\rangle.
$$
The two axis differences each contain a copy of $s(0,0)$, hence $2(p-u)^2\le E(s)$. Moving the horizontal difference onto $s$ and applying Cauchy–Schwarz gives
$$
 E(s)^2\le169\,Q(\tau_t) E(s),\qquad
 (g-v)^2\le Q(\tau_t) E(s).
$$
Here $26t\ge9$ holds on the whole interval. Thus $E(s)\le169Q(\tau_t)$ and $v\ge g-13Q(\tau_t)$. Substituting the displayed rational bounds gives both conclusions.

## 4. The remaining local problem

This section gives an exact sufficient condition. We use $\log y$ for clarity. The stock Lean proof accepts any function $\ell$ satisfying
$$
 t(\ell(t)-\ell(s))\ge t-s,\qquad s(\ell(t)-\ell(s))\le t-s
 \quad(s,t>0).
$$
Take one fixed family of coefficients $H_{iq}z$ in the test space and scalars $A_{iq}(x,z)$ for all tests $x,z$ and integers $i,q\ge0$. Each vanishes when $z=0$. All coefficients with $q>1$ or $i<3q$ vanish. At $(i,q)=(3,1)$ prescribe
$$
 H_{31}z=c P(z)e,\qquad A_{31}(x,z)=c P(x)P(z)
$$
with the same $c\ne0$. All ordinary powers and the logarithmic terms of order at least four are free. This is `Point.Model`. Put
$$
 H_N(z;y)=\sum_{i=0}^{N}\sum_{q=0}^1 y^i\ell(y)^q H_{iq}z,\qquad
 A_N(x,z;y)=\sum_{i=0}^{N}\sum_{q=0}^1 y^i\ell(y)^q A_{iq}(x,z).
$$
Subscripts with one index denote truncations. A two-index subscript denotes a single coefficient.

**Criterion** ([GreenEstimate.lean](GreenEstimate.lean), `Point.Model.budget_test`). Suppose $H_{00}$ is a bijection on tests. For **every** pair of fixed tests $x,z$ and integer $N\ge0$, suppose there are $C$ and $\epsilon>0$ such that for each $0<y<\epsilon$ some $v\in\ell^2$ satisfies
$$
 y\big(\langle v,Jx\rangle-A_N(x,z;y)\big)^2+
 Q\big(H_{N+1}(z;y)-L_{T-y}v\big)\le C y^{2N+2}. \tag{1}
$$
Then for **every** positive integer $d$, every field $E$ of characteristic zero, every $r,N_0\ge0$ and every tuple of polynomials $p_0,\ldots,p_r\in E[X]$ with at least one nonzero coefficient, some $n\ge N_0$ satisfies
$$
 \sum_{j=0}^r p_j(n)a_{n+j}^{(d)}\ne0.
$$
The quantifiers include order zero and arbitrary zero polynomials at the two ends. The coefficients of a polynomial are encoded in ascending powers. The recurrence field is independent of the field of estimates.

The vector in (1) can depend on both tests, $N$ and $y$. The bound uses an ordinary squared norm. It requires no uniformity in the test variables, no differentiability, no inverse of a varying approximate operator and no solution at the endpoint. It allows the error of the scalar approximation to be of order $y^{N+1/2}$ while the vector defect may be of order $y^{N+1}$ in norm. The earlier [walk theorem](Transfer.md) required substantially more geometric input.

## 5. Why the criterion works

Take $R_y$ and $G_y$ from Section 1. For $s=H_{N+1}(z;y)-L_{T-y}v$, the inverse identity and symmetry give
$$
 G_y(x,H_{N+1}(z;y))-\langle v,Jx\rangle
     =\langle s,JR_yx\rangle .
$$
By Section 2 its square times $y$ is at most $39Q(Wx)Q(s)$. Applying $(a+b)^2\le2a^2+2b^2$ and (1) yields
$$
 y\big(G_y(x,H_{N+1}(z;y))-A_N(x,z;y)\big)^2
 \le 2(1+39Q(Wx))C y^{2N+2}.
$$
Consequently the difference divided by $y^N$, even after multiplication by any fixed power of $\ell(y)$, tends to zero. Indeed its square is bounded by a constant times $y|\ell(y)|^{2k}$, which tends to zero by the secant inequalities. The extra denominator row has order $y^{N+1}$ times at most one logarithm and a finite number of fixed pairings, each bounded by Section 2. It can be dropped. The code also proves this step using only a reciprocal bound and the order-zero equation.

For comparison, `Point.Coefficients.test` in [ColumnTest.lean](ColumnTest.lean) accepts a second formulation. At every order $M$, use $H_M,A_M$ and ask for scalar error $o(y^M)$ and squared defect $o(y^{2M})$. To obtain order $N$, start at $M=N+2$. The crude reciprocal estimate absorbs one power and the other spare power absorbs all fixed logarithms. The order-zero equation with input $H_{00}^{-1}z$ then bounds each fixed pairing, since the single extra term is $y$ times a pairing already of order $O(y^{-1})$. This route is independent of the Hardy estimate.

Let $S=H_{00}^{-1}$. The [division proof](Inversion.lean) now gives an expansion of $G_y(x,z)$ to every order with coefficients $R_{nq}(x,z)$, computed recursively from $GH=A$ by testing at $Sz$. More explicitly,
$$
 R_{nq}(x,z)=A_{nq}(x,Sz)-
 \sum_{i=1}^n\sum_{j=0}^q R_{n-i,q-j}(x,H_{ij}Sz).
$$
At each fixed order this is a finite substitution. An error tending to zero after division by the desired power and multiplication by every fixed log power remains negligible in the next substitution. Induction gives $R_{nq}=0$ when $n<3q$. Uniqueness of expansions transfers the required scalar linearity and symmetry from the actual Green function.

Define $U(x)=P(x)-R_{00}(x,e)$ and $V(z)=P(Sz)$. Since $G_y(x,e)$ tends to $R_{00}(x,e)$, Section 3 gives $U(o)\ge1/2$ and $U(e)\ge1/1000$ by passage to the limit. This is `Point.Coefficients.limits`. Put $D_m(x,z)=R_{3m,m}(x,z)$. Only the first logarithm in the factors can contribute to this diagonal. Thus
$$
 D_1(x,z)=cU(x)V(z),\qquad
 D_{m+1}(x,z)=-cD_m(x,e)V(z)\quad(m\ge1).
$$
We know $P(o)\ne0$, so $V$ is nonzero at some input. Symmetry of $D_1(o,z)$ forces $V(o)\ne0$, and then $V(e)\ne0$. It follows that
$$
 D_m(o,o)=c U(o)V(o)\,(-cV(e))^{m-1}\ne0\qquad(m\ge1).
$$
The ordinary tableau series therefore has unbounded logarithmic degrees under (1) and bijectivity. The [scalar theorem and field descent](Transfer.md) yield the claimed failure of all eventual recurrences.

## 6. One way to prove bijectivity

The final theorem `Point.Model.test` replaces the assumption of bijectivity with the following sufficient estimates. Let $F_0$ act on square-summable arrays, preserve differences and agree with $H_{00}$ on tests. Write $F_0=A+B$ where the letter $A$ in this section denotes the principal operator. Assume $B$ takes every square-summable input into the test space and $64Q(Bx)\le Q(x)$. Assume that $A$ acts by a matrix $k$ on all square-summable inputs, each coordinate given by the limit of its square truncations, with
$$
 \forall n\ge0\quad\exists C_n\quad\forall i,j,p,q\ge0,\qquad
 |k_{ij,pq}|(1+|i-p|+|j-q|)^n\le C_n.
$$
In an auxiliary real inner product space with squared norm $Q'$, assume three maps $X,Y,Z$ and constants $\lambda\ge0$, $M\ge13\lambda$ satisfy for all $x$
$$
 Q'(Xx)\le Q(x)\le Q'(Xx)+\lambda E(x),\qquad
 64Q'(Yx-Xx),\,64Q'(Zx-Xx)\le Q(x),
$$
$$
 \langle Ax,x\rangle=M\langle L_Tx,x\rangle+\langle Yx,Zx\rangle'.
$$
These are `Point.Comparison`. No special choice of a Fourier transform is assumed by the inequality proof.

Expand the last pairing about $Xx$. Each of the three error terms has absolute value at most $Q(x)/8$. The endpoint energy inequality absorbs the loss $\lambda E(x)$, so $\langle Ax,x\rangle\ge5Q(x)/8$. The small correction gives $\langle F_0x,x\rangle\ge Q(x)/2$. Boundedness of $A$ follows from the row and column estimate below. Boundedness of $F_0$ follows by the triangle inequality. A difference-preserving operator $F_0$ with $\langle F_0x,x\rangle\ge bQ(x)$, $b>0$, and $Q(F_0x)\le C Q(x)$ is invertible by iteration of $x\mapsto x-\alpha(F_0x-z)$ for sufficiently small $\alpha>0$. Its squared contraction factor is bounded by $1-2\alpha b+\alpha^2 C$. This gives the inverse on the full space.

To see why it restricts to tests, write $w=1+i+j$ and $w_R=1+\min(i+j,R)$. All powers of $w$ and all powers of $(1+i)(1+j)$ give the same test space because $w\le(1+i)(1+j)\le w^2$. The change of $w_R^{d+1}$ between sites $s=(i,j)$ and $t=(p,q)$ has magnitude at most
$$
 (d+1)(1+|p+q-i-j|)^{d+1}(1+p+q)^d .
$$
After taking out the last weight on the input, the commutator is bounded by a matrix with uniformly summable rows and columns. Indeed four extra powers of distance bound the entries by a constant times $(1+|i-p|)^{-2}(1+|j-q|)^{-2}$. For a nonnegative majorant with row and column sums at most $C$, finite Cauchy–Schwarz on each row and summation over columns give squared operator norm at most $C^2$. Pass first to the coordinate limits on a fixed output rectangle, then to the supremum. See [MatrixDecay.lean](MatrixDecay.lean).

If $F_0x$ is a test, so is $Ax=F_0x-Bx$. Given $w^d x\in\ell^2$, the commutator estimate bounds $A(w_R^{d+1}x)$ uniformly in $R$. Coercivity of $A$ bounds $w_R^{d+1}x$ itself. On every finite rectangle the weight stabilizes, proving $w^{d+1}x\in\ell^2$. Induction proves rapid decrease of $x$. Thus the ambient inverse restricts to a two-sided inverse on tests. See [WeightedInverse.lean](WeightedInverse.lean).

## 7. What remains

To use this route for the actual run restriction one must still construct a single coefficient family, prove (1) at **all** orders with the displayed rank-one terms, and prove bijectivity of its constant column, for example via Section 6. The symbolic wall identities in [Reflection.lean](Reflection.lean) alone give none of these analytic estimates. In particular the explicitly tested arrays must be identified with the leading coefficients of the actual approximating waves, with consistent normalization. Proving the scalar nonrecurrence implication does not prove its hypotheses.

See [reproduction commands](README.md) and [verification reports](Lattice-check.txt).

## 8. Exact tests on small squares

Run `python3 -B check_endpoint.py` from the directory containing the script. It uses the standard library of Python 3.9 or newer. The arithmetic is exact in the basis $1,h,k,hk$ with $h=\sqrt 3$ and $k=\sqrt{24+6h}$. Comparisons of $A+Bk$ for $A,B\in\mathbb Q(h)$ use the signs of $A,B$ and, when needed, of $A^2-(24+6h)B^2$. A second comparison of squares handles $\mathbb Q(h)$. The displayed digits truncate toward zero.

### Equations

Take $N=1,\ldots,6$ and $t=T-y$ for $T=(h-1)/2$ and $y\in\{0,1/20000,1/10000\}$. Restrict the **uncorrected** columns `raw` and `rawTranspose` to $[0,N)^2$, denoting them by $e,p$. The script reconstructs their sites from the two modes and the ordinary part of the transpose, with jet coefficients from `CornerJet`. These inputs stay at $T$ even as $t$ varies.

All arrays vanish outside the square. Write $J$ for coordinate interchange. The three shifts at $(i,j)$ read $(i+1,j)$, $(i-1,j+1)$ and $(i,j-1)$ respectively. For each shift $S$ the response $W$ satisfies
$$
 Wf=(tS+t^2 S^2)(f-Wf).
$$
Since $S^N=0$, $W$ is the polynomial obtained by discarding powers $\ge N$ in $\sum_{m\ge0}((tS)^{3m+1}-(tS)^{3m+3})$. The script constructs $L=I-\sum W$ this way, checks symmetry of $LJ$, solves $Lr=e$ by elimination, verifies the residual and rechecks the solution by iterating the displayed implicit equations from zero.

For $b=\delta_{00}/40$, $x=r-b$, $z=e-Lb$, the script checks $Lx=z$ and $-Lb(i,j)=\mathbf 1_{i=0}t^j(-1,1,0)_{j\bmod3}/40$. The finite horizontal tail $\tau(i,j)=\sum_{a=i}^{N-1}z(a,j)$ satisfies $(I-S_{\rm top})\tau=z$. With $E=2\sum_S\langle x-Sx,x\rangle$, all 18 cases pass the finite analogues of the energy inequalities in `CornerResponse.lean`, including $E\le169\|\tau\|^2$ and $10^5\|\tau\|^2\le32$.

### A truncation that reverses the sign

Set $c=(e(0,0)+z(0,0))/40$ and take $g$ to be `gTarget` from `CornerJet`. The full wave pairing has the known value $P(e_{\infty})=g+c$ by `Point.mixed`, `mixed_limit` and `pairing_eval`. The script takes $g$ as a supplied exact scalar. It compares two choices for the second test,
$$
 u_N=p(0,0)-r(0,0),\quad
 v_{\rm ref}=g+c-\langle r,Je\rangle,\qquad
 v_N=\langle p,e\rangle-\langle r,Je\rangle.
$$
The identity $g-v_{\rm ref}=g_N-v_N=\langle x,Jz\rangle=\langle x-S_{\rm bottom}x,J\tau\rangle$ holds exactly with $g_N=\langle p,e\rangle-c$. All 18 cases have $2u_N\ge1$ and $1000v_{\rm ref}\ge1$. The fully truncated $v_N$ is below $-4/1000$ for **each** test with $N=3$. Its square partial sum has replaced the full wave pairing. At $t=T$ the results include

| $N$ | $u_N$ | $v_{\rm ref}$ | $v_N$ | $g_N$ |
|---:|---:|---:|---:|---:|
| 3 | 0.899113782 | 0.005459427 | −0.004150667 | −0.004160796 |
| 6 | 0.899111652 | 0.005459410 | 0.003718295 | 0.003708183 |

This rules out a straightforward transfer of the same positive margin to every fully truncated square. It is consistent with `Point.interval_margins`, which uses the full pairing and quantifies over solutions of the infinite equation. The tests do not infer convergence of finite solutions, existence of a solution at $T$, or inequalities at untested parameters.
