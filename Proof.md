# Guide to the Lean argument

The theorem concerns a single set of positive integers, fixed once for all widths. A later section explains the general reduction. All operators below act on integer sequences indexed by natural numbers. Coefficient language abbreviates finite sums.

## 1. What gets counted

Read a tableau in numerical order and write down the row of each label. The word has $n$ of each symbol. In every prefix, the top count is at least the middle count, which is at least the bottom count. Conversely place successive labels in the next empty cell of the row specified. The prefix condition ensures that an upper neighbour is already present whenever needed. These operations are inverse.

Lean uses this ballot-word model directly. `mem_tableaux` and `tableaux_unique` verify that the enumerator lists exactly the valid words, each once. The test in `selected` applies a Boolean function $u$ to the length of the initial block of top symbols. For $n\ge1$ this length is in $[1,n]$. The empty word has length zero and its inclusion has no bearing on an eventual recurrence.

Write $H(x,y,z)$ for the number of ways to complete a diagram with $x\ge y\ge z\ge0$ boxes left in the bottom, middle and top rows. The value at $(0,0,0)$ is one. Each legal move reduces one coordinate by one and retains the weak order. The sum over these moves gives the recurrence. Induction yields

$$
H(x,y,z)=\frac{(x+y+z)!(x-y+1)(x-z+2)(y-z+1)}
{(x+2)!(y+1)!z!}.
$$

Indeed, put $V=(x-y+1)(x-z+2)(y-z+1)$. Clearing factorials leaves
$(x+2)V(x-1,y,z)+(y+1)V(x,y-1,z)+zV(x,y,z-1)=(x+y+z)V(x,y,z)$.
An illegal decrement has zero contribution. This verifies the formula including all ties. See `vand_step` and `hook_shape`.

A first run of $r$ forces $r$ top moves and one middle move. Its count is $H(n,n-1,n-r)$. Hence for $n\ge1$ and $f_r=r(r+2)u_r$,

$$
(n+2)!\,n!\,A_n = 2(2n-1)!\,(Tf)_n,\qquad
(Tf)_n=\sum_{r=0}^n\binom{3n-r-1}{n-r}f_r.
$$

The diagonal entry at zero is defined as one. Both factorial factors have nonzero polynomial step ratios after clearing denominators. Each finite lag of a recurrence needs only a finite product of those ratios. Multiplying by the common denominator transfers the recurrence in either direction (`normalize_iff`).

## 2. Which recurrences are allowed

`Poly` builds integer polynomials as functions using constants, the variable, addition and multiplication. `Past` is a finite sum of terms $a_j(n)f_{n-j}$ for $j>0$. `PRec` asks that $p(n)f_n+g_n=0$ eventually for some such past $g$, where $p$ is polynomial and nonzero arbitrarily late. This is the usual integer polynomial recurrence, including order zero. One can move the largest shift to the current position, and rational coefficients admit a common denominator. Natural subtraction for an early lag causes no problem since the starting index can always be increased.

A useful elementary fact is that $n-m$ divides $p(n)-p(m)$. If $p(m)\ne0$, every $n>m+|p(m)|$ therefore has $p(n)\ne0$. Thus the leading polynomial condition is equivalent to having one nonzero value. The proof uses `Binary.poly_dvd` and `Binary.above`.

## 3. Pulling a recurrence back through T

Let $X$ prepend a zero and let $E$ multiply coefficient $n$ by $n$. Put

$$
L=X(1-X)^2,\qquad B=E\circ(1-X)(1-3X)^{-1}.
$$

The inverse here is coefficient recursion, starting at index zero. The triangular matrix $T$ has unit diagonal. `T_inj`, `T_L` and `T_diff` prove injectivity and

$$
T L=X T,\qquad T B=E T.
$$

For the shift identity, write $(Tf)_n=[z^n](1-z)^{-2n}f(z)$ and cancel $(1-z)^2$. For the Euler identity apply $E$ to the product $(1-z)^{-2n}(1-z)f(z)$ and compare coefficient $n$ to obtain $T E(1-X)=E T(1-3X)$. Lean checks the binomial identities directly.

To track all denominators, put $D=(1-X^d)(1-3X)$, $J=(1-X)(1-X^d)$ and $C=-(ED)$, with $E$ in this last expression acting on the polynomial. For $k\ge0$ and $v=JD^k x$ the product rule gives

$$
D^{k+2} Bx = E(Dv)+(k+2)Cv.
$$

This is `Pull.powD_diff`. For necessity use $d=1$. Say $x$ has leading polynomial $p$ relative to $f$ if, after multiplication by some $D^k$, it agrees eventually with $p(n)f_n$ plus a strict past. Raising $k$ preserves the leading polynomial since $D$ has constant coefficient one. Linear combinations therefore work at a common power. Applying $L$ makes the leading polynomial zero. Applying $B$ multiplies it by $n$, by the displayed identity and the zero constant coefficient of $C$.

Pull back a recurrence of $Tf$, replacing shifts with $L$ and polynomial multipliers by polynomials in $B$. This gives $x$ with the original leading polynomial and $Tx$ eventually zero. Each remaining error at index $i$ can be killed by applying $B-i$ to $x$, which acts on $Tx$ by $E-i$. The leading polynomial acquires the factor $n-i$, so it stays nonzero arbitrarily late. Once $Tx=0$, injectivity gives $x=0$. The leading-polynomial representation is the desired recurrence for $f$. This proves `Pull.inverse_prec`.

## 4. Why the bits must repeat

Freeze any block of membership bits long enough to include all lags and the current bit. In the weighted recurrence, each term on this block becomes a polynomial in the current index. Discard the finitely many blocks that occur only finitely often by advancing the starting point. For every remaining block the resulting polynomial vanishes arbitrarily late, hence identically by the divisibility argument.

Two recurrent blocks cannot have identical pasts and different current bits. Subtracting the polynomial identities would give $\pm p(n)n(n+2)=0$ identically. This contradicts a nonzero leading coefficient at a positive index. Thus the past determines the next bit on the tail. A finite state repeats and so does every subsequent bit. See `periodic_of_prec`.

## 5. Constructing a recurrence when the bits repeat

Suppose the bits have eventual period $d>0$. The third backward difference with step $d$ kills the quadratic weight on each sufficiently late residue class. Consequently $D^3 f$ vanishes at all indices $\ge b$ for some $b$. The displayed product rule in section 3 raises the clearing exponent by two per application of $B$ and the support bound by at most $2(d+1)$. Each $L$ adds at most three. Thus for $0\le j,k\le M$ the vectors

$$
D^{3+2M} L^j B^k f
$$

vanish from index $q=b+2M(d+1)+3M$ onward. For $M=b+2(d+1)+3$ we have $q<(M+1)^2$. There is an integer linear dependence. Lean uses fraction-free elimination with the pairs ordered by shift and then degree. It keeps a nonzero coefficient on the earliest surviving pair (`eliminate` and `grid_dependence`).

Since $D$ has constant coefficient one it acts injectively. Cancel the common power, then apply $T$. This gives a dependence among the $X^jE^kTf$. At the least contributing shift, the lowest contributing power has a nonzero integer coefficient, so that shift has a nonzero polynomial. Move it to the current position. This proves `Pull.direct_prec`, and combining the two directions gives `first_run_boundary`.

## 6. How much can a rule on just one run express?

A *rule* here is a fixed Boolean function of the complete ordered list of lengths of maximal constant blocks of the row word. It may compare lengths, examine all positions or ignore most of them. For instance a per-run predicate can be applied with a list-wide “all” test. The empty tableau gives the empty list. `lengths` computes this list and `onlyFirst_eq` proves agreement with the original first-run filter.

The following reduction preserves the **yes/no answer**. It need not preserve the counts, any recurrence, or the allowed values at any individual position.

1. Given any sequence $f:\mathbb N\to\mathbb Z$ and a bound $b$, form the finite catalogue `Search.trials f b`. Its members are tests indexed by $i$. Each uses a candidate leading polynomial $p$ and a candidate past $g$. It requires $p(b)\ne0$ and, if $i\ge b$, the equality $p(i)f(i)+g(i)=0$. The expression lists are generated recursively. At budget $b+1$ every constant between $-b-1$ and $b$ and the variable are included. The two children of an addition or multiplication get budget $\lfloor b/2\rfloor$. Pasts are built in the same way from zero, positive shifts times polynomials, and sums. Structural induction shows that each fixed expression is listed at every sufficiently large budget.
2. A law holds eventually if and only if for some budget one test passes at every index. In the forward direction take a budget large enough for the expressions and cutoff with $p(b)\ne0$. In the reverse direction use the divisibility fact in section 2. At a fixed budget, one test passes forever if and only if every finite prefix has some surviving test. Indeed, for a finite list of failures the maximum of their first failure indices is finite. This gives the explicit $\exists b\,\forall n$ formulation in `Search.prec_iff_tests`.
3. At stage $n$, starting at budget zero, check the current list on indices $i<n$. Stay put if any test passes the prefix, otherwise record a move and increase the budget by one. If a good budget exists, it is impossible to move beyond it, hence there are finitely many moves. If there are finitely many moves, at the last budget a test must pass forever by finiteness. This is `Search.moves_iff`.
4. Allow first length $n^2$ exactly when stage $n$ records a move. The value at zero is irrelevant. To evaluate membership at any particular length requires only a finite computation with finite access to $f$. The rule is eventually periodic exactly when its support is finite. A positive period would take a sufficiently large accepted square strictly between consecutive squares. This is `Search.sparse_iff`.
5. Apply the first-run theorem. With $f$ equal to the tableau counts of the input rule, `all_to_first` gives the equivalence and `firstTest_finite` gives the finite-support criterion. The construction is deliberately exhaustive and can be extremely expensive. It gives no finite stopping test for a permanent absence of moves.

Conversely take *any* Boolean predicate $a(b,i)$ and give budget $b$ the singleton test list $[a(b,\cdot)]$. Then the same construction gives a first-run rule with P-recursive counts exactly if $\exists b\,\forall i,\ a(b,i)$ holds. This is `lower`. Together with `upper`, the two explicit uniform transformations describe the quantifier complexity of the general question. They use no assumption that all functions in Lean are computable. For computable inputs the definitions use only bounded finite computations at each query. The statements do not formalize a machine model or a hierarchy theorem.

Finally `opposite_extensions` proves a different limitation. Keep the first $N+1$ membership bits of any first-run rule. Extend once by all false bits and once by the indicator of squares. The first extension is eventually periodic, the second is not. A tableau of width $n\le N$ can only inspect a length $\le N$, so both reproduce every original count through width $N$.
