# When does a first-run restriction preserve P-recursiveness?

Project by @Fierthraix. AI systems developed the argument and wrote this note and the Lean formalization.

## The precise boundary

Fix **one** set $S\subseteq\{1,2,\ldots\}$, independent of $n$. For each $n\ge 1$, let $A_n$ count standard Young tableaux of shape $(n,n,n)$ whose first run has length in $S$. Later runs are unrestricted. A standard tableau fills the rectangle with $1,\ldots,3n$ in increasing order across rows and down columns. Its row word records, in numerical order, the row of each entry. The initial block of ones in this word is the first run.

**Theorem.** The sequence $A_n$ is P-recursive if and only if membership in $S$ is eventually periodic.

Explicitly, P-recursiveness means that there exist $d\ge 0$ and polynomials $p_0,\ldots,p_d\in\mathbb Z[t]$ with $p_0$ nonzero such that

$$
\sum_{j=0}^{d}p_j(n)A_{n-j}=0
$$

for all sufficiently large $n$. Eventual periodicity means that there exist $p\ge 1$ and $N\ge 1$ such that for every $r\ge N$, $r\in S$ if and only if $r+p\in S$. Either condition ignores a finite initial segment of its own sequence. In particular, the values assigned to $A_0$ and to membership at zero are immaterial.

For instance, the positive squares give a non-P-recursive count even though only the first run is tested. For any proposed period $p$, choose a sufficiently large square $m^2$ with $2m+1>p$. Then $m^2+p$ lies strictly between consecutive squares.

## An independent proof by formal power series

All series below are formal over $\mathbb Q$. Write $u_r=\mathbf 1_{r\in S}$ for $r\ge 1$ and take $u_0=0$.

### Counting by first run

For $1\le r\le n$, a first run of length $r$ forces $1,\ldots,r$ into the first row and $r+1$ into the first cell of the second row. The first descent is therefore at $r$. Removing those cells, rotating the remaining diagram by a half-turn and reversing the order of its labels gives a standard tableau of shape $(n,n-1,n-r)$. These steps are reversible. By the hook-length formula, the number of tableaux in this class is

$$
\frac{2r(r+2)(3n-r-1)!}{(n+2)!\,n!\,(n-r)!}.
$$

This is the decomposition in [Tong Niu, Lemmas 5–7, p. 4](https://arxiv.org/pdf/2610.03038#page=4).

Set $W(z)=\sum_{r\ge 1}r(r+2)u_r z^r$. Define $C_0=0$ and, for $n\ge 1$, put

$$
C_n=\sum_{r=1}^n \binom{3n-r-1}{n-r}r(r+2)u_r
=[z^n] W(z)(1-z)^{-2n}.
$$

The coefficient equality follows by the binomial expansion. Summing the hook formula now gives

$$
A_n=\frac{2(2n-1)!}{(n+2)!\,n!}\,C_n.
$$

Multiplying a sequence by an eventually nonzero factor $h_n$ with rational-function ratio $h_n/h_{n-1}$ preserves P-recursiveness in both directions. Indeed, after substituting $b_n=h_n a_n$ in a recurrence for $a_n$ and multiplying by $h_n$, the multiplier on each lag $j$ is $h_n/h_{n-j}$, a fixed finite product of rational functions of $n$. Clear denominators and apply the same argument to $1/h_n$ for the reverse implication. This applies to the factorial factor above and to $n(n+2)$ for $n\ge 1$. Thus it suffices to compare $C_n$ and the coefficients of $W$.

### Inverting the transform

Let $C(x)=\sum_{n\ge 0} C_n x^n$ and let $Y\in x\mathbb Q[[x]]$ be the unique solution of $Y=x/(1-Y)^2$. By [Ira Gessel, *Lagrange Inversion*, Theorem 2.1.1, equation (2.1.5), p. 3](https://arxiv.org/pdf/1609.05988#page=3), with $R(z)=(1-z)^{-2}$ and $\psi=W$,

$$
C(x)=\frac{W(Y)}{1-YR'(Y)/R(Y)}=\frac{1-Y}{1-3Y}\,W(Y).
$$

Since $Y$ is the compositional inverse of $z(1-z)^2$, this also gives

$$
W(z)=\frac{1-3z}{1-z}\,C\bigl(z(1-z)^2\bigr).
$$

A series is D-finite when it satisfies a nontrivial linear differential equation with polynomial coefficients. Its coefficients are P-recursive exactly when it is D-finite. Algebraic series are D-finite, and D-finite series are closed under multiplication and substitution of an algebraic series with zero constant term. See Richard Stanley, *Differentiably finite power series*, [Theorem 1.5](https://math.mit.edu/~rstan/pubs/pubfiles/45.pdf#page=2), [Theorems 2.1 and 2.3](https://math.mit.edu/~rstan/pubs/pubfiles/45.pdf#page=4) and [Theorem 2.7](https://math.mit.edu/~rstan/pubs/pubfiles/45.pdf#page=6). The closure statements over fields of characteristic zero also appear in [Bell and Chen, Proposition 2.2](https://arxiv.org/pdf/1606.04986#page=3). Rational polynomial coefficients in a recurrence can be scaled to integers.

Both displayed substitutions meet the zero-constant-term condition, and both prefactors are algebraic. Consequently $C$ is D-finite exactly when $W$ is. Together with the two sequence multipliers, this proves that $A_n$ is P-recursive exactly when $u_n$ is.

### Why binary sequences give a sharp answer

Suppose $u$ satisfies the displayed recurrence with $u$ in place of $A$. For each possible binary block $(b_0,\ldots,b_d)$ form the polynomial $\sum_{j=0}^d p_j(t)b_j$. There are finitely many such polynomials. Beyond some common threshold, every nonzero one has no integer roots. Thus every block $(u_n,\ldots,u_{n-d})$ occurring there gives the zero polynomial. Two such blocks with the same past $d$ bits and different current bit would differ by $\pm p_0$, which is impossible.

For $d>0$ the past $d$ bits therefore determine the next bit on this tail. Some state repeats, and determinism gives a periodic tail. For $d=0$ the sequence is eventually zero. Conversely, eventual period $p$ directly gives $u_n-u_{n-p}=0$ for all sufficiently large $n$. This proves the theorem.

The finite-value implication is classical. See [van der Poorten and Shparlinski, *Glasgow Mathematical Journal* 38 (1996), 147–155, theorem part (1)](https://doi.org/10.1017/S0017089500031372), applied after shifting beyond exceptional indices, or the rationality formulation in [Bell and Chen, Theorem 1.2](https://arxiv.org/pdf/1606.04986#page=2).

## Relation to Question 16

[Niu’s Question 16, p. 11](https://arxiv.org/pdf/2610.03038#page=11), asks where the boundary lies between first-run and all-run restrictions. [His Theorem 2, p. 2](https://arxiv.org/pdf/2610.03038#page=2), gives an explicit order-two recurrence for an even first run. The classification above covers every fixed set of allowed first lengths. The criterion concerns existence of a recurrence and leaves its minimal order unspecified.

Two examples show why the location of a restriction matters. Both sets below are eventually periodic. The last column cites [Vincent Zhu, *Two non-P-recursive counts of standard Young tableaux with restricted runs*, Theorem 1, p. 1](https://arxiv.org/pdf/2612.33707#page=1).

| Allowed lengths | First run alone | Every run, by Zhu |
| --- | --- | --- |
| Odd positive integers | P-recursive | Non-P-recursive |
| Integers at least two | P-recursive | Non-P-recursive |

Zhu’s results are external comparisons. This theorem leaves open the general classification for constraints involving later runs, combinations of runs, or rules that change with the width. The classical proof combines established results. No claim of priority is made.
