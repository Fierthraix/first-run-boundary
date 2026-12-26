# When do multi-run restrictions preserve a polynomial recurrence?

@Fierthraix · AI-generated research and formalization by OpenAI Codex · MIT

## The question and the answer proved here

[Tong Niu, Question 16](https://arxiv.org/pdf/2610.03038#page=11) asks where the boundary lies between restrictions on a first run and restrictions on all runs in a three-row rectangular standard Young tableau. The question does not specify a class of rules or a required form of classification. Here are three precise conclusions.

* For **every** fixed predicate on the ordered runs, including predicates that use row labels, there is a necessary and sufficient rank criterion. The ranks are computed on finite tables and the criterion quantifies over all table sizes.
* For several families, a direct criterion uses the permitted lengths or a finite set of smaller tableaux. For example, if every run must be divisible by $q>0$ and the first must lie in $S$, exactly the membership pattern of $S$ along $q,2q,3q,\ldots$ matters.
* For an arbitrary rule given by its answers on individual length lists, no finite set of answers determines the outcome, even locally at one rule. This limitation concerns oracle access. It does not rule out decision procedures on specific restricted descriptions of rules.

The first result is a classification by the **growth of the count data**. It still takes mathematics to establish the global behaviour for a given rule. It does not provide a finite algorithm for arbitrary inputs or a structural description of every possible family of allowed lengths.

## 1. Objects and quantifiers

Fix $n\ge0$. List the rows occupied by labels $1,\ldots,3n$ of a standard tableau with three rows of length $n$. A legal word contains $n$ copies of each row, and at every prefix the top count is at least the middle count, which is at least the bottom count. Conversely, placing each label in the first empty cell of its given row reconstructs the tableau. The prefix inequalities ensure the neighbour above has already been placed. The Lean model directly enumerates this duplicate-free ballot language (`First.mem_tableaux` and `First.tableaux_unique`).

A run is a maximal constant block. The word $112323$ has row-labelled profile $((1,2),(2,1),(3,1),(2,1),(3,1))$. The empty word gives the empty list. Fix one Boolean predicate $R$ on **finite ordered lists** of these pairs. Let $a_n$ be the count of legal words accepted by $R$. This includes a predicate on just the lengths, a separate allowed set for each row, a test on a fixed number of runs, or a comparison of several lengths. Even the width can be recovered from the sum of the lengths. Lean proves that erasing the row labels gives the original length list and that unpacking the labelled list recovers the full word (`blocks_forget`, `unpack_blocks`, `all_word_rules`).

A sequence $a$ is **P-recursive** if some finite sum

$$
p_0(n)a_n+\sum_{i=1}^{r}p_i(n)a_{n-i}=0
$$

holds for every sufficiently large $n$, with integer polynomial coefficients and $p_0$ nonzero. Order zero is allowed. Rational coefficients give the same definition by clearing denominators. `First.PRec` represents the past as a finite sum, allowing a repeated lag. It requires $p_0$ to be nonzero arbitrarily late, equivalent to being a nonzero polynomial. The integer divisibility $t-s\mid p(t)-p(s)$ shows that one nonzero value suffices.

## 2. Make a finite table

For each $N,d\ge0$ take rows $n=0,\ldots,N$. One column for each pair $j,k\ge0$ with $j+k\le d$ has entries

$$
C_{j,k}(n)=n^k a_{n+j},\qquad 0^0=1.
$$

Order the columns by increasing $(j+k,j)$. At degrees zero and one they are $a_n$, $na_n$, $a_{n+1}$. At degree two we add $n^2a_n$, $na_{n+1}$ and $a_{n+2}$. The entries need only counts through width $N+d$.

Write $G_R(N,d)$ for the increase in rank over $\mathbb Q$ when the degree-$d$ columns are added. Before degree zero the rank is zero. Thus $0\le G_R(N,d)\le d+1$. Equivalently, proceed in column order and count how many degree-$d$ columns cannot be expressed as a rational linear combination of earlier columns. Each earlier column is available, including those of the same degree. Lean takes this last description as its definition and uses integer elimination with a nonzero scale factor. The definition does not call a recurrence finder.

### The rank dichotomy

For every such $R$, exactly one of the following occurs.

| Status of $a$ | Finite-table statement |
| --- | --- |
| P-recursive | There is a single $b\ge0$ such that $G_R(N,d)\le b$ for all $N,d$. Moreover, for some $c,D\ge0$, at each $d\ge D$ the gain equals $c$ for all sufficiently large $N$. |
| Non-P-recursive | For **each** $d\ge0$ the gain equals $d+1$ for all sufficiently large $N$. |

The cutoff for $N$ may depend on $d$. This order is essential. At any fixed row count the cumulative rank cannot exceed the number of rows. The eventual constant $c$ can be zero.

There is also an exact one-degree test. For each $b$,

$$
\bigl[\forall N,\ G_R(N,b)\le b\bigr]\quad\Longleftrightarrow\quad
\bigl[\forall N,d,\ G_R(N,d)\le b\bigr].
$$

In particular, the least uniform bound in the P-recursive case is the first degree whose new columns never all contribute. The word “never” quantifies over **all** row cutoffs.

The named results in `First.Gap` are `run_boundary`, `run_flat`, `run_full`, `one_defect`, `run_cut`, `labelled_boundary`, `labelled_flat`, `labelled_full` and `row_boundary`. All use [MultiBoundary.lean](MultiBoundary.lean).

## 3. Proof of the dichotomy

### From rational dependence to a recurrence

The argument works for any integer sequence $a$. Call $(j,k)$ dependent if some nonzero integer multiple of the full column $C_{j,k}$ lies in the integer span of earlier columns. This is equivalent to rational dependence on the earlier columns by clearing denominators.

Such a dependence gives an identity $\sum_i p_i(n)a_{n+i}=0$ at every $n\ge0$. At shift $j$ the power $n^k$ has a nonzero coefficient and all earlier powers at this shift are smaller. In particular this polynomial cannot vanish identically. Other shifts can exceed $j$, so we must choose the **rightmost** shift with nonzero polynomial after collecting terms. Translate that shift to the present index. The other terms become a finite strict past, giving a P-recurrence (`prec_of_dep`).

Conversely, suppose an eventual recurrence holds. Translate its index forward by $s$, where $s$ is at least the starting index and all backward lags. This gives an identity valid from zero in columns with nonnegative shifts. The coefficient at shift $s$ is $p_0(n+s)$ and is nonzero. Expanding and collecting powers leaves a nonempty finite relation. Its greatest column in the stated order is dependent.

Lean handles this last collection step by an extra sequence that tracks a selected coefficient. `Lift` records both a column combination and the polynomial at shift $s$. If no column were dependent, peeling off the last available column in a zero combination would always force its coefficient to be zero. Iteration would force the tracked polynomial to vanish too. Applying this to the translated recurrence is a contradiction (`dep_of_prec`).

### Why a single dependence forces a uniform bound

Write $U$ for the set of dependent pairs. Multiplication of a relation by $n$ sends every $(i,l)$ to $(i,l+1)$ and preserves strict order. Translating $n$ to $n+1$ gives

$$
(n+1)^l a_{n+i+1}=C_{i+1,l}(n)+\text{terms of smaller total degree}.
$$

The distinguished coefficient remains nonzero. Therefore $U$ is upward closed in both coordinates (`upward`).

If $(i,l)\in U$, every pair with first coordinate at least $i$ and second at least $l$ belongs to $U$. On any diagonal $j+k=d$, at most $i+l$ positions escape this quadrant. A dependent column remains dependent on every truncation. Hence all finite gains are bounded by $i+l$ (`cap` and `gain_le`).

On sufficiently large diagonals the surviving positions must lie on one of the finitely many lines $j<i$ or $k<l$. The two groups are then disjoint. On each such line membership in an upward-closed set eventually stabilizes. The number of surviving positions is consequently constant for all sufficiently large degrees (`First.Stair.eventually_constant`).

### Why finite rows can witness every independence

For a finite family of sequences there is a finite prefix detecting zero on its entire span. To see this, take a nonzero generator $v$ and choose a coordinate $r$ with $v(r)=b\ne0$. Send each generator $x$ to

$$
P(x)=b x-x(r)v.
$$

This eliminates $v$. Apply induction to the remaining projected generators. Include coordinate $r$ in the resulting prefix. If a combination $x$ vanishes on that prefix, so does $P(x)$, which must vanish everywhere by the induction hypothesis. As $x(r)=0$, this implies $b x=0$, and hence $x=0$. Zero generators can be skipped. This proves `Observe.separate`.

Apply this to the tested column and its finitely many predecessors. A dependence holding on that prefix would already hold everywhere. Thus every globally independent column becomes visibly independent on all sufficiently long prefixes. Take a common cutoff for each fixed diagonal (`witness` and `stabilize`).

The finite algorithm `Observe.fits` uses the same pivot on the given rows. A relation among projected columns lifts by adding an integer multiple of the pivot column, with a nonzero multiplier on the target. This justifies both directions of the test (`Observe.fits_iff`). No floating-point calculation, primality assumption or external software occurs in the Lean argument.

It follows that the stabilized gain at each degree counts precisely the positions outside $U$. If $U$ is empty, all $d+1$ positions survive on every diagonal. Otherwise the uniform bound and eventual constant proved above apply. If the entire diagonal of degree $b$ never contributes all $b+1$ columns, stabilization forces a point of $U$ on it. This proves the one-degree test as well.

## 4. Structural classifications that avoid the rank test

### Every run divisible by a fixed integer

Fix $q\ge1$ and any rule $R$ on the ordered list of lengths. Define a new rule by requiring every length to be a multiple of $q$ and applying $R$ to the list after division by $q$. If $a$ counts $R$ and $b$ counts the new rule, then

$$
b_n=\begin{cases}
a_{n/q} & q\mid n,\\
0 & q\nmid n.
\end{cases}
$$

Indeed, replace each letter in a legal row word by $q$ copies. At block boundaries the prefix inequalities are multiplied by $q$, and within a block they hold by linearity between its two endpoints. Adjacent equal letters become part of the same maximal run. In reverse, split each run into chunks of size $q$ and take one letter per chunk. All three original row counts must be divisible by $q$. The inverse is unique. See `stretch_mem`, `stretch_surj`, `stretch_filter_perm` and `stretch_formula`.

The two sequences have the same recurrence status. A recurrence for $b$ evaluated at $qn$ retains only lags divisible by $q$ for large $n$. The leading polynomial becomes $p_0(qn)$, which is still nonzero. In the other direction replace lags by $q$ times their values and the polynomial variable by $n/q$. Clear denominators with a common integer. Off the multiples of $q$ every term is zero once the index exceeds the largest lag. This proves `dilation_iff` and `all_lengths_iff`.

Now also require the **original** first run to lie in $S$. The compressed first-run rule is $r\mapsto\mathbf 1_{qr\in S}$. The [first-run theorem](Proof.md) proves

$$
\boxed{\quad b\text{ is P-recursive}\quad\Longleftrightarrow\quad
\exists p\ge1,\,N\ge0\;\forall r\ge N,\quad
(qr\in S\ \Longleftrightarrow\ q(r+p)\in S).\quad}
$$

This is `multiples_boundary`. There is no restriction on how many runs the tableau has. With $q=2$, requiring every run to be even works. Requiring in addition that the first have length twice a square fails (`all_multiples` and `all_even_first_twice_square`). The latter is a condition on the first **and** all subsequent runs, with arbitrarily many tested runs.

### Any uniformly bounded number of accepted tableaux

For every rule satisfying $0\le a_n\le B$ for one constant $B$, P-recursiveness is equivalent to eventual periodicity of the counts (`bounded_rules`). Here is the finite-state reason. Freeze all values in a recurrence window. Each possible block yields an integer polynomial, and there are finitely many such blocks. Beyond the largest exceptional root every occurring block gives a polynomial identity. Two occurring blocks with identical past but different current values would give distinct constant multiples of the same nonzero leading polynomial on subtraction. This is impossible. The finite past therefore determines the next value on the tail. A repeated state gives a periodic tail. Conversely a period immediately gives a recurrence. The Lean proof obtains a uniform threshold by evaluating at one nonzero value of the leading polynomial and bounding the frozen past there.

### Every rule on a fixed set of templates at varying scales

Fix a base width $m\ge1$. For each positive scale $s$ choose **any** rule $R_s$ on the ordered lengths of width-$m$ tableaux. At width $sm$, require all lengths divisible by $s$ and apply $R_s$ to the quotients. Exclude every other positive width. This defines one fixed predicate on lists, since a list determines its width and hence its scale.

Let $t_s$ be the number of base tableaux accepted by $R_s$. Then the new count at $sm$ equals $t_s$ by compression. The numbers $t_s$ are uniformly bounded by the total at width $m$. By the bounded theorem and periodicity under zero insertion, **the count is P-recursive exactly when the accepted template counts $t_s$ are eventually periodic**. The masks themselves need not be periodic. This proves `resolution_iff`.

If one fixed nonempty collection of templates is switched on and off according to a Boolean sequence, the condition reduces to eventual periodicity of the switch (`gate_iff`). For example, require every run to be exactly half the width and the common length to be in $S$. For $n=2s>0$ the only two possible compressed words are $121323$ and $123123$. The count is two when $s\in S$ and zero otherwise, and it vanishes at odd widths. This gives the odd-length and square-length examples `half_odd` and `half_squares`. Here non-P-recursiveness for squares is also apparent from the unbounded gaps of zeros.

## 5. Why finite data can be deceptive

Two different statements are worth separating.

1. **Long windows of maximal gain.** For any degree limit $D$, lower bound $B$ and length $L+1$, some P-recursive first-run rule has an $M\ge B$ with $G_R(N,d)=d+1$ simultaneously for $M\le N\le M+L$ and $0\le d\le D$. To construct it, start with the square-first rule, which is non-P-recursive. Choose $M$ large enough for every degree up to $D$. Copy that rule through length $M+L+D$, then turn it off permanently. The modified mask is eventually periodic, and every inspected count is unchanged. See `gain_congr` and `full_window`.
2. **No finite rule queries can decide the general case.** Fix any rule $R$ on lists of lengths and any total-length cutoff $B$. Two rules can agree with $R$ on every list of sum at most $B$, then switch respectively to first-even and first-square. Counts change to those of the two new rules once $3n>B$. A finite initial change preserves recurrence status, so the outcomes are opposite. See `splice_iff`, `opposite_rules` and `no_local_decision`. A finite adaptive interrogation has a largest total length among the lists queried on a given execution. Both extensions reproduce that execution. The formal theorem states the failure of local determination, without a model of computer programs.

The second result concerns predicates on unrestricted lists. It does not say that no special rule can have a finite symbolic proof. It also leaves open decision questions for restricted input languages.

## 6. Exact finite checks and sources

The independent [Python check](check_rank.py) uses a ballot dynamic program which delays a test until a run ends. It cross-checks increasing row fillings through width five and several closed formulas through width 32. It computes finite ranks by integer row operations, then provides a minor for each rank with a nonzero determinant checked by fraction-free elimination and reduction modulo $1,000,000,007$. The [full table](Rank-tests.txt) and [66 certificates](Rank-certificates.json) use rows $0,\ldots,27$ and total degrees $0,\ldots,5$. First-only masks test zero at the empty word as in `onlyFirst`. Rules checking all existing runs in a prefix accept the empty word vacuously.

| Rule | New independent columns at degrees 0 through 5 on these rows |
| --- | --- |
| Unrestricted | 1, 2, 3, 3, 3, 3 |
| Every run even | 1, 2, 3, 4, 4, 4 |
| First run odd | 1, 2, 3, 4, 5, 6 |
| First run square | 1, 2, 3, 4, 5, 6 |
| First two runs at least two | 1, 2, 3, 4, 5, 4 |
| Every run odd | 1, 2, 3, 4, 5, 6 |

First-odd and first-square have the same gains in this table and opposite recurrence status in Lean. These numerical checks do not enter the proofs. A finite nonzero minor certifies independence on its columns. A finite rank drop alone does not certify a recurrence valid for all later rows.

### Prior work and limits

* [Niu, Theorem 2](https://arxiv.org/pdf/2610.03038#page=2) gives an explicit recurrence for a first run of even length. [Question 16](https://arxiv.org/pdf/2610.03038#page=11) asks the broader boundary question.
* [Kauers and Zeilberger, pp. 3 and 6–7](https://arxiv.org/pdf/2006.10205#page=3) consider restrictions by row and use finite modular systems. [Vincent Zhu, Theorem 1](https://arxiv.org/pdf/2612.33707#page=1) proves non-P-recursiveness for the two particular rules “every run odd” and “no singleton run”. The new Lean file does not prove or import Zhu's theorems.
* Filtered operator spaces, their Hilbert functions and standard monomials are established methods. See [Frédéric Chyzak, §§3.2–3.3](https://mathexp.eu/chyzak/Publications/Chyzak-1995-MFO.pdf#page=24) and [Aschenbrenner and Leykin, §3.3](https://arxiv.org/pdf/0710.4945#page=17). Multiplication by $n$ and forward shift $S$ satisfy $Sn=(n+1)S$. Our total-degree columns are the images of these operators on one sequence. The Lean proof is elementary and does not assume a general dimension theorem for operator algebras.

No priority claim is made. The rank criterion works for any integer sequence and is specialized here to actual tableau counts. It leaves a separate mathematical task of deriving direct criteria from particular rule descriptions, such as classifying the allowed sets applied identically to every run without first analysing their counts.
