# What a missed prime costs in pair counts

18 December 2026 · [Quadratic windows](quadratic_windows_2026-12-18.md) · [Lean checks](QuadraticExamples.lean) · [Geometric sums and common divisors](geometric_windows_2026-12-18.md)

**The main open estimate concerns one explicit divisor sum on the orbit from 2.** A bound by any fixed multiple of its natural scale would prove Weak Mullin. A factor arbitrarily close to one would prove Mullin. The latter requires near-minimal collision counts at every fixed modulus. A separate test with a factor of two avoids that requirement.

## A sum that uses ordinary prefixes

Write $P_0=2$, $p_i=\operatorname{lpf}(P_i+1)$, $P_{i+1}=P_i p_i$ and $A_i(h)=\prod_{t<h}p_{i+t}$. For $i\le j$ put

$$
d(i,j)=(A_i(j-i)-1)(P_i+P_j+1),\qquad d(j,i)=d(i,j).
$$

For a cutoff $X$ and a prefix of $M$ stages define

$$
D_X(M)=\sum_{0\le i,j<M}\ \sum_{\substack{1\le m\le X\\ m\mid d(i,j)}}\varphi(m).
$$

Every positive modulus up to $X$ contributes on the diagonal. Composite moduli can split between the two factors, so testing whether one of the factors vanishes modulo $m$ would undercount.

[`WindowDivisors.PrefixBound δ`](../../EM/Population/WindowDivisors.lean) asks for arbitrarily large $X$, each with arbitrarily large $M$ such that

$$D_X(M)\le (1+\delta)XM^2.$$

The order matters. For fixed $X$ the diagonal contributes $M\sum_{m\le X}\varphi(m)$ and is negligible as $M$ grows. Under this hypothesis with $\delta\ge0$, every finite set $F$ of primes missed forever satisfies

$$
1+\sum_{p\in F}\frac1p\ \le\ \prod_{p\in F}(1+1/p)\ \le\ 1+\delta .
$$

This is `missed_factor` and `missed_weight`. One fixed $\delta$ gives `weakMullin_of_prefix`. Taking $\delta=1/(2q)$ rules out a miss of $q$, so the bound for every positive $\delta$ gives `mullin_of_prefix`. No upper estimate of this strength is proved here.

## Proof of the lower bound

For a common start $n$, put $V_n(i)=A_n(i)(P_{n+i}+1)$. Write $C_m=C_m(n,N)$ for the number of ordered pairs $i,j<N$ with $V_n(i)\equiv V_n(j)\pmod m$. Include zero residues and the diagonal. Set

$$E_X(n,N)=\sum_{m=1}^X\varphi(m) C_m(n,N).$$

1. **Cancellation.** For $i\le j$ the exact difference is $V_n(j)-V_n(i)=A_n(i)d(n+i,n+j)$. Each prime occurs at most once in the sequence. For fixed $X$ we can therefore choose $n$ so that every subsequent multiplier exceeds $X$. Cancellation modulo every $m\le X$ gives $E_X(n,N)\le D_X(n+N)$ for every $N$ (`prefix_bound`). For this $X$ take the prefix length large enough to absorb the fixed $n$, losing any prescribed $\varepsilon>0$ in the constant (`averaged_of_prefix`).

2. **Local losses.** If $p\mid P_n$, the observations reduce to the unit $A_n(i)$ modulo $p$. Otherwise $P_nV_n(i)=P_{n+i}(P_{n+i}+1)$ restricts the observations to at most $(p-1)/2$ nonzero values for odd $p$, plus possibly zero. Since $2\mid P_n$, the total number is always at most $p-1$. For any fixed finite $F$ of permanently missed primes, zero disappears at every sufficiently late start. Indeed $p\mid P_i+1$ forces $p_i\le p$ by greediness, which can happen only finitely often. This is the use of [finite hitting](../../EM/Population/SecondChance.lean) in [`late_half`](../../EM/Population/WindowEnergy.lean).

3. **Composite moduli.** The number of observed residues modulo $m$ is at most the product of the individual image sizes over $p\mid m$, times $m/\operatorname{rad}(m)$. One can label a representative $0\le z<m$ by its prime residues and $\lfloor z/\operatorname{rad}(m)\rfloor$ (`lift_bound`). If $r_m$ primes of $F$ divide $m$, the support at a sufficiently late start has size at most $\varphi(m)/2^{r_m}$. Cauchy–Schwarz gives $\varphi(m) C_m\ge 2^{r_m}N^2$ (`simultaneous`).

4. **Summing the loss.** Count all subsets of the $r_m$ primes. A subset $S\subseteq F$ contributes at each multiple of its product. Thus `subset_sum` gives

$$
E_X(n,N)\ \ge\ N^2\sum_{S\subseteq F}
  \left\lfloor\frac{X}{\prod_{p\in S}p}\right\rfloor
\ \ge\ N^2\left(X\prod_{p\in F}(1+1/p)-2^{|F|}\right).
$$

The floor error is harmless because $F$ is fixed first. The proof uses no independence assumption.

There is a subtlety when starting directly from `WindowEnergy.Averaged δ`, which allows the start $n$ and length $N>0$ to vary with $X$. One must show that good samples escape the finitely many early hits. Even including zero, a prime $p\ge5$ absent at the start has at most $(p+1)/2\le3(p-1)/4$ possible values. For any finite set $F$ of such primes, the same argument with $(4/3)^r\ge 1+r/3$ gives

$$
E_X(n,N)\le(1+\delta)XN^2\quad\Longrightarrow\quad
X\left(\sum_{p\in F}1/p-3\delta\right)\le |F|.
$$

For bounded starts, all primes above a fixed bound are absent. Divergence of the prime reciprocal sum contradicts this inequality for large $X$, uniformly in $N$ (`bounded_starts`). This justifies applying the sharper loss to the moving windows.

## How much uniformity would this buy?

[`WindowLifting.monotone`](../../EM/Population/WindowLifting.lean) gives, without a late-start assumption,

$$
k\mid m\quad\Longrightarrow\quad\varphi(k) C_k\le\varphi(m) C_m\qquad (m>0).
$$

For $m=pk$ each residue class at $k$ splits into at most $p-1$ observed classes if $p\nmid k$ and at most $p$ otherwise. Apply Cauchy–Schwarz in each class and iterate. In particular every term is at least $N^2$. The loss at $k$ is repeated on its multiples, so

$$E_X(n,N)-XN^2\ \ge\ \lfloor X/k\rfloor\,(\varphi(k)C_k-N^2).$$

Hence `Averaged δ` for every $\delta>0$ is **equivalent** to the following requirement. For every $k>0$ and every $\varepsilon>0$, there is a sample $n,N$ with $N>0$ and $\varphi(k)C_k\le(1+\varepsilon)N^2$. For the reverse implication take one sample at $X!$ and descend to each $m\le X$ (`near_mean_iff`). The equivalence concerns the moving-window statement. Only the implication from ordinary prefixes to moving windows is claimed here.

This puts a limit on the appeal of the average as a route to full MC. A single fixed upper constant is still interesting. It gives Weak Mullin, which by [`CompositeFloor`](../../EM/Population/CompositeFloor.lean) and [`PowerPredecessor`](../../EM/Population/PowerPredecessor.lean) implies infinitely many stages with at least two distinct prime factors in $P_i+1$.

## A weaker target for one prime

If $q$ is missed, there is a $B$ such that for every $n\ge B$, every $N$ and every positive $k$ coprime to $q$,

$$
(q-1)C_{qk}(n,N)\ \ge\ 2C_k(n,N).
$$

Indeed each fibre over $k$ then splits into at most $(q-1)/2$ classes modulo $qk$ (`relative_loss`). The strict reverse inequality at arbitrarily late starts, with **one freely chosen** $k,N$ per test for each prime $q\ge5$, would prove MC (`mullin_of_relative`). This asks for dispersion modulo $q$ among the pairs already agreeing modulo $k$. It imposes no upper bound on $C_k$. For $k=1$ the right side is $2N^2$. Testing $q=2,3$ would fail even under perfect uniformity, and those primes occur directly.

A finite example illustrates the information lost in the counts. At $n=6$ the six residues modulo $5$ are $1,1,1,4,4,4$. The pair test cannot give a strict improvement for any $k$ coprime to $5$. Yet no nonzero scale sends both $1$ and $4$ into the nonzero image $\{1,2\}$ of $x(x+1)$. Two observations already certify capture by this stage. See `five_pair_obstruction` and `five` in [the examples](QuadraticExamples.lean).

## Other ways to average

* **Fix a lag.** Let $J_q(h,T)$ count $i<T$ with $q\mid d(i,i+h)$. Call $h$ heavy if $3(q+1)J_q(h,T)\ge5T$ for arbitrarily large $T$. For a miss, every set of $3(q+1)$ offsets contains two with heavy positive difference. The earlier finite pair bound gives at least five ordered off-diagonal matches per offset on average on every translate. Summing over translates and using the finite number of differences fixes one lag along a subsequence. A maximal set with no heavy differences has size below $3(q+1)$, and its translates of the heavy set cover a final interval. Thus heavy lags have bounded gaps, with no numerical bound on the gap asserted. Arbitrarily long runs of lags with the strict reverse inequality eventually at each lag would prove MC ([`WindowLags`](../../EM/Population/WindowLags.lean)).
* **Test coverage at many moduli.** At the distinct prime factors of $m$, test whether more than a fraction $2^{-b}$ of the nonzero residue vectors occurs in some sample of offsets at a common start. Each modulus may use a different sample. A passing modulus has fewer than $b$ missed prime factors. For a finite set $F$ of missed primes put $a=\sum_{p\in F}1/p$ and $H_m=|\{p\in F:p\mid m\}|$. Counting multiples of $p$ and $pr$ gives $\sum_{m\le X}(H_m-a)^2\le(X+2|F|)a$. If a fraction $\eta>0$ passes along a subsequence, $a\le\max(2b,8/\eta)$ and Weak Mullin follows. At $b=1$ a miss excludes every multiple, so upper density one gives MC ([`WindowModuli`](../../EM/Population/WindowModuli.lean)).

## Where to look next

The fixed-constant estimate for $D_X$ and the relative test address different obstacles. For the former, group the off-diagonal terms by lag and keep the two factors together when summing over divisors. Bounds from the size of $d(i,j)$ alone deteriorate as $M$ grows with $X$ fixed. The first useful estimate would be a bound uniform in $X$ for the average cost per pair divided by $X$ along the stated subsequences.

For the latter, the finite example favors retaining the actual residue values. On samples without zeros, a miss forces a **common** scale in addition to the support bound. A specific next target is to bound the number of scales that survive as one appends successive observed values, using the least-prime rule. The obstruction is dependence between the candidate scale and the next multiplier. The seed-variation results in the earlier note explain why an average over different seeds cannot simply be substituted.

## Verification

The five modules above are imported by `EM.lean`. The [example check](quadratic_windows_2026-12-18.md#verification) also prints the axioms of the main results. They use only `propext`, `Classical.choice` and `Quot.sound`. All sufficient conditions in this note remain open on the infinite orbit from 2.
