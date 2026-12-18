# How long a prefix could prove Weak Mullin?

18 December 2026 · [Geometric sums and the PF1 input](geometric_windows_2026-12-18.md) · [Lean checks](GeometricExamples.lean)

**The early pairs give an almost linear bound. They cannot give a bounded mean.** Both statements hold on the greedy Euclid–Mullin orbit from 2. A separate use of the same sieve and the OpenAI ABC theorem shows that most lengths retain many simple factors by weight when all factors shared with the next stage are removed. Neither result proves Mullin's conjecture.

Write $P_n$ for the running product, $E_n=P_n+1$ and $p_n=\operatorname{minFac}(E_n)$, so $P_0=2$ and $P_{n+1}=P_n p_n$. Define

$$
S_d(n)=\frac{E_n^d-1}{P_n},\qquad
R_d(n)=\operatorname{oddPart}\left(\frac{S_d(n)}{\gcd(S_d(n),d)}\right).
$$

For a length $d$, let $H_d(t)$ consist of primes dividing $2^d-1$ and every product $R_d(n)R_d(n+1)$ for $0\le n\le t$. Test through start $s(d)$ and put

$$
C(D,s)=\sum_{d=1}^D |H_d(s(d))|,\qquad
W(D,s)=\sum_{d=1}^D \sum_{p\in H_d(s(d))}\lfloor\log_2 p\rfloor.
$$

A bound $C(D,s)\le cD$ along an unbounded sequence of cutoffs would imply convergence of the reciprocal sum of the missed primes. Allowing every $c>0$ would prove Mullin. The [earlier reduction](../../EM/Population/GeometricDivisors.lean) allows $s$ to depend on $D$.

## Upper and lower bounds on the same count

Put $m=\lfloor\sqrt{\log_2 D}\rfloor$ for $D\ge1$. If $s(d)\ge2m$ for all the lengths tested, then [GeometricMean](../../EM/Population/GeometricMean.lean) gives

$$
 C(D,s)\le W(D,s)\le D\,2^{4m+5}.
$$

In particular $C(D,s)^r\le D^{r+1}$ whenever $D\ge 2^{(9r+1)^2}$ for any fixed positive integer $r$ (`subpower`). The factor $2^{4m+5}$ still grows.

In the opposite direction, if $16\le z\le D$ and $s(d)+2\le z$ for every length tested, [GeometricFloor](../../EM/Population/GeometricFloor.lean) gives

$$
 \frac{C(D,s)}D\ge\log\log D-\log\log z-18.
$$

Indeed the primes in $(z,D]$ carry reciprocal mass at least $\log\log D-\log\log z-16$ by [MertensLower.window_recip_lower](../../EM/Population/MertensLower.lean). At most $z$ of them could have been selected by index $z-1$, with combined mass at most one. Every other prime $p$ contributes at each multiple of $p-1$ through $D$, because it is absent from every prefix used. Replacing the floors by real quotients costs at most one further unit after dividing by $D$.

Hence a bound $C(D,s)\le cD$ forces

$$
 z\ge D^{\exp(-c-18)}.
$$

The exponent is small but positive for each fixed $c$. Here $z$ bounds the number of selected primes through the last tested pair. The conclusion concerns the longest prefix used. It need not hold separately at each length. Taking all $s(d)=2m$ makes the lower bound tend to infinity. This rules out closing the gap by improving just the estimates on that prefix.

## Counting the same prime across lengths

[GeometricSieve](../../EM/Population/GeometricSieve.lean) works with any set $S$ of $M\ge2D$ distinct nonnegative integers bounded by $2^h$. Let $n_p$ count $1\le d\le D$ for which every member of $S$ is a $d$-th root of unity modulo $p$. For any finite family of primes,

$$
 \sum_p n_p\lfloor\log_2 p\rfloor\le 2Dh.
$$

For $n_p>0$, the gcd $e$ of the successful lengths is also successful, since each multiplicative order divides it. The number $u_p$ of distinct reductions is at most $e$, and $n_p\le D/e$. Cauchy–Schwarz gives at least $M^2/u_p$ ordered collisions including the diagonal. Writing $B_p$ for the off-diagonal count yields $M^2 n_p\le 2D B_p$. Finally, for distinct $x,y\in S$, the product of primes at which they coincide divides $|x-y|$. The total binary weight for this pair is at most $h$. Summation and cancellation of $M^2$ prove the claim.

The proof works for arbitrary integer weights $n_p$ satisfying $n_pu_p\le D$. This is the larger sieve argument used again below. It puts a single height bound on the losses at all primes, as suggested by the simultaneous comparison on PF1. The proof here is elementary.

### The sample on the Euclid–Mullin orbit

Use $k$ disjoint pairs beginning at $0,2,\ldots,2k-2$. Each survivor gives one of $2^k$ choices of endpoints at which $E_j^d\equiv1$. The seed 2 also satisfies the congruence. Index these $k+1$ bases by $i=0,\ldots,k$, with 2 first. Base $i$ has size at most $2^{4^i}$ by the growth bound on $E_j$.

Take products with exponents $0\le w_i<4^{k-i}L$. The selected prime at the first differing exponent divides no later base, so the products are distinct. Their number is $2^{k(k+1)} L^{k+1}$ and their binary height is at most $4^k L(k+1)$. Whenever the number is at least $2D$, sum the sieve inequality over all endpoint choices to obtain

$$
 W(D,s)\le 2D\,8^k L(k+1)\quad\text{if }s(d)+2\ge2k.
$$

Take $k=m+1,L=1$ for the stated upper bound.

## Consecutive bases and the PF1 result

Let $A=E_n$, $B=E_{n+1}\le A^2$, $L=\lfloor\log_2 A\rfloor$. For $t\ge1$, the products $A^i B^j$, $0\le i,j<2t$, are $4t^2$ distinct integers with binary height at most $12tL$. [GeometricOverlap.shared_bound](../../EM/Population/GeometricOverlap.lean) therefore gives, uniformly in $n$,

$$
 \sum_{d\le2t^2}\ \sum_{p\mid\gcd(A^d-1,B^d-1)}
 \lfloor\log_2 p\rfloor\le48t^3 L,
$$

where $d$ starts at one and the inner sum is over distinct primes.

At sufficiently late $n$, the [ABC argument](DihedralGap.lean) on PF1 gives $A^d\le U_d^5$ for every $d\ge5$. Here $U_d$ is the product of primes occurring exactly once in $A^d-1$ that divide neither $A-1$ nor $2^d-1$. This uses the specialization $q=d$, $m=1$, $k=0$ of `fresh_mass`, which allows composite $q$.

Split $U_d=V_d W_d$ with $W_d$ the product of those primes also dividing $B^d-1$. If $V_d^{10}<A^d$ then $A^d\le W_d^{10}$. Each prime $p$ satisfies $p\le2^{2\lfloor\log_2 p\rfloor}$. Thus for $t^2<d\le2t^2$ each failure costs at least $t^2L/20$ in the preceding sum. This proves the PF1 theorem `Joint.separated_lengths` for $t\ge2$,

$$
 \#\{t^2<d\le2t^2:V_d^{10}<A^d\}\le960t.
$$

The bound becomes nontrivial for $t>960$. Every prime counted in $V_d$ occurs once in $R_d(n)$ and is absent from $R_d(n+1)$ (`separates`). The result allows a small common prime to persist. The proof gives no explicit starting index $n$.

## A separate restriction on subgroup confinement

[MultiplierEscape](../../EM/Population/MultiplierEscape.lean) treats the actual selected multipliers $p_0,\ldots,p_{N-1}$. For each integer $b\ge0$ it constructs one exceptional set of primes with reciprocal sum at most $4\cdot2^{-b}$. Outside it, simultaneously for all $k\ge1,N\ge1$ with

$$
 2^{k^2+3N+3k+2+b}\le p,
$$

at most $k$ of those multipliers have any prescribed $d$-th power modulo $p$, for **every** $1\le d\le2^{k^2}$. In particular, at a missed prime each coset of every subgroup of order at most $2^{k^2}$ contains at most $k$ of the first $N$ multipliers. With $N=k+1$ this gives escape within that prefix. For instance, for $N=k^2$ the maximum allowed fraction in such a coset is $1/k$.

To see the uniformity, fix $k+1$ positions whose multipliers have equal $d$-th powers. Form monomials of total degree $k2^{k+1}$, letting the first $k$ exponents vary independently from 0 to $2^{k+1}-1$ and assigning the remaining degree to the last prime. Unique factorization makes the $2^{k(k+1)}$ integers distinct. They have binary height at most $k2^{N+k+1}$. Their reductions have a common $d$-th power and hence occupy at most $2^{k^2}$ residues. The larger sieve and a union bound over the positions give at most $2^{k^2+2N+2k+2}$ bad primes for these $k,N$. Above the stated cutoff their total reciprocal mass is at most $2^{-N-k-b}$. Summing gives the exceptional set estimate.

There is also a result with **no exceptions**. When $p>2^{k2^{2k+2}}$ the monomials for $N=k+1$ are all below $p$, so distinctness alone proves escape from every subgroup of order at most $2^{k^2}$. The results do not cover subgroups of index two in general, and escape alone does not force the ordered walk to hit $-1$.

## Implication for the strategy

The lower bound explains why one needs information from later stages. A concrete next target is to control the decrease in $|H_d(t)|$ between two long prefixes. At multiples of $p-1$ a surviving prime $p$ disappears exactly when the sequence selects it. Any argument using those multiples alone has to account for the actual greedy selections. Size estimates for the unshared factors leave this issue open.

## Verification

The five modules above are imported by `EM.lean`. The finite bounds, including `shared_bound`, use no ABC hypothesis. [DihedralGap.lean](DihedralGap.lean) proves `PairRadical.separated_lengths` with that hypothesis explicit. [join_pf1_gap.py](join_pf1_gap.py) discharges it against the installed OpenAI theorem on PF1. The [verification commands](geometric_windows_2026-12-18.md#verification) also check the new results. Local Lean 4.35.0 and the PF1 Lean 4.34.1 joint check report only `propext`, `Classical.choice` and `Quot.sound` for the checked conclusions. The PF1 check reused existing builds. Lake reported local changes in dependency checkouts.
