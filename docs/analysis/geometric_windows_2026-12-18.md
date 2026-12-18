# Geometric sums on the greedy Euclid–Mullin orbit

18 December 2026 · [Window averages](window_averages_2026-12-18.md) · [Earlier spectral bounds](pf1_tensor_2026-12-18.md) · [Shared-divisor estimates](geometric_sieve_2026-12-18.md)

Write $P_n$ for the product of the selected primes through index $n$, starting at $P_0=2$. Put $E_n=P_n+1$, $p_n=\operatorname{minFac}(E_n)$, so $P_{n+1}=p_nP_n$. A prime is *missed* if it is never selected.

**A restriction on any counterexample.** Fix a sufficiently late $n$. Suppose a prime $q\ge5$ is missed. For every $Q=q^{k+1}$ and $D\ge1$, there are at least $(D+1)/10$ distinct primes $r<E_n^{DQ}$ with

$$
r\equiv1\pmod Q,\qquad v_r(E_n^{r-1}-1)=1.
$$

Each such $r$ in the constructed set is either missed itself or selected at a step $i>n$ with

$$
P_{i+1}\equiv P_i\pmod Q,\qquad
\exists t>p_i,\quad t\text{ prime},\quad t\mid E_i,\quad t\not\equiv0,1\pmod q.
$$

Thus every selected member forces a distinct step with an available alternative that would change the residue modulo $q$. The lower bound holds for the **union** of the two outcomes. Neither outcome is ruled out. In particular there is no bound here on the time to select any member.

The proof combines `Joint.many` checked on PF1 with [`GeometricOrders.pool_spec`](../../EM/Population/GeometricOrders.lean). The stage threshold is uniform in $q,k,D$. Primes 2 and 3 occur directly. The argument does not prove Mullin's conjecture (MC).

## How the PF1 proofs enter

The [OpenAI math snapshot](https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676) on PF1 was unchanged from the earlier spectral check. Three parts are useful here.

* [Beal, §8, Theorem 8.1](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Beals-conjecture-and-primes-of-order-three-December-14-2026/paper.pdf) studies $(x^d-1)/(x-1)$. If every prime in that quotient has multiplicity at least three, all primes of multiplicity one or two in $x^d-1$ divide $x-1$. Equation (8.1) charges their product against the gain from the high multiplicities in $x^d$. We reuse the primitive sum and the separation of exceptional primes. Our conclusion concerns multiplicity **one**, allows a prescribed exclusion set, and is asymptotic. The joint proof does not invoke the paper's repunit theorem.
* [The abc conjecture, §§1–2](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/The-abc-conjecture-December-11-2026/paper.pdf) explains the finite obstruction used by [`ABC/Main.lean`](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/NumberTheory/ABC/Main.lean). Different matrices can have the smallest norm at different places. The product formula for one matrix cannot control the sum of those minima. The proof couples the matrices through simultaneous polynomial identities to high order, with an identity constraint at a chosen target. The tensor comparison then exploits the proportional saving in height across a separated list. In Lean, `Rational.reduction finite_obstruction` gives a bound with a multiplier. Applying it at half the requested exponent increment bounds the radical of every exception, hence the height. The actual input below is `OAI.NumberTheory.ABC.abc`.
* [Simultaneous adelic comparison, §2.2](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/paper.pdf) illustrates the scale issue. At rational rank $s$ the sum of local rank drops weighted by $\log p$ is at most $s\log\|T\|_F$. A fixed prime dividing an integer once contributes only $\log p$. An estimate allowing a positive fraction of the height in losses can absorb this at arbitrarily large heights. The counting argument below instead bounds the **total contribution of one prime across lengths** using its order. It is elementary and needs no additional tensor theorem.

## From the radical to a count

Fix $E=E_n$, $m\ge1$, $k\ge0$, $q\ge5$. Set $d=m q^{k+1}$, $X=E^{m q^k}$, $M=X^q=E^d$, $Y=M-1$ and $B=(X-1)(2^d-1)$. Define

$$
F_m=\{r\text{ prime}:v_r(Y)=1,\ r\nmid B\},\qquad U_m=\prod_{r\in F_m} r.
$$

The first exclusion removes all primes already selected through $n$ and the preceding geometric length. The second removes **every candidate** in the fixed divisor test at length $d$ below.

Apply abc with $\varepsilon=1/19$ to $1+Y=M$. Outside a bounded set of heights,

$$
 M^{19}\le \operatorname{rad}(YM)^{20}\le (X\operatorname{rad}Y)^{20},
 \qquad \operatorname{rad}(Y)^2\le Y B U_m.
$$

Indeed each repeated prime contributes its square already in $Y$. Every simple prime divides $B$ or $U_m$. Consequently $M^9\le (X^2B)^{10}U_m^{10}$. For $E\ge1024$,

$$
(X^2B)^{10}\le X^{30} 2^{10d}\le M^6 M=M^7,
\qquad M\le U_m^5.
$$

All these conditions hold once $n$ is sufficiently large, independently of the other parameters. See [`power_gap` and `fresh_mass`](DihedralGap.lean). This proof gives no numerical threshold.

For prime $q$, the order of $E^m$ modulo $r\in F_m$ is exactly $Q=q^{k+1}$, since its $Q$-th power is one and its $q^k$-th power is not. Hence $Q\mid r-1$. Each $r$ is odd. Lifting the exponent in both directions gives

$$
1=v_r(E^d-1)=v_r(E^{d(r-1)}-1)=v_r(E^{r-1}-1)+v_r(d).
$$

Thus $r$ is non-Wieferich to base $E$ and $r\nmid d$. At a fixed $m$ the sets for different $k$ are disjoint. At a fixed $k$ we must allow repetitions as $m$ varies.

Let $A=E^Q$ and $S=\bigcup_{m=1}^D F_m$. For $r\in S$ put $c=\operatorname{ord}_r(A)$. Then $r\le A^c$ and $r$ occurs only at multiples of $c$. Its total contribution to the product over $m$ is at most $(A^c)^{\lfloor D/c\rfloor}\le A^D$. Therefore

$$
 A^{D(D+1)/2}\le\left(\prod_{m=1}^D U_m\right)^5\le A^{5D|S|}.
$$

This proves the count. If $r$ is selected, it must be after step $n$ since $r$ divides neither $P_n$ nor $E_n$. Its congruence fixes the accumulator modulo $Q$. For missed $q$, $E_i\not\equiv1\pmod q$, so at least one of its prime factors is not one modulo $q$. The least factor $r$ is one modulo $q$ and exceeds $q$, hence this other factor is larger and nonzero modulo $q$. See [`choice_of_fixed_step`](../../EM/Population/PowerPredecessor.lean).

## What would prove Mullin

For $d>0$ define

$$
 S_d(n)=\sum_{j<d} E_n^j,\qquad
 R_d(n)=\operatorname{oddPart}\left(\frac{S_d(n)}{\gcd(S_d(n),d)}\right).
$$

At an odd prime $p$ with $p-1\mid d$, [`GeometricCore`](../../EM/Population/GeometricCore.lean) gives

$$
 p\mid R_d(n)\ \Longleftrightarrow\ p\nmid P_n E_n.
$$

For $p\mid P_n$, lifting the exponent gives $v_p(S_d(n))=v_p(d)$, so normalization cancels it. For $p\mid E_n$ the sum is one modulo $p$. In the remaining case $v_p(R_d(n))=v_p(E_n^{p-1}-1)$, even if $p\mid d$. Consecutive Euclid numbers are coprime. A hit where a smaller prime was selected is therefore covered by the next term.

Three exact tests follow.

1. [Fixed divisors](../../EM/Population/GeometricWindows.lean). MC holds iff for each $d$, every prime dividing $S_d(n)S_d(n+1)$ for all $n$ divides $d$. A missed $p$ witnesses failure at $d=p-1$.
2. [One sequence](../../EM/Population/GeometricCore.lean). Set $T_n=R_{n!}(n)$. A missed prime divides every sufficiently late $T_n$. The least-prime rule ensures it has only finitely many hits. A selected prime divides no $T_n$ after capture. Thus MC holds iff there are coprime pairs $T_i,T_j$ with $j>i$ and $i$ arbitrarily large.
3. [Two observations](../../EM/Population/GeometricSigns.lean). For $B\ge2$ and $B<q\le2B+1$ prime, put $d=B!$. Require $E_n,E_{n+1},S_d(n),S_d(n+1)$ all nonzero modulo $q$, and $S_d(n)\ne p_nS_d(n+1)$ modulo $q$. This holds exactly after capture when $p_n\not\equiv1\pmod q$. Indeed $q-1\mid2d$, so unit powers are signs. MC is equivalent to simultaneous success at arbitrarily late starts for every such band. Under MC use Dirichlet's theorem to select a late multiplier congruent to $-1$ modulo $(2B+1)!$.

### Finite intersections and an average

Let $G_d(n)=\gcd(2^d-1,R_d(n)R_d(n+1))$. Let $H_d(t)$ be the set of primes dividing every $G_d(n)$ for $0\le n\le t$. Every member is absent through index $t+1$. For $p-1\mid d$ absence is also sufficient. The [certified checks](GeometricExamples.lean) give $G_{10}(0)=11$ and $G_{10}(10)=31$. Four starts $0,1,4,10$ already give $H_d(10)=\varnothing$ for all $1\le d\le15$. The same file checks that $11^2\mid3^5-1$, whereas 11 occurs just once in $1807^5-1$ and qualifies for $F_1$ at $n=3,q=5,k=0$. It is later selected at index 11, after 5 at index 6.

Choose any finite prefix length $s(d)$ for each $d$. For every finite set $F$ of missed primes,

$$
 \sum_{p\in F}\left\lfloor\frac{D}{p-1}\right\rfloor
 \le C(D,s):=\sum_{d=1}^D |H_d(s(d))|.
$$

[GeometricDivisors](../../EM/Population/GeometricDivisors.lean) proves that a bound $C(D,s)\le cD$ along an unbounded subsequence, allowing $s$ to vary, implies $\sum_{p\in F}1/(p-1)\le c$ and Weak Mullin. Having such bounds for every $c>0$ is equivalent to MC. Even an unbounded saving per length against $\sum_{p\le D+1}\lfloor D/(p-1)\rfloor$ implies divergence of the sum of reciprocals of selected primes, hence infinitely many stages with at least two distinct prime factors.

[GeometricProducts](../../EM/Population/GeometricProducts.lean) bounds any surviving prime. If $p\mid G_d(2i)$ for $0\le i<k$ and $\prod_i(b_i+1)>d$, then

$$
 p\le\prod_{i<k} E_{2i+1}^{b_i}.
$$

Choose one endpoint of each pair whose Euclid number is a $d$-th root of unity modulo $p$. The Euclid numbers are multiplicatively independent. At the first differing exponent, the prime selected there divides no later Euclid number. Thus there are more than $d$ distinct integer products in the box. If the displayed bound failed they would remain distinct modulo $p$, impossible in the group of $d$-th roots.

**Remaining obstacle.** The count from PF1 can be large even after excluding $2^d-1$. In fact [`simple_core` and `excluded`](../../EM/Population/GeometricOrders.lean) prove that every counted factor occurs once in $R_d(n)$ and none can belong to $H_d(t)$ at that length. This isolates what a radical estimate alone leaves uncontrolled. A useful next estimate would bound the average number of *shared* factors of the adjacent products. For instance, an absolute bound on $C(D,s)/D$ along a subsequence would already yield Weak Mullin. No such bound has been proved here.

## Verification

The six library modules are imported by `EM.lean` and require no PF1 axioms. The standalone [DihedralGap](DihedralGap.lean) results take ABC explicitly on EM's Lean 4.35.0. The [joint script](join_pf1_gap.py) checks the selected EM definitions, the orbit argument and the application of OpenAI's ABC on PF1's Lean 4.34.1. The checks for `Joint.many`, `Joint.fresh_mass`, `Joint.layers` and `GeometricOrders.pool_spec` report only `propext`, `Classical.choice` and `Quot.sound`. PF1 used its existing builds and Lake reported local changes in dependency checkouts. This was not a clean rebuild or an independent audit of those dependencies.

From the EM root, with the [PF1 prerequisites](pf1_tensor_2026-12-18.md#verification) already built, run

```sh
lake build EM
checkdir=$(mktemp -d)
lake env lean -DautoImplicit=false -R docs/analysis -o "$checkdir/DihedralGap.olean" docs/analysis/DihedralGap.lean
lake env sh -c 'LEAN_PATH="$1:$LEAN_PATH" lean -DautoImplicit=false docs/analysis/GeometricExamples.lean' sh "$checkdir"
python3 docs/analysis/join_pf1_gap.py | ssh 10.20.0.167 \
  'cd /data/lean/openai-math/lean && ~/.elan/bin/lake env lean --stdin'
```
