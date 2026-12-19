# The joint radical of several Euclid steps

19 December 2026 · [Fable handoff](handoff_2026-12-19.md) · [PF1 proof](PF1JointRadical.lean) · [joint check](join_pf1_radical.py)

Write $P_i=\mathrm{prod}(i)$, $E_i=P_i+1$ and $p_i=\mathrm{seq}(i+1)=\operatorname{lpf}(E_i)$. Thus $P_0=2$ and $P_{i+1}=p_iP_i$. All results below use this sequence.

**At any stage $N$, take earlier stages $i<N$ with $P_i^A\ge P_N$. With at most $B(A,\delta)$ exceptions, the product of the primes occurring exactly once in $E_i$ and still unselected at $N$ exceeds $P_i^{1-\delta}$.** Here $A,\delta>0$ are fixed. The primes in the product are strictly larger than the greedy choice at $i$. The bound on exceptions is independent of $N$. It can exceed the number of eligible stages when growth is rapid.

This also gives independent square classes in every sufficiently long block, and enough of them below a prescribed height to bound a sum over primes. It leaves the parity of $v_{p_i}(E_i)$ open. **Mullin's conjecture remains open.**

## The input from the OpenAI library

The useful intermediate result is [jointRadicalBound](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/NumberTheory/Vojta/Unbounded/LinearForms/Bounds.lean) with [this statement](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/NumberTheory/Vojta/Unbounded/LinearForms/JointRadical.lean). It gives a single exceptional polynomial and counts a place only once across a tuple of marked lines. We only need the base field $\mathbf Q$, points $z_j=-x_j$ for positive integers $x_j$, and field cost parameter 1.

For every $k$ and $\eta>0$ there is a nonzero polynomial $F$ in $k$ variables over $\mathbf Q$ and a real $C$ such that if $F(-x_1,\ldots,-x_k)\ne0$ then

$$
 (1-\eta)\sum_j\log x_j \le \log R+C
$$

for any positive integer $R$ divisible by each prime of each $x_j(x_j+1)$. This is `EuclidRadical.JointBound`. The joint proof of `PF1Joint.input` uses the height of an integer and the product formula. At a finite place where $R$ is a unit, both $z_j$ and $1-z_j$ are units for all $j$. Otherwise the one value-group step is at most $-\log |R|_v$. At infinity the correction is $\log R-\log|R|_\infty=0$. The mean of the local upper bound is $\log R$.

## Why the exceptional polynomial causes only bounded losses

[JointRadical.lean](../../EM/Population/JointRadical.lean) proves a more general statement for the divisors of **any** integer $M>0$. Put
$$
 U_M(y)=\prod_{p\mid y,\ p\nmid M}p,\qquad
 S_M(y)=\prod_{p\parallel y,\ p\nmid M}p.
$$

Consider divisors $x$ of $M$ with $\log M\le A\log x$ and $\log S_M(x+1)\le(1-\delta)\log x$. We have $U_M(y)^2\le yS_M(y)$, so
$$
 \log U_M(x+1)\le(1-\delta/2)\log x+\log 2.
$$
Choose $k>8A/\delta$ and $\eta=\delta/4$. If there are more than $\deg F$ such divisors, Schwartz–Zippel on their negatives gives a tuple off the exceptional locus. The tuple may have repeated entries, which the bound permits. Take
$$
 R=M\prod_j U_M(x_j+1).
$$
All $x_j$ divide the one common $M$. Consequently
$$
 2\log M\le (\delta/4)\sum_j \log x_j\le\log M+C+k\log 2.
$$
This bounds $M$ itself. Otherwise the number of divisors under consideration is at most $\deg F$. This proves `few_divisors`. Taking $M=P_N$ gives `few_depleted` by injectivity of $i\mapsto P_i$. The new information comes from sharing $M$ across many coordinates. Applying ordinary abc separately at each coordinate would pay for the running product at each step.

## Square classes without a valuation assumption

[EuclidSquareClasses.lean](../../EM/Population/EuclidSquareClasses.lean) writes $E_i=a_i^2 b_i$ with $b_i$ squarefree. Since $E_i\equiv3\pmod4$, we have $b_i>1$, so $p_i\le b_i$. This is the use of minimality. It allows $p_i$ to disappear from $b_i$ altogether.

* **Large kernel in every block.** For an absolute $L\ge2$ and every $n$ there is $i\in[n,n+L)$ with $b_i^L>P_n$. If the product grows past $P_n^2$ in $L$ steps, one of the multipliers has $p_i^L>P_n$. Otherwise use the divisor estimate with $A=2$ and $\delta=1/2$ on the first $L-1$ steps, taking $L-1$ greater than the exception bound. The surviving simple part divides $b_i$.
* **Escape from a prescribed set.** For each integer $A\ge0$, there is a block length working for all $n$ and all $1\le M\le P_n^A$. In that block some $b_i$ has a prime outside $M$. Test a first block ending at $N$. If $P_N>P_n^{AL}$, the large-kernel lemma in the next $L$ steps gives $b_i>M$. Otherwise use the divisor estimate with common integer $MP_N$ and exponent $2AL+1$. A large simple part outside $MP_N$ suffices. Inductively take $M$ to be the product of the previously chosen Euclid numbers. The last chosen member of a proposed square product has an odd valuation at a prime absent from all earlier members. This proves `every_block` for every required rank $r$.
* **Cost in height.** Given $M\ge2$, take the first $n$ with $P_n\ge M^L$. Then $E_n\le M^{2L}$ since $E_{n+1}\le E_n^2$. Within the next $L$ steps there is $b_i>M$ and $E_i\le M^{2L2^L}$. Starting with 2 and multiplying by each new $E_i$ gives $r$ independent classes with $2\prod E_i\le 2^{D^r}$ for an absolute integer $D\ge2$ (`height_rank`). The time bound and the height bound come from separate constructions.

## A sign count and a geometric application

[EuclidPatterns.lean](../../EM/Population/EuclidPatterns.lean) proves that for any signs $\tau_{j,i}$ the following set of odd primes has a convergent reciprocal sum, uniformly in the signs,
$$
 \left\{q:\ (E_i/q)=\tau_{\lfloor\log_2 q\rfloor,i}\ \text{whenever }E_i^2\le q\right\}.
$$
For each rank $r$ take the height construction and write $M$ for the odd product of the $r$ Euclid numbers. Each step adds one new odd prime of odd valuation. Once the signs at the other prime factors of $M$ are known, the $r$ missing signs are determined in order. With $s$ distinct prime factors this leaves at most $2^{s-r}$ possible patterns. Fable's [Brun–Titchmarsh count](../../EM/Population/QuadraticPattern.lean) at modulus $4\operatorname{rad}(M)$ gives the saving $2^{-r}$. For a fixed integer $d$ sufficiently large and $j\ge d^{r+1}$ the reciprocal sum on $[2^j,2^{j+1})$ is at most $2C/(d^r2^r\log 2)$, where $C$ is the Brun–Titchmarsh constant. Summing up to $j<d^{r+2}$ costs $O(d^2 2^{-r})$.

[GeometricScreen.lean](../../EM/Population/GeometricScreen.lean) strengthens the [adjacent-pair test](../../EM/Population/GeometricDivisors.lean) at length $d$ by also requiring $E_i^d=1\bmod p$ for every $E_i^2\le p$. Testing $i<p$ suffices. When $p-1\mid d$, this is automatic by Fermat. In particular it preserves the exact criterion for absence through the tested prefix, the full missed-prime lower bound and the equivalence between Mullin and arbitrarily small mean costs.

At index $2m=(p-1)/\gcd(d,p-1)$ every tested early number is a square modulo $p$. Thus the possible primes are in the summable set for the all-positive prescription. Each contributes at most $2mX/(p-1)\le4mX/p$ times through length $X$. This proves a bound $KmX$ with the **same** $K$ for every $m\ge1$ and every choice of prefix lengths. In particular the screened index-two count is $O(X)$.

**Scope.** The original pair test only asks for one square in each adjacent pair at even index. Independent individual square classes need not give independent adjacent pairs. The new bound uses the extra test. It gives no summable bound over all indices. At index one every missed prime still contributes at every multiple of $p-1$. Neither the large kernels nor the delayed selections force a hit $P_i\equiv-1\pmod q$ at a fixed least missing prime $q$. An all-prime tail would still satisfy these results.

## Reproduction

The EM project pins Lean 4.35.0. Its new modules state the two external inputs as hypotheses. PF1 used the existing OpenAI checkout at `d8a83e95f`, Lean 4.34.1. The first run built `OAI.NumberTheory.Vojta.Unbounded.LinearForms.Bounds` and `OAI.NumberTheory.Transcendence.Arith.AlgHeight.Int` there. No remote source files were edited. From the EM root run

```sh
lake build EM
python3 docs/analysis/join_pf1_radical.py | ssh 10.20.0.167 \
  'cd /data/lean/openai-math/lean && ~/.elan/bin/lake env lean --stdin'
```

The joint check discharges both inputs. It reports only `propext`, `Classical.choice` and `Quot.sound` for `PF1Joint.retained`, `large_kernel`, `every_block`, `height_rank`, `signs` and `even_bound`. The last theorem covers any finite families of primes passing the extra test at the given even index. Its specialization to the adjacent-pair sieve and the Mullin equivalence compile in EM. Lake warns of local modifications to dependency checkouts on PF1. This check uses those installations and does not audit or cleanly rebuild their sources.
