# What a proper power forces earlier in the Euclid–Mullin sequence

18 December 2026 · [PowerPredecessor](../../EM/Population/PowerPredecessor.lean) · [SilentChoices](../../EM/Population/SilentChoices.lean)

For the greedy sequence starting at 2, **infinitely many composite Euclid numbers are equivalent to infinitely many Euclid numbers with two distinct prime factors**. The proof of `PowerPredecessor.branching_iff` uses no external conjecture. This removes abc from the infinitude equivalence in the [PF1 investigation](pf1_2026-12-17.md). Both sides remain open.

Write $P_0=2$, $E_n=P_n+1$, $p_n=\operatorname{lpf}(E_n)$, $P_{n+1}=P_n p_n$ and $c_n=E_n/p_n$. Call $i$ a branching stage if $E_i$ has at least two distinct prime factors. A prime is missing at $n$ if it does not divide $P_n$. A permanently missed prime is missing at every stage.

## The exponent is missing

Suppose $E_n=b^\ell$ for a prime $\ell$. This covers any proper power by taking a prime divisor of its exponent. The base $b$ need not be prime.

If $\ell\mid P_n$, Fermat gives $b\equiv b^\ell\equiv1\pmod\ell$. Then $\ell$ divides both factors in

$$P_n=(b-1)(1+b+\cdots+b^{\ell-1}),$$

contradicting squarefreeness. Thus $\ell$ is missing at $n$ and is at least the least missing prime (`exponent_absent`, `head_le_exponent`).

For any prime $r\mid P_n$, the order of $b$ modulo $r$ is 1 or $\ell$. Hence $r\mid b-1$ or $\ell\mid r-1$. In particular, if $r-1\mid P_n$ the first alternative holds. This applies to every $r=p_i$ with $i<n$ and $E_i=p_i^a$, since $p_i-1\mid P_i\mid P_n$. All these earlier selections are distinct, so their product divides $b-1$ (`earlier_product_dvd`).

**A prime stage can never be followed by a proper power.** If $E_{n-1}=r$ is prime then $r\mid b-1$, yet $b^\ell=r(r-1)+1<r^2$. This proves `no_power_after_prime` even at small indices. [The subsequent spectral argument](pf1_tensor_2026-12-18.md) also excludes a proper power immediately after any proper power. Hence $E_{n-1}$ must have at least two distinct prime factors.

## Where the other factors come from

Let

$$W=\{i<n:p_i\equiv1\pmod\ell\},\qquad B=2\prod_{\substack{i<n\\i\notin W}}p_i.$$

Every $i\in W$ is a branching stage. In fact, $E_i\not\equiv1\pmod\ell$ because $\ell$ is missing, so some prime factor $t$ of $E_i$ differs from 1 modulo $\ell$. Then $t>p_i>\ell$ by minimality and the definition of $W$. The greedy choice fixes $P_i\bmod\ell$ while $t$ would change it to a different nonzero residue (`witness_choice`).

The order argument gives $B\mid b-1$. Consequently

$$\prod_{i\in W}p_i=\frac{P_n}{B}\ \ge\ \frac{b^\ell-1}{b-1}\ >\ b^{\ell-1}.$$

This is `witness_product_gt`. If $P_N^2\le E_n$, then $W$ must contain an index in $[N,n)$, since the product of selections before $N$ is at most $P_N\le b^{\ell-1}$ (`recent_branch`).

Now assume there are arbitrarily late composites. Given $N$, take a composite $E_n$ with $n\ge N$ and $E_n\ge P_N^2$, possible since $P_n\ge 2^{n+1}$. Either $n$ itself branches or $E_n$ is a composite prime power and the preceding argument gives a branch in $[N,n)$. This proves the forward implication of `branching_iff`. The reverse follows because a prime has only one prime factor.

## At least six earlier choices for the same missing prime

Put $k=|W|$. For $i\in W$ the larger factor $t$ gives $p_i^2<p_it\le E_i$, so $P_{i+1}^2\le P_i^3$. For $i\notin W$, both the accumulator and the partial product defining $B$ grow by $p_i$. Induction from $P_0=B_0=2$ gives

$$P_n^{2^k}\le B^{3^k}.$$

Since $2\le B\le b-1$ and $(b-1)^\ell\le P_n$, this implies $\ell\,2^k\le3^k$ (`exponent_bound`).

* The inequality rules out $n=0$. Now 2 and 3 divide $P_n$, so $\ell\ge5$ and $k\ge4$.
* The first two multipliers 3 and 7 cannot be congruent to 1 modulo $\ell$, so $n\ge6$. By then 2, 3, 5 and 7 have all been selected, including the seed.
* Hence $\ell\ge11$ and $k\ge6$ since $(3/2)^5<11$ (`exponent_ge_eleven`, `six_witnesses`). The witness product exceeds $E_n^{10/11}$.

## What follows for a fixed target under Weak Mullin

The proof of `choice_of_fixed_step` works for any prime $q$ missing at $i$ with $p_i\equiv1\pmod q$. A separate result uses **Weak Mullin**, the unproved hypothesis that the reciprocals of the permanently missed primes have finite sum.

Under that hypothesis, each reduced arithmetic progression still has divergent reciprocal sum among the selected primes. This follows by deleting the missed primes from the [arithmetic progression estimate](../../EM/IK/Karamata.lean) and using injectivity of the sequence (`SilentChoices.selected_ap`).

For any finite set $F$ of permanently missed primes, take the progression $1\bmod 2\prod_{q\in F}q$. At stages of divergent total weight $1/p_i$, the greedy choice fixes every residue in $F$. For each $q\in F$ a larger available prime would change that residue. This prime may depend on $q$ (`simultaneous`).

There is also a conclusion for every odd prime $q$ and every $a\in\mathbb F_q$,

$$\sum_{\{i:c_i\not\equiv a\bmod q\}}\frac{1}{p_i}=\infty.$$

For $a=0$, a fixed prime divides only finitely many $E_i$ by [finite hitting](../../EM/Population/SecondChance.lean). For $a\ne0$ and $q$ permanently missed, take $p_i\equiv a^{-1}$. Then $c_i\equiv a$ would give $E_i\equiv1$, impossible. If $q$ has been selected, take $p_i\equiv2/a$ after selection. Then $c_i\equiv a$ would give $E_i\equiv2$ when $E_i\equiv1$. This proves `cofactor_escape` and implies [NoAutonomousTail](../../EM/Population/FeedbackSelection.lean) under Weak Mullin.

## The remaining problem

[HeadDynamics](../../EM/Population/HeadDynamics.lean) reduces Mullin's conjecture to infinitely many selections of the least missing prime. Even infinitude of branching would leave the order of the residues uncontrolled. At a fixed least missing prime $q$ we need $P_i\equiv-1\pmod q$. The choices above tell us where the greedy step leaves $P_i$ unchanged. They do not force a visit to $-1$ or an occurrence of a [block that forces capture](cofactor_reset_2026-12-17.md).
