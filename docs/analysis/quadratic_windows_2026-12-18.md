# Quadratic images of windows on the Euclid–Mullin orbit

18 December 2026 · [Lean module](../../EM/Population/QuadraticWindows.lean) · [Examples at 5 and 13](QuadraticExamples.lean) · [Pair averages and divisor sums](window_averages_2026-12-18.md)

**Strategy.** Look for a short block of a single rational sequence that could not occur while a given prime is still missing. A nonzero block of $L$ ordinary multipliers, viewed without its starting position, always admits a safe starting position when $L\le q-3$. The rational sequence below has forbidden blocks as soon as $2^L>(q-1)/2$. The open question is whether seed 2 supplies one such block for each prime.

The [PF1 estimates](pf1_tensor_2026-12-18.md) constrain multiplicities. An all-prime tail satisfies those constraints. Here the prime-tail possibility reappears explicitly in the proposed arithmetic estimate. The results in this note use the local EM library and Mathlib alone.

## A test on integer products

Write $P_0=2$, $E_n=P_n+1$, $p_n=\operatorname{lpf}(E_n)$, $c_n=E_n/p_n$ and $P_{n+1}=P_n p_n$. Define

$$
A_n(k)=\prod_{i=0}^{k-1}p_{n+i},\qquad V_n(k)=A_n(k)E_{n+k}=A_n(k+1)c_{n+k}.
$$

With $g(x)=x(x+1)$ there is an exact identity

$$P_n V_n(k)=g(P_{n+k}).$$

For a prime $q$, let $B_q=g(\mathbf F_q)\setminus\{0\}$. The involution $x\mapsto -1-x$ preserves $g$, so $|B_q|\le\lfloor(q-1)/2\rfloor$. For odd $q$ equality holds since the two roots of any fibre sum to $-1$ and there is a single fixed point. Lean uses only the upper bound.

* If $q\nmid P_n$, the **same nonzero scale** $a=P_n\bmod q$ sends all the nonzero observations $V_n(k)$ into $B_q$, even if $q$ enters later. For odd $q$ this says $1+4aV_n(k)$ is a square, possibly zero.
* If $q\mid P_n$, then $V_n(k)\equiv A_n(k)\pmod q$. All the subsequent multipliers are units modulo $q$.

This gives a retrospective certificate. If there is no common scale, $q$ had already appeared by the start $n$. Zero observations are excluded from this test. For a finite sample with $M$ nonzero observations and multiplicities $m_z$, absence forces $M^2\le\lfloor(q-1)/2\rfloor\sum_z m_z^2$ by Cauchy–Schwarz (`collision_bound`).

For $L$ probes at most $(q-1)\lfloor(q-1)/2\rfloor^L$ ordered nonzero tuples admit any common scale (`fits_count`). One chooses the scale and the $L$ images. This is a count in the ambient space. It gives no probability estimate on the actual orbit.

| Prime | Start | Offsets | Observed values | Possible scales after each observation |
|---|---:|---|---|---|
| 5 | 6 | 0, 4 | 1, 4 | $\{1,2\}$, then none |
| 13 | 4 | 0, 2, 7 | 1, 5, 6 | $\{2,3,4,6,7,12\}$, then $\{3,4,6\}$, then none |

Both examples use the previously certified prefix. At 13 three observations suffice even though $B_{13}$ has six elements. These are checks on known captures.

## A single sequence of ratios

Consider the positive rationals

$$
D_i=\frac{p_i E_{i+1}}{E_i}=\frac{E_{i+1}}{c_i}
    =p_i^2-\frac{p_i-1}{c_i}.
$$

A length-$L$ block starting at $n$ uses stages $n,\ldots,n+L$. Require $q\nmid E_i$ on these stages. At a fixed prime this holds for all sufficiently late starts by [finite hitting](../../EM/Population/SecondChance.lean).

If $q$ was absent at the start then all $P_i$ in the block are nonzero modulo $q$. Put $z_i=g(P_i)$. Then

$$D_i=z_{i+1}/z_i\bmod q,\qquad z_i\in B_q.$$

If $q$ was already present, $D_i\equiv p_i$. Thus one can test $D$ without knowing the status of the prime. Given a word $d_0,\ldots,d_{L-1}$ of units, try each $z_0\in B_q$ and repeatedly form $z_{j+1}=d_j z_j$. If all choices leave $B_q$, the word is impossible on a hit-free block before capture (`word_mem`). One such observation per prime suffices for MC (`mullin_of_escapes`).

At most $|B_q|^{L+1}$ words pass this test, a fraction at most $(q-1)/2^{L+1}$ of all words of units for odd $q$. Thus a forbidden word exists when $2^L>(q-1)/2$ (`exists_outside`). For $q=101$, six letters suffice for existence. With ten letters the allowed fraction is at most $100/2048$.

**Why change the observable?** For ordinary multiplier residues $u_i$, let $A_j$ be the prefix products including $A_0=1$. The starting positions $x$ for which $xA_j=-1$ at any time form a set of size at most $L+1$. When $L+2<q$, a nonzero starting position outside this set is always available (`safe_raw`). At 101 this works through length 98.

The gap persists for genuine greedy continuations with a variable seed. If $q$ were permanently missed by seed 2, the [record construction](cofactor_reset_2026-12-17.md) would supply arbitrarily late common prefixes followed, after one positioning step, by any such raw word (`all_raw_nearby`). It also supplies **every** permitted ratio word (`all_paths_nearby`). Choose a preimage of each $z_i\in B_q$ and prescribe that safe trajectory. In each construction the new seed is $2s$ for a prime $s$ and goes on to capture $q$. The allowed paths therefore describe exactly the local freedom available by varying the seed under the miss hypothesis. Transferring an average over these seeds to seed 2 remains unjustified.

## A concrete pair estimate to attack

For $i<j$, count a match if at least one of the following holds, counting a pair only once per orientation.

1. The intervening product $A_i(j-i)$ is $1\bmod q$.
2. The sum $P_i+P_j$ is $-1\bmod q$.

For any finite sample $S$ of stages let $C_q(S)$ be the number of ordered matches with distinct endpoints. If the prime has not been selected by any sampled stage, equality $g(P_i)=g(P_j)\bmod q$ implies a match, since

$$g(P_j)-g(P_i)=(P_j-P_i)(P_j+P_i+1).$$

This time include zero in the image. Cauchy–Schwarz gives

$$
|S|^2\le \big(\lfloor(q-1)/2\rfloor+1\big)\big(C_q(S)+|S|\big).
$$

In particular, for $M=2(q+1)$ sampled stages, **absence forces at least $3M$ ordered matches**, even with shielded hits (`three_matches`). After capture the second alternative disappears (`match_after`).

**Open target, `SparseMatches`.** For each prime $q\ge5$, find one interval of $M$ consecutive stages with $C_q(S)<3M$. This would prove MC. The first two primes are handled separately. There is no assumption about the status of $q$ in the target.

A concrete analytic subproblem is to control the average over starts of the following lag counts on seed 2. For $1\le h<M$ put

$$
J_q(i,h)=\mathbf 1\{q\mid (A_i(h)-1)(P_i+P_{i+h}+1)\}.
$$

Since $C_q([n,n+M))=2\sum_{h=1}^{M-1}\sum_{i=n}^{n+M-h-1}J_q(i,h)$, it would suffice to show

$$
\liminf_{T\to\infty}
\frac{2}{T}\sum_{h=1}^{M-1}(M-h)\sum_{i<T}J_q(i,h)<3M.
$$

For fixed $q$ the boundary error from averaging over starts tends to zero. This last reduction is on paper. The lags are bounded in terms of $q$ independently of $T$. The observable can also be evaluated as the divisibility of $A_i(h) E_{i+h}-E_i$.

The target needs a real arithmetic input. With independent uniform multiplier residues **after capture**, the benchmark is $M(M-1)/(q-1)<3M$ for $q\ge5$. Assuming random nonzero accumulator residues **before capture** would still leave the second type of match. In particular an estimate for ordinary returns alone cannot be substituted here. Also, on an all-prime tail $p_i=E_i$, every sufficiently late multiplier is $1$ modulo every previously selected prime. All late pairs then match at such a prime. Even the averaged target must confront the prime-tail problem.

## Simultaneous losses

For a finite set $F$ of primes and a common start $n$, form the vectors $(V_n(k)\bmod q)_{q\in F}$ over any finite set of offsets. Count only distinct vectors with every coordinate nonzero, and call this count $H$. If $r$ primes of $F$ are absent at the start, then

$$2^r H\le\prod_{q\in F}(q-1).$$

This is `grid_bound`. The proof multiplies support bounds and uses no independence. Each absence costs a factor of two regardless of the prime's size. The common start matters because varying it can change every scale.

`Coverage b` asks that every finite list of primes be contained in some finite set admitting a common start and sample with fraction strictly greater than $2^{-b}$. This would leave fewer than $b$ permanently missed primes (`missing_lt`). Any fixed positive fraction of this kind would give `MissingFinite`, and a fraction exceeding one half would give MC. These are open sufficient conditions. A joint lower bound requires many samples, which is why the bounded-lag test is the more economical first target.

## Verification

The main module is imported by `EM.lean`. The separate examples use the local portion of the PF1 prefix certificate. From the repository root run

```sh
lake build EM
checkdir=$(mktemp -d)
lake env lean -DautoImplicit=false -R docs/analysis -o "$checkdir/DihedralGap.olean" docs/analysis/DihedralGap.lean
lake env sh -c 'LEAN_PATH="$1:$LEAN_PATH" lean -DautoImplicit=false docs/analysis/QuadraticExamples.lean' sh "$checkdir"
```

The example file prints the axioms of the examples, the principal reductions and the comparison theorems. All reported only `propext`, `Classical.choice` and `Quot.sound`. The statements `SparseMatches`, `Escapes`, `LowCollision` and `Coverage b` are explicit hypotheses in their respective implications. No proof of these hypotheses is claimed.
