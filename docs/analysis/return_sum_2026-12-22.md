# The return sum and the two-prime criterion: what survives

22 December 2026 · [Handover](handoff_2026-12-22.md) · [Two-prime criterion](next_breakthrough_2026-12-22.md) · [SeedBatch.lean](../../EM/Population/SeedBatch.lean) · Proof baseline `34b7d84`

**No new estimate on the orbit from 2 was obtained.** The two estimates proposed in the [two-prime criterion](next_breakthrough_2026-12-22.md) do not separate into an accessible part and a hard part. The correlation estimate is a restatement of the conclusion. The return estimate needs a bound on the size of the choices, and none is known. Both estimates fail for unaltered greedy runs from suitable seeds, and this is now proved in Lean. Any lower bound on hits must also exclude a tail of prime Euclid numbers, which is the first case to test a method on.

Notation is that of the criterion: $x=2^k$, $B$ the primes in $(x,2x]$, blocks of $H=k^4$ consecutive stages, $\mu_j$ and $\mathcal E_j$ as defined there. A block is quiet if all its choices exceed $2x$. $F$ is the set of band primes not selected by the end of the batch and $w=\sum_{p\in F}1/(p-1)$.

## 1. The correlation estimate is the conclusion

All algebra in the criterion is correct. I rederived the triangular minor, the count of quiet blocks, inequality (1), the benchmark (3), the seed construction and the remainder identity.

On a quiet block no band prime divides a candidate. Hence every centred test equals $-\theta_{jp}$ and
$$
 C_j(1)=\frac{\mu_j^2-\sum_p\theta_{jp}^2}{1+\mu_j},\qquad
 \mu_j-2\le C_j(1)\le\mu_j .
$$
The signs cannot cancel there. The other blocks enter the proof of (1) only through $C_j(1)\ge-2$. So the proof uses the second estimate of (A) only as a bound on the average of $\mu_j$ over quiet blocks $J$. The inequality it actually proves is
$$
 H\,w\le\sqrt{\overline{\mu}_J\ \overline{\mathcal E}_J},
$$
with both averages over quiet blocks.

The quantity $\mu_j$ is the weight of band primes not yet selected, each multiplied by the number of residues it visits in the block. Every prime of $F$ is unselected at the start of every block. If residues do not repeat, then $\mu_j\ge Hw$, and the hypothesis $\overline\mu_J\ll k^2$ alone gives $w\ll k^{-2}$. That is stronger than the $k^{-3/2}$ which (1) concludes. The hypothesis is a bound on unselected weight in the band, which is what Weak Mullin asks for.

## 2. The return estimate needs the size of the choices

For stages $s<t$ of a quiet block write $U_{st}=\prod_{s\le u<t}q_u$. The estimate asks that, on most quiet blocks,
$$
 \sum_{s<t}\#\{p\in B:\ p\mid U_{st}-1\}\ \ll\ x\,k^{3+\eta},\qquad \eta<1 .
$$

* **Only one counting argument is available.** The primes counted for a fixed pair divide the integer $U_{st}-1$, so there are at most $\log U_{st}/\log x$ of them. The only bound on sizes that the rule supplies is $q_t\le P_t+1$, which gives $\log P_t\le 2^t\log3$. This is useless against $x=2^k$ for stages beyond $k$.
* **The short-return proof does not transfer.** [ShortReturns](short_returns_2026-12-21.md) counts pairs of hits. A hit at $u$ forces $q_u\le p$, and distinctness then bounds the number of possible positions. A return to a residue other than $-1$ forces nothing about any choice.
* **The reciprocal version is already proved.** [GapDispersion](gap_dispersion_2026-12-21.md) bounds, for most primes $p$, the reciprocal weight $\sum1/q_j$ of steps that leave a power of the product unchanged. The return estimate differs by counting stages equally. In a quiet block the total reciprocal weight is at most $H/2x$, so that theorem says nothing about it.
* **The block length cannot be shortened below the range where sizes matter.** The proof of (1) loses the constant 2 against $\mu_j\le H\sum_{p\in B}1/(p-1)\asymp H/k$. It gives nothing unless $H$ is much larger than $k=\log_2x$.

## 3. Both estimates fail for prescribed seeds

The criterion gives a seed for which the correlation estimate fails. The same holds for the return estimate and for every behaviour in between. This is [SeedBatch.batch](../../EM/Population/SeedBatch.lean).

Let $B$ be any finite set of odd primes and $L\ge0$. For each $p\in B$ let $v_{p,0},v_{p,1},\dots$ be integers with $v_{p,0}\equiv1$, $p\nmid v_{p,t}$ and $p\nmid v_{p,t}+1$. Then there is a squarefree $m\ge1$ whose greedy run $m_0=m$, $m_{t+1}=m_t\operatorname{minFac}(m_t+1)$ satisfies
$$
 m_t\equiv v_{p,t}\pmod p\quad(t\le L,\ p\in B),\qquad
 \operatorname{minFac}(m_t+1)>p\quad(t<L,\ p\in B).
$$
No step is altered or skipped. Two special cases are stated separately.

| Walk | Lean | Effect on a band |
|---|---|---|
| $v_{p,t}=1$ | `frozen` | Every product is 1 at every $p$. Every pair of stages is a return at every prime, so $\mathcal E_j=H^2\sum_p1/(p-1)\asymp k^7$ against the required $k^3$. |
| $v_{p,t}=1+(t\bmod(p-2))$ | `spread` | The products visit every unit except $-1$. Stages agree at $p$ only when their indices agree modulo $p-2$. Returns are minimal and $C_j(1)\ge\mu_j-2\asymp k^3$ against the required $k^2$. |

The proof chooses increasing primes $s_0<s_1<\dots$ above $B$ with $s_t\equiv v_{p,t+1}/v_{p,t}$ at each $p$. It then takes $m=Rz$, where $R$ is the product of all other primes up to $s_L$ outside $B$, and $z$ is one further prime making $m\equiv1$ at $B$ and $s_t\mid m\,s_0\cdots s_{t-1}+1$. Both selections use Dirichlet's theorem through `RecordSteering.prime_crt`.

The seed depends on $B$ and $L$. The theorem says nothing about the seed 2 and is not evidence against either conjecture. It shows that neither estimate can be proved by an argument that applies to every seed at one finite scale.

## 4. A tail of prime Euclid numbers is the first case

In the proved chain
$$
 \text{(A)}\Rightarrow\text{WM}\Rightarrow\sum_i1/q_i=\infty\Rightarrow E_i\text{ composite infinitely often},
$$
the last statement is open. So is every lower bound on the weight of primes that are hit, including part (a) of the handover's split. Part (b), about primes hit but never selected, holds trivially on a prime tail, since there every hit is a selection. It is the only part that does not require excluding the tail.

On a tail every block is eventually quiet and every band prime stays unselected. The products satisfy $P_{t+1}=P_t^2+P_t$. This makes the return estimate concrete.

* A return at lag $d$ at $p$ means that $P_s$ is a point of period dividing $d$ for $X^2+X$ modulo $p$.
* There is no return at lag 1, since $p\mid P_s^2$ is excluded. A return at lag 2 means $E_s^2\equiv-1\pmod p$.
* The return estimate asks that for most $p\in B$ the cycle reached by the orbit has length above a power of $\log p$. Since $w\asymp1/k$ on a tail, (1) shows that (A) fails there in any case.

For a fixed starting point, the known lower bound on orbit length modulo almost all primes is of order $\log p$ ([Silverman 2008](https://arxiv.org/abs/0707.1505), with a later sharpening by Akbary and Ghioca that I have not read). Its proof is the height count in the first bullet of Section 2. Here the starting point also grows with the stage. I know of no method that gives a cycle length beyond $\log p$ for a quadratic map without group structure. **This comparison is a literature recollection checked only against the abstract.**

## 5. What I would do next

1. Test every proposed lower bound on a prime tail first. There the orbit is the iteration of one polynomial and the statement is definite. A method that says nothing there cannot bound the primes that are never hit.
2. Keep working on part (b) of the handover's split independently. It is not blocked by the tail.
3. Do not pursue the correlation estimate. If the return sum is revisited, look for an input other than the size of $U_{st}-1$.

## Verification

`lake build EM EMRegistry` passed. The axiom audit covered 8,047 EM declarations and 473 registry declarations with no nonstandard axioms. `SeedBatch.batch`, `frozen` and `spread` depend only on `propext`, `Classical.choice` and `Quot.sound`. The forbidden-term, placeholder and Lean-reference checks passed.
