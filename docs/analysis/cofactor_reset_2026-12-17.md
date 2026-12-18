# A fixed-prime test for the Euclid–Mullin orbit

17 December 2026 · [CofactorReset](../../EM/Population/CofactorReset.lean) · [RecordSteering](../../EM/Population/RecordSteering.lean) · [Worked example](ResetFive.lean)

**Result.** For every prime $q$ there is a block of at most $2\lfloor\sqrt{2(q-1)}\rfloor+1$ nonzero cofactor residues which forces capture from any starting position where $q$ is the least missing prime. We can exhibit an actual occurrence for $q=5$. The general existence argument chooses the residues. Whether the original orbit supplies enough such blocks remains open.

The second result identifies what is lost by varying the seed. Even if a prime were permanently missed by the orbit of 2, one could reproduce arbitrarily long prefixes of that orbit with seeds $2s$ for primes $s$, prescribe **any** finite continuation of safe walk residues modulo the missed prime, and then force capture. This includes genuine integer seeds, with the greedy least-factor rule at every step.

## 1. A common block for all starting positions

Let $x_n=P_n\bmod q$, $p_n=\mathrm{seq}(n+1)$ and $c_n=(P_n+1)/p_n$. Write $g(x)=x(x+1)$. The [feedback identity](../../EM/Population/FeedbackSelection.lean) says $x_{n+1}c_n=g(x_n)$. Pass to the numerator $z_n=g(x_n)$. When $c_n\ne0\bmod q$,

$$z_{n+1}=F_{c_n}(z_n),\qquad F_c(z)=g(z/c).$$

Zero is fixed. Two distinct states $a,b$ coalesce when $c=-(a+b)\ne0$, since their images differ by $(a-b)(a+b+c)/c^2$.

Let $S$ contain zero and $s$ nonzero states. Of the $(s+1)s$ ordered pairs with unequal entries, at most $s$ have sum zero. Each remaining pair contributes to one of $q-1$ letters. For any one letter, if the image loses $d$ states, there are at most $2d$ colliding ordered pairs. Indeed the fibres have size at most two. Thus some letter gives

$$d\ge\frac{s^2}{2(q-1)}.$$

[The Lean proof](../../EM/Population/CofactorReset.lean) counts pairs using representatives of the image. With $Q=2(q-1)$, the invariant after $n$ choices is $ns\le Q$. If $(n+1)s>Q$ then $(n+1)d\ge s$, which proves the induction. Take $\lfloor\sqrt Q\rfloor+1$ steps. At most $\lfloor\sqrt Q\rfloor$ nonzero states remain. Each further step can eliminate at least one, proving the bound.

A reset ends with $z=0$, so $x=0$ or $x=-1$. The first means the prime is in the bag. The second means it divides the current Euclid number. At the head all smaller primes already divide the accumulator, so the next selection takes $q$. For a general prime, a nonzero cofactor at this final hit suffices as well. This distinction matters because a larger prime can be outranked.

The condition that resets occur at the current head at unbounded starting times implies Mullin's conjecture. This is only a sufficient condition. A single trajectory can hit the target while other starting states survive the same block.

## 2. A real block at 5

At stage 2 the bag is $\{2,3,7\}$ and its head is 5. The next three Euclid numbers are $43$, $1807=13\cdot139$ and $23479=53\cdot443$. Their discarded cofactors reduce to $1,4,3$ modulo 5. The images of all five initial numerators are

$$\mathbb F_5 \xrightarrow{1} \{0,1,2\}
  \xrightarrow{4} \{0,2\} \xrightarrow{3} \{0\}.$$

[ResetFive.lean](ResetFive.lean) checks that 5 is in the bag by index 6 using only selections through index 5. Run it separately with `lake env lean docs/analysis/ResetFive.lean`.

## 3. A count that would rule out a permanent miss

Suppose $q$ is missed. Count distinct blocks of $L$ consecutive cofactor residues at any finite set of starting indices, requiring all $L$ letters and the following letter to be nonzero. The count is at most

$$(q-2)^{L+1}.$$

Indeed all $L+1$ accumulator states then avoid $0$ and $-1$. Each consecutive pair determines its letter by $c_i=g(x_i)/x_{i+1}$. The extra nonzero letter ensures that the last state is safe too. [Finite hitting](../../EM/Population/HittingSetStructure.lean) shows that the nonzero condition holds automatically sufficiently far out for each fixed prime.

This gives a second sufficient test. Exceeding the bound for even one length forces capture. The argument does not estimate how many blocks the actual orbit produces.

## 4. Prescribing the continuation at a record

Suppose the first $k$ seeded multipliers are at most $y\ge\max(q,3)$, while the next is larger. Thus no prime at most $y$ divides the next Euclid number. Write the seed as $m=2d$ where $d$ has no prime divisor at most $y$. This includes $m=2$. Assume $x=P_k\bmod q$ is nonzero. For any desired next nonzero state $a$, do the following.

1. Choose a prime $p>y$ congruent to $a/x\bmod q$ and to 1 at every other prime at most $y$. The Chinese remainder theorem and Dirichlet give such a prime.
2. Let $A$ be the product of the first $k$ multipliers. Seek a seed $2s$ with $s$ prime and $s>p$. Prescribe $s\equiv d$ at the old primes, preserving all earlier selections and the current state at these primes. At $p$, set $s\equiv -(2A)^{-1}$ so $p$ divides $2sA+1$.
3. At each new prime $y<r<p$ avoid the three conditions $s=0$, $2sA=-1$, $2sAp=-1$ modulo $r$. There is room since $r>3$. Again apply the Chinese remainder theorem and Dirichlet.

Now $p$ is the least divisor of the current Euclid number above one. The next state modulo $q$ is $a$, and at every other prime at most $p$ the next Euclid number is nonzero. If $a=-1$, greedy selection takes $q$ next. Otherwise the new bound $p$ satisfies the same hypotheses, so repeat. Each repetition preserves all former choices. Only the final seed is needed.

For a hypothetical permanent miss by seed 2, such record indices exist arbitrarily late by distinctness of the multipliers. The index can be chosen **before** the length and the walk are specified. The Lean theorem `if_missed` also preserves the seed residues at all primes up to any preassigned bound.

At a fixed initial state each of the $(q-2)^L$ safe continuations gives a different length-$L$ cofactor block, because the initial state and letters recover the walk recursively. The next letter can be kept nonzero by steering to $-1$ in the next transition. The theorem `many_nearby_blocks` checks this lower bound across different seeds. Together with the upper bound, this identifies the exponential rate permitted by safe paths. The original seed need not realize all these paths.

## What remains

A general proof still needs information about the order of the actual cofactors from seed 2. The reset construction controls every initial state for one chosen block. The prime-seed construction controls a finite continuation by changing the integer seed. Neither supplies a reset on the given orbit at arbitrarily late heads, nor a lower bound exceeding the fixed-prime block count.
