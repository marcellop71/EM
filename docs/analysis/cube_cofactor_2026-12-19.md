# Cubic obstructions at a least missing prime capture

19 December 2026 · [Norm bounds and count](../../EM/Population/CubeWitness.lean) · [EM application](../../EM/Population/CubeCofactor.lean) · [Eisenstein argument](PF1CubeWitness.lean) · [Joint check](join_pf1_cube_witness.py)

Let $P_n$ be the running product of the original sequence, $E_n=P_n+1$, $p=\operatorname{minFac}(E_n)$ and $h$ the least prime absent through index $n$. A capture means $p=h$. Call a stage thin here if $E_n=p^b x^3$ for some natural numbers $b,x$. This includes every stage at which the discarded cofactor $E_n/p$ is a cube, and allows any multiplicity of $p$.

## What follows for the actual orbit

For $n\ge1$ and $p\ge (300\cdot300^2)^2=729000000000000$, thinness forces
$$
1200h < 1199p.
$$
In particular **at any capture above this threshold some prime $r>p$ divides $E_n$ with $3\nmid v_r(E_n)$**. The square obstruction already gives a larger prime with odd multiplicity. We have no proof that one prime serves both purposes. Neither result requires an assumption about the lengths of prime runs.

Two quantitative consequences of the cubic argument are useful.

* If $1\le J\le h$ and $p\ge(300(300J)^2)^2$, a thin stage leaves at least $\lceil J/6\rceil$ primes $r<p$ missing, with $r\equiv1\pmod3$ and $p$ a noncube modulo $r$.
* For every fixed $k$, all sufficiently late thin stages leave at least $k$ such primes $k<r<p$ missing, even if the head stabilizes. At sufficiently late captures where $9\nmid p^2-1$, at least $k$ earlier primes in the same interval witness that $E_n/p$ is a noncube modulo them.

Missing refers to the current stage. These witnesses can subsequently be selected.

## The arithmetic test

Say that $r$ detects $p$ if $px^3\equiv1\pmod r$ has no solution. For primes $r<p$ this requires $r\equiv1\pmod3$ by Fermat's theorem. Suppose $3\nmid p$, $9\nmid p^2-1$, $3\mid a,d$ and $p+b=ad$. A prime divisor of at least one of
$$
 F=a^2-a+1,\qquad G=b^2-bd+d^2
$$
detects $p$.

For the proof in the Eisenstein integers put $\alpha=a+\omega$, $\beta=b+d\omega=d\alpha-p$, where $\omega$ is a primitive cube root of unity. Take $u=\pm p$ primary, congruent to 1 modulo 3. Write $\chi_u(z)=(z/u)_3$. If no prime divisor of the norms detected $p$, then $p$ would have trivial cubic symbol at each Eisenstein prime over the factors of both elements. The primary associates $\omega^2\alpha$ and $\pm\beta$ give by cubic reciprocity
$$
 \chi_u(\omega^2\alpha)=\chi_u(\beta)=1.
$$
The second equality gives $\chi_u(d)\chi_u(\alpha)=1$. Conjugation fixes both $u$ and $d$, so $\chi_u(d)$ is a nonzero real cube root of unity, hence 1. Thus $\chi_u(\alpha)=1$ and $\chi_u(\omega)=1$. But the Euler criterion and multiplication over the prime factors of $u$ give $\chi_u(\omega)=\omega^{(p^2-1)/3}\ne1$. This uses the [OpenAI cubic reciprocity proof](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/NumberTheory/CubicGram/Reciprocity.lean).

## Making both norms small

Take a positive multiple $L$ of 3, $C\ge\max(100,100LJ)$ and $p\ge (100LC^2)^2$. Choose $t$ as the first multiple of $L$ strictly above $\sqrt{p C^2/(C^2-1)}$. Then
$$
 t^2<C^2(t^2-p)\le2t^2.
$$
Round $\sqrt{t^2-p-\lfloor t/2\rfloor}$ down to a multiple $v$ of $L$. For $s=v+Li$, $0\le i<J$, put
$$
 a=t-s,\quad d=t+s,\quad b=t^2-p-s^2.
$$
The bounds in `band` give $t/2\le Cs\le2t$ and $\lfloor t/3\rfloor\le b\le\lfloor 2t/3\rfloor$. They give the saving $4CF+p<4Cp$ and likewise for $G$ by `norms`. For the first bound use $F\le a^2$ and $p-a^2=2as-b$. For the second use $G=d^2-b(d-b)$ and $50s\le t$. Taking $L=3$, $J=1$, $C=300$ gives the stated gap.

A detecting prime $r$ obtained this way never divides $L$. Otherwise $F\equiv1$ and $G\equiv p^2\pmod r$. If $r\ge J$ then the $J$ values of $d$ are distinct modulo $r$. Substituting $a=2t-d$ and $b=ad-p$ turns $FG$ into a nonzero polynomial of degree at most six in $d$. Thus each $r$ accounts for at most six indices. When the head is large we can use $L=3$ at thin stages. To obtain the eventual result for arbitrary heads, use $J=6k+1$ and $L=3J!$ to force $r>J$. Distinctness of the multipliers ensures they eventually exceed the fixed threshold.

## Application and remaining gap

Squarefreeness gives $3\parallel P_n$ for $n\ge1$, so $E_n\equiv4,7\pmod9$. At a thin stage the exponent $b$ cannot vanish modulo three. Taking $e=1$ or $2$ gives $E_n^e=py^3$, whence $9\nmid p^2-1$. At each earlier prime $r$, $E_n^e\equiv1\pmod r$, so any detecting prime must still be missing. At a capture, on the other hand, all smaller primes have been selected and $p(E_n/p)\equiv1$ modulo each of them. This proves the claimed local obstruction for the cofactor.

Under Mullin's conjecture the larger prime $r$ from a sufficiently large capture must eventually be selected at some $m+1>n+1$, with $\prod_{n<i\le m}p_i\equiv1\pmod r$. The equivalence `mullin_iff_returns` keeps the requirement of arbitrarily late captures. Its reverse implication uses the existing capture criterion alone. The result gives no mechanism forcing a capture. In particular a prime tail would satisfy the thin-stage inequalities while its head stayed fixed. Even infinitely many composite stages remain open.

## Verification

EM uses Lean 4.35.0. Its local statements take `CubeWitness.Input` as a hypothesis. The joint check re-elaborates the relevant EM definitions and proofs together with `PF1CubeWitness.witness` on PF1 in the OpenAI checkout at `d8a83e95` with Lean 4.34.1. From the EM root run

```sh
python3 docs/analysis/join_pf1_cube_witness.py |
  ssh 10.20.0.167 'cd /data/lean/openai-math/lean && ~/.elan/bin/lake env lean --stdin'
```

The gap, capture, skipped primes, earlier witnesses and return equivalence all checked with only `propext`, `Classical.choice` and `Quot.sound`. Lake warned of pre-existing changes in dependency checkouts on PF1. This used the installed libraries and made no source edits there.
