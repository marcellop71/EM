# Primes at which every multiplier is a square

18 December 2026 · [Lean: pattern count](../../EM/Population/QuadraticPattern.lean) · [Lean: confinement](../../EM/Population/QuadraticConfinement.lean) · [Lean: even index](../../EM/Population/GeometricIndex.lean) · [Joint check on PF1](join_pf1_quadratic.py) · [Earlier subgroup estimates](geometric_sieve_2026-12-18.md)

**The primes modulo which every Euclid–Mullin multiplier is a quadratic residue have a convergent reciprocal sum.** Up to $2^j$ there are $O(2^j/j^2)$ of them. This settles the index-two case left open by the earlier coset estimates. It restricts the set of missed primes and does not prove Mullin's conjecture. The least missing prime is never confined, for an elementary reason recalled below.

Write $p_0=2,p_1=3,p_2=7,\ldots$ for the sequence, $P_n=p_0\cdots p_n$ and $E_n=P_n+1$, so $p_{n+1}=\operatorname{lpf}(E_n)$. Call an odd prime $q$ **confined** if $(p_i/q)=1$ for every $i\ge1$. A confined prime is not in the sequence, since its own symbol would vanish.

## Statements

All four are proved in Lean. The first three take a Brun–Titchmarsh bound as an explicit hypothesis. The joint check discharges it against the OpenAI proof.

1. **Count** (`block`). For $j\ge8$ and $j\ge2\lceil B\rceil$, the confined primes up to $2^j$ number at most $32C\,2^j/(j^2\log 2)$. Here $C,B$ are the Brun–Titchmarsh constants.
2. **Reciprocal sum** (`summable`, `Joint.confined_summable`). Every finite set $F$ of confined primes has $\sum_{q\in F}1/q\le 2\lceil B\rceil+8+128C/\log2$.
3. **Weak Mullin** (`weakMullin_iff`). The reciprocal sum of the missed primes converges if and only if it converges over the missed primes that are not confined.
4. **Meaning** (`missed`, `trichotomy`, no hypothesis). A confined prime $q\equiv7\pmod 8$ is never selected. Every odd prime is confined, or selected, or has a multiplier with $p_i^{(q-1)/2}\equiv-1\pmod q$.

A subgroup of $\mathbf F_q^\times$ that omits $-1$ has odd order and so lies inside the squares. Hence item 4 covers every subgroup obstruction to reaching $-1$. Outside a set of primes with convergent reciprocal sum, $-1$ is a power of a single multiplier. This says nothing about the ordered walk $P_n\bmod q$.

## Proof

Fix $k$ and a sign pattern $\sigma\in\{\pm1\}^k$. Let $q$ be an odd prime with $(p_i/q)=\sigma_i$ for $1\le i\le k$.

* **Reciprocity.** With $c=q\bmod4$, the symbol $(q/p_i)$ equals $\sigma_i$, negated exactly when $c=3$ and $p_i\equiv3\pmod4$ (`reciprocal`). So $q\bmod M$ lies in an explicit set of classes, where $M=4p_1\cdots p_k$.
* **Halving.** Exactly $(p-1)/2$ residues modulo an odd prime $p$ carry each sign, since the quadratic character sums to zero (`half_card`). The Chinese remainder theorem gives at most $\prod_i(p_i-1)/2$ classes modulo $M$ for each $c$ (`classes_card`). Since $\varphi(M)=2\prod_i(p_i-1)$, the two values of $c$ together leave a proportion $2^{-k}$ of the reduced classes (`totient_modulus`).
* **Brun–Titchmarsh in each class.** For $X/M\ge B$ this gives `good_card`,

$$
\#\{q\le X:(p_i/q)=\sigma_i\ (1\le i\le k)\}\ \le\ \frac{C\,X}{2^k\log(X/M)} .
$$

* **Depth.** The tower bound $E_n\le3^{2^n}$ gives $M=2P_k\le2^{2^{k+1}+1}$. At height $X=2^j$ take $k=\lfloor\log_2 j\rfloor-3$. Then $M\le2^{j/2}$, $\log(X/M)\ge(j/2)\log2$ and $2^k>j/16$ (`scale`, `lt_depth`).
* **Dyadic sum.** The primes in $[2^{j-1},2^j)$ contribute at most $64C/(j^2\log2)$, and the first $2\lceil B\rceil+8$ blocks at most one each.

The argument uses only that the multipliers are distinct primes with at most doubly exponential product. The Euclid–Mullin rule enters through the tower bound and through item 4.

### Families of patterns

`pattern_sum` is the general form. Give each height $j$ a family $\Phi_j$ of patterns on the first $k(j)=\lfloor\log_2j\rfloor-3$ multipliers. The primes $q\in[2^{j-1},2^j)$ whose symbols follow some pattern of $\Phi_j$ satisfy

$$
\sum_q\frac1q\ \le\ 2\lceil B\rceil+8+\frac{4C}{\log2}\sum_j\frac{|\Phi_j|}{j\,2^{k(j)}} .
$$

Any property of the sign prefix that holds for all but a proportion $\beta_j$ of patterns, with $\sum_j\beta_j/j<\infty$, can therefore be assumed for the missed primes in Weak Mullin. Confinement is the case $|\Phi_j|=1$.

**Balance** ([`SignBalance.lopsided_sum`](../../EM/Population/SignBalance.lean)). Call $q$ lopsided for a sign $s$ if none of its $k$ visible symbols vanishes and at most $k/4$ of them equal $s$. The patterns with at most $k/4$ entries of one sign number at most $(16/9)^k$, a proportion $(8/9)^k$ (`few_card`). Since $k\ge\log_2 j-4$ the series converges, and the lopsided primes have reciprocal sum at most $2\lceil B\rceil+8+52C/\log2$ for each sign. Outside a set of primes with convergent reciprocal sum, more than a quarter of the visible multipliers are non-residues and more than a quarter are residues. The threshold $1/4$ is a choice; any fixed fraction below $1/2$ gives a geometric proportion.

As a sanity check outside the proof, among the 216,815 odd primes below $3\cdot10^6$ the number still confined after $k$ multipliers halves at each step for $k\le11$. None survives 19 multipliers.

## How the PF1 library enters

The [OpenAI snapshot](https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676) on PF1 is unchanged since `d8a83e95`. Its Jacobsthal development proves

```
OAI.Erdos970.ErdosPrimeInputs.BrunTitchmarshUpper.finite_prime_set_upper :
  ∃ C B : ℝ, 0 < C ∧ 1 < B ∧ ∀ x H q r P, 0 < q → B ≤ H / q →
    (∀ p ∈ P, p.Prime ∧ x < p ∧ p ≤ x + H ∧ p ≡ r [ZMOD q]) →
    P.card ≤ C * H / (q.totient * Real.log (H / q))
```

in [PrimeFibreBrunBound.lean](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/NumberTheory/Jacobsthal/Sieve/PrimeFibreBrunBound.lean). `QuadraticPattern.BrunTitchmarsh C B` has the same body, and `Joint.input` is the OpenAI theorem itself. The uniformity in the modulus is what the argument needs. A count of integers in the admissible classes would give $X/\log X$ and a divergent sum.

Three other parts of PF1 were examined.

* The Selberg sieve with optimal weights in `EgyptianFractions/SelbergOptimal.lean`, and TauCeti's lower bound for the normalizer, would allow a proof inside EM. The port was not needed once the Brun–Titchmarsh theorem was found.
* [Family 384](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/lean/docs/384.md) proves the Riemann hypothesis for Dedekind zeta functions and primitive Dirichlet characters. It locates zeros. It contains no effective prime count in residue classes or in Kummer fields, which is what index three would need.
* That family's Dirichlet statement has the shape of `IK.DirichletLZerosOnLine`, one of the three inputs of [GRHBridge](../../EM/IK/GRHBridge.lean). The explicit formula and the zero count are still hypotheses there. No join was attempted.

## Limits found

**The prefix is short.** At a prime $q$ the method sees $k\approx\log_2\log_2q$ multipliers, and $P_k<\sqrt q$. The walk has not yet been reduced modulo $q$. No statement about hitting $-1$ can come from this range.

**The head is never confined.** If every prime below $q$ has been selected, those primes generate $\mathbf F_q^\times$ and one of them is a non-residue. This is [`prime_residue_escape`](../../EM/Equidist/Bootstrap.lean). The new result therefore concerns missed primes other than the least one, which is the population in Weak Mullin.

**Euclid numbers in place of multipliers.** A prime $p$ in the set $H_d(t)$ of [GeometricDivisors](../../EM/Population/GeometricDivisors.lean) with $p-1\nmid d$ has $2$ and one of $E_n,E_{n+1}$ in $\mu_g$ for each $n\le t$, where $g=\gcd(d,p-1)$. If the index $(p-1)/g$ is even, then $2$ and one member of each such pair are quadratic residues modulo $p$ ([`GeometricIndex.pair_square`](../../EM/Population/GeometricIndex.lean)). At index exactly 2, $p\le2d+1$ (`index_two_le`). Independent symbols would give a proportion $(3/4)^{k}$ for $k$ pairs, and the index-two part of $C(D,s)$ would be $O(D)$ with prefixes of length $\log_2\log_2 D$. The Euclid numbers are not pairwise coprime. For instance $139$ divides both $E_3=1807$ and $E_8$. The count needs independence of their square classes. `even_valuation` locates every possible dependency. If $\prod_{n\in T}E_n$ is a square and $a=\min T$, then $p_{a+1}$ divides $E_a$ to an even power. Independence follows wherever the selected prime divides its Euclid number to an odd power. That parity is open, and it is the precise obstacle here. The only free restriction is that such a set $T$ has even size, since every Euclid number is $3$ modulo $4$ (`even_card`).

**Odd index.** For index $e\ge3$ the condition is an $e$-th power residue pattern. An upper bound uniform in the degree of $\mathbf Q(\zeta_e,p_1^{1/e},\ldots,p_k^{1/e})$ is needed. Indices above $\exp(c\sqrt{\log q})$ are covered by [MultiplierEscape](../../EM/Population/MultiplierEscape.lean). The range in between is open.

**The forced part is selection.** In $C(D,s)$ the primes with $p-1\mid d$ leave exactly when they are selected. No estimate of the incidental part changes the lower bound $\log\log D-\log\log z-18$ of [GeometricFloor](../../EM/Population/GeometricFloor.lean).

## Next

1. Decide the parity of $v_{p_{n+1}}(E_n)$ for a positive proportion of stages. This gives the index-two part of $C(D,s)$ by the argument above.
2. Sharpen the balance threshold from $1/4$ toward $1/2$, and state it for all prefixes at once.
3. Index three through reciprocity in $\mathbf Z[\omega]$ and a Brun–Titchmarsh bound for its primes.
4. Join `IK.DirichletLZerosOnLine` with family 384 on PF1.

## Verification

The four modules are imported by `EM.lean` and `lake build EM` succeeds. `QuadraticPattern` imports Mathlib alone. From the EM root run

```sh
lake build EM
python3 docs/analysis/join_pf1_quadratic.py | ssh 10.20.0.167 \
  'cd /data/lean/openai-math/lean && ~/.elan/bin/lake env lean --stdin'
```

The joint file compiles the EM sources again under PF1's Lean 4.34.1 and applies the OpenAI theorem. It reports only `propext`, `Classical.choice` and `Quot.sound` for `Joint.confined_summable`, `Joint.weakMullin_iff`, `Joint.lopsided_bounded`, `family_card`, `pattern_sum`, `block`, `missed` and `trichotomy`. The check first required `lake build OAI.NumberTheory.Jacobsthal.Sieve.PrimeFibreBrunBound` on PF1, which added compiled files to that build directory and changed no source. Lake reported local changes in PF1's dependency checkouts. This is not a clean rebuild or an audit of the OpenAI proof.
