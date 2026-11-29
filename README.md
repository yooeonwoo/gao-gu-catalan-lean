# Counterexamples to a Conjecture of Gao and Gu on Weighted Catalan Numbers in Lean 4

A complete, sorry-free Lean 4 (`v4.35.0-rc2` / Mathlib `v4.35.0-rc2`) formalization of R. Inagaki and D. Pramatarova, *Counterexamples to a conjecture of Gao and Gu on weighted Catalan numbers* ([arXiv:2611.26953](https://arxiv.org/abs/2611.26953)).

For $b \colon \mathbb{Z}_{\geq 0} \to \mathbb{Z}$, the weighted Catalan number $C_n^b$ is the sum over all Dyck paths $P$ of semilength $n$ of the weight $\mathrm{wt}_b(P)$, the product of $b(h)$ over the up-steps of $P$, where $h$ is the height of the starting point of the up-step. For $b = 1$ it is the Catalan number $C_n$. Let $\xi_2$ be the $2$-adic valuation, $s_2(n)$ the binary digit sum of $n$, and $(\Delta f)(x) = f(x+1) - f(x)$. Gao and Gu conjectured (Conjecture 2.14 of *Arithmetic of weighted Catalan numbers*) that $\xi_2(C_n^b) = \xi_2(C_n) = s_2(n+1) - 1$ for all $n$ whenever

- (i) $b(0)$ is odd,
- (ii) $2^{k - s_2(k)} \mid (\Delta^k b)(x)$ for all $k \geq 2$ and $x \geq 0$,
- (iii) $b(0) \equiv b(1) \pmod 4$.

Inagaki and Pramatarova disproved this with the functions $b_t(x) = (4t+1)x^3 - x^2 + 1$, $t \in \mathbb{Z}$.

> **Lemma 7 (`GaoGuCatalan.counterexample_satisfies_hypotheses`).**
> For every integer $t$, the function $b_t$ satisfies (i), (ii) and (iii).

> **Equation (1) (`GaoGuCatalan.weightedCatalan_four_formula`).** For every $b \colon \mathbb{Z}_{\geq 0} \to \mathbb{Z}$,
> $$C_4^b = b_0^4 + 3 b_0^3 b_1 + 3 b_0^2 b_1^2 + b_0 b_1^3 + 2 b_0^2 b_1 b_2 + 2 b_0 b_1^2 b_2 + b_0 b_1 b_2^2 + b_0 b_1 b_2 b_3, \qquad b_i = b(i).$$

> **Closed form (`GaoGuCatalan.weightedCatalan_counterexampleFn_four`).** For every integer $t$,
> $$C_4^{b_t} = 4\,(4752 t^3 + 2844 t^2 + 561 t + 37).$$

> **The case $n = 4$ (`GaoGuCatalan.counterexample_four`).**
> For every integer $t$: $C_4^{b_t} \neq 0$, $4 \mid C_4^{b_t}$, $\xi_2(C_4^{b_t}) \geq 2$, $C_4 = 14$ and $\xi_2(C_4) = 1$; hence $\xi_2(C_4^{b_t}) \neq \xi_2(C_4)$.

> **Theorem 6 (`GaoGuCatalan.counterexample_main`).**
> For every integer $t$, the function $b_t$ satisfies (i), (ii) and (iii), and there is an $n$ with $C_n^{b_t} \neq 0$ and $\xi_2(C_n^{b_t}) \neq \xi_2(C_n)$.

> **Disproof (`GaoGuCatalan.disproof_gao_gu_conjecture`, `GaoGuCatalan.infinite_counterexamples`).**
> It is false that $\xi_2(C_n^b) = \xi_2(C_n)$ for all $n$ and all $b$ satisfying (i), (ii) and (iii); the set of such $b$ for which some $C_n^b$ is nonzero with $\xi_2(C_n^b) \neq \xi_2(C_n)$ is infinite.

> **Catalan numbers (`GaoGuCatalan.catalanInt_eq_catalan`, `GaoGuCatalan.val2Int_catalanInt`).**
> The number of Dyck paths of semilength $n$ is Mathlib's `catalan n`, and $\xi_2(C_n) = s_2(n+1) - 1$.

The last two statements tie the definitions to Mathlib and cover the remaining part of the conclusion of the conjecture: since $\xi_2(C_n) = s_2(n+1) - 1$ holds for every $n$, the conjecture is equivalent to $\xi_2(C_n^b) = \xi_2(C_n)$, which is the statement refuted here. The paper defines $\xi_2$ only for nonzero integers, so Theorem 6 is stated with the extra conclusion $C_n^{b_t} \neq 0$, which holds for $n = 4$ because the cubic factor of the closed form is $\equiv 1 \pmod 3$.

## Definitions (`Challenge.lean`, `GaoGuCatalan/Defs.lean`)

| Paper | Lean | Meaning |
| --- | --- | --- |
| Dyck path of semilength $n$ | `IsDyckPath n p` | `p : Fin (2 * n) → Bool` lists the steps (`true` = $(1,1)$, `false` = $(1,-1)$); among the first `i` steps there are at least as many up-steps as down-steps for every `i ≤ 2 * n`, and there are `n` up-steps and `n` down-steps in total |
| height of a step | `stepHeight p i` | number of up-steps minus number of down-steps among the steps `p j` with `j < i` (truncated subtraction in `ℕ`, exact on Dyck paths) |
| $\mathrm{wt}_b(P)$ | `dyckWeight b p` | `∏ i with p i = true, b (stepHeight p i)` |
| $C_n^b$ | `weightedCatalan b n` | `∑ p : {p // IsDyckPath n p}, dyckWeight b p` (a finite sum; `IsDyckPath n` is decidable by `IsDyckPath.instDecidablePred`) |
| $C_n$ | `catalanInt n` | `weightedCatalan (fun _ => 1) n` |
| $\Delta^k f$ | `forwardDiff k f` | `forwardDiff 0 f = f`, `forwardDiff (k + 1) f x = forwardDiff k f (x + 1) - forwardDiff k f x` |
| $s_2(n)$ | `binaryDigitSum n` | `(Nat.digits 2 n).sum` |
| $\xi_2(z)$ | `val2Int z` | `padicValInt 2 z` (value `0` at `z = 0`) |
| hypotheses (i), (ii), (iii) | `GaoGuHypotheses b` | `Odd (b 0) ∧ (∀ k ≥ 2, ∀ x, 2 ^ (k - binaryDigitSum k) ∣ forwardDiff k b x) ∧ 4 ∣ b 1 - b 0` |
| $b_t$ | `counterexampleFn t` | `fun x => (4 * t + 1) * x ^ 3 - x ^ 2 + 1` |

The library checks these definitions against Mathlib and against the paper: `dyckPathEquivDyckWord` is a bijection between the Dyck paths of semilength `n` and Mathlib's `DyckWord`s of semilength `n`; `forwardDiff_eq_iterate_fwdDiff` identifies `forwardDiff k` with the `k`-th iterate of Mathlib's `fwdDiff 1`; `two_pow_dvd_iff_le_val2Int` says that for `z ≠ 0`, `2 ^ m ∣ z ↔ m ≤ val2Int z`; and `GaoGuCatalan/Examples.lean` verifies that the path `U U D U U D D U D D` of Figure 1 of the paper is a Dyck path of weight $b(0)\,b(1)^3\,b(2)$.

## Proof Architecture (`GaoGuCatalan/`, 833 lines besides `Defs.lean`)

1. **Transfer recursion (`PathSum.lean`).** For a sequence `p : Fin m → Bool`, let `countBefore p c i` be the number of steps equal to `c` among the first `i` steps, call `p` a ballot sequence (`IsBallot`) if no prefix has more down-steps than up-steps, and let `prefixWeight b p` be its weight. Appending a step with `Fin.snoc` changes these quantities in a controlled way (`countBefore_snoc`, `isBallot_snoc`, `prefixWeight_snoc`), so the total weight of the ballot sequences of `m` steps ending at height `h` satisfies
   $$S(0, h) = [h = 0], \qquad S(m+1, 0) = S(m, 1), \qquad S(m+1, h+1) = b(h)\, S(m, h) + S(m, h+2)$$
   (`pathSum`, `sum_prefixWeight_eq_pathSum`). Dyck paths of semilength $n$ are the ballot sequences of $2n$ steps ending at height $0$, hence $C_n^b = S(2n, 0)$ for every $n$ (`weightedCatalan_eq_pathSum`). Unfolding the recursion for $n = 4$ and normalizing with `ring` gives Equation (1) for arbitrary $b$ (`weightedCatalan_four_formula_proved`). The paper obtains Equation (1) by listing the fourteen Dyck paths.
2. **Catalan numbers (`Catalan.lean`).** Sending a sequence of steps to the list of its steps (`toSteps`) identifies `countBefore` with `List.count` on prefixes (`count_take_toSteps`), so a sequence is a Dyck path exactly when its list of steps is a Mathlib Dyck word (`isDyckPath_iff_toSteps`, `toDyckWord_bijective`). Mathlib's `DyckWord.card_dyckWord_semilength_eq_catalan` then gives `card_isDyckPath` and `catalanInt_eq_catalan_proved`.
3. **Lemma 7 (`Counterexample.lean`).** As in the paper: $(\Delta b_t)(x) = (12t+3)x^2 + (12t+1)x + 4t$, $(\Delta^2 b_t)(x) = (24t+6)x + 24t + 4$, $(\Delta^3 b_t)(x) = 24t + 6$ and $\Delta^k b_t = 0$ for $k \geq 4$ (`forwardDiff_one_counterexampleFn`, …, `forwardDiff_counterexampleFn_of_four_le`), together with $s_2(2) = 1$ and $s_2(3) = 2$.
4. **Theorem 6 (`Counterexample.lean`).** Substituting $b_t(0) = 1$, $b_t(1) = 4t+1$, $b_t(2) = 32t+5$ and $b_t(3) = 108t+19$ into Equation (1) gives the closed form $C_4^{b_t} = 4\,(4752 t^3 + 2844 t^2 + 561 t + 37)$ (`weightedCatalan_counterexampleFn_four_proved`). The cubic factor equals $3\,(1584 t^3 + 948 t^2 + 187 t + 12) + 1$, so it is nonzero (`counterexample_cubic_ne_zero`). Hence $\xi_2(C_4^{b_t}) \geq 2$, while $C_4 = 14$ has $\xi_2(C_4) = 1$. The map $t \mapsto b_t$ is injective (`counterexampleFn_injective`), which gives infinitely many counterexamples.
5. **$\xi_2(C_n) = s_2(n+1) - 1$ (`Counterexample.lean`).** From $C_n \cdot (n+1)! \cdot n! = (2n)!$, Legendre's formula $\xi_2(m!) = m - s_2(m)$ (Mathlib's `sub_one_mul_padicValNat_factorial`) and $s_2(2n) = s_2(n)$.

The second proof of Theorem 6 in the paper, which deduces the result from the theorem of An (Konvalinka's conjecture), is not formalized.

## Verification

- **Lean toolchain:** `leanprover/lean4:v4.35.0-rc2` / Mathlib `v4.35.0-rc2`
- **Axioms:** Standard Lean axioms only (`[propext, Classical.choice, Quot.sound]`); zero `sorry`, zero `native_decide`
- **Checks:** `lake build`, `lake env leanchecker Solution`, `scripts/check-lean-sources.py`, `scripts/validate-formalization.rb`, and the Palomar Comparator preflight (`scripts/verify-comparator.sh`, run in CI)

## References

- R. Inagaki and D. Pramatarova, *Counterexamples to a conjecture of Gao and Gu on weighted Catalan numbers*, arXiv:2611.26953 [math.CO] (2026), https://arxiv.org/abs/2611.26953.
- Y. Gao and A. Gu, *Arithmetic of weighted Catalan numbers*, J. Number Theory **226** (2021), 213–242, https://doi.org/10.1016/j.jnt.2021.03.007.

## License

Apache-2.0 (see `LICENSE`).
