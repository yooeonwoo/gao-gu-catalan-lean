/-
Copyright 2026 Eonwoo Yoo.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.NumberTheory.Padics.PadicVal.Basic

@[expose] public section

/-!
# Counterexamples to a Conjecture of Gao and Gu on Weighted Catalan Numbers

A Dyck path of semilength $n$ is a lattice path from $(0, 0)$ to $(2n, 0)$ with steps $(1, 1)$
and $(1, -1)$ that never goes below the $x$-axis. The height of a step is the height of its
starting point. For a function $b \colon \mathbb{Z}_{\geq 0} \to \mathbb{Z}$, the weight
$\mathrm{wt}_b(P)$ of a Dyck path $P$ is the product of $b(h)$ over the up-steps of $P$, where $h$
is the height of the up-step, and the weighted Catalan number is
$$C_n^b = \sum_P \mathrm{wt}_b(P),$$
the sum over all Dyck paths $P$ of semilength $n$. For $b = 1$ this is the Catalan number $C_n$.
Write $\xi_2(z)$ for the $2$-adic valuation of a nonzero integer $z$, $s_2(n)$ for the sum of the
binary digits of $n$, and $\Delta$ for the forward difference, $(\Delta f)(x) = f(x + 1) - f(x)$.

Gao and Gu conjectured (Conjecture 2.14 of their paper) that if

* (i) $b(0)$ is odd,
* (ii) $2^{k - s_2(k)} \mid (\Delta^k b)(x)$ for all $k \geq 2$ and $x \geq 0$,
* (iii) $b(0) \equiv b(1) \pmod 4$,

then $\xi_2(C_n^b) = \xi_2(C_n) = s_2(n + 1) - 1$ for all $n \geq 0$.

Inagaki and Pramatarova (2026) disproved the conjecture: for every integer $t$ the function
$$b_t(x) = (4t + 1) x^3 - x^2 + 1$$
satisfies (i), (ii) and (iii), but $\xi_2(C_4^{b_t}) \geq 2 > 1 = \xi_2(C_4)$.

This file states Lemma 7 and Theorem 6 of their paper, Equation (1) for $C_4^b$ (for an arbitrary
weight function $b$), the closed form $C_4^{b_t} = 4 (4752 t^3 + 2844 t^2 + 561 t + 37)$, the
resulting negation of the conjecture, and the fact that the functions $b_t$ give infinitely many
counterexamples. It also states that the numbers `catalanInt n` used here are the Catalan numbers
and that $\xi_2(C_n) = s_2(n + 1) - 1$.

*References:*
- R. Inagaki and D. Pramatarova, *Counterexamples to a conjecture of Gao and Gu on weighted
  Catalan numbers*, arXiv:2611.26953 [math.CO] (2026), https://arxiv.org/abs/2611.26953.
- Y. Gao and A. Gu, *Arithmetic of weighted Catalan numbers*, J. Number Theory **226** (2021),
  213–242, https://doi.org/10.1016/j.jnt.2021.03.007.
-/

namespace GaoGuCatalan

/-- A sequence `p` of `2 * n` steps, where `p j = true` is the up-step `(1, 1)` and `p j = false`
is the down-step `(1, -1)`, is a *Dyck path of semilength `n`* if the lattice path that starts at
`(0, 0)` and follows these steps never goes below height `0` and ends at `(2 * n, 0)`: for every
`i ≤ 2 * n` there are at least as many up-steps as down-steps among the first `i` steps, and in
total there are `n` up-steps and `n` down-steps. -/
def IsDyckPath (n : ℕ) (p : Fin (2 * n) → Bool) : Prop :=
  (∀ i : ℕ, i ≤ 2 * n →
      (Finset.univ.filter fun j : Fin (2 * n) => (j : ℕ) < i ∧ p j = false).card ≤
        (Finset.univ.filter fun j : Fin (2 * n) => (j : ℕ) < i ∧ p j = true).card) ∧
    (Finset.univ.filter fun j : Fin (2 * n) => p j = true).card = n ∧
    (Finset.univ.filter fun j : Fin (2 * n) => p j = false).card = n

/-- Being a Dyck path is decidable, so the Dyck paths of semilength `n` form a finite type. -/
instance IsDyckPath.instDecidablePred (n : ℕ) : DecidablePred (IsDyckPath n) := fun p => by
  unfold IsDyckPath
  infer_instance

/-- The height `y_i` of the step `p i`: the height of the path just before that step, that is,
the number of up-steps minus the number of down-steps among the steps `p j` with `j < i`. (The
subtraction is the truncated subtraction of `ℕ`; for a Dyck path it is an honest difference,
because no prefix has more down-steps than up-steps.) -/
def stepHeight {n : ℕ} (p : Fin (2 * n) → Bool) (i : Fin (2 * n)) : ℕ :=
  (Finset.univ.filter fun j : Fin (2 * n) => j < i ∧ p j = true).card -
    (Finset.univ.filter fun j : Fin (2 * n) => j < i ∧ p j = false).card

/-- The weight `wt_b(P)` of a path `P` with respect to `b : ℕ → ℤ`: the product of `b h` over the
up-steps of `P`, where `h` is the height of the up-step. -/
def dyckWeight (b : ℕ → ℤ) {n : ℕ} (p : Fin (2 * n) → Bool) : ℤ :=
  ∏ i : Fin (2 * n) with p i = true, b (stepHeight p i)

/-- The weighted Catalan number `C_n^b` (Definition 1 of Inagaki–Pramatarova): the sum of the
weights `wt_b(P)` over all Dyck paths `P` of semilength `n`. -/
def weightedCatalan (b : ℕ → ℤ) (n : ℕ) : ℤ :=
  ∑ p : {p : Fin (2 * n) → Bool // IsDyckPath n p}, dyckWeight b p.1

/-- The Catalan number `C_n`, as the weighted Catalan number for the constant weight `1`, that is,
the number of Dyck paths of semilength `n`. It equals Mathlib's `catalan n`
(`GaoGuCatalan.catalanInt_eq_catalan`). -/
def catalanInt (n : ℕ) : ℤ :=
  weightedCatalan (fun _ => 1) n

/-- The iterated forward difference `Δ^k f`, where `(Δ f) x = f (x + 1) - f x`, `Δ^0 f = f` and
`Δ^(k + 1) f = Δ (Δ^k f)`. -/
def forwardDiff : ℕ → (ℕ → ℤ) → ℕ → ℤ
  | 0, f => f
  | k + 1, f => fun x => forwardDiff k f (x + 1) - forwardDiff k f x

/-- The sum `s₂(n)` of the digits of the binary expansion of `n`. -/
def binaryDigitSum (n : ℕ) : ℕ :=
  (Nat.digits 2 n).sum

/-- The `2`-adic valuation `ξ₂(z)` of an integer `z`: for `z ≠ 0`, the largest `m` such that
`2 ^ m ∣ z`. This is Mathlib's `padicValInt 2 z`, whose value at `z = 0` is `0`. -/
def val2Int (z : ℤ) : ℕ :=
  padicValInt 2 z

/-- The hypotheses (i), (ii) and (iii) of Conjecture 2.14 of Gao and Gu on a weight function
`b : ℕ → ℤ`:

* (i) `b 0` is odd;
* (ii) `2 ^ (k - s₂(k))` divides `(Δ^k b) x` for all `k ≥ 2` and all `x`;
* (iii) `b 0 ≡ b 1 (mod 4)`.

In (ii) the exponent `k - binaryDigitSum k` is an honest difference, because `s₂(k) ≤ k`. -/
def GaoGuHypotheses (b : ℕ → ℤ) : Prop :=
  Odd (b 0) ∧
    (∀ k : ℕ, 2 ≤ k → ∀ x : ℕ, (2 : ℤ) ^ (k - binaryDigitSum k) ∣ forwardDiff k b x) ∧
    (4 : ℤ) ∣ b 1 - b 0

/-- The weight function `b_t(x) = (4 t + 1) x ^ 3 - x ^ 2 + 1` of Inagaki and Pramatarova. -/
def counterexampleFn (t : ℤ) (x : ℕ) : ℤ :=
  (4 * t + 1) * (x : ℤ) ^ 3 - (x : ℤ) ^ 2 + 1

/-- **Lemma 7 of Inagaki–Pramatarova.** For every integer `t`, the function `b_t` satisfies
conditions (i), (ii) and (iii) of Conjecture 2.14 of Gao and Gu. -/
theorem counterexample_satisfies_hypotheses (t : ℤ) : GaoGuHypotheses (counterexampleFn t) := by
  sorry

/-- **Equation (1) of Inagaki–Pramatarova**, for an arbitrary weight function `b`: the weighted
Catalan number `C_4^b` as a polynomial in `b 0`, `b 1`, `b 2` and `b 3`. Its fourteen monomials,
counted with multiplicity, are the weights of the fourteen Dyck paths of semilength `4`. -/
theorem weightedCatalan_four_formula (b : ℕ → ℤ) :
    weightedCatalan b 4 =
      b 0 ^ 4 + 3 * b 0 ^ 3 * b 1 + 3 * b 0 ^ 2 * b 1 ^ 2 + b 0 * b 1 ^ 3 +
        2 * b 0 ^ 2 * b 1 * b 2 + 2 * b 0 * b 1 ^ 2 * b 2 + b 0 * b 1 * b 2 ^ 2 +
        b 0 * b 1 * b 2 * b 3 := by
  sorry

/-- The numbers `catalanInt n` are the Catalan numbers: the number of Dyck paths of semilength
`n` is Mathlib's `catalan n`, which equals `(2 * n).choose n / (n + 1)` by
`catalan_eq_centralBinom_div`. -/
theorem catalanInt_eq_catalan (n : ℕ) : catalanInt n = (catalan n : ℤ) := by
  sorry

/-- The classical formula `ξ₂(C_n) = s₂(n + 1) - 1` for the `2`-adic valuation of the Catalan
numbers. With it, the conclusion `ξ₂(C_n^b) = ξ₂(C_n) = s₂(n + 1) - 1` of Conjecture 2.14 of Gao
and Gu is equivalent to `ξ₂(C_n^b) = ξ₂(C_n)`. -/
theorem val2Int_catalanInt (n : ℕ) : val2Int (catalanInt n) = binaryDigitSum (n + 1) - 1 := by
  sorry

/-- **The closed form of `C_4^{b_t}`**, obtained by substituting `b_t(0) = 1`, `b_t(1) = 4 t + 1`,
`b_t(2) = 32 t + 5` and `b_t(3) = 108 t + 19` into Equation (1). The cubic factor is congruent to
`1` modulo `3`, so `C_4^{b_t} ≠ 0` for every integer `t`. -/
theorem weightedCatalan_counterexampleFn_four (t : ℤ) :
    weightedCatalan (counterexampleFn t) 4 =
      4 * (4752 * t ^ 3 + 2844 * t ^ 2 + 561 * t + 37) := by
  sorry

/-- **First proof of Theorem 6, the case `n = 4`.** For every integer `t`, the weighted Catalan
number `C_4^{b_t}` is nonzero and divisible by `4`, so `ξ₂(C_4^{b_t}) ≥ 2`, whereas `C_4 = 14` and
`ξ₂(C_4) = 1`; hence `ξ₂(C_4^{b_t}) ≠ ξ₂(C_4)`. -/
theorem counterexample_four (t : ℤ) :
    weightedCatalan (counterexampleFn t) 4 ≠ 0 ∧
      (4 : ℤ) ∣ weightedCatalan (counterexampleFn t) 4 ∧
      2 ≤ val2Int (weightedCatalan (counterexampleFn t) 4) ∧
      catalanInt 4 = 14 ∧
      val2Int (catalanInt 4) = 1 ∧
      val2Int (weightedCatalan (counterexampleFn t) 4) ≠ val2Int (catalanInt 4) := by
  sorry

/-- **Theorem 6 of Inagaki–Pramatarova.** For every integer `t`, the function `b_t` satisfies
conditions (i), (ii) and (iii) of Conjecture 2.14 of Gao and Gu, and there is an `n` such that
`C_n^{b_t} ≠ 0` and `ξ₂(C_n^{b_t}) ≠ ξ₂(C_n)`. -/
theorem counterexample_main (t : ℤ) :
    GaoGuHypotheses (counterexampleFn t) ∧
      ∃ n : ℕ, weightedCatalan (counterexampleFn t) n ≠ 0 ∧
        val2Int (weightedCatalan (counterexampleFn t) n) ≠ val2Int (catalanInt n) := by
  sorry

/-- **Conjecture 2.14 of Gao and Gu is false**: it is not true that `ξ₂(C_n^b) = ξ₂(C_n)` for all
`n` whenever `b` satisfies conditions (i), (ii) and (iii). -/
theorem disproof_gao_gu_conjecture :
    ¬ (∀ b : ℕ → ℤ, GaoGuHypotheses b →
        ∀ n : ℕ, val2Int (weightedCatalan b n) = val2Int (catalanInt n)) := by
  sorry

/-- **There are infinitely many counterexamples** to Conjecture 2.14 of Gao and Gu: infinitely
many weight functions `b` satisfy conditions (i), (ii) and (iii) although `C_n^b ≠ 0` and
`ξ₂(C_n^b) ≠ ξ₂(C_n)` for some `n`. -/
theorem infinite_counterexamples :
    Set.Infinite {b : ℕ → ℤ | GaoGuHypotheses b ∧
      ∃ n : ℕ, weightedCatalan b n ≠ 0 ∧
        val2Int (weightedCatalan b n) ≠ val2Int (catalanInt n)} := by
  sorry

end GaoGuCatalan
