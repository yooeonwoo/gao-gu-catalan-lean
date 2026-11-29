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

public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum.DivMod
public import GaoGuCatalan.Catalan

@[expose] public section

/-!
# Counterexamples to the conjecture of Gao and Gu

This file proves the results of R. Inagaki and D. Pramatarova, *Counterexamples to a conjecture of
Gao and Gu on weighted Catalan numbers* (arXiv:2611.26953), for the weight functions
`b_t(x) = (4 t + 1) x ^ 3 - x ^ 2 + 1`, `t ∈ ℤ`.

## Main results

* `counterexample_satisfies_hypotheses_proved` (Lemma 7): every `b_t` satisfies the hypotheses
  (i), (ii) and (iii) of Conjecture 2.14 of Gao and Gu.
* `weightedCatalan_counterexampleFn_four_proved`: the closed form
  `C_4^{b_t} = 4 (4752 t ^ 3 + 2844 t ^ 2 + 561 t + 37)`, obtained from Equation (1) of the paper.
* `counterexample_four_proved`: `C_4^{b_t}` is nonzero and divisible by `4`, so
  `ξ₂(C_4^{b_t}) ≥ 2`, whereas `C_4 = 14` and `ξ₂(C_4) = 1`.
* `counterexample_main_proved` (Theorem 6), `disproof_gao_gu_conjecture_proved` and
  `infinite_counterexamples_proved`: the conjecture fails for every `b_t`, and the `b_t` are
  pairwise distinct.
* `val2Int_catalanInt_proved`: the classical formula `ξ₂(C_n) = s₂(n + 1) - 1`, which is the
  remaining part of the conclusion of the conjecture.
-/

namespace GaoGuCatalan

/-! ### The `2`-adic valuation -/

/-- For `z ≠ 0`, the number `ξ₂(z) = val2Int z` is the largest `m` such that `2 ^ m ∣ z`. -/
theorem two_pow_dvd_iff_le_val2Int {z : ℤ} (hz : z ≠ 0) (m : ℕ) :
    (2 : ℤ) ^ m ∣ z ↔ m ≤ val2Int z := by
  have h := padicValInt_dvd_iff (p := 2) m z
  rw [Nat.cast_ofNat] at h
  exact h.trans (or_iff_right hz)

theorem val2Int_natCast (n : ℕ) : val2Int (n : ℤ) = padicValNat 2 n :=
  padicValInt.of_nat

/-! ### Binary digit sums -/

theorem binaryDigitSum_le (n : ℕ) : binaryDigitSum n ≤ n :=
  Nat.digit_sum_le 2 n

theorem binaryDigitSum_two : binaryDigitSum 2 = 1 := by decide

theorem binaryDigitSum_three : binaryDigitSum 3 = 2 := by decide

/-- `2 ^ (2 - s₂(2)) = 2`. -/
theorem two_pow_two_sub_binaryDigitSum : (2 : ℤ) ^ (2 - binaryDigitSum 2) = 2 := by
  rw [binaryDigitSum_two]
  norm_num

/-- `2 ^ (3 - s₂(3)) = 2`. -/
theorem two_pow_three_sub_binaryDigitSum : (2 : ℤ) ^ (3 - binaryDigitSum 3) = 2 := by
  rw [binaryDigitSum_three]
  norm_num

theorem binaryDigitSum_two_mul (n : ℕ) : binaryDigitSum (2 * n) = binaryDigitSum n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rfl
  · unfold binaryDigitSum
    rw [Nat.digits_base_mul one_lt_two hn, List.sum_cons, zero_add]

/-- **Legendre's formula for `p = 2`**: `ξ₂(m!) = m - s₂(m)`. -/
theorem padicValNat_two_factorial_add (m : ℕ) :
    padicValNat 2 m.factorial + binaryDigitSum m = m := by
  have h := sub_one_mul_padicValNat_factorial (p := 2) m
  have hle := binaryDigitSum_le m
  unfold binaryDigitSum at hle ⊢
  omega

/-! ### Forward differences -/

theorem forwardDiff_succ (k : ℕ) (f : ℕ → ℤ) (x : ℕ) :
    forwardDiff (k + 1) f x = forwardDiff k f (x + 1) - forwardDiff k f x :=
  rfl

/-- `forwardDiff k` is the `k`-th iterate of Mathlib's forward difference operator `fwdDiff 1`. -/
theorem forwardDiff_eq_iterate_fwdDiff (k : ℕ) (f : ℕ → ℤ) :
    forwardDiff k f = (fwdDiff 1)^[k] f := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ← ih]
    rfl

/-- If the `k₀`-th forward difference vanishes identically, so do all higher ones. -/
theorem forwardDiff_eq_zero_of_le {f : ℕ → ℤ} {k₀ : ℕ} (h₀ : ∀ x, forwardDiff k₀ f x = 0)
    {k : ℕ} (hk : k₀ ≤ k) (x : ℕ) : forwardDiff k f x = 0 := by
  induction k, hk using Nat.le_induction generalizing x with
  | base => exact h₀ x
  | succ k _ ih => rw [forwardDiff_succ, ih, ih, sub_zero]

/-! ### The weight functions `b_t` -/

theorem counterexampleFn_zero (t : ℤ) : counterexampleFn t 0 = 1 := by
  unfold counterexampleFn
  push_cast
  ring

theorem counterexampleFn_one (t : ℤ) : counterexampleFn t 1 = 4 * t + 1 := by
  unfold counterexampleFn
  push_cast
  ring

theorem counterexampleFn_two (t : ℤ) : counterexampleFn t 2 = 32 * t + 5 := by
  unfold counterexampleFn
  push_cast
  ring

theorem counterexampleFn_three (t : ℤ) : counterexampleFn t 3 = 108 * t + 19 := by
  unfold counterexampleFn
  push_cast
  ring

/-- Distinct parameters give distinct weight functions. -/
theorem counterexampleFn_injective : Function.Injective counterexampleFn := by
  intro t t' h
  have h1 := congrFun h 1
  rw [counterexampleFn_one, counterexampleFn_one] at h1
  omega

theorem forwardDiff_one_counterexampleFn (t : ℤ) (x : ℕ) :
    forwardDiff 1 (counterexampleFn t) x =
      (12 * t + 3) * (x : ℤ) ^ 2 + (12 * t + 1) * (x : ℤ) + 4 * t := by
  simp only [forwardDiff, counterexampleFn]
  push_cast
  ring

theorem forwardDiff_two_counterexampleFn (t : ℤ) (x : ℕ) :
    forwardDiff 2 (counterexampleFn t) x = (24 * t + 6) * (x : ℤ) + 24 * t + 4 := by
  simp only [forwardDiff, counterexampleFn]
  push_cast
  ring

theorem forwardDiff_three_counterexampleFn (t : ℤ) (x : ℕ) :
    forwardDiff 3 (counterexampleFn t) x = 24 * t + 6 := by
  simp only [forwardDiff, counterexampleFn]
  push_cast
  ring

theorem forwardDiff_four_counterexampleFn (t : ℤ) (x : ℕ) :
    forwardDiff 4 (counterexampleFn t) x = 0 := by
  simp only [forwardDiff, counterexampleFn]
  push_cast
  ring

theorem forwardDiff_counterexampleFn_of_four_le (t : ℤ) {k : ℕ} (hk : 4 ≤ k) (x : ℕ) :
    forwardDiff k (counterexampleFn t) x = 0 :=
  forwardDiff_eq_zero_of_le (forwardDiff_four_counterexampleFn t) hk x

/-- **Lemma 7 of Inagaki–Pramatarova.** For every integer `t`, the function `b_t` satisfies
conditions (i), (ii) and (iii) of Conjecture 2.14 of Gao and Gu. -/
theorem counterexample_satisfies_hypotheses_proved (t : ℤ) :
    GaoGuHypotheses (counterexampleFn t) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [counterexampleFn_zero]
    exact odd_one
  · intro k hk x
    rcases Nat.lt_or_ge k 4 with h4 | h4
    · interval_cases k
      · rw [two_pow_two_sub_binaryDigitSum, forwardDiff_two_counterexampleFn]
        exact ⟨(12 * t + 3) * (x : ℤ) + 12 * t + 2, by ring⟩
      · rw [two_pow_three_sub_binaryDigitSum, forwardDiff_three_counterexampleFn]
        exact ⟨12 * t + 3, by ring⟩
    · rw [forwardDiff_counterexampleFn_of_four_le t h4]
      exact dvd_zero _
  · rw [counterexampleFn_one, counterexampleFn_zero]
    exact ⟨t, by ring⟩

/-! ### The weighted Catalan number `C_4^{b_t}` -/

/-- **The closed form of `C_4^{b_t}`**, obtained by substituting `b_t(0) = 1`, `b_t(1) = 4 t + 1`,
`b_t(2) = 32 t + 5` and `b_t(3) = 108 t + 19` into Equation (1). The cubic factor is congruent to
`1` modulo `3`, so `C_4^{b_t} ≠ 0` for every integer `t`. -/
theorem weightedCatalan_counterexampleFn_four_proved (t : ℤ) :
    weightedCatalan (counterexampleFn t) 4 =
      4 * (4752 * t ^ 3 + 2844 * t ^ 2 + 561 * t + 37) := by
  rw [weightedCatalan_four_formula_proved, counterexampleFn_zero, counterexampleFn_one,
    counterexampleFn_two, counterexampleFn_three]
  ring

/-- The cubic factor of `C_4^{b_t}` is congruent to `1` modulo `3`, hence nonzero. -/
theorem counterexample_cubic_ne_zero (t : ℤ) :
    4752 * t ^ 3 + 2844 * t ^ 2 + 561 * t + 37 ≠ 0 := by
  intro h
  have h3 : 3 * (1584 * t ^ 3 + 948 * t ^ 2 + 187 * t + 12) + 1 = 0 := by linarith
  omega

/-- `C_4^{b_t} ≠ 0` for every integer `t`, so that `ξ₂(C_4^{b_t})` is defined. -/
theorem weightedCatalan_counterexampleFn_four_ne_zero (t : ℤ) :
    weightedCatalan (counterexampleFn t) 4 ≠ 0 := by
  rw [weightedCatalan_counterexampleFn_four_proved]
  exact mul_ne_zero (by norm_num) (counterexample_cubic_ne_zero t)

/-- `C_4^{b_t} ≡ 0 (mod 4)` for every integer `t`. -/
theorem four_dvd_weightedCatalan_counterexampleFn_four (t : ℤ) :
    (4 : ℤ) ∣ weightedCatalan (counterexampleFn t) 4 :=
  ⟨_, weightedCatalan_counterexampleFn_four_proved t⟩

/-- `C_4 = 14`. -/
theorem catalanInt_four : catalanInt 4 = 14 := by
  rw [catalanInt, weightedCatalan_four_formula_proved]
  norm_num

/-- `ξ₂(C_4) = 1`. -/
theorem val2Int_catalanInt_four : val2Int (catalanInt 4) = 1 := by
  rw [catalanInt_four]
  have h14 : (14 : ℤ) ≠ 0 := by norm_num
  have h1 : 1 ≤ val2Int 14 := (two_pow_dvd_iff_le_val2Int h14 1).mp (by norm_num)
  have h2 : ¬ 2 ≤ val2Int 14 := fun h =>
    absurd ((two_pow_dvd_iff_le_val2Int h14 2).mpr h) (by norm_num)
  omega

/-- **First proof of Theorem 6, the case `n = 4`.** For every integer `t`, the weighted Catalan
number `C_4^{b_t}` is nonzero and divisible by `4`, so `ξ₂(C_4^{b_t}) ≥ 2`, whereas `C_4 = 14` and
`ξ₂(C_4) = 1`; hence `ξ₂(C_4^{b_t}) ≠ ξ₂(C_4)`. -/
theorem counterexample_four_proved (t : ℤ) :
    weightedCatalan (counterexampleFn t) 4 ≠ 0 ∧
      (4 : ℤ) ∣ weightedCatalan (counterexampleFn t) 4 ∧
      2 ≤ val2Int (weightedCatalan (counterexampleFn t) 4) ∧
      catalanInt 4 = 14 ∧
      val2Int (catalanInt 4) = 1 ∧
      val2Int (weightedCatalan (counterexampleFn t) 4) ≠ val2Int (catalanInt 4) := by
  have hne := weightedCatalan_counterexampleFn_four_ne_zero t
  have hdvd := four_dvd_weightedCatalan_counterexampleFn_four t
  have h2 : 2 ≤ val2Int (weightedCatalan (counterexampleFn t) 4) := by
    rw [← two_pow_dvd_iff_le_val2Int hne]
    exact hdvd
  have h1 := val2Int_catalanInt_four
  exact ⟨hne, hdvd, h2, catalanInt_four, h1, by omega⟩

/-- **Theorem 6 of Inagaki–Pramatarova.** For every integer `t`, the function `b_t` satisfies
conditions (i), (ii) and (iii) of Conjecture 2.14 of Gao and Gu, and there is an `n` such that
`C_n^{b_t} ≠ 0` and `ξ₂(C_n^{b_t}) ≠ ξ₂(C_n)`. -/
theorem counterexample_main_proved (t : ℤ) :
    GaoGuHypotheses (counterexampleFn t) ∧
      ∃ n : ℕ, weightedCatalan (counterexampleFn t) n ≠ 0 ∧
        val2Int (weightedCatalan (counterexampleFn t) n) ≠ val2Int (catalanInt n) := by
  obtain ⟨hne, -, -, -, -, h⟩ := counterexample_four_proved t
  exact ⟨counterexample_satisfies_hypotheses_proved t, 4, hne, h⟩

/-- **Conjecture 2.14 of Gao and Gu is false.** -/
theorem disproof_gao_gu_conjecture_proved :
    ¬ (∀ b : ℕ → ℤ, GaoGuHypotheses b →
        ∀ n : ℕ, val2Int (weightedCatalan b n) = val2Int (catalanInt n)) := by
  intro h
  obtain ⟨hb, n, -, hn⟩ := counterexample_main_proved 0
  exact hn (h _ hb n)

/-- **There are infinitely many counterexamples** to Conjecture 2.14 of Gao and Gu. -/
theorem infinite_counterexamples_proved :
    Set.Infinite {b : ℕ → ℤ | GaoGuHypotheses b ∧
      ∃ n : ℕ, weightedCatalan b n ≠ 0 ∧
        val2Int (weightedCatalan b n) ≠ val2Int (catalanInt n)} :=
  Set.infinite_of_injective_forall_mem counterexampleFn_injective counterexample_main_proved

/-- In particular, the set of weight functions that satisfy conditions (i), (ii) and (iii) and
violate the conclusion `ξ₂(C_n^b) = ξ₂(C_n)` for some `n` is infinite. -/
theorem infinite_setOf_val2Int_ne :
    Set.Infinite {b : ℕ → ℤ | GaoGuHypotheses b ∧
      ∃ n : ℕ, val2Int (weightedCatalan b n) ≠ val2Int (catalanInt n)} :=
  infinite_counterexamples_proved.mono fun _ hb => ⟨hb.1, hb.2.imp fun _ hn => hn.2⟩

/-! ### The `2`-adic valuation of the Catalan numbers -/

/-- `C_n · (n + 1)! · n! = (2 n)!`. -/
theorem catalan_mul_factorial_mul_factorial (n : ℕ) :
    catalan n * ((n + 1).factorial * n.factorial) = (2 * n).factorial := by
  have h1 := succ_mul_catalan_eq_centralBinom n
  have h2 := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
  rw [show 2 * n - n = n by omega] at h2
  rw [Nat.centralBinom_eq_two_mul_choose] at h1
  rw [Nat.factorial_succ, ← h2, ← h1]
  ring

/-- The classical formula `ξ₂(C_n) = s₂(n + 1) - 1` for the Catalan numbers, a consequence of
Legendre's formula. -/
theorem padicValNat_two_catalan (n : ℕ) :
    padicValNat 2 (catalan n) = binaryDigitSum (n + 1) - 1 := by
  have hfac := catalan_mul_factorial_mul_factorial n
  have hc : catalan n ≠ 0 := by
    rintro h
    rw [h, zero_mul] at hfac
    exact (Nat.factorial_ne_zero _) hfac.symm
  have hv : padicValNat 2 (catalan n) +
      (padicValNat 2 (n + 1).factorial + padicValNat 2 n.factorial) =
        padicValNat 2 (2 * n).factorial := by
    rw [← hfac,
      padicValNat.mul hc (mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)),
      padicValNat.mul (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _)]
  have h1 := padicValNat_two_factorial_add (n + 1)
  have h2 := padicValNat_two_factorial_add n
  have h3 := padicValNat_two_factorial_add (2 * n)
  rw [binaryDigitSum_two_mul] at h3
  omega

/-- **The `2`-adic valuation of the Catalan numbers**: `ξ₂(C_n) = s₂(n + 1) - 1`. -/
theorem val2Int_catalanInt_proved (n : ℕ) :
    val2Int (catalanInt n) = binaryDigitSum (n + 1) - 1 := by
  rw [catalanInt_eq_catalan_proved, val2Int_natCast, padicValNat_two_catalan]

end GaoGuCatalan
