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

public import GaoGuCatalan

@[expose] public section

/-!
# Proved Solution

Supplies complete Lean 4 proofs, with no placeholders, of the nine theorems of `Challenge.lean`
(`GaoGuCatalan.counterexample_satisfies_hypotheses`, `GaoGuCatalan.weightedCatalan_four_formula`,
`GaoGuCatalan.catalanInt_eq_catalan`, `GaoGuCatalan.val2Int_catalanInt`,
`GaoGuCatalan.weightedCatalan_counterexampleFn_four`, `GaoGuCatalan.counterexample_four`,
`GaoGuCatalan.counterexample_main`, `GaoGuCatalan.disproof_gao_gu_conjecture` and
`GaoGuCatalan.infinite_counterexamples`), matching `Challenge.lean` verbatim and using only the
three standard Lean axioms (`propext`, `Quot.sound`, `Classical.choice`). The definitions are
those of `GaoGuCatalan/Defs.lean`, which are identical to the ones in `Challenge.lean`.
-/

namespace GaoGuCatalan

/-- **Lemma 7 of Inagaki–Pramatarova.** For every integer `t`, the function `b_t` satisfies
conditions (i), (ii) and (iii) of Conjecture 2.14 of Gao and Gu. -/
theorem counterexample_satisfies_hypotheses (t : ℤ) : GaoGuHypotheses (counterexampleFn t) :=
  counterexample_satisfies_hypotheses_proved t

/-- **Equation (1) of Inagaki–Pramatarova**, for an arbitrary weight function `b`: the weighted
Catalan number `C_4^b` as a polynomial in `b 0`, `b 1`, `b 2` and `b 3`. Its fourteen monomials,
counted with multiplicity, are the weights of the fourteen Dyck paths of semilength `4`. -/
theorem weightedCatalan_four_formula (b : ℕ → ℤ) :
    weightedCatalan b 4 =
      b 0 ^ 4 + 3 * b 0 ^ 3 * b 1 + 3 * b 0 ^ 2 * b 1 ^ 2 + b 0 * b 1 ^ 3 +
        2 * b 0 ^ 2 * b 1 * b 2 + 2 * b 0 * b 1 ^ 2 * b 2 + b 0 * b 1 * b 2 ^ 2 +
        b 0 * b 1 * b 2 * b 3 :=
  weightedCatalan_four_formula_proved b

/-- The numbers `catalanInt n` are the Catalan numbers: the number of Dyck paths of semilength
`n` is Mathlib's `catalan n`, which equals `(2 * n).choose n / (n + 1)` by
`catalan_eq_centralBinom_div`. -/
theorem catalanInt_eq_catalan (n : ℕ) : catalanInt n = (catalan n : ℤ) :=
  catalanInt_eq_catalan_proved n

/-- The classical formula `ξ₂(C_n) = s₂(n + 1) - 1` for the `2`-adic valuation of the Catalan
numbers. With it, the conclusion `ξ₂(C_n^b) = ξ₂(C_n) = s₂(n + 1) - 1` of Conjecture 2.14 of Gao
and Gu is equivalent to `ξ₂(C_n^b) = ξ₂(C_n)`. -/
theorem val2Int_catalanInt (n : ℕ) : val2Int (catalanInt n) = binaryDigitSum (n + 1) - 1 :=
  val2Int_catalanInt_proved n

/-- **The closed form of `C_4^{b_t}`**, obtained by substituting `b_t(0) = 1`, `b_t(1) = 4 t + 1`,
`b_t(2) = 32 t + 5` and `b_t(3) = 108 t + 19` into Equation (1). The cubic factor is congruent to
`1` modulo `3`, so `C_4^{b_t} ≠ 0` for every integer `t`. -/
theorem weightedCatalan_counterexampleFn_four (t : ℤ) :
    weightedCatalan (counterexampleFn t) 4 =
      4 * (4752 * t ^ 3 + 2844 * t ^ 2 + 561 * t + 37) :=
  weightedCatalan_counterexampleFn_four_proved t

/-- **First proof of Theorem 6, the case `n = 4`.** For every integer `t`, the weighted Catalan
number `C_4^{b_t}` is nonzero and divisible by `4`, so `ξ₂(C_4^{b_t}) ≥ 2`, whereas `C_4 = 14` and
`ξ₂(C_4) = 1`; hence `ξ₂(C_4^{b_t}) ≠ ξ₂(C_4)`. -/
theorem counterexample_four (t : ℤ) :
    weightedCatalan (counterexampleFn t) 4 ≠ 0 ∧
      (4 : ℤ) ∣ weightedCatalan (counterexampleFn t) 4 ∧
      2 ≤ val2Int (weightedCatalan (counterexampleFn t) 4) ∧
      catalanInt 4 = 14 ∧
      val2Int (catalanInt 4) = 1 ∧
      val2Int (weightedCatalan (counterexampleFn t) 4) ≠ val2Int (catalanInt 4) :=
  counterexample_four_proved t

/-- **Theorem 6 of Inagaki–Pramatarova.** For every integer `t`, the function `b_t` satisfies
conditions (i), (ii) and (iii) of Conjecture 2.14 of Gao and Gu, and there is an `n` such that
`C_n^{b_t} ≠ 0` and `ξ₂(C_n^{b_t}) ≠ ξ₂(C_n)`. -/
theorem counterexample_main (t : ℤ) :
    GaoGuHypotheses (counterexampleFn t) ∧
      ∃ n : ℕ, weightedCatalan (counterexampleFn t) n ≠ 0 ∧
        val2Int (weightedCatalan (counterexampleFn t) n) ≠ val2Int (catalanInt n) :=
  counterexample_main_proved t

/-- **Conjecture 2.14 of Gao and Gu is false**: it is not true that `ξ₂(C_n^b) = ξ₂(C_n)` for all
`n` whenever `b` satisfies conditions (i), (ii) and (iii). -/
theorem disproof_gao_gu_conjecture :
    ¬ (∀ b : ℕ → ℤ, GaoGuHypotheses b →
        ∀ n : ℕ, val2Int (weightedCatalan b n) = val2Int (catalanInt n)) :=
  disproof_gao_gu_conjecture_proved

/-- **There are infinitely many counterexamples** to Conjecture 2.14 of Gao and Gu: infinitely
many weight functions `b` satisfy conditions (i), (ii) and (iii) although `C_n^b ≠ 0` and
`ξ₂(C_n^b) ≠ ξ₂(C_n)` for some `n`. -/
theorem infinite_counterexamples :
    Set.Infinite {b : ℕ → ℤ | GaoGuHypotheses b ∧
      ∃ n : ℕ, weightedCatalan b n ≠ 0 ∧
        val2Int (weightedCatalan b n) ≠ val2Int (catalanInt n)} :=
  infinite_counterexamples_proved

end GaoGuCatalan
