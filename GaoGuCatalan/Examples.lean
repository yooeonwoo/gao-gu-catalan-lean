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

public import Mathlib.Data.Fin.VecNotation
public import GaoGuCatalan.PathSum

@[expose] public section

/-!
# Sanity checks for the definitions

Two checks that the definitions of `GaoGuCatalan/Defs.lean` agree with the paper of Inagaki and
Pramatarova.

* The path `U U D U U D D U D D` of Figure 1 of the paper is a Dyck path of semilength `5`, its
  up-steps have heights `0, 1, 1, 2, 1`, and its weight is `b(0) b(1)^3 b(2)`
  (`isDyckPath_figurePath`, `stepHeight_figurePath`, `dyckWeight_figurePath`).
* The first weighted Catalan numbers are `C_0^b = 1`, `C_1^b = b(0)`, `C_2^b = b(0)^2 + b(0) b(1)`
  and `C_3^b = b(0)^3 + 2 b(0)^2 b(1) + b(0) b(1)^2 + b(0) b(1) b(2)` (`weightedCatalan_zero`,
  `weightedCatalan_one`, `weightedCatalan_two`, `weightedCatalan_three`).
-/

namespace GaoGuCatalan

open Finset

/-! ### The Dyck path of Figure 1 -/

/-- The Dyck path `U U D U U D D U D D` of Figure 1 of the paper. -/
def figurePath : Fin (2 * 5) → Bool :=
  ![true, true, false, true, true, false, false, true, false, false]

theorem isDyckPath_figurePath : IsDyckPath 5 figurePath := by decide

/-- The heights of the ten steps of the path of Figure 1. -/
theorem stepHeight_figurePath :
    ∀ i, stepHeight figurePath i = (![0, 1, 2, 1, 2, 3, 2, 1, 2, 1] : Fin (2 * 5) → ℕ) i := by
  decide

/-- The path of Figure 1 has weight `b(0) b(1)^3 b(2)`, as stated in the caption of the figure. -/
theorem dyckWeight_figurePath (b : ℕ → ℤ) : dyckWeight b figurePath = b 0 * b 1 ^ 3 * b 2 := by
  unfold dyckWeight
  rw [prod_filter]
  simp only [stepHeight_figurePath]
  simp only [Nat.reduceMul, figurePath, Fin.prod_univ_succ, Fin.isValue, Matrix.cons_val_zero,
    ↓reduceIte, Matrix.cons_val_succ, Bool.false_eq_true, univ_unique, Fin.default_eq_zero,
    Matrix.cons_val_fin_one, prod_const_one, mul_one, one_mul]
  ring

/-! ### Small weighted Catalan numbers -/

theorem weightedCatalan_zero (b : ℕ → ℤ) : weightedCatalan b 0 = 1 := by
  rw [weightedCatalan_eq_pathSum]
  simp only [pathSum, ↓reduceIte]

theorem weightedCatalan_one (b : ℕ → ℤ) : weightedCatalan b 1 = b 0 := by
  rw [weightedCatalan_eq_pathSum]
  simp only [pathSum, Nat.reduceEqDiff, ↓reduceIte, mul_one, add_zero]

theorem weightedCatalan_two (b : ℕ → ℤ) : weightedCatalan b 2 = b 0 ^ 2 + b 0 * b 1 := by
  rw [weightedCatalan_eq_pathSum]
  simp only [pathSum, Nat.reduceEqDiff, ↓reduceIte, mul_one, mul_zero, add_zero]
  ring

theorem weightedCatalan_three (b : ℕ → ℤ) :
    weightedCatalan b 3 = b 0 ^ 3 + 2 * b 0 ^ 2 * b 1 + b 0 * b 1 ^ 2 + b 0 * b 1 * b 2 := by
  rw [weightedCatalan_eq_pathSum]
  simp only [pathSum, Nat.reduceEqDiff, ↓reduceIte, mul_one, mul_zero, add_zero]
  ring

end GaoGuCatalan
