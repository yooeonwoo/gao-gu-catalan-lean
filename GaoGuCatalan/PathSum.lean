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

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.Ring
public import GaoGuCatalan.Defs

@[expose] public section

/-!
# A transfer recursion for weighted Catalan numbers

A Dyck path is built one step at a time. For a sequence `p : Fin m → Bool` of `m` steps this file
introduces the number `countBefore p c i` of steps equal to `c` among the first `i` steps, the
property `IsBallot p` that no prefix has more down-steps than up-steps, and the weight
`prefixWeight b p`. Appending one step with `Fin.snoc` changes these quantities in a simple way,
which gives the transfer recursion

* `pathSum b 0 h = if h = 0 then 1 else 0`,
* `pathSum b (m + 1) 0 = pathSum b m 1`,
* `pathSum b (m + 1) (h + 1) = b h * pathSum b m h + pathSum b m (h + 2)`

for the total weight `pathSum b m h` of the ballot sequences of `m` steps that end at height `h`
(`sum_prefixWeight_eq_pathSum`). Since the Dyck paths of semilength `n` are the ballot sequences of
`2 * n` steps that end at height `0`, this yields

`weightedCatalan b n = pathSum b (2 * n) 0` (`weightedCatalan_eq_pathSum`),

and unfolding the recursion for `n = 4` gives Equation (1) of the paper of Inagaki and Pramatarova
(`weightedCatalan_four_formula_proved`).
-/

namespace GaoGuCatalan

open Finset

/-! ### Counting steps in a prefix -/

/-- The number of indices `j < i` with `p j = c`: the number of up-steps (`c = true`) or of
down-steps (`c = false`) among the first `i` steps of `p`. -/
def countBefore {m : ℕ} (p : Fin m → Bool) (c : Bool) (i : ℕ) : ℕ :=
  (univ.filter fun j : Fin m => (j : ℕ) < i ∧ p j = c).card

theorem countBefore_eq_sum {m : ℕ} (p : Fin m → Bool) (c : Bool) (i : ℕ) :
    countBefore p c i = ∑ j : Fin m, if (j : ℕ) < i ∧ p j = c then 1 else 0 :=
  card_filter _ _

/-- Prefixes longer than the whole sequence contain every step. -/
theorem countBefore_of_le {m : ℕ} (p : Fin m → Bool) (c : Bool) {i : ℕ} (hi : m ≤ i) :
    countBefore p c i = countBefore p c m := by
  unfold countBefore
  congr 1
  refine filter_congr fun j _ => ?_
  have h1 : (j : ℕ) < i := j.isLt.trans_le hi
  have h2 : (j : ℕ) < m := j.isLt
  simp only [h1, h2]

/-- Every step is an up-step or a down-step. -/
theorem countBefore_true_add_false {m : ℕ} (p : Fin m → Bool) :
    countBefore p true m + countBefore p false m = m := by
  have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin m))) (fun j => p j = true)
  rw [card_univ, Fintype.card_fin] at h
  have h1 : countBefore p true m = (univ.filter fun j : Fin m => p j = true).card := by
    unfold countBefore
    congr 1
    exact filter_congr fun j _ => by simp only [j.isLt, true_and]
  have h2 : countBefore p false m = (univ.filter fun j : Fin m => ¬ p j = true).card := by
    unfold countBefore
    congr 1
    exact filter_congr fun j _ => by simp only [j.isLt, true_and, Bool.not_eq_true]
  rw [h1, h2, h]

/-- Appending a step `x` adds one to the count of `c` exactly for the prefixes that contain the
new step, when `x = c`. -/
theorem countBefore_snoc {m : ℕ} (q : Fin m → Bool) (x c : Bool) (i : ℕ) :
    countBefore (Fin.snoc q x : Fin (m + 1) → Bool) c i =
      countBefore q c i + if m < i ∧ x = c then 1 else 0 := by
  simp only [countBefore_eq_sum, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
    Fin.val_castSucc, Fin.val_last]

/-! ### Ballot sequences and their weights -/

/-- A sequence of steps is a *ballot sequence* if none of its prefixes has more down-steps than
up-steps, that is, if the corresponding lattice path never goes below its starting height. -/
def IsBallot {m : ℕ} (p : Fin m → Bool) : Prop :=
  ∀ i : ℕ, i ≤ m → countBefore p false i ≤ countBefore p true i

instance IsBallot.instDecidablePred (m : ℕ) : DecidablePred (IsBallot (m := m)) := fun p => by
  unfold IsBallot
  infer_instance

theorem IsBallot.le {m : ℕ} {p : Fin m → Bool} (hp : IsBallot p) :
    countBefore p false m ≤ countBefore p true m :=
  hp m le_rfl

/-- A sequence with an appended step is a ballot sequence if and only if the original sequence
is one and the appended step does not go below the starting height. -/
theorem isBallot_snoc {m : ℕ} (q : Fin m → Bool) (x : Bool) :
    IsBallot (Fin.snoc q x : Fin (m + 1) → Bool) ↔
      IsBallot q ∧ countBefore q false m + (if x = false then 1 else 0) ≤
        countBefore q true m + (if x = true then 1 else 0) := by
  constructor
  · intro h
    refine ⟨fun i hi => ?_, ?_⟩
    · have := h i (hi.trans (Nat.le_succ m))
      simpa only [countBefore_snoc, not_lt.mpr hi, false_and, ite_false, add_zero] using this
    · have := h (m + 1) le_rfl
      simpa only [countBefore_snoc, Nat.lt_succ_self, true_and,
        countBefore_of_le q _ (Nat.le_succ m)] using this
  · rintro ⟨hq, hx⟩ i hi
    rcases Nat.lt_or_ge m i with hmi | hmi
    · obtain rfl : i = m + 1 := le_antisymm hi hmi
      simpa only [countBefore_snoc, Nat.lt_succ_self, true_and,
        countBefore_of_le q _ (Nat.le_succ m)] using hx
    · simpa only [countBefore_snoc, not_lt.mpr hmi, false_and, ite_false, add_zero] using hq i hmi

/-- The weight of a sequence of steps: the product, over its up-steps, of the value of `b` at the
height of the step (the number of earlier up-steps minus the number of earlier down-steps). -/
def prefixWeight (b : ℕ → ℤ) {m : ℕ} (p : Fin m → Bool) : ℤ :=
  ∏ j : Fin m, if p j = true then b (countBefore p true j - countBefore p false j) else 1

/-- Appending an up-step at height `h` multiplies the weight by `b h`; appending a down-step
does not change it. -/
theorem prefixWeight_snoc (b : ℕ → ℤ) {m : ℕ} (q : Fin m → Bool) (x : Bool) :
    prefixWeight b (Fin.snoc q x : Fin (m + 1) → Bool) =
      prefixWeight b q *
        if x = true then b (countBefore q true m - countBefore q false m) else 1 := by
  unfold prefixWeight
  rw [Fin.prod_univ_castSucc]
  congr 1
  · refine prod_congr rfl fun j _ => ?_
    have hj : ¬ m < (j : ℕ) := not_lt.mpr j.isLt.le
    simp only [Fin.snoc_castSucc, countBefore_snoc, Fin.val_castSucc, hj, false_and, ite_false,
      add_zero]
  · simp only [Fin.snoc_last, countBefore_snoc, Fin.val_last, lt_irrefl, false_and, ite_false,
      add_zero]

/-! ### The transfer recursion -/

/-- The transfer recursion: `pathSum b m h` is the total weight of the ballot sequences of `m`
steps that end at height `h` (see `sum_prefixWeight_eq_pathSum`). The last step of such a sequence
is either an up-step from height `h - 1`, of weight `b (h - 1)`, or a down-step from height
`h + 1`. -/
def pathSum (b : ℕ → ℤ) : ℕ → ℕ → ℤ
  | 0, h => if h = 0 then 1 else 0
  | m + 1, 0 => pathSum b m 1
  | m + 1, h + 1 => b h * pathSum b m h + pathSum b m (h + 2)

/-- The total weight of the ballot sequences of `m` steps with `h` more up-steps than down-steps
satisfies the transfer recursion. -/
theorem sum_prefixWeight_eq_pathSum (b : ℕ → ℤ) (m h : ℕ) :
    (∑ p : Fin m → Bool,
        if IsBallot p ∧ countBefore p true m = countBefore p false m + h then prefixWeight b p
        else 0) = pathSum b m h := by
  induction m generalizing h with
  | zero =>
    have hc : ∀ (p : Fin 0 → Bool) (c : Bool) (i : ℕ), countBefore p c i = 0 := fun p c i => by
      simp [countBefore]
    have hb : ∀ p : Fin 0 → Bool, IsBallot p := fun p i _ => by simp only [hc, le_refl]
    rw [Fintype.sum_unique]
    simp only [hb, hc, true_and, prefixWeight, univ_eq_empty, prod_empty, pathSum, zero_add,
      eq_comm (a := (0 : ℕ))]
  | succ m ih =>
    rw [← (Fin.snocEquiv fun _ => Bool).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [Fin.snocEquiv, Equiv.coe_fn_mk, isBallot_snoc, countBefore_snoc, prefixWeight_snoc,
      countBefore_of_le _ _ (Nat.le_succ m), Nat.lt_succ_self, true_and, ite_true, ite_false,
      Bool.true_eq_false, Bool.false_eq_true, add_zero, mul_one]
    cases h with
    | zero =>
      rw [pathSum, ← ih 1]
      have h1 : ∀ q : Fin m → Bool,
          (if (IsBallot q ∧ countBefore q false m ≤ countBefore q true m + 1) ∧
              countBefore q true m + 1 = countBefore q false m + 0 then
            prefixWeight b q * b (countBefore q true m - countBefore q false m) else 0) = 0 := by
        intro q
        refine ite_eq_right fun hq => ?_
        have := hq.1.1.le
        omega
      have h2 : ∀ q : Fin m → Bool,
          (if (IsBallot q ∧ countBefore q false m + 1 ≤ countBefore q true m) ∧
              countBefore q true m = countBefore q false m + 1 + 0 then prefixWeight b q else 0) =
            if IsBallot q ∧ countBefore q true m = countBefore q false m + 1 then prefixWeight b q
            else 0 := by
        intro q
        refine if_congr ⟨fun hq => ⟨hq.1.1, by omega⟩, fun hq => ⟨⟨hq.1, by omega⟩, by omega⟩⟩
          rfl rfl
      simp only [h1, h2, sum_const_zero, zero_add]
    | succ h =>
      rw [pathSum, ← ih h, ← ih (h + 2), mul_sum]
      congr 1
      · refine sum_congr rfl fun q _ => ?_
        by_cases hq : IsBallot q ∧ countBefore q true m = countBefore q false m + h
        · have hh : countBefore q true m - countBefore q false m = h := by omega
          rw [ite_eq_left hq, ite_eq_left ⟨⟨hq.1, by omega⟩, by omega⟩, hh, mul_comm]
        · rw [ite_eq_right hq, ite_eq_right fun hq' => hq ⟨hq'.1.1, by omega⟩, mul_zero]
      · refine sum_congr rfl fun q _ => ?_
        refine if_congr ⟨fun hq => ⟨hq.1.1, by omega⟩, fun hq => ⟨⟨hq.1, by omega⟩, by omega⟩⟩
          rfl rfl

/-! ### Dyck paths as ballot sequences -/

theorem stepHeight_eq {n : ℕ} (p : Fin (2 * n) → Bool) (i : Fin (2 * n)) :
    stepHeight p i = countBefore p true i - countBefore p false i :=
  rfl

theorem dyckWeight_eq_prefixWeight (b : ℕ → ℤ) {n : ℕ} (p : Fin (2 * n) → Bool) :
    dyckWeight b p = prefixWeight b p := by
  unfold dyckWeight prefixWeight
  rw [prod_filter]
  rfl

/-- The total number of steps equal to `c` is the count over the whole sequence. -/
theorem card_filter_eq_countBefore {m : ℕ} (p : Fin m → Bool) (c : Bool) :
    (univ.filter fun j : Fin m => p j = c).card = countBefore p c m := by
  unfold countBefore
  congr 1
  exact filter_congr fun j _ => by simp only [j.isLt, true_and]

/-- A Dyck path of semilength `n` is a ballot sequence of `2 * n` steps that ends at height `0`. -/
theorem isDyckPath_iff {n : ℕ} (p : Fin (2 * n) → Bool) :
    IsDyckPath n p ↔ IsBallot p ∧ countBefore p true (2 * n) = countBefore p false (2 * n) := by
  have hsum := countBefore_true_add_false p
  unfold IsDyckPath
  rw [card_filter_eq_countBefore, card_filter_eq_countBefore]
  refine and_congr Iff.rfl ⟨fun h => by omega, fun h => by omega⟩

/-- **Transfer recursion for weighted Catalan numbers.** The weighted Catalan number `C_n^b` is
the value `pathSum b (2 * n) 0` of the transfer recursion. -/
theorem weightedCatalan_eq_pathSum (b : ℕ → ℤ) (n : ℕ) :
    weightedCatalan b n = pathSum b (2 * n) 0 := by
  rw [← sum_prefixWeight_eq_pathSum, weightedCatalan,
    ← sum_subtype (univ.filter (IsDyckPath n)) (fun p => by simp) (dyckWeight b), sum_filter]
  refine sum_congr rfl fun p _ => ?_
  rw [dyckWeight_eq_prefixWeight]
  exact if_congr (isDyckPath_iff p) rfl rfl

/-- **Equation (1) of Inagaki–Pramatarova**, for an arbitrary weight function `b`. -/
theorem weightedCatalan_four_formula_proved (b : ℕ → ℤ) :
    weightedCatalan b 4 =
      b 0 ^ 4 + 3 * b 0 ^ 3 * b 1 + 3 * b 0 ^ 2 * b 1 ^ 2 + b 0 * b 1 ^ 3 +
        2 * b 0 ^ 2 * b 1 * b 2 + 2 * b 0 * b 1 ^ 2 * b 2 + b 0 * b 1 * b 2 ^ 2 +
        b 0 * b 1 * b 2 * b 3 := by
  rw [weightedCatalan_eq_pathSum]
  simp only [pathSum, Nat.reduceEqDiff, ↓reduceIte, mul_one, mul_zero, add_zero]
  ring

end GaoGuCatalan
