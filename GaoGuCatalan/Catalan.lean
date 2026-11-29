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

public import Mathlib.Combinatorics.Enumerative.DyckWord
public import GaoGuCatalan.PathSum

@[expose] public section

/-!
# Dyck paths and Catalan numbers

The Dyck paths of semilength `n` of `GaoGuCatalan.IsDyckPath` are in bijection with Mathlib's
Dyck words of semilength `n` (`dyckPathEquivDyckWord`): a sequence of steps is sent to the list of
its steps, `true ↦ U` and `false ↦ D`. Hence there are `catalan n` Dyck paths of semilength `n`
(`card_isDyckPath`), and the number `catalanInt n`, defined as the weighted Catalan number for the
constant weight `1`, is the Catalan number `catalan n` (`catalanInt_eq_catalan_proved`).
-/

namespace GaoGuCatalan

open Finset DyckStep

/-- The step of a Dyck word that corresponds to a Boolean step: `true ↦ U`, `false ↦ D`. -/
def toStep (c : Bool) : DyckStep :=
  if c = true then U else D

@[simp] theorem toStep_true : toStep true = U := rfl

@[simp] theorem toStep_false : toStep false = D := rfl

theorem toStep_injective : Function.Injective toStep := by
  intro c c' h
  cases c <;> cases c' <;> simp_all

/-- The list of steps of a sequence `p`, in the alphabet of Mathlib's Dyck words. -/
def toSteps {m : ℕ} (p : Fin m → Bool) : List DyckStep :=
  List.ofFn fun j => toStep (p j)

@[simp] theorem length_toSteps {m : ℕ} (p : Fin m → Bool) : (toSteps p).length = m :=
  List.length_ofFn

theorem toSteps_injective {m : ℕ} : Function.Injective (toSteps (m := m)) := fun _ _ h =>
  funext fun j => toStep_injective (congrFun (List.ofFn_injective h) j)

theorem toSteps_snoc {m : ℕ} (q : Fin m → Bool) (x : Bool) :
    toSteps (Fin.snoc q x : Fin (m + 1) → Bool) = toSteps q ++ [toStep x] := by
  unfold toSteps
  rw [List.ofFn_succ', List.concat_eq_append]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]

/-- Counting a step in a prefix of the list of steps is `countBefore`. -/
theorem count_take_toSteps {m : ℕ} (p : Fin m → Bool) (c : Bool) (i : ℕ) :
    ((toSteps p).take i).count (toStep c) = countBefore p c i := by
  induction m generalizing i with
  | zero => simp [toSteps, countBefore]
  | succ m ih =>
    rw [← Fin.snoc_init_self p, toSteps_snoc, countBefore_snoc, List.take_append,
      List.count_append, ih, length_toSteps]
    congr 1
    generalize p (Fin.last m) = x
    rcases Nat.lt_or_ge m i with h | h
    · obtain ⟨k, rfl⟩ : ∃ k, i = m + (k + 1) := ⟨i - m - 1, by omega⟩
      cases c <;> cases x <;> simp
    · simp [Nat.sub_eq_zero_of_le h, not_lt.mpr h]

theorem count_toSteps {m : ℕ} (p : Fin m → Bool) (c : Bool) :
    (toSteps p).count (toStep c) = countBefore p c m := by
  rw [← count_take_toSteps p c m, List.take_of_length_le (length_toSteps p).le]

/-- A sequence of `2 * n` steps is a Dyck path of semilength `n` exactly when its list of steps
satisfies the defining conditions of a Dyck word of semilength `n`. -/
theorem isDyckPath_iff_toSteps {n : ℕ} (p : Fin (2 * n) → Bool) :
    IsDyckPath n p ↔
      (toSteps p).count U = n ∧ (toSteps p).count D = n ∧
        ∀ i : ℕ, ((toSteps p).take i).count D ≤ ((toSteps p).take i).count U := by
  have hsum := countBefore_true_add_false p
  have hU : ∀ i : ℕ, ((toSteps p).take i).count U = countBefore p true i :=
    count_take_toSteps p true
  have hD : ∀ i : ℕ, ((toSteps p).take i).count D = countBefore p false i :=
    count_take_toSteps p false
  have hU' : (toSteps p).count U = countBefore p true (2 * n) := count_toSteps p true
  have hD' : (toSteps p).count D = countBefore p false (2 * n) := count_toSteps p false
  rw [isDyckPath_iff, hU', hD']
  simp only [hU, hD]
  constructor
  · rintro ⟨hb, he⟩
    refine ⟨by omega, by omega, fun i => ?_⟩
    rcases Nat.le_total i (2 * n) with hi | hi
    · exact hb i hi
    · rw [countBefore_of_le p _ hi, countBefore_of_le p _ hi]
      exact hb.le
  · rintro ⟨h1, h2, h3⟩
    exact ⟨fun i _ => h3 i, by omega⟩

/-- The Dyck word of a Dyck path. -/
def toDyckWord {n : ℕ} (p : {p : Fin (2 * n) → Bool // IsDyckPath n p}) :
    {w : DyckWord // w.semilength = n} :=
  ⟨⟨toSteps p.1, by
      have h := (isDyckPath_iff_toSteps p.1).mp p.2
      rw [h.1, h.2.1],
    ((isDyckPath_iff_toSteps p.1).mp p.2).2.2⟩,
    ((isDyckPath_iff_toSteps p.1).mp p.2).1⟩

@[simp] theorem toList_toDyckWord {n : ℕ} (p : {p : Fin (2 * n) → Bool // IsDyckPath n p}) :
    (toDyckWord p).1.toList = toSteps p.1 :=
  rfl

/-- Every Dyck word of semilength `n` is the Dyck word of exactly one Dyck path of semilength
`n`. -/
theorem toDyckWord_bijective (n : ℕ) : Function.Bijective (toDyckWord (n := n)) := by
  constructor
  · intro p p' h
    exact Subtype.ext (toSteps_injective (congrArg (fun w => w.1.toList) h))
  · rintro ⟨w, hw⟩
    have hlen : w.toList.length = 2 * n := by rw [← hw, DyckWord.two_mul_semilength_eq_length]
    let p : Fin (2 * n) → Bool := fun j => decide (w.toList[(j : ℕ)]'(by omega) = U)
    have hp : toSteps p = w.toList := by
      refine List.ext_getElem (by rw [length_toSteps, hlen]) fun j h1 h2 => ?_
      simp only [toSteps, List.getElem_ofFn, p, toStep, decide_eq_true_eq]
      rcases DyckStep.dichotomy w.toList[j] with h | h <;> simp [h]
    have hdyck : IsDyckPath n p := by
      rw [isDyckPath_iff_toSteps, hp]
      exact ⟨hw, by rw [← hw, DyckWord.semilength_eq_count_D], w.count_D_le_count_U⟩
    exact ⟨⟨p, hdyck⟩, Subtype.ext (DyckWord.ext hp)⟩

/-- The Dyck paths of semilength `n` correspond bijectively to Mathlib's Dyck words of semilength
`n`. -/
noncomputable def dyckPathEquivDyckWord (n : ℕ) :
    {p : Fin (2 * n) → Bool // IsDyckPath n p} ≃ {w : DyckWord // w.semilength = n} :=
  Equiv.ofBijective toDyckWord (toDyckWord_bijective n)

/-- There are `catalan n` Dyck paths of semilength `n`. -/
theorem card_isDyckPath (n : ℕ) :
    Fintype.card {p : Fin (2 * n) → Bool // IsDyckPath n p} = catalan n := by
  rw [Fintype.card_of_bijective (toDyckWord_bijective n),
    DyckWord.card_dyckWord_semilength_eq_catalan]

/-- The weight of every path with respect to the constant weight `1` is `1`. -/
theorem dyckWeight_one {n : ℕ} (p : Fin (2 * n) → Bool) : dyckWeight (fun _ => 1) p = 1 :=
  prod_const_one

/-- **The numbers `catalanInt n` are the Catalan numbers.** -/
theorem catalanInt_eq_catalan_proved (n : ℕ) : catalanInt n = (catalan n : ℤ) := by
  rw [catalanInt, weightedCatalan]
  simp only [dyckWeight_one, sum_const, card_univ, card_isDyckPath, nsmul_eq_mul, mul_one]

end GaoGuCatalan
