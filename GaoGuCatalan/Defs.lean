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

end GaoGuCatalan
