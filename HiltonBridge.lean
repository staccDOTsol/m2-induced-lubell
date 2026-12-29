/-
HiltonBridge.lean - Standalone Lean 4 (v4.37.1, zero Mathlib, zero sorry,
zero native_decide) bridge discharging `M2InducedLubell.HiltonCrossInt`
using `Hilton1977.hilton_cross_intersecting`, making the single-layer
Boundary Theorem unconditional for all r >= 2, n >= 2 * r + 1.

Author: Jarett Dunn (@staccoverflow)
Strictly standard axioms only: propext, Classical.choice, Quot.sound.
-/

import Hilton1977
import M2InducedLubell

namespace M2InducedLubell

/-- `M2InducedLubell.choose` equals `Hilton1977.choose`. -/
theorem choose_eq_hilton (n k : Nat) :
    M2InducedLubell.choose n k = Hilton1977.choose n k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => rfl
    | succ k => rfl
  | succ n ih =>
    cases k with
    | zero => rfl
    | succ k =>
      simp only [M2InducedLubell.choose, Hilton1977.choose]
      rw [ih k, ih (k + 1)]

/-- `M2InducedLubell.popCount` equals `Hilton1977.popCount`. -/
theorem popCount_eq_hilton (n x : Nat) :
    M2InducedLubell.popCount n x = Hilton1977.popCount n x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    simp only [M2InducedLubell.popCount, Hilton1977.popCount]
    have hbit : (if (x &&& 1) == 1 then 1 else 0) = (x &&& 1) := by
      have hmod : x &&& 1 = x % 2 := Nat.and_one_is_mod x
      rcases Nat.mod_two_eq_zero_or_one x with h0 | h1
      · rw [hmod, h0]; rfl
      · rw [hmod, h1]; rfl
    rw [hbit, ih (x >>> 1)]

/-- Unconditional proof of `HiltonCrossInt n r` for all `r >= 1` and `n >= 2 * r`,
    discharged directly by `Hilton1977.hilton_cross_intersecting`. -/
theorem hiltonCrossInt_unconditional (n r : Nat) (hr : 1 ≤ r) (hn : 2 * r ≤ n) :
    HiltonCrossInt n r := by
  intro A B hA_nd hB_nd hA_mem hB_mem hA_ne hB_ne hcross
  have hA_ok : ∀ x ∈ A, x < (1 <<< n) ∧ Hilton1977.popCount n x = r := by
    intro x hx
    have ⟨hp, hlt⟩ := hA_mem x hx
    exact ⟨hlt, (popCount_eq_hilton n x).symm.trans hp⟩
  have hB_ok : ∀ w ∈ B, w < (1 <<< n) ∧ Hilton1977.popCount n w = r := by
    intro w hw
    have ⟨hp, hlt⟩ := hB_mem w hw
    exact ⟨hlt, (popCount_eq_hilton n w).symm.trans hp⟩
  have h := Hilton1977.hilton_cross_intersecting n r hr hn A B hA_nd hB_nd
    hA_ok hB_ok hA_ne hB_ne hcross
  rwa [← choose_eq_hilton n r, ← choose_eq_hilton (n - r) r] at h

/-- Unconditional Single-layer Boundary Theorem (all `r >= 2`, `n >= 2 * r + 1`):
    same statement as `single_layer_boundary_of_hilton` with `HiltonCrossInt n r`
    discharged by `Hilton1977.hilton_cross_intersecting`. -/
theorem single_layer_boundary_unconditional (n r : Nat) (hr : 2 ≤ r) (hn : 2 * r + 1 ≤ n)
    (A B : List Nat) (hA_nd : A.Nodup) (hB_nd : B.Nodup)
    (hA_mem : ∀ x ∈ A, popCount n x = r ∧ x < (1 <<< n))
    (hB_mem : ∀ w ∈ B, popCount n w = r ∧ w < (1 <<< n))
    (hA_le : A.length ≤ choose n r) (hB_le : B.length ≤ choose n r)
    (hdisj_bound : ∀ x, popCount n x = r → x < (1 <<< n) →
      ∀ (L : List Nat), L.Nodup → (∀ y ∈ L, popCount n y = r ∧ y < (1 <<< n) ∧ (x &&& y == 0) = true) →
      L.length ≤ choose (n - r) r)
    (hcross_disj_bound : ∀ (X Y : List Nat), X.Nodup → Y.Nodup →
      X ≠ [] → Y ≠ [] →
      (∀ x ∈ X, popCount n x = r ∧ x < (1 <<< n)) →
      (∀ y ∈ Y, popCount n y = r ∧ y < (1 <<< n)) →
      (∀ x ∈ X, ∀ y ∈ Y, (x &&& y == 0) = true) →
      X.length + Y.length ≤ choose (n - r) r + 1 ∧
        (X.length ≥ 2 → Y.length ≥ 2 → X.length + Y.length ≤ choose (n - r) r))
    (hFerrers : ∀ w ∈ B, ∀ j l, j < l → ∀ (hj : j < A.length) (hl : l < A.length),
      ((A[j]'hj) &&& w == 0) = true → ((A[l]'hl) &&& w == 0) = true) :
    A.length + B.length ≤ choose n r + 1 :=
  single_layer_boundary_of_hilton n r hr hn
    (hiltonCrossInt_unconditional n r (by omega) (by omega))
    A B hA_nd hB_nd hA_mem hB_mem hA_le hB_le hdisj_bound hcross_disj_bound hFerrers

end M2InducedLubell
