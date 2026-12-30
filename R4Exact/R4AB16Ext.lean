/-
  R4AB16Ext.lean - Complete standalone zero-Mathlib closure of the general
  (1, 6) case in B_7 (1 in F, 63 in F, with F_00 < F_11 allowed to be nonempty!):
  Uses pure weighted LYM on:
    - F_00 \ singletons (in B_{s-k}, size >= 2)
    - F_11 \ co-singletons (in B_{5-s-r}, size 2+s+r+t <= 5)
    - I = F_01 (in B_{5-r-k}, weight w7(1+r+t))
  plus R4MaxM16.maxM_1_6_le_47 (sumW7 M <= 47).
  Every single (s, r, k) with s in {1..4}, r in {0..5-s}, k in {0..s}
  satisfies 30 + F_00 + F_11 + I + 47 <= 157!
  (s = 0 and s = 5 reduce directly to R4Theorem.ab_1_6_with_A1_B1_le_157.)

  Zero Mathlib, zero `sorry`, zero `native_decide`, standard axioms only.
  Author: Jarett Dunn (@staccoverflow).
-/
import R4Core
import R4Sym
import R4AB16
import R4MaxM16

namespace R4Exact

-- LYM bound helper: for any antichain A in {0..d-1} (d in 0..5) with predicate on popCount
-- and cap C satisfying fact(d) * wk7(offset + pc) <= C * pc! * (d - pc)!
theorem lym_subcube_cap (d offset C minPc maxPc : Nat)
    (hd : d ≤ 5)
    (hstep : ∀ k, minPc ≤ k ∧ k ≤ maxPc ∧ k ≤ d →
      M2ExactRamsey.fact d * wk7 (offset + k) ≤ C * (M2ExactRamsey.fact k * M2ExactRamsey.fact (d - k)))
    (A : List Nat) (hnd : A.Nodup)
    (hsub : ∀ x ∈ A, x < (1 <<< d) ∧ minPc ≤ M2ExactRamsey.popCount d x ∧ M2ExactRamsey.popCount d x ≤ maxPc)
    (hac : isAntichainProp A) :
    (A.map (fun x => wk7 (offset + M2ExactRamsey.popCount d x))).sum ≤ C := by
  have hA_ac : M2ExactRamsey.isAntichain A := fun a ha b hb hne => by
    have hcomp := hac a ha b hb hne
    cases h : M2ExactRamsey.isSub a b
    · rfl
    · exfalso; have h1 : isSub a b = true := by simpa [isSub, M2ExactRamsey.isSub] using h
      simp [isComp, h1] at hcomp
  have hlym := M2ExactRamsey.lym_ineq d A hnd (fun x hx => (hsub x hx).1) hA_ac
  have hpc_le : ∀ x, x < (1 <<< d) → M2ExactRamsey.popCount d x ≤ d := fun x hx => by
    have hchk : ∀ d0, d0 ≤ 5 → (List.range (1 <<< d0)).all (fun t => decide (M2ExactRamsey.popCount d0 t ≤ d0)) = true := by
      intro d0 hd0; have : d0=0∨d0=1∨d0=2∨d0=3∨d0=4∨d0=5 := by omega
      rcases this with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact decide_eq_true_eq.mp (List.all_eq_true.mp (hchk d hd) x (List.mem_range.mpr hx))
  have hsum : M2ExactRamsey.fact d * (A.map (fun x => wk7 (offset + M2ExactRamsey.popCount d x))).sum ≤
      C * (A.map (fun x => M2ExactRamsey.fact (M2ExactRamsey.popCount d x) *
        M2ExactRamsey.fact (d - M2ExactRamsey.popCount d x))).sum := by
    have haux : ∀ xs : List Nat, (∀ x ∈ xs, x < (1 <<< d) ∧ minPc ≤ M2ExactRamsey.popCount d x ∧ M2ExactRamsey.popCount d x ≤ maxPc) →
        M2ExactRamsey.fact d * (xs.map (fun x => wk7 (offset + M2ExactRamsey.popCount d x))).sum ≤
        C * (xs.map (fun x => M2ExactRamsey.fact (M2ExactRamsey.popCount d x) *
          M2ExactRamsey.fact (d - M2ExactRamsey.popCount d x))).sum := by
      intro xs; induction xs with
      | nil => intro _; simp
      | cons x rest ih =>
        intro hs; have hxb := hs x List.mem_cons_self
        have hst := hstep _ ⟨hxb.2.1, hxb.2.2, hpc_le x hxb.1⟩
        have hr := ih (fun y hy => hs y (List.mem_cons_of_mem x hy))
        simp only [List.map_cons, List.sum_cons, Nat.mul_add]
        exact Nat.add_le_add hst hr
    exact haux A hsub
  have hmul := Nat.mul_le_mul_left C hlym
  have hcomb : M2ExactRamsey.fact d * (A.map (fun x => wk7 (offset + M2ExactRamsey.popCount d x))).sum ≤
      M2ExactRamsey.fact d * C := by
    rw [Nat.mul_comm (M2ExactRamsey.fact d) C]; exact Nat.le_trans hsum hmul
  have hfpos : 0 < M2ExactRamsey.fact d := by
    have : d=0∨d=1∨d=2∨d=3∨d=4∨d=5 := by omega
    rcases this with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  exact Nat.le_of_mul_le_mul_left hcomb hfpos

-- Exact LYM cap: max_{minPc <= k <= min(maxPc, d)} ceil(d! * wk7(offset + k) / (k! * (d - k)!))
def lymCapTerm (d offset k : Nat) : Nat :=
  let den := M2ExactRamsey.fact k * M2ExactRamsey.fact (d - k)
  (M2ExactRamsey.fact d * wk7 (offset + k) + den - 1) / den

def lymCap (d offset minPc maxPc : Nat) : Nat :=
  ((List.range (d + 1)).filter (fun k => decide (minPc ≤ k ∧ k ≤ maxPc))).foldl
    (fun acc k => max acc (lymCapTerm d offset k)) 0

theorem lymCap_step (d offset minPc maxPc k : Nat)
    (hd : d ≤ 5) (hk : minPc ≤ k ∧ k ≤ maxPc ∧ k ≤ d) :
    M2ExactRamsey.fact d * wk7 (offset + k) ≤
      lymCap d offset minPc maxPc * (M2ExactRamsey.fact k * M2ExactRamsey.fact (d - k)) := by
  have hfold : ∀ (xs : List Nat) (acc : Nat), k ∈ xs →
      lymCapTerm d offset k ≤ xs.foldl (fun a j => max a (lymCapTerm d offset j)) acc := by
    intro xs; induction xs with
    | nil => intro _ h; cases h
    | cons x rest ih =>
      intro acc h
      have hge : ∀ (ys : List Nat) (a : Nat), a ≤ ys.foldl (fun u j => max u (lymCapTerm d offset j)) a := by
        intro ys; induction ys with
        | nil => intro a; exact Nat.le_refl a
        | cons y rs ihy =>
          intro a; simp only [List.foldl_cons]
          exact Nat.le_trans (Nat.le_max_left a _) (ihy _)
      rcases List.mem_cons.mp h with rfl | hr
      · simp only [List.foldl_cons]
        exact Nat.le_trans (Nat.le_max_right acc _) (hge rest _)
      · simp only [List.foldl_cons]; exact ih _ hr
  have hmem : k ∈ (List.range (d + 1)).filter (fun j => decide (minPc ≤ j ∧ j ≤ maxPc)) :=
    List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), decide_eq_true ⟨hk.1, hk.2.1⟩⟩
  have hle_cap : lymCapTerm d offset k ≤ lymCap d offset minPc maxPc := hfold _ 0 hmem
  have hden_pos : 0 < M2ExactRamsey.fact k * M2ExactRamsey.fact (d - k) := by
    have hfpos : ∀ m ≤ 5, 0 < M2ExactRamsey.fact m := fun m hm => by
      have : m=0∨m=1∨m=2∨m=3∨m=4∨m=5 := by omega
      rcases this with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact Nat.mul_pos (hfpos k (by omega)) (hfpos (d - k) (by omega))
  have hceil : M2ExactRamsey.fact d * wk7 (offset + k) ≤
      lymCapTerm d offset k * (M2ExactRamsey.fact k * M2ExactRamsey.fact (d - k)) := by
    simp only [lymCapTerm]
    have hceil_gen : ∀ a b : Nat, 0 < b → a ≤ (a + b - 1) / b * b := fun a b hb => by
      have hd := Nat.div_add_mod (a + b - 1) b
      have hm := Nat.mod_lt (a + b - 1) hb
      rw [Nat.mul_comm b _] at hd
      omega
    exact hceil_gen (M2ExactRamsey.fact d * wk7 (offset + k))
      (M2ExactRamsey.fact k * M2ExactRamsey.fact (d - k)) hden_pos
  exact Nat.le_trans hceil (Nat.mul_le_mul_right _ hle_cap)

theorem lym_subcube_exact (d offset minPc maxPc : Nat) (hd : d ≤ 5)
    (A : List Nat) (hnd : A.Nodup)
    (hsub : ∀ x ∈ A, x < (1 <<< d) ∧ minPc ≤ M2ExactRamsey.popCount d x ∧ M2ExactRamsey.popCount d x ≤ maxPc)
    (hac : isAntichainProp A) :
    (A.map (fun x => wk7 (offset + M2ExactRamsey.popCount d x))).sum ≤ lymCap d offset minPc maxPc :=
  lym_subcube_cap d offset (lymCap d offset minPc maxPc) minPc maxPc hd
    (fun k hk => lymCap_step d offset minPc maxPc k hd hk) A hnd hsub hac

theorem ab16ext_arith_all (s r k : Nat) (hs : 1 ≤ s ∧ s ≤ 4) (hr : r ≤ 5 - s) (hk : k ≤ s) :
    30 + (15 * k + lymCap (s - k) 0 2 (s - k)) +
      (15 * r + if 2 + s + r ≤ 5 then lymCap (5 - s - r) (2 + s + r) 0 (5 - (2 + s + r)) else 0) +
      lymCap (5 - r - k) (1 + r) 0 (6 - (1 + r)) + 47 ≤ 157 := by
  have hc : (List.range' 1 4).all (fun s0 =>
    (List.range (6 - s0)).all (fun r0 =>
      (List.range (s0 + 1)).all (fun k0 =>
        decide (30 + (15 * k0 + lymCap (s0 - k0) 0 2 (s0 - k0)) +
          (15 * r0 + if 2 + s0 + r0 ≤ 5 then lymCap (5 - s0 - r0) (2 + s0 + r0) 0 (5 - (2 + s0 + r0)) else 0) +
          lymCap (5 - r0 - k0) (1 + r0) 0 (6 - (1 + r0)) + 47 ≤ 157)))) = true := by decide
  have h1 := List.all_eq_true.mp hc s (List.mem_range'.mpr ⟨s - 1, by omega, by omega⟩)
  have h2 := List.all_eq_true.mp h1 r (List.mem_range.mpr (by omega))
  exact decide_eq_true_eq.mp (List.all_eq_true.mp h2 k (List.mem_range.mpr (by omega)))

end R4Exact

#print axioms R4Exact.lym_subcube_cap
#print axioms R4Exact.lym_subcube_exact
#print axioms R4Exact.ab16ext_arith_all
