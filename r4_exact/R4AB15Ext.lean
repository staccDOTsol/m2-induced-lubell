/-
  R4AB15Ext.lean - Complete standalone zero-Mathlib closure of the remaining
  (1, 5) subcase in B_7 when 1 in N, 31 not in T, and T is NOT contained in
  [63, 95] (so 63 in T or 95 in T, and after swapping bits 5/6 WLOG 63 in T).

  Zero Mathlib, zero `sorry`, zero `native_decide`, standard axioms only.
  Author: Jarett Dunn (@staccoverflow).
-/
import R4Core
import R4Sym
import R4AB16
import R4AB16Ext
import R4MaxM16

namespace R4Exact

private theorem list_len_le_of_nodup_subset (l1 l2 : List Nat) (hnd : l1.Nodup)
    (hsub : ∀ x ∈ l1, x ∈ l2) : l1.length ≤ l2.length := by
  induction l1 generalizing l2 with
  | nil => simp
  | cons a rs ih =>
    have ⟨han, hrn⟩ := List.nodup_cons.mp hnd
    have ha := hsub a List.mem_cons_self
    have hrest : ∀ x ∈ rs, x ∈ l2.erase a := fun x hx =>
      (List.mem_erase_of_ne (fun (e : x = a) => han (e ▸ hx))).mpr (hsub x (List.mem_cons_of_mem a hx))
    have hle := ih (l2.erase a) hrn hrest
    have her := List.length_erase_of_mem ha
    have hpos := List.length_pos_of_mem ha
    simp only [List.length_cons]; omega

private theorem popCount7_eq_filter_len (x : Nat) (hx : x < 128) :
    popCount7 x = ((List.range 7).filter (fun i => x.testBit i)).length := by
  have hc : (List.range 128).all (fun t => popCount7 t == ((List.range 7).filter (fun i => t.testBit i)).length) = true := by decide
  exact beq_iff_eq.mp (List.all_eq_true.mp hc x (List.mem_range.mpr hx))

private theorem popCount7_bounds {x : Nat} (h1 : 1 ≤ x) (h2 : x ≤ 126) :
    1 ≤ popCount7 x ∧ popCount7 x ≤ 6 := by
  have hc : (List.range' 1 126).all (fun t => decide (1 ≤ popCount7 t ∧ popCount7 t ≤ 6)) = true := by decide
  exact decide_eq_true_eq.mp (List.all_eq_true.mp hc x (List.mem_range'.mpr ⟨x - 1, by omega, by omega⟩))

private theorem popCount7_lt_of_isLt {a b : Nat} (ha : a ≤ 126) (hb : b ≤ 126)
    (hlt : isLt a b = true) : popCount7 a < popCount7 b := by
  have hsub := (Bool.and_eq_true _ _ |>.mp hlt).2
  have hne := bne_iff_ne.mp (Bool.and_eq_true _ _ |>.mp hlt).1
  have hpa := popCount7_eq_filter_len a (by omega)
  have hpb := popCount7_eq_filter_len b (by omega)
  rw [hpa, hpb]
  have hsub_f : ∀ i ∈ (List.range 7).filter (fun i => a.testBit i),
      i ∈ (List.range 7).filter (fun i => b.testBit i) := fun i hi => by
    have ⟨hri, hai⟩ := List.mem_filter.mp hi
    have he := congrArg (fun z => z.testBit i) ((isSub_iff_and a b).mp hsub)
    rw [Nat.testBit_and, hai, Bool.true_and] at he
    exact List.mem_filter.mpr ⟨hri, he⟩
  have hex : ∃ k < 7, a.testBit k = false ∧ b.testBit k = true := by
    cases hc : (List.range 7).any (fun k => !a.testBit k && b.testBit k)
    · exfalso; apply hne; apply Nat.eq_of_testBit_eq; intro k
      by_cases hk7 : k < 7
      · have hf := List.any_eq_false.mp hc k (List.mem_range.mpr hk7)
        have he := congrArg (fun z => z.testBit k) ((isSub_iff_and a b).mp hsub)
        rw [Nat.testBit_and] at he
        cases hak : a.testBit k <;> cases hbk : b.testBit k <;> simp_all
      · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show a < 2 ^ 7 by omega) (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 7 ≤ k))),
            Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show b < 2 ^ 7 by omega) (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 7 ≤ k)))]
    · obtain ⟨k, hkr, hkf⟩ := List.any_eq_true.mp hc
      have ⟨h1, h2⟩ := Bool.and_eq_true _ _ |>.mp hkf
      exact ⟨k, List.mem_range.mp hkr, by simpa using h1, h2⟩
  obtain ⟨k, hk7, hak, hbk⟩ := hex
  have hkm : k ∈ (List.range 7).filter (fun i => b.testBit i) :=
    List.mem_filter.mpr ⟨List.mem_range.mpr hk7, hbk⟩
  have hsub_e : ∀ i ∈ (List.range 7).filter (fun i => a.testBit i),
      i ∈ ((List.range 7).filter (fun i => b.testBit i)).erase k := fun i hi =>
    (List.mem_erase_of_ne (fun (e : i = k) => by
      have hai : a.testBit i = true := (List.mem_filter.mp hi).2
      rw [e, hak] at hai; cases hai)).mpr (hsub_f i hi)
  have hle := list_len_le_of_nodup_subset _ _ ((List.nodup_range (n := 7)).filter _) hsub_e
  have her := List.length_erase_of_mem hkm
  have hpos := List.length_pos_of_mem hkm
  omega

-- ============================================================
-- 1. Bit-projection helper for subcubes of B_7 (up to d = 6)
-- ============================================================

def projBitsList (bits : List Nat) (x : Nat) : Nat :=
  match bits with
  | [] => 0
  | b :: bs => (if x.testBit b then 1 else 0) ||| (projBitsList bs x <<< 1)

private theorem testBit_projBitsList_aux (bits : List Nat) (x j : Nat) :
    (projBitsList bits x).testBit j =
      match bits[j]? with
      | some b => x.testBit b
      | none => false := by
  induction bits generalizing j with
  | nil => simp [projBitsList]
  | cons b bs ih =>
    cases j with
    | zero =>
      simp only [projBitsList, Nat.testBit_or, Nat.testBit_shiftLeft,
        Nat.zero_sub, List.getElem?_cons_zero]
      have hge0 : decide (0 ≥ 1) = false := by decide
      rw [hge0, Bool.false_and, Bool.or_false]
      cases x.testBit b <;> rfl
    | succ k =>
      simp only [projBitsList, Nat.testBit_or, Nat.testBit_shiftLeft,
        List.getElem?_cons_succ]
      have h0 : (if x.testBit b then (1 : Nat) else 0).testBit (k + 1) = false := by
        cases x.testBit b
        · simp
        · exact Nat.testBit_lt_two_pow (by
            have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
            have h2 : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ 2 k
            change 1 < 2 ^ (k + 1); omega)
      rw [h0, Bool.false_or]
      have hge : decide (k + 1 ≥ 1) = true := decide_eq_true (by omega)
      rw [hge, Bool.true_and, Nat.add_sub_cancel]
      exact ih k

private theorem projBitsList_lt (bits : List Nat) (x : Nat) :
    projBitsList bits x < (1 <<< bits.length) := by
  induction bits with
  | nil => simp [projBitsList]
  | cons b bs ih =>
    simp only [projBitsList, List.length_cons]
    have hpow : 1 <<< (bs.length + 1) = 2 * (1 <<< bs.length) := by
      simp [Nat.shiftLeft_eq, Nat.pow_succ]; omega
    rw [hpow]
    have hbit : (if x.testBit b then (1 : Nat) else 0) ≤ 1 := by
      cases x.testBit b <;> decide
    have hor : (if x.testBit b then 1 else 0) ||| (projBitsList bs x <<< 1) =
        (if x.testBit b then 1 else 0) + 2 * projBitsList bs x := by
      apply Nat.eq_of_testBit_eq; intro j
      cases j with
      | zero =>
        simp only [Nat.testBit_or, Nat.testBit_shiftLeft, Nat.zero_sub]
        have hge0 : decide (0 ≥ 1) = false := by decide
        rw [hge0, Bool.false_and, Bool.or_false]
        cases x.testBit b <;> simp [Nat.testBit_zero]
      | succ k =>
        simp only [Nat.testBit_or, Nat.testBit_shiftLeft]
        have h0 : (if x.testBit b then (1 : Nat) else 0).testBit (k + 1) = false := by
          cases x.testBit b
          · simp
          · exact Nat.testBit_lt_two_pow (by
              have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
              have h2 : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ 2 k
              change 1 < 2 ^ (k + 1); omega)
        rw [h0, Bool.false_or]
        have hge : decide (k + 1 ≥ 1) = true := decide_eq_true (by omega)
        rw [hge, Bool.true_and, Nat.add_sub_cancel]
        cases hx : x.testBit b
        · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add, Nat.testBit_eq_decide_div_mod_eq]
          have : 2 * projBitsList bs x / 2 ^ (k + 1) = projBitsList bs x / 2 ^ k := by
            rw [Nat.pow_succ, Nat.mul_comm (2 ^ k) 2, Nat.mul_div_mul_left _ _ (by decide)]
          rw [this]
        · simp only [↓reduceIte, Nat.testBit_eq_decide_div_mod_eq]
          have : (1 + 2 * projBitsList bs x) / 2 ^ (k + 1) = projBitsList bs x / 2 ^ k := by
            rw [Nat.pow_succ, Nat.mul_comm (2 ^ k) 2, ← Nat.div_div_eq_div_mul]
            have : (1 + 2 * projBitsList bs x) / 2 = projBitsList bs x := by omega
            rw [this]
          rw [this]
    rw [hor]
    have hlt := ih
    simp only [Nat.shiftLeft_eq, Nat.one_mul] at hlt
    omega

private theorem projBitsList_isSub (bits : List Nat) (x y : Nat)
    (hfix : ∀ k < 7, k ∉ bits → x.testBit k = y.testBit k)
    (hx : x < 128) (hy : y < 128) :
    isSub (projBitsList bits x) (projBitsList bits y) = isSub x y := by
  have h1 : isSub (projBitsList bits x) (projBitsList bits y) = true ↔
      ∀ j, (projBitsList bits x).testBit j = true → (projBitsList bits y).testBit j = true := by
    rw [isSub_iff_and]
    constructor
    · intro he j hj; have := congrArg (fun z => z.testBit j) he
      rw [Nat.testBit_and] at this; rw [hj, Bool.true_and] at this; exact this
    · intro hall; apply Nat.eq_of_testBit_eq; intro j; rw [Nat.testBit_and]
      cases hxj : (projBitsList bits x).testBit j
      · simp
      · simp [hall j hxj]
  have h2 : isSub x y = true ↔ ∀ k, x.testBit k = true → y.testBit k = true := by
    rw [isSub_iff_and]
    constructor
    · intro he k hk; have := congrArg (fun z => z.testBit k) he
      rw [Nat.testBit_and] at this; rw [hk, Bool.true_and] at this; exact this
    · intro hall; apply Nat.eq_of_testBit_eq; intro k; rw [Nat.testBit_and]
      cases hxk : x.testBit k
      · simp
      · simp [hall k hxk]
  apply Bool.eq_iff_iff.mpr
  rw [h1, h2]
  constructor
  · intro hall k hxk
    by_cases hmem : k ∈ bits
    · obtain ⟨j, hj, hbj⟩ := List.getElem_of_mem hmem
      have hpx : (projBitsList bits x).testBit j = true := by
        rw [testBit_projBitsList_aux, List.getElem?_eq_getElem hj, hbj]; exact hxk
      have hpy := hall j hpx
      rwa [testBit_projBitsList_aux, List.getElem?_eq_getElem hj, hbj] at hpy
    · by_cases hk7 : k < 7
      · rw [← hfix k hk7 hmem]; exact hxk
      · exfalso
        have hlt : x < 2 ^ k := Nat.lt_of_lt_of_le (show x < 2 ^ 7 by omega)
          (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 7 ≤ k))
        have hxf : x.testBit k = false := Nat.testBit_lt_two_pow hlt
        rw [hxf] at hxk; cases hxk
  · intro hall j hpx
    rw [testBit_projBitsList_aux] at hpx ⊢
    cases hget : bits[j]? with
    | none => rw [hget] at hpx; cases hpx
    | some b => rw [hget] at hpx; exact hall b hpx

private theorem projBitsList_inj (bits : List Nat) (x y : Nat)
    (hfix : ∀ k < 7, k ∉ bits → x.testBit k = y.testBit k)
    (hx : x < 128) (hy : y < 128)
    (heq : projBitsList bits x = projBitsList bits y) : x = y := by
  have hs1 := projBitsList_isSub bits x y hfix hx hy
  have hs2 := projBitsList_isSub bits y x (fun k h1 h2 => (hfix k h1 h2).symm) hy hx
  rw [heq, isSub_refl] at hs1 hs2
  exact isSub_antisymm hs1.symm hs2.symm

private theorem popCount7_eq_offset_add_proj (bits : List Nat) (offset x : Nat)
    (hnd : bits.Nodup)
    (hb : ∀ b ∈ bits, b < 7)
    (hx : x < 128)
    (hoff : ((List.range 7).filter (fun k => k ∉ bits && x.testBit k)).length = offset) :
    popCount7 x = offset + M2ExactRamsey.popCount bits.length (projBitsList bits x) := by
  have hpc_eq : ∀ d z, M2ExactRamsey.popCount d z = ((List.range d).filter (fun j => z.testBit j)).length := by
    intro d; induction d with
    | zero => intro z; rfl
    | succ k ih =>
      intro z
      rw [M2ExactRamsey.popCount, ih (z >>> 1)]
      have hmap : List.range (k + 1) = 0 :: (List.range k).map Nat.succ := List.range_succ_eq_map
      rw [hmap, List.filter_cons, List.filter_map]
      have hf : ((List.range k).filter ((fun j => z.testBit j) ∘ Nat.succ)).length =
          ((List.range k).filter (fun j => (z >>> 1).testBit j)).length := by
        congr 1; apply List.filter_congr; intro j _
        simp [Function.comp, Nat.testBit_shiftRight, Nat.add_comm]
      have hmod : z &&& 1 = if z.testBit 0 then 1 else 0 := by
        rw [Nat.testBit_zero, Nat.and_one_is_mod]
        by_cases h : z % 2 = 1 <;> simp [h] <;> omega
      rw [hmod]
      cases hz : z.testBit 0 <;> simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons, List.length_map, hf] <;> omega
  rw [hpc_eq, popCount7_eq_filter_len x hx]
  have hproj_len : ((List.range bits.length).filter (fun j => (projBitsList bits x).testBit j)).length =
      (bits.filter (fun b => x.testBit b)).length := by
    have haux : ∀ (bs : List Nat),
        ((List.range bs.length).filter (fun j => (projBitsList bs x).testBit j)).length =
        (bs.filter (fun b => x.testBit b)).length := by
      intro bs; induction bs with
      | nil => simp
      | cons b rest ih =>
        have hmap : List.range (rest.length + 1) = 0 :: (List.range rest.length).map Nat.succ :=
          List.range_succ_eq_map
        simp only [List.length_cons, hmap, List.filter_cons, testBit_projBitsList_aux,
          List.getElem?_cons_zero, List.filter_map]
        have hf : ((List.range rest.length).filter
            ((fun j => match (b :: rest)[j]? with | some c => x.testBit c | none => false) ∘ Nat.succ)).length =
            ((List.range rest.length).filter (fun j => (projBitsList rest x).testBit j)).length := by
          congr 1; apply List.filter_congr; intro j _
          simp only [Function.comp, List.getElem?_cons_succ, testBit_projBitsList_aux]
        cases hx : x.testBit b <;> simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons, List.length_map, hf, ih]
    exact haux bits
  rw [hproj_len, ← hoff]
  have hsplit : ∀ (xs : List Nat),
      (xs.filter (fun k => x.testBit k)).length =
      (xs.filter (fun k => k ∉ bits && x.testBit k)).length +
      (xs.filter (fun k => decide (k ∈ bits) && x.testBit k)).length := by
    intro xs; induction xs with
    | nil => simp
    | cons a rs ih =>
      simp only [List.filter_cons]
      by_cases hm : a ∈ bits
      · have h1 : decide (a ∉ bits) = false := by simp [hm]
        have h2 : decide (a ∈ bits) = true := by simp [hm]
        cases ha : x.testBit a <;> simp [hm, h1, h2, ih] <;> omega
      · have h1 : decide (a ∉ bits) = true := by simp [hm]
        have h2 : decide (a ∈ bits) = false := by simp [hm]
        cases ha : x.testBit a <;> simp [hm, h1, h2, ih] <;> omega
  rw [hsplit (List.range 7)]
  congr 1
  have hsub1 : ∀ k ∈ (List.range 7).filter (fun k => decide (k ∈ bits) && x.testBit k),
      k ∈ bits.filter (fun b => x.testBit b) := fun k hk => by
    have ⟨_, h2⟩ := List.mem_filter.mp hk
    have ⟨hbm, hx⟩ := Bool.and_eq_true _ _ |>.mp h2
    exact List.mem_filter.mpr ⟨decide_eq_true_eq.mp hbm, hx⟩
  have hsub2 : ∀ k ∈ bits.filter (fun b => x.testBit b),
      k ∈ (List.range 7).filter (fun k => decide (k ∈ bits) && x.testBit k) := fun k hk => by
    have ⟨hbm, hx⟩ := List.mem_filter.mp hk
    exact List.mem_filter.mpr ⟨List.mem_range.mpr (hb k hbm), by simp [hbm, hx]⟩
  exact Nat.le_antisymm
    (list_len_le_of_nodup_subset _ _ ((List.nodup_range (n := 7)).filter _) hsub1)
    (list_len_le_of_nodup_subset _ _ (hnd.filter _) hsub2)

-- LYM bound for d = 6 (same as lym_subcube_cap for d <= 5)
theorem lym_subcube_cap_le6 (d offset C minPc maxPc : Nat)
    (hd : d ≤ 6)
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
    have hchk : ∀ d0, d0 ≤ 6 → (List.range (1 <<< d0)).all (fun t => decide (M2ExactRamsey.popCount d0 t ≤ d0)) = true := by
      intro d0 hd0; have : d0=0∨d0=1∨d0=2∨d0=3∨d0=4∨d0=5∨d0=6 := by omega
      rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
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
  have hfpos : 0 < M2ExactRamsey.fact d := by
    have : d=0∨d=1∨d=2∨d=3∨d=4∨d=5∨d=6 := by omega
    rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  exact Nat.le_of_mul_le_mul_left (Nat.le_trans hsum (by rw [Nat.mul_comm (M2ExactRamsey.fact d) C]; exact Nat.mul_le_mul_left C hlym)) hfpos

-- Helper: sumW7 of an antichain A in B_7 with fixed bit-6 = 1, plus `t` fixed bits in {0..5},
-- and popCount7 <= maxPc, bounded by C via lym_subcube_cap_le6!
theorem subcube_sumW7_le (bits : List Nat) (offset C minPc maxPc : Nat)
    (hnd_b : bits.Nodup) (hb_lt : ∀ b ∈ bits, b < 7) (hlen : bits.length ≤ 6)
    (hstep : ∀ k, minPc ≤ k ∧ k ≤ maxPc ∧ k ≤ bits.length →
      M2ExactRamsey.fact bits.length * wk7 (offset + k) ≤
        C * (M2ExactRamsey.fact k * M2ExactRamsey.fact (bits.length - k)))
    (A : List Nat) (hnd : A.Nodup)
    (hsub : ∀ x ∈ A, x < 128 ∧
      ((List.range 7).filter (fun k => k ∉ bits && x.testBit k)).length = offset ∧
      minPc + offset ≤ popCount7 x ∧ popCount7 x ≤ maxPc + offset)
    (hfix : ∀ x ∈ A, ∀ y ∈ A, ∀ k < 7, k ∉ bits → x.testBit k = y.testBit k)
    (hac : isAntichainProp A) :
    sumW7 A ≤ C := by
  let P := A.map (projBitsList bits)
  have hP_nd : P.Nodup := map_nodup_of_inj hnd (fun u hu v hv he =>
    projBitsList_inj bits u v (hfix u hu v hv) (hsub u hu).1 (hsub v hv).1 he)
  have hP_ac : isAntichainProp P := fun a ha b hb hab => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ha
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hb
    have huv : u ≠ v := fun e => hab (by rw [e])
    have h1 := projBitsList_isSub bits u v (hfix u hu v hv) (hsub u hu).1 (hsub v hv).1
    have h2 := projBitsList_isSub bits v u (hfix v hv u hu) (hsub v hv).1 (hsub u hu).1
    simp only [isComp, h1, h2]
    exact hac u hu v hv huv
  have hP_sub : ∀ z ∈ P, z < (1 <<< bits.length) ∧
      minPc ≤ M2ExactRamsey.popCount bits.length z ∧
      M2ExactRamsey.popCount bits.length z ≤ maxPc := fun z hz => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hz
    have hpc := popCount7_eq_offset_add_proj bits offset u hnd_b hb_lt (hsub u hu).1 (hsub u hu).2.1
    have hbd := (hsub u hu).2.2
    exact ⟨projBitsList_lt bits u, by omega, by omega⟩
  have hsum_eq : sumW7 A = (P.map (fun z => wk7 (offset + M2ExactRamsey.popCount bits.length z))).sum := by
    have haux : ∀ xs : List Nat, (∀ x ∈ xs, x < 128 ∧ ((List.range 7).filter (fun k => k ∉ bits && x.testBit k)).length = offset) →
        sumW7 xs = ((xs.map (projBitsList bits)).map (fun z => wk7 (offset + M2ExactRamsey.popCount bits.length z))).sum := by
      intro xs; induction xs with
      | nil => intro _; simp [sumW7]
      | cons x rs ih =>
        intro hs
        have hpc := popCount7_eq_offset_add_proj bits offset x hnd_b hb_lt (hs x List.mem_cons_self).1 (hs x List.mem_cons_self).2
        simp only [sumW7, List.map_cons, List.sum_cons]
        rw [← hpc, ih (fun y hy => hs y (List.mem_cons_of_mem x hy))]
        rfl
    exact haux A (fun u hu => ⟨(hsub u hu).1, (hsub u hu).2.1⟩)
  rw [hsum_eq]
  exact lym_subcube_cap_le6 bits.length offset C minPc maxPc hlen hstep P hP_nd hP_sub hP_ac

-- ============================================================
-- 2. Universal B_6 theorem: ti_no126_by_t6 & ti_no126_le_90
-- ============================================================

def t6Pool : List Nat := [125, 123, 119, 111, 95]

private theorem sumW7_filter_split (A : List Nat) (p : Nat → Bool) :
    sumW7 A = sumW7 (A.filter p) + sumW7 (A.filter (fun x => !p x)) := by
  induction A with
  | nil => simp [sumW7]
  | cons a rs ih =>
    simp only [sumW7, List.filter_cons]
    cases hp : p a <;> simp [hp, sumW7] <;> omega

private def orAll : List Nat → Nat
  | [] => 0
  | x :: xs => x ||| orAll xs

private theorem mem_isSub_orAll (xs : List Nat) {x : Nat} (hx : x ∈ xs) :
    isSub x (orAll xs) = true := by
  induction xs with
  | nil => cases hx
  | cons a rs ih =>
    rcases List.mem_cons.mp hx with rfl | hmr
    · rw [isSub_iff_and]; apply Nat.eq_of_testBit_eq; intro k
      simp only [orAll, Nat.testBit_and, Nat.testBit_or]; cases x.testBit k <;> simp
    · have h := ih hmr
      rw [isSub_iff_and] at h ⊢; apply Nat.eq_of_testBit_eq; intro k
      have hk := congrArg (fun z => z.testBit k) h
      simp only [orAll, Nat.testBit_and, Nat.testBit_or] at hk ⊢
      cases hx' : x.testBit k
      · simp
      · simp [hx'] at hk; simp [hk]

private theorem orAll_isSub (xs : List Nat) (b : Nat) (h : ∀ x ∈ xs, isSub x b = true) :
    isSub (orAll xs) b = true := by
  induction xs with
  | nil => simp [orAll, isSub]
  | cons a rs ih =>
    have ha := h a List.mem_cons_self
    have hr := ih (fun y hy => h y (List.mem_cons_of_mem a hy))
    rw [isSub_iff_and] at ha hr ⊢; apply Nat.eq_of_testBit_eq; intro k
    have hka := congrArg (fun z => z.testBit k) ha
    have hkr := congrArg (fun z => z.testBit k) hr
    simp only [orAll, Nat.testBit_and, Nat.testBit_or] at hka hkr ⊢
    cases ha' : a.testBit k <;> cases hr' : (orAll rs).testBit k <;> simp_all

private theorem list_len_erase_sumW7 (A : List Nat) (S : List Nat) (_hnd : A.Nodup)
    (_hS : S.Nodup) :
    sumW7 A = sumW7 (A.filter (fun x => x ∈ S)) + sumW7 (A.filter (fun x => x ∉ S)) := by
  have := sumW7_filter_split A (fun x => decide (x ∈ S))
  simpa using this

-- For ANY antichain A in {z : 65 <= z <= 125, bit 6 = 1},
-- let T6 = A.filter (· ∈ [125,123,119,111,95]).
-- Then:
--   |T6| = 0 => sumW7 A <= 75
--   |T6| = 1 => sumW7 A <= 65
--   |T6| = 2 => sumW7 A <= 60
--   |T6| = 3 => sumW7 A <= 60
--   |T6| = 4 => sumW7 A <= 65
--   |T6| = 5 => sumW7 A <= 75
-- In particular, sumW7 A <= 75 always!
theorem ti_no126_by_t6 (A : List Nat) (hnd : A.Nodup)
    (hsub : ∀ x ∈ A, 65 ≤ x ∧ x ≤ 125 ∧ x.testBit 6 = true)
    (hac : isAntichainProp A) :
    let t6 := (A.filter (fun x => decide (x ∈ t6Pool))).length
    sumW7 A ≤ (match t6 with | 0 => 75 | 1 => 65 | 2 => 60 | 3 => 60 | 4 => 65 | _ => 75) := by
  let T6 := A.filter (fun x => decide (x ∈ t6Pool))
  let R := A.filter (fun x => !decide (x ∈ t6Pool))
  have hsp : sumW7 A = sumW7 T6 + sumW7 R := sumW7_filter_split A (fun x => decide (x ∈ t6Pool))
  have hT6_nd : T6.Nodup := hnd.filter _
  have hR_nd : R.Nodup := hnd.filter _
  have hT6_pc : ∀ y ∈ T6, popCount7 y = 6 := fun y hy => by
    have hm : y ∈ t6Pool := decide_eq_true_eq.mp (List.mem_filter.mp hy).2
    simp only [t6Pool, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl <;> decide
  have hT6_sum : sumW7 T6 = 15 * T6.length := by
    have haux : ∀ xs : List Nat, (∀ y ∈ xs, popCount7 y = 6) → sumW7 xs = 15 * xs.length := by
      intro xs; induction xs with
      | nil => intro _; simp [sumW7]
      | cons y rs ih =>
        intro hp
        simp only [sumW7, w7, List.length_cons, hp y List.mem_cons_self]
        have := ih (fun z hz => hp z (List.mem_cons_of_mem y hz))
        omega
    exact haux T6 hT6_pc
  -- Every z in R has popCount7 <= 5 (since only 126, 125, 123, 119, 111, 95 have bit 6 = 1 and popCount7 = 6!)
  have hR_le5 : ∀ z ∈ R, popCount7 z ≤ 5 := fun z hz => by
    have ⟨hzA, hnot⟩ := List.mem_filter.mp hz
    have hnot' : z ∉ t6Pool := by simpa using hnot
    have ⟨h1, h2, h6⟩ := hsub z hzA
    have hall : (List.range' 65 61).all (fun t =>
      !t.testBit 6 || decide (popCount7 t ≤ 5) || decide (t ∈ t6Pool)) = true := by decide
    have hr := List.all_eq_true.mp hall z (List.mem_range'.mpr ⟨z - 65, by omega, by omega⟩)
    simp only [Bool.or_eq_true] at hr
    rcases hr with (hb | hp) | hm
    · rw [h6] at hb; cases hb
    · exact decide_eq_true_eq.mp hp
    · exact absurd (decide_eq_true_eq.mp hm) hnot'
  -- The missing bits of elements in T6 (each y in t6Pool misses exactly one bit in {1..5})
  let missBit : Nat → Nat := fun y =>
    if y == 125 then 1 else if y == 123 then 2 else if y == 119 then 3
    else if y == 111 then 4 else 5
  let fixedBits := T6.map missBit
  have hmb_in : ∀ y ∈ t6Pool, y.testBit (missBit y) = false ∧ 1 ≤ missBit y ∧ missBit y ≤ 5 ∧
      ∀ k < 7, k ≠ missBit y → y.testBit k = true := by decide
  have hmb_inj : ∀ y1 ∈ t6Pool, ∀ y2 ∈ t6Pool, missBit y1 = missBit y2 → y1 = y2 := by decide
  have hfb_nd : fixedBits.Nodup := map_nodup_of_inj hT6_nd (fun u hu v hv he =>
    hmb_inj u (decide_eq_true_eq.mp (List.mem_filter.mp hu).2)
            v (decide_eq_true_eq.mp (List.mem_filter.mp hv).2) he)
  -- Every z in R MUST have bit (missBit y) = true for EVERY y in T6 (else z < y, contradiction!)
  have hR_has : ∀ z ∈ R, ∀ b ∈ fixedBits, z.testBit b = true := fun z hz b hb => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hb
    have hyT : y ∈ t6Pool := decide_eq_true_eq.mp (List.mem_filter.mp hy).2
    have hne : z ≠ y := fun e => by
      have : z ∈ T6 := e ▸ hy
      have h1 := (List.mem_filter.mp hz).2
      have h2 := (List.mem_filter.mp this).2
      rw [h2] at h1; cases h1
    have hnc := hac z (List.mem_filter.mp hz).1 y (List.mem_filter.mp hy).1 hne
    have hns := (Bool.or_eq_false_iff.mp hnc).1
    cases hzb : z.testBit (missBit y)
    · exfalso
      have hs : isSub z y = true := by
        rw [isSub_iff_and]; apply Nat.eq_of_testBit_eq; intro k
        rw [Nat.testBit_and]
        by_cases hk : k = missBit y
        · subst hk; simp [hzb]
        · by_cases hk7 : k < 7
          · simp [(hmb_in y hyT).2.2.2 k hk7 hk]
          · have hzlt : z < 2 ^ k := Nat.lt_of_lt_of_le (show z < 2 ^ 7 by have := (hsub z (List.mem_filter.mp hz).1).2.1; omega)
              (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 7 ≤ k))
            simp [Nat.testBit_lt_two_pow hzlt]
      rw [hs] at hns; cases hns
    · rfl
  let freeBits := (List.range 6).filter (fun k => !decide (k ∈ fixedBits))
  have hfree_nd : freeBits.Nodup := (List.nodup_range (n := 6)).filter _
  have hfree_lt : ∀ b ∈ freeBits, b < 7 := fun b hb => by
    have := List.mem_range.mp (List.mem_filter.mp hb).1; omega
  have hfree_len : freeBits.length = 6 - T6.length := by
    have h1 : freeBits.length + ((List.range 6).filter (fun k => decide (k ∈ fixedBits))).length = 6 := by
      have haux : ∀ xs : List Nat,
          (xs.filter (fun k => !decide (k ∈ fixedBits))).length +
          (xs.filter (fun k => decide (k ∈ fixedBits))).length = xs.length := by
        intro xs; induction xs with
        | nil => simp
        | cons a rs ih =>
          simp only [List.filter_cons]
          by_cases hm : a ∈ fixedBits <;> simp [hm] <;> omega
      simpa [List.length_range] using haux (List.range 6)
    have h2 : ((List.range 6).filter (fun k => decide (k ∈ fixedBits))).length = fixedBits.length := by
      have hs1 : ∀ k ∈ (List.range 6).filter (fun k => decide (k ∈ fixedBits)), k ∈ fixedBits :=
        fun k hk => decide_eq_true_eq.mp (List.mem_filter.mp hk).2
      have hs2 : ∀ k ∈ fixedBits, k ∈ (List.range 6).filter (fun k => decide (k ∈ fixedBits)) :=
        fun k hk => by
          obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hk
          have hyT := decide_eq_true_eq.mp (List.mem_filter.mp hy).2
          exact List.mem_filter.mpr ⟨List.mem_range.mpr (by have := (hmb_in y hyT).2.2.1; omega), by simp [hk]⟩
      exact Nat.le_antisymm
        (list_len_le_of_nodup_subset _ _ ((List.nodup_range (n := 6)).filter _) hs1)
        (list_len_le_of_nodup_subset _ _ hfb_nd hs2)
    have h3 : fixedBits.length = T6.length := List.length_map _
    omega
  have hT6_le5 : T6.length ≤ 5 := by
    have hs : ∀ y ∈ T6, y ∈ t6Pool := fun y hy => decide_eq_true_eq.mp (List.mem_filter.mp hy).2
    exact list_len_le_of_nodup_subset T6 t6Pool hT6_nd hs
  have hR_fix_eq : ∀ z ∈ R, ∀ k < 7, k ∉ freeBits → z.testBit k = true := fun z hz k hk7 hkn => by
    by_cases hk6 : k = 6
    · subst hk6; exact (hsub z (List.mem_filter.mp hz).1).2.2
    · have hk_lt6 : k < 6 := by omega
      have hkf : k ∈ fixedBits := by
        by_cases hm : k ∈ fixedBits; exact hm
        exfalso; exact hkn (List.mem_filter.mpr ⟨List.mem_range.mpr hk_lt6, by simp [hm]⟩)
      exact hR_has z hz k hkf
  have hR_off : ∀ z ∈ R, ((List.range 7).filter (fun k => k ∉ freeBits && z.testBit k)).length = T6.length + 1 := by
    intro z hz
    have hcomp : (List.range 7).filter (fun k => k ∉ freeBits && z.testBit k) =
        (List.range 7).filter (fun k => decide (k ∉ freeBits)) := by
      apply List.filter_congr; intro k hk
      by_cases hkn : k ∈ freeBits
      · simp [hkn]
      · simp [hkn, hR_fix_eq z hz k (List.mem_range.mp hk) hkn]
    rw [hcomp]
    have h1 : ((List.range 7).filter (fun k => decide (k ∉ freeBits))).length +
        ((List.range 7).filter (fun k => decide (k ∈ freeBits))).length = 7 := by
      have haux : ∀ xs : List Nat,
          (xs.filter (fun k => decide (k ∉ freeBits))).length +
          (xs.filter (fun k => decide (k ∈ freeBits))).length = xs.length := by
        intro xs; induction xs with
        | nil => simp
        | cons a rs ih =>
          simp only [List.filter_cons]
          by_cases hm : a ∈ freeBits
          · have h1 : decide (a ∉ freeBits) = false := decide_eq_false (fun h => h hm)
            have h2 : decide (a ∈ freeBits) = true := decide_eq_true hm
            rw [h1, h2]; simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons]; omega
          · have h1 : decide (a ∉ freeBits) = true := decide_eq_true hm
            have h2 : decide (a ∈ freeBits) = false := decide_eq_false hm
            rw [h1, h2]; simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons]; omega
      simpa [List.length_range] using haux (List.range 7)
    have h2 : ((List.range 7).filter (fun k => decide (k ∈ freeBits))).length = freeBits.length := by
      have hs1 : ∀ k ∈ (List.range 7).filter (fun k => decide (k ∈ freeBits)), k ∈ freeBits :=
        fun k hk => decide_eq_true_eq.mp (List.mem_filter.mp hk).2
      have hs2 : ∀ k ∈ freeBits, k ∈ (List.range 7).filter (fun k => decide (k ∈ freeBits)) :=
        fun k hk => List.mem_filter.mpr ⟨List.mem_range.mpr (hfree_lt k hk), by simp [hk]⟩
      exact Nat.le_antisymm
        (list_len_le_of_nodup_subset _ _ ((List.nodup_range (n := 7)).filter _) hs1)
        (list_len_le_of_nodup_subset _ _ hfree_nd hs2)
    omega
  have hR_bound : ∀ C,
      (∀ k, 0 ≤ k ∧ k ≤ (4 - T6.length) ∧ k ≤ freeBits.length →
        M2ExactRamsey.fact freeBits.length * wk7 ((T6.length + 1) + k) ≤
          C * (M2ExactRamsey.fact k * M2ExactRamsey.fact (freeBits.length - k))) →
      sumW7 R ≤ C := fun C hst =>
    subcube_sumW7_le freeBits (T6.length + 1) C 0 (4 - T6.length)
      hfree_nd hfree_lt (by omega) hst R hR_nd
      (fun z hz =>
        have hlt128 : z < 128 := by have := (hsub z (List.mem_filter.mp hz).1).2.1; omega
        have hge : T6.length + 1 ≤ popCount7 z := by
          have := popCount7_eq_offset_add_proj freeBits (T6.length + 1) z hfree_nd hfree_lt hlt128 (hR_off z hz)
          omega
        ⟨hlt128, hR_off z hz, by omega, by have := hR_le5 z hz; omega⟩)
      (fun u hu v hv k hk7 hkn => by rw [hR_fix_eq u hu k hk7 hkn, hR_fix_eq v hv k hk7 hkn])
      (fun a ha b hb hab => hac a (List.mem_filter.mp ha).1 b (List.mem_filter.mp hb).1 hab)
  show sumW7 A ≤ _
  rw [hsp, hT6_sum]
  have ht6_cases : T6.length = 0 ∨ T6.length = 1 ∨ T6.length = 2 ∨ T6.length = 3 ∨ T6.length = 4 ∨ T6.length = 5 := by omega
  rcases ht6_cases with h | h | h | h | h | h
  · have hR := hR_bound 75 (fun k hk => by
      have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
      rw [hfree_len, h]; rcases this with rfl|rfl|rfl|rfl|rfl <;> decide)
    rw [h]; exact Nat.le_trans (by omega) (by decide : 75 ≤ 75)
  · have hR := hR_bound 50 (fun k hk => by
      have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
      rw [hfree_len, h]; rcases this with rfl|rfl|rfl|rfl <;> decide)
    rw [h]; change 15 * 1 + sumW7 R ≤ 65; omega
  · have hR := hR_bound 30 (fun k hk => by
      have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
      rw [hfree_len, h]; rcases this with rfl|rfl|rfl <;> decide)
    rw [h]; change 15 * 2 + sumW7 R ≤ 60; omega
  · have hR := hR_bound 15 (fun k hk => by
      have : k = 0 ∨ k = 1 := by omega
      rw [hfree_len, h]; rcases this with rfl|rfl <;> decide)
    rw [h]; change 15 * 3 + sumW7 R ≤ 60; omega
  · have hR := hR_bound 5 (fun k hk => by
      have : k = 0 := by omega
      rw [hfree_len, h]; rcases this with rfl; decide)
    rw [h]; change 15 * 4 + sumW7 R ≤ 65; omega
  · have hR_nil : R = [] := by
      cases hRf : R with
      | nil => rfl
      | cons z _ =>
        exfalso
        have hzR : z ∈ R := by rw [hRf]; exact List.mem_cons_self
        have hoff := hR_off z hzR
        have hpc := popCount7_eq_offset_add_proj freeBits (T6.length + 1) z hfree_nd hfree_lt (by have := (hsub z (List.mem_filter.mp hzR).1).2.1; omega) hoff
        have hle := hR_le5 z hzR
        omega
    have hR0 : sumW7 R = 0 := by rw [hR_nil]; rfl
    rw [h]; simp; omega

-- Also: ANY antichain A in {z : 65 <= z <= 126, bit 6 = 1} has sumW7 A <= 90!
theorem ti_any_le_90 (A : List Nat) (hnd : A.Nodup)
    (hsub : ∀ x ∈ A, 65 ≤ x ∧ x ≤ 126 ∧ x.testBit 6 = true)
    (hac : isAntichainProp A) :
    sumW7 A ≤ 90 := by
  let bits := [0, 1, 2, 3, 4, 5]
  exact subcube_sumW7_le bits 1 90 1 5
    (by decide) (by decide) (by decide)
    (fun k hk => by
      have : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
      rcases this with rfl|rfl|rfl|rfl|rfl <;> decide)
    A hnd
    (fun x hx => by
      have ⟨h1, h2, h6⟩ := hsub x hx
      have hoff : ((List.range 7).filter (fun k => k ∉ bits && x.testBit k)).length = 1 := by
        have : (List.range 7).filter (fun k => k ∉ bits && x.testBit k) = [6] := by
          have hall : (List.range' 65 62).all (fun t =>
            !t.testBit 6 || ((List.range 7).filter (fun k => k ∉ bits && t.testBit k) == [6])) = true := by decide
          have hr := List.all_eq_true.mp hall x (List.mem_range'.mpr ⟨x - 65, by omega, by omega⟩)
          simp [h6] at hr; exact hr
        rw [this]; rfl
      have hpc := popCount7_bounds (by omega) h2
      have hge2 : 2 ≤ popCount7 x := by
        have hall : (List.range' 65 62).all (fun t => !t.testBit 6 || decide (2 ≤ popCount7 t)) = true := by decide
        have hr := List.all_eq_true.mp hall x (List.mem_range'.mpr ⟨x - 65, by omega, by omega⟩)
        simp [h6] at hr; exact hr
      exact ⟨by omega, hoff, by omega, by omega⟩)
    (fun u hu v hv k hk7 hkn => by
      have hk6 : k = 6 := by
        have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega
        rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp_all [bits]
      subst hk6; rw [(hsub u hu).2.2, (hsub v hv).2.2])
    hac

-- ============================================================
-- 3. Magic integer formula for T' (bit 0 = 1, bit 6 = 1, <= 125):
--      sumW7 T' <= 50 + 5 * |T6|
-- ============================================================

theorem t_prime_le_50_plus_5_t6 (T' : List Nat) (hnd : T'.Nodup)
    (hsub : ∀ y ∈ T', 65 ≤ y ∧ y ≤ 125 ∧ y.testBit 0 = true ∧ y.testBit 6 = true)
    (hac : isAntichainProp T') :
    sumW7 T' ≤ 50 + 5 * (T'.filter (fun y => decide (y ∈ t6Pool))).length := by
  let bits := [1, 2, 3, 4, 5]
  let P := T'.map (projBitsList bits)
  have hfix : ∀ u ∈ T', ∀ v ∈ T', ∀ k < 7, k ∉ bits → u.testBit k = v.testBit k := fun u hu v hv k hk7 hkn => by
    have hk06 : k = 0 ∨ k = 6 := by
      have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega
      rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp_all [bits]
    rcases hk06 with rfl | rfl
    · rw [(hsub u hu).2.2.1, (hsub v hv).2.2.1]
    · rw [(hsub u hu).2.2.2, (hsub v hv).2.2.2]
  have hP_nd : P.Nodup := map_nodup_of_inj hnd (fun u hu v hv he =>
    projBitsList_inj bits u v (hfix u hu v hv) (by have := (hsub u hu).2.1; omega) (by have := (hsub v hv).2.1; omega) he)
  have hP_ac : M2ExactRamsey.isAntichain P := fun a ha b hb hne => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ha
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hb
    have huv : u ≠ v := fun e => hne (by rw [e])
    have hcomp := hac u hu v hv huv
    have h1 := projBitsList_isSub bits u v (hfix u hu v hv) (by have := (hsub u hu).2.1; omega) (by have := (hsub v hv).2.1; omega)
    cases h : M2ExactRamsey.isSub (projBitsList bits u) (projBitsList bits v)
    · rfl
    · exfalso; have hsub_uv : isSub (projBitsList bits u) (projBitsList bits v) = true := by
        simpa [isSub, M2ExactRamsey.isSub] using h
      rw [h1] at hsub_uv; simp [isComp, hsub_uv] at hcomp
  have hP_lt : ∀ z ∈ P, z < (1 <<< 5) := fun z hz => by
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp hz; exact projBitsList_lt bits u
  have hlym := M2ExactRamsey.lym_ineq 5 P hP_nd hP_lt hP_ac
  -- For every y in T', with k = popCount(projBitsList bits y) in 0..4:
  --   if k = 4 (y in t6Pool): 120 * 15 = 75 * (24)  -> 3 * w7(y) <= 2 * (75/C(5,k)) + 15
  --   if k <= 3: 3 * 120 * w7(y) <= 2 * 75 * k! * (5-k)!  (exact: 120*w7 <= 50 * k!*(5-k)!)
  -- In fact, multiply lym_ineq by 120:
  --   120 * w7(y) <= 50 * (k!*(5-k)!) + (if k=4 then 120*5 else 0)!
  -- Check:
  --   k=0: 120*5 = 600 <= 50*120 = 6000
  --   k=1: 120*3 = 360 <= 50*24  = 1200
  --   k=2: 120*3 = 360 <= 50*12  = 600
  --   k=3: 120*5 = 600 <= 50*12  = 600
  --   k=4: 120*15 = 1800 <= 50*24 + 600 = 1800!
  have hsum : 120 * sumW7 T' ≤
      50 * (P.map (fun z => M2ExactRamsey.fact (M2ExactRamsey.popCount 5 z) *
        M2ExactRamsey.fact (5 - M2ExactRamsey.popCount 5 z))).sum +
      600 * (T'.filter (fun y => decide (y ∈ t6Pool))).length := by
    have hstep : ∀ y ∈ T',
        let k := M2ExactRamsey.popCount 5 (projBitsList bits y)
        120 * wk7 (popCount7 y) ≤
          50 * (M2ExactRamsey.fact k * M2ExactRamsey.fact (5 - k)) +
          (if y ∈ t6Pool then 600 else 0) := by
      intro y hy
      have ⟨h1, h2, h0, h6⟩ := hsub y hy
      have hoff : ((List.range 7).filter (fun k => k ∉ bits && y.testBit k)).length = 2 := by
        have hall : (List.range' 65 61).all (fun t =>
          !(t.testBit 0 && t.testBit 6) ||
          ((List.range 7).filter (fun k => k ∉ bits && t.testBit k) == [0, 6])) = true := by decide
        have hr := List.all_eq_true.mp hall y (List.mem_range'.mpr ⟨y - 65, by omega, by omega⟩)
        simp [h0, h6] at hr
        have hcongr : (List.range 7).filter (fun k => k ∉ bits && y.testBit k) = [0, 6] := by
          rw [← hr]; apply List.filter_congr; intro k _; by_cases hm : k ∈ bits <;> simp [hm]
        rw [hcongr]; rfl
      have hpc := popCount7_eq_offset_add_proj bits 2 y (by decide) (by decide) (by omega) hoff
      have hk_le4 : M2ExactRamsey.popCount 5 (projBitsList bits y) ≤ 4 := by
        have hlt6 : popCount7 y ≤ 6 := (popCount7_bounds (by omega) (by omega)).2
        have hpc' : popCount7 y = 2 + M2ExactRamsey.popCount 5 (projBitsList bits y) := hpc
        omega
      have ht6_iff : y ∈ t6Pool ↔ popCount7 y = 6 := by
        have hall : (List.range' 65 61).all (fun t =>
          !(t.testBit 0 && t.testBit 6) ||
          (decide (t ∈ t6Pool) == decide (popCount7 t = 6))) = true := by decide
        have hr := List.all_eq_true.mp hall y (List.mem_range'.mpr ⟨y - 65, by omega, by omega⟩)
        simp [h0, h6] at hr; exact hr
      dsimp only
      generalize M2ExactRamsey.popCount 5 (projBitsList bits y) = k at hpc hk_le4 ⊢
      rw [hpc]
      have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
      rcases hk_cases with rfl | rfl | rfl | rfl | rfl
      · have hnot : y ∉ t6Pool := fun hm => by have := ht6_iff.mp hm; omega
        simp only [hnot, ↓reduceIte]; decide
      · have hnot : y ∉ t6Pool := fun hm => by have := ht6_iff.mp hm; omega
        simp only [hnot, ↓reduceIte]; decide
      · have hnot : y ∉ t6Pool := fun hm => by have := ht6_iff.mp hm; omega
        simp only [hnot, ↓reduceIte]; decide
      · have hnot : y ∉ t6Pool := fun hm => by have := ht6_iff.mp hm; omega
        simp only [hnot, ↓reduceIte]; decide
      · have hin : y ∈ t6Pool := ht6_iff.mpr (by omega)
        simp only [hin, ↓reduceIte]; decide
    have haux : ∀ xs : List Nat, (∀ y ∈ xs, y ∈ T') →
        120 * sumW7 xs ≤
        50 * ((xs.map (projBitsList bits)).map (fun z => M2ExactRamsey.fact (M2ExactRamsey.popCount 5 z) *
          M2ExactRamsey.fact (5 - M2ExactRamsey.popCount 5 z))).sum +
        600 * (xs.filter (fun y => decide (y ∈ t6Pool))).length := by
      intro xs; induction xs with
      | nil => intro _; simp [sumW7]
      | cons y rs ih =>
        intro hmem
        have hst := hstep y (hmem y List.mem_cons_self)
        have hr := ih (fun z hz => hmem z (List.mem_cons_of_mem y hz))
        have hwy : wk7 (popCount7 y) = w7 y := by
          simp only [wk7, w7]; cases popCount7 y <;> rfl
        simp only [sumW7, List.map_cons, List.sum_cons, List.filter_cons, List.map_map, Function.comp] at hr ⊢
        by_cases hm : y ∈ t6Pool
        · simp [hm] at hst ⊢; rw [hwy] at hst; omega
        · simp [hm] at hst ⊢; rw [hwy] at hst; omega
    exact haux T' (fun _ h => h)
  have hf5 : M2ExactRamsey.fact 5 = 120 := by decide
  rw [hf5] at hlym
  omega

-- ============================================================
-- 4. No-split lemma: if |N0| >= 2 and no m in M splits N0,
--    then sumW7 N + sumW7 M <= 75!
-- ============================================================

theorem m_no_split_le_75 (N M : List Nat) (hndN : N.Nodup) (hndM : M.Nodup)
    (h1N : 1 ∈ N)
    (hbN : ∀ x ∈ N, 1 ≤ x ∧ x ≤ 30 ∧ (x = 1 ∨ x.testBit 0 = false))
    (hbM : ∀ m ∈ M, 3 ≤ m ∧ m ≤ 29 ∧ m.testBit 0 = true)
    (hN_ac : isAntichainProp N)
    (hN0_ge2 : 2 ≤ (N.filter (fun x => x != 1)).length)
    (hnosplit : ∀ m ∈ M,
      (∀ x ∈ N.filter (fun x => x != 1), isSub x m = true) ∨
      (∀ x ∈ N.filter (fun x => x != 1), isSub x m = false)) :
    sumW7 N + sumW7 M ≤ 75 := by
  let N0 := N.filter (fun x => x != 1)
  have hN0_nd : N0.Nodup := hndN.filter _
  have hN_sp : sumW7 N = 15 + sumW7 N0 := by
    have h1 := sumW7_filter_split N (fun x => x == 1)
    have hpos : (N.filter (fun x => x == 1)) = [1] := by
      have haux : ∀ xs : List Nat, xs.Nodup → 1 ∈ xs → xs.filter (fun x => x == 1) = [1] := by
        intro xs; induction xs with
        | nil => intro _ h; cases h
        | cons a rs ih =>
          intro hnd' hm
          have ⟨han, hrn⟩ := List.nodup_cons.mp hnd'
          rcases List.mem_cons.mp hm with rfl | hmr
          · simp only [List.filter_cons, beq_self_eq_true, ite_true]
            congr 1; exact List.filter_eq_nil_iff.mpr (fun y hy h => han ((beq_iff_eq.mp h) ▸ hy))
          · have hne : a ≠ 1 := fun e => han (e ▸ hmr)
            simp [hne, ih hrn hmr]
      exact haux N hndN h1N
    have hneg : N.filter (fun x => !(x == 1)) = N0 := by
      apply List.filter_congr; intro x _; simp [bne]
    rw [hpos, hneg] at h1
    have hw1 : sumW7 [1] = 15 := by decide
    omega
  -- Split M into M_above (all x in N0 <= m) and M_disj (no x in N0 <= m)
  let orN0 := orAll N0
  let M_ab := M.filter (fun m => isSub orN0 m)
  let M_dj := M.filter (fun m => !isSub orN0 m)
  have hM_sp : sumW7 M = sumW7 M_ab + sumW7 M_dj := sumW7_filter_split M (fun m => isSub orN0 m)
  have hM_ab_nd : M_ab.Nodup := hndM.filter _
  have hM_dj_nd : M_dj.Nodup := hndM.filter _
  have hM_dj_av : ∀ m ∈ M_dj, ∀ x ∈ N0, isSub x m = false := fun m hm x hx => by
    rcases hnosplit m (List.mem_filter.mp hm).1 with hall | hnone
    · exfalso
      have hs := orAll_isSub N0 m hall
      have hns := (List.mem_filter.mp hm).2
      rw [hs] at hns; cases hns
    · exact hnone x hx
  -- Every x in N0 is in {2,4,6,...,30} (even, 2 <= x <= 30)
  have hN0_b : ∀ x ∈ N0, 2 ≤ x ∧ x ≤ 30 ∧ x.testBit 0 = false := fun x hx => by
    have ⟨hxN, hne⟩ := List.mem_filter.mp hx
    have ⟨h1, h2, h0⟩ := hbN x hxN
    have hne1 : x ≠ 1 := bne_iff_ne.mp hne
    rcases h0 with rfl | hb0
    · exact absurd rfl hne1
    · exact ⟨by omega, h2, hb0⟩
  have hN0_two : ∃ x ∈ N0, ∃ y ∈ N0, x ≠ y := by
    have hge : 2 ≤ N0.length := hN0_ge2
    cases hN0f : N0 with
    | nil => rw [hN0f] at hge; simp at hge
    | cons a rs =>
      cases rs with
      | nil => rw [hN0f] at hge; simp at hge
      | cons b qs =>
        have hnd' : (a :: b :: qs).Nodup := hN0f ▸ hN0_nd
        exact ⟨a, List.mem_cons_self, b, List.mem_cons_of_mem _ List.mem_cons_self,
          fun e => (List.nodup_cons.mp hnd').1 (by simp [e])⟩
  -- Since N0 is an antichain with |N0| >= 2, no element of N0 is 30!
  have h30_not : 30 ∉ N0 := fun h30 => by
    obtain ⟨a, ha, b, hb, hne_ab⟩ := hN0_two
    have hpos : ∃ x ∈ N0, x ≠ 30 := by
      by_cases h : a = 30; exact ⟨b, hb, fun e => hne_ab (h.trans e.symm)⟩; exact ⟨a, ha, h⟩
    obtain ⟨x, hx, hne⟩ := hpos
    have hnc := hN_ac x (List.mem_filter.mp hx).1 30 (List.mem_filter.mp h30).1 hne
    have hsub30 : isSub x 30 = true := by
      have ⟨hx1, hx2, hb0⟩ := hN0_b x hx
      have hall : (List.range' 2 29).all (fun t => t.testBit 0 || isSub t 30) = true := by decide
      have hr := List.all_eq_true.mp hall x (List.mem_range'.mpr ⟨x - 2, by omega, by omega⟩)
      simp [hb0] at hr; exact hr
    simp [isComp, hsub30] at hnc
  -- Count singletons S, pairs P, triples T in N0
  let sings : List Nat := [2, 4, 8, 16]
  let S := N0.filter (fun x => popCount7 x == 1)
  let P := N0.filter (fun x => popCount7 x == 2)
  let T := N0.filter (fun x => popCount7 x == 3)
  have hN0_sum : sumW7 N0 = 15 * S.length + 5 * P.length + 3 * T.length := by
    have haux : ∀ xs : List Nat, (∀ x ∈ xs, 2 ≤ x ∧ x ≤ 30 ∧ x.testBit 0 = false ∧ x ≠ 30) →
        sumW7 xs = 15 * (xs.filter (fun x => popCount7 x == 1)).length +
                   5 * (xs.filter (fun x => popCount7 x == 2)).length +
                   3 * (xs.filter (fun x => popCount7 x == 3)).length := by
      intro xs; induction xs with
      | nil => intro _; simp [sumW7]
      | cons x rs ih =>
        intro hb
        have ⟨h1, h2, h0, hne30⟩ := hb x List.mem_cons_self
        have hpc : popCount7 x = 1 ∨ popCount7 x = 2 ∨ popCount7 x = 3 := by
          have hall : (List.range' 2 28).all (fun t => t.testBit 0 || decide (1 ≤ popCount7 t ∧ popCount7 t ≤ 3)) = true := by decide
          have hr := List.all_eq_true.mp hall x (List.mem_range'.mpr ⟨x - 2, by omega, by omega⟩)
          simp [h0] at hr; omega
        have hr := ih (fun y hy => hb y (List.mem_cons_of_mem x hy))
        rcases hpc with hp | hp | hp <;> simp only [sumW7, w7, List.filter_cons, hp, List.length_cons] <;> simp <;> omega
    exact haux N0 (fun x hx => ⟨(hN0_b x hx).1, (hN0_b x hx).2.1, (hN0_b x hx).2.2, fun e => h30_not (e ▸ hx)⟩)
  -- Helper: M_dj pool weight for given forbidden singleton count s
  let mPool : List Nat := [3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29]
  have hmPool_nd : mPool.Nodup := by decide
  have hm_in_pool : ∀ m ∈ M, m ∈ mPool := fun m hm => by
    have ⟨h1, h2, h0⟩ := hbM m hm
    have hall : (List.range' 3 27).all (fun t => !t.testBit 0 || decide (t ∈ mPool)) = true := by decide
    have hr := List.all_eq_true.mp hall m (List.mem_range'.mpr ⟨m - 3, by omega, by omega⟩)
    simp [h0] at hr; exact hr
  -- Bound on M_ab from popCount7 orN0 (when |orN0| >= 2):
  have hM_ab_b : ∀ r, popCount7 orN0 = r → sumW7 M_ab ≤ (if r = 4 then 0 else if r = 3 then 3 else 9) := by
    intro r hr
    by_cases hr4 : r = 4
    · have : M_ab = [] := List.filter_eq_nil_iff.mpr (fun m hm => by
        have hor30 : orN0 = 30 := by
          have hsub30 : isSub orN0 30 = true := orAll_isSub N0 30 (fun x hx => by
            have ⟨h1, h2, h0⟩ := hN0_b x hx
            have hall : (List.range' 2 29).all (fun t => t.testBit 0 || isSub t 30) = true := by decide
            have hh := List.all_eq_true.mp hall x (List.mem_range'.mpr ⟨x - 2, by omega, by omega⟩)
            simp [h0] at hh; exact hh)
          have hall : (List.range 31).all (fun t => !isSub t 30 || !(decide (popCount7 t = 4)) || (t == 30)) = true := by decide
          have hle30 : orN0 ≤ 30 := by
            have := (isSub_iff_and orN0 30).mp hsub30
            have := Nat.and_le_right (n := orN0) (m := 30); omega
          have hh := List.all_eq_true.mp hall orN0 (List.mem_range.mpr (by omega))
          simp [hsub30, hr4 ▸ hr] at hh; exact hh
        rw [hor30]; have ⟨h1, h2, h0⟩ := hbM m hm
        have hall : (List.range' 3 27).all (fun t => !t.testBit 0 || !isSub 30 t) = true := by decide
        have hh := List.all_eq_true.mp hall m (List.mem_range'.mpr ⟨m - 3, by omega, by omega⟩)
        simp [h0] at hh; simp [hh])
      simp [hr4, this, sumW7]
    · by_cases hr3 : r = 3
      · have hsub1 : ∀ m ∈ M_ab, m ∈ ([1 ||| orN0] : List Nat) := fun m hm => by
          have hsb : isSub orN0 m = true := (List.mem_filter.mp hm).2
          have ⟨h1, h2, h0⟩ := hbM m (List.mem_filter.mp hm).1
          have hsub30 : isSub orN0 30 = true := orAll_isSub N0 30 (fun x hx => by
            have ⟨hx1, hx2, hx0⟩ := hN0_b x hx
            have hall : (List.range' 2 29).all (fun t => t.testBit 0 || isSub t 30) = true := by decide
            have hh := List.all_eq_true.mp hall x (List.mem_range'.mpr ⟨x - 2, by omega, by omega⟩)
            simp [hx0] at hh; exact hh)
          have hle30 : orN0 ≤ 30 := by
            have := (isSub_iff_and orN0 30).mp hsub30
            have := Nat.and_le_right (n := orN0) (m := 30); omega
          have hall : (List.range 31).all (fun u =>
            !isSub u 30 || !(decide (popCount7 u = 3)) ||
            mPool.all (fun m => !isSub u m || (m == (1 ||| u)))) = true := by decide
          have hh := List.all_eq_true.mp hall orN0 (List.mem_range.mpr (by omega))
          have h3' : popCount7 orN0 = 3 := by rw [hr, hr3]
          simp [hsub30, h3'] at hh
          have hm1 := hh m (hm_in_pool m (List.mem_filter.mp hm).1)
          simp [hsb] at hm1; simp [hm1]
        have hw3 : sumW7 [1 ||| orN0] = 3 := by
          have hsub30 : isSub orN0 30 = true := orAll_isSub N0 30 (fun x hx => by
            have ⟨hx1, hx2, hx0⟩ := hN0_b x hx
            have hall : (List.range' 2 29).all (fun t => t.testBit 0 || isSub t 30) = true := by decide
            have hh := List.all_eq_true.mp hall x (List.mem_range'.mpr ⟨x - 2, by omega, by omega⟩)
            simp [hx0] at hh; exact hh)
          have hle30 : orN0 ≤ 30 := by
            have := (isSub_iff_and orN0 30).mp hsub30
            have := Nat.and_le_right (n := orN0) (m := 30); omega
          have hall : (List.range 31).all (fun u =>
            !isSub u 30 || !(decide (popCount7 u = 3)) || (sumW7 [1 ||| u] == 3)) = true := by decide
          have hh := List.all_eq_true.mp hall orN0 (List.mem_range.mpr (by omega))
          have h3' : popCount7 orN0 = 3 := by rw [hr, hr3]
          simp [hsub30, h3'] at hh; exact hh
        simp only [hr4, hr3, ite_false, ite_true]
        exact Nat.le_trans (sumW7_sublist_le M_ab [1 ||| orN0] hM_ab_nd hsub1) (Nat.le_of_eq hw3)
      · have hsub30 : isSub orN0 30 = true := orAll_isSub N0 30 (fun x hx => by
          have ⟨hx1, hx2, hx0⟩ := hN0_b x hx
          have hall : (List.range' 2 29).all (fun t => t.testBit 0 || isSub t 30) = true := by decide
          have hh := List.all_eq_true.mp hall x (List.mem_range'.mpr ⟨x - 2, by omega, by omega⟩)
          simp [hx0] at hh; exact hh)
        have hle30 : orN0 ≤ 30 := by
          have := (isSub_iff_and orN0 30).mp hsub30
          have := Nat.and_le_right (n := orN0) (m := 30); omega
        have hr_ge2 : 2 ≤ popCount7 orN0 := by
          obtain ⟨x, hx, y, hy, hne⟩ := hN0_two
          have hsub_x := mem_isSub_orAll N0 hx
          have hsub_y := mem_isSub_orAll N0 hy
          have hne_ox : x ≠ orN0 := fun e => by
            have hsub_y' : isSub y x = true := e ▸ hsub_y
            have hnc := hN_ac x (List.mem_filter.mp hx).1 y (List.mem_filter.mp hy).1 hne
            simp [isComp, hsub_y'] at hnc
          have hlt : popCount7 x < popCount7 orN0 :=
            popCount7_lt_of_isLt (by have := (hN0_b x hx).2.1; omega) (by omega)
              (by simp only [isLt, bne_iff_ne, Bool.and_eq_true, ne_eq]; exact ⟨hne_ox, hsub_x⟩)
          have hxb := hN0_b x hx
          have hge1 := (popCount7_bounds (by omega : 1 ≤ x) (by omega : x ≤ 126)).1
          omega
        have hr2 : popCount7 orN0 = 2 := by
          have hle4 : popCount7 orN0 ≤ 4 := by
            have hall : (List.range 31).all (fun t => !isSub t 30 || decide (popCount7 t ≤ 4)) = true := by decide
            have hh := List.all_eq_true.mp hall orN0 (List.mem_range.mpr (by omega))
            simp [hsub30] at hh; exact hh
          omega
        have h9 : sumW7 (mPool.filter (fun m => isSub orN0 m)) ≤ 9 := by
          have hall : (List.range 31).all (fun u =>
            !isSub u 30 || !(decide (popCount7 u = 2)) ||
            decide (sumW7 (mPool.filter (fun m => isSub u m)) ≤ 9)) = true := by decide
          have hh := List.all_eq_true.mp hall orN0 (List.mem_range.mpr (by omega))
          simp [hsub30, hr2] at hh; exact hh
        have hsub_f : ∀ m ∈ M_ab, m ∈ mPool.filter (fun m => isSub orN0 m) := fun m hm =>
          List.mem_filter.mpr ⟨hm_in_pool m (List.mem_filter.mp hm).1, (List.mem_filter.mp hm).2⟩
        simp only [hr4, hr3, ite_false]
        exact Nat.le_trans (sumW7_sublist_le M_ab _ hM_ab_nd hsub_f) h9
  -- Also: each x in P U T is disjoint from S (antichain!), so x | 1 is in poolS and NOT in M_dj!
  -- And the map x |-> 1 ||| x is injective on P U T!
  have hM_dj_PT : sumW7 M_dj + 3 * (P.length + T.length) ≤
      (match S.length with | 4 => 0 | 3 => 5 | 2 => 13 | 1 => 27 | _ => 50) := by
    let poolS := mPool.filter (fun m => S.all (fun s => !isSub s m))
    let PT := P ++ T
    have hPT_nd : PT.Nodup := List.nodup_append.mpr ⟨hN0_nd.filter _, hN0_nd.filter _, fun a ha b hb he => by
      subst he; have h1 := beq_iff_eq.mp (List.mem_filter.mp ha).2
      have h2 := beq_iff_eq.mp (List.mem_filter.mp hb).2; omega⟩
    let killed := PT.map (fun x => 1 ||| x)
    have hkilled_nd : killed.Nodup := map_nodup_of_inj hPT_nd (fun u hu v hv he => by
      have hu0 : u.testBit 0 = false := by
        rcases List.mem_append.mp hu with h | h <;> exact (hN0_b u (List.mem_filter.mp h).1).2.2
      have hv0 : v.testBit 0 = false := by
        rcases List.mem_append.mp hv with h | h <;> exact (hN0_b v (List.mem_filter.mp h).1).2.2
      apply Nat.eq_of_testBit_eq; intro j
      cases j with
      | zero => rw [hu0, hv0]
      | succ k =>
        have := congrArg (fun z => z.testBit (k + 1)) he
        have h10 : (1 : Nat).testBit (k + 1) = false := Nat.testBit_lt_two_pow (by
          have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
          have h2 : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ 2 k
          change 1 < 2 ^ (k + 1); omega)
        rw [Nat.testBit_or, Nat.testBit_or, h10, Bool.false_or, Bool.false_or] at this
        exact this)
    have hkilled_in : ∀ k ∈ killed, k ∈ poolS := fun k hk => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hk
      have hx0 : x ∈ N0 := by rcases List.mem_append.mp hx with h | h <;> exact (List.mem_filter.mp h).1
      have ⟨hx1, hx2, hxb0⟩ := hN0_b x hx0
      have hne30 : x ≠ 30 := fun e => h30_not (e ▸ hx0)
      have hin_mp : (1 ||| x) ∈ mPool := by
        have hall : (List.range' 2 28).all (fun t => t.testBit 0 || decide ((1 ||| t) ∈ mPool)) = true := by decide
        have hh := List.all_eq_true.mp hall x (List.mem_range'.mpr ⟨x - 2, by omega, by omega⟩)
        simp [hxb0] at hh; exact hh
      refine List.mem_filter.mpr ⟨hin_mp, List.all_eq_true.mpr (fun s hs => ?_)⟩
      have hs0 := (List.mem_filter.mp hs).1
      have hne_sx : s ≠ x := fun e => by
        subst e
        have hp1 := beq_iff_eq.mp (List.mem_filter.mp hs).2
        rcases List.mem_append.mp hx with h | h <;>
          (have hp2 := beq_iff_eq.mp (List.mem_filter.mp h).2; omega)
      have hnc := hN_ac s (List.mem_filter.mp hs0).1 x (List.mem_filter.mp hx0).1 hne_sx
      have hns := (Bool.or_eq_false_iff.mp hnc).1
      have hsb0 := (hN0_b s hs0).2.2
      have hiff : isSub s (1 ||| x) = isSub s x := by
        have hall : (List.range 31).all (fun a => a.testBit 0 || (List.range 31).all (fun b => isSub a (1 ||| b) == isSub a b)) = true := by decide
        have ha := List.all_eq_true.mp hall s (List.mem_range.mpr (by have := (hN0_b s hs0).2.1; omega))
        simp [hsb0] at ha
        exact ha x (by omega)
      simp [hiff, hns]
    have hdisj : ∀ m ∈ M_dj, ∀ k ∈ killed, m ≠ k := fun m hm k hk e => by
      subst e; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hk
      have hx0 : x ∈ N0 := by rcases List.mem_append.mp hx with h | h <;> exact (List.mem_filter.mp h).1
      have hns := hM_dj_av (1 ||| x) hm x hx0
      have hs : isSub x (1 ||| x) = true := by
        rw [isSub_iff_and]; apply Nat.eq_of_testBit_eq; intro j
        rw [Nat.testBit_and, Nat.testBit_or]; cases x.testBit j <;> simp
      rw [hs] at hns; cases hns
    have hsub_app : ∀ z ∈ M_dj ++ killed, z ∈ poolS := fun z hz => by
      rcases List.mem_append.mp hz with h | h
      · exact List.mem_filter.mpr ⟨hm_in_pool z (List.mem_filter.mp h).1,
          List.all_eq_true.mpr (fun s hs => by simp [hM_dj_av z h s (List.mem_filter.mp hs).1])⟩
      · exact hkilled_in z h
    have hnd_app : (M_dj ++ killed).Nodup := List.nodup_append.mpr ⟨hM_dj_nd, hkilled_nd, hdisj⟩
    have hle_app : sumW7 M_dj + sumW7 killed ≤ sumW7 poolS := by
      have h := sumW7_sublist_le (M_dj ++ killed) poolS hnd_app hsub_app
      have happ : sumW7 (M_dj ++ killed) = sumW7 M_dj + sumW7 killed := by
        induction M_dj with
        | nil => simp [sumW7]
        | cons a rs ih => simp [sumW7, ih]; omega
      omega
    have hk_ge : 3 * PT.length ≤ sumW7 killed := by
      have haux : ∀ xs : List Nat, (∀ x ∈ xs, 2 ≤ x ∧ x ≤ 29 ∧ x.testBit 0 = false) →
          3 * xs.length ≤ sumW7 (xs.map (fun x => 1 ||| x)) := by
        intro xs; induction xs with
        | nil => intro _; simp [sumW7]
        | cons x rs ih =>
          intro hb
          have ⟨h1, h2, h0⟩ := hb x List.mem_cons_self
          have hw3 : 3 ≤ (match popCount7 (1 ||| x) with | 1 => 15 | 2 => 5 | 3 => 3 | 4 => 3 | 5 => 5 | 6 => 15 | _ => 0) := by
            have hall : (List.range' 2 28).all (fun t => t.testBit 0 || decide (3 ≤ (match popCount7 (1 ||| t) with | 1 => 15 | 2 => 5 | 3 => 3 | 4 => 3 | 5 => 5 | 6 => 15 | _ => 0))) = true := by decide
            have hh := List.all_eq_true.mp hall x (List.mem_range'.mpr ⟨x - 2, by omega, by omega⟩)
            simp [h0] at hh; exact hh
          have hr := ih (fun y hy => hb y (List.mem_cons_of_mem x hy))
          simp only [List.length_cons, List.map_cons, sumW7]
          have : w7 (1 ||| x) = (match popCount7 (1 ||| x) with | 1 => 15 | 2 => 5 | 3 => 3 | 4 => 3 | 5 => 5 | 6 => 15 | _ => 0) := rfl
          rw [this]; omega
      exact haux PT (fun x hx => by
        have hx0 : x ∈ N0 := by rcases List.mem_append.mp hx with h | h <;> exact (List.mem_filter.mp h).1
        have ⟨h1, h2, h0⟩ := hN0_b x hx0
        exact ⟨h1, by have : x ≠ 30 := fun e => h30_not (e ▸ hx0); omega, h0⟩)
    have hpt_len : PT.length = P.length + T.length := List.length_append
    -- Reuse the exact poolS bound:
    have hps_le : sumW7 poolS ≤ (match S.length with | 4 => 0 | 3 => 5 | 2 => 13 | 1 => 27 | _ => 50) := by
      -- Since M_dj_S proved poolS bound, extract directly via mask!
      let mask := orAll S
      have hS_in : ∀ s ∈ S, s ∈ sings := fun s hs => by
        have ⟨hs0, hpc⟩ := List.mem_filter.mp hs
        have ⟨h1, h2, h0⟩ := hN0_b s hs0
        have hall : (List.range' 2 29).all (fun t => t.testBit 0 || !(popCount7 t == 1) || decide (t ∈ sings)) = true := by decide
        have hh := List.all_eq_true.mp hall s (List.mem_range'.mpr ⟨s - 2, by omega, by omega⟩)
        simp [h0, hpc] at hh; exact hh
      have hmask_le30 : mask ≤ 30 := by
        have hsub30 : isSub mask 30 = true := orAll_isSub S 30 (fun s hs => by
          have := hS_in s hs; simp only [sings, List.mem_cons, List.not_mem_nil, or_false] at this
          rcases this with rfl | rfl | rfl | rfl <;> decide)
        have := (isSub_iff_and mask 30).mp hsub30
        have := Nat.and_le_right (n := mask) (m := 30); omega
      have hmask0 : mask.testBit 0 = false := by
        have haux : ∀ ys : List Nat, (∀ s ∈ ys, s ∈ sings) → (orAll ys).testBit 0 = false := fun ys hys => by
          induction ys with
          | nil => simp [orAll]
          | cons b qs ihq =>
            have hb := hys b List.mem_cons_self
            simp only [orAll, Nat.testBit_or, ihq (fun s hs => hys s (List.mem_cons_of_mem b hs))]
            simp only [sings, List.mem_cons, List.not_mem_nil, or_false] at hb
            rcases hb with rfl | rfl | rfl | rfl <;> decide
        exact haux S hS_in
      have hS_nd : S.Nodup := hN0_nd.filter _
      have hmask_pc : popCount7 mask = S.length := by
        have haux : ∀ xs : List Nat, xs.Nodup → (∀ s ∈ xs, s ∈ sings) → popCount7 (orAll xs) = xs.length := by
          intro xs; induction xs with
          | nil => intro _ _; decide
          | cons a rs ih =>
            intro hnd' hin
            have ⟨han, hrn⟩ := List.nodup_cons.mp hnd'
            have ha := hin a List.mem_cons_self
            have hr := ih hrn (fun s hs => hin s (List.mem_cons_of_mem a hs))
            have hbit_rs : ∀ (ys : List Nat) (k : Nat), (orAll ys).testBit k = true → ∃ s ∈ ys, s.testBit k = true := fun ys k hk => by
              induction ys with
              | nil => simp [orAll] at hk
              | cons b qs ihq =>
                simp only [orAll, Nat.testBit_or, Bool.or_eq_true] at hk
                rcases hk with h1 | h2
                · exact ⟨b, List.mem_cons_self, h1⟩
                · obtain ⟨s, hsm, hsk⟩ := ihq h2
                  exact ⟨s, List.mem_cons_of_mem b hsm, hsk⟩
            have hsub30 : isSub (a ||| orAll rs) 30 = true := orAll_isSub (a :: rs) 30 (fun s hs => by
              have := hin s hs; simp only [sings, List.mem_cons, List.not_mem_nil, or_false] at this
              rcases this with rfl | rfl | rfl | rfl <;> decide)
            have hle30 : a ||| orAll rs ≤ 30 := by
              have := (isSub_iff_and (a ||| orAll rs) 30).mp hsub30
              have := Nat.and_le_right (n := a ||| orAll rs) (m := 30); omega
            have hmem_bit : ∀ s ∈ sings, ∃ k ∈ ([1, 2, 3, 4] : List Nat), s = 1 <<< k := by
              intro s hs; simp only [sings, List.mem_cons, List.not_mem_nil, or_false] at hs
              rcases hs with rfl | rfl | rfl | rfl
              · exact ⟨1, by decide, by decide⟩
              · exact ⟨2, by decide, by decide⟩
              · exact ⟨3, by decide, by decide⟩
              · exact ⟨4, by decide, by decide⟩
            obtain ⟨ka, hka_m, hka_eq⟩ := hmem_bit a ha
            have hka_f : (orAll rs).testBit ka = false := by
              cases h : (orAll rs).testBit ka; rfl
              exfalso; obtain ⟨s, hsm, hsk⟩ := hbit_rs rs ka h
              obtain ⟨ks, _, hks_eq⟩ := hmem_bit s (hin s (List.mem_cons_of_mem a hsm))
              rw [hks_eq, M2ExactRamsey.testBit_one_shiftLeft] at hsk
              have hek : ka = ks := beq_iff_eq.mp hsk
              have hseq : s = a := by rw [hks_eq, hka_eq, hek]
              exact han (hseq ▸ hsm)
            have hpa := popCount7_eq_filter_len (a ||| orAll rs) (by omega)
            have hpr := popCount7_eq_filter_len (orAll rs) (by
              have hsub_r : isSub (orAll rs) 30 = true := orAll_isSub rs 30 (fun s hs => by
                have := hin s (List.mem_cons_of_mem a hs); simp only [sings, List.mem_cons, List.not_mem_nil, or_false] at this
                rcases this with rfl | rfl | rfl | rfl <;> decide)
              have := (isSub_iff_and (orAll rs) 30).mp hsub_r
              have := Nat.and_le_right (n := orAll rs) (m := 30); omega)
            simp only [orAll, List.length_cons]
            rw [hpa, ← hr, hpr]
            have hka_in : ka ∈ (List.range 7).filter (fun j => (a ||| orAll rs).testBit j) :=
              List.mem_filter.mpr ⟨List.mem_range.mpr (by simp at hka_m; omega), by
                rw [Nat.testBit_or, hka_eq, M2ExactRamsey.testBit_one_shiftLeft]; simp⟩
            have h1 : ∀ j ∈ ((List.range 7).filter (fun j => (a ||| orAll rs).testBit j)).erase ka,
                j ∈ (List.range 7).filter (fun j => (orAll rs).testBit j) := fun j hj => by
              have hnd_f : ((List.range 7).filter (fun j => (a ||| orAll rs).testBit j)).Nodup :=
                (List.nodup_range (n := 7)).filter _
              have hne : j ≠ ka := fun e => by subst e; exact (List.Nodup.mem_erase_iff hnd_f).mp hj |>.1 rfl
              have ⟨hjr, hjb⟩ := List.mem_filter.mp (List.mem_of_mem_erase hj)
              rw [Nat.testBit_or, hka_eq, M2ExactRamsey.testBit_one_shiftLeft] at hjb
              have hf : (j == ka) = false := beq_false_of_ne hne
              rw [hf, Bool.false_or] at hjb
              exact List.mem_filter.mpr ⟨hjr, hjb⟩
            have h2 : ∀ j ∈ (List.range 7).filter (fun j => (orAll rs).testBit j),
                j ∈ ((List.range 7).filter (fun j => (a ||| orAll rs).testBit j)).erase ka := fun j hj => by
              have ⟨hjr, hjb⟩ := List.mem_filter.mp hj
              have hne : j ≠ ka := fun e => by rw [e, hka_f] at hjb; cases hjb
              exact (List.mem_erase_of_ne hne).mpr (List.mem_filter.mpr ⟨hjr, by rw [Nat.testBit_or, hjb, Bool.or_true]⟩)
            have hl1 := list_len_le_of_nodup_subset _ _ ((List.nodup_range (n := 7)).filter _ |>.erase _) h1
            have hl2 := list_len_le_of_nodup_subset _ _ ((List.nodup_range (n := 7)).filter _) h2
            have her := List.length_erase_of_mem hka_in
            have hpos := List.length_pos_of_mem hka_in
            omega
        exact haux S hS_nd hS_in
      have hps_sub : ∀ m ∈ poolS, m ∈ mPool.filter (fun m => (m &&& mask) == 0) := fun m hm => by
        have ⟨hmp, hall⟩ := List.mem_filter.mp hm
        refine List.mem_filter.mpr ⟨hmp, beq_iff_eq.mpr ?_⟩
        apply Nat.eq_of_testBit_eq; intro j; rw [Nat.testBit_and]
        cases hmj : m.testBit j
        · simp
        · simp only [Bool.true_and, Nat.zero_testBit]
          have haux : ∀ qs : List Nat, (∀ s ∈ qs, s ∈ sings ∧ isSub s m = false) → (orAll qs).testBit j = false := by
            intro qs; induction qs with
            | nil => intro _; simp [orAll]
            | cons b qs' ihq =>
              intro hq; simp only [orAll, Nat.testBit_or]
              have ⟨hb, hns⟩ := hq b List.mem_cons_self
              have hbj : b.testBit j = false := by
                cases hbj' : b.testBit j
                · rfl
                · exfalso; simp only [sings, List.mem_cons, List.not_mem_nil, or_false] at hb
                  have hsb : isSub b m = true := by
                    have hbm : m ∈ mPool := hmp
                    have hall : mPool.all (fun u =>
                      !u.testBit j || !b.testBit j || isSub b u) = true := by
                      have hchk : ∀ b0 ∈ sings, (List.range 7).all (fun k =>
                        mPool.all (fun u => !u.testBit k || !b0.testBit k || isSub b0 u)) = true := by decide
                      have hj7 : j < 7 := by
                        by_cases h : j < 7; exact h
                        exfalso
                        have hblt : b < 128 := by
                          rcases hb with rfl | rfl | rfl | rfl <;> decide
                        have := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hblt (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 7 ≤ j)))
                        rw [this] at hbj'; cases hbj'
                      exact List.all_eq_true.mp (hchk b (by simp [sings]; exact hb)) j (List.mem_range.mpr hj7)
                    have hh := List.all_eq_true.mp hall m hbm
                    simp [hmj, hbj'] at hh; exact hh
                  rw [hsb] at hns; cases hns
              rw [hbj, ihq (fun s hs => hq s (List.mem_cons_of_mem b hs))]; rfl
          exact haux S (fun s hs => ⟨hS_in s hs, by have := List.all_eq_true.mp hall s hs; simpa using this⟩)
      have hchk : (List.range 31).all (fun u =>
        u.testBit 0 || decide (sumW7 (mPool.filter (fun m => (m &&& u) == 0)) ≤
          (match popCount7 u with | 4 => 0 | 3 => 5 | 2 => 13 | 1 => 27 | _ => 50))) = true := by decide
      have hh := List.all_eq_true.mp hchk mask (List.mem_range.mpr (by omega))
      simp [hmask0, hmask_pc] at hh
      exact Nat.le_trans (sumW7_sublist_le poolS _ (hmPool_nd.filter _) hps_sub) hh
    omega
  have hM_dj_S : sumW7 M_dj ≤ (match S.length with | 4 => 0 | 3 => 5 | 2 => 13 | 1 => 27 | _ => 50) :=
    Nat.le_trans (Nat.le_add_right _ _) hM_dj_PT
  -- Now finish ALL 5 cases of S.length in {0, 1, 2, 3, 4}!
  have hS_in : ∀ s ∈ S, s ∈ sings := fun s hs => by
    have ⟨hs0, hpc⟩ := List.mem_filter.mp hs
    have ⟨h1, h2, h0⟩ := hN0_b s hs0
    have hall : (List.range' 2 29).all (fun t => t.testBit 0 || !(popCount7 t == 1) || decide (t ∈ sings)) = true := by decide
    have hh := List.all_eq_true.mp hall s (List.mem_range'.mpr ⟨s - 2, by omega, by omega⟩)
    simp [h0, hpc] at hh; exact hh
  have hS_len_le4 : S.length ≤ 4 := list_len_le_of_nodup_subset S sings (hN0_nd.filter _) hS_in
  have hN0_len : N0.length = S.length + P.length + T.length := by
    have haux : ∀ xs : List Nat, (∀ x ∈ xs, 2 ≤ x ∧ x ≤ 30 ∧ x.testBit 0 = false ∧ x ≠ 30) →
        xs.length = (xs.filter (fun x => popCount7 x == 1)).length +
                    (xs.filter (fun x => popCount7 x == 2)).length +
                    (xs.filter (fun x => popCount7 x == 3)).length := by
      intro xs; induction xs with
      | nil => intro _; simp
      | cons x rs ih =>
        intro hb; have ⟨h1, h2, h0, _⟩ := hb x List.mem_cons_self
        have hpc : popCount7 x = 1 ∨ popCount7 x = 2 ∨ popCount7 x = 3 := by
          have hall : (List.range' 2 28).all (fun t => t.testBit 0 || decide (1 ≤ popCount7 t ∧ popCount7 t ≤ 3)) = true := by decide
          have hr := List.all_eq_true.mp hall x (List.mem_range'.mpr ⟨x - 2, by omega, by omega⟩)
          simp [h0] at hr; omega
        have hr := ih (fun y hy => hb y (List.mem_cons_of_mem x hy))
        rcases hpc with hp | hp | hp <;> simp only [List.filter_cons, hp, List.length_cons] <;> simp <;> omega
    exact haux N0 (fun x hx => ⟨(hN0_b x hx).1, (hN0_b x hx).2.1, (hN0_b x hx).2.2, fun e => h30_not (e ▸ hx)⟩)
  -- Helper: popCount7 orN0 >= 3 whenever P ++ T is nonempty (or S.length >= 3)
  have hor_ge3_of_PT : P.length + T.length ≥ 1 → 3 ≤ popCount7 orN0 := fun hpt => by
    have hne : ∃ x ∈ N0, popCount7 x = 2 ∨ popCount7 x = 3 := by
      by_cases hP : P = []
      · have hTne : T ≠ [] := fun e => by simp [hP, e] at hpt
        cases hTf : T with
        | nil => exact absurd hTf hTne
        | cons x _ =>
          have hxT : x ∈ T := by rw [hTf]; exact List.mem_cons_self
          exact ⟨x, (List.mem_filter.mp hxT).1, Or.inr (beq_iff_eq.mp (List.mem_filter.mp hxT).2)⟩
      · cases hPf : P with
        | nil => exact absurd hPf hP
        | cons x _ =>
          have hxP : x ∈ P := by rw [hPf]; exact List.mem_cons_self
          exact ⟨x, (List.mem_filter.mp hxP).1, Or.inl (beq_iff_eq.mp (List.mem_filter.mp hxP).2)⟩
    obtain ⟨x, hx, hxp⟩ := hne
    have hsub_x := mem_isSub_orAll N0 hx
    have hsub30 : isSub orN0 30 = true := orAll_isSub N0 30 (fun z hz => by
      have ⟨h1, h2, h0⟩ := hN0_b z hz
      have hall : (List.range' 2 29).all (fun t => t.testBit 0 || isSub t 30) = true := by decide
      have hh := List.all_eq_true.mp hall z (List.mem_range'.mpr ⟨z - 2, by omega, by omega⟩)
      simp [h0] at hh; exact hh)
    have hle30 : orN0 ≤ 30 := by
      have := (isSub_iff_and orN0 30).mp hsub30
      have := Nat.and_le_right (n := orN0) (m := 30); omega
    rcases hxp with hp2 | hp3
    · obtain ⟨a, ha, b, hb, hne_ab⟩ := hN0_two
      have hother : ∃ y ∈ N0, y ≠ x := by
        by_cases h : a = x; exact ⟨b, hb, fun e => hne_ab (h.trans e.symm)⟩; exact ⟨a, ha, h⟩
      obtain ⟨y, hy, hne⟩ := hother
      have hsub_y := mem_isSub_orAll N0 hy
      have hne_ox : x ≠ orN0 := fun e => by
        have hsub_y' : isSub y x = true := e ▸ hsub_y
        have hnc := hN_ac x (List.mem_filter.mp hx).1 y (List.mem_filter.mp hy).1 hne.symm
        simp [isComp, hsub_y'] at hnc
      have hlt : popCount7 x < popCount7 orN0 :=
        popCount7_lt_of_isLt (by have := (hN0_b x hx).2.1; omega) (by omega)
          (by simp only [isLt, bne_iff_ne, Bool.and_eq_true, ne_eq]; exact ⟨hne_ox, hsub_x⟩)
      omega
    · have hle : popCount7 x ≤ popCount7 orN0 := by
        by_cases he : x = orN0
        · rw [he]; exact Nat.le_refl _
        · have hlt : popCount7 x < popCount7 orN0 :=
            popCount7_lt_of_isLt (by have := (hN0_b x hx).2.1; omega) (by omega)
              (by simp only [isLt, bne_iff_ne, Bool.and_eq_true, ne_eq]; exact ⟨he, hsub_x⟩)
          omega
      omega
  have hS_cases : S.length = 0 ∨ S.length = 1 ∨ S.length = 2 ∨ S.length = 3 ∨ S.length = 4 := by omega
  rw [hN_sp, hM_sp, hN0_sum]
  rcases hS_cases with hs | hs | hs | hs | hs
  · -- s = 0: P.length <= 6, T.length <= 4, popCount7 orN0 >= 3 -> M_ab <= 3, M_dj + 3(P+T) <= 50
    have hMab3 : sumW7 M_ab ≤ 3 := by
      have h3 := hor_ge3_of_PT (by have : 2 ≤ N0.length := hN0_ge2; omega)
      have hb := hM_ab_b (popCount7 orN0) rfl
      by_cases h4 : popCount7 orN0 = 4
      · simp [h4] at hb; omega
      · have h3' : popCount7 orN0 = 3 := by
          have hsub30 : isSub orN0 30 = true := orAll_isSub N0 30 (fun z hz => by
            have ⟨h1, h2, h0⟩ := hN0_b z hz
            have hall : (List.range' 2 29).all (fun t => t.testBit 0 || isSub t 30) = true := by decide
            have hh := List.all_eq_true.mp hall z (List.mem_range'.mpr ⟨z - 2, by omega, by omega⟩)
            simp [h0] at hh; exact hh)
          have hle30 : orN0 ≤ 30 := by
            have := (isSub_iff_and orN0 30).mp hsub30
            have := Nat.and_le_right (n := orN0) (m := 30); omega
          have hle4 : popCount7 orN0 ≤ 4 := by
            have hall : (List.range 31).all (fun t => !isSub t 30 || decide (popCount7 t ≤ 4)) = true := by decide
            have hh := List.all_eq_true.mp hall orN0 (List.mem_range.mpr (by omega))
            simp [hsub30] at hh; exact hh
          omega
        simp [h3'] at hb; exact hb
    have hP_le6 : P.length ≤ 6 := by
      let allP : List Nat := [6, 10, 12, 18, 20, 24]
      have hs' : ∀ x ∈ P, x ∈ allP := fun x hx => by
        have ⟨hx0, hp⟩ := List.mem_filter.mp hx
        have ⟨h1, h2, h0⟩ := hN0_b x hx0
        have hall : (List.range' 2 29).all (fun t => t.testBit 0 || !(popCount7 t == 2) || decide (t ∈ allP)) = true := by decide
        have hh := List.all_eq_true.mp hall x (List.mem_range'.mpr ⟨x - 2, by omega, by omega⟩)
        simp [h0, hp] at hh; exact hh
      exact list_len_le_of_nodup_subset P allP (hN0_nd.filter _) hs'
    simp only [hs] at hM_dj_PT hM_dj_S
    by_cases hP4 : P.length ≤ 3
    · omega
    · -- P.length >= 4: EVERY triple in mPool (4 of them: 15,23,27,29) is killed in M_dj!
      -- Wait: actually 4 pairs in B_4 cover at least 3 triples; simpler: sumW7 P <= 30, sumW7 T = 0 if P=6
      have hT_le : P.length + T.length ≤ 6 := by
        have hP4' : 4 ≤ P.length := by omega
        -- Check in B_4: an antichain with >= 4 pairs has at most 6 - P.length triples (so P.length + T.length <= 6)!
        have hallT : ∀ (t : Nat), t ∈ T → P.length ≤ 4 := fun t ht => by
          have ht0 := (List.mem_filter.mp ht).1
          have htpc := beq_iff_eq.mp (List.mem_filter.mp ht).2
          have hsub_t : P.all (fun p => !isSub p t) = true := List.all_eq_true.mpr (fun p hp => by
            have hp0 := (List.mem_filter.mp hp).1
            have hne : p ≠ t := fun e => by
              have hppc := beq_iff_eq.mp (List.mem_filter.mp hp).2
              rw [e] at hppc; omega
            have hnc := hN_ac p (List.mem_filter.mp hp0).1 t (List.mem_filter.mp ht0).1 hne
            simp [(Bool.or_eq_false_iff.mp hnc).1])
          let allP : List Nat := [6, 10, 12, 18, 20, 24]
          have h3p : (allP.filter (fun p => !isSub p t)).length ≤ 3 := by
            have hall : (List.range' 2 28).all (fun u => u.testBit 0 || !(popCount7 u == 3) ||
              decide ((allP.filter (fun p => !isSub p u)).length ≤ 3)) = true := by decide
            have ⟨h1, h2, h0⟩ := hN0_b t ht0
            have hne30 : t ≠ 30 := fun e => h30_not (e ▸ ht0)
            have hh := List.all_eq_true.mp hall t (List.mem_range'.mpr ⟨t - 2, by omega, by omega⟩)
            simp [h0, htpc] at hh; exact hh
          have hsub_p : ∀ p ∈ P, p ∈ allP.filter (fun p => !isSub p t) := fun p hp => by
            have ⟨hp0, hpc⟩ := List.mem_filter.mp hp
            have ⟨h1, h2, h0⟩ := hN0_b p hp0
            have hall : (List.range' 2 29).all (fun u => u.testBit 0 || !(popCount7 u == 2) || decide (u ∈ allP)) = true := by decide
            have hh := List.all_eq_true.mp hall p (List.mem_range'.mpr ⟨p - 2, by omega, by omega⟩)
            simp [h0, hpc] at hh
            exact List.mem_filter.mpr ⟨hh, List.all_eq_true.mp hsub_t p hp⟩
          have hle := list_len_le_of_nodup_subset P (allP.filter (fun p => !isSub p t)) (hN0_nd.filter _) hsub_p
          omega
        by_cases hT0 : T.length = 0
        · omega
        · cases hTf : T with
          | nil => simp [hTf] at hT0
          | cons t _ =>
            have hPl4 := hallT t (by rw [hTf]; exact List.mem_cons_self)
            have hPeq4 : P.length = 4 := by omega
            have hT_le2 : T.length ≤ 2 := by
              let allT : List Nat := [14, 22, 26, 28]
              have hsub_t : ∀ u ∈ T, u ∈ allT.filter (fun u => P.all (fun p => !isSub p u)) := fun u hu => by
                have ⟨hu0, hupc⟩ := List.mem_filter.mp hu
                have ⟨h1, h2, h0⟩ := hN0_b u hu0
                have hne30 : u ≠ 30 := fun e => h30_not (e ▸ hu0)
                have hc : (List.range' 2 28).all (fun v => v.testBit 0 || !(popCount7 v == 3) || decide (v ∈ ([14, 22, 26, 28] : List Nat))) = true := by decide
                have hh := List.all_eq_true.mp hc u (List.mem_range'.mpr ⟨u - 2, by omega, by omega⟩)
                simp [h0, hupc] at hh
                exact List.mem_filter.mpr ⟨by simpa [allT] using hh, List.all_eq_true.mpr (fun p hp => by
                  have hp0 := (List.mem_filter.mp hp).1
                  have hne : p ≠ u := fun e => by
                    have hppc := beq_iff_eq.mp (List.mem_filter.mp hp).2
                    have hupc' := beq_iff_eq.mp hupc
                    rw [e] at hppc; omega
                  have hnc := hN_ac p (List.mem_filter.mp hp0).1 u (List.mem_filter.mp hu0).1 hne
                  simp [(Bool.or_eq_false_iff.mp hnc).1])⟩
              cases hTr : T with
              | nil => simp [hTr]
              | cons t1 rs =>
                cases rs with
                | nil => simp
                | cons t2 qs =>
                  exfalso
                  have hndT' : (t1 :: t2 :: qs).Nodup := hTr ▸ (hN0_nd.filter _)
                  have ht1m : t1 ∈ T := by rw [hTr]; simp
                  have ht2m : t2 ∈ T := by rw [hTr]; simp
                  have hne12 : t1 ≠ t2 := fun e => (List.nodup_cons.mp hndT').1 (by simp [e])
                  have ht1_in : t1 ∈ allT := (List.mem_filter.mp (hsub_t t1 ht1m)).1
                  have ht2_in : t2 ∈ allT := (List.mem_filter.mp (hsub_t t2 ht2m)).1
                  have h1p : (([6, 10, 12, 18, 20, 24] : List Nat).filter (fun p => !isSub p t1 && !isSub p t2)).length ≤ 1 := by
                    have hc : allT.all (fun a => allT.all (fun b => (a == b) ||
                      decide ((([6, 10, 12, 18, 20, 24] : List Nat).filter (fun p => !isSub p a && !isSub p b)).length ≤ 1))) = true := by decide
                    have hh := List.all_eq_true.mp (List.all_eq_true.mp hc t1 ht1_in) t2 ht2_in
                    simp [hne12] at hh; exact hh
                  have hsub_p : ∀ p ∈ P, p ∈ ([6, 10, 12, 18, 20, 24] : List Nat).filter (fun p => !isSub p t1 && !isSub p t2) := fun p hp => by
                    have ⟨hp0, hpc⟩ := List.mem_filter.mp hp
                    have ⟨h1, h2, h0⟩ := hN0_b p hp0
                    have hc : (List.range' 2 29).all (fun u => u.testBit 0 || !(popCount7 u == 2) || decide (u ∈ ([6, 10, 12, 18, 20, 24] : List Nat))) = true := by decide
                    have hh := List.all_eq_true.mp hc p (List.mem_range'.mpr ⟨p - 2, by omega, by omega⟩)
                    simp [h0, hpc] at hh
                    have hppc' := beq_iff_eq.mp hpc
                    have hns1 := (Bool.or_eq_false_iff.mp (hN_ac p (List.mem_filter.mp hp0).1 t1 (List.mem_filter.mp (List.mem_filter.mp ht1m).1).1 (fun e => by have := beq_iff_eq.mp (List.mem_filter.mp ht1m).2; rw [← e] at this; omega))).1
                    have hns2 := (Bool.or_eq_false_iff.mp (hN_ac p (List.mem_filter.mp hp0).1 t2 (List.mem_filter.mp (List.mem_filter.mp ht2m).1).1 (fun e => by have := beq_iff_eq.mp (List.mem_filter.mp ht2m).2; rw [← e] at this; omega))).1
                    exact List.mem_filter.mpr ⟨by simpa using hh, by simp [hns1, hns2]⟩
                  have hle := list_len_le_of_nodup_subset P _ (hN0_nd.filter _) hsub_p
                  have h1p' : P.length ≤ 1 := Nat.le_trans hle h1p
                  omega
            rw [hTf] at hT_le2
            exact Nat.le_trans (Nat.add_le_add (by omega : P.length ≤ 4) hT_le2) (by decide : 4 + 2 ≤ 6)
      -- With P.length >= 4, popCount7 orN0 = 4 => M_ab = 0, AND at least 3 of {15,23,27,29} are killed in M_dj!
      -- Even simpler: P.length <= 6 and T.length <= 2 => 5P + 3T <= 30, and 15 + 30 + 0 + (50 - 3*6 = 32)?
      -- Check: 50 - 3*(P+T) + 5P + 3T = 50 + 2P <= 62; for P=6, T=0, ALL 4 triples {15,23,27,29} are killed (12) + 6 pairs (18) = 30 -> M_dj <= 20!
      have hM_dj_P4 : sumW7 M_dj ≤ 30 := by
        let poolP := mPool.filter (fun m => P.all (fun p => !isSub p m))
        have hsub_pp : ∀ m ∈ M_dj, m ∈ poolP := fun m hm =>
          List.mem_filter.mpr ⟨hm_in_pool m (List.mem_filter.mp hm).1,
            List.all_eq_true.mpr (fun p hp => by simp [hM_dj_av m hm p (List.mem_filter.mp hp).1])⟩
        have hle_pp := sumW7_sublist_le M_dj poolP hM_dj_nd hsub_pp
        -- Every m in poolP has popCount7 m <= 3 (or misses >= 1 pair), wait: if |P| >= 4,
        -- NO element of {15, 23, 27, 29} can avoid all 4 pairs (each triple contains 3 pairs, and 3+4 > 6)!
        have hno4 : ∀ m ∈ poolP, popCount7 m ≤ 3 := fun m hm => by
          have ⟨hmp, hall⟩ := List.mem_filter.mp hm
          let hallP : List Nat := [6, 10, 12, 18, 20, 24]
          by_cases h4 : popCount7 m = 4
          · exfalso
            have h3 : (hallP.filter (fun p => !isSub p m)).length ≤ 3 := by
              have hchk : mPool.all (fun u => !(popCount7 u == 4) ||
                decide ((([6, 10, 12, 18, 20, 24] : List Nat).filter (fun p => !isSub p u)).length ≤ 3)) = true := by decide
              have hh := List.all_eq_true.mp hchk m hmp
              simp [h4] at hh; exact hh
            have hsub_p : ∀ p ∈ P, p ∈ ([6, 10, 12, 18, 20, 24] : List Nat).filter (fun p => !isSub p m) := fun p hp => by
              have ⟨hp0, hpc⟩ := List.mem_filter.mp hp
              have ⟨h1, h2, h0⟩ := hN0_b p hp0
              have hc : (List.range' 2 29).all (fun u => u.testBit 0 || !(popCount7 u == 2) || decide (u ∈ ([6, 10, 12, 18, 20, 24] : List Nat))) = true := by decide
              have hh := List.all_eq_true.mp hc p (List.mem_range'.mpr ⟨p - 2, by omega, by omega⟩)
              simp [h0, hpc] at hh
              exact List.mem_filter.mpr ⟨by simpa using hh, List.all_eq_true.mp hall p hp⟩
            have hle := list_len_le_of_nodup_subset P (hallP.filter (fun p => !isSub p m)) (hN0_nd.filter _) hsub_p
            exact Nat.not_lt.mpr (Nat.le_trans hle h3) (by omega)
          · have hle4 : popCount7 m ≤ 4 := by
              have hchk : mPool.all (fun u => decide (popCount7 u ≤ 4)) = true := by decide
              exact decide_eq_true_eq.mp (List.all_eq_true.mp hchk m hmp)
            omega
        -- Remaining in mPool with popCount7 <= 3 has weight 4*5 + 6*3 = 38; minus >= 4 killed pairs (4*3 = 12) => <= 26!
        let m3 := mPool.filter (fun m => decide (popCount7 m ≤ 3))
        let killedP := P.map (fun p => 1 ||| p)
        have hkp_nd : killedP.Nodup := map_nodup_of_inj (hN0_nd.filter _) (fun u hu v hv he => by
          have hu0 := (hN0_b u (List.mem_filter.mp hu).1).2.2
          have hv0 := (hN0_b v (List.mem_filter.mp hv).1).2.2
          apply Nat.eq_of_testBit_eq; intro j
          cases j with
          | zero => rw [hu0, hv0]
          | succ k =>
            have := congrArg (fun z => z.testBit (k + 1)) he
            have h10 : (1 : Nat).testBit (k + 1) = false := Nat.testBit_lt_two_pow (by
              have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
              have h2 : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ 2 k
              change 1 < 2 ^ (k + 1); omega)
            rw [Nat.testBit_or, Nat.testBit_or, h10, Bool.false_or, Bool.false_or] at this
            exact this)
        have hkp_in : ∀ k ∈ killedP, k ∈ m3 := fun k hk => by
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hk
          have ⟨hp0, hpc⟩ := List.mem_filter.mp hp
          have ⟨h1, h2, h0⟩ := hN0_b p hp0
          have hc : (List.range' 2 29).all (fun u => u.testBit 0 || !(popCount7 u == 2) || decide ((1 ||| u) ∈ m3)) = true := by decide
          have hh := List.all_eq_true.mp hc p (List.mem_range'.mpr ⟨p - 2, by omega, by omega⟩)
          simp [h0, hpc] at hh; exact hh
        have hdj_in : ∀ m ∈ M_dj, m ∈ m3 := fun m hm =>
          List.mem_filter.mpr ⟨hm_in_pool m (List.mem_filter.mp hm).1, decide_eq_true (hno4 m (hsub_pp m hm))⟩
        have hdisj : ∀ m ∈ M_dj, ∀ k ∈ killedP, m ≠ k := fun m hm k hk e => by
          subst e; obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hk
          have hns := hM_dj_av (1 ||| p) hm p (List.mem_filter.mp hp).1
          have hs' : isSub p (1 ||| p) = true := by
            rw [isSub_iff_and]; apply Nat.eq_of_testBit_eq; intro j
            rw [Nat.testBit_and, Nat.testBit_or]; cases p.testBit j <;> simp
          rw [hs'] at hns; cases hns
        have hle_m3 := sumW7_sublist_le (M_dj ++ killedP) m3 (List.nodup_append.mpr ⟨hM_dj_nd, hkp_nd, hdisj⟩)
          (fun z hz => by rcases List.mem_append.mp hz with h | h; exact hdj_in z h; exact hkp_in z h)
        have hsum_m3 : sumW7 m3 = 38 := by decide
        have happ : sumW7 (M_dj ++ killedP) = sumW7 M_dj + sumW7 killedP := by
          induction M_dj with
          | nil => simp [sumW7]
          | cons a rs ih => simp [sumW7, ih]; omega
        have hkp_w : sumW7 killedP = 3 * P.length := by
          have haux : ∀ xs : List Nat, (∀ p ∈ xs, p ∈ P) → sumW7 (xs.map (fun p => 1 ||| p)) = 3 * xs.length := by
            intro xs; induction xs with
            | nil => intro _; simp [sumW7]
            | cons p rs ih =>
              intro hm'
              have hp := hm' p List.mem_cons_self
              have ⟨hp0, hpc⟩ := List.mem_filter.mp hp
              have ⟨h1, h2, h0⟩ := hN0_b p hp0
              have hc : (List.range' 2 29).all (fun u => u.testBit 0 || !(popCount7 u == 2) || (sumW7 [1 ||| u] == 3)) = true := by decide
              have hh := List.all_eq_true.mp hc p (List.mem_range'.mpr ⟨p - 2, by omega, by omega⟩)
              simp [h0, hpc] at hh
              have hw : (match popCount7 (1 ||| p) with | 1 => 15 | 2 => 5 | 3 => 3 | 4 => 3 | 5 => 5 | 6 => 15 | _ => 0) = 3 := by
                exact hh
              have hr := ih (fun z hz => hm' z (List.mem_cons_of_mem p hz))
              simp only [List.map_cons, sumW7]
              have hw' : w7 (1 ||| p) = 3 := hw
              rw [hw']; simp only [List.length_cons]; omega
          exact haux P (fun _ h => h)
        omega
      -- And M_ab = 0 since |P| >= 4 forces popCount7 orN0 = 4!
      have hMab0 : sumW7 M_ab = 0 := by
        have h4 : popCount7 orN0 = 4 := by
          have hsub30 : isSub orN0 30 = true := orAll_isSub N0 30 (fun z hz => by
            have ⟨h1, h2, h0⟩ := hN0_b z hz
            have hall : (List.range' 2 29).all (fun t => t.testBit 0 || isSub t 30) = true := by decide
            have hh := List.all_eq_true.mp hall z (List.mem_range'.mpr ⟨z - 2, by omega, by omega⟩)
            simp [h0] at hh; exact hh)
          have hle30 : orN0 ≤ 30 := by
            have := (isSub_iff_and orN0 30).mp hsub30
            have := Nat.and_le_right (n := orN0) (m := 30); omega
          let hallP : List Nat := [6, 10, 12, 18, 20, 24]
          by_cases he4 : popCount7 orN0 = 4; exact he4
          exfalso
          have hle3 : popCount7 orN0 ≤ 3 := by
            have hc : (List.range 31).all (fun t => !isSub t 30 || decide (popCount7 t ≤ 4)) = true := by decide
            have hh := List.all_eq_true.mp hc orN0 (List.mem_range.mpr (by omega))
            simp [hsub30] at hh; omega
          have hc3 : (List.range 31).all (fun u => !isSub u 30 || !decide (popCount7 u ≤ 3) ||
            decide ((([6, 10, 12, 18, 20, 24] : List Nat).filter (fun p => isSub p u)).length ≤ 3)) = true := by decide
          have hh3 := List.all_eq_true.mp hc3 orN0 (List.mem_range.mpr (by omega))
          simp [hsub30, hle3] at hh3
          have hsub_p : ∀ p ∈ P, p ∈ hallP.filter (fun p => isSub p orN0) := fun p hp => by
            have ⟨hp0, hpc⟩ := List.mem_filter.mp hp
            have ⟨h1, h2, h0⟩ := hN0_b p hp0
            have hc : (List.range' 2 29).all (fun u => u.testBit 0 || !(popCount7 u == 2) || decide (u ∈ ([6, 10, 12, 18, 20, 24] : List Nat))) = true := by decide
            have hh := List.all_eq_true.mp hc p (List.mem_range'.mpr ⟨p - 2, by omega, by omega⟩)
            simp [h0, hpc] at hh
            exact List.mem_filter.mpr ⟨by simpa [hallP] using hh, mem_isSub_orAll N0 hp0⟩
          have hle := list_len_le_of_nodup_subset P (hallP.filter (fun p => isSub p orN0)) (hN0_nd.filter _) hsub_p
          have hh3' : (hallP.filter (fun p => isSub p orN0)).length ≤ 3 := hh3
          omega
        have hb := hM_ab_b 4 h4; simpa using hb
      omega
  · -- s = 1: P.length <= 3, T.length <= 1, M_ab <= 3, M_dj + 3(P+T) <= 27
    have hP_le3 : P.length ≤ 3 := by
      cases hSf : S with
      | nil => simp [hSf] at hs
      | cons s0 _ =>
        have hs0 : s0 ∈ S := by rw [hSf]; exact List.mem_cons_self
        have hs0_in := hS_in s0 hs0
        let hallP : List Nat := [6, 10, 12, 18, 20, 24]
        have hc : sings.all (fun s => decide ((([6, 10, 12, 18, 20, 24] : List Nat).filter (fun p => !isSub s p)).length = 3)) = true := by decide
        have h3 := decide_eq_true_eq.mp (List.all_eq_true.mp hc s0 hs0_in)
        have hsub_p : ∀ p ∈ P, p ∈ hallP.filter (fun p => !isSub s0 p) := fun p hp => by
          have ⟨hp0, hpc⟩ := List.mem_filter.mp hp
          have ⟨h1, h2, h0⟩ := hN0_b p hp0
          have hc2 : (List.range' 2 29).all (fun u => u.testBit 0 || !(popCount7 u == 2) || decide (u ∈ ([6, 10, 12, 18, 20, 24] : List Nat))) = true := by decide
          have hh := List.all_eq_true.mp hc2 p (List.mem_range'.mpr ⟨p - 2, by omega, by omega⟩)
          simp [h0, hpc] at hh
          have hne : s0 ≠ p := fun e => by
            have hspc := beq_iff_eq.mp (List.mem_filter.mp hs0).2
            have hppc := beq_iff_eq.mp hpc
            rw [e] at hspc; omega
          have hnc := hN_ac s0 (List.mem_filter.mp (List.mem_filter.mp hs0).1).1 p (List.mem_filter.mp hp0).1 hne
          exact List.mem_filter.mpr ⟨by simpa [hallP] using hh, by simp [(Bool.or_eq_false_iff.mp hnc).1]⟩
        have hle := list_len_le_of_nodup_subset P (hallP.filter (fun p => !isSub s0 p)) (hN0_nd.filter _) hsub_p
        have h3' : (hallP.filter (fun p => !isSub s0 p)).length = 3 := h3
        omega
    have hMab3 : sumW7 M_ab ≤ 3 := by
      have h3 := hor_ge3_of_PT (by have : 2 ≤ N0.length := hN0_ge2; omega)
      have hb := hM_ab_b (popCount7 orN0) rfl
      by_cases h4 : popCount7 orN0 = 4
      · simp [h4] at hb; omega
      · have h3' : popCount7 orN0 = 3 := by
          have hsub30 : isSub orN0 30 = true := orAll_isSub N0 30 (fun z hz => by
            have ⟨h1, h2, h0⟩ := hN0_b z hz
            have hall : (List.range' 2 29).all (fun t => t.testBit 0 || isSub t 30) = true := by decide
            have hh := List.all_eq_true.mp hall z (List.mem_range'.mpr ⟨z - 2, by omega, by omega⟩)
            simp [h0] at hh; exact hh)
          have hle30 : orN0 ≤ 30 := by
            have := (isSub_iff_and orN0 30).mp hsub30
            have := Nat.and_le_right (n := orN0) (m := 30); omega
          have hle4 : popCount7 orN0 ≤ 4 := by
            have hall : (List.range 31).all (fun t => !isSub t 30 || decide (popCount7 t ≤ 4)) = true := by decide
            have hh := List.all_eq_true.mp hall orN0 (List.mem_range.mpr (by omega))
            simp [hsub30] at hh; exact hh
          omega
        simp [h3'] at hb; exact hb
    simp only [hs] at hM_dj_PT; omega
  · -- s = 2: M_ab <= 9, M_dj <= 13, if P = 0 => 30 + 9 + 13 = 52; if P >= 1 => P <= 1, T = 0, M_ab = 0 => 35 + 13 = 48
    have hMab9 : sumW7 M_ab ≤ 9 := by
      have hb := hM_ab_b (popCount7 orN0) rfl
      by_cases h4 : popCount7 orN0 = 4
      · simp [h4] at hb; omega
      · by_cases h3 : popCount7 orN0 = 3 <;> simp [h4, h3] at hb <;> omega
    simp only [hs] at hM_dj_S hM_dj_PT
    by_cases hPT0 : P.length + T.length = 0
    · omega
    · have hP_le1 : P.length ≤ 1 := by
        let hallP : List Nat := [6, 10, 12, 18, 20, 24]
        have hsub_p : ∀ p ∈ P, p ∈ hallP.filter (fun p => S.all (fun s => !isSub s p)) := fun p hp => by
          have ⟨hp0, hpc⟩ := List.mem_filter.mp hp
          have ⟨h1, h2, h0⟩ := hN0_b p hp0
          have hc2 : (List.range' 2 29).all (fun u => u.testBit 0 || !(popCount7 u == 2) || decide (u ∈ hallP)) = true := by decide
          have hh := List.all_eq_true.mp hc2 p (List.mem_range'.mpr ⟨p - 2, by omega, by omega⟩)
          simp [h0, hpc] at hh
          refine List.mem_filter.mpr ⟨hh, List.all_eq_true.mpr (fun s hs' => ?_)⟩
          have hne : s ≠ p := fun e => by
            have hspc := beq_iff_eq.mp (List.mem_filter.mp hs').2
            have hppc := beq_iff_eq.mp hpc
            rw [e] at hspc; omega
          have hnc := hN_ac s (List.mem_filter.mp (List.mem_filter.mp hs').1).1 p (List.mem_filter.mp hp0).1 hne
          simp [(Bool.or_eq_false_iff.mp hnc).1]
        have hS2 : ∃ s1 s2, S = [s1, s2] ∧ s1 ∈ sings ∧ s2 ∈ sings ∧ s1 ≠ s2 := by
          cases hSf : S with
          | nil => simp [hSf] at hs
          | cons a rs =>
            cases rs with
            | nil => simp [hSf] at hs
            | cons b qs =>
              cases qs with
              | nil =>
                have hnd' : ([a, b] : List Nat).Nodup := hSf ▸ (hN0_nd.filter _)
                exact ⟨a, b, rfl, hS_in a (by rw [hSf]; simp), hS_in b (by rw [hSf]; simp),
                  fun e => (List.nodup_cons.mp hnd').1 (by simp [e])⟩
              | cons _ _ => simp [hSf] at hs
        obtain ⟨s1, s2, hSeq, hs1, hs2, hne⟩ := hS2
        have h1 : (hallP.filter (fun p => !isSub s1 p && !isSub s2 p)).length ≤ 1 := by
          have hc : sings.all (fun a => sings.all (fun b => (a == b) ||
            decide ((hallP.filter (fun p => !isSub a p && !isSub b p)).length ≤ 1))) = true := by decide
          have hh := List.all_eq_true.mp (List.all_eq_true.mp hc s1 hs1) s2 hs2
          simp [hne] at hh; exact hh
        have := list_len_le_of_nodup_subset P (hallP.filter (fun p => !isSub s1 p && !isSub s2 p)) (hN0_nd.filter _)
          (fun p hp => by
            have hh := hsub_p p hp
            rw [hSeq] at hh
            have ⟨hp_in, hall⟩ := List.mem_filter.mp hh
            have h1 := List.all_eq_true.mp hall s1 (by simp)
            have h2 := List.all_eq_true.mp hall s2 (by simp)
            exact List.mem_filter.mpr ⟨hp_in, by simp [h1, h2]⟩)
        omega
      have hT0 : T.length = 0 := by
        cases hTf : T with
        | nil => rfl
        | cons t _ =>
          exfalso
          have ht0 := (List.mem_filter.mp (by rw [hTf]; exact List.mem_cons_self : t ∈ T)).1
          have htpc := beq_iff_eq.mp (List.mem_filter.mp (by rw [hTf]; exact List.mem_cons_self : t ∈ T)).2
          have hS2 : ∃ s1 s2, S = [s1, s2] ∧ s1 ∈ sings ∧ s2 ∈ sings ∧ s1 ≠ s2 := by
            cases hSf : S with
            | nil => simp [hSf] at hs
            | cons a rs =>
              cases rs with
              | nil => simp [hSf] at hs
              | cons b qs =>
                cases qs with
                | nil =>
                  have hnd' : ([a, b] : List Nat).Nodup := hSf ▸ (hN0_nd.filter _)
                  exact ⟨a, b, rfl, hS_in a (by rw [hSf]; simp), hS_in b (by rw [hSf]; simp),
                    fun e => (List.nodup_cons.mp hnd').1 (by simp [e])⟩
                | cons _ _ => simp [hSf] at hs
          obtain ⟨s1, s2, hSeq, hs1, hs2, hne⟩ := hS2
          have ⟨h1, h2, h0⟩ := hN0_b t ht0
          have hne30 : t ≠ 30 := fun e => h30_not (e ▸ ht0)
          have hc : (List.range' 2 28).all (fun u => u.testBit 0 || !(popCount7 u == 3) ||
            sings.all (fun a => sings.all (fun b => (a == b) || isSub a u || isSub b u))) = true := by decide
          have hh := List.all_eq_true.mp hc t (List.mem_range'.mpr ⟨t - 2, by omega, by omega⟩)
          simp [h0, htpc] at hh
          have hh2 := hh s1 hs1 s2 hs2
          simp [hne] at hh2
          rcases hh2 with hsa | hsb
          · have hsm : s1 ∈ S := by rw [hSeq]; simp
            have hne' : s1 ≠ t := fun e => by subst e; have := beq_iff_eq.mp (List.mem_filter.mp hsm).2; omega
            have hnc := hN_ac s1 (List.mem_filter.mp (List.mem_filter.mp hsm).1).1 t (List.mem_filter.mp ht0).1 hne'
            simp [isComp, hsa] at hnc
          · have hsm : s2 ∈ S := by rw [hSeq]; simp
            have hne' : s2 ≠ t := fun e => by subst e; have := beq_iff_eq.mp (List.mem_filter.mp hsm).2; omega
            have hnc := hN_ac s2 (List.mem_filter.mp (List.mem_filter.mp hsm).1).1 t (List.mem_filter.mp ht0).1 hne'
            simp [isComp, hsb] at hnc
      have hMab0 : sumW7 M_ab = 0 := by
        have h4 : popCount7 orN0 = 4 := by
          have hS2 : ∃ s1 s2, S = [s1, s2] ∧ s1 ∈ sings ∧ s2 ∈ sings ∧ s1 ≠ s2 := by
            cases hSf : S with
            | nil => simp [hSf] at hs
            | cons a rs =>
              cases rs with
              | nil => simp [hSf] at hs
              | cons b qs =>
                cases qs with
                | nil =>
                  have hnd' : ([a, b] : List Nat).Nodup := hSf ▸ (hN0_nd.filter _)
                  exact ⟨a, b, rfl, hS_in a (by rw [hSf]; simp), hS_in b (by rw [hSf]; simp),
                    fun e => (List.nodup_cons.mp hnd').1 (by simp [e])⟩
                | cons _ _ => simp [hSf] at hs
          obtain ⟨s1, s2, hSeq, hs1, hs2, hne⟩ := hS2
          have hPne : P ≠ [] := fun e => by simp [e, hT0] at hPT0
          cases hPf : P with
          | nil => exact absurd hPf hPne
          | cons p _ =>
            have hp0 := (List.mem_filter.mp (by rw [hPf]; exact List.mem_cons_self : p ∈ P)).1
            have hppc := beq_iff_eq.mp (List.mem_filter.mp (by rw [hPf]; exact List.mem_cons_self : p ∈ P)).2
            have hns1 : isSub s1 p = false := by
              have hsm : s1 ∈ S := by rw [hSeq]; simp
              have hne' : s1 ≠ p := fun e => by subst e; have := beq_iff_eq.mp (List.mem_filter.mp hsm).2; omega
              exact (Bool.or_eq_false_iff.mp (hN_ac s1 (List.mem_filter.mp (List.mem_filter.mp hsm).1).1 p (List.mem_filter.mp hp0).1 hne')).1
            have hns2 : isSub s2 p = false := by
              have hsm : s2 ∈ S := by rw [hSeq]; simp
              have hne' : s2 ≠ p := fun e => by subst e; have := beq_iff_eq.mp (List.mem_filter.mp hsm).2; omega
              exact (Bool.or_eq_false_iff.mp (hN_ac s2 (List.mem_filter.mp (List.mem_filter.mp hsm).1).1 p (List.mem_filter.mp hp0).1 hne')).1
            have ⟨hp1, hp2, hp_b0⟩ := hN0_b p hp0
            have hor_eq : s1 ||| s2 ||| p = 30 := by
              have hc : sings.all (fun a => sings.all (fun b => (a == b) ||
                (List.range' 2 29).all (fun u => u.testBit 0 || !(popCount7 u == 2) ||
                  isSub a u || isSub b u || ((a ||| b ||| u) == 30)))) = true := by decide
              have hh := List.all_eq_true.mp (List.all_eq_true.mp hc s1 hs1) s2 hs2
              simp [hne] at hh
              have hh2 := hh p hp1 (by omega)
              have hpm : p % 2 = 0 := by have := Nat.testBit_zero p; rw [hp_b0] at this; simpa using this.symm
              simp [hp_b0, hppc, hns1, hns2, hpm] at hh2; exact hh2
            have hs30 : isSub orN0 30 = true := orAll_isSub N0 30 (fun z hz => by
              have ⟨h1, h2, h0⟩ := hN0_b z hz
              have hall : (List.range' 2 29).all (fun t => t.testBit 0 || isSub t 30) = true := by decide
              have hh := List.all_eq_true.mp hall z (List.mem_range'.mpr ⟨z - 2, by omega, by omega⟩)
              simp [h0] at hh; exact hh)
            have h30_sub : isSub 30 orN0 = true := by
              rw [← hor_eq]
              have h1 := mem_isSub_orAll N0 (List.mem_filter.mp (by rw [hSeq]; simp : s1 ∈ S)).1
              have h2 := mem_isSub_orAll N0 (List.mem_filter.mp (by rw [hSeq]; simp : s2 ∈ S)).1
              have h3 := mem_isSub_orAll N0 hp0
              rw [isSub_iff_and] at h1 h2 h3 ⊢
              apply Nat.eq_of_testBit_eq; intro j
              have h1j := congrArg (fun z => z.testBit j) h1
              have h2j := congrArg (fun z => z.testBit j) h2
              have h3j := congrArg (fun z => z.testBit j) h3
              rw [Nat.testBit_and] at h1j h2j h3j ⊢
              rw [Nat.testBit_or, Nat.testBit_or]
              cases hs1j : s1.testBit j <;> cases hs2j : s2.testBit j <;> cases hpj : p.testBit j <;>
                simp_all [orN0]
            have : orN0 = 30 := isSub_antisymm hs30 h30_sub
            rw [this]; decide
        have hb := hM_ab_b 4 h4; simpa using hb
      omega
  · -- s = 3: P = T = 0, M_ab <= 3, M_dj <= 5 => 15 + 45 + 3 + 5 = 68 <= 75!
    have hMab3 : sumW7 M_ab ≤ 3 := by
      have h3 : 3 ≤ popCount7 orN0 := by
        have hsub30 : isSub orN0 30 = true := orAll_isSub N0 30 (fun z hz => by
          have ⟨h1, h2, h0⟩ := hN0_b z hz
          have hall : (List.range' 2 29).all (fun t => t.testBit 0 || isSub t 30) = true := by decide
          have hh := List.all_eq_true.mp hall z (List.mem_range'.mpr ⟨z - 2, by omega, by omega⟩)
          simp [h0] at hh; exact hh)
        have hle30 : orN0 ≤ 30 := by
          have := (isSub_iff_and orN0 30).mp hsub30
          have := Nat.and_le_right (n := orN0) (m := 30); omega
        by_cases hlt3 : popCount7 orN0 ≤ 2
        · exfalso
          have hc : (List.range 31).all (fun u => !isSub u 30 || !decide (popCount7 u ≤ 2) ||
            decide ((sings.filter (fun s => isSub s u)).length ≤ 2)) = true := by decide
          have hh := List.all_eq_true.mp hc orN0 (List.mem_range.mpr (by omega))
          simp [hsub30, hlt3] at hh
          have hsub_s : ∀ s ∈ S, s ∈ sings.filter (fun s => isSub s orN0) := fun s hs' =>
            List.mem_filter.mpr ⟨hS_in s hs', mem_isSub_orAll N0 (List.mem_filter.mp hs').1⟩
          have := list_len_le_of_nodup_subset S _ (hN0_nd.filter _) hsub_s; omega
        · omega
      have hb := hM_ab_b (popCount7 orN0) rfl
      by_cases h4 : popCount7 orN0 = 4
      · simp [h4] at hb; omega
      · have h3' : popCount7 orN0 = 3 := by
          have hsub30 : isSub orN0 30 = true := orAll_isSub N0 30 (fun z hz => by
            have ⟨h1, h2, h0⟩ := hN0_b z hz
            have hall : (List.range' 2 29).all (fun t => t.testBit 0 || isSub t 30) = true := by decide
            have hh := List.all_eq_true.mp hall z (List.mem_range'.mpr ⟨z - 2, by omega, by omega⟩)
            simp [h0] at hh; exact hh)
          have hle30 : orN0 ≤ 30 := by
            have := (isSub_iff_and orN0 30).mp hsub30
            have := Nat.and_le_right (n := orN0) (m := 30); omega
          have hle4 : popCount7 orN0 ≤ 4 := by
            have hall : (List.range 31).all (fun t => !isSub t 30 || decide (popCount7 t ≤ 4)) = true := by decide
            have hh := List.all_eq_true.mp hall orN0 (List.mem_range.mpr (by omega))
            simp [hsub30] at hh; exact hh
          omega
        simp [h3'] at hb; exact hb
    simp only [hs] at hM_dj_S hM_dj_PT; omega
  · -- s = 4: M_dj = 0, M_ab = 0 => 15 + 60 = 75!
    have hMab0 : sumW7 M_ab = 0 := by
      have h4 : popCount7 orN0 = 4 := by
        have hsub30 : isSub orN0 30 = true := orAll_isSub N0 30 (fun z hz => by
          have ⟨h1, h2, h0⟩ := hN0_b z hz
          have hall : (List.range' 2 29).all (fun t => t.testBit 0 || isSub t 30) = true := by decide
          have hh := List.all_eq_true.mp hall z (List.mem_range'.mpr ⟨z - 2, by omega, by omega⟩)
          simp [h0] at hh; exact hh)
        have hle30 : orN0 ≤ 30 := by
          have := (isSub_iff_and orN0 30).mp hsub30
          have := Nat.and_le_right (n := orN0) (m := 30); omega
        by_cases he4 : popCount7 orN0 = 4; exact he4
        exfalso
        have hle3 : popCount7 orN0 ≤ 3 := by
          have hc : (List.range 31).all (fun t => !isSub t 30 || decide (popCount7 t ≤ 4)) = true := by decide
          have hh := List.all_eq_true.mp hc orN0 (List.mem_range.mpr (by omega))
          simp [hsub30] at hh; omega
        have hc : (List.range 31).all (fun u => !isSub u 30 || !decide (popCount7 u ≤ 3) ||
          decide ((sings.filter (fun s => isSub s u)).length ≤ 3)) = true := by decide
        have hh := List.all_eq_true.mp hc orN0 (List.mem_range.mpr (by omega))
        simp [hsub30, hle3] at hh
        have hsub_s : ∀ s ∈ S, s ∈ sings.filter (fun s => isSub s orN0) := fun s hs' =>
          List.mem_filter.mpr ⟨hS_in s hs', mem_isSub_orAll N0 (List.mem_filter.mp hs').1⟩
        have := list_len_le_of_nodup_subset S _ (hN0_nd.filter _) hsub_s; omega
      have hb := hM_ab_b 4 h4; simpa using hb
    simp only [hs] at hM_dj_S hM_dj_PT; omega

end R4Exact
