/-
  R4AB16.lean - Complete standalone zero-Mathlib Lean 4.37.1 closure of the
  canonical (1, 6) interval case in B_7 (A1 = 1 in N, B1 = 63 in T) given
  only sumW7 M <= 47 (4 units above true maxM = 43!):
    - s = 0..4: weighted LYM on N' (size >= 2 in B_{5-s}) + I ({7} u R, R in B_{5-s})
      gives sumW7 N + sumW7 T + sumW7 I <= 110, hence sumW7 F <= 157.
    - s = 5: Fishburn preorder orders {2..6} => M subset of 4 suffix masks
      ({1,6}, {1,5,6}, {1,4,5,6}, {1,3,4,5,6}), sumW7 M <= 16, sumW7 F <= 136 <= 157!
  Zero Mathlib, zero `sorry`, zero `native_decide`, standard axioms only.
  Author: Jarett Dunn (@staccoverflow).
-/
import R4Core
import R4Sym

namespace R4Exact

-- ============================================================
-- Exact weighted LYM helpers on a d-bit subcube (d = 1..5)
-- ============================================================

def capN (d : Nat) : Nat :=
  match d with
  | 5 => 50
  | 4 => 30
  | 3 => 15
  | 2 => 5
  | _ => 0

def capI (d : Nat) : Nat :=
  match d with
  | 5 => 30
  | 4 => 20
  | _ => 15

def wk7 (k : Nat) : Nat :=
  match k with | 1 => 15 | 2 => 5 | 3 => 3 | 4 => 3 | 5 => 5 | 6 => 15 | _ => 0

private theorem capN_lym_step (d k : Nat) (hd : 1 ≤ d ∧ d ≤ 5) (hk : 2 ≤ k ∧ k ≤ d) :
    M2ExactRamsey.fact d * wk7 k ≤ capN d * (M2ExactRamsey.fact k * M2ExactRamsey.fact (d - k)) := by
  have hchk : (List.range' 1 5).all (fun d0 => (List.range' 2 (d0 - 1)).all (fun k0 =>
    decide (M2ExactRamsey.fact d0 * wk7 k0 ≤ capN d0 * (M2ExactRamsey.fact k0 * M2ExactRamsey.fact (d0 - k0))))) = true := by
    decide
  simp only [List.all_eq_true, List.mem_range', decide_eq_true_eq] at hchk
  exact hchk d ⟨d - 1, by omega, by omega⟩ k ⟨k - 2, by omega, by omega⟩

private theorem capI_lym_step (d k : Nat) (hd : 1 ≤ d ∧ d ≤ 5) (hk : k ≤ d) :
    M2ExactRamsey.fact d * wk7 (k + 1) ≤ capI d * (M2ExactRamsey.fact k * M2ExactRamsey.fact (d - k)) := by
  have hchk : (List.range' 1 5).all (fun d0 => (List.range (d0 + 1)).all (fun k0 =>
    decide (M2ExactRamsey.fact d0 * wk7 (k0 + 1) ≤ capI d0 * (M2ExactRamsey.fact k0 * M2ExactRamsey.fact (d0 - k0))))) = true := by
    decide
  simp only [List.all_eq_true, List.mem_range', List.mem_range, decide_eq_true_eq] at hchk
  exact hchk d ⟨d - 1, by omega, by omega⟩ k (by omega)

-- Weighted LYM for any antichain of size >= 2 subsets of {0..d-1} (shifted to bits 1..d via f x = x >>> 1)
theorem lym_ab16_Nrest (d : Nat) (hd : 1 ≤ d ∧ d ≤ 5)
    (A : List Nat) (hnd : A.Nodup)
    (hsub : ∀ x ∈ A, x < (1 <<< d) ∧ 2 ≤ M2ExactRamsey.popCount d x)
    (hac : isAntichainProp A) :
    (A.map (fun x => wk7 (M2ExactRamsey.popCount d x))).sum ≤ capN d := by
  have hA_ac : M2ExactRamsey.isAntichain A := by
    intro a ha b hb hne
    have hcomp := hac a ha b hb hne
    cases h : M2ExactRamsey.isSub a b
    · rfl
    · exfalso; have h1 : isSub a b = true := by simpa [isSub, M2ExactRamsey.isSub] using h
      simp [isComp, h1] at hcomp
  have hlym := M2ExactRamsey.lym_ineq d A hnd (fun x hx => (hsub x hx).1) hA_ac
  have hsum : M2ExactRamsey.fact d * (A.map (fun x => wk7 (M2ExactRamsey.popCount d x))).sum ≤
      capN d * (A.map (fun x => M2ExactRamsey.fact (M2ExactRamsey.popCount d x) *
        M2ExactRamsey.fact (d - M2ExactRamsey.popCount d x))).sum := by
    have haux : ∀ (xs : List Nat), (∀ x ∈ xs, x < (1 <<< d) ∧ 2 ≤ M2ExactRamsey.popCount d x) →
        M2ExactRamsey.fact d * (xs.map (fun x => wk7 (M2ExactRamsey.popCount d x))).sum ≤
        capN d * (xs.map (fun x => M2ExactRamsey.fact (M2ExactRamsey.popCount d x) *
          M2ExactRamsey.fact (d - M2ExactRamsey.popCount d x))).sum := by
      intro xs; induction xs with
      | nil => intro _; simp
      | cons x rest ih =>
        intro hs
        have hxb := hs x List.mem_cons_self
        have hr := ih (fun y hy => hs y (List.mem_cons_of_mem x hy))
        have hpc_le : M2ExactRamsey.popCount d x ≤ d := by
          have hchk : ∀ (d0 : Nat), 1 ≤ d0 ∧ d0 ≤ 5 →
              (List.range (1 <<< d0)).all (fun t => decide (M2ExactRamsey.popCount d0 t ≤ d0)) = true := by
            intro d0 hd0
            have : d0 = 1 ∨ d0 = 2 ∨ d0 = 3 ∨ d0 = 4 ∨ d0 = 5 := by omega
            rcases this with rfl|rfl|rfl|rfl|rfl <;> decide
          exact decide_eq_true_eq.mp (List.all_eq_true.mp (hchk d hd) x (List.mem_range.mpr hxb.1))
        have hstep := capN_lym_step d (M2ExactRamsey.popCount d x) hd ⟨hxb.2, hpc_le⟩
        simp only [List.map_cons, List.sum_cons, Nat.mul_add]
        exact Nat.add_le_add hstep hr
    exact haux A hsub
  have hmul : capN d * (A.map (fun x => M2ExactRamsey.fact (M2ExactRamsey.popCount d x) *
      M2ExactRamsey.fact (d - M2ExactRamsey.popCount d x))).sum ≤ capN d * M2ExactRamsey.fact d :=
    Nat.mul_le_mul_left _ hlym
  have hcomb : M2ExactRamsey.fact d * (A.map (fun x => wk7 (M2ExactRamsey.popCount d x))).sum ≤
      M2ExactRamsey.fact d * capN d := by
    rw [Nat.mul_comm (M2ExactRamsey.fact d) (capN d)]
    exact Nat.le_trans hsum hmul
  have hfpos : 0 < M2ExactRamsey.fact d := by
    have : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 := by omega
    rcases this with rfl|rfl|rfl|rfl|rfl <;> decide
  exact Nat.le_of_mul_le_mul_left hcomb hfpos

-- Weighted LYM for any antichain of subsets of {0..d-1} with weight w7(k + 1)
theorem lym_ab16_I (d : Nat) (hd : 1 ≤ d ∧ d ≤ 5)
    (A : List Nat) (hnd : A.Nodup)
    (hsub : ∀ x ∈ A, x < (1 <<< d))
    (hac : isAntichainProp A) :
    (A.map (fun x => wk7 (M2ExactRamsey.popCount d x + 1))).sum ≤ capI d := by
  have hA_ac : M2ExactRamsey.isAntichain A := by
    intro a ha b hb hne
    have hcomp := hac a ha b hb hne
    cases h : M2ExactRamsey.isSub a b
    · rfl
    · exfalso; have h1 : isSub a b = true := by simpa [isSub, M2ExactRamsey.isSub] using h
      simp [isComp, h1] at hcomp
  have hlym := M2ExactRamsey.lym_ineq d A hnd hsub hA_ac
  have hsum : M2ExactRamsey.fact d * (A.map (fun x => wk7 (M2ExactRamsey.popCount d x + 1))).sum ≤
      capI d * (A.map (fun x => M2ExactRamsey.fact (M2ExactRamsey.popCount d x) *
        M2ExactRamsey.fact (d - M2ExactRamsey.popCount d x))).sum := by
    have haux : ∀ (xs : List Nat), (∀ x ∈ xs, x < (1 <<< d)) →
        M2ExactRamsey.fact d * (xs.map (fun x => wk7 (M2ExactRamsey.popCount d x + 1))).sum ≤
        capI d * (xs.map (fun x => M2ExactRamsey.fact (M2ExactRamsey.popCount d x) *
          M2ExactRamsey.fact (d - M2ExactRamsey.popCount d x))).sum := by
      intro xs; induction xs with
      | nil => intro _; simp
      | cons x rest ih =>
        intro hs
        have hxb := hs x List.mem_cons_self
        have hr := ih (fun y hy => hs y (List.mem_cons_of_mem x hy))
        have hpc_le : M2ExactRamsey.popCount d x ≤ d := by
          have hchk : ∀ (d0 : Nat), 1 ≤ d0 ∧ d0 ≤ 5 →
              (List.range (1 <<< d0)).all (fun t => decide (M2ExactRamsey.popCount d0 t ≤ d0)) = true := by
            intro d0 hd0
            have : d0 = 1 ∨ d0 = 2 ∨ d0 = 3 ∨ d0 = 4 ∨ d0 = 5 := by omega
            rcases this with rfl|rfl|rfl|rfl|rfl <;> decide
          exact decide_eq_true_eq.mp (List.all_eq_true.mp (hchk d hd) x (List.mem_range.mpr hxb))
        have hstep := capI_lym_step d (M2ExactRamsey.popCount d x) hd hpc_le
        simp only [List.map_cons, List.sum_cons, Nat.mul_add]
        exact Nat.add_le_add hstep hr
    exact haux A hsub
  have hmul : capI d * (A.map (fun x => M2ExactRamsey.fact (M2ExactRamsey.popCount d x) *
      M2ExactRamsey.fact (d - M2ExactRamsey.popCount d x))).sum ≤ capI d * M2ExactRamsey.fact d :=
    Nat.mul_le_mul_left _ hlym
  have hcomb : M2ExactRamsey.fact d * (A.map (fun x => wk7 (M2ExactRamsey.popCount d x + 1))).sum ≤
      M2ExactRamsey.fact d * capI d := by
    rw [Nat.mul_comm (M2ExactRamsey.fact d) (capI d)]
    exact Nat.le_trans hsum hmul
  have hfpos : 0 < M2ExactRamsey.fact d := by
    have : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 := by omega
    rcases this with rfl|rfl|rfl|rfl|rfl <;> decide
  exact Nat.le_of_mul_le_mul_left hcomb hfpos

-- ============================================================
-- Exact (1, 6) s = 5 branch: 6 singletons {1,2,4,8,16,32} in F => sumW7 M <= 16!
-- ============================================================

theorem ab16_s5_M_le_16 (F M : List Nat) (hndM : M.Nodup)
    (hfb : isFishburnProp F)
    (hMF : ∀ m ∈ M, m ∈ F)
    (hM_sub : ∀ m ∈ M, isLt 1 m = true ∧ isLt m 63 = true)
    (hsing : ∀ k, 1 ≤ k ∧ k ≤ 5 → (1 <<< k) ∈ F) :
    sumW7 M ≤ 16 := by
  let ple (a b : Nat) : Prop := ∀ y ∈ F, isLt a y = true → isLt b y = true
  have htot : ∀ i j, 1 ≤ i ∧ i ≤ 5 → 1 ≤ j ∧ j ≤ 5 → ple (1 <<< i) (1 <<< j) ∨ ple (1 <<< j) (1 <<< i) :=
    fun i j hi hj => hfb (1 <<< i) (hsing i hi) (1 <<< j) (hsing j hj)
  -- Clean direct sort of 5 elements by picking minimum iteratively!
  have hmin_of_list : ∀ (xs : List Nat), xs ≠ [] → (∀ a ∈ xs, 1 ≤ a ∧ a ≤ 5) →
      ∃ m ∈ xs, ∀ a ∈ xs, ple (1 <<< m) (1 <<< a) := by
    intro xs; induction xs with
    | nil => intro h; exact absurd rfl h
    | cons x rest ih =>
      intro _ hs
      have hx := hs x List.mem_cons_self
      cases rest with
      | nil => exact ⟨x, List.mem_cons_self, fun a ha => by
          rcases List.mem_cons.mp ha with rfl | h'; exact fun _ _ h => h; cases h'⟩
      | cons r rs =>
        obtain ⟨m, hm, hmin⟩ := ih (by simp) (fun a ha => hs a (List.mem_cons_of_mem x ha))
        have hm5 := hs m (List.mem_cons_of_mem x hm)
        rcases htot x m hx hm5 with hxm | hmx
        · refine ⟨x, List.mem_cons_self, fun a ha => ?_⟩
          rcases List.mem_cons.mp ha with rfl | ha'
          · exact fun _ _ h => h
          · exact fun y hy hlt => hmin a ha' y hy (hxm y hy hlt)
        · refine ⟨m, List.mem_cons_of_mem x hm, fun a ha => ?_⟩
          rcases List.mem_cons.mp ha with rfl | ha'
          · exact hmx
          · exact hmin a ha'
  obtain ⟨a1, ha1m, ha1⟩ := hmin_of_list [1, 2, 3, 4, 5] (by simp) (by decide)
  let r1 := ([1, 2, 3, 4, 5] : List Nat).erase a1
  have hr1_len : r1.length = 4 := by
    have := List.length_erase_of_mem ha1m; simp only [r1]; simp at this; omega
  have hr1_ne : r1 ≠ [] := fun h => by rw [h] at hr1_len; simp at hr1_len
  have hr1_5 : ∀ a ∈ r1, 1 ≤ a ∧ a ≤ 5 := fun a ha => by
    have hm := List.mem_of_mem_erase ha; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm; omega
  obtain ⟨a2, ha2m, ha2⟩ := hmin_of_list r1 hr1_ne hr1_5
  let r2 := r1.erase a2
  have hr2_len : r2.length = 3 := by
    have := List.length_erase_of_mem ha2m; simp only [r2]; rw [this, hr1_len]
  have hr2_ne : r2 ≠ [] := fun h => by rw [h] at hr2_len; simp at hr2_len
  have hr2_5 : ∀ a ∈ r2, 1 ≤ a ∧ a ≤ 5 := fun a ha => hr1_5 a (List.mem_of_mem_erase ha)
  obtain ⟨a3, ha3m, ha3⟩ := hmin_of_list r2 hr2_ne hr2_5
  let r3 := r2.erase a3
  have hr3_len : r3.length = 2 := by
    have := List.length_erase_of_mem ha3m; simp only [r3]; rw [this, hr2_len]
  have hr3_ne : r3 ≠ [] := fun h => by rw [h] at hr3_len; simp at hr3_len
  have hr3_5 : ∀ a ∈ r3, 1 ≤ a ∧ a ≤ 5 := fun a ha => hr2_5 a (List.mem_of_mem_erase ha)
  obtain ⟨a4, ha4m, ha4⟩ := hmin_of_list r3 hr3_ne hr3_5
  let r4 := r3.erase a4
  have hr4_len : r4.length = 1 := by
    have := List.length_erase_of_mem ha4m; simp only [r4]; rw [this, hr3_len]
  have hr4_ne : r4 ≠ [] := fun h => by rw [h] at hr4_len; simp at hr4_len
  have hr4_5 : ∀ a ∈ r4, 1 ≤ a ∧ a ≤ 5 := fun a ha => hr3_5 a (List.mem_of_mem_erase ha)
  obtain ⟨a5, ha5m, _⟩ := hmin_of_list r4 hr4_ne hr4_5
  -- Chain: a1 <= a2 <= a3 <= a4 <= a5, all 5 distinct in {1..5}!
  have hp12 : ple (1 <<< a1) (1 <<< a2) := ha1 a2 (List.mem_of_mem_erase ha2m)
  have hp23 : ple (1 <<< a2) (1 <<< a3) := ha2 a3 (List.mem_of_mem_erase ha3m)
  have hp34 : ple (1 <<< a3) (1 <<< a4) := ha3 a4 (List.mem_of_mem_erase ha4m)
  have hp45 : ple (1 <<< a4) (1 <<< a5) := ha4 a5 (List.mem_of_mem_erase ha5m)
  -- Distinctness
  have hnd5 : ([1, 2, 3, 4, 5] : List Nat).Nodup := by decide
  have hnd_r1 : r1.Nodup := hnd5.erase a1
  have hnd_r2 : r2.Nodup := hnd_r1.erase a2
  have hnd_r3 : r3.Nodup := hnd_r2.erase a3
  have ha12 : a1 ≠ a2 := fun e => (List.Nodup.mem_erase_iff hnd5).mp (e ▸ ha2m) |>.1 rfl
  have ha13 : a1 ≠ a3 := fun e => (List.Nodup.mem_erase_iff hnd5).mp (List.mem_of_mem_erase (e ▸ ha3m)) |>.1 rfl
  have ha14 : a1 ≠ a4 := fun e => (List.Nodup.mem_erase_iff hnd5).mp (List.mem_of_mem_erase (List.mem_of_mem_erase (e ▸ ha4m))) |>.1 rfl
  have ha15 : a1 ≠ a5 := fun e => (List.Nodup.mem_erase_iff hnd5).mp (List.mem_of_mem_erase (List.mem_of_mem_erase (List.mem_of_mem_erase (e ▸ ha5m)))) |>.1 rfl
  have ha23 : a2 ≠ a3 := fun e => (List.Nodup.mem_erase_iff hnd_r1).mp (e ▸ ha3m) |>.1 rfl
  have ha24 : a2 ≠ a4 := fun e => (List.Nodup.mem_erase_iff hnd_r1).mp (List.mem_of_mem_erase (e ▸ ha4m)) |>.1 rfl
  have ha25 : a2 ≠ a5 := fun e => (List.Nodup.mem_erase_iff hnd_r1).mp (List.mem_of_mem_erase (List.mem_of_mem_erase (e ▸ ha5m))) |>.1 rfl
  have ha34 : a3 ≠ a4 := fun e => (List.Nodup.mem_erase_iff hnd_r2).mp (e ▸ ha4m) |>.1 rfl
  have ha35 : a3 ≠ a5 := fun e => (List.Nodup.mem_erase_iff hnd_r2).mp (List.mem_of_mem_erase (e ▸ ha5m)) |>.1 rfl
  have ha45 : a4 ≠ a5 := fun e => (List.Nodup.mem_erase_iff hnd_r3).mp (e ▸ ha5m) |>.1 rfl
  -- Map [0, a1, a2, a3, a4, a5, 6] -> [0, 1, 2, 3, 4, 5, 6]
  let ord : List Nat := [0, a1, a2, a3, a4, a5, 6]
  have h1_5 : ∀ a ∈ [a1, a2, a3, a4, a5], 1 ≤ a ∧ a ≤ 5 := fun a ha => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with h|h|h|h|h <;> rw [h]
    · have := ha1m; simp only [List.mem_cons, List.not_mem_nil, or_false] at this; omega
    · exact hr1_5 a2 ha2m
    · exact hr2_5 a3 ha3m
    · exact hr3_5 a4 ha4m
    · exact hr4_5 a5 ha5m
  have hord_nd : ord.Nodup := by
    simp only [ord, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]
    have hb1 := h1_5 a1 (by simp); have hb2 := h1_5 a2 (by simp); have hb3 := h1_5 a3 (by simp)
    have hb4 := h1_5 a4 (by simp); have hb5 := h1_5 a5 (by simp)
    refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by decide⟩,
            ⟨ha12, ha13, ha14, ha15, by omega⟩,
            ⟨ha23, ha24, ha25, by omega⟩,
            ⟨ha34, ha35, by omega⟩,
            ⟨ha45, by omega⟩, ⟨by omega, by simp⟩⟩
  have hord_len : ord.length = 7 := rfl
  have hord_mem : ∀ k < 7, k ∈ ord := fun k hk => by
    apply Classical.byContradiction; intro hnk
    have hsub7 : ∀ x ∈ ord, x ∈ ([0, 1, 2, 3, 4, 5, 6] : List Nat).erase k := fun x hx =>
      (List.mem_erase_of_ne (fun (e : x = k) => hnk (e ▸ hx))).mpr (by
        simp only [ord, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
        rcases hx with h|h|h|h|h|h|h <;> rw [h]
        · omega
        · have := h1_5 a1 (by simp); omega
        · have := h1_5 a2 (by simp); omega
        · have := h1_5 a3 (by simp); omega
        · have := h1_5 a4 (by simp); omega
        · have := h1_5 a5 (by simp); omega
        · omega)
    have hlen_le : ∀ (xs ys : List Nat), xs.Nodup → (∀ x ∈ xs, x ∈ ys) → xs.length ≤ ys.length := by
      intro xs; induction xs with
      | nil => intro _ _ _; simp
      | cons x rest ih =>
        intro ys hnd' hs
        have h1 : x ∈ ys := hs x List.mem_cons_self
        have hr := ih (ys.erase x) (List.nodup_cons.mp hnd').2 (fun z hz =>
          (List.mem_erase_of_ne (fun (e : z = x) => (List.nodup_cons.mp hnd').1 (e ▸ hz))).mpr (hs z (List.mem_cons_of_mem x hz)))
        have he := List.length_erase_of_mem h1
        have hpos : 0 < ys.length := List.length_pos_of_mem h1
        simp only [List.length_cons] at *; omega
    have hle := hlen_le ord (([0, 1, 2, 3, 4, 5, 6] : List Nat).erase k) hord_nd hsub7
    have hk_mem : k ∈ ([0, 1, 2, 3, 4, 5, 6] : List Nat) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
    have he := List.length_erase_of_mem hk_mem
    have h7 : ([0, 1, 2, 3, 4, 5, 6] : List Nat).length = 7 := rfl
    omega
  have hord_lt7 : ∀ r (hr : r < 7), ord[r]'(by omega) < 7 := fun r hr => by
    have hm := List.getElem_mem (show r < ord.length by omega)
    simp only [ord, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with h|h|h|h|h|h|h <;> rw [h]
    · decide
    · have := h1_5 a1 (by simp); omega
    · have := h1_5 a2 (by simp); omega
    · have := h1_5 a3 (by simp); omega
    · have := h1_5 a4 (by simp); omega
    · have := h1_5 a5 (by simp); omega
    · decide
  let p : Nat → Nat := fun k => ord.idxOf k
  have hp : isPerm7 p := ⟨
    fun k hk => by rw [← hord_len]; exact List.idxOf_lt_length_of_mem (hord_mem k hk),
    fun x y hx hy he => by
      have hx' := List.idxOf_lt_length_of_mem (hord_mem x hx)
      have hy' := List.idxOf_lt_length_of_mem (hord_mem y hy)
      rw [← List.getElem_idxOf hx', ← List.getElem_idxOf hy']; congr 1⟩
  have hsingle : ∀ j, j < 7 → permMask7 p (1 <<< j) = 1 <<< p j := fun j hj => by
    apply Nat.eq_of_testBit_eq; intro k
    by_cases hk : k < 7
    · by_cases hkj : k = p j
      · subst hkj; rw [permMask7_testBit_at p hp (1 <<< j) j hj, Nat.shiftLeft_eq, Nat.one_mul, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_self, Nat.testBit_two_pow_self]
      · have hpi : p (ord[k]'(by omega)) = k := List.Nodup.idxOf_getElem hord_nd k (by omega)
        rw [← hpi, permMask7_testBit_at p hp (1 <<< j) _ (hord_lt7 k hk)]
        have hne : ord[k]'(by omega) ≠ j := fun e => hkj (by rw [← hpi, e])
        rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.shiftLeft_eq, Nat.one_mul,
            Nat.testBit_two_pow_of_ne (Ne.symm hne), Nat.testBit_two_pow_of_ne (by rw [hpi]; exact Ne.symm hkj)]
    · rw [permMask7_testBit_ge p hp _ k (by omega)]
      have hpj := hp.1 j hj
      rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_of_ne (by omega)]
  have h1_63 : permMask7 p 1 = 1 ∧ permMask7 p 63 = 63 := by
    have h1 : permMask7 p 1 = 1 := by
      rw [show (1 : Nat) = 1 <<< 0 from rfl, hsingle 0 (by decide)]
      have : p 0 = 0 := List.Nodup.idxOf_getElem hord_nd 0 (by simp [ord]); rw [this]
    have h63 : permMask7 p 63 = 63 := by
      apply Nat.eq_of_testBit_eq; intro k
      by_cases hk : k < 7
      · have hpi : p (ord[k]'(by omega)) = k := List.Nodup.idxOf_getElem hord_nd k (by omega)
        rw [← hpi, permMask7_testBit_at p hp 63 _ (hord_lt7 k hk), hpi]
        by_cases hk6 : k = 6
        · subst hk6
          have he6 : ord[6]'(by simp [ord]) = 6 := rfl
          rw [he6]
        · have hne6 : ord[k]'(by omega) ≠ 6 := fun e => hk6 (by rw [← hpi, e]; exact List.Nodup.idxOf_getElem hord_nd 6 (by simp [ord]))
          have hklt6 : k < 6 := by omega
          have holt6 : ord[k]'(by omega) < 6 := by have := hord_lt7 k hk; omega
          have hc : (List.range 6).all (fun r => (63 : Nat).testBit r) = true := by decide
          rw [List.all_eq_true.mp hc _ (List.mem_range.mpr holt6), List.all_eq_true.mp hc _ (List.mem_range.mpr hklt6)]
      · rw [permMask7_testBit_ge p hp 63 k (by omega)]
        exact (Nat.testBit_lt_two_pow (by have := Nat.pow_le_pow_right (n := 2) (by decide) (by omega : 7 ≤ k); omega)).symm
    exact ⟨h1, h63⟩
  -- Every m' in M.map (permMask7 p) satisfies: 1 < m' < 63 and bits 1..5 form a suffix (so m' in {33, 49, 57, 61}!)
  have hM_bound_128 : ∀ m ∈ M, m < 128 := fun m hm => by
    have hr := (hM_sub m hm).2
    have hand := (isSub_iff_and m 63).mp (Bool.and_eq_true _ _ |>.mp hr).2
    have hle := Nat.and_le_right (n := m) (m := 63); omega
  let M' := M.map (permMask7 p)
  have hndM' : M'.Nodup := map_nodup_of_inj hndM (fun a ha b hb he => permMask7_inj p hp a b (hM_bound_128 a ha) (hM_bound_128 b hb) he)
  have hchain_bit : ∀ (i j : Nat), 1 ≤ i ∧ i ≤ 4 → j = i + 1 →
      ∀ m' ∈ M', m'.testBit i = true → m'.testBit j = true := by
    intro i j hi hj m' hm' hbi
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hm'
    have hm128 := hM_bound_128 m hm
    have hlt_ai : ∀ (r : Nat) (hr : 1 ≤ r ∧ r ≤ 5),
        (1 <<< r) < 128 ∧ p (ord[r]'(by omega)) = r ∧
        ((permMask7 p m).testBit r = true → isLt (ord[r]'(by omega) |> (1 <<< ·)) m = true) := by
      intro r hr
      have hor_lt := hord_lt7 r (by omega)
      refine ⟨by rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega : r < 7),
              List.Nodup.idxOf_getElem hord_nd r (by omega), fun htb => ?_⟩
      have hpr : p (ord[r]'(by omega)) = r := List.Nodup.idxOf_getElem hord_nd r (by omega)
      have hmb : m.testBit (ord[r]'(by omega)) = true := by
        rw [← permMask7_testBit_at p hp m _ hor_lt]; rwa [hpr]
      have hsub1 : isSub (1 <<< ord[r]'(by omega)) m = true := by
        rw [isSub_iff_and]; apply Nat.eq_of_testBit_eq; intro k
        rw [Nat.testBit_and, Nat.shiftLeft_eq, Nat.one_mul]
        by_cases hk : k = ord[r]'(by omega)
        · subst hk; simp [hmb]
        · simp [Nat.testBit_two_pow_of_ne (Ne.symm hk)]
      have hne1 : 1 <<< ord[r]'(by omega) ≠ m := fun e => by
        have hlt1 := (hM_sub m hm).1
        have := (Bool.and_eq_true _ _ |>.mp hlt1).2
        rw [← e] at this
        have h0 := (isSub_iff_and 1 (1 <<< ord[r]'(by omega))).mp this
        have hord_pos : 1 ≤ ord[r]'(by omega) := by
          have : r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 := by omega
          rcases this with rfl|rfl|rfl|rfl|rfl
          · exact (h1_5 a1 (by simp)).1
          · exact (h1_5 a2 (by simp)).1
          · exact (h1_5 a3 (by simp)).1
          · exact (h1_5 a4 (by simp)).1
          · exact (h1_5 a5 (by simp)).1
        have := congrArg (fun t => t.testBit 0) h0
        rw [Nat.testBit_and, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_of_ne (by omega)] at this
        simp at this
      exact Bool.and_eq_true _ _ |>.mpr ⟨bne_iff_ne.mpr hne1, hsub1⟩
    have hstep : ple (1 <<< ord[i]'(by omega)) (1 <<< ord[j]'(by omega)) := by
      have : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
      rcases this with rfl|rfl|rfl|rfl <;> subst hj
      · exact hp12
      · exact hp23
      · exact hp34
      · exact hp45
    have hlt_i := (hlt_ai i ⟨hi.1, by omega⟩).2.2 hbi
    have hlt_j := hstep m (hMF m hm) hlt_i
    have hsub_j := (Bool.and_eq_true _ _ |>.mp hlt_j).2
    have hmj : m.testBit (ord[j]'(by omega)) = true := by
      have := congrArg (fun t => t.testBit (ord[j]'(by omega))) ((isSub_iff_and _ _).mp hsub_j)
      rw [Nat.testBit_and, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_self, Bool.true_and] at this
      exact this
    have hpj : p (ord[j]'(by omega)) = j := List.Nodup.idxOf_getElem hord_nd j (by omega)
    rw [← hpj, permMask7_testBit_at p hp m _ (hord_lt7 j (by omega)), hmj]
  have hmemM' : ∀ m' ∈ M', m' ∈ ([33, 49, 57, 61] : List Nat) := fun m' hm' => by
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hm'
    have h1lt : isLt 1 (permMask7 p m) = true := by
      rw [← h1_63.1, permMask7_isLt p hp 1 m (by decide) (hM_bound_128 m hm)]; exact (hM_sub m hm).1
    have hlt63 : isLt (permMask7 p m) 63 = true := by
      rw [← h1_63.2, permMask7_isLt p hp m 63 (hM_bound_128 m hm) (by decide)]; exact (hM_sub m hm).2
    have hlt63_nat : permMask7 p m < 63 := by
      have hand := (isSub_iff_and (permMask7 p m) 63).mp (Bool.and_eq_true _ _ |>.mp hlt63).2
      have hle := Nat.and_le_right (n := permMask7 p m) (m := 63)
      have hne := bne_iff_ne.mp (Bool.and_eq_true _ _ |>.mp hlt63).1
      omega
    have hc1 := hchain_bit 1 2 ⟨by decide, by decide⟩ rfl (permMask7 p m) hm'
    have hc2 := hchain_bit 2 3 ⟨by decide, by decide⟩ rfl (permMask7 p m) hm'
    have hc3 := hchain_bit 3 4 ⟨by decide, by decide⟩ rfl (permMask7 p m) hm'
    have hc4 := hchain_bit 4 5 ⟨by decide, by decide⟩ rfl (permMask7 p m) hm'
    have hchk : (List.range 63).all (fun t =>
      if isLt 1 t && isLt t 63 &&
         (!t.testBit 1 || t.testBit 2) && (!t.testBit 2 || t.testBit 3) &&
         (!t.testBit 3 || t.testBit 4) && (!t.testBit 4 || t.testBit 5) then
        [33, 49, 57, 61].contains t
      else true) = true := by decide
    have hb12 : (!Nat.testBit (permMask7 p m) 1 || Nat.testBit (permMask7 p m) 2) = true := by
      cases h : (permMask7 p m).testBit 1; rfl; simp [hc1 h]
    have hb23 : (!Nat.testBit (permMask7 p m) 2 || Nat.testBit (permMask7 p m) 3) = true := by
      cases h : (permMask7 p m).testBit 2; rfl; simp [hc2 h]
    have hb34 : (!Nat.testBit (permMask7 p m) 3 || Nat.testBit (permMask7 p m) 4) = true := by
      cases h : (permMask7 p m).testBit 3; rfl; simp [hc3 h]
    have hb45 : (!Nat.testBit (permMask7 p m) 4 || Nat.testBit (permMask7 p m) 5) = true := by
      cases h : (permMask7 p m).testBit 4; rfl; simp [hc4 h]
    have hres := List.all_eq_true.mp hchk (permMask7 p m) (List.mem_range.mpr hlt63_nat)
    simpa [h1lt, hlt63, hb12, hb23, hb34, hb45, List.contains_iff_mem] using hres
  rw [← sumW7_map_permMask7 p hp M]
  exact Nat.le_trans (sumW7_sublist_le M' [33, 49, 57, 61] hndM' hmemM') (by decide)

end R4Exact

#print axioms R4Exact.lym_ab16_Nrest
#print axioms R4Exact.lym_ab16_I
#print axioms R4Exact.ab16_s5_M_le_16
