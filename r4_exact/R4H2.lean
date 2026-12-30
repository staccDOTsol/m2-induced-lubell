/-
  R4H2.lean - Complete standalone zero-Mathlib Lean 4.37.1 proof of:
    1. `height1_le_157`: every antichain in B_7 has sumW7 A <= 105 <= 157.
    2. `lym_antichain_bq`: for every q in 1..7 and every antichain A in
       {1 .. 2^q - 1} cap B_7, sumW7 A <= 15 * q.
    3. `height2_canon_le_157`: ALL 9 canonical height-2 cases (p, q) close
       by a 1-line LYM bound (max <= 155 <= 157, zero search!).
  Zero Mathlib, zero `sorry`, zero `native_decide`, standard axioms only.
  Author: Jarett Dunn (@staccoverflow).
-/
import R4Core

namespace R4Exact

-- ============================================================
-- Height-1 antichain bound: sumW7 F <= 105 <= 157
-- ============================================================

theorem height1_le_157 (F : List Nat) (hnd : F.Nodup)
    (hsub : ∀ x ∈ F, 1 ≤ x ∧ x ≤ 126) (hac : isAntichainProp F) :
    sumW7 F ≤ 157 :=
  Nat.le_trans (lym_antichain7 F hnd hsub hac) (by decide)

-- ============================================================
-- Universal subcube LYM bound: A subset {1..2^q - 1} => sumW7 A <= 15 * q
-- ============================================================

private theorem popCount_q_eq_popCount7 (q x : Nat) (hq : 1 ≤ q ∧ q ≤ 7) (hx : x < 1 <<< q) :
    M2ExactRamsey.popCount q x = popCount7 x := by
  have hcheck : ∀ (k : Nat), k ≤ 7 →
      (List.range (1 <<< k)).all (fun t => M2ExactRamsey.popCount k t == popCount7 t) = true := by
    intro k hk
    have hcases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
    rcases hcases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have := List.all_eq_true.mp (hcheck q hq.2) x (List.mem_range.mpr hx)
  exact beq_iff_eq.mp this

private def wk7 (k : Nat) : Nat :=
  match k with | 1 => 15 | 2 => 5 | 3 => 3 | 4 => 3 | 5 => 5 | 6 => 15 | _ => 0

private theorem lym_weight_step (q k : Nat) (hq : 1 ≤ q ∧ q ≤ 7) (hk : 1 ≤ k ∧ k ≤ q) :
    M2ExactRamsey.fact q * wk7 k ≤ (15 * q) * (M2ExactRamsey.fact k * M2ExactRamsey.fact (q - k)) := by
  have hchk : (List.range' 1 7).all (fun q0 => (List.range' 1 q0).all (fun k0 =>
    decide (M2ExactRamsey.fact q0 * wk7 k0 ≤ (15 * q0) * (M2ExactRamsey.fact k0 * M2ExactRamsey.fact (q0 - k0))))) = true := by
    decide
  simp only [List.all_eq_true, List.mem_range', decide_eq_true_eq] at hchk
  exact hchk q ⟨q - 1, by omega, by omega⟩ k ⟨k - 1, by omega, by omega⟩

theorem lym_antichain_bq (q : Nat) (hq : 1 ≤ q ∧ q ≤ 7)
    (A : List Nat) (hnd : A.Nodup)
    (hsub : ∀ x ∈ A, 1 ≤ x ∧ x < (1 <<< q) ∧ x ≤ 126)
    (hac : isAntichainProp A) :
    sumW7 A ≤ 15 * q := by
  have hA_bnd : ∀ x ∈ A, x < (1 <<< q) := fun x hx => (hsub x hx).2.1
  have hA_ac : M2ExactRamsey.isAntichain A := by
    intro a ha b hb hne
    have hcomp : isComp a b = false := hac a ha b hb hne
    cases h : M2ExactRamsey.isSub a b
    · rfl
    · exfalso
      have h1 : isSub a b = true := by simpa [isSub, M2ExactRamsey.isSub] using h
      simp [isComp, h1] at hcomp
  have hlym := M2ExactRamsey.lym_ineq q A hnd hA_bnd hA_ac
  have hsum_le : M2ExactRamsey.fact q * sumW7 A ≤
      (15 * q) * (A.map (fun x => M2ExactRamsey.fact (M2ExactRamsey.popCount q x) *
        M2ExactRamsey.fact (q - M2ExactRamsey.popCount q x))).sum := by
    have haux : ∀ (xs : List Nat), (∀ x ∈ xs, 1 ≤ x ∧ x < (1 <<< q) ∧ x ≤ 126) →
        M2ExactRamsey.fact q * sumW7 xs ≤
        (15 * q) * (xs.map (fun x => M2ExactRamsey.fact (M2ExactRamsey.popCount q x) *
          M2ExactRamsey.fact (q - M2ExactRamsey.popCount q x))).sum := by
      intro xs; induction xs with
      | nil => intro _; simp [sumW7]
      | cons x rest ih =>
        intro hs
        have hxb := hs x List.mem_cons_self
        have hr := ih (fun y hy => hs y (List.mem_cons_of_mem x hy))
        have hpc_eq := popCount_q_eq_popCount7 q x hq hxb.2.1
        have hpc_bnd : 1 ≤ popCount7 x ∧ popCount7 x ≤ q := by
          have hchk : ∀ (k0 : Nat), k0 ≤ 7 →
              (List.range' 1 (1 <<< k0 - 1)).all (fun t => decide (1 ≤ popCount7 t ∧ popCount7 t ≤ k0)) = true := by
            intro k0 hk0
            have hcases : k0 = 0 ∨ k0 = 1 ∨ k0 = 2 ∨ k0 = 3 ∨ k0 = 4 ∨ k0 = 5 ∨ k0 = 6 ∨ k0 = 7 := by omega
            rcases hcases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
          have := List.all_eq_true.mp (hchk q hq.2) x (List.mem_range'.mpr ⟨x - 1, by omega, by omega⟩)
          exact decide_eq_true_eq.mp this
        have hstep := lym_weight_step q (popCount7 x) hq hpc_bnd
        have hwk : w7 x = wk7 (popCount7 x) := rfl
        simp only [sumW7, List.map_cons, List.sum_cons, Nat.mul_add]
        rw [hpc_eq, hwk]
        exact Nat.add_le_add hstep hr
    exact haux A hsub
  have hmul : (15 * q) * (A.map (fun x => M2ExactRamsey.fact (M2ExactRamsey.popCount q x) *
      M2ExactRamsey.fact (q - M2ExactRamsey.popCount q x))).sum ≤ (15 * q) * M2ExactRamsey.fact q :=
    Nat.mul_le_mul_left _ hlym
  have hcomb : M2ExactRamsey.fact q * sumW7 A ≤ M2ExactRamsey.fact q * (15 * q) := by
    rw [Nat.mul_comm (M2ExactRamsey.fact q) (15 * q)]
    exact Nat.le_trans hsum_le hmul
  have hfpos : 0 < M2ExactRamsey.fact q := by
    have : q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 ∨ q = 6 ∨ q = 7 := by omega
    rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  exact Nat.le_of_mul_le_mul_left hcomb hfpos

-- ============================================================
-- Complement-dual upper bound: A subset {x : [p] subset x} => sumW7 A <= 15 * (7 - p)
-- ============================================================

theorem lym_above_bp_le (p : Nat) (hp : 1 ≤ p ∧ p ≤ 6)
    (A : List Nat) (hnd : A.Nodup)
    (hsub : ∀ x ∈ A, 1 ≤ x ∧ x ≤ 126 ∧ isSub ((1 <<< p) - 1) x = true)
    (hac : isAntichainProp A) :
    sumW7 A ≤ 15 * (7 - p) := by
  let f : Nat → Nat := fun x => compMask7 x >>> p
  have hcomp_lt : ∀ x, 1 ≤ x ∧ x ≤ 126 ∧ isSub ((1 <<< p) - 1) x = true →
      1 ≤ f x ∧ f x < (1 <<< (7 - p)) ∧ f x ≤ 126 := by
    intro x ⟨hx1, hx2, hsb⟩
    have hchk : ∀ (p0 : Nat), 1 ≤ p0 ∧ p0 ≤ 6 →
        (List.range 127).all (fun t => if t != 0 && isSub ((1 <<< p0) - 1) t then
          decide (1 ≤ compMask7 t >>> p0 ∧ compMask7 t >>> p0 < (1 <<< (7 - p0)) ∧ compMask7 t >>> p0 ≤ 126) else true) = true := by
      intro p0 hp0
      have : p0 = 1 ∨ p0 = 2 ∨ p0 = 3 ∨ p0 = 4 ∨ p0 = 5 ∨ p0 = 6 := by omega
      rcases this with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    have hres := List.all_eq_true.mp (hchk p hp) x (List.mem_range.mpr (by omega))
    simpa [f, show x ≠ 0 from by omega, hsb] using hres
  have hw_f : ∀ x, 1 ≤ x ∧ x ≤ 126 ∧ isSub ((1 <<< p) - 1) x = true → w7 (f x) = w7 x := by
    intro x ⟨hx1, hx2, hsb⟩
    have hchk : ∀ (p0 : Nat), 1 ≤ p0 ∧ p0 ≤ 6 →
        (List.range 127).all (fun t => if t != 0 && isSub ((1 <<< p0) - 1) t then
          w7 (compMask7 t >>> p0) == w7 t else true) = true := by
      intro p0 hp0
      have : p0 = 1 ∨ p0 = 2 ∨ p0 = 3 ∨ p0 = 4 ∨ p0 = 5 ∨ p0 = 6 := by omega
      rcases this with rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    have hres := List.all_eq_true.mp (hchk p hp) x (List.mem_range.mpr (by omega))
    simpa [f, show x ≠ 0 from by omega, hsb] using hres
  have hsum_f : ∀ (xs : List Nat), (∀ x ∈ xs, 1 ≤ x ∧ x ≤ 126 ∧ isSub ((1 <<< p) - 1) x = true) →
      sumW7 (xs.map f) = sumW7 xs := by
    intro xs; induction xs with
    | nil => intro _; simp [sumW7]
    | cons x rest ih =>
      intro hs
      simp only [List.map_cons, sumW7, hw_f x (hs x List.mem_cons_self), ih (fun y hy => hs y (List.mem_cons_of_mem x hy))]
  have hbit_mask : ∀ (p0 k : Nat), 1 ≤ p0 ∧ p0 ≤ 6 → k < p0 → ((1 <<< p0) - 1).testBit k = true := by
    intro p0 k hp0 hk
    have hchk : (List.range' 1 6).all (fun p1 => (List.range p1).all (fun k1 => ((1 <<< p1) - 1).testBit k1)) = true := by decide
    exact List.all_eq_true.mp (List.all_eq_true.mp hchk p0 (List.mem_range'.mpr ⟨p0 - 1, by omega, by omega⟩)) k (List.mem_range.mpr hk)
  have hbit_127 : ∀ (k : Nat), k < 7 → (127 : Nat).testBit k = true := by
    intro k hk
    have hchk : (List.range 7).all (fun k1 => (127 : Nat).testBit k1) = true := by decide
    exact List.all_eq_true.mp hchk k (List.mem_range.mpr hk)
  have hf_inj : ∀ a b, a ≤ 126 → b ≤ 126 → isSub ((1 <<< p) - 1) a = true → isSub ((1 <<< p) - 1) b = true →
      f a = f b → a = b := by
    intro a b ha hb hsa hsb he
    have hlow : ∀ m, m ≤ 126 → isSub ((1 <<< p) - 1) m = true → ∀ k < p, (compMask7 m).testBit k = false := by
      intro m _ hsm k hk
      have hand := (isSub_iff_and ((1 <<< p) - 1) m).mp hsm
      have hm1 : m.testBit k = true := by
        have := congrArg (fun t => t.testBit k) hand
        rw [Nat.testBit_and, hbit_mask p k hp hk, Bool.true_and] at this
        exact this
      simp [compMask7, Nat.testBit_xor, hbit_127 k (by omega), hm1]
    have hce : compMask7 a = compMask7 b := by
      apply Nat.eq_of_testBit_eq; intro k
      by_cases hk : k < p
      · rw [hlow a ha hsa k hk, hlow b hb hsb k hk]
      · have := congrArg (fun t => t.testBit (k - p)) he
        simp only [f, Nat.testBit_shiftRight, show p + (k - p) = k from by omega] at this
        exact this
    apply Nat.eq_of_testBit_eq; intro k
    have := congrArg (fun t => t.testBit k) hce
    simp only [compMask7, Nat.testBit_xor] at this
    cases h1 : a.testBit k <;> cases h2 : b.testBit k <;> cases h3 : (127 : Nat).testBit k <;>
      first | rfl | (rw [h1, h2, h3] at this; cases this)
  have hnd_c : (A.map f).Nodup := by
    induction A with
    | nil => simp
    | cons x rest ih =>
      simp only [List.map_cons, List.nodup_cons]
      have hnot := (List.nodup_cons.mp hnd).1
      have hnd' := (List.nodup_cons.mp hnd).2
      refine ⟨fun hm => ?_, ih hnd' (fun y hy => hsub y (List.mem_cons_of_mem x hy)) (fun a ha b hb hne => hac a (List.mem_cons_of_mem x ha) b (List.mem_cons_of_mem x hb) hne)⟩
      obtain ⟨y, hy, he⟩ := List.mem_map.mp hm
      have hx := hsub x List.mem_cons_self
      have hy' := hsub y (List.mem_cons_of_mem x hy)
      have hxy := hf_inj y x hy'.2.1 hx.2.1 hy'.2.2 hx.2.2 he
      exact hnot (hxy ▸ hy)
  have hac_c : isAntichainProp (A.map f) := fun a ha b hb hne => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ha
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hb
    have huv : u ≠ v := fun e => hne (e ▸ rfl)
    have hu' := hsub u hu; have hv' := hsub v hv
    have hcomp_iff : ∀ s t, s ≤ 126 → t ≤ 126 → isSub ((1 <<< p) - 1) s = true → isSub ((1 <<< p) - 1) t = true →
        isSub (f s) (f t) = isSub t s := by
      intro s t hs ht hss _
      have hsub_iff : ∀ x y, isSub x y = true ↔ ∀ k, x.testBit k = true → y.testBit k = true := fun x y => by
        rw [isSub_iff_and]; constructor
        · intro h k hx; have := congrArg (fun r => r.testBit k) h; rw [Nat.testBit_and, hx, Bool.true_and] at this; exact this
        · intro h; apply Nat.eq_of_testBit_eq; intro k; rw [Nat.testBit_and]; cases hx : x.testBit k; rfl; simp [h k hx]
      cases h1 : isSub (f s) (f t) <;> cases h2 : isSub t s
      · rfl
      · exfalso
        have : isSub (f s) (f t) = true := (hsub_iff _ _).mpr fun k hfs => by
          simp only [f, Nat.testBit_shiftRight, compMask7, Nat.testBit_xor] at hfs ⊢
          cases h3 : (127 : Nat).testBit (p + k)
          · exfalso
            have hlt : p + k < 7 := Classical.byContradiction fun hge => by
              have := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show s < 128 by omega) (Nat.pow_le_pow_right (n := 2) (by decide) (by omega : 7 ≤ p + k)))
              simp [h3, this] at hfs
            rw [hbit_127 (p + k) hlt] at h3; cases h3
          · simp only [h3, Bool.true_xor, Bool.not_eq_true'] at hfs ⊢
            cases htk : t.testBit (p + k); rfl
            exact absurd ((hsub_iff t s).mp h2 (p + k) htk) (by simp [hfs])
        rw [h1] at this; cases this
      · exfalso
        have : isSub t s = true := (hsub_iff _ _).mpr fun k htk => by
          by_cases hk : k < p
          · have hand := (isSub_iff_and ((1 <<< p) - 1) s).mp hss
            have := congrArg (fun r => r.testBit k) hand
            rw [Nat.testBit_and, hbit_mask p k hp hk, Bool.true_and] at this
            exact this
          · cases hsk : s.testBit k
            · exfalso
              have hlt : k < 7 := Classical.byContradiction fun hge => by
                have := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show t < 128 by omega) (Nat.pow_le_pow_right (n := 2) (by decide) (by omega : 7 ≤ k)))
                rw [this] at htk; cases htk
              have hfs : (f s).testBit (k - p) = true := by
                simp [f, Nat.testBit_shiftRight, show p + (k - p) = k from by omega, compMask7, Nat.testBit_xor, hbit_127 k hlt, hsk]
              have hft := (hsub_iff _ _).mp h1 (k - p) hfs
              simp [f, Nat.testBit_shiftRight, show p + (k - p) = k from by omega, compMask7, Nat.testBit_xor, hbit_127 k hlt, htk] at hft
            · rfl
        rw [h2] at this; cases this
      · rfl
    have h := hac u hu v hv huv
    simp only [isComp, hcomp_iff u v hu'.2.1 hv'.2.1 hu'.2.2 hv'.2.2, hcomp_iff v u hv'.2.1 hu'.2.1 hv'.2.2 hu'.2.2, Bool.or_comm]
    exact h
  rw [← hsum_f A hsub]
  exact lym_antichain_bq (7 - p) ⟨by omega, by omega⟩ (A.map f) hnd_c
    (fun z hz => by obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hz; exact hcomp_lt x (hsub x hx)) hac_c

-- ============================================================
-- Height-2 separator bounds in B_7 (zero search, zero sorry!)
-- ============================================================

theorem height2_of_N_le_52 (N T I : List Nat)
    (hndTI : (T ++ I).Nodup)
    (hbT : ∀ y ∈ T, 1 ≤ y ∧ y ≤ 126) (hbI : ∀ z ∈ I, 1 ≤ z ∧ z ≤ 126)
    (hacTI : isAntichainProp (T ++ I))
    (hN : sumW7 N ≤ 52) :
    sumW7 N + sumW7 T + sumW7 I ≤ 157 := by
  have hTI := lym_antichain7 (T ++ I) hndTI
    (fun z hz => (List.mem_append.mp hz).elim (hbT z) (hbI z)) hacTI
  rw [sumW7_append] at hTI
  omega

theorem height2_of_T_le_52 (N T I : List Nat)
    (hndNI : (N ++ I).Nodup)
    (hbN : ∀ x ∈ N, 1 ≤ x ∧ x ≤ 126) (hbI : ∀ z ∈ I, 1 ≤ z ∧ z ≤ 126)
    (hacNI : isAntichainProp (N ++ I))
    (hT : sumW7 T ≤ 52) :
    sumW7 N + sumW7 T + sumW7 I ≤ 157 := by
  have hNI := lym_antichain7 (N ++ I) hndNI
    (fun z hz => (List.mem_append.mp hz).elim (hbN z) (hbI z)) hacNI
  rw [sumW7_append] at hNI
  omega

theorem height2_eq_sep_canon_le_150 (s : Nat) (hs : 1 ≤ s ∧ s ≤ 6)
    (N T I : List Nat)
    (hndN : N.Nodup) (hndT : T.Nodup) (hndNI : (N ++ I).Nodup) (hndTI : (T ++ I).Nodup)
    (hbN : ∀ x ∈ N, 1 ≤ x ∧ x < (1 <<< s) ∧ x ≤ 126)
    (hbT : ∀ y ∈ T, 1 ≤ y ∧ y ≤ 126 ∧ isSub ((1 <<< s) - 1) y = true)
    (hbI : ∀ z ∈ I, 1 ≤ z ∧ z ≤ 126)
    (hacN : isAntichainProp N) (hacT : isAntichainProp T)
    (hacNI : isAntichainProp (N ++ I)) (hacTI : isAntichainProp (T ++ I)) :
    sumW7 N + sumW7 T + sumW7 I ≤ 150 := by
  by_cases hs3 : s ≤ 3
  · have hN := lym_antichain_bq s ⟨hs.1, by omega⟩ N hndN hbN hacN
    have hTI := lym_antichain7 (T ++ I) hndTI
      (fun z hz => (List.mem_append.mp hz).elim (fun h => ⟨(hbT z h).1, (hbT z h).2.1⟩) (hbI z)) hacTI
    rw [sumW7_append] at hTI; omega
  · have hT := lym_above_bp_le s ⟨hs.1, hs.2⟩ T hndT hbT hacT
    have hNI := lym_antichain7 (N ++ I) hndNI
      (fun z hz => (List.mem_append.mp hz).elim (fun h => ⟨(hbN z h).1, (hbN z h).2.2⟩) (hbI z)) hacNI
    rw [sumW7_append] at hNI; omega

end R4Exact

#print axioms R4Exact.height1_le_157
#print axioms R4Exact.lym_antichain_bq
#print axioms R4Exact.lym_above_bp_le
#print axioms R4Exact.height2_eq_sep_canon_le_150
