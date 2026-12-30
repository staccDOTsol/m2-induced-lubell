/-
  R4AB15Main.lean - Complete standalone zero-Mathlib closure of the remaining
  (1, 5) subcase in B_7 when 1 in N, 31 not in T, and T contains an element
  NOT > 31 (so 63 in T or 95 in T; swap bits 5/6 WLOG 63 in T).

  Uses R4AB15Ext (ti_no126_by_t6, ti_any_le_90, t_prime_le_50_plus_5_t6,
  m_no_split_le_75) and R4MaxM16.maxM_1_6_le_47 (sumW7 M <= 47).

  Zero Mathlib, zero `sorry`, zero `native_decide`, standard axioms only.
  Author: Jarett Dunn (@staccoverflow).
-/
import R4Core
import R4Sym
import R4AB16
import R4AB16Ext
import R4AB15Ext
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

-- ============================================================
-- 1. Universal 2C2 obstruction between (N0, M, T'):
--    if x1, x2 in N0, m in M, y in T' satisfy
--      x1 < m, !(x2 <= m), !(x1 <= y), x2 < y, incomp(m, y)
--    then (x1, m, x2, y) is an induced 2C2!
-- ============================================================

theorem fishburn_no_split_2C2 (G : List Nat) (hfb : isFishburnProp G)
    {x1 x2 m y : Nat}
    (hx1 : x1 ∈ G) (hx2 : x2 ∈ G) (hm : m ∈ G) (hy : y ∈ G)
    (h1m_lt : isLt x1 m = true) (h2y_lt : isLt x2 y = true)
    (h1y : isSub x1 y = false) (h2m : isSub x2 m = false) : False := by
  rcases hfb x1 hx1 x2 hx2 with h1 | h2
  · have hlt := h1 m hm h1m_lt
    have := (Bool.and_eq_true _ _ |>.mp hlt).2; rw [h2m] at this; cases this
  · have hlt := h2 y hy h2y_lt
    have := (Bool.and_eq_true _ _ |>.mp hlt).2; rw [h1y] at this; cases this

theorem m_y_incomp_of_x1 (x1 m y : Nat)
    (hm_b : 3 ≤ m ∧ m ≤ 29) (hy_b : 65 ≤ y ∧ y ≤ 125)
    (h1m : isSub x1 m = true) (h1y : isSub x1 y = false) :
    isComp m y = false := by
  have hmy : isSub m y = false := by
    cases h : isSub m y; rfl
    exfalso; have := isSub_trans h1m h; rw [this] at h1y; cases h1y
  have hym : isSub y m = false := by
    cases h : isSub y m; rfl
    exfalso
    have := (isSub_iff_and y m).mp h
    have := Nat.and_le_right (n := y) (m := m)
    omega
  simp [isComp, hmy, hym]

-- ============================================================
-- 2. Single universal B_5 fixed-bit subcube LYM helper
--    (handles drop-1, drop-2, drop-3 in one 25-line lemma!)
-- ============================================================

private theorem b5_sum_split (A : List Nat) (p : Nat → Bool) :
    (A.map (fun x => wk7 (2 + M2ExactRamsey.popCount 5 x))).sum =
    ((A.filter p).map (fun x => wk7 (2 + M2ExactRamsey.popCount 5 x))).sum +
    ((A.filter (fun x => !p x)).map (fun x => wk7 (2 + M2ExactRamsey.popCount 5 x))).sum := by
  induction A with
  | nil => simp
  | cons a rs ih =>
    simp only [List.filter_cons, List.map_cons, List.sum_cons]
    cases p a <;> simp <;> omega

private theorem b5_subcube_le (A : List Nat) (fbits : List Nat) (d ones C maxPc : Nat)
    (hnd : A.Nodup)
    (hlt : ∀ x ∈ A, x < 31)
    (hac : isAntichainProp A)
    (hfix : ∀ u ∈ A, ∀ v ∈ A, ∀ k < 5, k ∉ fbits → u.testBit k = v.testBit k)
    (hd : d = fbits.length) (hd5 : d ≤ 5)
    (hb_lt : ∀ b ∈ fbits, b < 5) (hb_nd : fbits.Nodup)
    (hpc : ∀ u ∈ A, M2ExactRamsey.popCount 5 u = ones + M2ExactRamsey.popCount d (projBitsList fbits u))
    (hmax : ∀ u ∈ A, M2ExactRamsey.popCount d (projBitsList fbits u) ≤ maxPc)
    (hstep : ∀ k, 0 ≤ k ∧ k ≤ maxPc ∧ k ≤ d →
      M2ExactRamsey.fact d * wk7 ((2 + ones) + k) ≤ C * (M2ExactRamsey.fact k * M2ExactRamsey.fact (d - k))) :
    (A.map (fun x => wk7 (2 + M2ExactRamsey.popCount 5 x))).sum ≤ C := by
  let Q := A.map (projBitsList fbits)
  have hQ_eq : ∀ u ∈ A, ∀ v ∈ A, projBitsList fbits u = projBitsList fbits v → u = v := by
    intro u hu v hv he
    apply Nat.eq_of_testBit_eq; intro k
    by_cases hk5 : k < 5
    · by_cases hm : k ∈ fbits
      · obtain ⟨j, hj, hbj⟩ := List.getElem_of_mem hm
        have hget : ∀ z, (projBitsList fbits z).testBit j = z.testBit k := fun z => by
          have haux : ∀ (bs : List Nat) (i : Nat),
              (projBitsList bs z).testBit i = match bs[i]? with | some b => z.testBit b | none => false := by
            intro bs; induction bs with
            | nil => intro _; simp [projBitsList]
            | cons b rs ih =>
              intro i; cases i with
              | zero =>
                simp only [projBitsList, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.zero_sub, List.getElem?_cons_zero]
                have h0 : decide (0 ≥ 1) = false := by decide
                rw [h0, Bool.false_and, Bool.or_false]; cases z.testBit b <;> rfl
              | succ m =>
                simp only [projBitsList, Nat.testBit_or, Nat.testBit_shiftLeft, List.getElem?_cons_succ]
                have h0 : (if z.testBit b then (1 : Nat) else 0).testBit (m + 1) = false := by
                  cases z.testBit b
                  · simp
                  · exact Nat.testBit_lt_two_pow (by
                      have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
                      have h2 : 2 ^ (m + 1) = 2 ^ m * 2 := Nat.pow_succ 2 m
                      change 1 < 2 ^ (m + 1); omega)
                rw [h0, Bool.false_or]
                have hge : decide (m + 1 ≥ 1) = true := decide_eq_true (by omega)
                rw [hge, Bool.true_and, Nat.add_sub_cancel]; exact ih m
          rw [haux fbits j, List.getElem?_eq_getElem hj, hbj]
        rw [← hget u, ← hget v, he]
      · exact hfix u hu v hv k hk5 hm
    · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show u < 2 ^ 5 by have := hlt u hu; omega) (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 5 ≤ k))),
          Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show v < 2 ^ 5 by have := hlt v hv; omega) (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 5 ≤ k)))]
  have hQ_sub_eq : ∀ u ∈ A, ∀ v ∈ A, isSub (projBitsList fbits u) (projBitsList fbits v) = isSub u v := by
    intro u hu v hv
    have haux : ∀ z (bs : List Nat) (i : Nat),
        (projBitsList bs z).testBit i = match bs[i]? with | some b => z.testBit b | none => false := by
      intro z bs; induction bs with
      | nil => intro _; simp [projBitsList]
      | cons b rs ih =>
        intro i; cases i with
        | zero =>
          simp only [projBitsList, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.zero_sub, List.getElem?_cons_zero]
          have h0 : decide (0 ≥ 1) = false := by decide
          rw [h0, Bool.false_and, Bool.or_false]; cases z.testBit b <;> rfl
        | succ m =>
          simp only [projBitsList, Nat.testBit_or, Nat.testBit_shiftLeft, List.getElem?_cons_succ]
          have h0 : (if z.testBit b then (1 : Nat) else 0).testBit (m + 1) = false := by
            cases z.testBit b
            · simp
            · exact Nat.testBit_lt_two_pow (by
                have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
                have h2 : 2 ^ (m + 1) = 2 ^ m * 2 := Nat.pow_succ 2 m
                change 1 < 2 ^ (m + 1); omega)
          rw [h0, Bool.false_or]
          have hge : decide (m + 1 ≥ 1) = true := decide_eq_true (by omega)
          rw [hge, Bool.true_and, Nat.add_sub_cancel]; exact ih m
    have h1 : isSub (projBitsList fbits u) (projBitsList fbits v) = true ↔
        ∀ j, (projBitsList fbits u).testBit j = true → (projBitsList fbits v).testBit j = true := by
      rw [isSub_iff_and]; constructor
      · intro he j hj; have := congrArg (fun z => z.testBit j) he
        rw [Nat.testBit_and, hj, Bool.true_and] at this; exact this
      · intro hall; apply Nat.eq_of_testBit_eq; intro j; rw [Nat.testBit_and]
        cases h : (projBitsList fbits u).testBit j
        · simp
        · simp [hall j h]
    have h2 : isSub u v = true ↔ ∀ k, u.testBit k = true → v.testBit k = true := by
      rw [isSub_iff_and]; constructor
      · intro he k hk; have := congrArg (fun z => z.testBit k) he
        rw [Nat.testBit_and, hk, Bool.true_and] at this; exact this
      · intro hall; apply Nat.eq_of_testBit_eq; intro k; rw [Nat.testBit_and]
        cases h : u.testBit k
        · simp
        · simp [hall k h]
    apply Bool.eq_iff_iff.mpr; rw [h1, h2]
    constructor
    · intro hall k huk
      by_cases hm : k ∈ fbits
      · obtain ⟨j, hj, hbj⟩ := List.getElem_of_mem hm
        have hpu : (projBitsList fbits u).testBit j = true := by
          rw [haux u fbits j, List.getElem?_eq_getElem hj, hbj]; exact huk
        have hpv := hall j hpu
        rwa [haux v fbits j, List.getElem?_eq_getElem hj, hbj] at hpv
      · by_cases hk5 : k < 5
        · rw [← hfix u hu v hv k hk5 hm]; exact huk
        · exfalso
          have := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show u < 2 ^ 5 by have := hlt u hu; omega) (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 5 ≤ k)))
          rw [this] at huk; cases huk
    · intro hall j hpj
      rw [haux u fbits j] at hpj; rw [haux v fbits j]
      cases hg : fbits[j]? with
      | none => rw [hg] at hpj; cases hpj
      | some b => rw [hg] at hpj; exact hall b hpj
  have hQ_nd : Q.Nodup := map_nodup_of_inj hnd hQ_eq
  have hQ_ac : isAntichainProp Q := fun a ha b hb hab => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ha
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hb
    have huv : u ≠ v := fun e => hab (by rw [e])
    simp only [isComp, hQ_sub_eq u hu v hv, hQ_sub_eq v hv u hu]
    exact hac u hu v hv huv
  have hQ_lt : ∀ q ∈ Q, q < (1 <<< d) := fun q hq => by
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp hq
    have hlt_len : ∀ (bs : List Nat), projBitsList bs u < (1 <<< bs.length) := fun bs => by
      induction bs with
      | nil => simp [projBitsList]
      | cons b rs ih =>
        simp only [projBitsList, List.length_cons]
        have hpow : 1 <<< (rs.length + 1) = 2 * (1 <<< rs.length) := by
          simp [Nat.shiftLeft_eq, Nat.pow_succ]; omega
        rw [hpow]
        have hor : (if u.testBit b then 1 else 0) ||| (projBitsList rs u <<< 1) =
            (if u.testBit b then 1 else 0) + 2 * projBitsList rs u := by
          apply Nat.eq_of_testBit_eq; intro j
          cases j with
          | zero =>
            simp only [Nat.testBit_or, Nat.testBit_shiftLeft, Nat.zero_sub]
            have h0 : decide (0 ≥ 1) = false := by decide
            rw [h0, Bool.false_and, Bool.or_false]; cases u.testBit b <;> simp [Nat.testBit_zero]
          | succ m =>
            simp only [Nat.testBit_or, Nat.testBit_shiftLeft]
            have h0 : (if u.testBit b then (1 : Nat) else 0).testBit (m + 1) = false := by
              cases u.testBit b
              · simp
              · exact Nat.testBit_lt_two_pow (by
                  have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
                  have h2 : 2 ^ (m + 1) = 2 ^ m * 2 := Nat.pow_succ 2 m
                  change 1 < 2 ^ (m + 1); omega)
            rw [h0, Bool.false_or]
            have hge : decide (m + 1 ≥ 1) = true := decide_eq_true (by omega)
            rw [hge, Bool.true_and, Nat.add_sub_cancel]
            cases u.testBit b
            · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add, Nat.testBit_eq_decide_div_mod_eq]
              have : 2 * projBitsList rs u / 2 ^ (m + 1) = projBitsList rs u / 2 ^ m := by
                rw [Nat.pow_succ, Nat.mul_comm (2 ^ m) 2, Nat.mul_div_mul_left _ _ (by decide)]
              rw [this]
            · simp only [↓reduceIte, Nat.testBit_eq_decide_div_mod_eq]
              have : (1 + 2 * projBitsList rs u) / 2 ^ (m + 1) = projBitsList rs u / 2 ^ m := by
                rw [Nat.pow_succ, Nat.mul_comm (2 ^ m) 2, ← Nat.div_div_eq_div_mul]
                have : (1 + 2 * projBitsList rs u) / 2 = projBitsList rs u := by omega
                rw [this]
              rw [this]
        rw [hor]; simp only [Nat.shiftLeft_eq, Nat.one_mul] at ih
        cases u.testBit b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
    rw [hd]; exact hlt_len fbits
  have hQ_sub : ∀ q ∈ Q, q < (1 <<< d) ∧ 0 ≤ M2ExactRamsey.popCount d q ∧ M2ExactRamsey.popCount d q ≤ maxPc :=
    fun q hq => by
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hq
      exact ⟨hQ_lt _ hq, Nat.zero_le _, hmax u hu⟩
  have hsum_eq : (A.map (fun x => wk7 (2 + M2ExactRamsey.popCount 5 x))).sum =
      (Q.map (fun q => wk7 ((2 + ones) + M2ExactRamsey.popCount d q))).sum := by
    have haux : ∀ xs : List Nat, (∀ u ∈ xs, u ∈ A) →
        (xs.map (fun x => wk7 (2 + M2ExactRamsey.popCount 5 x))).sum =
        ((xs.map (projBitsList fbits)).map (fun q => wk7 ((2 + ones) + M2ExactRamsey.popCount d q))).sum := by
      intro xs; induction xs with
      | nil => intro _; simp
      | cons u rs ih =>
        intro hm; have hu := hm u List.mem_cons_self
        have heq : 2 + M2ExactRamsey.popCount 5 u = (2 + ones) + M2ExactRamsey.popCount d (projBitsList fbits u) := by
          have := hpc u hu; omega
        simp only [List.map_cons, List.sum_cons, heq, ih (fun z hz => hm z (List.mem_cons_of_mem u hz))]
    exact haux A (fun _ h => h)
  rw [hsum_eq]
  exact lym_subcube_cap d (2 + ones) C 0 maxPc hd5 hstep Q hQ_nd hQ_sub hQ_ac

-- Helper: popCount d (projBitsList fbits u) = number of bits of u in fbits
private theorem popCount_proj_eq_filter (u : Nat) (fbits : List Nat) (d : Nat) (hd : d = fbits.length) :
    M2ExactRamsey.popCount d (projBitsList fbits u) = (fbits.filter (fun b => u.testBit b)).length := by
  subst hd
  induction fbits with
  | nil => rfl
  | cons b rs ih =>
    simp only [projBitsList, List.length_cons, M2ExactRamsey.popCount, List.filter_cons]
    have hmod : ((if u.testBit b then 1 else 0) ||| (projBitsList rs u <<< 1)) &&& 1 =
        if u.testBit b then 1 else 0 := by
      cases u.testBit b <;> simp [Nat.and_one_is_mod, Nat.shiftLeft_eq]
    have hshr : ((if u.testBit b then 1 else 0) ||| (projBitsList rs u <<< 1)) >>> 1 =
        projBitsList rs u := by
      apply Nat.eq_of_testBit_eq; intro j
      simp only [Nat.testBit_shiftRight, Nat.testBit_or, Nat.testBit_shiftLeft]
      have h0 : (if u.testBit b then (1 : Nat) else 0).testBit (1 + j) = false := by
        cases u.testBit b
        · simp
        · exact Nat.testBit_lt_two_pow (by
            have h1' : 1 ≤ 2 ^ j := Nat.one_le_two_pow
            have h2' : 2 ^ (1 + j) = 2 * 2 ^ j := by rw [Nat.add_comm, Nat.pow_succ, Nat.mul_comm]
            change 1 < 2 ^ (1 + j); omega)
      rw [h0, Bool.false_or]
      have hge : decide (1 + j ≥ 1) = true := decide_eq_true (by omega)
      rw [hge, Bool.true_and, Nat.add_sub_cancel_left]
    rw [hmod, hshr, ih]
    cases u.testBit b <;> simp <;> omega

-- Helper: quick projection of B_5 onto bits NOT in `fixed` (size <= 3)
private theorem b5_drop_le (A : List Nat) (fixed : List Nat) (ones C maxPc : Nat)
    (hnd : A.Nodup) (hlt : ∀ x ∈ A, x < 31) (hac : isAntichainProp A)
    (hfx_nd : fixed.Nodup) (hfx_lt : ∀ b ∈ fixed, b < 5)
    (hfix : ∀ u ∈ A, ∀ v ∈ A, ∀ b ∈ fixed, u.testBit b = v.testBit b)
    (hones : ∀ u ∈ A, (fixed.filter (fun b => u.testBit b)).length = ones)
    (hmax : ∀ u ∈ A, M2ExactRamsey.popCount 5 u ≤ ones + maxPc)
    (hstep : ∀ k, 0 ≤ k ∧ k ≤ maxPc ∧ k ≤ 5 - fixed.length →
      M2ExactRamsey.fact (5 - fixed.length) * wk7 ((2 + ones) + k) ≤
        C * (M2ExactRamsey.fact k * M2ExactRamsey.fact ((5 - fixed.length) - k))) :
    (A.map (fun x => wk7 (2 + M2ExactRamsey.popCount 5 x))).sum ≤ C := by
  let fbits := (List.range 5).filter (fun j => !decide (j ∈ fixed))
  have hfb_nd : fbits.Nodup := (List.nodup_range (n := 5)).filter _
  have hfb_lt : ∀ b ∈ fbits, b < 5 := fun b hb => List.mem_range.mp (List.mem_filter.mp hb).1
  have hfb_len : 5 - fixed.length = fbits.length := by
    have h1 : fbits.length + ((List.range 5).filter (fun j => decide (j ∈ fixed))).length = 5 := by
      have haux : ∀ xs : List Nat,
          (xs.filter (fun j => !decide (j ∈ fixed))).length +
          (xs.filter (fun j => decide (j ∈ fixed))).length = xs.length := by
        intro xs; induction xs with
        | nil => simp
        | cons a rs ih =>
          simp only [List.filter_cons]
          by_cases hm : a ∈ fixed
          · have h1' : decide (a ∈ fixed) = true := decide_eq_true hm
            rw [h1']; simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, List.length_cons]; omega
          · have h1' : decide (a ∈ fixed) = false := decide_eq_false hm
            rw [h1']; simp only [Bool.not_false, Bool.false_eq_true, ↓reduceIte, List.length_cons]; omega
      simpa [List.length_range] using haux (List.range 5)
    have h2 : ((List.range 5).filter (fun j => decide (j ∈ fixed))).length = fixed.length :=
      Nat.le_antisymm
        (list_len_le_of_nodup_subset _ _ ((List.nodup_range (n := 5)).filter _)
          (fun j hj => decide_eq_true_eq.mp (List.mem_filter.mp hj).2))
        (list_len_le_of_nodup_subset _ _ hfx_nd
          (fun j hj => List.mem_filter.mpr ⟨List.mem_range.mpr (hfx_lt j hj), decide_eq_true hj⟩))
    omega
  have hpc_eq : ∀ u ∈ A, M2ExactRamsey.popCount 5 u = ones + M2ExactRamsey.popCount (5 - fixed.length) (projBitsList fbits u) := by
    intro u hu
    rw [popCount_proj_eq_filter u fbits _ hfb_len, ← hones u hu]
    have h5 : M2ExactRamsey.popCount 5 u = ((List.range 5).filter (fun j => u.testBit j)).length := by
      have hc : (List.range 32).all (fun t => M2ExactRamsey.popCount 5 t == ((List.range 5).filter (fun j => t.testBit j)).length) = true := by decide
      exact beq_iff_eq.mp (List.all_eq_true.mp hc u (List.mem_range.mpr (by have := hlt u hu; omega)))
    rw [h5]
    have hsp : ∀ xs : List Nat,
        (xs.filter (fun j => u.testBit j)).length =
        (xs.filter (fun j => decide (j ∈ fixed) && u.testBit j)).length +
        (xs.filter (fun j => !decide (j ∈ fixed) && u.testBit j)).length := by
      intro xs; induction xs with
      | nil => simp
      | cons a rs ih =>
        simp only [List.filter_cons]
        by_cases hm : a ∈ fixed
        · have h1' : decide (a ∈ fixed) = true := decide_eq_true hm
          rw [h1']; cases u.testBit a <;> simp [ih] <;> omega
        · have h1' : decide (a ∈ fixed) = false := decide_eq_false hm
          rw [h1']; cases u.testBit a <;> simp [ih] <;> omega
    rw [hsp (List.range 5)]
    have he1 : ((List.range 5).filter (fun j => decide (j ∈ fixed) && u.testBit j)).length =
        (fixed.filter (fun b => u.testBit b)).length :=
      Nat.le_antisymm
        (list_len_le_of_nodup_subset _ _ ((List.nodup_range (n := 5)).filter _)
          (fun j hj => by
            have ⟨hm, hb⟩ := Bool.and_eq_true _ _ |>.mp (List.mem_filter.mp hj).2
            exact List.mem_filter.mpr ⟨decide_eq_true_eq.mp hm, hb⟩))
        (list_len_le_of_nodup_subset _ _ (hfx_nd.filter _)
          (fun j hj => by
            have ⟨hm, hb⟩ := List.mem_filter.mp hj
            exact List.mem_filter.mpr ⟨List.mem_range.mpr (hfx_lt j hm), by simp [hm, hb]⟩))
    have he2 : ((List.range 5).filter (fun j => !decide (j ∈ fixed) && u.testBit j)).length =
        (fbits.filter (fun b => u.testBit b)).length :=
      Nat.le_antisymm
        (list_len_le_of_nodup_subset _ _ ((List.nodup_range (n := 5)).filter _)
          (fun j hj => by
            have ⟨hr, h2⟩ := List.mem_filter.mp hj
            have ⟨hm, hb⟩ := Bool.and_eq_true _ _ |>.mp h2
            exact List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hr, hm⟩, hb⟩))
        (list_len_le_of_nodup_subset _ _ (hfb_nd.filter _)
          (fun j hj => by
            have ⟨hfb, hb⟩ := List.mem_filter.mp hj
            have ⟨hr, hm⟩ := List.mem_filter.mp hfb
            exact List.mem_filter.mpr ⟨hr, by simp [hm, hb]⟩))
    rw [he1, he2]
  exact b5_sum_split A (fun _ => true) ▸ by
    have hft : A.filter (fun _ => true) = A := List.filter_eq_self.mpr (fun _ _ => rfl)
    have hff : A.filter (fun _ => !true) = [] := by simp
    rw [hft, hff]; simp only [List.map_nil, List.sum_nil, Nat.add_zero]
    exact b5_subcube_le A fbits (5 - fixed.length) ones C maxPc hnd hlt hac
      (fun u hu v hv k hk5 hkn =>
        hfix u hu v hv k (by
          by_cases hm : k ∈ fixed; exact hm
          exfalso; exact hkn (List.mem_filter.mpr ⟨List.mem_range.mpr hk5, by simp [hm]⟩)))
      hfb_len (by omega) hfb_lt hfb_nd hpc_eq
      (fun u hu => by have := hpc_eq u hu; have := hmax u hu; omega)
      hstep

-- ============================================================
-- 3. Clean B_5 antichain bound avoiding a single z0 in I:
--      popCount7 z0 = 2 (k = 1) => sumW7 T' <= 20
--      popCount7 z0 = 3 (k = 2) => sumW7 T' <= 35
--      popCount7 z0 = 4 (k = 3) => sumW7 T' <= 45
--      popCount7 z0 = 5 (k = 4) => sumW7 T' <= 60
-- ============================================================

-- Helper: any antichain A in {0..30} avoiding z' = {b1, b2} (with popCount <= 3) has sum <= 35!
private theorem b5_avoid_pair_ple3_le_35 (A : List Nat) (b1 b2 : Nat)
    (hnd : A.Nodup) (hlt : ∀ x ∈ A, x < 31) (hac : isAntichainProp A)
    (hb12 : b1 < b2) (hb2 : b2 < 5)
    (hle3 : ∀ u ∈ A, M2ExactRamsey.popCount 5 u ≤ 3)
    (hav : ∀ u ∈ A, u.testBit b1 = false ∨ u.testBit b2 = false) :
    (A.map (fun x => wk7 (2 + M2ExactRamsey.popCount 5 x))).sum ≤ 35 := by
  let A0 := A.filter (fun u => !u.testBit b1)
  let A1 := A.filter (fun u => u.testBit b1)
  have hsp := b5_sum_split A (fun u => !u.testBit b1)
  have hA1_eq : A.filter (fun u => !(!u.testBit b1)) = A1 := by
    apply List.filter_congr; intro u _; simp
  rw [hA1_eq] at hsp
  have h0 : (A0.map (fun x => wk7 (2 + M2ExactRamsey.popCount 5 x))).sum ≤ 20 :=
    b5_drop_le A0 [b1] 0 20 3 (hnd.filter _) (fun x hx => hlt x (List.mem_filter.mp hx).1)
      (fun a ha b hb hne => hac a (List.mem_filter.mp ha).1 b (List.mem_filter.mp hb).1 hne)
      (by simp) (fun b hb => by simp at hb; subst hb; omega)
      (fun u hu v hv b hb => by
        simp at hb; rw [hb]
        have h1 : u.testBit b1 = false := by simpa using (List.mem_filter.mp hu).2
        have h2 : v.testBit b1 = false := by simpa using (List.mem_filter.mp hv).2
        rw [h1, h2])
      (fun u hu => by
        have h1 : u.testBit b1 = false := by simpa using (List.mem_filter.mp hu).2
        simp [h1])
      (fun u hu => by simpa using hle3 u (List.mem_filter.mp hu).1)
      (fun k hk => by
        have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
        rcases this with rfl|rfl|rfl|rfl <;> (dsimp only [List.length_cons, List.length_nil]; decide))
  have h1 : (A1.map (fun x => wk7 (2 + M2ExactRamsey.popCount 5 x))).sum ≤ 15 :=
    b5_drop_le A1 [b1, b2] 1 15 2 (hnd.filter _) (fun x hx => hlt x (List.mem_filter.mp hx).1)
      (fun a ha b hb hne => hac a (List.mem_filter.mp ha).1 b (List.mem_filter.mp hb).1 hne)
      (by simp; omega)
      (fun b hb => by simp at hb; rcases hb with rfl | rfl <;> omega)
      (fun u hu v hv b hb => by
        simp at hb
        have hu1 : u.testBit b1 = true := (List.mem_filter.mp hu).2
        have hv1 : v.testBit b1 = true := (List.mem_filter.mp hv).2
        have hu2 : u.testBit b2 = false := (hav u (List.mem_filter.mp hu).1).elim (fun h => by rw [h] at hu1; cases hu1) id
        have hv2 : v.testBit b2 = false := (hav v (List.mem_filter.mp hv).1).elim (fun h => by rw [h] at hv1; cases hv1) id
        rcases hb with h | h
        · rw [h, hu1, hv1]
        · rw [h, hu2, hv2])
      (fun u hu => by
        have hu1 : u.testBit b1 = true := (List.mem_filter.mp hu).2
        have hu2 : u.testBit b2 = false := (hav u (List.mem_filter.mp hu).1).elim (fun h => by rw [h] at hu1; cases hu1) id
        simp [hu1, hu2])
      (fun u hu => by have := hle3 u (List.mem_filter.mp hu).1; omega)
      (fun k hk => by
        have : k = 0 ∨ k = 1 ∨ k = 2 := by omega
        rcases this with rfl|rfl|rfl <;> (dsimp only [List.length_cons, List.length_nil]; decide))
  exact Nat.le_trans (Nat.le_of_eq hsp) (Nat.add_le_add h0 h1)

-- Helper: any antichain A in {0..30} avoiding z' = {b1, b2, b3} (with popCount <= 3) has sum <= 45!
private theorem b5_avoid_triple_ple3_le_45 (A : List Nat) (b1 b2 b3 : Nat)
    (hnd : A.Nodup) (hlt : ∀ x ∈ A, x < 31) (hac : isAntichainProp A)
    (hb12 : b1 < b2) (hb23 : b2 < b3) (hb3 : b3 < 5)
    (hle3 : ∀ u ∈ A, M2ExactRamsey.popCount 5 u ≤ 3)
    (hav : ∀ u ∈ A, u.testBit b1 = false ∨ u.testBit b2 = false ∨ u.testBit b3 = false) :
    (A.map (fun x => wk7 (2 + M2ExactRamsey.popCount 5 x))).sum ≤ 45 := by
  let A0 := A.filter (fun u => !u.testBit b1)
  let A1 := A.filter (fun u => u.testBit b1)
  have hsp1 := b5_sum_split A (fun u => !u.testBit b1)
  have hA1_eq : A.filter (fun u => !(!u.testBit b1)) = A1 := by
    apply List.filter_congr; intro u _; simp
  rw [hA1_eq] at hsp1
  let B0 := A1.filter (fun u => !u.testBit b2)
  let B1 := A1.filter (fun u => u.testBit b2)
  have hsp2 := b5_sum_split A1 (fun u => !u.testBit b2)
  have hB1_eq : A1.filter (fun u => !(!u.testBit b2)) = B1 := by
    apply List.filter_congr; intro u _; simp
  rw [hB1_eq] at hsp2
  have hA0 : (A0.map (fun x => wk7 (2 + M2ExactRamsey.popCount 5 x))).sum ≤ 20 :=
    b5_drop_le A0 [b1] 0 20 3 (hnd.filter _) (fun x hx => hlt x (List.mem_filter.mp hx).1)
      (fun a ha b hb hne => hac a (List.mem_filter.mp ha).1 b (List.mem_filter.mp hb).1 hne)
      (by simp) (fun b hb => by simp at hb; subst hb; omega)
      (fun u hu v hv b hb => by
        simp at hb; rw [hb]
        have h1 : u.testBit b1 = false := by simpa using (List.mem_filter.mp hu).2
        have h2 : v.testBit b1 = false := by simpa using (List.mem_filter.mp hv).2
        rw [h1, h2])
      (fun u hu => by
        have h1 : u.testBit b1 = false := by simpa using (List.mem_filter.mp hu).2
        simp [List.filter_cons, h1])
      (fun u hu => by simpa using hle3 u (List.mem_filter.mp hu).1)
      (fun k hk => by
        simp only [List.length_cons, List.length_nil] at hk ⊢
        have : k=0∨k=1∨k=2∨k=3 := by omega
        rcases this with rfl|rfl|rfl|rfl <;> decide)
  have hB0 : (B0.map (fun x => wk7 (2 + M2ExactRamsey.popCount 5 x))).sum ≤ 15 :=
    b5_drop_le B0 [b1, b2] 1 15 2 ((hnd.filter _).filter _)
      (fun x hx => hlt x (List.mem_filter.mp (List.mem_filter.mp hx).1).1)
      (fun a ha b hb hne => hac a (List.mem_filter.mp (List.mem_filter.mp ha).1).1 b (List.mem_filter.mp (List.mem_filter.mp hb).1).1 hne)
      (by simp; omega) (fun b hb => by simp at hb; rcases hb with rfl | rfl <;> omega)
      (fun u hu v hv b hb => by
        simp at hb
        have hu1 : u.testBit b1 = true := (List.mem_filter.mp (List.mem_filter.mp hu).1).2
        have hv1 : v.testBit b1 = true := (List.mem_filter.mp (List.mem_filter.mp hv).1).2
        have hu2 : u.testBit b2 = false := by simpa using (List.mem_filter.mp hu).2
        have hv2 : v.testBit b2 = false := by simpa using (List.mem_filter.mp hv).2
        rcases hb with h | h; rw [h, hu1, hv1]; rw [h, hu2, hv2])
      (fun u hu => by
        have hu1 : u.testBit b1 = true := (List.mem_filter.mp (List.mem_filter.mp hu).1).2
        have hu2 : u.testBit b2 = false := by simpa using (List.mem_filter.mp hu).2
        simp [hu1, hu2])
      (fun u hu => by have := hle3 u (List.mem_filter.mp (List.mem_filter.mp hu).1).1; omega)
      (fun k hk => by
        simp only [List.length_cons, List.length_nil] at hk ⊢
        have : k=0∨k=1∨k=2 := by omega
        rcases this with rfl|rfl|rfl <;> decide)
  have hB1 : (B1.map (fun x => wk7 (2 + M2ExactRamsey.popCount 5 x))).sum ≤ 10 :=
    b5_drop_le B1 [b1, b2, b3] 2 10 1 ((hnd.filter _).filter _)
      (fun x hx => hlt x (List.mem_filter.mp (List.mem_filter.mp hx).1).1)
      (fun a ha b hb hne => hac a (List.mem_filter.mp (List.mem_filter.mp ha).1).1 b (List.mem_filter.mp (List.mem_filter.mp hb).1).1 hne)
      (by simp; omega) (fun b hb => by simp at hb; rcases hb with rfl | rfl | rfl <;> omega)
      (fun u hu v hv b hb => by
        simp at hb
        have hu1 : u.testBit b1 = true := (List.mem_filter.mp (List.mem_filter.mp hu).1).2
        have hv1 : v.testBit b1 = true := (List.mem_filter.mp (List.mem_filter.mp hv).1).2
        have hu2 : u.testBit b2 = true := (List.mem_filter.mp hu).2
        have hv2 : v.testBit b2 = true := (List.mem_filter.mp hv).2
        have hu3 : u.testBit b3 = false := by
          rcases hav u (List.mem_filter.mp (List.mem_filter.mp hu).1).1 with h|h|h
          · rw [h] at hu1; cases hu1
          · rw [h] at hu2; cases hu2
          · exact h
        have hv3 : v.testBit b3 = false := by
          rcases hav v (List.mem_filter.mp (List.mem_filter.mp hv).1).1 with h|h|h
          · rw [h] at hv1; cases hv1
          · rw [h] at hv2; cases hv2
          · exact h
        rcases hb with h | h | h; rw [h, hu1, hv1]; rw [h, hu2, hv2]; rw [h, hu3, hv3])
      (fun u hu => by
        have hu1 : u.testBit b1 = true := (List.mem_filter.mp (List.mem_filter.mp hu).1).2
        have hu2 : u.testBit b2 = true := (List.mem_filter.mp hu).2
        have hu3 : u.testBit b3 = false := by
          rcases hav u (List.mem_filter.mp (List.mem_filter.mp hu).1).1 with h|h|h
          · rw [h] at hu1; cases hu1
          · rw [h] at hu2; cases hu2
          · exact h
        simp [hu1, hu2, hu3])
      (fun u hu => by have := hle3 u (List.mem_filter.mp (List.mem_filter.mp hu).1).1; omega)
      (fun k hk => by
        simp only [List.length_cons, List.length_nil] at hk ⊢
        have : k=0∨k=1 := by omega
        rcases this with rfl|rfl <;> decide)
  exact Nat.le_trans (Nat.le_of_eq hsp1) (Nat.add_le_add hA0 (Nat.le_trans (Nat.le_of_eq hsp2) (Nat.add_le_add hB0 hB1)))

-- Main clean theorem: T' avoiding z0 in {66..124} even with bit 6 = 1!
theorem t_prime_avoid_z0_le (T' : List Nat) (z0 : Nat) (hnd : T'.Nodup)
    (hz0 : 66 ≤ z0 ∧ z0 ≤ 124 ∧ z0.testBit 0 = false ∧ z0.testBit 6 = true)
    (hbT : ∀ y ∈ T', 65 ≤ y ∧ y ≤ 125 ∧ y.testBit 0 = true ∧ y.testBit 6 = true ∧ isSub z0 y = false)
    (hac : isAntichainProp T') :
    sumW7 T' ≤ (match popCount7 z0 with | 2 => 20 | 3 => 35 | 4 => 45 | _ => 75) := by
  let bits := [1, 2, 3, 4, 5]
  let z' := projBitsList bits z0
  let P := T'.map (projBitsList bits)
  have hz0m : z0 % 2 = 0 := by have := Nat.testBit_zero z0; rw [hz0.2.2.1] at this; simpa using this.symm
  have hP_nd : P.Nodup := map_nodup_of_inj hnd (fun u hu v hv he => by
    have hub := hbT u hu; have hvb := hbT v hv
    have hum : u % 2 = 1 := by have := Nat.testBit_zero u; rw [hub.2.2.1] at this; simpa using this.symm
    have hvm : v % 2 = 1 := by have := Nat.testBit_zero v; rw [hvb.2.2.1] at this; simpa using this.symm
    have hc : (List.range' 65 61).all (fun x => !(x.testBit 0 && x.testBit 6) ||
      (List.range' 65 61).all (fun y => !(y.testBit 0 && y.testBit 6) ||
        !(projBitsList bits x == projBitsList bits y) || (x == y))) = true := by decide
    have h1 := List.all_eq_true.mp hc u (List.mem_range'.mpr ⟨u - 65, by omega, by omega⟩)
    simp [hum, hub.2.2.2.1] at h1
    have h2 := h1 v (by omega) (by omega)
    simp [hvm, hvb.2.2.2.1, he] at h2; exact h2)
  have hP_lt : ∀ p ∈ P, p < 31 := fun p hp => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hp
    have hyb := hbT y hy
    have hym : y % 2 = 1 := by have := Nat.testBit_zero y; rw [hyb.2.2.1] at this; simpa using this.symm
    have hc : (List.range' 65 61).all (fun t => !(t.testBit 0 && t.testBit 6) || decide (projBitsList bits t < 31)) = true := by decide
    have hh := List.all_eq_true.mp hc y (List.mem_range'.mpr ⟨y - 65, by omega, by omega⟩)
    simp [hym, hyb.2.2.2.1] at hh; exact hh
  have hP_ac : isAntichainProp P := fun a ha b hb hab => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ha
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hb
    have huv : u ≠ v := fun e => hab (by rw [e])
    have hub := hbT u hu; have hvb := hbT v hv
    have hum : u % 2 = 1 := by have := Nat.testBit_zero u; rw [hub.2.2.1] at this; simpa using this.symm
    have hvm : v % 2 = 1 := by have := Nat.testBit_zero v; rw [hvb.2.2.1] at this; simpa using this.symm
    have hc : (List.range' 65 61).all (fun x => !(x.testBit 0 && x.testBit 6) ||
      (List.range' 65 61).all (fun y => !(y.testBit 0 && y.testBit 6) ||
        (isComp (projBitsList bits x) (projBitsList bits y) == isComp x y))) = true := by decide
    have h1 := List.all_eq_true.mp hc u (List.mem_range'.mpr ⟨u - 65, by omega, by omega⟩)
    simp [hum, hub.2.2.2.1] at h1
    have h2 := h1 v (by omega) (by omega)
    simp [hvm, hvb.2.2.2.1] at h2
    rw [h2]; exact hac u hu v hv huv
  have hP_av : ∀ p ∈ P, isSub z' p = false := fun p hp => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hp
    have hyb := hbT y hy
    have hym : y % 2 = 1 := by have := Nat.testBit_zero y; rw [hyb.2.2.1] at this; simpa using this.symm
    have hc : (List.range' 66 59).all (fun z => !(z.testBit 0 == false && z.testBit 6) ||
      (List.range' 65 61).all (fun t => !(t.testBit 0 && t.testBit 6) ||
        isSub z t || !isSub (projBitsList bits z) (projBitsList bits t))) = true := by decide
    have h1 := List.all_eq_true.mp hc z0 (List.mem_range'.mpr ⟨z0 - 66, by omega, by omega⟩)
    simp [hz0m, hz0.2.2.2] at h1
    have h2 := h1 y (by omega) (by omega)
    simp [hym, hyb.2.2.2.1, hyb.2.2.2.2] at h2; exact h2
  have hz'_lt : z' < 32 := by
    have hc : (List.range' 66 59).all (fun u => decide (projBitsList bits u < 32)) = true := by decide
    exact decide_eq_true_eq.mp (List.all_eq_true.mp hc z0 (List.mem_range'.mpr ⟨z0 - 66, by omega, by omega⟩))
  have hz'_pc : M2ExactRamsey.popCount 5 z' + 1 = popCount7 z0 := by
    have hc : (List.range' 66 59).all (fun t => !(t.testBit 0 == false && t.testBit 6) ||
      (M2ExactRamsey.popCount 5 (projBitsList bits t) + 1 == popCount7 t)) = true := by decide
    have hh := List.all_eq_true.mp hc z0 (List.mem_range'.mpr ⟨z0 - 66, by omega, by omega⟩)
    simp [hz0m, hz0.2.2.2] at hh; exact hh
  have hz0_pc : 2 ≤ popCount7 z0 ∧ popCount7 z0 ≤ 5 := by
    have hc : (List.range' 66 59).all (fun t => !(t.testBit 0 == false && t.testBit 6) ||
      decide (2 ≤ popCount7 t ∧ popCount7 t ≤ 5)) = true := by decide
    have hh := List.all_eq_true.mp hc z0 (List.mem_range'.mpr ⟨z0 - 66, by omega, by omega⟩)
    simp [hz0m, hz0.2.2.2] at hh; exact hh
  have hsum_eq : sumW7 T' = (P.map (fun p => wk7 (2 + M2ExactRamsey.popCount 5 p))).sum := by
    have haux : ∀ xs : List Nat, (∀ y ∈ xs, 65 ≤ y ∧ y ≤ 125 ∧ y.testBit 0 = true ∧ y.testBit 6 = true) →
        sumW7 xs = ((xs.map (projBitsList bits)).map (fun p => wk7 (2 + M2ExactRamsey.popCount 5 p))).sum := by
      intro xs; induction xs with
      | nil => intro _; simp [sumW7]
      | cons y rs ih =>
        intro hb
        have ⟨h1, h2, h0, h6⟩ := hb y List.mem_cons_self
        have hym : y % 2 = 1 := by have := Nat.testBit_zero y; rw [h0] at this; simpa using this.symm
        have hc : (List.range' 65 61).all (fun t => !(t.testBit 0 && t.testBit 6) ||
          (w7 t == wk7 (2 + M2ExactRamsey.popCount 5 (projBitsList bits t)))) = true := by decide
        have hh := List.all_eq_true.mp hc y (List.mem_range'.mpr ⟨y - 65, by omega, by omega⟩)
        simp [hym, h6] at hh
        simp only [sumW7, List.map_cons, List.sum_cons, hh, ih (fun z hz => hb z (List.mem_cons_of_mem y hz))]
    exact haux T' (fun y hy => ⟨(hbT y hy).1, (hbT y hy).2.1, (hbT y hy).2.2.1, (hbT y hy).2.2.2.1⟩)
  rw [hsum_eq]
  have hP_le4 : ∀ u ∈ P, M2ExactRamsey.popCount 5 u ≤ 4 := fun u hu => by
    have hc : (List.range 31).all (fun x => decide (M2ExactRamsey.popCount 5 x ≤ 4)) = true := by decide
    exact decide_eq_true_eq.mp (List.all_eq_true.mp hc u (List.mem_range.mpr (hP_lt u hu)))
  have hP4_sum : ∀ Q : List Nat, (∀ p ∈ Q, M2ExactRamsey.popCount 5 p = 4) →
      (Q.map (fun p => wk7 (2 + M2ExactRamsey.popCount 5 p))).sum = 15 * Q.length := by
    intro Q; induction Q with
    | nil => intro _; simp
    | cons a rs ih =>
      intro hp; simp only [List.map_cons, List.sum_cons, List.length_cons, hp a List.mem_cons_self]
      have := ih (fun q hq => hp q (List.mem_cons_of_mem a hq))
      have hw : wk7 (2 + 4) = 15 := rfl
      rw [hw]; omega
  have hsub_co : ∀ b < 5, ∀ u ∈ P, u.testBit b = false → isSub u (31 ^^^ (1 <<< b)) = true := fun b hb u hu hf => by
    have hc : (List.range 5).all (fun c => (List.range 31).all (fun x => x.testBit c || isSub x (31 ^^^ (1 <<< c)))) = true := by decide
    have hh := List.all_eq_true.mp (List.all_eq_true.mp hc b (List.mem_range.mpr hb)) u (List.mem_range.mpr (hP_lt u hu))
    simp [hf] at hh; exact hh
  have h_all_bits : ∀ u ∈ P, ∀ b < 5, (31 ^^^ (1 <<< b)) ∈ P → M2ExactRamsey.popCount 5 u ≠ 4 → u.testBit b = true :=
    fun u hu b hb hco hne4 => by
      have hne : u ≠ 31 ^^^ (1 <<< b) := fun e => by
        apply hne4; rw [e]
        have hc : (List.range 5).all (fun c => M2ExactRamsey.popCount 5 (31 ^^^ (1 <<< c)) == 4) = true := by decide
        exact beq_iff_eq.mp (List.all_eq_true.mp hc b (List.mem_range.mpr hb))
      have hns := (Bool.or_eq_false_iff.mp (hP_ac u hu _ hco hne)).1
      cases h : u.testBit b
      · exfalso; rw [hsub_co b hb u hu h] at hns; cases hns
      · rfl
  have hk_cases : popCount7 z0 = 2 ∨ popCount7 z0 = 3 ∨ popCount7 z0 = 4 ∨ popCount7 z0 = 5 := by omega
  rcases hk_cases with h2 | h3 | h4 | h5
  · -- k = 1 => drop 1 bit => B_4 (max 20)
    rw [h2]
    have hb_ex : ∃ b, b < 5 ∧ z' = 1 <<< b := by
      have hc : (List.range 32).all (fun t => !(M2ExactRamsey.popCount 5 t == 1) ||
        (List.range 5).any (fun b => t == (1 <<< b))) = true := by decide
      have hh := List.all_eq_true.mp hc z' (List.mem_range.mpr hz'_lt)
      have hpc1 : M2ExactRamsey.popCount 5 z' = 1 := by omega
      simp [hpc1] at hh; exact hh
    obtain ⟨b0, hb0, hz'eq⟩ := hb_ex
    have hmiss : ∀ u ∈ P, u.testBit b0 = false := fun u hu => by
      have hns := hP_av u hu; rw [hz'eq] at hns
      cases h : u.testBit b0; rfl
      exfalso; have hc : (List.range 5).all (fun b => (List.range 31).all (fun x => !x.testBit b || isSub (1 <<< b) x)) = true := by decide
      have hh := List.all_eq_true.mp (List.all_eq_true.mp hc b0 (List.mem_range.mpr hb0)) u (List.mem_range.mpr (hP_lt u hu))
      simp [h] at hh; rw [hh] at hns; cases hns
    exact b5_drop_le P [b0] 0 20 4 hP_nd hP_lt hP_ac (by simp) (fun b hb => by simp at hb; subst hb; omega)
      (fun u hu v hv b hb => by simp at hb; rw [hb, hmiss u hu, hmiss v hv])
      (fun u hu => by simp [hmiss u hu])
      (fun u hu => by simpa using hP_le4 u hu)
      (fun k hk => by
        simp only [List.length_cons, List.length_nil] at hk ⊢
        have : k=0∨k=1∨k=2∨k=3∨k=4 := by omega
        rcases this with rfl|rfl|rfl|rfl|rfl <;> decide)
  · -- k = 2 => <= 35
    rw [h3]
    let P4 := P.filter (fun p => M2ExactRamsey.popCount 5 p == 4)
    let Ple3 := P.filter (fun p => !(M2ExactRamsey.popCount 5 p == 4))
    have hsp := b5_sum_split P (fun p => M2ExactRamsey.popCount 5 p == 4)
    have hb2_ex : ∃ b1 b2, b1 < b2 ∧ b2 < 5 ∧ z' = (1 <<< b1) ||| (1 <<< b2) := by
      have hc : (List.range 32).all (fun t => !(M2ExactRamsey.popCount 5 t == 2) ||
        (List.range 5).any (fun b1 => (List.range 5).any (fun b2 => decide (b1 < b2) && (t == ((1 <<< b1) ||| (1 <<< b2)))))) = true := by decide
      have hh := List.all_eq_true.mp hc z' (List.mem_range.mpr hz'_lt)
      have hpc2 : M2ExactRamsey.popCount 5 z' = 2 := by omega
      simp [hpc2] at hh; obtain ⟨b1, _, b2, hb2, hlt, heq⟩ := hh; exact ⟨b1, b2, hlt, hb2, heq⟩
    obtain ⟨b1, b2, hb12, hb2, hz'eq⟩ := hb2_ex
    have hP4_in : ∀ p ∈ P4, p ∈ ([31 ^^^ (1 <<< b1), 31 ^^^ (1 <<< b2)] : List Nat) := fun p hp => by
      have ⟨hpP, hpc⟩ := List.mem_filter.mp hp
      have hns := hP_av p hpP; rw [hz'eq] at hns
      have hc : (List.range 5).all (fun a1 => (List.range 5).all (fun a2 => !decide (a1 < a2) ||
        (List.range 31).all (fun t => !(M2ExactRamsey.popCount 5 t == 4) ||
          isSub ((1 <<< a1) ||| (1 <<< a2)) t || (t == (31 ^^^ (1 <<< a1))) || (t == (31 ^^^ (1 <<< a2)))))) = true := by decide
      have h1 := List.all_eq_true.mp (List.all_eq_true.mp hc b1 (List.mem_range.mpr (by omega))) b2 (List.mem_range.mpr hb2)
      simp [hb12] at h1
      have h2 := h1 p (hP_lt p hpP)
      simp [beq_iff_eq.mp hpc, hns] at h2; simp [h2]
    have hP4_le2 : P4.length ≤ 2 := list_len_le_of_nodup_subset P4 _ (hP_nd.filter _) hP4_in
    have hP4_w := hP4_sum P4 (fun p hp => beq_iff_eq.mp (List.mem_filter.mp hp).2)
    rw [hsp, hP4_w]
    have hcases : P4.length = 0 ∨ P4.length = 1 ∨ P4.length = 2 := by omega
    rcases hcases with hc0 | hc1 | hc2
    · have h35 := b5_avoid_pair_ple3_le_35 Ple3 b1 b2 (hP_nd.filter _) (fun x hx => hP_lt x (List.mem_filter.mp hx).1)
        (fun a ha b hb hne => hP_ac a (List.mem_filter.mp ha).1 b (List.mem_filter.mp hb).1 hne)
        hb12 hb2
        (fun u hu => by
          have := hP_le4 u (List.mem_filter.mp hu).1
          have hne : M2ExactRamsey.popCount 5 u ≠ 4 := fun e => by have := (List.mem_filter.mp hu).2; simp [e] at this
          omega)
        (fun u hu => by
          have hns := hP_av u (List.mem_filter.mp hu).1; rw [hz'eq] at hns
          cases h1 : u.testBit b1
          · exact Or.inl rfl
          · cases h2 : u.testBit b2
            · exact Or.inr rfl
            · exfalso
              have hs : isSub ((1 <<< b1) ||| (1 <<< b2)) u = true := by
                rw [isSub_iff_and]; apply Nat.eq_of_testBit_eq; intro j
                rw [Nat.testBit_and, Nat.testBit_or, M2ExactRamsey.testBit_one_shiftLeft, M2ExactRamsey.testBit_one_shiftLeft]
                by_cases e1 : j = b1; subst e1; simp [h1]
                by_cases e2 : j = b2; subst e2; simp [h2]
                simp [e1, e2]
              rw [hs] at hns; cases hns)
      rw [hc0]; simp only [Nat.mul_zero, Nat.zero_add]; exact h35
    · have hex1 : ∃ bj bo, bj < 5 ∧ bo < 5 ∧ bj ≠ bo ∧ (31 ^^^ (1 <<< bj)) ∈ P4 ∧ (∀ u ∈ Ple3, u.testBit bj = true ∧ u.testBit bo = false) := by
        cases hPf : P4 with
        | nil => simp [hPf] at hc1
        | cons q _ =>
          have hq : q ∈ P4 := by rw [hPf]; simp
          have hin := hP4_in q hq; simp at hin
          rcases hin with heq | heq
          · have hqm : 31 ^^^ (1 <<< b1) ∈ P4 := by rw [← heq]; exact hq
            have hqm_f := hqm; rw [hPf] at hqm_f
            refine ⟨b1, b2, by omega, hb2, by omega, hqm_f, fun u hu => ?_⟩
            have hne4 : M2ExactRamsey.popCount 5 u ≠ 4 := fun e => by have := (List.mem_filter.mp hu).2; simp [e] at this
            have hu1 := h_all_bits u (List.mem_filter.mp hu).1 b1 (by omega) (List.mem_filter.mp hqm).1 hne4
            have hns := hP_av u (List.mem_filter.mp hu).1; rw [hz'eq] at hns
            cases hu2 : u.testBit b2
            · exact ⟨hu1, rfl⟩
            · exfalso
              have hs : isSub ((1 <<< b1) ||| (1 <<< b2)) u = true := by
                rw [isSub_iff_and]; apply Nat.eq_of_testBit_eq; intro j
                rw [Nat.testBit_and, Nat.testBit_or, M2ExactRamsey.testBit_one_shiftLeft, M2ExactRamsey.testBit_one_shiftLeft]
                by_cases e1 : j = b1; subst e1; simp [hu1]
                by_cases e2 : j = b2; subst e2; simp [hu2]
                simp [e1, e2]
              rw [hs] at hns; cases hns
          · have hqm : 31 ^^^ (1 <<< b2) ∈ P4 := by rw [← heq]; exact hq
            have hqm_f := hqm; rw [hPf] at hqm_f
            refine ⟨b2, b1, hb2, by omega, by omega, hqm_f, fun u hu => ?_⟩
            have hne4 : M2ExactRamsey.popCount 5 u ≠ 4 := fun e => by have := (List.mem_filter.mp hu).2; simp [e] at this
            have hu2 := h_all_bits u (List.mem_filter.mp hu).1 b2 hb2 (List.mem_filter.mp hqm).1 hne4
            have hns := hP_av u (List.mem_filter.mp hu).1; rw [hz'eq] at hns
            cases hu1 : u.testBit b1
            · exact ⟨hu2, rfl⟩
            · exfalso
              have hs : isSub ((1 <<< b1) ||| (1 <<< b2)) u = true := by
                rw [isSub_iff_and]; apply Nat.eq_of_testBit_eq; intro j
                rw [Nat.testBit_and, Nat.testBit_or, M2ExactRamsey.testBit_one_shiftLeft, M2ExactRamsey.testBit_one_shiftLeft]
                by_cases e1 : j = b1; subst e1; simp [hu1]
                by_cases e2 : j = b2; subst e2; simp [hu2]
                simp [e1, e2]
              rw [hs] at hns; cases hns
      obtain ⟨bj, bo, hbj, hbo, hne_jo, _, hboth⟩ := hex1
      have h15 := b5_drop_le Ple3 [bj, bo] 1 15 2 (hP_nd.filter _) (fun x hx => hP_lt x (List.mem_filter.mp hx).1)
        (fun a ha b hb hne => hP_ac a (List.mem_filter.mp ha).1 b (List.mem_filter.mp hb).1 hne)
        (by simp [hne_jo]) (fun b hb => by simp at hb; rcases hb with rfl | rfl <;> omega)
        (fun u hu v hv b hb => by
          have ⟨hu1, hu2⟩ := hboth u hu; have ⟨hv1, hv2⟩ := hboth v hv
          simp at hb; rcases hb with h | h; rw [h, hu1, hv1]; rw [h, hu2, hv2])
        (fun u hu => by have ⟨hu1, hu2⟩ := hboth u hu; simp [hu1, hu2])
        (fun u hu => by
          have := hP_le4 u (List.mem_filter.mp hu).1
          have hne : M2ExactRamsey.popCount 5 u ≠ 4 := fun e => by have := (List.mem_filter.mp hu).2; simp [e] at this
          omega)
        (fun k hk => by
          simp only [List.length_cons, List.length_nil] at hk ⊢
          have : k=0∨k=1∨k=2 := by omega
          rcases this with rfl|rfl|rfl <;> decide)
      rw [hc1]; exact Nat.le_trans (Nat.add_le_add_left h15 15) (by decide)
    · have hPle_nil : Ple3 = [] := by
        cases hPf : Ple3 with
        | nil => rfl
        | cons q _ =>
          exfalso; have hq : q ∈ Ple3 := by rw [hPf]; simp
          have hne_p : 31 ^^^ (1 <<< b1) ≠ 31 ^^^ (1 <<< b2) := by
            have hc : (List.range 5).all (fun a1 => (List.range 5).all (fun a2 => !decide (a1 < a2) || !((31 ^^^ (1 <<< a1)) == (31 ^^^ (1 <<< a2))))) = true := by decide
            have hh := List.all_eq_true.mp (List.all_eq_true.mp hc b1 (List.mem_range.mpr (by omega))) b2 (List.mem_range.mpr hb2)
            simp [hb12] at hh; exact hh
          have hall2 : (31 ^^^ (1 <<< b1)) ∈ P4 ∧ (31 ^^^ (1 <<< b2)) ∈ P4 := by
            have h1 : (31 ^^^ (1 <<< b1)) ∈ P4 := by
              by_cases hm : (31 ^^^ (1 <<< b1)) ∈ P4; exact hm
              exfalso; have hle := list_len_le_of_nodup_subset P4 [31 ^^^ (1 <<< b2)] (hP_nd.filter _)
                (fun p hp => by have := hP4_in p hp; simp at this; rcases this with rfl|rfl; exact absurd hp hm; simp)
              simp at hle; omega
            have h2 : (31 ^^^ (1 <<< b2)) ∈ P4 := by
              by_cases hm : (31 ^^^ (1 <<< b2)) ∈ P4; exact hm
              exfalso; have hle := list_len_le_of_nodup_subset P4 [31 ^^^ (1 <<< b1)] (hP_nd.filter _)
                (fun p hp => by have := hP4_in p hp; simp at this; rcases this with rfl|rfl; simp; exact absurd hp hm)
              simp at hle; omega
            exact ⟨h1, h2⟩
          have hne4 : M2ExactRamsey.popCount 5 q ≠ 4 := fun e => by have := (List.mem_filter.mp hq).2; simp [e] at this
          have hqb1 := h_all_bits q (List.mem_filter.mp hq).1 b1 (by omega) (List.mem_filter.mp hall2.1).1 hne4
          have hqb2 := h_all_bits q (List.mem_filter.mp hq).1 b2 hb2 (List.mem_filter.mp hall2.2).1 hne4
          have hs : isSub z' q = true := by
            rw [hz'eq, isSub_iff_and]; apply Nat.eq_of_testBit_eq; intro j
            rw [Nat.testBit_and, Nat.testBit_or, M2ExactRamsey.testBit_one_shiftLeft, M2ExactRamsey.testBit_one_shiftLeft]
            by_cases e1 : j = b1; subst e1; simp [hqb1]
            by_cases e2 : j = b2; subst e2; simp [hqb2]
            simp [e1, e2]
          have hns := hP_av q (List.mem_filter.mp hq).1; rw [hs] at hns; cases hns
      rw [hc2]
      have h0 : (Ple3.map (fun p => wk7 (2 + M2ExactRamsey.popCount 5 p))).sum = 0 := by rw [hPle_nil]; rfl
      rw [h0]; decide
  · -- k = 3 => <= 45
    rw [h4]
    let P4 := P.filter (fun p => M2ExactRamsey.popCount 5 p == 4)
    let Ple3 := P.filter (fun p => !(M2ExactRamsey.popCount 5 p == 4))
    have hsp := b5_sum_split P (fun p => M2ExactRamsey.popCount 5 p == 4)
    have hb3_ex : ∃ b1 b2 b3, b1 < b2 ∧ b2 < b3 ∧ b3 < 5 ∧ z' = (1 <<< b1) ||| (1 <<< b2) ||| (1 <<< b3) := by
      have hc : (List.range 32).all (fun t => !(M2ExactRamsey.popCount 5 t == 3) ||
        (List.range 5).any (fun b1 => (List.range 5).any (fun b2 => (List.range 5).any (fun b3 =>
          decide (b1 < b2 ∧ b2 < b3) && (t == ((1 <<< b1) ||| (1 <<< b2) ||| (1 <<< b3))))))) = true := by decide
      have hh := List.all_eq_true.mp hc z' (List.mem_range.mpr hz'_lt)
      have hpc3 : M2ExactRamsey.popCount 5 z' = 3 := by omega
      simp [hpc3] at hh
      obtain ⟨b1, _, b2, _, b3, hb3, ⟨h12, h23⟩, heq⟩ := hh; exact ⟨b1, b2, b3, h12, h23, hb3, heq⟩
    obtain ⟨b1, b2, b3, hb12, hb23, hb3, hz'eq⟩ := hb3_ex
    have hmiss : ∀ p ∈ P4, ∃ b < 5, z'.testBit b = true ∧ p = (31 ^^^ (1 <<< b)) := fun p hp => by
      have ⟨hpP, hpc⟩ := List.mem_filter.mp hp
      have hns := hP_av p hpP
      have hc : (List.range 32).all (fun z => !(M2ExactRamsey.popCount 5 z == 3) ||
        (List.range 31).all (fun t => !(M2ExactRamsey.popCount 5 t == 4) || isSub z t ||
          (List.range 5).any (fun b => z.testBit b && (t == (31 ^^^ (1 <<< b)))))) = true := by decide
      have h1 := List.all_eq_true.mp hc z' (List.mem_range.mpr hz'_lt)
      have hpc3 : M2ExactRamsey.popCount 5 z' = 3 := by omega
      simp [hpc3] at h1
      have h2 := h1 p (hP_lt p hpP)
      simp [beq_iff_eq.mp hpc, hns] at h2; exact h2
    have hP4_in : ∀ p ∈ P4, p ∈ ([31 ^^^ (1 <<< b1), 31 ^^^ (1 <<< b2), 31 ^^^ (1 <<< b3)] : List Nat) := fun p hp => by
      obtain ⟨b, _, hzb, hpeq⟩ := hmiss p hp
      rw [hz'eq, Nat.testBit_or, Nat.testBit_or, M2ExactRamsey.testBit_one_shiftLeft,
          M2ExactRamsey.testBit_one_shiftLeft, M2ExactRamsey.testBit_one_shiftLeft] at hzb
      simp only [Bool.or_eq_true, beq_iff_eq] at hzb
      rcases hzb with (rfl | rfl) | rfl <;> simp [hpeq]
    have hP4_le3 : P4.length ≤ 3 := list_len_le_of_nodup_subset P4 _ (hP_nd.filter _) hP4_in
    have hP4_w := hP4_sum P4 (fun p hp => beq_iff_eq.mp (List.mem_filter.mp hp).2)
    rw [hsp, hP4_w]
    have hcases : P4.length = 0 ∨ P4.length = 1 ∨ P4.length = 2 ∨ P4.length = 3 := by omega
    rcases hcases with hc0 | hc1 | hc2 | hc3
    · have h45 := b5_avoid_triple_ple3_le_45 Ple3 b1 b2 b3 (hP_nd.filter _) (fun x hx => hP_lt x (List.mem_filter.mp hx).1)
        (fun a ha b hb hne => hP_ac a (List.mem_filter.mp ha).1 b (List.mem_filter.mp hb).1 hne)
        hb12 hb23 hb3
        (fun u hu => by
          have := hP_le4 u (List.mem_filter.mp hu).1
          have hne : M2ExactRamsey.popCount 5 u ≠ 4 := fun e => by have := (List.mem_filter.mp hu).2; simp [e] at this
          omega)
        (fun u hu => by
          have hns := hP_av u (List.mem_filter.mp hu).1; rw [hz'eq] at hns
          cases h1 : u.testBit b1
          · exact Or.inl rfl
          · cases h2 : u.testBit b2
            · exact Or.inr (Or.inl rfl)
            · cases h3' : u.testBit b3
              · exact Or.inr (Or.inr rfl)
              · exfalso
                have hs : isSub ((1 <<< b1) ||| (1 <<< b2) ||| (1 <<< b3)) u = true := by
                  rw [isSub_iff_and]; apply Nat.eq_of_testBit_eq; intro j
                  rw [Nat.testBit_and, Nat.testBit_or, Nat.testBit_or,
                      M2ExactRamsey.testBit_one_shiftLeft, M2ExactRamsey.testBit_one_shiftLeft, M2ExactRamsey.testBit_one_shiftLeft]
                  by_cases e1 : j = b1; subst e1; simp [h1]
                  by_cases e2 : j = b2; subst e2; simp [h2]
                  by_cases e3 : j = b3; subst e3; simp [h3']
                  simp [e1, e2, e3]
                rw [hs] at hns; cases hns)
      rw [hc0]; simp only [Nat.mul_zero, Nat.zero_add]; exact h45
    · have hex1 : ∃ bj o1 o2, bj < 5 ∧ o1 < o2 ∧ o2 < 5 ∧ bj ≠ o1 ∧ bj ≠ o2 ∧
          (31 ^^^ (1 <<< bj)) ∈ P4 ∧ (∀ u ∈ Ple3, u.testBit bj = true ∧ (u.testBit o1 = false ∨ u.testBit o2 = false)) := by
        cases hPf : P4 with
        | nil => simp [hPf] at hc1
        | cons q _ =>
          have hq : q ∈ P4 := by rw [hPf]; simp
          have hin := hP4_in q hq; simp at hin
          have hmk : ∀ (x y1 y2 : Nat), x < 5 → y1 < y2 → y2 < 5 → x ≠ y1 → x ≠ y2 →
              q = 31 ^^^ (1 <<< x) → (∀ u, u.testBit x = true → u.testBit y1 = true → u.testBit y2 = true → isSub z' u = true) →
              ∃ bj o1 o2, bj < 5 ∧ o1 < o2 ∧ o2 < 5 ∧ bj ≠ o1 ∧ bj ≠ o2 ∧
                (31 ^^^ (1 <<< bj)) ∈ P4 ∧ (∀ u ∈ Ple3, u.testBit bj = true ∧ (u.testBit o1 = false ∨ u.testBit o2 = false)) := by
            intro x y1 y2 hx hy12 hy2 hxy1 hxy2 hqx hsub
            have hqm : 31 ^^^ (1 <<< x) ∈ P4 := by rw [← hqx]; exact hq
            refine ⟨x, y1, y2, hx, hy12, hy2, hxy1, hxy2, hqm, fun u hu => ?_⟩
            have hne4 : M2ExactRamsey.popCount 5 u ≠ 4 := fun e => by have := (List.mem_filter.mp hu).2; simp [e] at this
            have hux := h_all_bits u (List.mem_filter.mp hu).1 x hx (List.mem_filter.mp hqm).1 hne4
            refine ⟨hux, ?_⟩
            cases h1 : u.testBit y1
            · exact Or.inl rfl
            · cases h2 : u.testBit y2
              · exact Or.inr rfl
              · exfalso; have hns := hP_av u (List.mem_filter.mp hu).1
                rw [hsub u hux h1 h2] at hns; cases hns
          rw [← hPf]
          rcases hin with hq1 | hq2 | hq3
          · exact hmk b1 b2 b3 (by omega) hb23 hb3 (by omega) (by omega) hq1 (fun u h1 h2 h3' => by
              rw [hz'eq, isSub_iff_and]; apply Nat.eq_of_testBit_eq; intro j
              rw [Nat.testBit_and, Nat.testBit_or, Nat.testBit_or, M2ExactRamsey.testBit_one_shiftLeft, M2ExactRamsey.testBit_one_shiftLeft, M2ExactRamsey.testBit_one_shiftLeft]
              by_cases e1 : j = b1; subst e1; simp [h1]; by_cases e2 : j = b2; subst e2; simp [h2]; by_cases e3 : j = b3; subst e3; simp [h3']; simp [e1,e2,e3])
          · exact hmk b2 b1 b3 (by omega) (by omega) hb3 (by omega) (by omega) hq2 (fun u h2 h1 h3' => by
              rw [hz'eq, isSub_iff_and]; apply Nat.eq_of_testBit_eq; intro j
              rw [Nat.testBit_and, Nat.testBit_or, Nat.testBit_or, M2ExactRamsey.testBit_one_shiftLeft, M2ExactRamsey.testBit_one_shiftLeft, M2ExactRamsey.testBit_one_shiftLeft]
              by_cases e1 : j = b1; subst e1; simp [h1]; by_cases e2 : j = b2; subst e2; simp [h2]; by_cases e3 : j = b3; subst e3; simp [h3']; simp [e1,e2,e3])
          · exact hmk b3 b1 b2 hb3 hb12 (by omega) (by omega) (by omega) hq3 (fun u h3' h1 h2 => by
              rw [hz'eq, isSub_iff_and]; apply Nat.eq_of_testBit_eq; intro j
              rw [Nat.testBit_and, Nat.testBit_or, Nat.testBit_or, M2ExactRamsey.testBit_one_shiftLeft, M2ExactRamsey.testBit_one_shiftLeft, M2ExactRamsey.testBit_one_shiftLeft]
              by_cases e1 : j = b1; subst e1; simp [h1]; by_cases e2 : j = b2; subst e2; simp [h2]; by_cases e3 : j = b3; subst e3; simp [h3']; simp [e1,e2,e3])
      obtain ⟨bj, o1, o2, hbj, ho12, ho2, hjo1, hjo2, _, hall_j⟩ := hex1
      let P0 := Ple3.filter (fun u => !u.testBit o1)
      let P1 := Ple3.filter (fun u => u.testBit o1)
      have hsp_j := b5_sum_split Ple3 (fun u => !u.testBit o1)
      have hP1_eq : Ple3.filter (fun u => !(!u.testBit o1)) = P1 := by
        apply List.filter_congr; intro u _; simp
      rw [hP1_eq] at hsp_j
      have hP0 : (P0.map (fun x => wk7 (2 + M2ExactRamsey.popCount 5 x))).sum ≤ 15 :=
        b5_drop_le P0 [bj, o1] 1 15 2 ((hP_nd.filter _).filter _)
          (fun x hx => hP_lt x (List.mem_filter.mp (List.mem_filter.mp hx).1).1)
          (fun a ha b hb hne => hP_ac a (List.mem_filter.mp (List.mem_filter.mp ha).1).1 b (List.mem_filter.mp (List.mem_filter.mp hb).1).1 hne)
          (by simp [hjo1]) (fun b hb => by simp at hb; rcases hb with rfl | rfl <;> omega)
          (fun u hu v hv b hb => by
            have hu1 := (hall_j u (List.mem_filter.mp hu).1).1
            have hv1 := (hall_j v (List.mem_filter.mp hv).1).1
            have hu2 : u.testBit o1 = false := by simpa using (List.mem_filter.mp hu).2
            have hv2 : v.testBit o1 = false := by simpa using (List.mem_filter.mp hv).2
            simp at hb; rcases hb with h | h; rw [h, hu1, hv1]; rw [h, hu2, hv2])
          (fun u hu => by
            have hu1 := (hall_j u (List.mem_filter.mp hu).1).1
            have hu2 : u.testBit o1 = false := by simpa using (List.mem_filter.mp hu).2
            simp [hu1, hu2])
          (fun u hu => by
            have := hP_le4 u (List.mem_filter.mp (List.mem_filter.mp hu).1).1
            have hne : M2ExactRamsey.popCount 5 u ≠ 4 := fun e => by have := (List.mem_filter.mp (List.mem_filter.mp hu).1).2; simp [e] at this
            omega)
          (fun k hk => by
            simp only [List.length_cons, List.length_nil] at hk ⊢
            have : k=0∨k=1∨k=2 := by omega
            rcases this with rfl|rfl|rfl <;> decide)
      have hP1 : (P1.map (fun x => wk7 (2 + M2ExactRamsey.popCount 5 x))).sum ≤ 10 :=
        b5_drop_le P1 [bj, o1, o2] 2 10 1 ((hP_nd.filter _).filter _)
          (fun x hx => hP_lt x (List.mem_filter.mp (List.mem_filter.mp hx).1).1)
          (fun a ha b hb hne => hP_ac a (List.mem_filter.mp (List.mem_filter.mp ha).1).1 b (List.mem_filter.mp (List.mem_filter.mp hb).1).1 hne)
          (by simp [hjo1, hjo2]; omega) (fun b hb => by simp at hb; rcases hb with rfl | rfl | rfl <;> omega)
          (fun u hu v hv b hb => by
            have hu1 := (hall_j u (List.mem_filter.mp hu).1).1
            have hv1 := (hall_j v (List.mem_filter.mp hv).1).1
            have hu2 : u.testBit o1 = true := (List.mem_filter.mp hu).2
            have hv2 : v.testBit o1 = true := (List.mem_filter.mp hv).2
            have hu3 : u.testBit o2 = false := (hall_j u (List.mem_filter.mp hu).1).2.elim (fun h => by rw [h] at hu2; cases hu2) id
            have hv3 : v.testBit o2 = false := (hall_j v (List.mem_filter.mp hv).1).2.elim (fun h => by rw [h] at hv2; cases hv2) id
            simp at hb; rcases hb with h | h | h; rw [h, hu1, hv1]; rw [h, hu2, hv2]; rw [h, hu3, hv3])
          (fun u hu => by
            have hu1 := (hall_j u (List.mem_filter.mp hu).1).1
            have hu2 : u.testBit o1 = true := (List.mem_filter.mp hu).2
            have hu3 : u.testBit o2 = false := (hall_j u (List.mem_filter.mp hu).1).2.elim (fun h => by rw [h] at hu2; cases hu2) id
            simp [hu1, hu2, hu3])
          (fun u hu => by
            have := hP_le4 u (List.mem_filter.mp (List.mem_filter.mp hu).1).1
            have hne : M2ExactRamsey.popCount 5 u ≠ 4 := fun e => by have := (List.mem_filter.mp (List.mem_filter.mp hu).1).2; simp [e] at this
            omega)
          (fun k hk => by
            simp only [List.length_cons, List.length_nil] at hk ⊢
            have : k=0∨k=1 := by omega
            rcases this with rfl|rfl <;> decide)
      rw [hc1, hsp_j]; exact Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add hP0 hP1) 15) (by decide)
    · have hex2 : ∃ a1 a2, a1 < a2 ∧ a2 < 5 ∧ (31 ^^^ (1 <<< a1)) ∈ P4 ∧ (31 ^^^ (1 <<< a2)) ∈ P4 := by
        cases hP4f : P4 with
        | nil => simp [hP4f] at hc2
        | cons x rs =>
          cases rs with
          | nil => simp [hP4f] at hc2
          | cons y qs =>
            have hx : x ∈ P4 := by rw [hP4f]; simp
            have hy : y ∈ P4 := by rw [hP4f]; simp
            have hne : x ≠ y := fun e => by
              have hnd' : (x :: y :: qs).Nodup := hP4f ▸ (hP_nd.filter _)
              exact (List.nodup_cons.mp hnd').1 (by simp [e])
            obtain ⟨ax, hax, _, hxe⟩ := hmiss x hx
            obtain ⟨ay, hay, _, hye⟩ := hmiss y hy
            have hne_a : ax ≠ ay := fun e => hne (by rw [hxe, hye, e])
            have hx' : 31 ^^^ (1 <<< ax) ∈ P4 := by rw [← hxe]; exact hx
            have hy' : 31 ^^^ (1 <<< ay) ∈ P4 := by rw [← hye]; exact hy
            rw [hP4f] at hx' hy'
            by_cases hlt : ax < ay
            · exact ⟨ax, ay, hlt, hay, hx', hy'⟩
            · exact ⟨ay, ax, by omega, hax, hy', hx'⟩
      obtain ⟨a1, a2, ha12, ha2, hp1m, hp2m⟩ := hex2
      have h15 := b5_drop_le Ple3 [a1, a2] 2 15 1 (hP_nd.filter _) (fun x hx => hP_lt x (List.mem_filter.mp hx).1)
        (fun a ha b hb hne => hP_ac a (List.mem_filter.mp ha).1 b (List.mem_filter.mp hb).1 hne)
        (by simp; omega) (fun b hb => by simp at hb; rcases hb with rfl | rfl <;> omega)
        (fun u hu v hv b hb => by
          simp at hb
          have hu1 := h_all_bits u (List.mem_filter.mp hu).1 a1 (by omega) (List.mem_filter.mp hp1m).1 (fun e => by have := (List.mem_filter.mp hu).2; simp [e] at this)
          have hv1 := h_all_bits v (List.mem_filter.mp hv).1 a1 (by omega) (List.mem_filter.mp hp1m).1 (fun e => by have := (List.mem_filter.mp hv).2; simp [e] at this)
          have hu2 := h_all_bits u (List.mem_filter.mp hu).1 a2 ha2 (List.mem_filter.mp hp2m).1 (fun e => by have := (List.mem_filter.mp hu).2; simp [e] at this)
          have hv2 := h_all_bits v (List.mem_filter.mp hv).1 a2 ha2 (List.mem_filter.mp hp2m).1 (fun e => by have := (List.mem_filter.mp hv).2; simp [e] at this)
          rcases hb with h | h; rw [h, hu1, hv1]; rw [h, hu2, hv2])
        (fun u hu => by
          have hu1 := h_all_bits u (List.mem_filter.mp hu).1 a1 (by omega) (List.mem_filter.mp hp1m).1 (fun e => by have := (List.mem_filter.mp hu).2; simp [e] at this)
          have hu2 := h_all_bits u (List.mem_filter.mp hu).1 a2 ha2 (List.mem_filter.mp hp2m).1 (fun e => by have := (List.mem_filter.mp hu).2; simp [e] at this)
          simp [hu1, hu2])
        (fun u hu => by
          have := hP_le4 u (List.mem_filter.mp hu).1
          have hne : M2ExactRamsey.popCount 5 u ≠ 4 := fun e => by have := (List.mem_filter.mp hu).2; simp [e] at this
          omega)
        (fun k hk => by
          simp only [List.length_cons, List.length_nil] at hk ⊢
          have : k=0∨k=1 := by omega
          rcases this with rfl|rfl <;> decide)
      rw [hc2]; exact Nat.add_le_add_left h15 30
    · have hPle_nil : Ple3 = [] := by
        cases hPf : Ple3 with
        | nil => rfl
        | cons q _ =>
          exfalso; have hq : q ∈ Ple3 := by rw [hPf]; simp
          have hall3 : ∀ t ∈ ([31 ^^^ (1 <<< b1), 31 ^^^ (1 <<< b2), 31 ^^^ (1 <<< b3)] : List Nat), t ∈ P4 := fun t ht => by
            by_cases hm : t ∈ P4; exact hm
            exfalso
            have hle := list_len_le_of_nodup_subset P4 (([31 ^^^ (1 <<< b1), 31 ^^^ (1 <<< b2), 31 ^^^ (1 <<< b3)] : List Nat).erase t)
              (hP_nd.filter _) (fun p hp => (List.mem_erase_of_ne (fun (e : p = t) => hm (e ▸ hp))).mpr (hP4_in p hp))
            have her := List.length_erase_of_mem ht; simp at her; omega
          have hne4 : M2ExactRamsey.popCount 5 q ≠ 4 := fun e => by have := (List.mem_filter.mp hq).2; simp [e] at this
          have h1 := h_all_bits q (List.mem_filter.mp hq).1 b1 (by omega) (List.mem_filter.mp (hall3 _ (by simp))).1 hne4
          have h2 := h_all_bits q (List.mem_filter.mp hq).1 b2 (by omega) (List.mem_filter.mp (hall3 _ (by simp))).1 hne4
          have h3' := h_all_bits q (List.mem_filter.mp hq).1 b3 hb3 (List.mem_filter.mp (hall3 _ (by simp))).1 hne4
          have hs : isSub z' q = true := by
            rw [hz'eq, isSub_iff_and]; apply Nat.eq_of_testBit_eq; intro j
            rw [Nat.testBit_and, Nat.testBit_or, Nat.testBit_or,
                M2ExactRamsey.testBit_one_shiftLeft, M2ExactRamsey.testBit_one_shiftLeft, M2ExactRamsey.testBit_one_shiftLeft]
            by_cases e1 : j = b1; subst e1; simp [h1]
            by_cases e2 : j = b2; subst e2; simp [h2]
            by_cases e3 : j = b3; subst e3; simp [h3']
            simp [e1, e2, e3]
          have hns := hP_av q (List.mem_filter.mp hq).1; rw [hs] at hns; cases hns
      rw [hc3]
      have h0 : (Ple3.map (fun p => wk7 (2 + M2ExactRamsey.popCount 5 p))).sum = 0 := by rw [hPle_nil]; rfl
      rw [h0]; decide
  · -- k = 4 => <= 75 (by pure B_5 LYM)
    rw [h5]
    exact lym_subcube_cap 5 2 75 0 4 (by omega)
      (fun k hk => by
        have hk' : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
        rcases hk' with rfl | rfl | rfl | rfl | rfl <;> decide)
      P hP_nd (fun p hp => ⟨by have := hP_lt p hp; omega, Nat.zero_le _, hP_le4 p hp⟩) hP_ac

-- ============================================================
-- 2. maxM_1_5_le_26: any Fishburn M in (1, 31) = {3..29, odd}
--    has sumW7 M <= 26 (maps via m >>> 1 to B_4 \ {0, 15}).
-- ============================================================

private def wm4 (x : Nat) : Nat :=
  match M2ExactRamsey.popCount 4 x with
  | 1 => 5
  | 2 => 3
  | 3 => 3
  | _ => 0

private def sumWm4 (xs : List Nat) : Nat := (xs.map wm4).sum

private theorem sumWm4_filter_split (xs : List Nat) (p : Nat → Bool) :
    sumWm4 xs = sumWm4 (xs.filter p) + sumWm4 (xs.filter (fun x => !p x)) := by
  induction xs with
  | nil => simp [sumWm4]
  | cons a rs ih =>
    simp only [sumWm4, List.map_cons, List.sum_cons, List.filter_cons]
    cases p a <;> simp [sumWm4] at ih ⊢ <;> omega

private theorem sumWm4_const_le (xs : List Nat) (c : Nat) (h : ∀ x ∈ xs, wm4 x = c) :
    sumWm4 xs = c * xs.length := by
  induction xs with
  | nil => simp [sumWm4]
  | cons a rs ih =>
    simp only [sumWm4, List.map_cons, List.sum_cons, List.length_cons, h a List.mem_cons_self]
    have := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    dsimp only [sumWm4] at this
    rw [Nat.mul_add, Nat.mul_one]; omega

private theorem b4_singletons_incomp_g23 (G : List Nat) (hnd : G.Nodup)
    (hsub : ∀ x ∈ G, 1 ≤ x ∧ x ≤ 14) (hfb : isFishburnProp G) :
    sumWm4 G ≤ 26 := by
  let G1 := G.filter (fun x => M2ExactRamsey.popCount 4 x == 1)
  let G2 := G.filter (fun x => M2ExactRamsey.popCount 4 x == 2)
  let G3 := G.filter (fun x => M2ExactRamsey.popCount 4 x == 3)
  have hpc_123 : ∀ x ∈ G, M2ExactRamsey.popCount 4 x = 1 ∨ M2ExactRamsey.popCount 4 x = 2 ∨ M2ExactRamsey.popCount 4 x = 3 := by
    intro x hx; have ⟨h1, h2⟩ := hsub x hx
    have hall : (List.range' 1 14).all (fun t =>
      decide (M2ExactRamsey.popCount 4 t = 1 ∨ M2ExactRamsey.popCount 4 t = 2 ∨ M2ExactRamsey.popCount 4 t = 3)) = true := by decide
    exact decide_eq_true_eq.mp (List.all_eq_true.mp hall x (List.mem_range'.mpr ⟨x - 1, by omega, by omega⟩))
  have hsum_sp : sumWm4 G = sumWm4 G1 + sumWm4 G2 + sumWm4 G3 := by
    have h1 := sumWm4_filter_split G (fun x => M2ExactRamsey.popCount 4 x == 1)
    have h2 := sumWm4_filter_split (G.filter (fun x => !(M2ExactRamsey.popCount 4 x == 1)))
      (fun x => M2ExactRamsey.popCount 4 x == 2)
    have hf2 : (G.filter (fun x => !(M2ExactRamsey.popCount 4 x == 1))).filter (fun x => M2ExactRamsey.popCount 4 x == 2) = G2 := by
      simp only [List.filter_filter, G2]; apply List.filter_congr; intro x hx
      cases h : M2ExactRamsey.popCount 4 x == 2 <;> simp
      intro e; have : M2ExactRamsey.popCount 4 x = 2 := by simpa using h
      simp [this] at e
    have hf3 : (G.filter (fun x => !(M2ExactRamsey.popCount 4 x == 1))).filter (fun x => !(M2ExactRamsey.popCount 4 x == 2)) = G3 := by
      simp only [List.filter_filter, G3]; apply List.filter_congr; intro x hx
      rcases hpc_123 x hx with h | h | h <;> simp [h]
    rw [hf2, hf3] at h2; rw [h1, h2]; exact Nat.add_assoc _ _ _ |>.symm ▸ rfl
  have hw1 : sumWm4 G1 = 5 * G1.length := sumWm4_const_le G1 5 (fun x hx => by
    have : M2ExactRamsey.popCount 4 x = 1 := by simpa using (List.mem_filter.mp hx).2
    simp [wm4, this])
  have hw2 : sumWm4 G2 = 3 * G2.length := sumWm4_const_le G2 3 (fun x hx => by
    have : M2ExactRamsey.popCount 4 x = 2 := by simpa using (List.mem_filter.mp hx).2
    simp [wm4, this])
  have hw3 : sumWm4 G3 = 3 * G3.length := sumWm4_const_le G3 3 (fun x hx => by
    have : M2ExactRamsey.popCount 4 x = 3 := by simpa using (List.mem_filter.mp hx).2
    simp [wm4, this])
  -- Helper: if 2 distinct elements a, b in G have disjoint upsets on a list Y in G, contradiction!
  have hno_cross : ∀ a ∈ G, ∀ b ∈ G, ∀ y1 ∈ G, ∀ y2 ∈ G,
      isLt a y1 = true → isLt b y2 = true → isSub a y2 = false → isSub b y1 = false → False :=
    fun a ha b hb y1 hy1 y2 hy2 h1 h2 h3 h4 =>
      fishburn_no_split_2C2 G hfb ha hb hy1 hy2 h1 h2 h3 h4
  -- G1 subset [1,2,4,8], G2 subset [3,5,6,9,10,12], G3 subset [7,11,13,14]
  have hG1_sub : ∀ x ∈ G1, x ∈ ([1, 2, 4, 8] : List Nat) := fun x hx => by
    have ⟨h1, h2⟩ := hsub x (List.mem_filter.mp hx).1
    have hp : M2ExactRamsey.popCount 4 x = 1 := by simpa using (List.mem_filter.mp hx).2
    have hall : (List.range' 1 14).all (fun t => !(M2ExactRamsey.popCount 4 t == 1) || ([1, 2, 4, 8] : List Nat).contains t) = true := by decide
    have hr := List.all_eq_true.mp hall x (List.mem_range'.mpr ⟨x - 1, by omega, by omega⟩)
    simp only [Bool.or_eq_true, Bool.not_eq_true', List.contains_iff_mem] at hr
    exact hr.resolve_left (by simp [hp])
  have hG2_sub : ∀ x ∈ G2, x ∈ ([3, 5, 6, 9, 10, 12] : List Nat) := fun x hx => by
    have ⟨h1, h2⟩ := hsub x (List.mem_filter.mp hx).1
    have hp : M2ExactRamsey.popCount 4 x = 2 := by simpa using (List.mem_filter.mp hx).2
    have hall : (List.range' 1 14).all (fun t => !(M2ExactRamsey.popCount 4 t == 2) || ([3, 5, 6, 9, 10, 12] : List Nat).contains t) = true := by decide
    have hr := List.all_eq_true.mp hall x (List.mem_range'.mpr ⟨x - 1, by omega, by omega⟩)
    simp only [Bool.or_eq_true, Bool.not_eq_true', List.contains_iff_mem] at hr
    exact hr.resolve_left (by simp [hp])
  have hG3_sub : ∀ x ∈ G3, x ∈ ([7, 11, 13, 14] : List Nat) := fun x hx => by
    have ⟨h1, h2⟩ := hsub x (List.mem_filter.mp hx).1
    have hp : M2ExactRamsey.popCount 4 x = 3 := by simpa using (List.mem_filter.mp hx).2
    have hall : (List.range' 1 14).all (fun t => !(M2ExactRamsey.popCount 4 t == 3) || ([7, 11, 13, 14] : List Nat).contains t) = true := by decide
    have hr := List.all_eq_true.mp hall x (List.mem_range'.mpr ⟨x - 1, by omega, by omega⟩)
    simp only [Bool.or_eq_true, Bool.not_eq_true', List.contains_iff_mem] at hr
    exact hr.resolve_left (by simp [hp])
  have hlen1 : G1.length ≤ 4 := list_len_le_of_nodup_subset G1 [1, 2, 4, 8] (hnd.filter _) hG1_sub
  have hlen2 : G2.length ≤ 6 := list_len_le_of_nodup_subset G2 [3, 5, 6, 9, 10, 12] (hnd.filter _) hG2_sub
  have hlen3 : G3.length ≤ 4 := list_len_le_of_nodup_subset G3 [7, 11, 13, 14] (hnd.filter _) hG3_sub
  -- Any two distinct elems of G1 forbid containing any pair of G2uG3 that split them!
  have hdrop_list : ∀ {L : List Nat}, L.Nodup → ∀ (ban : List Nat),
      (∀ x ∈ L, x ∉ ban) → ∀ (pool : List Nat), (∀ x ∈ L, x ∈ pool) →
      L.length ≤ (pool.filter (fun p => !ban.contains p)).length := fun hndL ban hnb pool hp =>
    list_len_le_of_nodup_subset _ _ hndL (fun x hx =>
      List.mem_filter.mpr ⟨hp x hx, by simp [List.contains_iff_mem, hnb x hx]⟩)
  -- Check |G2| + |G3| <= 7 when |G1| <= 1; <= 5 when |G1| = 2; <= 3 when |G1| = 3; <= 2 when |G1| = 4
  have hG23_le_7 : G2.length + G3.length ≤ 7 := by
    by_cases h3_0 : G3.length = 0; · omega
    by_cases h3_1 : G3.length = 1; · omega
    by_cases h3_2 : G3.length = 2
    · -- Pick 2 distinct y1, y2 in G3; their missing bits b1 != b2 force |G2| <= 4!
      have hpair : ∀ y1 ∈ ([7, 11, 13, 14] : List Nat), ∀ y2 ∈ ([7, 11, 13, 14] : List Nat),
          y1 < y2 → y1 ∈ G3 → y2 ∈ G3 → G2.length ≤ 4 := by
        intro y1 hy1 y2 hy2 hlt12 hm1 hm2
        let pA := ([3, 5, 6, 9, 10, 12] : List Nat).filter (fun a => isSub a y1 && !isSub a y2)
        let pB := ([3, 5, 6, 9, 10, 12] : List Nat).filter (fun a => isSub a y2 && !isSub a y1)
        have hdisj_or : (∀ a ∈ pA, a ∉ G2) ∨ (∀ b ∈ pB, b ∉ G2) := by
          by_cases hA : ∃ a ∈ pA, a ∈ G2
          · right; obtain ⟨a, haA, haG⟩ := hA
            intro b hbB hbG
            have ⟨hs1, hns2⟩ := Bool.and_eq_true _ _ |>.mp (List.mem_filter.mp haA).2
            have ⟨hs2, hns1⟩ := Bool.and_eq_true _ _ |>.mp (List.mem_filter.mp hbB).2
            have hne1 : a ≠ y1 := fun e => by
              have hpa : M2ExactRamsey.popCount 4 a = 2 := by simpa using (List.mem_filter.mp haG).2
              have hpy : M2ExactRamsey.popCount 4 y1 = 3 := by simpa using (List.mem_filter.mp hm1).2
              rw [e] at hpa; omega
            have hne2 : b ≠ y2 := fun e => by
              have hpb : M2ExactRamsey.popCount 4 b = 2 := by simpa using (List.mem_filter.mp hbG).2
              have hpy : M2ExactRamsey.popCount 4 y2 = 3 := by simpa using (List.mem_filter.mp hm2).2
              rw [e] at hpb; omega
            exact hno_cross a (List.mem_filter.mp haG).1 b (List.mem_filter.mp hbG).1
              y1 (List.mem_filter.mp hm1).1 y2 (List.mem_filter.mp hm2).1
              (by simp [isLt, hne1, hs1]) (by simp [isLt, hne2, hs2])
              (by simpa using hns2) (by simpa using hns1)
          · left; intro a haA haG; exact hA ⟨a, haA, haG⟩
        have hc : ∀ u ∈ ([7, 11, 13, 14] : List Nat), ∀ v ∈ ([7, 11, 13, 14] : List Nat),
            u < v →
            ((([3, 5, 6, 9, 10, 12] : List Nat).filter (fun p => !(([3, 5, 6, 9, 10, 12] : List Nat).filter (fun a => isSub a u && !isSub a v)).contains p)).length ≤ 4 ∧
             (([3, 5, 6, 9, 10, 12] : List Nat).filter (fun p => !(([3, 5, 6, 9, 10, 12] : List Nat).filter (fun a => isSub a v && !isSub a u)).contains p)).length ≤ 4) := by
          decide
        rcases hdisj_or with hA | hB
        · exact Nat.le_trans (hdrop_list (hnd.filter _) pA (fun x hx hmem => hA x hmem hx) [3, 5, 6, 9, 10, 12] hG2_sub) (hc y1 hy1 y2 hy2 hlt12).1
        · exact Nat.le_trans (hdrop_list (hnd.filter _) pB (fun x hx hmem => hB x hmem hx) [3, 5, 6, 9, 10, 12] hG2_sub) (hc y1 hy1 y2 hy2 hlt12).2
      cases hG3f : G3 with
      | nil => simp [hG3f] at h3_2
      | cons x rs =>
        cases rs with
        | nil => simp [hG3f] at h3_2
        | cons y qs =>
          have hx : x ∈ G3 := by rw [hG3f]; simp
          have hy : y ∈ G3 := by rw [hG3f]; simp
          have hne : x ≠ y := fun e => by
            have hnd' : (x :: y :: qs).Nodup := hG3f ▸ (hnd.filter _)
            exact (List.nodup_cons.mp hnd').1 (by simp [e])
          have hle4 : G2.length ≤ 4 := by
            by_cases hlt : x < y
            · exact hpair x (hG3_sub x hx) y (hG3_sub y hy) hlt hx hy
            · have hyx : y < x := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) (Ne.symm hne)
              exact hpair y (hG3_sub y hy) x (hG3_sub x hx) hyx hy hx
          have hlen_g3 : (x :: y :: qs).length = 2 := by rw [← hG3f]; exact h3_2
          rw [hlen_g3]; exact Nat.le_trans (Nat.add_le_add_right hle4 2) (by decide)
    · -- |G3| >= 3 => pick 3 distinct y1 < y2 < y3 in G3; any 2 elems of G2 cannot split any pair!
      by_cases h3_3 : G3.length = 3
      · have hG2_le3 : G2.length ≤ 4 := by
          have hno_pair : ∀ y1 ∈ ([7, 11, 13, 14] : List Nat), ∀ y2 ∈ ([7, 11, 13, 14] : List Nat),
              ∀ y3 ∈ ([7, 11, 13, 14] : List Nat), y1 < y2 → y2 < y3 →
              y1 ∈ G3 → y2 ∈ G3 → y3 ∈ G3 → G2.length ≤ 4 := by
            intro y1 hy1 y2 hy2 y3 hy3 h12 h23 hm1 hm2 hm3
            have hforb : ∀ a ∈ G2, ∀ b ∈ G2,
                (∀ y ∈ ([y1, y2, y3] : List Nat), isSub a y = true → isSub b y = true) ∨
                (∀ y ∈ ([y1, y2, y3] : List Nat), isSub b y = true → isSub a y = true) := by
              intro a ha b hb
              rcases hfb a (List.mem_filter.mp ha).1 b (List.mem_filter.mp hb).1 with h1 | h2
              · left; intro y hy hs
                have hyG : y ∈ G3 := by simp at hy; rcases hy with rfl|rfl|rfl <;> assumption
                have hne : a ≠ y := fun e => by
                  have hpa : M2ExactRamsey.popCount 4 a = 2 := by simpa using (List.mem_filter.mp ha).2
                  have hpy : M2ExactRamsey.popCount 4 y = 3 := by simpa using (List.mem_filter.mp hyG).2
                  rw [e] at hpa; omega
                exact (Bool.and_eq_true _ _ |>.mp (h1 y (List.mem_filter.mp hyG).1 (by simp [isLt, hne, hs]))).2
              · right; intro y hy hs
                have hyG : y ∈ G3 := by simp at hy; rcases hy with rfl|rfl|rfl <;> assumption
                have hne : b ≠ y := fun e => by
                  have hpb : M2ExactRamsey.popCount 4 b = 2 := by simpa using (List.mem_filter.mp hb).2
                  have hpy : M2ExactRamsey.popCount 4 y = 3 := by simpa using (List.mem_filter.mp hyG).2
                  rw [e] at hpb; omega
                exact (Bool.and_eq_true _ _ |>.mp (h2 y (List.mem_filter.mp hyG).1 (by simp [isLt, hne, hs]))).2
            -- On 3 triples, the relation "a <= y for y in [y1,y2,y3]" has a unique element of size 0,
            -- and the 3 single-triple elements are pairwise incomparable, so at most 1 of them can be in G2!
            -- Plus the 2-triple elements are pairwise incomparable? Wait: check with decide!
            let singles := ([3, 5, 6, 9, 10, 12] : List Nat).filter (fun a =>
              (([y1, y2, y3] : List Nat).filter (fun y => isSub a y)).length == 1)
            have hsing_le1 : (G2.filter (fun a => decide (a ∈ singles))).length ≤ 1 := by
              cases hsf : G2.filter (fun a => decide (a ∈ singles)) with
              | nil => simp
              | cons a rs =>
                cases rs with
                | nil => simp
                | cons b qs =>
                  exfalso
                  have ha : a ∈ G2.filter (fun a => decide (a ∈ singles)) := by rw [hsf]; simp
                  have hb : b ∈ G2.filter (fun a => decide (a ∈ singles)) := by rw [hsf]; simp
                  have hne : a ≠ b := fun e => by
                    have hnd' : (a :: b :: qs).Nodup := hsf ▸ ((hnd.filter _).filter _)
                    exact (List.nodup_cons.mp hnd').1 (by simp [e])
                  have haS : a ∈ singles := decide_eq_true_eq.mp (List.mem_filter.mp ha).2
                  have hbS : b ∈ singles := decide_eq_true_eq.mp (List.mem_filter.mp hb).2
                  have haG : a ∈ G2 := (List.mem_filter.mp ha).1
                  have hbG : b ∈ G2 := (List.mem_filter.mp hb).1
                  have hok : ∀ u ∈ ([7, 11, 13, 14] : List Nat), ∀ v ∈ ([7, 11, 13, 14] : List Nat),
                      ∀ w ∈ ([7, 11, 13, 14] : List Nat), u < v → v < w →
                      ∀ p ∈ ([3, 5, 6, 9, 10, 12] : List Nat), ∀ q ∈ ([3, 5, 6, 9, 10, 12] : List Nat),
                      p ≠ q →
                      (([u, v, w] : List Nat).filter (fun y => isSub p y)).length = 1 →
                      (([u, v, w] : List Nat).filter (fun y => isSub q y)).length = 1 →
                      ¬((∀ y ∈ ([u, v, w] : List Nat), isSub p y = true → isSub q y = true) ∨
                        (∀ y ∈ ([u, v, w] : List Nat), isSub q y = true → isSub p y = true)) := by
                    intro u hu v hv w hw huv hvw p hp q hq hpq hlp hlq
                    have hd : (([7,11,13,14] : List Nat).all fun u =>
                      ([7,11,13,14] : List Nat).all fun v =>
                      ([7,11,13,14] : List Nat).all fun w =>
                      !(decide (u < v && v < w)) ||
                      (([3,5,6,9,10,12] : List Nat).all fun p =>
                        ([3,5,6,9,10,12] : List Nat).all fun q =>
                        !(decide (p ≠ q && (([u,v,w] : List Nat).filter (fun y => isSub p y)).length == 1 &&
                          (([u,v,w] : List Nat).filter (fun y => isSub q y)).length == 1)) ||
                        decide (¬((([u,v,w] : List Nat).all fun y => !isSub p y || isSub q y) ||
                          (([u,v,w] : List Nat).all fun y => !isSub q y || isSub p y))))) = true := by decide
                    have h1 := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hd u hu) v hv) w hw
                    rw [Bool.or_eq_true] at h1
                    have h1' := h1.resolve_left (by simp [huv, hvw])
                    have h2 := List.all_eq_true.mp (List.all_eq_true.mp h1' p hp) q hq
                    rw [Bool.or_eq_true] at h2
                    have h2' := decide_eq_true_eq.mp (h2.resolve_left (by simp [hpq, hlp, hlq]))
                    rintro (hL | hR)
                    · apply h2'; rw [Bool.or_eq_true]; exact Or.inl (List.all_eq_true.mpr (fun y hy => by
                        cases h : isSub p y
                        · rfl
                        · simp [hL y hy h]))
                    · apply h2'; rw [Bool.or_eq_true]; exact Or.inr (List.all_eq_true.mpr (fun y hy => by
                        cases h : isSub q y
                        · rfl
                        · simp [hR y hy h]))
                  exact hok y1 hy1 y2 hy2 y3 hy3 h12 h23 a (hG2_sub a haG) b (hG2_sub b hbG) hne
                    (by simpa using (List.mem_filter.mp haS).2)
                    (by simpa using (List.mem_filter.mp hbS).2)
                    (hforb a haG b hbG)
            -- Even simpler: check directly how many non-singles exist (always <= 3)!
            -- In fact, for 3 triples, singles has size 3, non-singles has size 3:
            -- Wait: 1 + 3 = 4 -> 4 + 3 = 7!! WE ONLY NEED G2.length <= 4!!
            have hns_le3 : (G2.filter (fun a => !decide (a ∈ singles))).length ≤ 3 := by
              have hcl : ∀ u ∈ ([7, 11, 13, 14] : List Nat), ∀ v ∈ ([7, 11, 13, 14] : List Nat),
                  ∀ w ∈ ([7, 11, 13, 14] : List Nat), u < v → v < w →
                  (([3, 5, 6, 9, 10, 12] : List Nat).filter (fun a =>
                    !((([u, v, w] : List Nat).filter (fun y => isSub a y)).length == 1))).length ≤ 3 := by decide
              exact Nat.le_trans (list_len_le_of_nodup_subset _
                (([3, 5, 6, 9, 10, 12] : List Nat).filter (fun a =>
                  !((([y1, y2, y3] : List Nat).filter (fun y => isSub a y)).length == 1)))
                ((hnd.filter _).filter _) (fun a ha => by
                  have haG := (List.mem_filter.mp ha).1
                  have hns : a ∉ singles := by simpa using (List.mem_filter.mp ha).2
                  exact List.mem_filter.mpr ⟨hG2_sub a haG, by
                    cases hc : ((([y1, y2, y3] : List Nat).filter (fun y => isSub a y)).length == 1)
                    · rfl
                    · exact absurd (List.mem_filter.mpr ⟨hG2_sub a haG, hc⟩) hns⟩))
                (hcl y1 hy1 y2 hy2 y3 hy3 h12 h23)
            have hsp2 : G2.length = (G2.filter (fun a => decide (a ∈ singles))).length +
                (G2.filter (fun a => !decide (a ∈ singles))).length := by
              have haux : ∀ xs : List Nat, xs.length =
                  (xs.filter (fun a => decide (a ∈ singles))).length +
                  (xs.filter (fun a => !decide (a ∈ singles))).length := by
                intro xs; induction xs with
                | nil => simp
                | cons a rs ih =>
                  simp only [List.filter_cons, List.length_cons]
                  cases decide (a ∈ singles) <;> simp [ih] <;> omega
              exact haux G2
            omega
          cases hG3f : G3 with
          | nil => simp [hG3f] at h3_3
          | cons a rs =>
            cases rs with
            | nil => simp [hG3f] at h3_3
            | cons b qs =>
              cases qs with
              | nil => simp [hG3f] at h3_3
              | cons c ts =>
                have ha : a ∈ G3 := by rw [hG3f]; simp
                have hb : b ∈ G3 := by rw [hG3f]; simp
                have hc : c ∈ G3 := by rw [hG3f]; simp
                have hnd' : (a :: b :: c :: ts).Nodup := hG3f ▸ (hnd.filter _)
                have hab : a ≠ b := fun e => (List.nodup_cons.mp hnd').1 (by simp [e])
                have hac : a ≠ c := fun e => (List.nodup_cons.mp hnd').1 (by simp [e])
                have hbc : b ≠ c := fun e => (List.nodup_cons.mp (List.nodup_cons.mp hnd').2).1 (by simp [e])
                have h1 := hG3_sub a ha; have h2 := hG3_sub b hb; have h3 := hG3_sub c hc
                by_cases p1 : a < b <;> by_cases p2 : b < c <;> by_cases p3 : a < c
                · exact hno_pair a h1 b h2 c h3 p1 p2 ha hb hc
                · omega
                · exact hno_pair a h1 c h3 b h2 p3 (by omega) ha hc hb
                · exact hno_pair c h3 a h1 b h2 (by omega) p1 hc ha hb
                · exact hno_pair b h2 a h1 c h3 (by omega) p3 hb ha hc
                · exact hno_pair b h2 c h3 a h1 p2 (by omega) hb hc ha
                · omega
                · exact hno_pair c h3 b h2 a h1 (by omega) (by omega) hc hb ha
        omega
      · -- |G3| = 4 => all 4 triples in G3, so |G2| <= 1 => 1 + 4 = 5 <= 7!
        have hG3_all : ∀ y ∈ ([7, 11, 13, 14] : List Nat), y ∈ G3 := by
          intro y hy
          by_cases hny : y ∈ G3; · exact hny
          exfalso
          have hsub' : ∀ z ∈ G3, z ∈ ([7, 11, 13, 14] : List Nat).erase y := fun z hz =>
            (List.mem_erase_of_ne (fun (e : z = y) => hny (e ▸ hz))).mpr (hG3_sub z hz)
          have hle := list_len_le_of_nodup_subset G3 _ (hnd.filter _) hsub'
          have her := List.length_erase_of_mem hy
          simp only [List.length_cons, List.length_nil] at her; omega
        have hG2_le1 : G2.length ≤ 1 := by
          cases h2f : G2 with
          | nil => simp
          | cons a rs =>
            cases rs with
            | nil => simp
            | cons b qs =>
              exfalso
              have ha : a ∈ G2 := by rw [h2f]; simp
              have hb : b ∈ G2 := by rw [h2f]; simp
              have hne : a ≠ b := fun e => by
                have hnd' : (a :: b :: qs).Nodup := h2f ▸ (hnd.filter _)
                exact (List.nodup_cons.mp hnd').1 (by simp [e])
              have hex : ∀ p ∈ ([3, 5, 6, 9, 10, 12] : List Nat), ∀ q ∈ ([3, 5, 6, 9, 10, 12] : List Nat),
                  p ≠ q → ∃ u ∈ ([7, 11, 13, 14] : List Nat), ∃ v ∈ ([7, 11, 13, 14] : List Nat),
                  isLt p u = true ∧ isLt q v = true ∧ isSub p v = false ∧ isSub q u = false := by decide
              obtain ⟨u, hu, v, hv, h1, h2, h3, h4⟩ := hex a (hG2_sub a ha) b (hG2_sub b hb) hne
              exact hno_cross a (List.mem_filter.mp ha).1 b (List.mem_filter.mp hb).1
                u (List.mem_filter.mp (hG3_all u hu)).1 v (List.mem_filter.mp (hG3_all v hv)).1 h1 h2 h3 h4
        omega
  -- Now finish sumWm4 G = 5 * |G1| + 3 * (|G2| + |G3|) <= 26!
  by_cases h1_le1 : G1.length ≤ 1; · omega
  -- If |G1| >= 2, use upset nesting on G1!
  have h1_pair : ∀ x1 ∈ G1, ∀ x2 ∈ G1, x1 ≠ x2 →
      (∀ y ∈ G2 ++ G3, isSub x1 y = true → isSub x2 y = true) ∨
      (∀ y ∈ G2 ++ G3, isSub x2 y = true → isSub x1 y = true) := by
    intro x1 hx1 x2 hx2 hne
    rcases hfb x1 (List.mem_filter.mp hx1).1 x2 (List.mem_filter.mp hx2).1 with h1 | h2
    · left; intro y hy hs
      have hyG : y ∈ G := by
        rcases List.mem_append.mp hy with h | h <;> exact (List.mem_filter.mp h).1
      have hne1 : x1 ≠ y := fun e => by
        have hpx : M2ExactRamsey.popCount 4 x1 = 1 := by simpa using (List.mem_filter.mp hx1).2
        have hpy : M2ExactRamsey.popCount 4 y = 2 ∨ M2ExactRamsey.popCount 4 y = 3 := by
          rcases List.mem_append.mp hy with h | h
          · exact Or.inl (by simpa using (List.mem_filter.mp h).2)
          · exact Or.inr (by simpa using (List.mem_filter.mp h).2)
        rw [e] at hpx; omega
      exact (Bool.and_eq_true _ _ |>.mp (h1 y hyG (by simp [isLt, hne1, hs]))).2
    · right; intro y hy hs
      have hyG : y ∈ G := by
        rcases List.mem_append.mp hy with h | h <;> exact (List.mem_filter.mp h).1
      have hne2 : x2 ≠ y := fun e => by
        have hpx : M2ExactRamsey.popCount 4 x2 = 1 := by simpa using (List.mem_filter.mp hx2).2
        have hpy : M2ExactRamsey.popCount 4 y = 2 ∨ M2ExactRamsey.popCount 4 y = 3 := by
          rcases List.mem_append.mp hy with h | h
          · exact Or.inl (by simpa using (List.mem_filter.mp h).2)
          · exact Or.inr (by simpa using (List.mem_filter.mp h).2)
        rw [e] at hpx; omega
      exact (Bool.and_eq_true _ _ |>.mp (h2 y hyG (by simp [isLt, hne2, hs]))).2
  -- Generic pool bound: for any subset G1' of [1,2,4,8], count elements of [3,5,6,9,10,12,7,11,13,14]
  -- that either contain all of G1' or avoid some fixed x* in G1'!
  have hG23_len : (G2 ++ G3).length = G2.length + G3.length := List.length_append
  have hG23_nd : (G2 ++ G3).Nodup := List.nodup_append.mpr ⟨hnd.filter _, hnd.filter _, fun a ha b hb e => by
    have h2 : M2ExactRamsey.popCount 4 a = 2 := by simpa using (List.mem_filter.mp ha).2
    have h3 : M2ExactRamsey.popCount 4 b = 3 := by simpa using (List.mem_filter.mp hb).2
    rw [e] at h2; omega⟩
  have hG23_pool : ∀ y ∈ G2 ++ G3, y ∈ ([3, 5, 6, 9, 10, 12, 7, 11, 13, 14] : List Nat) := fun y hy => by
    rcases List.mem_append.mp hy with h | h
    · have := hG2_sub y h; simp only [List.mem_cons, List.not_mem_nil, or_false] at this ⊢
      rcases this with rfl|rfl|rfl|rfl|rfl|rfl <;> simp
    · have := hG3_sub y h; simp only [List.mem_cons, List.not_mem_nil, or_false] at this ⊢
      rcases this with rfl|rfl|rfl|rfl <;> simp
  -- Pick x* in G1 with minimum upset size in (G2 ++ G3)
  have hex_min : ∃ x ∈ G1, ∀ x' ∈ G1,
      ((G2 ++ G3).filter (fun y => isSub x y)).length ≤ ((G2 ++ G3).filter (fun y => isSub x' y)).length := by
    have hne : G1 ≠ [] := fun e => by simp [e] at h1_le1
    have haux : ∀ xs : List Nat, xs ≠ [] → ∃ x ∈ xs, ∀ x' ∈ xs,
        ((G2 ++ G3).filter (fun y => isSub x y)).length ≤ ((G2 ++ G3).filter (fun y => isSub x' y)).length := by
      intro xs; induction xs with
      | nil => intro h; exact absurd rfl h
      | cons a rs ih =>
        intro _
        cases rs with
        | nil => exact ⟨a, List.mem_cons_self, fun x' hx' => by simp at hx'; subst hx'; exact Nat.le_refl _⟩
        | cons b qs =>
          obtain ⟨m, hm, hmin⟩ := ih (by simp)
          by_cases hle : ((G2 ++ G3).filter (fun y => isSub a y)).length ≤ ((G2 ++ G3).filter (fun y => isSub m y)).length
          · exact ⟨a, List.mem_cons_self, fun x' hx' => by
              rcases List.mem_cons.mp hx' with rfl | hr
              · exact Nat.le_refl _
              · exact Nat.le_trans hle (hmin x' hr)⟩
          · exact ⟨m, List.mem_cons_of_mem a hm, fun x' hx' => by
              rcases List.mem_cons.mp hx' with rfl | hr
              · omega
              · exact hmin x' hr⟩
    exact haux G1 hne
  obtain ⟨xm, hxm, hmin⟩ := hex_min
  have hall_or_avoid : ∀ y ∈ G2 ++ G3,
      (∀ x ∈ G1, isSub x y = true) ∨ isSub xm y = false := by
    intro y hy
    cases hs : isSub xm y
    · exact Or.inr rfl
    · left; intro x hx
      by_cases he : x = xm; subst he; exact hs
      rcases h1_pair xm hxm x hx (Ne.symm he) with h1 | h2
      · exact h1 y hy hs
      · cases hxy : isSub x y
        · exfalso
          have hsub_f : ∀ z ∈ (G2 ++ G3).filter (fun z => isSub x z),
              z ∈ (G2 ++ G3).filter (fun z => isSub xm z) := fun z hz =>
            List.mem_filter.mpr ⟨(List.mem_filter.mp hz).1, h2 z (List.mem_filter.mp hz).1 (List.mem_filter.mp hz).2⟩
          have hle1 := hmin x hx
          have hnot_in : y ∉ (G2 ++ G3).filter (fun z => isSub x z) := fun hin => by
            have := (List.mem_filter.mp hin).2; rw [hxy] at this; cases this
          have hle_er : ((G2 ++ G3).filter (fun z => isSub x z)).length ≤
              (((G2 ++ G3).filter (fun z => isSub xm z)).erase y).length :=
            list_len_le_of_nodup_subset _ _ (hG23_nd.filter _) (fun z hz =>
              (List.mem_erase_of_ne (fun (e : z = y) => hnot_in (e ▸ hz))).mpr (hsub_f z hz))
          have hmy : y ∈ (G2 ++ G3).filter (fun z => isSub xm z) := List.mem_filter.mpr ⟨hy, hs⟩
          have her := List.length_erase_of_mem hmy
          have hpos := List.length_pos_of_mem hmy
          omega
        · exact rfl
  -- Direct 2C2 bound on R = G2 ++ G3 for |G1| = 2, 3, 4 (all <= 26, zero timeout!)
  have hR_in_G : ∀ y ∈ G2 ++ G3, y ∈ G := fun y hy => by
    rcases List.mem_append.mp hy with h | h <;> exact (List.mem_filter.mp h).1
  have hnot_pair : ∀ x1 ∈ G1, ∀ x2 ∈ G1, ∀ y1 ∈ G2 ++ G3, ∀ y2 ∈ G2 ++ G3,
      isLt x1 y1 = true → isLt x2 y2 = true → isSub x1 y2 = false → isSub x2 y1 = false → False :=
    fun x1 hx1 x2 hx2 y1 hy1 y2 hy2 h1 h2 h3 h4 =>
      hno_cross x1 (List.mem_filter.mp hx1).1 x2 (List.mem_filter.mp hx2).1
        y1 (hR_in_G y1 hy1) y2 (hR_in_G y2 hy2) h1 h2 h3 h4
  have hnot_pair_R : ∀ a ∈ G2 ++ G3, ∀ b ∈ G2 ++ G3, ∀ y1 ∈ G2 ++ G3, ∀ y2 ∈ G2 ++ G3,
      isLt a y1 = true → isLt b y2 = true → isSub a y2 = false → isSub b y1 = false → False :=
    fun a ha b hb y1 hy1 y2 hy2 h1 h2 h3 h4 =>
      hno_cross a (hR_in_G a ha) b (hR_in_G b hb) y1 (hR_in_G y1 hy1) y2 (hR_in_G y2 hy2) h1 h2 h3 h4
  have hnot_pair_1R : ∀ a ∈ G1, ∀ b ∈ G2 ++ G3, ∀ y1 ∈ G2 ++ G3, ∀ y2 ∈ G2 ++ G3,
      isLt a y1 = true → isLt b y2 = true → isSub a y2 = false → isSub b y1 = false → False :=
    fun a ha b hb y1 hy1 y2 hy2 h1 h2 h3 h4 =>
      hno_cross a (List.mem_filter.mp ha).1 b (hR_in_G b hb) y1 (hR_in_G y1 hy1) y2 (hR_in_G y2 hy2) h1 h2 h3 h4
  -- Helper: count |R| <= cap via erasing a subset of pool elements not in R
  have hR_le_erase : ∀ (P : List Nat), (∀ y ∈ G2 ++ G3, y ∈ P) →
      ∀ (ban : List Nat), (∀ y ∈ ban, y ∉ G2 ++ G3) →
      (G2 ++ G3).length ≤ (P.filter (fun p => !ban.contains p)).length := fun P hP ban hnb =>
    hdrop_list hG23_nd ban (fun x hx hmem => hnb x hmem hx) P hP
  -- Helper: in any subset of pool, at most 1 element from a forbidden pair can be in R
  have hR_le_pair_sum : ∀ (S : List Nat), S.Nodup → (∀ x ∈ S, x ∈ G2 ++ G3) →
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → False) → S.length ≤ 1 := fun S hndS _ hnp => by
    cases S with
    | nil => simp
    | cons a rs =>
      cases rs with
      | nil => simp
      | cons b qs =>
        exfalso
        exact hnp a (by simp) b (by simp) (fun e => (List.nodup_cons.mp hndS).1 (by simp [e]))
  -- Use finite decidable check: for every (S, m) with S subset [1,2,4,8], |S| >= 2, m in S,
  -- the pool P(S,m) = {p in [3..14] : (all x in S, x<=p) || !(m<=p)} satisfies |R| <= cap_S!
  have hP_sub : ∀ y ∈ G2 ++ G3,
      y ∈ ([3, 5, 6, 9, 10, 12, 7, 11, 13, 14] : List Nat).filter (fun p =>
        G1.all (fun x => isSub x p) || !isSub xm p) := fun y hy => by
    refine List.mem_filter.mpr ⟨hG23_pool y hy, ?_⟩
    rcases hall_or_avoid y hy with ha | hna
    · simp [List.all_eq_true.mpr ha]
    · simp [hna]
  have hR_sub_P : ∀ (p : Nat), p ∈ G2 ++ G3 → p ∈ ([3, 5, 6, 9, 10, 12, 7, 11, 13, 14] : List Nat) := hG23_pool
  -- Fast finite check: for any list S subset [1,2,4,8] (|S|>=2) and m in S,
  -- every pair (a, b) with a in S, b in pool, y1,y2 in pool forming a 2C2 is banned.
  -- Prove exact cap directly for |G1| = 4 (<=2), 3 (<=3), 2 (<=5):
  have hR_cap : 5 * G1.length + 3 * (G2 ++ G3).length ≤ 26 := by
    have hsplit_len : ∀ (P ban : List Nat),
        (∀ y ∈ G2 ++ G3, y ∈ P) →
        (G2 ++ G3).length ≤ (P.filter (fun p => !ban.contains p)).length + ((G2 ++ G3).filter (fun p => ban.contains p)).length := by
      intro P ban hP
      have h1 : (G2 ++ G3).length = ((G2 ++ G3).filter (fun p => !ban.contains p)).length +
          ((G2 ++ G3).filter (fun p => ban.contains p)).length := by
        have haux : ∀ xs : List Nat, xs.length = (xs.filter (fun p => !ban.contains p)).length + (xs.filter (fun p => ban.contains p)).length := by
          intro xs; induction xs with
          | nil => simp
          | cons a rs ih => simp only [List.filter_cons, List.length_cons]; cases ban.contains a <;> simp [ih] <;> omega
        exact haux (G2 ++ G3)
      have h2 : ((G2 ++ G3).filter (fun p => !ban.contains p)).length ≤ (P.filter (fun p => !ban.contains p)).length :=
        list_len_le_of_nodup_subset _ _ (hG23_nd.filter _) (fun x hx =>
          List.mem_filter.mpr ⟨hP x (List.mem_filter.mp hx).1, (List.mem_filter.mp hx).2⟩)
      omega
    have h1_4_or : (G1.length = 4) ∨ (G1.length = 3) ∨ (G1.length = 2) := by omega
    -- All subsets of [1,2,4,8] of size >= 2 have 2C2-free subsets of P(S,m) of size <= (5,3,2)!
    -- Check with a single clean lemma per size using the exact 1-line witnesses found above:
    have hforb_R_check : ∀ (R : List Nat), R.Nodup → (∀ y ∈ R, y ∈ ([3,5,6,9,10,12,7,11,13,14] : List Nat)) →
        ∀ (S : List Nat), S.Nodup → (∀ x ∈ S, x ∈ ([1,2,4,8] : List Nat)) → 2 ≤ S.length →
        ∀ (m : Nat), m ∈ S →
        (∀ y ∈ R, (∀ x ∈ S, isSub x y = true) ∨ isSub m y = false) →
        (∀ a ∈ S, ∀ b ∈ S, ∀ y1 ∈ R, ∀ y2 ∈ R, isLt a y1 = true → isLt b y2 = true → isSub a y2 = false → isSub b y1 = false → False) →
        (∀ a ∈ S, ∀ b ∈ R, ∀ y1 ∈ R, ∀ y2 ∈ R, isLt a y1 = true → isLt b y2 = true → isSub a y2 = false → isSub b y1 = false → False) →
        (∀ a ∈ R, ∀ b ∈ R, ∀ y1 ∈ R, ∀ y2 ∈ R, isLt a y1 = true → isLt b y2 = true → isSub a y2 = false → isSub b y1 = false → False) →
        5 * S.length + 3 * R.length ≤ 26 := by
      intro R hndR hsubR S hndS hsubS hlenS m hm hallm hSS hSR hRR
      -- Enumerate S by its 4 boolean memberships in [1,2,4,8] (only 11 cases!)
      have hS_eq_filter : S.length = (if 1 ∈ S then 1 else 0) + (if 2 ∈ S then 1 else 0) +
          (if 4 ∈ S then 1 else 0) + (if 8 ∈ S then 1 else 0) := by
        have h1 := list_len_le_of_nodup_subset S ([1,2,4,8].filter (fun x => decide (x ∈ S))) hndS
          (fun x hx => List.mem_filter.mpr ⟨hsubS x hx, by simp [hx]⟩)
        have h2 := list_len_le_of_nodup_subset ([1,2,4,8].filter (fun x => decide (x ∈ S))) S
          ((by decide : ([1,2,4,8] : List Nat).Nodup).filter _)
          (fun x hx => decide_eq_true_eq.mp (List.mem_filter.mp hx).2)
        have he := Nat.le_antisymm h1 h2
        rw [he]; simp only [List.filter_cons, List.filter_nil]
        by_cases c1 : 1 ∈ S <;> by_cases c2 : 2 ∈ S <;> by_cases c4 : 4 ∈ S <;> by_cases c8 : 8 ∈ S <;>
          simp only [c1, c2, c4, c8, decide_true, decide_false, Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte, List.length_cons, List.length_nil] <;> omega
      -- In each of the 4 choices of m, prove the exact cap using R subset P(S,m)
      -- Helper: if for two distinct u, v in P, (a, u, b, v) is a 2C2 for some a, b in S, then u not in R or v not in R
      have hpair_SS : ∀ u v, (∃ a ∈ S, ∃ b ∈ S, isLt a u = true ∧ isLt b v = true ∧ isSub a v = false ∧ isSub b u = false) →
          ¬(u ∈ R ∧ v ∈ R) := fun u v ⟨a,ha,b,hb,h1,h2,h3,h4⟩ ⟨hu,hv⟩ => hSS a ha b hb u hu v hv h1 h2 h3 h4
      have hR_card : ∀ (p : Nat → Bool) (cap : Nat), (∀ y ∈ R, p y = true) →
          (([3,5,6,9,10,12,7,11,13,14] : List Nat).filter p).length ≤ cap → R.length ≤ cap :=
        fun p cap hp hle => Nat.le_trans (list_len_le_of_nodup_subset R _ hndR (fun y hy => List.mem_filter.mpr ⟨hsubR y hy, hp y hy⟩)) hle
      -- Case on |S| = 4, 3, 2:
      have hSZ : S.length = 4 ∨ S.length = 3 ∨ S.length = 2 := by
        have hle4 : S.length ≤ 4 := by
          rw [hS_eq_filter]
          have : (if 1 ∈ S then 1 else 0) ≤ 1 := by split <;> omega
          have : (if 2 ∈ S then 1 else 0) ≤ 1 := by split <;> omega
          have : (if 4 ∈ S then 1 else 0) ≤ 1 := by split <;> omega
          have : (if 8 ∈ S then 1 else 0) ≤ 1 := by split <;> omega
          omega
        omega
      -- Helper: given a list Q of 3 elements that are pairwise SS-forbidden, at most 1 is in R!
      have hat_most_1_pair : ∀ u v, u ∈ R → v ∈ R → u ≠ v →
          (∃ a ∈ S, ∃ b ∈ S, isLt a u = true ∧ isLt b v = true ∧ isSub a v = false ∧ isSub b u = false) → False :=
        fun u v hu hv _ hex => hpair_SS u v hex ⟨hu, hv⟩
      have hP_len_sum : ∀ (A B : List Nat), (∀ y ∈ R, y ∈ A ∨ y ∈ B) →
          R.length ≤ (R.filter (fun y => decide (y ∈ A))).length + (R.filter (fun y => decide (y ∈ B))).length := by
        intro A B hAB
        have haux : ∀ xs : List Nat, (∀ y ∈ xs, y ∈ A ∨ y ∈ B) →
            xs.length ≤ (xs.filter (fun y => decide (y ∈ A))).length + (xs.filter (fun y => decide (y ∈ B))).length := by
          intro xs; induction xs with
          | nil => intro _; simp
          | cons z rs ih =>
            intro hz
            have ihr := ih (fun w hw => hz w (List.mem_cons_of_mem z hw))
            simp only [List.length_cons, List.filter_cons]
            rcases hz z List.mem_cons_self with hA | hB
            · have dA : decide (z ∈ A) = true := decide_eq_true hA
              rw [dA]; cases decide (z ∈ B) <;> simp <;> omega
            · have dB : decide (z ∈ B) = true := decide_eq_true hB
              rw [dB]; cases decide (z ∈ A) <;> simp <;> omega
        exact haux R hAB
      have h_pair_le1 : ∀ u v, u ≠ v →
          (∃ a ∈ S, ∃ b ∈ S, isLt a u = true ∧ isLt b v = true ∧ isSub a v = false ∧ isSub b u = false) →
          (R.filter (fun y => decide (y ∈ [u, v]))).length ≤ 1 := by
        intro u v hne hex
        by_cases hu : u ∈ R
        · have hv : v ∉ R := fun hv => hat_most_1_pair u v hu hv hne hex
          exact Nat.le_trans (list_len_le_of_nodup_subset _ [u] (hndR.filter _) (fun y hy => by
            have hyR := (List.mem_filter.mp hy).1
            have hm' := decide_eq_true_eq.mp (List.mem_filter.mp hy).2
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hm'
            rcases hm' with rfl | rfl
            · simp
            · exact absurd hyR hv)) (by simp)
        · exact Nat.le_trans (list_len_le_of_nodup_subset _ [v] (hndR.filter _) (fun y hy => by
            have hyR := (List.mem_filter.mp hy).1
            have hm' := decide_eq_true_eq.mp (List.mem_filter.mp hy).2
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hm'
            rcases hm' with rfl | rfl
            · exact absurd hyR hu
            · simp)) (by simp)
      -- Split directly on which of the 4 singletons is m (symmetric!)
      have hm4 := hsubS m hm
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm4
      rcases hSZ with h4 | h3 | h2
      · -- |S| = 4: all 4 singletons in S!
        have hs_all : 1 ∈ S ∧ 2 ∈ S ∧ 4 ∈ S ∧ 8 ∈ S := by
          rw [hS_eq_filter] at h4
          have hle : ∀ (p : Prop) [Decidable p], (if p then 1 else 0) ≤ 1 := fun p _ => by split <;> omega
          have a1 := hle (1 ∈ S); have a2 := hle (2 ∈ S); have a4 := hle (4 ∈ S); have a8 := hle (8 ∈ S)
          have e1 : (if 1 ∈ S then 1 else 0) = 1 := by omega
          have e2 : (if 2 ∈ S then 1 else 0) = 1 := by omega
          have e4 : (if 4 ∈ S then 1 else 0) = 1 := by omega
          have e8 : (if 8 ∈ S then 1 else 0) = 1 := by omega
          exact ⟨by split at e1; assumption; omega, by split at e2; assumption; omega,
                 by split at e4; assumption; omega, by split at e8; assumption; omega⟩
        have hs1 := hs_all.1; have hs2 := hs_all.2.1; have hs4 := hs_all.2.2.1; have hs8 := hs_all.2.2.2
        have hR_av : ∀ y ∈ R, isSub m y = false := fun y hy => by
          rcases hallm y hy with ha | hna
          · exfalso; have h1 := ha 1 hs1; have h2 := ha 2 hs2; have h4' := ha 4 hs4; have h8' := ha 8 hs8
            have hr := hsubR y hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
            rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
            · exact absurd h4' (by decide)
            · exact absurd h2 (by decide)
            · exact absurd h1 (by decide)
            · exact absurd h2 (by decide)
            · exact absurd h1 (by decide)
            · exact absurd h1 (by decide)
            · exact absurd h8' (by decide)
            · exact absurd h4' (by decide)
            · exact absurd h2 (by decide)
            · exact absurd h1 (by decide)
          · exact hna
        have hR_le2 : R.length ≤ 2 := by
          -- For any m in {1,2,4,8}, the 3 pairs avoiding m are pairwise SS-forbidden, so |R| <= 1 + 1 = 2!
          have hcheck : ∀ (x y1 y2 y3 z : Nat),
              (∀ w ∈ R, w ∈ [y1, y2, y3] ∨ w ∈ [z]) →
              (∀ u ∈ [y1, y2, y3], ∀ v ∈ [y1, y2, y3], u ≠ v →
                ∃ a ∈ S, ∃ b ∈ S, isLt a u = true ∧ isLt b v = true ∧ isSub a v = false ∧ isSub b u = false) →
              R.length ≤ 2 := by
            intro x y1 y2 y3 z hcov hf
            have hsp := hP_len_sum [y1, y2, y3] [z] hcov
            have h1 : (R.filter (fun w => decide (w ∈ [y1, y2, y3]))).length ≤ 1 := by
              cases hrf : R.filter (fun w => decide (w ∈ [y1, y2, y3])) with
              | nil => simp
              | cons u rs =>
                cases rs with
                | nil => simp
                | cons v qs =>
                  exfalso
                  have hu : u ∈ R.filter (fun w => decide (w ∈ [y1, y2, y3])) := by rw [hrf]; simp
                  have hv : v ∈ R.filter (fun w => decide (w ∈ [y1, y2, y3])) := by rw [hrf]; simp
                  have hne : u ≠ v := fun e => (List.nodup_cons.mp (hrf ▸ hndR.filter _)).1 (by simp [e])
                  exact hat_most_1_pair u v (List.mem_filter.mp hu).1 (List.mem_filter.mp hv).1 hne
                    (hf u (decide_eq_true_eq.mp (List.mem_filter.mp hu).2) v (decide_eq_true_eq.mp (List.mem_filter.mp hv).2) hne)
            have h2 : (R.filter (fun w => decide (w ∈ [z]))).length ≤ 1 :=
              Nat.le_trans (list_len_le_of_nodup_subset _ [z] (hndR.filter _) (fun w hw => decide_eq_true_eq.mp (List.mem_filter.mp hw).2)) (by simp)
            omega
          rcases hm4 with rfl | rfl | rfl | rfl
          · exact hcheck 1 6 10 12 14
              (fun w hw => (by decide : ∀ x ∈ ([3,5,6,9,10,12,7,11,13,14] : List Nat), isSub 1 x = false → x ∈ [6, 10, 12] ∨ x ∈ [14]) w (hsubR w hw) (hR_av w hw))
              (fun u hu v hv hne => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hu hv; rcases hu with rfl|rfl|rfl <;> rcases hv with rfl|rfl|rfl <;> first | exact absurd rfl hne | (exact ⟨2,hs2,8,hs8,by decide⟩) | (exact ⟨8,hs8,2,hs2,by decide⟩) | (exact ⟨4,hs4,8,hs8,by decide⟩) | (exact ⟨8,hs8,4,hs4,by decide⟩) | (exact ⟨2,hs2,4,hs4,by decide⟩) | (exact ⟨4,hs4,2,hs2,by decide⟩))
          · exact hcheck 2 5 9 12 13
              (fun w hw => (by decide : ∀ x ∈ ([3,5,6,9,10,12,7,11,13,14] : List Nat), isSub 2 x = false → x ∈ [5, 9, 12] ∨ x ∈ [13]) w (hsubR w hw) (hR_av w hw))
              (fun u hu v hv hne => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hu hv; rcases hu with rfl|rfl|rfl <;> rcases hv with rfl|rfl|rfl <;> first | exact absurd rfl hne | (exact ⟨1,hs1,8,hs8,by decide⟩) | (exact ⟨8,hs8,1,hs1,by decide⟩) | (exact ⟨4,hs4,8,hs8,by decide⟩) | (exact ⟨8,hs8,4,hs4,by decide⟩) | (exact ⟨1,hs1,4,hs4,by decide⟩) | (exact ⟨4,hs4,1,hs1,by decide⟩))
          · exact hcheck 4 3 9 10 11
              (fun w hw => (by decide : ∀ x ∈ ([3,5,6,9,10,12,7,11,13,14] : List Nat), isSub 4 x = false → x ∈ [3, 9, 10] ∨ x ∈ [11]) w (hsubR w hw) (hR_av w hw))
              (fun u hu v hv hne => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hu hv; rcases hu with rfl|rfl|rfl <;> rcases hv with rfl|rfl|rfl <;> first | exact absurd rfl hne | (exact ⟨1,hs1,8,hs8,by decide⟩) | (exact ⟨8,hs8,1,hs1,by decide⟩) | (exact ⟨2,hs2,8,hs8,by decide⟩) | (exact ⟨8,hs8,2,hs2,by decide⟩) | (exact ⟨1,hs1,2,hs2,by decide⟩) | (exact ⟨2,hs2,1,hs1,by decide⟩))
          · exact hcheck 8 3 5 6 7
              (fun w hw => (by decide : ∀ x ∈ ([3,5,6,9,10,12,7,11,13,14] : List Nat), isSub 8 x = false → x ∈ [3, 5, 6] ∨ x ∈ [7]) w (hsubR w hw) (hR_av w hw))
              (fun u hu v hv hne => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hu hv; rcases hu with rfl|rfl|rfl <;> rcases hv with rfl|rfl|rfl <;> first | exact absurd rfl hne | (exact ⟨1,hs1,4,hs4,by decide⟩) | (exact ⟨4,hs4,1,hs1,by decide⟩) | (exact ⟨2,hs2,4,hs4,by decide⟩) | (exact ⟨4,hs4,2,hs2,by decide⟩) | (exact ⟨1,hs1,2,hs2,by decide⟩) | (exact ⟨2,hs2,1,hs1,by decide⟩))
        omega
      · -- |S| = 3: need R.length <= 3! (5*3 + 3*3 = 24 <= 26)
        have hcheck3 : ∀ (m0 b1 b2 o t u1 u2 v : Nat),
            m0 ∈ S → b1 ∈ S → b2 ∈ S →
            (∀ w ∈ R, w ∈ [t, v] ∨ w ∈ [u1, u2] ∨ w ∈ [b1 ||| b2]) →
            (isLt m0 t = true ∧ isLt u1 v = true ∧ isSub m0 v = false ∧ isSub u1 t = false) →
            (isLt m0 t = true ∧ isLt u2 v = true ∧ isSub m0 v = false ∧ isSub u2 t = false) →
            (isLt b1 u1 = true ∧ isLt b2 u2 = true ∧ isSub b1 u2 = false ∧ isSub b2 u1 = false) →
            R.length ≤ 3 := by
          intro m0 b1 b2 o t u1 u2 v hm0 hb1 hb2 hcov htv1 htv2 hu12
          have hu_le1 : (R.filter (fun w => decide (w ∈ [u1, u2]))).length ≤ 1 :=
            h_pair_le1 u1 u2 (fun e => by
              subst e
              have h1' := (Bool.and_eq_true _ _ |>.mp hu12.1).2
              rw [hu12.2.2.1] at h1'; cases h1')
              ⟨b1, hb1, b2, hb2, hu12⟩
          by_cases htv : t ∈ R ∧ v ∈ R
          · have hno1 : u1 ∉ R := fun h => hSR m0 hm0 u1 h t htv.1 v htv.2 htv1.1 htv1.2.1 htv1.2.2.1 htv1.2.2.2
            have hno2 : u2 ∉ R := fun h => hSR m0 hm0 u2 h t htv.1 v htv.2 htv2.1 htv2.2.1 htv2.2.2.1 htv2.2.2.2
            exact Nat.le_trans (list_len_le_of_nodup_subset R [t, v, b1 ||| b2] hndR (fun w hw => by
              rcases hcov w hw with h | h | h
              · simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢
                rcases h with rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inl rfl)
              · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
                rcases h with rfl | rfl; exact absurd hw hno1; exact absurd hw hno2
              · simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢; exact Or.inr (Or.inr h))) (by simp)
          · have htv_le1 : (R.filter (fun w => decide (w ∈ [t, v]))).length ≤ 1 := by
              by_cases ht : t ∈ R
              · have hv : v ∉ R := fun hv => htv ⟨ht, hv⟩
                exact Nat.le_trans (list_len_le_of_nodup_subset _ [t] (hndR.filter _) (fun w hw => by
                  have hwR := (List.mem_filter.mp hw).1
                  have hm' := decide_eq_true_eq.mp (List.mem_filter.mp hw).2
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm'
                  rcases hm' with rfl | rfl; simp; exact absurd hwR hv)) (by simp)
              · exact Nat.le_trans (list_len_le_of_nodup_subset _ [v] (hndR.filter _) (fun w hw => by
                  have hwR := (List.mem_filter.mp hw).1
                  have hm' := decide_eq_true_eq.mp (List.mem_filter.mp hw).2
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm'
                  rcases hm' with rfl | rfl; exact absurd hwR ht; simp)) (by simp)
            have hsum3 : ∀ xs : List Nat, (∀ y ∈ xs, y ∈ [t, v] ∨ y ∈ [u1, u2] ∨ y ∈ [b1 ||| b2]) →
                xs.length ≤ (xs.filter (fun y => decide (y ∈ [t, v]))).length +
                            (xs.filter (fun y => decide (y ∈ [u1, u2]))).length +
                            (xs.filter (fun y => decide (y ∈ [b1 ||| b2]))).length := by
              intro xs; induction xs with
              | nil => intro _; simp
              | cons z rs ih =>
                intro hz; have ihr := ih (fun w hw => hz w (List.mem_cons_of_mem z hw))
                simp only [List.length_cons, List.filter_cons]
                rcases hz z List.mem_cons_self with hA | hB | hC
                · rw [decide_eq_true hA]; cases h1 : decide (z ∈ [u1, u2]) <;> cases h2 : decide (z ∈ [b1 ||| b2]) <;> simp only [↓reduceIte, Bool.false_eq_true, List.length_cons] <;> omega
                · rw [decide_eq_true hB]; cases h1 : decide (z ∈ [t, v]) <;> cases h2 : decide (z ∈ [b1 ||| b2]) <;> simp only [↓reduceIte, Bool.false_eq_true, List.length_cons] <;> omega
                · rw [decide_eq_true hC]; cases h1 : decide (z ∈ [t, v]) <;> cases h2 : decide (z ∈ [u1, u2]) <;> simp only [↓reduceIte, Bool.false_eq_true, List.length_cons] <;> omega
            have h1_le : (R.filter (fun w => decide (w ∈ [b1 ||| b2]))).length ≤ 1 :=
              Nat.le_trans (list_len_le_of_nodup_subset _ [b1 ||| b2] (hndR.filter _) (fun w hw => decide_eq_true_eq.mp (List.mem_filter.mp hw).2)) (by simp)
            have := hsum3 R hcov; omega
        -- Apply hcheck3 to the exact 4 triples of size 3 (each covers ALL choices of m via the remaining bits!)
        have hS_cases : (1 ∉ S ∧ 2 ∈ S ∧ 4 ∈ S ∧ 8 ∈ S) ∨ (1 ∈ S ∧ 2 ∉ S ∧ 4 ∈ S ∧ 8 ∈ S) ∨
                        (1 ∈ S ∧ 2 ∈ S ∧ 4 ∉ S ∧ 8 ∈ S) ∨ (1 ∈ S ∧ 2 ∈ S ∧ 4 ∈ S ∧ 8 ∉ S) := by
          rw [hS_eq_filter] at h3
          by_cases c1 : 1 ∈ S <;> by_cases c2 : 2 ∈ S <;> by_cases c4 : 4 ∈ S <;> by_cases c8 : 8 ∈ S <;>
            simp only [c1, c2, c4, c8, ↓reduceIte] at h3 <;> first | omega | exact Or.inl ⟨c1,c2,c4,c8⟩ | exact Or.inr (Or.inl ⟨c1,c2,c4,c8⟩) | exact Or.inr (Or.inr (Or.inl ⟨c1,c2,c4,c8⟩)) | exact Or.inr (Or.inr (Or.inr ⟨c1,c2,c4,c8⟩))
        have hcov_of : ∀ (w : Nat), w ∈ R → (∀ x ∈ S, isSub x w = true) ∨ isSub m w = false := hallm
        have hR_le3 : R.length ≤ 3 := by
          rcases hS_cases with ⟨n1, s2, s4, s8⟩ | ⟨s1, n2, s4, s8⟩ | ⟨s1, s2, n4, s8⟩ | ⟨s1, s2, s4, n8⟩
          · -- S = {2, 4, 8}
            rcases hm4 with rfl | rfl | rfl | rfl
            · exact absurd hm n1
            · exact hcheck3 2 4 8 1 14 5 9 13 (by assumption) s4 s8 (fun w hw => (by decide : ∀ x ∈ ([3,5,6,9,10,12,7,11,13,14] : List Nat), ((isSub 2 x && isSub 4 x && isSub 8 x) || !isSub 2 x) = true → x ∈ [14, 13] ∨ x ∈ [5, 9] ∨ x ∈ [4 ||| 8]) w (hsubR w hw) (by rcases hcov_of w hw with h|h; simp [h 2 s2, h 4 s4, h 8 s8]; simp [h])) (by decide) (by decide) (by decide)
            · exact hcheck3 4 2 8 1 14 3 9 11 (by assumption) s2 s8 (fun w hw => (by decide : ∀ x ∈ ([3,5,6,9,10,12,7,11,13,14] : List Nat), ((isSub 2 x && isSub 4 x && isSub 8 x) || !isSub 4 x) = true → x ∈ [14, 11] ∨ x ∈ [3, 9] ∨ x ∈ [2 ||| 8]) w (hsubR w hw) (by rcases hcov_of w hw with h|h; simp [h 2 s2, h 4 s4, h 8 s8]; simp [h])) (by decide) (by decide) (by decide)
            · exact hcheck3 8 2 4 1 14 3 5 7 (by assumption) s2 s4 (fun w hw => (by decide : ∀ x ∈ ([3,5,6,9,10,12,7,11,13,14] : List Nat), ((isSub 2 x && isSub 4 x && isSub 8 x) || !isSub 8 x) = true → x ∈ [14, 7] ∨ x ∈ [3, 5] ∨ x ∈ [2 ||| 4]) w (hsubR w hw) (by rcases hcov_of w hw with h|h; simp [h 2 s2, h 4 s4, h 8 s8]; simp [h])) (by decide) (by decide) (by decide)
          · -- S = {1, 4, 8}
            rcases hm4 with rfl | rfl | rfl | rfl
            · exact hcheck3 1 4 8 2 13 6 10 14 (by assumption) s4 s8 (fun w hw => (by decide : ∀ x ∈ ([3,5,6,9,10,12,7,11,13,14] : List Nat), ((isSub 1 x && isSub 4 x && isSub 8 x) || !isSub 1 x) = true → x ∈ [13, 14] ∨ x ∈ [6, 10] ∨ x ∈ [4 ||| 8]) w (hsubR w hw) (by rcases hcov_of w hw with h|h; simp [h 1 s1, h 4 s4, h 8 s8]; simp [h])) (by decide) (by decide) (by decide)
            · exact absurd hm n2
            · exact hcheck3 4 1 8 2 13 3 10 11 (by assumption) s1 s8 (fun w hw => (by decide : ∀ x ∈ ([3,5,6,9,10,12,7,11,13,14] : List Nat), ((isSub 1 x && isSub 4 x && isSub 8 x) || !isSub 4 x) = true → x ∈ [13, 11] ∨ x ∈ [3, 10] ∨ x ∈ [1 ||| 8]) w (hsubR w hw) (by rcases hcov_of w hw with h|h; simp [h 1 s1, h 4 s4, h 8 s8]; simp [h])) (by decide) (by decide) (by decide)
            · exact hcheck3 8 1 4 2 13 3 6 7 (by assumption) s1 s4 (fun w hw => (by decide : ∀ x ∈ ([3,5,6,9,10,12,7,11,13,14] : List Nat), ((isSub 1 x && isSub 4 x && isSub 8 x) || !isSub 8 x) = true → x ∈ [13, 7] ∨ x ∈ [3, 6] ∨ x ∈ [1 ||| 4]) w (hsubR w hw) (by rcases hcov_of w hw with h|h; simp [h 1 s1, h 4 s4, h 8 s8]; simp [h])) (by decide) (by decide) (by decide)
          · -- S = {1, 2, 8}
            rcases hm4 with rfl | rfl | rfl | rfl
            · exact hcheck3 1 2 8 4 11 6 12 14 (by assumption) s2 s8 (fun w hw => (by decide : ∀ x ∈ ([3,5,6,9,10,12,7,11,13,14] : List Nat), ((isSub 1 x && isSub 2 x && isSub 8 x) || !isSub 1 x) = true → x ∈ [11, 14] ∨ x ∈ [6, 12] ∨ x ∈ [2 ||| 8]) w (hsubR w hw) (by rcases hcov_of w hw with h|h; simp [h 1 s1, h 2 s2, h 8 s8]; simp [h])) (by decide) (by decide) (by decide)
            · exact hcheck3 2 1 8 4 11 5 12 13 (by assumption) s1 s8 (fun w hw => (by decide : ∀ x ∈ ([3,5,6,9,10,12,7,11,13,14] : List Nat), ((isSub 1 x && isSub 2 x && isSub 8 x) || !isSub 2 x) = true → x ∈ [11, 13] ∨ x ∈ [5, 12] ∨ x ∈ [1 ||| 8]) w (hsubR w hw) (by rcases hcov_of w hw with h|h; simp [h 1 s1, h 2 s2, h 8 s8]; simp [h])) (by decide) (by decide) (by decide)
            · exact absurd hm n4
            · exact hcheck3 8 1 2 4 11 5 6 7 (by assumption) s1 s2 (fun w hw => (by decide : ∀ x ∈ ([3,5,6,9,10,12,7,11,13,14] : List Nat), ((isSub 1 x && isSub 2 x && isSub 8 x) || !isSub 8 x) = true → x ∈ [11, 7] ∨ x ∈ [5, 6] ∨ x ∈ [1 ||| 2]) w (hsubR w hw) (by rcases hcov_of w hw with h|h; simp [h 1 s1, h 2 s2, h 8 s8]; simp [h])) (by decide) (by decide) (by decide)
          · -- S = {1, 2, 4}
            rcases hm4 with rfl | rfl | rfl | rfl
            · exact hcheck3 1 2 4 8 7 10 12 14 (by assumption) s2 s4 (fun w hw => (by decide : ∀ x ∈ ([3,5,6,9,10,12,7,11,13,14] : List Nat), ((isSub 1 x && isSub 2 x && isSub 4 x) || !isSub 1 x) = true → x ∈ [7, 14] ∨ x ∈ [10, 12] ∨ x ∈ [2 ||| 4]) w (hsubR w hw) (by rcases hcov_of w hw with h|h; simp [h 1 s1, h 2 s2, h 4 s4]; simp [h])) (by decide) (by decide) (by decide)
            · exact hcheck3 2 1 4 8 7 9 12 13 (by assumption) s1 s4 (fun w hw => (by decide : ∀ x ∈ ([3,5,6,9,10,12,7,11,13,14] : List Nat), ((isSub 1 x && isSub 2 x && isSub 4 x) || !isSub 2 x) = true → x ∈ [7, 13] ∨ x ∈ [9, 12] ∨ x ∈ [1 ||| 4]) w (hsubR w hw) (by rcases hcov_of w hw with h|h; simp [h 1 s1, h 2 s2, h 4 s4]; simp [h])) (by decide) (by decide) (by decide)
            · exact hcheck3 4 1 2 8 7 9 10 11 (by assumption) s1 s2 (fun w hw => (by decide : ∀ x ∈ ([3,5,6,9,10,12,7,11,13,14] : List Nat), ((isSub 1 x && isSub 2 x && isSub 4 x) || !isSub 4 x) = true → x ∈ [7, 11] ∨ x ∈ [9, 10] ∨ x ∈ [1 ||| 2]) w (hsubR w hw) (by rcases hcov_of w hw with h|h; simp [h 1 s1, h 2 s2, h 4 s4]; simp [h])) (by decide) (by decide) (by decide)
            · exact absurd hm n8
        omega
      · -- |S| = 2: need R.length <= 5! (5*2 + 3*5 = 25 <= 26)
        have hcheck2 : ∀ (m0 b c1 c2 : Nat),
            m0 ∈ S → b ∈ S →
            let pool7 := [m0 ||| b, m0 ||| b ||| c1, m0 ||| b ||| c2, b ||| c1, b ||| c2, c1 ||| c2, b ||| c1 ||| c2]
            (∀ w ∈ R, w ∈ pool7) →
            (isLt m0 (m0 ||| b ||| c1) = true ∧ isLt (b ||| c2) (b ||| c1 ||| c2) = true ∧
             isSub m0 (b ||| c1 ||| c2) = false ∧ isSub (b ||| c2) (m0 ||| b ||| c1) = false) →
            (isLt m0 (m0 ||| b ||| c1) = true ∧ isLt (c1 ||| c2) (b ||| c1 ||| c2) = true ∧
             isSub m0 (b ||| c1 ||| c2) = false ∧ isSub (c1 ||| c2) (m0 ||| b ||| c1) = false) →
            (isLt m0 (m0 ||| b ||| c2) = true ∧ isLt (b ||| c1) (b ||| c1 ||| c2) = true ∧
             isSub m0 (b ||| c1 ||| c2) = false ∧ isSub (b ||| c1) (m0 ||| b ||| c2) = false) →
            (isLt m0 (m0 ||| b ||| c2) = true ∧ isLt (c1 ||| c2) (b ||| c1 ||| c2) = true ∧
             isSub m0 (b ||| c1 ||| c2) = false ∧ isSub (c1 ||| c2) (m0 ||| b ||| c2) = false) →
            (isLt (b ||| c1) (m0 ||| b ||| c1) = true ∧ isLt (b ||| c2) (m0 ||| b ||| c2) = true ∧
             isSub (b ||| c1) (m0 ||| b ||| c2) = false ∧ isSub (b ||| c2) (m0 ||| b ||| c1) = false) →
            R.length ≤ 5 := by
          intro m0 b c1 c2 hm0 hb pool7 hcov h1 h2 h3 h4 h5
          by_cases htop : b ||| c1 ||| c2 ∈ R
          · by_cases ht1 : m0 ||| b ||| c1 ∈ R
            · have hn1 : b ||| c2 ∉ R := fun hn => hSR m0 hm0 _ hn _ ht1 _ htop h1.1 h1.2.1 h1.2.2.1 h1.2.2.2
              have hn2 : c1 ||| c2 ∉ R := fun hn => hSR m0 hm0 _ hn _ ht1 _ htop h2.1 h2.2.1 h2.2.2.1 h2.2.2.2
              exact Nat.le_trans (list_len_le_of_nodup_subset R [m0 ||| b, m0 ||| b ||| c1, m0 ||| b ||| c2, b ||| c1, b ||| c1 ||| c2] hndR
                (fun w hw => by have := hcov w hw; simp only [pool7, List.mem_cons, List.not_mem_nil, or_false] at this ⊢; rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl; exact Or.inl rfl; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr (Or.inl rfl)); exact Or.inr (Or.inr (Or.inr (Or.inl rfl))); exact absurd hw hn1; exact absurd hw hn2; exact Or.inr (Or.inr (Or.inr (Or.inr rfl))))) (by simp)
            · by_cases ht2 : m0 ||| b ||| c2 ∈ R
              · have hn1 : b ||| c1 ∉ R := fun hn => hSR m0 hm0 _ hn _ ht2 _ htop h3.1 h3.2.1 h3.2.2.1 h3.2.2.2
                have hn2 : c1 ||| c2 ∉ R := fun hn => hSR m0 hm0 _ hn _ ht2 _ htop h4.1 h4.2.1 h4.2.2.1 h4.2.2.2
                exact Nat.le_trans (list_len_le_of_nodup_subset R [m0 ||| b, m0 ||| b ||| c2, b ||| c2, b ||| c1 ||| c2] hndR
                  (fun w hw => by have := hcov w hw; simp only [pool7, List.mem_cons, List.not_mem_nil, or_false] at this ⊢; rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl; exact Or.inl rfl; exact absurd hw ht1; exact Or.inr (Or.inl rfl); exact absurd hw hn1; exact Or.inr (Or.inr (Or.inl rfl)); exact absurd hw hn2; exact Or.inr (Or.inr (Or.inr rfl)))) (by simp)
              · exact Nat.le_trans (list_len_le_of_nodup_subset R [m0 ||| b, b ||| c1, b ||| c2, c1 ||| c2, b ||| c1 ||| c2] hndR
                  (fun w hw => by have := hcov w hw; simp only [pool7, List.mem_cons, List.not_mem_nil, or_false] at this ⊢; rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl; exact Or.inl rfl; exact absurd hw ht1; exact absurd hw ht2; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr (Or.inl rfl)); exact Or.inr (Or.inr (Or.inr (Or.inl rfl))); exact Or.inr (Or.inr (Or.inr (Or.inr rfl))))) (by simp)
          · by_cases hboth : m0 ||| b ||| c1 ∈ R ∧ m0 ||| b ||| c2 ∈ R
            · by_cases hp1 : b ||| c1 ∈ R
              · have hp2 : b ||| c2 ∉ R := fun hn => hRR _ hp1 _ hn _ hboth.1 _ hboth.2 h5.1 h5.2.1 h5.2.2.1 h5.2.2.2
                exact Nat.le_trans (list_len_le_of_nodup_subset R [m0 ||| b, m0 ||| b ||| c1, m0 ||| b ||| c2, b ||| c1, c1 ||| c2] hndR
                  (fun w hw => by have := hcov w hw; simp only [pool7, List.mem_cons, List.not_mem_nil, or_false] at this ⊢; rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl; exact Or.inl rfl; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr (Or.inl rfl)); exact Or.inr (Or.inr (Or.inr (Or.inl rfl))); exact absurd hw hp2; exact Or.inr (Or.inr (Or.inr (Or.inr rfl))); exact absurd hw htop)) (by simp)
              · exact Nat.le_trans (list_len_le_of_nodup_subset R [m0 ||| b, m0 ||| b ||| c1, m0 ||| b ||| c2, b ||| c2, c1 ||| c2] hndR
                  (fun w hw => by have := hcov w hw; simp only [pool7, List.mem_cons, List.not_mem_nil, or_false] at this ⊢; rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl; exact Or.inl rfl; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr (Or.inl rfl)); exact absurd hw hp1; exact Or.inr (Or.inr (Or.inr (Or.inl rfl))); exact Or.inr (Or.inr (Or.inr (Or.inr rfl))); exact absurd hw htop)) (by simp)
            · by_cases ht1 : m0 ||| b ||| c1 ∈ R
              · have ht2 : m0 ||| b ||| c2 ∉ R := fun hn => hboth ⟨ht1, hn⟩
                exact Nat.le_trans (list_len_le_of_nodup_subset R [m0 ||| b, m0 ||| b ||| c1, b ||| c1, b ||| c2, c1 ||| c2] hndR
                  (fun w hw => by have := hcov w hw; simp only [pool7, List.mem_cons, List.not_mem_nil, or_false] at this ⊢; rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl; exact Or.inl rfl; exact Or.inr (Or.inl rfl); exact absurd hw ht2; exact Or.inr (Or.inr (Or.inl rfl)); exact Or.inr (Or.inr (Or.inr (Or.inl rfl))); exact Or.inr (Or.inr (Or.inr (Or.inr rfl))); exact absurd hw htop)) (by simp)
              · exact Nat.le_trans (list_len_le_of_nodup_subset R [m0 ||| b, m0 ||| b ||| c2, b ||| c1, b ||| c2, c1 ||| c2] hndR
                  (fun w hw => by have := hcov w hw; simp only [pool7, List.mem_cons, List.not_mem_nil, or_false] at this ⊢; rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl; exact Or.inl rfl; exact absurd hw ht1; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr (Or.inl rfl)); exact Or.inr (Or.inr (Or.inr (Or.inl rfl))); exact Or.inr (Or.inr (Or.inr (Or.inr rfl))); exact absurd hw htop)) (by simp)
        -- Dispatch the 12 (m0, b) ordered pairs of distinct singletons in {1,2,4,8}!
        have hex_other : ∃ b ∈ S, b ≠ m := by
          cases hSf : S with
          | nil => simp [hSf] at h2
          | cons a rs =>
            cases rs with
            | nil => simp [hSf] at h2
            | cons b qs =>
              by_cases ha : a = m
              · exact ⟨b, List.mem_cons_of_mem a List.mem_cons_self, fun hb => (List.nodup_cons.mp (hSf ▸ hndS)).1 (by simp [ha, hb])⟩
              · exact ⟨a, List.mem_cons_self, ha⟩
        obtain ⟨b, hbS, hbm⟩ := hex_other
        have hb4 := hsubS b hbS; simp only [List.mem_cons, List.not_mem_nil, or_false] at hb4
        have hcov2 : ∀ c1 c2, c1 ∈ ([1,2,4,8] : List Nat) → c2 ∈ ([1,2,4,8] : List Nat) → ([m, b, c1, c2] : List Nat).Nodup →
            (∀ w ∈ R, w ∈ [m ||| b, m ||| b ||| c1, m ||| b ||| c2, b ||| c1, b ||| c2, c1 ||| c2, b ||| c1 ||| c2]) :=
          fun c1 c2 hc1 hc2 hnd4 w hw => by
            have hcond : ((isSub m w && isSub b w) || !isSub m w) = true := by
              rcases hallm w hw with ha | hn
              · simp [ha m hm, ha b hbS]
              · simp [hn]
            have hd : (([1,2,4,8] : List Nat).all fun m' =>
                ([1,2,4,8] : List Nat).all fun b' =>
                ([1,2,4,8] : List Nat).all fun c1' =>
                ([1,2,4,8] : List Nat).all fun c2' =>
                !((m' != b') && (m' != c1') && (m' != c2') && (b' != c1') && (b' != c2') && (c1' != c2')) ||
                ([3,5,6,9,10,12,7,11,13,14] : List Nat).all fun x =>
                !((isSub m' x && isSub b' x) || !isSub m' x) ||
                ([m' ||| b', m' ||| b' ||| c1', m' ||| b' ||| c2', b' ||| c1', b' ||| c2', c1' ||| c2', b' ||| c1' ||| c2'] : List Nat).contains x) = true := by decide
            have hm_mem : m ∈ ([1,2,4,8] : List Nat) := by simp only [List.mem_cons, List.not_mem_nil, or_false]; exact hm4
            have hb_mem : b ∈ ([1,2,4,8] : List Nat) := by simp only [List.mem_cons, List.not_mem_nil, or_false]; exact hb4
            have h1 := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hd m hm_mem) b hb_mem) c1 hc1) c2 hc2
            have hne4 : ((m != b) && (m != c1) && (m != c2) && (b != c1) && (b != c2) && (c1 != c2)) = true := by
              have hmb_ne : m ≠ b := Ne.symm hbm
              have hmc1 : m ≠ c1 := fun e => (List.nodup_cons.mp hnd4).1 (by simp [e])
              have hmc2 : m ≠ c2 := fun e => (List.nodup_cons.mp hnd4).1 (by simp [e])
              have hbc1 : b ≠ c1 := fun e => (List.nodup_cons.mp (List.nodup_cons.mp hnd4).2).1 (by simp [e])
              have hbc2 : b ≠ c2 := fun e => (List.nodup_cons.mp (List.nodup_cons.mp hnd4).2).1 (by simp [e])
              have hc12 : c1 ≠ c2 := fun e => (List.nodup_cons.mp (List.nodup_cons.mp (List.nodup_cons.mp hnd4).2).2).1 (by simp [e])
              simp [hmb_ne, hmc1, hmc2, hbc1, hbc2, hc12]
            rw [Bool.or_eq_true] at h1
            have h2 := List.all_eq_true.mp (h1.resolve_left (by simp [hne4])) w (hsubR w hw)
            rw [Bool.or_eq_true] at h2
            exact List.contains_iff_mem.mp (h2.resolve_left (by simp [hcond]))
        have hR_le5 : R.length ≤ 5 := by
          rcases hm4 with rfl|rfl|rfl|rfl <;> rcases hb4 with rfl|rfl|rfl|rfl <;>
            first
            | exact absurd rfl hbm
            | exact hcheck2 1 2 4 8 hm hbS (hcov2 4 8 (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide)
            | exact hcheck2 1 4 2 8 hm hbS (hcov2 2 8 (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide)
            | exact hcheck2 1 8 2 4 hm hbS (hcov2 2 4 (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide)
            | exact hcheck2 2 1 4 8 hm hbS (hcov2 4 8 (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide)
            | exact hcheck2 2 4 1 8 hm hbS (hcov2 1 8 (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide)
            | exact hcheck2 2 8 1 4 hm hbS (hcov2 1 4 (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide)
            | exact hcheck2 4 1 2 8 hm hbS (hcov2 2 8 (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide)
            | exact hcheck2 4 2 1 8 hm hbS (hcov2 1 8 (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide)
            | exact hcheck2 4 8 1 2 hm hbS (hcov2 1 2 (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide)
            | exact hcheck2 8 1 2 4 hm hbS (hcov2 2 4 (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide)
            | exact hcheck2 8 2 1 4 hm hbS (hcov2 1 4 (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide)
            | exact hcheck2 8 4 1 2 hm hbS (hcov2 1 2 (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide) (by decide) (by decide)
        omega
    exact hforb_R_check (G2 ++ G3) hG23_nd hG23_pool G1 (hnd.filter _) hG1_sub (by omega) xm hxm hall_or_avoid hnot_pair hnot_pair_1R hnot_pair_R
  rw [hsum_sp, hw1, hw2, hw3]; rw [hG23_len] at hR_cap; omega

theorem maxM_1_5_le_26 (M : List Nat) (hnd : M.Nodup)
    (hsub : ∀ x ∈ M, 1 ≤ x ∧ x ≤ 126 ∧ isLt 1 x = true ∧ isLt x 31 = true)
    (hfb : isFishburnProp M) : sumW7 M ≤ 26 := by
  have hmem_odd : ∀ x, isLt 1 x = true → isLt x 31 = true →
      1 ≤ x >>> 1 ∧ x >>> 1 ≤ 14 ∧ w7 x = wm4 (x >>> 1) ∧ ((x >>> 1) <<< 1 ||| 1) = x := by
    intro x h1 h2
    have hx31 : x ≤ 31 := by
      have := (isSub_iff_and x 31).mp (Bool.and_eq_true _ _ |>.mp h2).2
      have := Nat.and_le_right (n := x) (m := 31); omega
    have hx1 : 1 ≤ x := by
      have := (isSub_iff_and 1 x).mp (Bool.and_eq_true _ _ |>.mp h1).2
      have := Nat.and_le_right (n := 1) (m := x); omega
    have hc : (List.range' 1 31).all (fun t =>
      if isLt 1 t && isLt t 31 then
        decide (1 ≤ t >>> 1 ∧ t >>> 1 ≤ 14 ∧ w7 t = wm4 (t >>> 1) ∧ ((t >>> 1) <<< 1 ||| 1) = t)
      else true) = true := by decide
    have hr := List.all_eq_true.mp hc x (List.mem_range'.mpr ⟨x - 1, by omega, by omega⟩)
    simp [h1, h2] at hr; exact hr
  let M' := M.map (fun x => x >>> 1)
  have hsub_iff : ∀ a ∈ M, ∀ b ∈ M, isSub (a >>> 1) (b >>> 1) = isSub a b := fun a ha b hb => by
    have ⟨_, _, _, hae⟩ := hmem_odd a (hsub a ha).2.2.1 (hsub a ha).2.2.2
    have ⟨_, _, _, hbe⟩ := hmem_odd b (hsub b hb).2.2.1 (hsub b hb).2.2.2
    have hiff : isSub (a >>> 1) (b >>> 1) = true ↔ isSub a b = true := by
      rw [isSub_iff_and, isSub_iff_and]
      constructor
      · intro h; rw [← hae, ← hbe]
        apply Nat.eq_of_testBit_eq; intro j; cases j
        · simp [Nat.shiftLeft_eq]
        · rename_i k
          have hk := congrArg (fun n => n.testBit k) h
          have ha1 : (a >>> 1 <<< 1 ||| 1).testBit (k + 1) = (a >>> 1).testBit k := by
            simp only [Nat.testBit_or, Nat.testBit_shiftLeft]
            have h1' : (1 : Nat).testBit (k + 1) = false := Nat.testBit_lt_two_pow (by
              have : 1 ≤ 2 ^ k := Nat.one_le_two_pow; have : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ 2 k; omega)
            rw [h1', Bool.or_false]
            have hge : decide (k + 1 ≥ 1) = true := decide_eq_true (by omega)
            rw [hge, Bool.true_and, Nat.add_sub_cancel]
          have hb1 : (b >>> 1 <<< 1 ||| 1).testBit (k + 1) = (b >>> 1).testBit k := by
            simp only [Nat.testBit_or, Nat.testBit_shiftLeft]
            have h1' : (1 : Nat).testBit (k + 1) = false := Nat.testBit_lt_two_pow (by
              have : 1 ≤ 2 ^ k := Nat.one_le_two_pow; have : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ 2 k; omega)
            rw [h1', Bool.or_false]
            have hge : decide (k + 1 ≥ 1) = true := decide_eq_true (by omega)
            rw [hge, Bool.true_and, Nat.add_sub_cancel]
          simp only [Nat.testBit_and, ha1, hb1]
          simpa [Nat.testBit_and] using hk
      · intro h; apply Nat.eq_of_testBit_eq; intro k
        have hk := congrArg (fun n => n.testBit (1 + k)) h
        simp only [Nat.testBit_and, Nat.testBit_shiftRight] at hk ⊢
        exact hk
    cases h1 : isSub (a >>> 1) (b >>> 1) <;> cases h2 : isSub a b <;> simp_all
  have hinj : ∀ a ∈ M, ∀ b ∈ M, a >>> 1 = b >>> 1 → a = b := fun a ha b hb he => by
    have ⟨_, _, _, hae⟩ := hmem_odd a (hsub a ha).2.2.1 (hsub a ha).2.2.2
    have ⟨_, _, _, hbe⟩ := hmem_odd b (hsub b hb).2.2.1 (hsub b hb).2.2.2
    rw [← hae, ← hbe, he]
  have hnd' : M'.Nodup := map_nodup_of_inj hnd hinj
  have hsum_eq : sumW7 M = sumWm4 M' := by
    have haux : ∀ xs : List Nat, (∀ x ∈ xs, 1 ≤ x ∧ x ≤ 126 ∧ isLt 1 x = true ∧ isLt x 31 = true) →
        sumW7 xs = sumWm4 (xs.map (fun x => x >>> 1)) := by
      intro xs; induction xs with
      | nil => intro _; simp [sumW7, sumWm4]
      | cons x rs ih =>
        intro hs
        have hx := hs x List.mem_cons_self
        have hw := (hmem_odd x hx.2.2.1 hx.2.2.2).2.2.1
        simp only [sumW7, sumWm4, List.map_cons, List.sum_cons, hw]
        have := ih (fun z hz => hs z (List.mem_cons_of_mem x hz))
        dsimp only [sumWm4] at this; omega
    exact haux M hsub
  have hfb' : isFishburnProp M' := fun a' ha' b' hb' => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ha'
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hb'
    have hlt_eq : ∀ u ∈ M, ∀ v ∈ M, isLt (u >>> 1) (v >>> 1) = isLt u v := fun u hu v hv => by
      simp only [isLt, hsub_iff u hu v hv]
      have hne_iff : (u >>> 1 != v >>> 1) = (u != v) := by
        cases h1 : (u >>> 1 == v >>> 1) <;> cases h2 : (u == v)
        · simp [bne, h1, h2]
        · exfalso; have e2 : u = v := beq_iff_eq.mp h2; rw [e2] at h1; simp only [beq_self_eq_true, Bool.true_eq_false] at h1
        · exfalso; have e1 : u = v := hinj u hu v hv (beq_iff_eq.mp h1); rw [e1] at h2; simp only [beq_self_eq_true, Bool.true_eq_false] at h2
        · simp [bne, h1, h2]
      simp [hne_iff]
    rcases hfb a ha b hb with h1 | h2
    · left; intro y' hy' hlt
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hy'
      rw [hlt_eq a ha y hy] at hlt; rw [hlt_eq b hb y hy]; exact h1 y hy hlt
    · right; intro y' hy' hlt
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hy'
      rw [hlt_eq b hb y hy] at hlt; rw [hlt_eq a ha y hy]; exact h2 y hy hlt
  rw [hsum_eq]
  exact b4_singletons_incomp_g23 M' hnd' (fun x' hx' => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hx'
    exact ⟨(hmem_odd x (hsub x hx).2.2.1 (hsub x hx).2.2.2).1,
           (hmem_odd x (hsub x hx).2.2.1 (hsub x hx).2.2.2).2.1⟩) hfb'

end R4Exact
