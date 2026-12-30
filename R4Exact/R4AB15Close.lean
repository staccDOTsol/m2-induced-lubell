/-
  R4AB15Close.lean - Final standalone closure of the (1, 5) subcase
  when 1 in N, 31 not in T, and 63 in T (or 95 in T via swapping bits 5 and 6).

  Uses only Lean core and the local R4 proofs.
  Author: Jarett Dunn (@staccoverflow).
-/
import R4Core
import R4Sym
import R4AB16
import R4AB16Ext
import R4AB15Ext
import R4AB15Main

namespace R4Exact

private theorem list_len_le_of_nodup_subset' (l1 l2 : List Nat) (hnd : l1.Nodup)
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

private theorem sumW7_filter_split' (xs : List Nat) (p : Nat → Bool) :
    sumW7 xs = sumW7 (xs.filter p) + sumW7 (xs.filter (fun x => !p x)) := by
  induction xs with
  | nil => simp [sumW7]
  | cons a rs ih =>
    simp only [sumW7, List.filter_cons]
    cases p a <;> simp [sumW7] at ih ⊢ <;> omega

private theorem sumW7_singleton_le (xs : List Nat) (a : Nat) (hnd : xs.Nodup)
    (hsub : ∀ x ∈ xs, x = a) : sumW7 xs ≤ w7 a := by
  cases xs with
  | nil => simp [sumW7]
  | cons x rs =>
    have hx := hsub x List.mem_cons_self
    cases rs with
    | nil => simp [sumW7, hx]
    | cons y qs =>
      exfalso
      have hy := hsub y (List.mem_cons_of_mem x List.mem_cons_self)
      exact (List.nodup_cons.mp hnd).1 (by simp [hx, hy])

private theorem sumW7_sublist_le' (l1 l2 : List Nat) (hnd : l1.Nodup)
    (hsub : ∀ x ∈ l1, x ∈ l2) : sumW7 l1 ≤ sumW7 l2 := by
  induction l1 generalizing l2 with
  | nil => simp [sumW7]
  | cons a rs ih =>
    have ⟨han, hrn⟩ := List.nodup_cons.mp hnd
    have ha := hsub a List.mem_cons_self
    have hrest : ∀ x ∈ rs, x ∈ l2.erase a := fun x hx =>
      (List.mem_erase_of_ne (fun (e : x = a) => han (e ▸ hx))).mpr (hsub x (List.mem_cons_of_mem a hx))
    have hle := ih (l2.erase a) hrn hrest
    have her : sumW7 (l2.erase a) + w7 a = sumW7 l2 := by
      clear hle hrest han hrn hsub ih hnd rs
      induction l2 with
      | nil => cases ha
      | cons b bs ih2 =>
        by_cases hba : b = a
        · subst hba; simp [List.erase_cons_head, sumW7]; omega
        · have hbm : a ∈ bs := (List.mem_cons.mp ha).resolve_left (Ne.symm hba)
          have hne_beq : (b == a) = false := beq_false_of_ne hba
          simp only [List.erase_cons, hne_beq, Bool.false_eq_true, ↓reduceIte, sumW7]
          have := ih2 hbm; omega
    simp only [sumW7]; omega

private theorem sumW7_append' (l1 l2 : List Nat) : sumW7 (l1 ++ l2) = sumW7 l1 + sumW7 l2 := by
  induction l1 with
  | nil => simp [sumW7]
  | cons a rs ih => simp only [List.cons_append, sumW7]; omega

private theorem sumW7_const_le' (xs : List Nat) (c : Nat) (h : ∀ x ∈ xs, w7 x ≤ c) :
    sumW7 xs ≤ c * xs.length := by
  induction xs with
  | nil => simp [sumW7]
  | cons a rs ih =>
    simp only [sumW7, List.length_cons]
    have h1 := h a List.mem_cons_self
    have h2 := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    rw [Nat.mul_add, Nat.mul_one]; omega

private theorem isAntichain_subset' {A B : List Nat} (h : isAntichainProp B)
    (hsub : ∀ x ∈ A, x ∈ B) : isAntichainProp A :=
  fun a ha b hb hne => h a (hsub a ha) b (hsub b hb) hne

-- Helper: any element x with 1 <= x <= 126 and isLt x 31 = true has x in [1..30] and bit5=bit6=0.
private theorem lt31_props (x : Nat) (hx1 : 1 ≤ x) (hx2 : x ≤ 126) (hlt : isLt x 31 = true) :
    x ≤ 30 ∧ x.testBit 5 = false ∧ x.testBit 6 = false := by
  have hc : (List.range' 1 126).all (fun t =>
    !isLt t 31 || decide (t ≤ 30 ∧ t.testBit 5 = false ∧ t.testBit 6 = false)) = true := by decide
  have hr := List.all_eq_true.mp hc x (List.mem_range'.mpr ⟨x - 1, by omega, by omega⟩)
  rw [Bool.or_eq_true] at hr
  exact decide_eq_true_eq.mp (hr.resolve_left (by simp [hlt]))

-- Helper: popCount7 of x in {2..30} even (subset of B_4 on bits {1,2,3,4})
private theorem b4_even_sumW7_by_s (N0 : List Nat) (hnd : N0.Nodup)
    (hb : ∀ x ∈ N0, 2 ≤ x ∧ x ≤ 30 ∧ x.testBit 0 = false ∧ x.testBit 5 = false ∧ x.testBit 6 = false)
    (hac : isAntichainProp N0) :
    let s := (N0.filter (fun x => decide (x ∈ ([2, 4, 8, 16] : List Nat)))).length
    sumW7 N0 ≤ (match s with | 0 => 30 | 1 => 30 | 2 => 35 | 3 => 45 | _ => 60) := by
  let S := N0.filter (fun x => decide (x ∈ ([2, 4, 8, 16] : List Nat)))
  let R := N0.filter (fun x => !decide (x ∈ ([2, 4, 8, 16] : List Nat)))
  have hsp : sumW7 N0 = sumW7 S + sumW7 R := sumW7_filter_split' N0 (fun x => decide (x ∈ ([2, 4, 8, 16] : List Nat)))
  have hS_nd : S.Nodup := hnd.filter _
  have hR_nd : R.Nodup := hnd.filter _
  have hS_sum : sumW7 S ≤ 15 * S.length := sumW7_const_le' S 15 (fun x hx => by
    have hm := decide_eq_true_eq.mp (List.mem_filter.mp hx).2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl <;> decide)
  have hS_le4 : S.length ≤ 4 :=
    list_len_le_of_nodup_subset' S [2, 4, 8, 16] hS_nd (fun x hx => decide_eq_true_eq.mp (List.mem_filter.mp hx).2)
  have hR_in : ∀ x ∈ R, x ∈ ([6, 10, 12, 18, 20, 24, 14, 22, 26, 28, 30] : List Nat) := fun x hx => by
    have hxb := hb x (List.mem_filter.mp hx).1
    have hns : x ∉ ([2, 4, 8, 16] : List Nat) := by simpa using (List.mem_filter.mp hx).2
    have hxm : x % 2 = 0 := by have := Nat.testBit_zero x; rw [hxb.2.2.1] at this; simpa using this.symm
    have hc : (List.range' 2 29).all (fun t =>
      !(decide (t % 2 = 0 && t.testBit 5 = false && t.testBit 6 = false && !([2,4,8,16] : List Nat).contains t)) ||
      ([6, 10, 12, 18, 20, 24, 14, 22, 26, 28, 30] : List Nat).contains t) = true := by decide
    have hr := List.all_eq_true.mp hc x (List.mem_range'.mpr ⟨x - 2, by omega, by omega⟩)
    rw [Bool.or_eq_true] at hr
    have hcond : (decide (x % 2 = 0 && x.testBit 5 = false && x.testBit 6 = false && !([2,4,8,16] : List Nat).contains x)) = true := by
      have hns' : ([2, 4, 8, 16] : List Nat).contains x = false := by
        cases hc' : ([2, 4, 8, 16] : List Nat).contains x; rfl
        exact absurd (List.contains_iff_mem.mp hc') hns
      rw [decide_eq_true_eq]
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', hxm, hxb.2.2.2.1, hxb.2.2.2.2, hns', and_self]
    exact List.contains_iff_mem.mp (hr.resolve_left (by rw [hcond]; decide))
  have hR_av : ∀ x ∈ R, ∀ b ∈ S, isSub b x = false := fun x hx b hbS => by
    have hne : b ≠ x := fun e => by
      have hns : x ∉ ([2, 4, 8, 16] : List Nat) := by simpa using (List.mem_filter.mp hx).2
      exact hns (e ▸ decide_eq_true_eq.mp (List.mem_filter.mp hbS).2)
    have hnc := hac b (List.mem_filter.mp hbS).1 x (List.mem_filter.mp hx).1 hne
    exact (Bool.or_eq_false_iff.mp hnc).1
  -- Pure LYM bound on R using bits {1,2,3,4} minus bits of S (4 - S.length free bits, weight w7: pc=2 => 5, pc=3 => 3)
  have hR_le : sumW7 R ≤ (match S.length with | 0 => 30 | 1 => 15 | 2 => 5 | 3 => 0 | _ => 0) := by
    have hR_pc23 : ∀ x ∈ R, 2 ≤ popCount7 x ∧ popCount7 x ≤ 4 := fun x hx => by
      have hm := hR_in x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    have hbits_sub : ∀ (fb : List Nat), fb.Nodup → (∀ k ∈ fb, k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4) →
        (∀ x ∈ R, ∀ k < 7, k ∉ fb → x.testBit k = false) →
        (∀ k, 2 ≤ k ∧ k ≤ 4 ∧ k ≤ fb.length →
          M2ExactRamsey.fact fb.length * wk7 k ≤
          (match fb.length with | 4 => 30 | 3 => 15 | 2 => 5 | _ => 0) * (M2ExactRamsey.fact k * M2ExactRamsey.fact (fb.length - k))) →
        sumW7 R ≤ (match fb.length with | 4 => 30 | 3 => 15 | 2 => 5 | _ => 0) := by
      intro fb hfb_nd hfb_in hzero hst
      have hlen4 : fb.length ≤ 4 := list_len_le_of_nodup_subset' fb [1, 2, 3, 4] hfb_nd
        (fun k hk => by simp only [List.mem_cons, List.not_mem_nil, or_false]; exact hfb_in k hk)
      exact subcube_sumW7_le fb 0 _ 2 4 hfb_nd
        (fun b hb => by rcases hfb_in b hb with rfl|rfl|rfl|rfl <;> omega)
        (by omega) (fun k hk => by simpa using hst k hk) R hR_nd
        (fun x hx => by
          have hxb := hb x (List.mem_filter.mp hx).1
          have hpc := hR_pc23 x hx
          have hfilt : ((List.range 7).filter (fun k => k ∉ fb && x.testBit k)).length = 0 := by
            have : (List.range 7).filter (fun k => k ∉ fb && x.testBit k) = [] := by
              rw [List.filter_eq_nil_iff]; intro k hk
              have hk7 : k < 7 := List.mem_range.mp hk
              cases hkn : decide (k ∈ fb)
              · have := hzero x hx k hk7 (by simpa using hkn); simp [this]
              · simp [decide_eq_true_eq.mp hkn]
            rw [this]; rfl
          exact ⟨by omega, hfilt, by omega, by omega⟩)
        (fun u hu v hv k hk7 hkn => by rw [hzero u hu k hk7 hkn, hzero v hv k hk7 hkn])
        (isAntichain_subset' hac (fun x hx => (List.mem_filter.mp hx).1))
    -- Construct fb = [1,2,3,4] filtered by ¬(2^k ∈ S)!
    let fb := ([1, 2, 3, 4] : List Nat).filter (fun k => !decide ((1 <<< k) ∈ S))
    have hfb_nd : fb.Nodup := (by decide : ([1, 2, 3, 4] : List Nat).Nodup).filter _
    have hfb_in : ∀ k ∈ fb, k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := fun k hk => by
      have := (List.mem_filter.mp hk).1; simp only [List.mem_cons, List.not_mem_nil, or_false] at this; exact this
    have hfb_len : fb.length + S.length = 4 := by
      have h1 : fb.length + (([1, 2, 3, 4] : List Nat).filter (fun k => decide ((1 <<< k) ∈ S))).length = 4 := by
        have haux : ∀ xs : List Nat,
            (xs.filter (fun k => !decide ((1 <<< k) ∈ S))).length +
            (xs.filter (fun k => decide ((1 <<< k) ∈ S))).length = xs.length := by
          intro xs; induction xs with
          | nil => simp
          | cons a rs ih =>
            simp only [List.filter_cons, List.length_cons]
            cases decide ((1 <<< a) ∈ S) <;> simp <;> omega
        exact haux [1, 2, 3, 4]
      have h2 : (([1, 2, 3, 4] : List Nat).filter (fun k => decide ((1 <<< k) ∈ S))).length = S.length := by
        have hle1 : (([1, 2, 3, 4] : List Nat).filter (fun k => decide ((1 <<< k) ∈ S))).length ≤ S.length := by
          have hm := list_len_le_of_nodup_subset'
            ((([1, 2, 3, 4] : List Nat).filter (fun k => decide ((1 <<< k) ∈ S))).map (fun k => 1 <<< k))
            S
            (map_nodup_of_inj ((by decide : ([1, 2, 3, 4] : List Nat).Nodup).filter _)
              (fun a ha b hb he => by
                have ha' := (List.mem_filter.mp ha).1; have hb' := (List.mem_filter.mp hb).1
                simp only [List.mem_cons, List.not_mem_nil, or_false] at ha' hb'
                rcases ha' with rfl|rfl|rfl|rfl <;> rcases hb' with rfl|rfl|rfl|rfl <;> simp_all))
            (fun y hy => by
              obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hy
              exact decide_eq_true_eq.mp (List.mem_filter.mp hk).2)
          simpa using hm
        have hle2 : S.length ≤ (([1, 2, 3, 4] : List Nat).filter (fun k => decide ((1 <<< k) ∈ S))).length := by
          have hm := list_len_le_of_nodup_subset'
            (S.map (fun y => if y = 2 then 1 else if y = 4 then 2 else if y = 8 then 3 else 4))
            (([1, 2, 3, 4] : List Nat).filter (fun k => decide ((1 <<< k) ∈ S)))
            (map_nodup_of_inj hS_nd (fun a ha b hb he => by
              have ha' := decide_eq_true_eq.mp (List.mem_filter.mp ha).2
              have hb' := decide_eq_true_eq.mp (List.mem_filter.mp hb).2
              simp only [List.mem_cons, List.not_mem_nil, or_false] at ha' hb'
              rcases ha' with rfl|rfl|rfl|rfl <;> rcases hb' with rfl|rfl|rfl|rfl <;> simp_all))
            (fun k hk => by
              obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hk
              have hy' := decide_eq_true_eq.mp (List.mem_filter.mp hy).2
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hy'
              rcases hy' with rfl|rfl|rfl|rfl <;> exact List.mem_filter.mpr ⟨by simp, by simpa using hy⟩)
          simpa using hm
        omega
      omega
    have hzero : ∀ x ∈ R, ∀ k < 7, k ∉ fb → x.testBit k = false := fun x hx k hk7 hkn => by
      have hxb := hb x (List.mem_filter.mp hx).1
      have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by omega
      rcases hk_cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact hxb.2.2.1
      · have hm : 2 ∈ S := by
          by_cases h : (1 <<< 1) ∈ S; exact (by simpa using h)
          exact absurd (List.mem_filter.mpr ⟨by simp, by simpa using h⟩) hkn
        have hav := hR_av x hx 2 hm
        cases ht : x.testBit 1; rfl
        exfalso; have hs : isSub 2 x = true := by
          rw [isSub_iff_and]; apply Nat.eq_of_testBit_eq; intro j
          rw [Nat.testBit_and]
          by_cases hj : j = 1; subst hj; simp [ht]
          have : (2 : Nat).testBit j = false := by
            have := M2ExactRamsey.testBit_one_shiftLeft 1 j
            have h2 : (2 : Nat) = 1 <<< 1 := rfl
            rw [h2, this]; simp [hj]
          simp [this]
        rw [hs] at hav; cases hav
      · have hm : 4 ∈ S := by
          by_cases h : (1 <<< 2) ∈ S; exact (by simpa using h)
          exact absurd (List.mem_filter.mpr ⟨by simp, by simpa using h⟩) hkn
        have hav := hR_av x hx 4 hm
        cases ht : x.testBit 2; rfl
        exfalso; have hs : isSub 4 x = true := by
          rw [isSub_iff_and]; apply Nat.eq_of_testBit_eq; intro j
          rw [Nat.testBit_and]
          by_cases hj : j = 2; subst hj; simp [ht]
          have : (4 : Nat).testBit j = false := by
            have := M2ExactRamsey.testBit_one_shiftLeft 2 j
            have h4 : (4 : Nat) = 1 <<< 2 := rfl
            rw [h4, this]; simp [hj]
          simp [this]
        rw [hs] at hav; cases hav
      · have hm : 8 ∈ S := by
          by_cases h : (1 <<< 3) ∈ S; exact (by simpa using h)
          exact absurd (List.mem_filter.mpr ⟨by simp, by simpa using h⟩) hkn
        have hav := hR_av x hx 8 hm
        cases ht : x.testBit 3; rfl
        exfalso; have hs : isSub 8 x = true := by
          rw [isSub_iff_and]; apply Nat.eq_of_testBit_eq; intro j
          rw [Nat.testBit_and]
          by_cases hj : j = 3; subst hj; simp [ht]
          have : (8 : Nat).testBit j = false := by
            have := M2ExactRamsey.testBit_one_shiftLeft 3 j
            have h8 : (8 : Nat) = 1 <<< 3 := rfl
            rw [h8, this]; simp [hj]
          simp [this]
        rw [hs] at hav; cases hav
      · have hm : 16 ∈ S := by
          by_cases h : (1 <<< 4) ∈ S; exact (by simpa using h)
          exact absurd (List.mem_filter.mpr ⟨by simp, by simpa using h⟩) hkn
        have hav := hR_av x hx 16 hm
        cases ht : x.testBit 4; rfl
        exfalso; have hs : isSub 16 x = true := by
          rw [isSub_iff_and]; apply Nat.eq_of_testBit_eq; intro j
          rw [Nat.testBit_and]
          by_cases hj : j = 4; subst hj; simp [ht]
          have : (16 : Nat).testBit j = false := by
            have := M2ExactRamsey.testBit_one_shiftLeft 4 j
            have h16 : (16 : Nat) = 1 <<< 4 := rfl
            rw [h16, this]; simp [hj]
          simp [this]
        rw [hs] at hav; cases hav
      · exact hxb.2.2.2.1
      · exact hxb.2.2.2.2
    have hcases_s : S.length = 0 ∨ S.length = 1 ∨ S.length = 2 ∨ S.length = 3 ∨ S.length = 4 := by omega
    rcases hcases_s with hs0 | hs1 | hs2 | hs3 | hs4
    · have hf4 : fb.length = 4 := by omega
      have hb' := hbits_sub fb hfb_nd hfb_in hzero (fun k hk => by
        rw [hf4] at hk ⊢; have : k = 2 ∨ k = 3 ∨ k = 4 := by omega
        rcases this with rfl | rfl | rfl <;> decide)
      rw [hf4] at hb'; rw [hs0]; exact hb'
    · have hf3 : fb.length = 3 := by omega
      have hb' := hbits_sub fb hfb_nd hfb_in hzero (fun k hk => by
        rw [hf3] at hk ⊢; have : k = 2 ∨ k = 3 := by omega
        rcases this with rfl | rfl <;> decide)
      rw [hf3] at hb'; rw [hs1]; exact hb'
    · have hf2 : fb.length = 2 := by omega
      have hb' := hbits_sub fb hfb_nd hfb_in hzero (fun k hk => by
        rw [hf2] at hk ⊢; have : k = 2 := by omega
        subst this; decide)
      rw [hf2] at hb'; rw [hs2]; exact hb'
    · have hf1 : fb.length = 1 := by omega
      have hnil : R = [] := by
        cases hRf : R with
        | nil => rfl
        | cons x _ =>
          exfalso; have hx : x ∈ R := by rw [hRf]; simp
          have hpc := hR_pc23 x hx
          have hcnt : ((List.range 7).filter (fun k => x.testBit k)).length ≤ fb.length :=
            list_len_le_of_nodup_subset' _ fb ((List.nodup_range (n := 7)).filter _) (fun k hk => by
              by_cases hm : k ∈ fb; exact hm
              exfalso; have := hzero x hx k (List.mem_range.mp (List.mem_filter.mp hk).1) hm
              rw [(List.mem_filter.mp hk).2] at this; cases this)
          have hpc_eq : popCount7 x = ((List.range 7).filter (fun k => x.testBit k)).length := by
            have hc : (List.range 32).all (fun t => popCount7 t == ((List.range 7).filter (fun k => t.testBit k)).length) = true := by decide
            exact beq_iff_eq.mp (List.all_eq_true.mp hc x (List.mem_range.mpr (by have := (hb x (List.mem_filter.mp hx).1).2.1; omega)))
          omega
      rw [hnil, hs3]; decide
    · have hf0 : fb.length = 0 := by omega
      have hnil : R = [] := by
        cases hRf : R with
        | nil => rfl
        | cons x _ =>
          exfalso; have hx : x ∈ R := by rw [hRf]; simp
          have hpc := hR_pc23 x hx
          have hcnt : ((List.range 7).filter (fun k => x.testBit k)).length ≤ fb.length :=
            list_len_le_of_nodup_subset' _ fb ((List.nodup_range (n := 7)).filter _) (fun k hk => by
              by_cases hm : k ∈ fb; exact hm
              exfalso; have := hzero x hx k (List.mem_range.mp (List.mem_filter.mp hk).1) hm
              rw [(List.mem_filter.mp hk).2] at this; cases this)
          have hpc_eq : popCount7 x = ((List.range 7).filter (fun k => x.testBit k)).length := by
            have hc : (List.range 32).all (fun t => popCount7 t == ((List.range 7).filter (fun k => t.testBit k)).length) = true := by decide
            exact beq_iff_eq.mp (List.all_eq_true.mp hc x (List.mem_range.mpr (by have := (hb x (List.mem_filter.mp hx).1).2.1; omega)))
          omega
      rw [hnil, hs4]; decide
  have hcases : S.length = 0 ∨ S.length = 1 ∨ S.length = 2 ∨ S.length = 3 ∨ S.length = 4 := by omega
  rw [hsp]
  refine Nat.le_trans (Nat.add_le_add hS_sum hR_le) ?_
  rcases hcases with h | h | h | h | h <;> rw [h] <;> decide

private theorem popCount7_bounds' (x : Nat) (h1 : 1 ≤ x) (h2 : x ≤ 126) :
    1 ≤ popCount7 x ∧ popCount7 x ≤ 6 := by
  have hc : (List.range' 1 126).all (fun t => decide (1 ≤ popCount7 t ∧ popCount7 t ≤ 6)) = true := by decide
  exact decide_eq_true_eq.mp (List.all_eq_true.mp hc x (List.mem_range'.mpr ⟨x - 1, by omega, by omega⟩))

-- Helper: any antichain A in {65..125, bit0=1, bit6=1} missing a single bit b in {1,2,3,4} has sumW7 <= 20!
private theorem t_prime_miss_bit_le_20 (A : List Nat) (b : Nat) (hnd : A.Nodup)
    (hb_in : b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4)
    (hsub : ∀ y ∈ A, 65 ≤ y ∧ y ≤ 125 ∧ y.testBit 0 = true ∧ y.testBit 6 = true ∧ y.testBit b = false)
    (hac : isAntichainProp A) :
    sumW7 A ≤ 20 := by
  let bits := ([1, 2, 3, 4, 5] : List Nat).filter (fun k => k != b)
  have hlen : bits.length = 4 := by rcases hb_in with rfl|rfl|rfl|rfl <;> decide
  exact subcube_sumW7_le bits 2 20 0 4
    ((by decide : ([1, 2, 3, 4, 5] : List Nat).Nodup).filter _)
    (fun k hk => by
      have := (List.mem_filter.mp hk).1
      simp only [List.mem_cons, List.not_mem_nil, or_false] at this
      rcases this with rfl|rfl|rfl|rfl|rfl <;> omega)
    (by rw [hlen]; omega)
    (fun k hk => by
      rw [hlen] at hk ⊢
      have : k=0∨k=1∨k=2∨k=3∨k=4 := by omega
      rcases this with rfl|rfl|rfl|rfl|rfl <;> decide)
    A hnd
    (fun y hy => by
      have ⟨h1, h2, h0, h6, hbm⟩ := hsub y hy
      have hpc := popCount7_bounds' y (by omega) (by omega)
      have hge2 : 2 ≤ popCount7 y := by
        have hc : (List.range' 65 61).all (fun t => !(t.testBit 0 && t.testBit 6) || decide (2 ≤ popCount7 t)) = true := by decide
        have hym : y % 2 = 1 := by have := Nat.testBit_zero y; rw [h0] at this; simpa using this.symm
        have hr := List.all_eq_true.mp hc y (List.mem_range'.mpr ⟨y - 65, by omega, by omega⟩)
        rw [Bool.or_eq_true] at hr; exact decide_eq_true_eq.mp (hr.resolve_left (by simp [hym, h6]))
      have hoff : ((List.range 7).filter (fun k => k ∉ bits && y.testBit k)).length = 2 := by
        have hfl : (List.range 7).filter (fun k => k ∉ bits && y.testBit k) = [0, 6] := by
          suffices h : (List.range 7).filter (fun k => k ∉ bits && y.testBit k) =
              (List.range 7).filter (fun k => k == 0 || k == 6) by rw [h]; decide
          apply List.filter_congr
          intro k hk
          have hk7 := List.mem_range.mp hk
          have : k=0∨k=1∨k=2∨k=3∨k=4∨k=5∨k=6 := by omega
          rcases hb_in with rfl|rfl|rfl|rfl <;>
            rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [bits, h0, h6, hbm]
        rw [hfl]; rfl
      exact ⟨by omega, hoff, by omega, by omega⟩)
    (fun u hu v hv k hk7 hkn => by
      have : k=0∨k=1∨k=2∨k=3∨k=4∨k=5∨k=6 := by omega
      rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · rw [(hsub u hu).2.2.1, (hsub v hv).2.2.1]
      · rcases hb_in with rfl|rfl|rfl|rfl
        · rw [(hsub u hu).2.2.2.2, (hsub v hv).2.2.2.2]
        all_goals (exfalso; exact hkn (by simp [bits]))
      · rcases hb_in with rfl|rfl|rfl|rfl
        · exfalso; exact hkn (by simp [bits])
        · rw [(hsub u hu).2.2.2.2, (hsub v hv).2.2.2.2]
        all_goals (exfalso; exact hkn (by simp [bits]))
      · rcases hb_in with rfl|rfl|rfl|rfl
        · exfalso; exact hkn (by simp [bits])
        · exfalso; exact hkn (by simp [bits])
        · rw [(hsub u hu).2.2.2.2, (hsub v hv).2.2.2.2]
        · exfalso; exact hkn (by simp [bits])
      · rcases hb_in with rfl|rfl|rfl|rfl
        · exfalso; exact hkn (by simp [bits])
        · exfalso; exact hkn (by simp [bits])
        · exfalso; exact hkn (by simp [bits])
        · rw [(hsub u hu).2.2.2.2, (hsub v hv).2.2.2.2]
      · exfalso; exact hkn (by rcases hb_in with rfl|rfl|rfl|rfl <;> simp [bits])
      · rw [(hsub u hu).2.2.2.1, (hsub v hv).2.2.2.1])
    hac

-- The odd elements of T' above all the singletons in L contain every
-- one of those bits. The even elements of I contain none of them.
private def alignedPool (L : List Nat) : List Nat :=
  (List.range' 65 61).filter (fun u => L.all (fun x => isSub x u == u.testBit 0))

-- When x is a pair in N0, an element of I of rank 4 or 5 must avoid x.
private def pairPool (x : Nat) : List Nat :=
  (List.range' 66 59).filter (fun z =>
    z % 2 == 0 && !isSub x z && (popCount7 z == 4 || popCount7 z == 5))

private theorem pairPool_bound : ([6, 10, 12, 18, 20, 24] : List Nat).all
    (fun x => decide (maxACW7 (pairPool x) (pairPool x).length 0 ≤ 21)) = true := by decide

private theorem sumW7_le_on_pool (A pool : List Nat) (cap : Nat) (hnd : A.Nodup)
    (hac : isAntichainProp A) (hsub : ∀ x ∈ A, x ∈ pool)
    (hcap : maxACW7 pool pool.length 0 ≤ cap) : sumW7 A ≤ cap := by
  have h := maxACW7_sound pool.length pool A (Nat.le_refl _) hnd hsub hac 0
  rw [Nat.zero_add] at h
  exact Nat.le_trans h hcap

-- Main theorem: (1, 5) with 1 in N, 31 not in T, 63 in T => sumW7 <= 157!
theorem ab_1_5_B1_not_in_F_63_le_157 (G N M T I : List Nat)
    (hndN : N.Nodup) (hndM : M.Nodup) (hndT : T.Nodup) (hndI : I.Nodup)
    (hG_fb : isFishburnProp G)
    (hNG : ∀ x ∈ N, x ∈ G) (hTG : ∀ y ∈ T, y ∈ G)
    (h1N : 1 ∈ N) (h63T : 63 ∈ T)
    (hbN : ∀ x ∈ N, 1 ≤ x ∧ x ≤ 126 ∧ isLt x 31 = true)
    (hbM : ∀ m ∈ M, 1 ≤ m ∧ m ≤ 126 ∧ isLt 1 m = true ∧ isLt m 31 = true)
    (hbT : ∀ y ∈ T, 1 ≤ y ∧ y ≤ 126 ∧ isSub 1 y = true ∧ isLt y 31 = false)
    (hbI : ∀ z ∈ I, 1 ≤ z ∧ z ≤ 126 ∧ isSub 1 z = false ∧ isLt z 31 = false)
    (hN_ac : isAntichainProp N) (hT_ac : isAntichainProp T)
    (hfbM : isFishburnProp M) (hNI_ac : isAntichainProp (N ++ I))
    (hTI_ac : isAntichainProp (T ++ I))
    (hdisjNI : ∀ x ∈ N, ∀ z ∈ I, x ≠ z)
    (hdisjTI : ∀ y ∈ T, ∀ z ∈ I, y ≠ z) :
    sumW7 N + sumW7 M + sumW7 T + sumW7 I ≤ 157 := by
  have hM26 : sumW7 M ≤ 26 := maxM_1_5_le_26 M hndM hbM hfbM
  -- Split N = [1] ++ N0
  let N0 := N.filter (fun x => x != 1)
  have hN0_nd : N0.Nodup := hndN.filter _
  have hN_sp : sumW7 N = 15 + sumW7 N0 := by
    have hsp := sumW7_filter_split' N (fun x => x == 1)
    have hpos : N.filter (fun x => x == 1) = [1] := by
      have haux : ∀ xs : List Nat, xs.Nodup → 1 ∈ xs → xs.filter (fun x => x == 1) = [1] := by
        intro xs; induction xs with
        | nil => intro _ h; cases h
        | cons a rs ih =>
          intro hnd' hm; have ⟨han, hrn⟩ := List.nodup_cons.mp hnd'
          simp only [List.filter_cons]
          by_cases ha : a = 1
          · subst ha; simp only [beq_self_eq_true, ↓reduceIte]
            have hrn' : rs.filter (fun x => x == 1) = [] := by
              rw [List.filter_eq_nil_iff]; intro z hz
              simp [show z ≠ 1 from fun e => han (e ▸ hz)]
            rw [hrn']
          · have hbm : 1 ∈ rs := (List.mem_cons.mp hm).resolve_left (Ne.symm ha)
            simp [beq_false_of_ne ha, ih hrn hbm]
      exact haux N hndN h1N
    have hneg : N.filter (fun x => !(x == 1)) = N0 := by
      apply List.filter_congr; intro x _; simp [bne]
    rw [hpos, hneg] at hsp; simpa [sumW7, w7, popCount7] using hsp
  have hN0_b : ∀ x ∈ N0, 2 ≤ x ∧ x ≤ 30 ∧ x.testBit 0 = false ∧ x.testBit 5 = false ∧ x.testBit 6 = false := by
    intro x hx
    have hxN : x ∈ N := (List.mem_filter.mp hx).1
    have hne : x ≠ 1 := bne_iff_ne.mp (List.mem_filter.mp hx).2
    have ⟨h1, h2, hlt⟩ := hbN x hxN
    have ⟨h30, h5, h6⟩ := lt31_props x h1 h2 hlt
    have h0 : x.testBit 0 = false := by
      have hnc := hN_ac 1 h1N x hxN (Ne.symm hne)
      have hns := (Bool.or_eq_false_iff.mp hnc).1
      cases ht : x.testBit 0; rfl
      exfalso; have hs : isSub 1 x = true := by
        rw [isSub_iff_and]; apply Nat.eq_of_testBit_eq; intro k; cases k
        · rw [Nat.testBit_and, ht]; rfl
        · rw [Nat.testBit_and]; simp [Nat.testBit_succ]
      rw [hs] at hns; cases hns
    exact ⟨by omega, h30, h0, h5, h6⟩
  have hN0_ac : isAntichainProp N0 := isAntichain_subset' hN_ac (fun x hx => (List.mem_filter.mp hx).1)
  have hN0_le60 : sumW7 N0 ≤ 60 := by
    have := b4_even_sumW7_by_s N0 hN0_nd hN0_b hN0_ac
    dsimp only at this
    split at this <;> omega
  -- Split T = [63] ++ T'
  let T' := T.filter (fun y => y != 63)
  have hT'_nd : T'.Nodup := hndT.filter _
  have hT_sp : sumW7 T = 15 + sumW7 T' := by
    have hsp := sumW7_filter_split' T (fun y => y == 63)
    have hpos : T.filter (fun y => y == 63) = [63] := by
      have haux : ∀ xs : List Nat, xs.Nodup → 63 ∈ xs → xs.filter (fun y => y == 63) = [63] := by
        intro xs; induction xs with
        | nil => intro _ h; cases h
        | cons a rs ih =>
          intro hnd' hm; have ⟨han, hrn⟩ := List.nodup_cons.mp hnd'
          simp only [List.filter_cons]
          by_cases ha : a = 63
          · subst ha; simp only [beq_self_eq_true, ↓reduceIte]
            have hrn' : rs.filter (fun y => y == 63) = [] := by
              rw [List.filter_eq_nil_iff]; intro z hz
              simp [show z ≠ 63 from fun e => han (e ▸ hz)]
            rw [hrn']
          · have hbm : 63 ∈ rs := (List.mem_cons.mp hm).resolve_left (Ne.symm ha)
            simp [beq_false_of_ne ha, ih hrn hbm]
      exact haux T hndT h63T
    have hneg : T.filter (fun y => !(y == 63)) = T' := by
      apply List.filter_congr; intro y _; simp [bne]
    rw [hpos, hneg] at hsp; simpa [sumW7, w7, popCount7] using hsp
  have hT'_b : ∀ y ∈ T', 65 ≤ y ∧ y ≤ 125 ∧ y.testBit 0 = true ∧ y.testBit 6 = true := by
    intro y hy
    have hyT : y ∈ T := (List.mem_filter.mp hy).1
    have hne : y ≠ 63 := bne_iff_ne.mp (List.mem_filter.mp hy).2
    have ⟨h1, h2, hsub1, _⟩ := hbT y hyT
    have h0 : y.testBit 0 = true := by
      have := congrArg (fun n => n.testBit 0) ((isSub_iff_and 1 y).mp hsub1)
      simpa [Nat.testBit_and] using this
    have h6 : y.testBit 6 = true := by
      cases ht : y.testBit 6
      · exfalso
        have hlt64 : y < 64 := by
          cases Nat.lt_or_ge y 64 with
          | inl h => exact h
          | inr hge =>
            have : y.testBit 6 = true := by rw [Nat.testBit_eq_decide_div_mod_eq]; exact decide_eq_true (by omega)
            rw [this] at ht; cases ht
        have hs : isSub y 63 = true := by
          rw [isSub_iff_and]; apply Nat.eq_of_testBit_eq; intro k
          rw [Nat.testBit_and]
          by_cases hk : k < 6
          · have : k=0∨k=1∨k=2∨k=3∨k=4∨k=5 := by omega
            have h63b : (63 : Nat).testBit k = true := by rcases this with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
            simp [h63b]
          · have : y.testBit k = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show y < 2 ^ 6 by omega) (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 6 ≤ k)))
            simp [this]
        have hnc := hT_ac y hyT 63 h63T hne
        simp [isComp, hs] at hnc
      · rfl
    have hge65 : 65 ≤ y := by
      cases Nat.lt_or_ge y 64 with
      | inl h =>
        have : y.testBit 6 = false := Nat.testBit_lt_two_pow (show y < 2 ^ 6 by omega)
        rw [this] at h6; cases h6
      | inr h =>
        have : y ≠ 64 := fun e => by subst e; cases h0
        omega
    have hle125 : y ≤ 125 := by
      have : y ≠ 126 := fun e => by subst e; cases h0
      omega
    exact ⟨hge65, hle125, h0, h6⟩
  have hT'_ac : isAntichainProp T' := isAntichain_subset' hT_ac (fun y hy => (List.mem_filter.mp hy).1)
  have hI_b : ∀ z ∈ I, 64 ≤ z ∧ z ≤ 126 ∧ z.testBit 0 = false ∧ z.testBit 6 = true := by
    intro z hz
    have ⟨h1, h2, hns1, _⟩ := hbI z hz
    have h0 : z.testBit 0 = false := by
      cases ht : z.testBit 0; rfl
      exfalso; have hs : isSub 1 z = true := by
        rw [isSub_iff_and]; apply Nat.eq_of_testBit_eq; intro k; cases k
        · rw [Nat.testBit_and, ht]; rfl
        · rw [Nat.testBit_and]; simp [Nat.testBit_succ]
      rw [hs] at hns1; cases hns1
    have h6 : z.testBit 6 = true := by
      cases ht : z.testBit 6
      · exfalso
        have hlt64 : z < 64 := by
          cases Nat.lt_or_ge z 64 with
          | inl h => exact h
          | inr hge =>
            have : z.testBit 6 = true := by rw [Nat.testBit_eq_decide_div_mod_eq]; exact decide_eq_true (by omega)
            rw [this] at ht; cases ht
        have hs : isSub z 63 = true := by
          rw [isSub_iff_and]; apply Nat.eq_of_testBit_eq; intro k
          rw [Nat.testBit_and]
          by_cases hk : k < 6
          · have : k=0∨k=1∨k=2∨k=3∨k=4∨k=5 := by omega
            have h63b : (63 : Nat).testBit k = true := by rcases this with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
            simp [h63b]
          · have : z.testBit k = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show z < 2 ^ 6 by omega) (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 6 ≤ k)))
            simp [this]
        have hne : z ≠ 63 := fun e => hdisjTI 63 h63T z hz e.symm
        have hnc := hTI_ac z (List.mem_append_right _ hz) 63 (List.mem_append_left _ h63T) hne
        simp [isComp, hs] at hnc
      · rfl
    have hge64 : 64 ≤ z := by
      cases Nat.lt_or_ge z 64 with
      | inl h =>
        have : z.testBit 6 = false := Nat.testBit_lt_two_pow (show z < 2 ^ 6 by omega)
        rw [this] at h6; cases h6
      | inr h => exact h
    exact ⟨hge64, h2, h0, h6⟩
  have hI_ac : isAntichainProp I := isAntichain_subset' hTI_ac (fun z hz => List.mem_append_right _ hz)
  have hT'I_nd : (T' ++ I).Nodup := List.nodup_append.mpr ⟨hT'_nd, hndI, fun y hy z hz => hdisjTI y (List.mem_filter.mp hy).1 z hz⟩
  have hT'I_ac : isAntichainProp (T' ++ I) := isAntichain_subset' hTI_ac (fun u hu => by
    rcases List.mem_append.mp hu with h | h
    · exact List.mem_append_left _ (List.mem_filter.mp h).1
    · exact List.mem_append_right _ h)
  -- Case 1: 64 in I => T' = [], I = [64] => 75 + 26 + 15 + 15 = 131 <= 157
  by_cases h64I : 64 ∈ I
  · have hT'_nil : T' = [] := by
      cases hTf : T' with
      | nil => rfl
      | cons y _ =>
        exfalso; have hy : y ∈ T' := by rw [hTf]; simp
        have hyb := hT'_b y hy
        have hhs : isSub 64 y = true := by
          rw [isSub_iff_and]; apply Nat.eq_of_testBit_eq; intro k
          rw [Nat.testBit_and]
          by_cases hk : k = 6; subst hk; simp [hyb.2.2.2]
          have : (64 : Nat).testBit k = false := by
            have := M2ExactRamsey.testBit_one_shiftLeft 6 k
            have h64 : (64 : Nat) = 1 <<< 6 := rfl
            rw [h64, this]; simp [hk]
          simp [this]
        have hne : 64 ≠ y := fun e => by subst e; cases hyb.2.2.1
        have hnc := hT'I_ac 64 (List.mem_append_right _ h64I) y (List.mem_append_left _ hy) hne
        simp [isComp, hhs] at hnc
    have hI_15 : sumW7 I ≤ 15 :=
      Nat.le_trans (sumW7_singleton_le I 64 hndI (fun z hz => by
        by_cases he : z = 64; exact he
        exfalso; have hzb := hI_b z hz
        have hhs : isSub 64 z = true := by
          rw [isSub_iff_and]; apply Nat.eq_of_testBit_eq; intro k
          rw [Nat.testBit_and]
          by_cases hk : k = 6; subst hk; simp [hzb.2.2.2]
          have : (64 : Nat).testBit k = false := by
            have := M2ExactRamsey.testBit_one_shiftLeft 6 k
            have h64 : (64 : Nat) = 1 <<< 6 := rfl
            rw [h64, this]; simp [hk]
          simp [this]
        have hnc := hI_ac 64 h64I z hz (Ne.symm he)
        simp [isComp, hhs] at hnc)) (by decide)
    have h0 : sumW7 T' = 0 := by rw [hT'_nil]; rfl
    omega
  -- Now 64 not in I, so I subset {66..126, bit0=0, bit6=1}
  have hI_ge66 : ∀ z ∈ I, 66 ≤ z := fun z hz => by
    have hzb := hI_b z hz
    have hne : z ≠ 64 := fun e => h64I (e ▸ hz)
    have hne65 : z ≠ 65 := fun e => by subst e; cases hzb.2.2.1
    omega
  -- Case 2: N0 = [] => sumW7 (T' ++ I) <= 90 => 15 + 26 + 15 + 90 = 146 <= 157
  by_cases hN0_nil : N0 = []
  · have h90 : sumW7 (T' ++ I) ≤ 90 := ti_any_le_90 (T' ++ I) hT'I_nd (fun u hu => by
      rcases List.mem_append.mp hu with h | h
      · have hb := hT'_b u h; exact ⟨hb.1, by omega, hb.2.2.2⟩
      · have hb := hI_b u h; exact ⟨by have := hI_ge66 u h; omega, hb.2.1, hb.2.2.2⟩) hT'I_ac
    rw [sumW7_append'] at h90
    have h0 : sumW7 N0 = 0 := by rw [hN0_nil]; rfl
    omega
  -- Case 3: N0 != [] => 126 not in I!
  have h126_not_I : 126 ∉ I := fun h126 => by
    cases hNf : N0 with
    | nil => exact hN0_nil hNf
    | cons x _ =>
      have hx : x ∈ N0 := by rw [hNf]; simp
      have hxb := hN0_b x hx
      have hs : isSub x 126 = true := by
        rw [isSub_iff_and]; apply Nat.eq_of_testBit_eq; intro k
        rw [Nat.testBit_and]
        by_cases hk : k = 0; subst hk; simp [hxb.2.2.1]
        by_cases hk7 : k < 7
        · have : k=1∨k=2∨k=3∨k=4∨k=5∨k=6 := by omega
          have hb126 : (126 : Nat).testBit k = true := by rcases this with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
          simp [hb126]
        · have : x.testBit k = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show x < 2 ^ 7 by omega) (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 7 ≤ k)))
          simp [this]
      have hne : x ≠ 126 := by omega
      have hnc := hNI_ac x (List.mem_append_left _ (List.mem_filter.mp hx).1) 126 (List.mem_append_right _ h126) hne
      simp [isComp, hs] at hnc
  have hI_le125 : ∀ z ∈ I, z ≤ 124 := fun z hz => by
    have hzb := hI_b z hz
    have hne126 : z ≠ 126 := fun e => h126_not_I (e ▸ hz)
    have hne125 : z ≠ 125 := fun e => by subst e; cases hzb.2.2.1
    omega
  have hT'I_sub125 : ∀ u ∈ T' ++ I, 65 ≤ u ∧ u ≤ 125 ∧ u.testBit 6 = true := fun u hu => by
    rcases List.mem_append.mp hu with h | h
    · have hb := hT'_b u h; exact ⟨hb.1, hb.2.1, hb.2.2.2⟩
    · have hb := hI_b u h; exact ⟨by have := hI_ge66 u h; omega, by have := hI_le125 u h; omega, hb.2.2.2⟩
  -- Split on s = |N0 cap [2,4,8,16]|
  let S := N0.filter (fun x => decide (x ∈ ([2, 4, 8, 16] : List Nat)))
  have hN0_s := b4_even_sumW7_by_s N0 hN0_nd hN0_b hN0_ac
  have hS_le4 : S.length ≤ 4 :=
    list_len_le_of_nodup_subset' S [2, 4, 8, 16] (hN0_nd.filter _) (fun x hx => decide_eq_true_eq.mp (List.mem_filter.mp hx).2)
  -- Helper: upset nesting on S in T'
  have hex_min_S : S ≠ [] → ∃ xm ∈ S, ∀ y ∈ T', (∀ x ∈ S, isSub x y = true) ∨ isSub xm y = false := by
    intro hne
    have haux : ∀ xs : List Nat, xs ≠ [] → ∃ xm ∈ xs, ∀ x' ∈ xs,
        (T'.filter (fun y => isSub xm y)).length ≤ (T'.filter (fun y => isSub x' y)).length := by
      intro xs; induction xs with
      | nil => intro h; exact absurd rfl h
      | cons a rs ih =>
        intro _; cases rs with
        | nil => exact ⟨a, List.mem_cons_self, fun x' hx' => by simp at hx'; subst hx'; exact Nat.le_refl _⟩
        | cons b qs =>
          obtain ⟨m, hm, hmin⟩ := ih (by simp)
          by_cases hle : (T'.filter (fun y => isSub a y)).length ≤ (T'.filter (fun y => isSub m y)).length
          · exact ⟨a, List.mem_cons_self, fun x' hx' => by
              rcases List.mem_cons.mp hx' with rfl | hr; exact Nat.le_refl _; exact Nat.le_trans hle (hmin x' hr)⟩
          · exact ⟨m, List.mem_cons_of_mem a hm, fun x' hx' => by
              rcases List.mem_cons.mp hx' with rfl | hr; omega; exact hmin x' hr⟩
    obtain ⟨xm, hxm, hmin⟩ := haux S hne
    refine ⟨xm, hxm, fun y hy => ?_⟩
    cases hs : isSub xm y
    · exact Or.inr rfl
    · left; intro x hx
      by_cases he : x = xm; subst he; exact hs
      have hxmG : xm ∈ G := hNG xm (List.mem_filter.mp (List.mem_filter.mp hxm).1).1
      have hxG : x ∈ G := hNG x (List.mem_filter.mp (List.mem_filter.mp hx).1).1
      have hyG : y ∈ G := hTG y (List.mem_filter.mp hy).1
      have hne_xm : xm ≠ y := by have := hN0_b xm (List.mem_filter.mp hxm).1; have := hT'_b y hy; omega
      have hne_x : x ≠ y := by have := hN0_b x (List.mem_filter.mp hx).1; have := hT'_b y hy; omega
      rcases hG_fb xm hxmG x hxG with h1 | h2
      · exact (Bool.and_eq_true _ _ |>.mp (h1 y hyG (by simp [isLt, hne_xm, hs]))).2
      · cases hxy : isSub x y
        · exfalso
          have hsub_f : ∀ z ∈ T'.filter (fun z => isSub x z), z ∈ T'.filter (fun z => isSub xm z) := fun z hz => by
            have hzT' := (List.mem_filter.mp hz).1
            have hzG : z ∈ G := hTG z (List.mem_filter.mp hzT').1
            have hnz : x ≠ z := by have := hN0_b x (List.mem_filter.mp hx).1; have := hT'_b z hzT'; omega
            exact List.mem_filter.mpr ⟨hzT', (Bool.and_eq_true _ _ |>.mp (h2 z hzG (by simp [isLt, hnz, (List.mem_filter.mp hz).2]))).2⟩
          have hnot_in : y ∉ T'.filter (fun z => isSub x z) := fun hin => by
            have := (List.mem_filter.mp hin).2; rw [hxy] at this; cases this
          have hle_er : (T'.filter (fun z => isSub x z)).length ≤ ((T'.filter (fun z => isSub xm z)).erase y).length :=
            list_len_le_of_nodup_subset' _ _ (hT'_nd.filter _) (fun z hz =>
              (List.mem_erase_of_ne (fun (e : z = y) => hnot_in (e ▸ hz))).mpr (hsub_f z hz))
          have hmy : y ∈ T'.filter (fun z => isSub xm z) := List.mem_filter.mpr ⟨hy, hs⟩
          have her := List.length_erase_of_mem hmy
          have hpos := List.length_pos_of_mem hmy
          have hle1 := hmin x hx
          omega
        · exact rfl
  -- Helper: z in I avoids every x in S (bit b of z is false!)
  have hI_miss_S : ∀ z ∈ I, ∀ x ∈ S, isSub x z = false := fun z hz x hx => by
    have hxN : x ∈ N := (List.mem_filter.mp (List.mem_filter.mp hx).1).1
    have hne : x ≠ z := hdisjNI x hxN z hz
    have hnc := hNI_ac x (List.mem_append_left _ hxN) z (List.mem_append_right _ hz) hne
    exact (Bool.or_eq_false_iff.mp hnc).1
  -- By nesting, elements of T' outside TA all miss the same bit.
  -- For three or four singletons, TA ++ I lies in a pool of at most six elements.
  have hlarge : ∀ (L : List Nat) (cap : Nat), S ≠ [] → (∀ x ∈ L, x ∈ S) →
      maxACW7 (alignedPool L) (alignedPool L).length 0 ≤ cap →
      sumW7 T' + sumW7 I ≤ 20 + cap := by
    intro L cap hne hL hcap
    obtain ⟨xm, hxm, hnest⟩ := hex_min_S hne
    let TA := T'.filter (fun y => S.all (fun x => isSub x y))
    let TB := T'.filter (fun y => !(S.all (fun x => isSub x y)))
    have hTsp : sumW7 T' = sumW7 TA + sumW7 TB := sumW7_filter_split' T' (fun y => S.all (fun x => isSub x y))
    have hxm_in : xm ∈ ([2, 4, 8, 16] : List Nat) := decide_eq_true_eq.mp (List.mem_filter.mp hxm).2
    have hxm_bit : ∃ b, (b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4) ∧ xm = 1 <<< b := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hxm_in
      rcases hxm_in with rfl|rfl|rfl|rfl
      · exact ⟨1, Or.inl rfl, rfl⟩
      · exact ⟨2, Or.inr (Or.inl rfl), rfl⟩
      · exact ⟨3, Or.inr (Or.inr (Or.inl rfl)), rfl⟩
      · exact ⟨4, Or.inr (Or.inr (Or.inr rfl)), rfl⟩
    obtain ⟨bx, hbx, hxmeq⟩ := hxm_bit
    have hTB20 : sumW7 TB ≤ 20 := t_prime_miss_bit_le_20 TB bx (hT'_nd.filter _) hbx
      (fun y hy => by
        have hyT' := (List.mem_filter.mp hy).1
        have hnotall : S.all (fun x => isSub x y) = false := by simpa using (List.mem_filter.mp hy).2
        have hb := hT'_b y hyT'
        have hnav : isSub xm y = false := by
          rcases hnest y hyT' with hall | hn
          · exfalso; rw [List.all_eq_true.mpr hall] at hnotall; cases hnotall
          · exact hn
        have hbm : y.testBit bx = false := by
          cases ht : y.testBit bx; rfl
          exfalso; have hs : isSub xm y = true := by
            rw [hxmeq, isSub_iff_and]; apply Nat.eq_of_testBit_eq; intro k
            rw [Nat.testBit_and, M2ExactRamsey.testBit_one_shiftLeft]
            by_cases hk : k = bx; subst hk; simp [ht]; simp [hk]
          rw [hs] at hnav; cases hnav
        exact ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2, hbm⟩)
      (isAntichain_subset' hT'_ac (fun y hy => (List.mem_filter.mp hy).1))
    have hsub : ∀ u ∈ TA ++ I, u ∈ T' ++ I := fun u hu => by
      rcases List.mem_append.mp hu with hy | hz
      · exact List.mem_append_left _ (List.mem_filter.mp hy).1
      · exact List.mem_append_right _ hz
    have hnd : (TA ++ I).Nodup := List.nodup_append.mpr
      ⟨hT'_nd.filter _, hndI, fun y hy z hz => hdisjTI y (List.mem_filter.mp (List.mem_filter.mp hy).1).1 z hz⟩
    have hpool : ∀ u ∈ TA ++ I, u ∈ alignedPool L := fun u hu => by
      have hb := hT'I_sub125 u (hsub u hu)
      refine List.mem_filter.mpr ⟨List.mem_range'.mpr ⟨u - 65, by omega, by omega⟩, ?_⟩
      apply List.all_eq_true.mpr
      intro x hx
      apply beq_iff_eq.mpr
      rcases List.mem_append.mp hu with hy | hz
      · have hm := List.mem_filter.mp hy
        rw [(hT'_b u hm.1).2.2.1]
        exact List.all_eq_true.mp hm.2 x (hL x hx)
      · rw [(hI_b u hz).2.2.1]
        exact hI_miss_S u hz x (hL x hx)
    have hTAI := sumW7_le_on_pool (TA ++ I) (alignedPool L) cap hnd
      (isAntichain_subset' hT'I_ac hsub) hpool hcap
    rw [sumW7_append'] at hTAI
    omega
  -- Four singletons leave only 95 and 96 in the pool.
  by_cases hs4 : S.length = 4
  · have hS_all : ∀ x ∈ ([2, 4, 8, 16] : List Nat), x ∈ S := fun x hx => by
      by_cases hm : x ∈ S; exact hm
      exfalso
      have hle := list_len_le_of_nodup_subset' S (([2, 4, 8, 16] : List Nat).erase x) (hN0_nd.filter _)
        (fun z hz => (List.mem_erase_of_ne (fun (e : z = x) => hm (e ▸ hz))).mpr (decide_eq_true_eq.mp (List.mem_filter.mp hz).2))
      have her := List.length_erase_of_mem hx
      simp only [List.length_cons, List.length_nil] at her; omega
    have h40 := hlarge [2, 4, 8, 16] 20 (fun e => by simp [e] at hs4) hS_all (by decide)
    omega
  -- With three singletons, remove the unique missing singleton d.
  by_cases hs3 : S.length = 3
  · have hmiss_s : ∃ d ∈ ([2, 4, 8, 16] : List Nat), d ∉ S := by
      by_cases h2 : 2 ∈ S
      · by_cases h4 : 4 ∈ S
        · by_cases h8 : 8 ∈ S
          · by_cases h16 : 16 ∈ S
            · exfalso
              have := list_len_le_of_nodup_subset' [2, 4, 8, 16] S (by decide)
                (fun x hx => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl|rfl|rfl|rfl <;> assumption)
              simp only [List.length_cons, List.length_nil] at this; omega
            · exact ⟨16, by simp, h16⟩
          · exact ⟨8, by simp, h8⟩
        · exact ⟨4, by simp, h4⟩
      · exact ⟨2, by simp, h2⟩
    obtain ⟨d, hd_in, hd_not⟩ := hmiss_s
    have hS_other : ∀ x ∈ ([2, 4, 8, 16] : List Nat), x ≠ d → x ∈ S := fun x hx hxd => by
      by_cases hm : x ∈ S; exact hm
      exfalso
      have hle := list_len_le_of_nodup_subset' S (([2, 4, 8, 16] : List Nat).erase d |>.erase x) (hN0_nd.filter _)
        (fun z hz =>
          (List.mem_erase_of_ne (fun (e : z = x) => hm (e ▸ hz))).mpr
            ((List.mem_erase_of_ne (fun (e : z = d) => hd_not (e ▸ hz))).mpr (decide_eq_true_eq.mp (List.mem_filter.mp hz).2)))
      have h1 := List.length_erase_of_mem hd_in
      have hx_er : x ∈ ([2, 4, 8, 16] : List Nat).erase d := (List.mem_erase_of_ne hxd).mpr hx
      have h2 := List.length_erase_of_mem hx_er
      simp only [List.length_cons, List.length_nil] at h1 h2; omega
    have h53 := hlarge (([2, 4, 8, 16] : List Nat).filter (fun x => x != d)) 33
      (fun e => by simp [e] at hs3)
      (fun x hx => hS_other x (List.mem_filter.mp hx).1 (bne_iff_ne.mp (List.mem_filter.mp hx).2))
      (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hd_in
        rcases hd_in with rfl | rfl | rfl | rfl <;> decide)
    have h45 : sumW7 N0 ≤ 45 := by rw [hs3] at hN0_s; exact hN0_s
    omega
  -- Case 3c: s <= 2 => sumW7 N <= 50 (and <= 45 if s <= 1)
  have hN0_50 : sumW7 N0 ≤ (if S.length = 2 then 35 else 30) := by
    have : S.length = 0 ∨ S.length = 1 ∨ S.length = 2 := by omega
    rcases this with h | h | h <;> rw [h] at hN0_s ⊢ <;> exact hN0_s
  have hti := ti_no126_by_t6 (T' ++ I) hT'I_nd hT'I_sub125 hT'I_ac
  let t6 := ((T' ++ I).filter (fun x => decide (x ∈ t6Pool))).length
  have ht6_le5 : t6 ≤ 5 :=
    list_len_le_of_nodup_subset' _ t6Pool (hT'I_nd.filter _) (fun x hx => decide_eq_true_eq.mp (List.mem_filter.mp hx).2)
  -- Subcase t6 in {1,2,3,4}: sumW7 (T' ++ I) <= 65 => 50 + 26 + 15 + 65 = 156 <= 157!
  by_cases ht6_mid : 1 ≤ t6 ∧ t6 ≤ 4
  · have h65 : sumW7 (T' ++ I) ≤ 65 := by
      have : t6 = 1 ∨ t6 = 2 ∨ t6 = 3 ∨ t6 = 4 := by omega
      dsimp only at hti
      unfold t6 at this
      rcases this with h | h | h | h <;> rw [h] at hti <;> exact Nat.le_trans hti (by decide)
    rw [sumW7_append'] at h65
    have : sumW7 N0 ≤ 35 := by split at hN0_50 <;> omega
    omega
  -- Subcase t6 = 5: all of {125, 123, 119, 111, 95} in T' => |N0| <= 1 => wn <= 30 => 30+26+15+75 = 146 <= 157!
  by_cases ht6_5 : t6 = 5
  · have hall_t6 : ∀ y ∈ t6Pool, y ∈ T' := fun y hy => by
      have hmem_ti : y ∈ T' ++ I := by
        by_cases hm : y ∈ (T' ++ I).filter (fun x => decide (x ∈ t6Pool))
        · exact (List.mem_filter.mp hm).1
        · exfalso
          have hle := list_len_le_of_nodup_subset' ((T' ++ I).filter (fun x => decide (x ∈ t6Pool))) (t6Pool.erase y)
            (hT'I_nd.filter _) (fun z hz => (List.mem_erase_of_ne (fun (e : z = y) => hm (e ▸ hz))).mpr (decide_eq_true_eq.mp (List.mem_filter.mp hz).2))
          have her := List.length_erase_of_mem hy
          have hpl : t6Pool.length = 5 := rfl
          omega
      rcases List.mem_append.mp hmem_ti with hT' | hI
      · exact hT'
      · exfalso
        have hzb := hI_b y hI
        simp only [t6Pool, List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl|rfl|rfl|rfl|rfl <;> cases hzb.2.2.1
    have hN0_le1 : N0.length ≤ 1 := by
      cases hNf : N0 with
      | nil => simp
      | cons x1 rs =>
        cases rs with
        | nil => simp
        | cons x2 qs =>
          exfalso
          have hx1 : x1 ∈ N0 := by rw [hNf]; simp
          have hx2 : x2 ∈ N0 := by rw [hNf]; simp
          have hne : x1 ≠ x2 := fun e => (List.nodup_cons.mp (hNf ▸ hN0_nd)).1 (by simp [e])
          have hb1 := hN0_b x1 hx1; have hb2 := hN0_b x2 hx2
          have hnc := hN0_ac x1 hx1 x2 hx2 hne
          have h12 := (Bool.or_eq_false_iff.mp hnc).1
          have h21 := (Bool.or_eq_false_iff.mp hnc).2
          -- Pick bit b1 in x1 \ x2 and b2 in x2 \ x1 (both in {1,2,3,4}!)
          have hex_bit : ∀ a b, 2 ≤ a → a ≤ 30 → a.testBit 0 = false → a.testBit 5 = false → a.testBit 6 = false →
              2 ≤ b → b ≤ 30 → b.testBit 0 = false → b.testBit 5 = false → b.testBit 6 = false →
              isSub a b = false → ∃ k, (k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4) ∧ a.testBit k = true ∧ b.testBit k = false := by
            intro a b ha1 ha2 ha0 ha5 ha6 hb1' hb2' hb0 hb5 hb6 hns
            by_cases k1 : a.testBit 1 = true ∧ b.testBit 1 = false; exact ⟨1, Or.inl rfl, k1⟩
            by_cases k2 : a.testBit 2 = true ∧ b.testBit 2 = false; exact ⟨2, Or.inr (Or.inl rfl), k2⟩
            by_cases k3 : a.testBit 3 = true ∧ b.testBit 3 = false; exact ⟨3, Or.inr (Or.inr (Or.inl rfl)), k3⟩
            by_cases k4 : a.testBit 4 = true ∧ b.testBit 4 = false; exact ⟨4, Or.inr (Or.inr (Or.inr rfl)), k4⟩
            exfalso
            have hs : isSub a b = true := by
              rw [isSub_iff_and]; apply Nat.eq_of_testBit_eq; intro k
              rw [Nat.testBit_and]
              by_cases hk7 : k < 7
              · have : k=0∨k=1∨k=2∨k=3∨k=4∨k=5∨k=6 := by omega
                rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl
                · simp [ha0]
                · cases ha : a.testBit 1; simp; cases hb' : b.testBit 1; exact absurd ⟨ha, hb'⟩ k1; simp
                · cases ha : a.testBit 2; simp; cases hb' : b.testBit 2; exact absurd ⟨ha, hb'⟩ k2; simp
                · cases ha : a.testBit 3; simp; cases hb' : b.testBit 3; exact absurd ⟨ha, hb'⟩ k3; simp
                · cases ha : a.testBit 4; simp; cases hb' : b.testBit 4; exact absurd ⟨ha, hb'⟩ k4; simp
                · simp [ha5]
                · simp [ha6]
              · have : a.testBit k = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show a < 2 ^ 7 by omega) (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 7 ≤ k)))
                simp [this]
            rw [hs] at hns; cases hns
          obtain ⟨k1, hk1, h1k1, h2k1⟩ := hex_bit x1 x2 hb1.1 hb1.2.1 hb1.2.2.1 hb1.2.2.2.1 hb1.2.2.2.2 hb2.1 hb2.2.1 hb2.2.2.1 hb2.2.2.2.1 hb2.2.2.2.2 h12
          obtain ⟨k2, hk2, h2k2, h1k2⟩ := hex_bit x2 x1 hb2.1 hb2.2.1 hb2.2.2.1 hb2.2.2.2.1 hb2.2.2.2.2 hb1.1 hb1.2.1 hb1.2.2.1 hb1.2.2.2.1 hb1.2.2.2.2 h21
          let y1 := 127 ^^^ (1 <<< k2)
          let y2 := 127 ^^^ (1 <<< k1)
          have hy1T : y1 ∈ T' := hall_t6 y1 (by rcases hk2 with rfl|rfl|rfl|rfl <;> decide)
          have hy2T : y2 ∈ T' := hall_t6 y2 (by rcases hk1 with rfl|rfl|rfl|rfl <;> decide)
          have hsub_co : ∀ a k, a ≤ 30 → a.testBit k = false → isSub a (127 ^^^ (1 <<< k)) = true := by
            intro a k ha1 hak
            rw [isSub_iff_and]; apply Nat.eq_of_testBit_eq; intro j
            rw [Nat.testBit_and]
            by_cases hj : j = k; subst hj; simp [hak]
            by_cases hj7 : j < 7
            · have h127 : (127 : Nat).testBit j = true := by
                have : j=0∨j=1∨j=2∨j=3∨j=4∨j=5∨j=6 := by omega
                rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
              rw [Nat.testBit_xor, M2ExactRamsey.testBit_one_shiftLeft, h127]
              simp [hj]
            · have : a.testBit j = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (show a < 2 ^ 7 by omega) (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 7 ≤ j)))
              simp [this]
          have hns_co : ∀ a k, (k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4) → a.testBit k = true → isSub a (127 ^^^ (1 <<< k)) = false := by
            intro a k hk hak
            cases h : isSub a (127 ^^^ (1 <<< k)); rfl
            exfalso; have := congrArg (fun n => n.testBit k) ((isSub_iff_and a _).mp h)
            have hk0 : (127 ^^^ (1 <<< k)).testBit k = false := by rcases hk with rfl|rfl|rfl|rfl <;> rfl
            rw [Nat.testBit_and, hk0, hak] at this; cases this
          have h1y1 : isLt x1 y1 = true := by
            have hs : isSub x1 y1 = true := hsub_co x1 k2 hb1.2.1 h1k2
            have hne' : x1 ≠ y1 := by have := hT'_b y1 hy1T; omega
            simp [isLt, hne', hs]
          have h2y2 : isLt x2 y2 = true := by
            have hs : isSub x2 y2 = true := hsub_co x2 k1 hb2.2.1 h2k1
            have hne' : x2 ≠ y2 := by have := hT'_b y2 hy2T; omega
            simp [isLt, hne', hs]
          exact fishburn_no_split_2C2 G hG_fb
            (hNG x1 (List.mem_filter.mp hx1).1) (hNG x2 (List.mem_filter.mp hx2).1)
            (hTG y1 (List.mem_filter.mp hy1T).1) (hTG y2 (List.mem_filter.mp hy2T).1)
            h1y1 h2y2 (hns_co x1 k1 hk1 h1k1) (hns_co x2 k2 hk2 h2k2)
    have hN0_15 : sumW7 N0 ≤ 15 := Nat.le_trans (sumW7_const_le' N0 15 (fun x hx => by
      have hb := hN0_b x hx
      have hc : (List.range' 2 29).all (fun t => decide (w7 t ≤ 15)) = true := by decide
      exact decide_eq_true_eq.mp (List.all_eq_true.mp hc x (List.mem_range'.mpr ⟨x - 2, by omega, by omega⟩)))) (by omega)
    have h75 : sumW7 (T' ++ I) ≤ 75 := by
      have ht6_eq : ((T' ++ I).filter (fun x => decide (x ∈ t6Pool))).length = 5 := ht6_5
      dsimp only at hti; rw [ht6_eq] at hti; exact hti
    rw [sumW7_append'] at h75
    omega
  -- Subcase t6 = 0!
  have ht6_0 : t6 = 0 := by omega
  have hT'_t6_0 : (T'.filter (fun y => decide (y ∈ t6Pool))).length = 0 := by
    have : ((T' ++ I).filter (fun x => decide (x ∈ t6Pool))).length = 0 := ht6_0
    rw [List.filter_append, List.length_append] at this; omega
  have hT'_le50 : sumW7 T' ≤ 50 := by
    have := t_prime_le_50_plus_5_t6 T' hT'_nd hT'_b hT'_ac
    rw [hT'_t6_0] at this; omega
  -- If I = [] => 50 + 26 + 15 + 50 = 141 <= 157!
  by_cases hI_nil : I = []
  · have hI0 : sumW7 I = 0 := by rw [hI_nil]; rfl
    have : sumW7 N0 ≤ 35 := by split at hN0_50 <;> omega
    omega
  -- Now I != [] and t6 = 0 (so every z in I has 2 <= popCount7 z <= 5!)
  have hI_pc : ∀ z ∈ I, 2 ≤ popCount7 z ∧ popCount7 z ≤ 5 := fun z hz => by
    have hlo := hI_ge66 z hz; have hhi := hI_le125 z hz
    have hzb := hI_b z hz
    have hzm : z % 2 = 0 := by have := Nat.testBit_zero z; rw [hzb.2.2.1] at this; simpa using this.symm
    have hc : (List.range' 66 59).all (fun t => !(decide (t % 2 = 0 && t.testBit 6)) || decide (2 ≤ popCount7 t ∧ popCount7 t ≤ 5)) = true := by decide
    have hr := List.all_eq_true.mp hc z (List.mem_range'.mpr ⟨z - 66, by omega, by omega⟩)
    rw [Bool.or_eq_true] at hr; exact decide_eq_true_eq.mp (hr.resolve_left (by simp [hzm, hzb.2.2.2]))
  -- Pick z0 in I of minimum popCount7
  have hex_z0 : ∃ z0 ∈ I, ∀ z ∈ I, popCount7 z0 ≤ popCount7 z := by
    have haux : ∀ xs : List Nat, xs ≠ [] → ∃ z0 ∈ xs, ∀ z ∈ xs, popCount7 z0 ≤ popCount7 z := by
      intro xs; induction xs with
      | nil => intro h; exact absurd rfl h
      | cons a rs ih =>
        intro _; cases rs with
        | nil => exact ⟨a, List.mem_cons_self, fun z hz => by simp at hz; subst hz; exact Nat.le_refl _⟩
        | cons b qs =>
          obtain ⟨m, hm, hmin⟩ := ih (by simp)
          by_cases hle : popCount7 a ≤ popCount7 m
          · exact ⟨a, List.mem_cons_self, fun z hz => by
              rcases List.mem_cons.mp hz with rfl | hr; exact Nat.le_refl _; exact Nat.le_trans hle (hmin z hr)⟩
          · exact ⟨m, List.mem_cons_of_mem a hm, fun z hz => by
              rcases List.mem_cons.mp hz with rfl | hr; omega; exact hmin z hr⟩
    exact haux I hI_nil
  obtain ⟨z0, hz0I, hz0min⟩ := hex_z0
  have hT'_av : sumW7 T' ≤ (match popCount7 z0 with | 2 => 20 | 3 => 35 | 4 => 45 | _ => 75) :=
    t_prime_avoid_z0_le T' z0 hT'_nd
      ⟨hI_ge66 z0 hz0I, hI_le125 z0 hz0I, (hI_b z0 hz0I).2.2.1, (hI_b z0 hz0I).2.2.2⟩
      (fun y hy => by
        have hb := hT'_b y hy
        have hne : z0 ≠ y := fun e => hdisjTI y (List.mem_filter.mp hy).1 z0 hz0I e.symm
        have hnc := hT'I_ac z0 (List.mem_append_right _ hz0I) y (List.mem_append_left _ hy) hne
        exact ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2, (Bool.or_eq_false_iff.mp hnc).1⟩)
      hT'_ac
  have hz0_pc := hI_pc z0 hz0I
  -- Universal LYM bound on I on the free bits (5 - |S| bits, offset 1, minPc = popCount7 z0 - 1, maxPc = 4)
  have hI_free_le : ∀ (cap : Nat),
      (∀ k, popCount7 z0 - 1 ≤ k ∧ k ≤ 4 ∧ k ≤ 5 - S.length →
        M2ExactRamsey.fact (5 - S.length) * wk7 (1 + k) ≤
          cap * (M2ExactRamsey.fact k * M2ExactRamsey.fact ((5 - S.length) - k))) →
      sumW7 I ≤ cap := by
    intro cap hst
    let fb := ([1, 2, 3, 4, 5] : List Nat).filter (fun k => !decide ((1 <<< k) ∈ S))
    have hfb_nd : fb.Nodup := (by decide : ([1, 2, 3, 4, 5] : List Nat).Nodup).filter _
    have hfb_len : fb.length = 5 - S.length := by
      have h1 : fb.length + (([1, 2, 3, 4, 5] : List Nat).filter (fun k => decide ((1 <<< k) ∈ S))).length = 5 := by
        have haux : ∀ xs : List Nat,
            (xs.filter (fun k => !decide ((1 <<< k) ∈ S))).length +
            (xs.filter (fun k => decide ((1 <<< k) ∈ S))).length = xs.length := by
          intro xs; induction xs with
          | nil => simp
          | cons a rs ih =>
            simp only [List.filter_cons, List.length_cons]
            cases decide ((1 <<< a) ∈ S) <;> simp <;> omega
        exact haux [1, 2, 3, 4, 5]
      have h2 : (([1, 2, 3, 4, 5] : List Nat).filter (fun k => decide ((1 <<< k) ∈ S))).length = S.length := by
        have hle1 : (([1, 2, 3, 4, 5] : List Nat).filter (fun k => decide ((1 <<< k) ∈ S))).length ≤ S.length := by
          have hm := list_len_le_of_nodup_subset'
            ((([1, 2, 3, 4, 5] : List Nat).filter (fun k => decide ((1 <<< k) ∈ S))).map (fun k => 1 <<< k))
            S
            (map_nodup_of_inj ((by decide : ([1, 2, 3, 4, 5] : List Nat).Nodup).filter _)
              (fun a ha b hb he => by
                have ha' := (List.mem_filter.mp ha).1; have hb' := (List.mem_filter.mp hb).1
                simp only [List.mem_cons, List.not_mem_nil, or_false] at ha' hb'
                rcases ha' with rfl|rfl|rfl|rfl|rfl <;> rcases hb' with rfl|rfl|rfl|rfl|rfl <;> first | rfl | exact absurd he (by decide)))
            (fun y hy => by
              obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hy
              exact decide_eq_true_eq.mp (List.mem_filter.mp hk).2)
          simpa using hm
        have hle2 : S.length ≤ (([1, 2, 3, 4, 5] : List Nat).filter (fun k => decide ((1 <<< k) ∈ S))).length := by
          have hm := list_len_le_of_nodup_subset'
            (S.map (fun y => if y = 2 then 1 else if y = 4 then 2 else if y = 8 then 3 else 4))
            (([1, 2, 3, 4, 5] : List Nat).filter (fun k => decide ((1 <<< k) ∈ S)))
            (map_nodup_of_inj (hN0_nd.filter _) (fun a ha b hb he => by
              have ha' := decide_eq_true_eq.mp (List.mem_filter.mp ha).2
              have hb' := decide_eq_true_eq.mp (List.mem_filter.mp hb).2
              simp only [List.mem_cons, List.not_mem_nil, or_false] at ha' hb'
              rcases ha' with rfl|rfl|rfl|rfl <;> rcases hb' with rfl|rfl|rfl|rfl <;> first | rfl | exact absurd he (by decide)))
            (fun k hk => by
              obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hk
              have hy' := decide_eq_true_eq.mp (List.mem_filter.mp hy).2
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hy'
              rcases hy' with rfl|rfl|rfl|rfl <;> exact List.mem_filter.mpr ⟨by simp, by simpa using hy⟩)
          simpa using hm
        omega
      omega
    -- Outside the free bits only bit 6 is set, for every z in I.
    have hfixed : ∀ z ∈ I, ∀ k < 7, k ∉ fb → z.testBit k = (k == 6) := by
      intro z hz k hk7 hkn
      have hzb := hI_b z hz
      by_cases hk6 : k = 6
      · subst k
        exact hzb.2.2.2
      rw [beq_false_of_ne hk6]
      by_cases hk0 : k = 0
      · subst k
        exact hzb.2.2.1
      have hk : k ∈ ([1, 2, 3, 4, 5] : List Nat) := by
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        omega
      have hm : (1 <<< k) ∈ S := by
        by_cases h : (1 <<< k) ∈ S
        · exact h
        · exact absurd (List.mem_filter.mpr ⟨hk, by simp only [decide_eq_false h, Bool.not_false]⟩) hkn
      have hav := hI_miss_S z hz (1 <<< k) hm
      cases ht : z.testBit k
      · rfl
      · have hs : isSub (1 <<< k) z = true := by
          rw [isSub_iff_and]
          apply Nat.eq_of_testBit_eq
          intro j
          rw [Nat.testBit_and, M2ExactRamsey.testBit_one_shiftLeft]
          by_cases hj : j = k
          · subst j
            simp [ht]
          · simp [hj]
        rw [hs] at hav
        cases hav
    exact subcube_sumW7_le fb 1 cap (popCount7 z0 - 1) 4 hfb_nd
      (fun b hb => by
        have := (List.mem_filter.mp hb).1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at this
        rcases this with rfl|rfl|rfl|rfl|rfl <;> omega)
      (by omega)
      (fun k hk => by rw [hfb_len] at hk ⊢; exact hst k hk)
      I hndI
      (fun z hz => by
        have hpc := hI_pc z hz; have hmin := hz0min z hz
        have hzb := hI_b z hz
        have hoff : ((List.range 7).filter (fun k => k ∉ fb && z.testBit k)).length = 1 := by
          have : (List.range 7).filter (fun k => k ∉ fb && z.testBit k) = [6] := by
            have hfe : (List.range 7).filter (fun k => k ∉ fb && z.testBit k) =
                (List.range 7).filter (fun k => k == 6) := List.filter_congr (fun k hk => by
              have hk7 := List.mem_range.mp hk
              by_cases hkn : k ∈ fb
              · have hk6 : k ≠ 6 := by
                  intro e
                  subst k
                  simp [fb] at hkn
                simp [hkn, beq_false_of_ne hk6]
              · simp [hkn, hfixed z hz k hk7 hkn])
            rw [hfe]; decide
          rw [this]; rfl
        exact ⟨by omega, hoff, by omega, by omega⟩)
      (fun u hu v hv k hk7 hkn =>
        (hfixed u hu k hk7 hkn).trans (hfixed v hv k hk7 hkn).symm)
      hI_ac
  -- With one or two singletons the free-bit bound and T' ≤ 50 suffice.
  have hS_cases : S.length = 2 ∨ S.length = 1 ∨ S.length = 0 := by omega
  rcases hS_cases with hs2 | hs1 | hs0
  · have h35 : sumW7 N0 ≤ 35 := by rw [hs2] at hN0_50; exact hN0_50
    have hI15 := hI_free_le 15 (fun k hk => by
      rw [hs2] at hk ⊢
      have : k = 1 ∨ k = 2 ∨ k = 3 := by omega
      rcases this with rfl | rfl | rfl <;> decide)
    omega
  · have h30 : sumW7 N0 ≤ 30 := by rw [hs1] at hN0_50; exact hN0_50
    have hI20 := hI_free_le 20 (fun k hk => by
      rw [hs1] at hk ⊢
      have : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
      rcases this with rfl | rfl | rfl | rfl <;> decide)
    omega
  · have h30 : sumW7 N0 ≤ 30 := by rw [hs0] at hN0_50; exact hN0_50
    by_cases hlow : popCount7 z0 ≤ 3
    · have hI30 := hI_free_le 30 (fun k hk => by
        rw [hs0] at hk ⊢
        have : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
        rcases this with rfl | rfl | rfl | rfl <;> decide)
      have hT35 : sumW7 T' ≤ 35 := by
        have : popCount7 z0 = 2 ∨ popCount7 z0 = 3 := by omega
        rcases this with hp | hp <;> rw [hp] at hT'_av <;> exact Nat.le_trans hT'_av (by decide)
      omega
    -- All elements of I now have rank 4 or 5.
    by_cases hex2 : ∃ x0 ∈ N0, popCount7 x0 = 2
    · obtain ⟨x0, hx0, hx0p⟩ := hex2
      have hx0_in : x0 ∈ ([6, 10, 12, 18, 20, 24] : List Nat) := by
        have hb := hN0_b x0 hx0
        have hc : (List.range' 2 29).all (fun t =>
            decide (t.testBit 0 = false → popCount7 t = 2 → t ∈ ([6, 10, 12, 18, 20, 24] : List Nat))) = true := by decide
        have hr := List.all_eq_true.mp hc x0 (List.mem_range'.mpr ⟨x0 - 2, by omega, by omega⟩)
        exact decide_eq_true_eq.mp hr hb.2.2.1 hx0p
      have hI21 : sumW7 I ≤ 21 := by
        refine sumW7_le_on_pool I (pairPool x0) 21 hndI hI_ac ?_
          (decide_eq_true_eq.mp (List.all_eq_true.mp pairPool_bound x0 hx0_in))
        intro z hz
        have hlo := hI_ge66 z hz
        have hhi := hI_le125 z hz
        have hzm : z % 2 = 0 := by simpa using (hI_b z hz).2.2.1
        have hxN := (List.mem_filter.mp hx0).1
        have hnc := hNI_ac x0 (List.mem_append_left _ hxN) z (List.mem_append_right _ hz) (hdisjNI x0 hxN z hz)
        have hns := (Bool.or_eq_false_iff.mp hnc).1
        have h45 : popCount7 z = 4 ∨ popCount7 z = 5 := by
          have := hz0min z hz
          have := (hI_pc z hz).2
          omega
        exact List.mem_filter.mpr ⟨List.mem_range'.mpr ⟨z - 66, by omega, by omega⟩, by simp [hzm, hns, h45]⟩
      omega
    -- Without singletons or pairs, only the four triples and the top element remain.
    have hN0_12 : sumW7 N0 ≤ 12 := by
      have hpool : ∀ x ∈ N0, x = 30 ∨ x ∈ ([14, 22, 26, 28] : List Nat) := fun x hx => by
        have hb := hN0_b x hx
        have hnot1 : x ∉ ([2, 4, 8, 16] : List Nat) := fun hm => by
          have : x ∈ S := List.mem_filter.mpr ⟨hx, decide_eq_true hm⟩
          have := List.length_pos_of_mem this
          omega
        have hnot2 : popCount7 x ≠ 2 := fun hp2 => hex2 ⟨x, hx, hp2⟩
        have hc : (List.range' 2 29).all (fun t => decide
            (t.testBit 0 = false → t ∉ ([2, 4, 8, 16] : List Nat) → popCount7 t ≠ 2 →
              t = 30 ∨ t ∈ ([14, 22, 26, 28] : List Nat))) = true := by decide
        have hr := List.all_eq_true.mp hc x (List.mem_range'.mpr ⟨x - 2, by omega, by omega⟩)
        exact decide_eq_true_eq.mp hr hb.2.2.1 hnot1 hnot2
      by_cases htop : 30 ∈ N0
      · -- Each triple is below 30, so an antichain containing 30 is a singleton.
        refine Nat.le_trans (sumW7_singleton_le N0 30 hN0_nd ?_) (by decide)
        intro x hx
        rcases hpool x hx with he | hm
        · exact he
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with rfl | rfl | rfl | rfl <;>
            exact absurd (hN0_ac _ hx 30 htop (by decide)) (by decide)
      · exact Nat.le_trans (sumW7_sublist_le' N0 [14, 22, 26, 28] hN0_nd
          (fun x hx => (hpool x hx).resolve_left (fun e => htop (e ▸ hx)))) (by decide)
    have h75 : sumW7 (T' ++ I) ≤ 75 := by
      dsimp only at hti
      unfold t6 at ht6_0
      rw [ht6_0] at hti
      exact hti
    rw [sumW7_append'] at h75
    omega

-- Swap bits 5 and 6 in B_7: fixes 1, 31, and every x <= 31; swaps 63 <-> 95!
private def swap56 (x : Nat) : Nat :=
  let b5 := x.testBit 5
  let b6 := x.testBit 6
  if b5 == b6 then x else x ^^^ 96

private theorem swap56_props : (List.range' 1 126).all (fun x =>
    decide (1 ≤ swap56 x ∧ swap56 x ≤ 126 ∧ swap56 (swap56 x) = x ∧ w7 (swap56 x) = w7 x)) = true := by decide

private theorem swap56_testBit (x k : Nat) :
    (swap56 x).testBit k = (if k = 5 then x.testBit 6 else if k = 6 then x.testBit 5 else x.testBit k) := by
  unfold swap56
  cases h5 : x.testBit 5 <;> cases h6 : x.testBit 6
  · have hbe : (false == false) = true := rfl
    simp only [hbe, ↓reduceIte]
    by_cases e5 : k = 5; subst e5; simp [h5]
    by_cases e6 : k = 6; subst e6; simp [h6]
    simp [e5, e6]
  · have hbe : (false == true) = false := rfl
    simp only [hbe, Bool.false_eq_true, ↓reduceIte, Nat.testBit_xor]
    have h96_5 : Nat.testBit 96 5 = true := rfl
    have h96_6 : Nat.testBit 96 6 = true := rfl
    by_cases e5 : k = 5
    · subst e5; simp [h5, h96_5]
    · by_cases e6 : k = 6
      · subst e6; simp [h6, h96_6]
      · have h96 : (96 : Nat).testBit k = false := by
          have : (96 : Nat) = (1 <<< 5) ||| (1 <<< 6) := rfl
          rw [this, Nat.testBit_or, M2ExactRamsey.testBit_one_shiftLeft, M2ExactRamsey.testBit_one_shiftLeft]
          simp [e5, e6]
        simp [e5, e6, h96]
  · have hbe : (true == false) = false := rfl
    simp only [hbe, Bool.false_eq_true, ↓reduceIte, Nat.testBit_xor]
    have h96_5 : Nat.testBit 96 5 = true := rfl
    have h96_6 : Nat.testBit 96 6 = true := rfl
    by_cases e5 : k = 5
    · subst e5; simp [h5, h96_5]
    · by_cases e6 : k = 6
      · subst e6; simp [h6, h96_6]
      · have h96 : (96 : Nat).testBit k = false := by
          have : (96 : Nat) = (1 <<< 5) ||| (1 <<< 6) := rfl
          rw [this, Nat.testBit_or, M2ExactRamsey.testBit_one_shiftLeft, M2ExactRamsey.testBit_one_shiftLeft]
          simp [e5, e6]
        simp [e5, e6, h96]
  · have hbe : (true == true) = true := rfl
    simp only [hbe, ↓reduceIte]
    by_cases e5 : k = 5; subst e5; simp [h5]
    by_cases e6 : k = 6; subst e6; simp [h6]
    simp [e5, e6]

private theorem swap56_isSub (a b : Nat) :
    isSub (swap56 a) (swap56 b) = isSub a b := by
  have hiff : isSub (swap56 a) (swap56 b) = true ↔ isSub a b = true := by
    rw [isSub_iff_and, isSub_iff_and]
    constructor
    · intro h; apply Nat.eq_of_testBit_eq; intro k
      have hk := congrArg (fun n => n.testBit (if k = 5 then 6 else if k = 6 then 5 else k)) h
      simp only [Nat.testBit_and, swap56_testBit] at hk ⊢
      by_cases e5 : k = 5; subst e5; simpa using hk
      by_cases e6 : k = 6; subst e6; simpa using hk
      simpa [e5, e6] using hk
    · intro h; apply Nat.eq_of_testBit_eq; intro k
      simp only [Nat.testBit_and, swap56_testBit]
      by_cases e5 : k = 5; subst e5; simpa [Nat.testBit_and] using congrArg (fun n => n.testBit 6) h
      by_cases e6 : k = 6; subst e6; simpa [Nat.testBit_and] using congrArg (fun n => n.testBit 5) h
      simpa [e5, e6, Nat.testBit_and] using congrArg (fun n => n.testBit k) h
  cases h1 : isSub (swap56 a) (swap56 b) <;> cases h2 : isSub a b <;> simp_all

theorem ab_1_5_B1_not_in_F_95_le_157 (G N M T I : List Nat)
    (hndN : N.Nodup) (hndM : M.Nodup) (hndT : T.Nodup) (hndI : I.Nodup)
    (hG_fb : isFishburnProp G)
    (hG_b : ∀ u ∈ G, 1 ≤ u ∧ u ≤ 126)
    (hNG : ∀ x ∈ N, x ∈ G) (hTG : ∀ y ∈ T, y ∈ G)
    (h1N : 1 ∈ N) (h95T : 95 ∈ T)
    (hbN : ∀ x ∈ N, 1 ≤ x ∧ x ≤ 126 ∧ isLt x 31 = true)
    (hbM : ∀ m ∈ M, 1 ≤ m ∧ m ≤ 126 ∧ isLt 1 m = true ∧ isLt m 31 = true)
    (hbT : ∀ y ∈ T, 1 ≤ y ∧ y ≤ 126 ∧ isSub 1 y = true ∧ isLt y 31 = false)
    (hbI : ∀ z ∈ I, 1 ≤ z ∧ z ≤ 126 ∧ isSub 1 z = false ∧ isLt z 31 = false)
    (hN_ac : isAntichainProp N) (hT_ac : isAntichainProp T)
    (hfbM : isFishburnProp M) (hNI_ac : isAntichainProp (N ++ I))
    (hTI_ac : isAntichainProp (T ++ I))
    (hdisjNI : ∀ x ∈ N, ∀ z ∈ I, x ≠ z)
    (hdisjTI : ∀ y ∈ T, ∀ z ∈ I, y ≠ z) :
    sumW7 N + sumW7 M + sumW7 T + sumW7 I ≤ 157 := by
  have hp : ∀ x, 1 ≤ x → x ≤ 126 → 1 ≤ swap56 x ∧ swap56 x ≤ 126 ∧ swap56 (swap56 x) = x ∧ w7 (swap56 x) = w7 x :=
    fun x h1 h2 => decide_eq_true_eq.mp (List.all_eq_true.mp swap56_props x (List.mem_range'.mpr ⟨x - 1, by omega, by omega⟩))
  have hs : ∀ a b, 1 ≤ a → a ≤ 126 → 1 ≤ b → b ≤ 126 → isSub (swap56 a) (swap56 b) = isSub a b :=
    fun a b _ _ _ _ => swap56_isSub a b
  have hinj : ∀ a b, 1 ≤ a → a ≤ 126 → 1 ≤ b → b ≤ 126 → swap56 a = swap56 b → a = b := fun a b ha1 ha2 hb1 hb2 he => by
    rw [← (hp a ha1 ha2).2.2.1, ← (hp b hb1 hb2).2.2.1, he]
  have hlt_eq : ∀ a b, 1 ≤ a → a ≤ 126 → 1 ≤ b → b ≤ 126 → isLt (swap56 a) (swap56 b) = isLt a b := fun a b ha1 ha2 hb1 hb2 => by
    simp only [isLt, hs a b ha1 ha2 hb1 hb2]
    cases h1 : (swap56 a == swap56 b) <;> cases h2 : (a == b)
    · simp [bne, h1, h2]
    · exfalso; rw [beq_iff_eq.mp h2] at h1; simp only [beq_self_eq_true, Bool.true_eq_false] at h1
    · exfalso; have e := hinj a b ha1 ha2 hb1 hb2 (beq_iff_eq.mp h1); rw [e] at h2; simp only [beq_self_eq_true, Bool.true_eq_false] at h2
    · simp [bne, h1, h2]
  have hcomp_eq : ∀ a b, 1 ≤ a → a ≤ 126 → 1 ≤ b → b ≤ 126 → isComp (swap56 a) (swap56 b) = isComp a b := fun a b ha1 ha2 hb1 hb2 => by
    simp only [isComp, hs a b ha1 ha2 hb1 hb2, hs b a hb1 hb2 ha1 ha2]
  have hsum_map : ∀ xs : List Nat, (∀ x ∈ xs, 1 ≤ x ∧ x ≤ 126) → sumW7 (xs.map swap56) = sumW7 xs := fun xs hx => by
    induction xs with
    | nil => simp [sumW7]
    | cons a rs ih =>
      have ha := hx a List.mem_cons_self
      simp only [List.map_cons, sumW7, (hp a ha.1 ha.2).2.2.2]
      have := ih (fun z hz => hx z (List.mem_cons_of_mem a hz)); omega
  have hac_map : ∀ xs : List Nat, (∀ x ∈ xs, 1 ≤ x ∧ x ≤ 126) → isAntichainProp xs → isAntichainProp (xs.map swap56) :=
    fun xs hx hac a' ha' b' hb' hne => by
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ha'
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hb'
      rw [hcomp_eq a b (hx a ha).1 (hx a ha).2 (hx b hb).1 (hx b hb).2]
      exact hac a ha b hb (fun e => hne (by rw [e]))
  have hfb_map : ∀ xs : List Nat, (∀ x ∈ xs, 1 ≤ x ∧ x ≤ 126) → isFishburnProp xs → isFishburnProp (xs.map swap56) :=
    fun xs hx hfb a' ha' b' hb' => by
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ha'
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hb'
      rcases hfb a ha b hb with h1 | h2
      · left; intro y' hy' hlt; obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hy'
        rw [hlt_eq a y (hx a ha).1 (hx a ha).2 (hx y hy).1 (hx y hy).2] at hlt
        rw [hlt_eq b y (hx b hb).1 (hx b hb).2 (hx y hy).1 (hx y hy).2]; exact h1 y hy hlt
      · right; intro y' hy' hlt; obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hy'
        rw [hlt_eq b y (hx b hb).1 (hx b hb).2 (hx y hy).1 (hx y hy).2] at hlt
        rw [hlt_eq a y (hx a ha).1 (hx a ha).2 (hx y hy).1 (hx y hy).2]; exact h2 y hy hlt
  have hres := ab_1_5_B1_not_in_F_63_le_157 (G.map swap56) (N.map swap56) (M.map swap56) (T.map swap56) (I.map swap56)
    (map_nodup_of_inj hndN (fun a ha b hb he => hinj a b (hbN a ha).1 (hbN a ha).2.1 (hbN b hb).1 (hbN b hb).2.1 he))
    (map_nodup_of_inj hndM (fun a ha b hb he => hinj a b (hbM a ha).1 (hbM a ha).2.1 (hbM b hb).1 (hbM b hb).2.1 he))
    (map_nodup_of_inj hndT (fun a ha b hb he => hinj a b (hbT a ha).1 (hbT a ha).2.1 (hbT b hb).1 (hbT b hb).2.1 he))
    (map_nodup_of_inj hndI (fun a ha b hb he => hinj a b (hbI a ha).1 (hbI a ha).2.1 (hbI b hb).1 (hbI b hb).2.1 he))
    (hfb_map G hG_b hG_fb)
    (fun x' hx' => by obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hx'; exact List.mem_map_of_mem (hNG x hx))
    (fun y' hy' => by obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hy'; exact List.mem_map_of_mem (hTG y hy))
    (by have : swap56 1 = 1 := rfl; rw [← this]; exact List.mem_map_of_mem h1N)
    (by have : swap56 95 = 63 := rfl; rw [← this]; exact List.mem_map_of_mem h95T)
    (fun x' hx' => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hx'; have xb := hbN x hx; have xp := hp x xb.1 xb.2.1
      exact ⟨xp.1, xp.2.1, by rw [show (31:Nat) = swap56 31 from rfl, hlt_eq x 31 xb.1 xb.2.1 (by omega) (by omega)]; exact xb.2.2⟩)
    (fun m' hm' => by
      obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hm'; have mb := hbM m hm; have mp := hp m mb.1 mb.2.1
      exact ⟨mp.1, mp.2.1,
        by rw [show (1:Nat) = swap56 1 from rfl, hlt_eq 1 m (by omega) (by omega) mb.1 mb.2.1]; exact mb.2.2.1,
        by rw [show (31:Nat) = swap56 31 from rfl, hlt_eq m 31 mb.1 mb.2.1 (by omega) (by omega)]; exact mb.2.2.2⟩)
    (fun y' hy' => by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hy'; have yb := hbT y hy; have yp := hp y yb.1 yb.2.1
      exact ⟨yp.1, yp.2.1,
        by rw [show (1:Nat) = swap56 1 from rfl, hs 1 y (by omega) (by omega) yb.1 yb.2.1]; exact yb.2.2.1,
        by rw [show (31:Nat) = swap56 31 from rfl, hlt_eq y 31 yb.1 yb.2.1 (by omega) (by omega)]; exact yb.2.2.2⟩)
    (fun z' hz' => by
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hz'; have zb := hbI z hz; have zp := hp z zb.1 zb.2.1
      exact ⟨zp.1, zp.2.1,
        by rw [show (1:Nat) = swap56 1 from rfl, hs 1 z (by omega) (by omega) zb.1 zb.2.1]; exact zb.2.2.1,
        by rw [show (31:Nat) = swap56 31 from rfl, hlt_eq z 31 zb.1 zb.2.1 (by omega) (by omega)]; exact zb.2.2.2⟩)
    (hac_map N (fun x hx => ⟨(hbN x hx).1, (hbN x hx).2.1⟩) hN_ac)
    (hac_map T (fun y hy => ⟨(hbT y hy).1, (hbT y hy).2.1⟩) hT_ac)
    (hfb_map M (fun m hm => ⟨(hbM m hm).1, (hbM m hm).2.1⟩) hfbM)
    (by rw [← List.map_append]; exact hac_map (N ++ I) (fun u hu => by rcases List.mem_append.mp hu with h|h; exact ⟨(hbN u h).1, (hbN u h).2.1⟩; exact ⟨(hbI u h).1, (hbI u h).2.1⟩) hNI_ac)
    (by rw [← List.map_append]; exact hac_map (T ++ I) (fun u hu => by rcases List.mem_append.mp hu with h|h; exact ⟨(hbT u h).1, (hbT u h).2.1⟩; exact ⟨(hbI u h).1, (hbI u h).2.1⟩) hTI_ac)
    (fun x' hx' z' hz' he => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hx'; obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hz'
      exact hdisjNI x hx z hz (hinj x z (hbN x hx).1 (hbN x hx).2.1 (hbI z hz).1 (hbI z hz).2.1 he))
    (fun y' hy' z' hz' he => by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hy'; obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hz'
      exact hdisjTI y hy z hz (hinj y z (hbT y hy).1 (hbT y hy).2.1 (hbI z hz).1 (hbI z hz).2.1 he))
  rwa [hsum_map N (fun x hx => ⟨(hbN x hx).1, (hbN x hx).2.1⟩),
       hsum_map M (fun m hm => ⟨(hbM m hm).1, (hbM m hm).2.1⟩),
       hsum_map T (fun y hy => ⟨(hbT y hy).1, (hbT y hy).2.1⟩),
       hsum_map I (fun z hz => ⟨(hbI z hz).1, (hbI z hz).2.1⟩)] at hres

end R4Exact
