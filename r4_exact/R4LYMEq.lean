/-
  R4LYMEq.lean - Standalone zero-Mathlib Lean 4.37.1 proof of LYM equality in B_7:
  If an antichain A in B_7 (1..126) does NOT contain any complete level L_k (k in 1..6),
  then sumW7 A <= 104 (strictly below 105).
  Uses exact shadow double-counting + Hamming bit-swap connectivity on L_k <-> L_{k+1}.
  Zero 126x126 `decide`, zero Mathlib, zero `sorry`, zero `native_decide`, standard axioms only.
  Author: Jarett Dunn (@staccoverflow).
-/
import R4Core
import R4H2

namespace R4Exact

private def w7e (k : Nat) : Nat :=
  match k with | 1 => 15 | 2 => 5 | 3 => 3 | 4 => 3 | 5 => 5 | 6 => 15 | _ => 0

private theorem pc_eq_len (z : Nat) (hz : z < 128) :
    popCount7 z = ((List.range 7).filter (fun i => z.testBit i)).length := by
  have hc : (List.range 128).all (fun t => popCount7 t == ((List.range 7).filter (fun b => t.testBit b)).length) = true := by decide
  exact beq_iff_eq.mp (List.all_eq_true.mp hc z (List.mem_range.mpr hz))

private theorem len_le_of_nodup_sub (xs ys : List Nat) (hnd : xs.Nodup) (hs : ∀ z ∈ xs, z ∈ ys) :
    xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons a rs ih =>
    have ⟨hnot, hrn⟩ := List.nodup_cons.mp hnd
    have ha := hs a List.mem_cons_self
    have hr := ih (ys.erase a) hrn (fun z hz => (List.mem_erase_of_ne (fun (e : z = a) => hnot (e ▸ hz))).mpr (hs z (List.mem_cons_of_mem a hz)))
    have he := List.length_erase_of_mem ha; have hp := List.length_pos_of_mem ha
    simp only [List.length_cons]; omega

private theorem pc_bounds_b7 {x : Nat} (h1 : 1 ≤ x) (h2 : x ≤ 126) :
    1 ≤ popCount7 x ∧ popCount7 x ≤ 6 := by
  have hc : (List.range' 1 126).all (fun t => decide (1 ≤ popCount7 t ∧ popCount7 t ≤ 6)) = true := by decide
  exact decide_eq_true_eq.mp (List.all_eq_true.mp hc x (List.mem_range'.mpr ⟨x - 1, by omega, by omega⟩))

private theorem pc_lt_of_sub_ne {p q : Nat} (hp : p < 128) (hq : q < 128)
    (hsub : isSub p q = true) (hne : p ≠ q) : popCount7 p < popCount7 q := by
  have hsub_f : ∀ i ∈ (List.range 7).filter (fun i => p.testBit i), i ∈ (List.range 7).filter (fun i => q.testBit i) := fun i hi => by
    have ⟨hri, hpi⟩ := List.mem_filter.mp hi
    have := congrArg (fun w => w.testBit i) ((isSub_iff_and p q).mp hsub)
    rw [Nat.testBit_and, hpi, Bool.true_and] at this; exact List.mem_filter.mpr ⟨hri, this⟩
  have hdiff : ∃ i < 7, p.testBit i = false ∧ q.testBit i = true := by
    cases h : (List.range 7).any (fun i => !p.testBit i && q.testBit i)
    · exfalso; apply hne; apply Nat.eq_of_testBit_eq; intro i
      by_cases hi : i < 7
      · have hf := List.any_eq_false.mp h i (List.mem_range.mpr hi)
        have hs := congrArg (fun w => w.testBit i) ((isSub_iff_and p q).mp hsub)
        rw [Nat.testBit_and] at hs
        cases hp' : p.testBit i <;> cases hq' : q.testBit i <;> simp_all
      · have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 7 ≤ i)
        rw [Nat.testBit_lt_two_pow (by omega : p < 2^i), Nat.testBit_lt_two_pow (by omega : q < 2^i)]
    · obtain ⟨i, hi, hit⟩ := List.any_eq_true.mp h
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hit
      exact ⟨i, List.mem_range.mp hi, hit.1, hit.2⟩
  obtain ⟨i0, hi0, hp0, hq0⟩ := hdiff
  have hi0m : i0 ∈ (List.range 7).filter (fun i => q.testBit i) := List.mem_filter.mpr ⟨List.mem_range.mpr hi0, hq0⟩
  have hle := len_le_of_nodup_sub _ _ ((List.nodup_range (n := 7)).filter _) (fun i hi =>
    (List.mem_erase_of_ne (fun (e : i = i0) => by subst e; rw [(List.mem_filter.mp hi).2] at hp0; cases hp0)).mpr (hsub_f i hi))
  have he := List.length_erase_of_mem hi0m; have hpos := List.length_pos_of_mem hi0m
  rw [pc_eq_len p hp, pc_eq_len q hq]; omega

private theorem pc_le_of_sub {p q : Nat} (hp : p < 128) (hq : q < 128) (hsub : isSub p q = true) :
    popCount7 p ≤ popCount7 q := by
  by_cases he : p = q; subst he; exact Nat.le_refl _; exact Nat.le_of_lt (pc_lt_of_sub_ne hp hq hsub he)

private theorem up_covers_count {s k : Nat} (hs1 : 1 ≤ s) (hs2 : s ≤ 126) (hk : popCount7 s = k) (hk5 : k ≤ 5) :
    ((List.range' 1 126).filter (fun u => (popCount7 u == k + 1) && isSub s u)).length = 7 - k := by
  let zeros := (List.range 7).filter (fun j => !s.testBit j)
  let upList := zeros.map (fun j => s ||| (1 <<< j))
  have hz_len : zeros.length = 7 - k := by
    have hsplit : ∀ (xs : List Nat) (p : Nat → Bool), (xs.filter p).length + (xs.filter (fun j => !p j)).length = xs.length := by
      intro xs p; induction xs with
      | nil => simp
      | cons a rs ih => cases hp : p a <;> simp [hp] <;> omega
    have h1 := hsplit (List.range 7) (fun j => s.testBit j)
    have h2 := pc_eq_len s (by omega)
    rw [List.length_range] at h1; change ((List.range 7).filter (fun j => s.testBit j)).length + zeros.length = 7 at h1; omega
  have hup_nd : upList.Nodup := by
    have haux : ∀ (xs : List Nat), xs.Nodup → (∀ j ∈ xs, j < 7 ∧ s.testBit j = false) → (xs.map (fun j => s ||| (1 <<< j))).Nodup := by
      intro xs; induction xs with
      | nil => intro _ _; simp
      | cons j rs ih =>
        intro hnd hxs; have ⟨hnot, hrn⟩ := List.nodup_cons.mp hnd
        have ⟨hj7, hsj⟩ := hxs j List.mem_cons_self
        simp only [List.map_cons, List.nodup_cons]
        refine ⟨fun hm => ?_, ih hrn (fun i hi => hxs i (List.mem_cons_of_mem j hi))⟩
        obtain ⟨i, hi, he⟩ := List.mem_map.mp hm
        have hji : j ≠ i := fun e => hnot (e ▸ hi)
        have := congrArg (fun w => w.testBit j) he
        rw [Nat.testBit_or, Nat.testBit_or, M2ExactRamsey.testBit_one_shiftLeft, M2ExactRamsey.testBit_one_shiftLeft, hsj] at this
        simp [hji] at this
    exact haux zeros ((List.nodup_range (n := 7)).filter _) (fun j hj => by
      have ⟨hjr, hjt⟩ := List.mem_filter.mp hj
      exact ⟨List.mem_range.mp hjr, by simpa using hjt⟩)
  have hbit_or_pc : ∀ j < 7, s.testBit j = false → popCount7 (s ||| (1 <<< j)) = k + 1 := fun j hj hsj => by
    have hlt : s ||| (1 <<< j) < 128 := by
      have h1 : 1 <<< j < 128 := by rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.pow_lt_pow_right (by decide : 1 < 2) hj
      exact Nat.or_lt_two_pow (by omega : s < 2^7) h1
    rw [pc_eq_len (s ||| (1 <<< j)) hlt]
    have hsub1 : ∀ i ∈ (List.range 7).filter (fun i => s.testBit i), i ∈ ((List.range 7).filter (fun i => (s ||| (1 <<< j)).testBit i)).erase j := fun i hi => by
      have ⟨hir, his⟩ := List.mem_filter.mp hi
      exact (List.mem_erase_of_ne (fun (e : i = j) => by subst e; rw [his] at hsj; cases hsj)).mpr
        (List.mem_filter.mpr ⟨hir, by simp [Nat.testBit_or, his]⟩)
    have hsub2 : ∀ i ∈ ((List.range 7).filter (fun i => (s ||| (1 <<< j)).testBit i)).erase j, i ∈ (List.range 7).filter (fun i => s.testBit i) := fun i hi => by
      have hne := (List.Nodup.mem_erase_iff ((List.nodup_range (n := 7)).filter _)).mp hi |>.1
      have ⟨hir, hit⟩ := List.mem_filter.mp (List.mem_of_mem_erase hi)
      refine List.mem_filter.mpr ⟨hir, ?_⟩
      simp only [Nat.testBit_or, M2ExactRamsey.testBit_one_shiftLeft] at hit
      have hf : (i == j) = false := beq_false_of_ne hne
      simpa [hf] using hit
    have hjm : j ∈ (List.range 7).filter (fun i => (s ||| (1 <<< j)).testBit i) :=
      List.mem_filter.mpr ⟨List.mem_range.mpr hj, by simp [Nat.testBit_or]⟩
    have hl1 := len_le_of_nodup_sub _ _ ((List.nodup_range (n := 7)).filter _) hsub1
    have hl2 := len_le_of_nodup_sub _ _ (((List.nodup_range (n := 7)).filter _).erase _) hsub2
    have he := List.length_erase_of_mem hjm; have hp := List.length_pos_of_mem hjm
    have hsk := pc_eq_len s (by omega); omega
  have h1 : ∀ u ∈ upList, u ∈ (List.range' 1 126).filter (fun u => (popCount7 u == k + 1) && isSub s u) := fun u hu => by
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hu
    have ⟨hjr, hjt⟩ := List.mem_filter.mp hj
    have hj7 := List.mem_range.mp hjr; have hsj : s.testBit j = false := by simpa using hjt
    have hpc := hbit_or_pc j hj7 hsj
    have hlt128 : s ||| (1 <<< j) < 128 := by
      have h1 : 1 <<< j < 128 := by rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.pow_lt_pow_right (by decide : 1 < 2) hj7
      exact Nat.or_lt_two_pow (by omega : s < 2^7) h1
    have hne127 : s ||| (1 <<< j) ≠ 127 := fun e => by
      have h127 : popCount7 127 = 7 := by decide
      rw [e, h127] at hpc; omega
    have hge1 : 1 ≤ s ||| (1 <<< j) := by
      have hsub_or : isSub s (s ||| (1 <<< j)) = true := by
        rw [isSub_iff_and]; apply Nat.eq_of_testBit_eq; intro b; rw [Nat.testBit_and, Nat.testBit_or]; cases s.testBit b <;> simp
      have := (isSub_iff_and _ _).mp hsub_or; have := Nat.and_le_right (n := s) (m := s ||| (1 <<< j)); omega
    exact List.mem_filter.mpr ⟨List.mem_range'.mpr ⟨(s ||| (1 <<< j)) - 1, by omega, by omega⟩, by
      simp only [Bool.and_eq_true, beq_iff_eq]; refine ⟨hpc, ?_⟩
      rw [isSub_iff_and]; apply Nat.eq_of_testBit_eq; intro b; rw [Nat.testBit_and, Nat.testBit_or]; cases s.testBit b <;> simp⟩
  have h2 : ∀ u ∈ (List.range' 1 126).filter (fun u => (popCount7 u == k + 1) && isSub s u), u ∈ upList := fun u hu => by
    have ⟨hur, hcond⟩ := List.mem_filter.mp hu
    have ⟨hupc, hsu⟩ := Bool.and_eq_true _ _ |>.mp hcond
    have hupc' := eq_of_beq hupc
    have ⟨hu1, hu2⟩ := List.mem_range'.mp hur
    have hdiff : ∃ j < 7, s.testBit j = false ∧ u.testBit j = true := by
      cases h : (List.range 7).any (fun j => !s.testBit j && u.testBit j)
      · exfalso
        have hsu_eq : s = u := Nat.eq_of_testBit_eq (fun b => by
          by_cases hb : b < 7
          · have hf := List.any_eq_false.mp h b (List.mem_range.mpr hb)
            have hs' := congrArg (fun w => w.testBit b) ((isSub_iff_and s u).mp hsu)
            rw [Nat.testBit_and] at hs'
            cases hsb : s.testBit b <;> cases hub : u.testBit b <;> simp_all
          · have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 7 ≤ b)
            rw [Nat.testBit_lt_two_pow (by omega : s < 2^b), Nat.testBit_lt_two_pow (by omega : u < 2^b)])
        rw [hsu_eq] at hk; omega
      · obtain ⟨j, hj, hjt⟩ := List.any_eq_true.mp h
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hjt
        exact ⟨j, List.mem_range.mp hj, hjt.1, hjt.2⟩
    obtain ⟨j, hj7, hsj, huj⟩ := hdiff
    have heq_u : s ||| (1 <<< j) = u := by
      have hsub_o : isSub (s ||| (1 <<< j)) u = true := by
        rw [isSub_iff_and]; apply Nat.eq_of_testBit_eq; intro b
        rw [Nat.testBit_and, Nat.testBit_or, M2ExactRamsey.testBit_one_shiftLeft]
        by_cases hbj : b = j; subst hbj; simp [huj]
        have := congrArg (fun w => w.testBit b) ((isSub_iff_and s u).mp hsu)
        rw [Nat.testBit_and] at this; simpa [hbj] using this
      by_cases he : s ||| (1 <<< j) = u; exact he
      exfalso
      have hlt := pc_lt_of_sub_ne (by
        have h1 : 1 <<< j < 128 := by rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.pow_lt_pow_right (by decide : 1 < 2) hj7
        exact Nat.or_lt_two_pow (by omega : s < 2^7) h1) (by omega) hsub_o he
      rw [hbit_or_pc j hj7 hsj, hupc'] at hlt; omega
    exact List.mem_map.mpr ⟨j, List.mem_filter.mpr ⟨List.mem_range.mpr hj7, by simp [hsj]⟩, heq_u⟩
  have hl1 := len_le_of_nodup_sub _ _ hup_nd h1
  have hl2 := len_le_of_nodup_sub _ _ ((List.nodup_range' (s := 1) (n := 126)).filter _) h2
  rw [List.length_map, hz_len] at hl1 hl2; omega

private theorem down_covers_count {u k : Nat} (hu1 : 1 ≤ u) (hu2 : u ≤ 126) (hk : popCount7 u = k + 1) (hk1 : 1 ≤ k) :
    ((List.range' 1 126).filter (fun s => (popCount7 s == k) && isSub s u)).length = k + 1 := by
  let ones := (List.range 7).filter (fun i => u.testBit i)
  let dnList := ones.map (fun i => u ^^^ (1 <<< i))
  have ho_len : ones.length = k + 1 := by
    have := pc_eq_len u (by omega); change popCount7 u = ones.length at this; omega
  have hdn_nd : dnList.Nodup := by
    have haux : ∀ (xs : List Nat), xs.Nodup → (∀ i ∈ xs, i < 7 ∧ u.testBit i = true) → (xs.map (fun i => u ^^^ (1 <<< i))).Nodup := by
      intro xs; induction xs with
      | nil => intro _ _; simp
      | cons i rs ih =>
        intro hnd hxs; have ⟨hnot, hrn⟩ := List.nodup_cons.mp hnd
        have ⟨hi7, hui⟩ := hxs i List.mem_cons_self
        simp only [List.map_cons, List.nodup_cons]
        refine ⟨fun hm => ?_, ih hrn (fun j hj => hxs j (List.mem_cons_of_mem i hj))⟩
        obtain ⟨j, hj, he⟩ := List.mem_map.mp hm
        have hij : i ≠ j := fun e => hnot (e ▸ hj)
        have := congrArg (fun w => w.testBit i) he
        rw [Nat.testBit_xor, Nat.testBit_xor, M2ExactRamsey.testBit_one_shiftLeft, M2ExactRamsey.testBit_one_shiftLeft, hui] at this
        simp [hij] at this
    exact haux ones ((List.nodup_range (n := 7)).filter _) (fun i hi => by
      have ⟨hir, hit⟩ := List.mem_filter.mp hi; exact ⟨List.mem_range.mp hir, hit⟩)
  have hbit_xor_pc : ∀ i < 7, u.testBit i = true → popCount7 (u ^^^ (1 <<< i)) = k := fun i hi hui => by
    have hlt : u ^^^ (1 <<< i) < 128 := by
      have h1 : 1 <<< i < 128 := by rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.pow_lt_pow_right (by decide : 1 < 2) hi
      exact Nat.xor_lt_two_pow (by omega : u < 2^7) h1
    rw [pc_eq_len (u ^^^ (1 <<< i)) hlt]
    have hsub1 : ∀ j ∈ (List.range 7).filter (fun j => (u ^^^ (1 <<< i)).testBit j), j ∈ ((List.range 7).filter (fun j => u.testBit j)).erase i := fun j hj => by
      have ⟨hjr, hjt⟩ := List.mem_filter.mp hj
      simp only [Nat.testBit_xor, M2ExactRamsey.testBit_one_shiftLeft] at hjt
      by_cases hji : j = i; subst hji; simp [hui] at hjt
      have hne_b : (j == i) = false := beq_false_of_ne hji
      rw [hne_b, Bool.xor_false] at hjt
      exact (List.mem_erase_of_ne hji).mpr (List.mem_filter.mpr ⟨hjr, hjt⟩)
    have hsub2 : ∀ j ∈ ((List.range 7).filter (fun j => u.testBit j)).erase i, j ∈ (List.range 7).filter (fun j => (u ^^^ (1 <<< i)).testBit j) := fun j hj => by
      have hne := (List.Nodup.mem_erase_iff ((List.nodup_range (n := 7)).filter _)).mp hj |>.1
      have ⟨hjr, hjt⟩ := List.mem_filter.mp (List.mem_of_mem_erase hj)
      have hne_b : (j == i) = false := beq_false_of_ne hne
      exact List.mem_filter.mpr ⟨hjr, by rw [Nat.testBit_xor, M2ExactRamsey.testBit_one_shiftLeft, hne_b, Bool.xor_false]; exact hjt⟩
    have him : i ∈ (List.range 7).filter (fun j => u.testBit j) := List.mem_filter.mpr ⟨List.mem_range.mpr hi, hui⟩
    have hl1 := len_le_of_nodup_sub _ _ ((List.nodup_range (n := 7)).filter _) hsub1
    have hl2 := len_le_of_nodup_sub _ _ (((List.nodup_range (n := 7)).filter _).erase _) hsub2
    have he := List.length_erase_of_mem him; have hp := List.length_pos_of_mem him
    have huk := pc_eq_len u (by omega); omega
  have h1 : ∀ s ∈ dnList, s ∈ (List.range' 1 126).filter (fun s => (popCount7 s == k) && isSub s u) := fun s hs => by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hs
    have ⟨hir, hui⟩ := List.mem_filter.mp hi
    have hi7 := List.mem_range.mp hir
    have hpc := hbit_xor_pc i hi7 hui
    have hne0 : u ^^^ (1 <<< i) ≠ 0 := fun e => by
      have h0 : popCount7 0 = 0 := by decide
      rw [e, h0] at hpc; omega
    have hlt128 : u ^^^ (1 <<< i) < 128 := by
      have h1 : 1 <<< i < 128 := by rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.pow_lt_pow_right (by decide : 1 < 2) hi7
      exact Nat.xor_lt_two_pow (by omega : u < 2^7) h1
    have hsub_xu : isSub (u ^^^ (1 <<< i)) u = true := by
      rw [isSub_iff_and]; apply Nat.eq_of_testBit_eq; intro b
      rw [Nat.testBit_and, Nat.testBit_xor, M2ExactRamsey.testBit_one_shiftLeft]
      by_cases hbi : b = i; subst hbi; simp [hui]
      have hne_b : (b == i) = false := beq_false_of_ne hbi
      rw [hne_b, Bool.xor_false, Bool.and_self]
    have hle_u : u ^^^ (1 <<< i) ≤ u := by have := (isSub_iff_and _ _).mp hsub_xu; have := Nat.and_le_right (n := u ^^^ (1 <<< i)) (m := u); omega
    exact List.mem_filter.mpr ⟨List.mem_range'.mpr ⟨(u ^^^ (1 <<< i)) - 1, by omega, by omega⟩, by
      simp only [Bool.and_eq_true, beq_iff_eq]; exact ⟨hpc, hsub_xu⟩⟩
  have h2 : ∀ s ∈ (List.range' 1 126).filter (fun s => (popCount7 s == k) && isSub s u), s ∈ dnList := fun s hs => by
    have ⟨hsr, hcond⟩ := List.mem_filter.mp hs
    have ⟨hspc, hsu⟩ := Bool.and_eq_true _ _ |>.mp hcond
    have hspc' := eq_of_beq hspc
    have ⟨hs1, hs2⟩ := List.mem_range'.mp hsr
    have hdiff : ∃ i < 7, s.testBit i = false ∧ u.testBit i = true := by
      cases h : (List.range 7).any (fun i => !s.testBit i && u.testBit i)
      · exfalso
        have hsu_eq : s = u := Nat.eq_of_testBit_eq (fun b => by
          by_cases hb : b < 7
          · have hf := List.any_eq_false.mp h b (List.mem_range.mpr hb)
            have hs' := congrArg (fun w => w.testBit b) ((isSub_iff_and s u).mp hsu)
            rw [Nat.testBit_and] at hs'
            cases hsb : s.testBit b <;> cases hub : u.testBit b <;> simp_all
          · have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 7 ≤ b)
            rw [Nat.testBit_lt_two_pow (by omega : s < 2^b), Nat.testBit_lt_two_pow (by omega : u < 2^b)])
        rw [hsu_eq] at hspc'; omega
      · obtain ⟨i, hi, hit⟩ := List.any_eq_true.mp h
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hit
        exact ⟨i, List.mem_range.mp hi, hit.1, hit.2⟩
    obtain ⟨i, hi7, hsi, hui⟩ := hdiff
    have heq_s : u ^^^ (1 <<< i) = s := by
      have hsub_s : isSub s (u ^^^ (1 <<< i)) = true := by
        rw [isSub_iff_and]; apply Nat.eq_of_testBit_eq; intro b
        rw [Nat.testBit_and, Nat.testBit_xor, M2ExactRamsey.testBit_one_shiftLeft]
        by_cases hbi : b = i; subst hbi; simp [hsi]
        have := congrArg (fun w => w.testBit b) ((isSub_iff_and s u).mp hsu)
        rw [Nat.testBit_and] at this
        have hne_b : (b == i) = false := beq_false_of_ne hbi
        rw [hne_b, Bool.xor_false]; exact this
      by_cases he : s = u ^^^ (1 <<< i); exact he.symm
      exfalso
      have hlt := pc_lt_of_sub_ne (by omega) (by
        have h1 : 1 <<< i < 128 := by rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.pow_lt_pow_right (by decide : 1 < 2) hi7
        exact Nat.xor_lt_two_pow (by omega : u < 2^7) h1) hsub_s he
      rw [hspc', hbit_xor_pc i hi7 hui] at hlt; omega
    exact List.mem_map.mpr ⟨i, List.mem_filter.mpr ⟨List.mem_range.mpr hi7, hui⟩, heq_s⟩
  have hl1 := len_le_of_nodup_sub _ _ hdn_nd h1
  have hl2 := len_le_of_nodup_sub _ _ ((List.nodup_range' (s := 1) (n := 126)).filter _) h2
  rw [List.length_map, ho_len] at hl1 hl2; omega

theorem lym_lt_105_of_no_complete_level (A : List Nat) (hnd : A.Nodup)
    (hsub : ∀ x ∈ A, 1 ≤ x ∧ x ≤ 126) (hac : isAntichainProp A)
    (hno : ∀ k, 1 ≤ k ∧ k ≤ 6 → ∃ x, 1 ≤ x ∧ x ≤ 126 ∧ popCount7 x = k ∧ x ∉ A) :
    sumW7 A ≤ 104 := by
  have hle105 := lym_antichain7 A hnd hsub hac
  by_cases h105 : sumW7 A = 105
  · exfalso
    have hA_ne : A ≠ [] := fun he => by rw [he] at h105; exact absurd h105 (by decide)
    have hex_min : ∃ k, 1 ≤ k ∧ k ≤ 6 ∧ (∃ x ∈ A, popCount7 x = k) ∧ (∀ x ∈ A, k ≤ popCount7 x) := by
      have haux : ∀ xs : List Nat, xs ≠ [] → (∀ x ∈ xs, 1 ≤ popCount7 x ∧ popCount7 x ≤ 6) →
          ∃ k, 1 ≤ k ∧ k ≤ 6 ∧ (∃ x ∈ xs, popCount7 x = k) ∧ (∀ x ∈ xs, k ≤ popCount7 x) := by
        intro xs; induction xs with
        | nil => intro h; exact absurd rfl h
        | cons x rs ih =>
          intro _ hb; have hxb := hb x List.mem_cons_self
          cases rs with
          | nil => exact ⟨popCount7 x, hxb.1, hxb.2, ⟨x, List.mem_cons_self, rfl⟩, fun y hy => by simp at hy; subst hy; omega⟩
          | cons y ys =>
            obtain ⟨k, hk1, hk2, ⟨z, hz, hzk⟩, hmin⟩ := ih (by simp) (fun w hw => hb w (List.mem_cons_of_mem x hw))
            by_cases hle : popCount7 x ≤ k
            · exact ⟨popCount7 x, hxb.1, hxb.2, ⟨x, List.mem_cons_self, rfl⟩, fun w hw => by
                rcases List.mem_cons.mp hw with rfl | hr; omega; exact Nat.le_trans hle (hmin w hr)⟩
            · exact ⟨k, hk1, hk2, ⟨z, List.mem_cons_of_mem x hz, hzk⟩, fun w hw => by
                rcases List.mem_cons.mp hw with rfl | hr; omega; exact hmin w hr⟩
      exact haux A hA_ne (fun x hx => pc_bounds_b7 (hsub x hx).1 (hsub x hx).2)
    obtain ⟨k, hk1, hk2, ⟨x0, hx0A, hx0k⟩, hmin⟩ := hex_min
    obtain ⟨xmiss, hxm1, hxm2, hxmpc, hxmno⟩ := hno k ⟨hk1, hk2⟩
    by_cases hk6 : k = 6
    · subst hk6
      have hA6 : ∀ y ∈ A, popCount7 y = 6 := fun y hy => by
        have := hmin y hy; have := (pc_bounds_b7 (hsub y hy).1 (hsub y hy).2).2; omega
      have hlen : A.length = 7 := by
        have haux : ∀ xs : List Nat, (∀ y ∈ xs, popCount7 y = 6) → sumW7 xs = 15 * xs.length := by
          intro xs; induction xs with
          | nil => intro _; simp [sumW7]
          | cons y rs ih => intro h; simp only [sumW7, w7, h y List.mem_cons_self, ih (fun z hz => h z (List.mem_cons_of_mem y hz)), List.length_cons, Nat.mul_add, Nat.mul_one]; omega
        have := haux A hA6; omega
      let L6 : List Nat := (List.range' 1 126).filter (fun t => popCount7 t == 6)
      have hL6_len : L6.length = 7 := by decide
      have hle6 := len_le_of_nodup_sub A (L6.erase xmiss) hnd (fun y hy => by
        have hy1 := (hsub y hy).1; have hy2 := (hsub y hy).2
        exact (List.mem_erase_of_ne (fun (e : y = xmiss) => hxmno (e ▸ hy))).mpr
          (List.mem_filter.mpr ⟨List.mem_range'.mpr ⟨y - 1, by omega, by omega⟩, beq_iff_eq.mpr (hA6 y hy)⟩))
      have hx_L6 : xmiss ∈ L6 := List.mem_filter.mpr ⟨List.mem_range'.mpr ⟨xmiss - 1, by omega, by omega⟩, beq_iff_eq.mpr hxmpc⟩
      have he := List.length_erase_of_mem hx_L6; omega
    · -- k <= 5: upper shadow U of S = A_k
      let S := A.filter (fun t => popCount7 t == k)
      let R := A.filter (fun t => popCount7 t != k)
      let U := (List.range' 1 126).filter (fun y => (popCount7 y == k + 1) && S.any (fun s => isSub s y))
      have hA_sp : sumW7 A = sumW7 S + sumW7 R := by
        have haux : ∀ xs : List Nat, sumW7 xs = sumW7 (xs.filter (fun t => popCount7 t == k)) + sumW7 (xs.filter (fun t => popCount7 t != k)) := by
          intro xs; induction xs with
          | nil => simp [sumW7]
          | cons a rs ih =>
            cases hp : (popCount7 a == k)
            · have hb : (popCount7 a != k) = true := by simpa [bne] using hp
              simp only [sumW7, List.filter_cons, hp, hb, Bool.false_eq_true, ite_true, ite_false]; omega
            · have hb : (popCount7 a != k) = false := by simpa [bne] using hp
              simp only [sumW7, List.filter_cons, hp, hb, Bool.false_eq_true, ite_true, ite_false]; omega
        exact haux A
      have hS_deg : ∀ s ∈ S, (U.filter (fun u => isSub s u)).length = 7 - k := fun s hs => by
        have ⟨hsA, hsk⟩ := List.mem_filter.mp hs; have hspc := eq_of_beq hsk
        have heq : U.filter (fun u => isSub s u) = (List.range' 1 126).filter (fun u => (popCount7 u == k + 1) && isSub s u) := by
          rw [List.filter_filter]; apply List.filter_congr; intro u _
          apply Bool.eq_iff_iff.mpr; simp only [Bool.and_eq_true, List.any_eq_true]
          exact ⟨fun ⟨hu, ⟨hp, _⟩⟩ => ⟨hp, hu⟩, fun ⟨hp, hu⟩ => ⟨hu, ⟨hp, ⟨s, hs, hu⟩⟩⟩⟩
        rw [heq]; exact up_covers_count (hsub s hsA).1 (hsub s hsA).2 hspc (by omega)
      have hU_deg : ∀ u ∈ U, (S.filter (fun s => isSub s u)).length ≤ k + 1 := fun u hu => by
        have ⟨hur, hcond⟩ := List.mem_filter.mp hu
        have hupc := eq_of_beq (Bool.and_eq_true _ _ |>.mp hcond).1
        have ⟨hu1, hu2⟩ := List.mem_range'.mp hur
        have hle := len_le_of_nodup_sub (S.filter (fun s => isSub s u))
          ((List.range' 1 126).filter (fun s => (popCount7 s == k) && isSub s u)) ((hnd.filter _).filter _)
          (fun s hs => by
            have ⟨hsS, hsu⟩ := List.mem_filter.mp hs; have ⟨hsA, hsk⟩ := List.mem_filter.mp hsS
            have hs1 := (hsub s hsA).1; have hs2 := (hsub s hsA).2
            exact List.mem_filter.mpr ⟨List.mem_range'.mpr ⟨s - 1, by omega, by omega⟩, by simp [hsk, hsu]⟩)
        rw [down_covers_count (by omega) (by omega) hupc hk1] at hle; exact hle
      have hS_cnt : (S.flatMap (fun s => U.filter (fun u => isSub s u))).length = (7 - k) * S.length := by
        have h1 : ∀ xs : List Nat, (xs.flatMap (fun a => U.filter (fun u => isSub a u))).length = (xs.map (fun a => (U.filter (fun u => isSub a u)).length)).sum := by
          intro xs; induction xs with | nil => simp | cons a rs ih => simp [List.flatMap_cons, List.length_append, ih]
        have h2 : ∀ xs : List Nat, (∀ a ∈ xs, (U.filter (fun u => isSub a u)).length = 7 - k) →
            (xs.map (fun a => (U.filter (fun u => isSub a u)).length)).sum = (7 - k) * xs.length := by
          intro xs h; induction xs with | nil => simp | cons a rs ih =>
            simp only [List.map_cons, List.sum_cons, h a List.mem_cons_self, ih (fun b hb => h b (List.mem_cons_of_mem a hb)), List.length_cons, Nat.mul_add, Nat.mul_one]; omega
        rw [h1 S, h2 S hS_deg]
      have hswap_cnt : (S.flatMap (fun s => U.filter (fun u => isSub s u))).length =
          (U.map (fun u => (S.filter (fun s => isSub s u)).length)).sum := by
        have haux : ∀ (xs ys : List Nat),
            (xs.flatMap (fun s => ys.filter (fun u => isSub s u))).length =
            (ys.map (fun u => (xs.filter (fun s => isSub s u)).length)).sum := by
          intro xs; induction xs with
          | nil =>
            intro ys
            have hz : ∀ zs : List Nat, (zs.map (fun (_ : Nat) => 0)).sum = 0 := by
              intro zs; induction zs with | nil => simp | cons _ _ ihz => simp [ihz]
            simp [hz]
          | cons s rs ih =>
            intro ys
            have hpart : ∀ zs : List Nat, (zs.filter (fun u => isSub s u)).length +
                (zs.map (fun u => (rs.filter (fun a => isSub a u)).length)).sum =
                (zs.map (fun u => ((s :: rs).filter (fun a => isSub a u)).length)).sum := by
              intro zs; induction zs with
              | nil => simp
              | cons u ur ihu =>
                have hmap : ur.map (fun w => (if isSub s w = true then s :: rs.filter (fun a => isSub a w) else rs.filter (fun a => isSub a w)).length) =
                    ur.map (fun w => ((s :: rs).filter (fun a => isSub a w)).length) :=
                  List.map_congr_left (fun w _ => by cases hsw : isSub s w <;> simp [List.filter_cons, hsw])
                cases hs : isSub s u
                · simp only [List.filter_cons, hs, Bool.false_eq_true, ite_false, List.map_cons, List.sum_cons]
                  rw [hmap]; omega
                · simp only [List.filter_cons, hs, ite_true, List.length_cons, List.map_cons, List.sum_cons]
                  rw [hmap]; omega
            rw [List.flatMap_cons, List.length_append, ih ys, hpart ys]
        exact haux S U
      have hU_le_sum : (U.map (fun u => (S.filter (fun s => isSub s u)).length)).sum ≤ (k + 1) * U.length := by
        have haux : ∀ zs : List Nat, (∀ u ∈ zs, (S.filter (fun s => isSub s u)).length ≤ k + 1) →
            (zs.map (fun u => (S.filter (fun s => isSub s u)).length)).sum ≤ (k + 1) * zs.length := by
          intro zs h; induction zs with | nil => simp | cons u ur ih =>
            have := h u List.mem_cons_self; have := ih (fun v hv => h v (List.mem_cons_of_mem u hv))
            simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_add, Nat.mul_one]; omega
        exact haux U hU_deg
      have hcount_le : (7 - k) * S.length ≤ (k + 1) * U.length := by rw [← hS_cnt, hswap_cnt]; exact hU_le_sum
      -- U ++ R is an antichain in B_7 => sumW7 U + sumW7 R <= 105
      have hUR_nd : (U ++ R).Nodup := List.nodup_append.mpr ⟨(List.nodup_range' (s := 1) (n := 126)).filter _, hnd.filter _, fun u hu r hr he => by
        subst he
        have ⟨_, hany⟩ := Bool.and_eq_true _ _ |>.mp (List.mem_filter.mp hu).2
        obtain ⟨s, hs, hsu⟩ := List.any_eq_true.mp hany
        have ⟨hsA, hsk⟩ := List.mem_filter.mp hs; have ⟨hrA, hrk⟩ := List.mem_filter.mp hr
        have hnc := hac s hsA u hrA (fun e => by subst e; exact (bne_iff_ne.mp hrk) (eq_of_beq hsk))
        simp [isComp, hsu] at hnc⟩
      have hUR_sub : ∀ z ∈ U ++ R, 1 ≤ z ∧ z ≤ 126 := fun z hz => by
        rcases List.mem_append.mp hz with h | h
        · have := List.mem_range'.mp (List.mem_filter.mp h).1; omega
        · exact hsub z (List.mem_filter.mp h).1
      have hUR_ac : isAntichainProp (U ++ R) := fun a ha b hb hab => by
        rcases List.mem_append.mp ha with ha1 | ha1 <;> rcases List.mem_append.mp hb with hb1 | hb1
        · have hpa := eq_of_beq (Bool.and_eq_true _ _ |>.mp (List.mem_filter.mp ha1).2).1
          have hpb := eq_of_beq (Bool.and_eq_true _ _ |>.mp (List.mem_filter.mp hb1).2).1
          cases hc : isComp a b; rfl
          exfalso; simp only [isComp, Bool.or_eq_true] at hc
          rcases hc with h | h
          · have := pc_lt_of_sub_ne (by have := List.mem_range'.mp (List.mem_filter.mp ha1).1; omega) (by have := List.mem_range'.mp (List.mem_filter.mp hb1).1; omega) h hab; omega
          · have := pc_lt_of_sub_ne (by have := List.mem_range'.mp (List.mem_filter.mp hb1).1; omega) (by have := List.mem_range'.mp (List.mem_filter.mp ha1).1; omega) h hab.symm; omega
        · have ⟨hpa, hany⟩ := Bool.and_eq_true _ _ |>.mp (List.mem_filter.mp ha1).2
          obtain ⟨s, hs, hsa⟩ := List.any_eq_true.mp hany
          have ⟨hsA, hsk⟩ := List.mem_filter.mp hs; have ⟨hbA, hbk⟩ := List.mem_filter.mp hb1
          cases hc : isComp a b; rfl
          exfalso; simp only [isComp, Bool.or_eq_true] at hc
          rcases hc with h | h
          · have := hac s hsA b hbA (fun e => by subst e; exact (bne_iff_ne.mp hbk) (eq_of_beq hsk))
            simp [isComp, isSub_trans hsa h] at this
          · have := pc_lt_of_sub_ne (by have := (hsub b hbA).2; omega) (by have := List.mem_range'.mp (List.mem_filter.mp ha1).1; omega) h hab.symm
            have := hmin b hbA; have := bne_iff_ne.mp hbk; have := eq_of_beq hpa; omega
        · rw [isComp_symm]
          have ⟨hpb, hany⟩ := Bool.and_eq_true _ _ |>.mp (List.mem_filter.mp hb1).2
          obtain ⟨s, hs, hsb⟩ := List.any_eq_true.mp hany
          have ⟨hsA, hsk⟩ := List.mem_filter.mp hs; have ⟨haA, hak⟩ := List.mem_filter.mp ha1
          cases hc : isComp b a; rfl
          exfalso; simp only [isComp, Bool.or_eq_true] at hc
          rcases hc with h | h
          · have := hac s hsA a haA (fun e => by subst e; exact (bne_iff_ne.mp hak) (eq_of_beq hsk))
            simp [isComp, isSub_trans hsb h] at this
          · have := pc_lt_of_sub_ne (by have := (hsub a haA).2; omega) (by have := List.mem_range'.mp (List.mem_filter.mp hb1).1; omega) h hab
            have := hmin a haA; have := bne_iff_ne.mp hak; have := eq_of_beq hpb; omega
        · exact hac a (List.mem_filter.mp ha1).1 b (List.mem_filter.mp hb1).1 hab
      have hUR_le := lym_antichain7 (U ++ R) hUR_nd hUR_sub hUR_ac
      rw [sumW7_append] at hUR_le
      have hw_S : sumW7 S = w7e k * S.length := by
        have haux : ∀ xs : List Nat, (∀ z ∈ xs, popCount7 z = k) → sumW7 xs = w7e k * xs.length := by
          intro xs; induction xs with | nil => intro _; simp [sumW7] | cons z rs ih =>
            intro h; simp only [sumW7, show w7 z = w7e k from by change w7e (popCount7 z) = w7e k; rw [h z List.mem_cons_self],
              ih (fun w hw => h w (List.mem_cons_of_mem z hw)), List.length_cons, Nat.mul_add, Nat.mul_one]; omega
        exact haux S (fun z hz => eq_of_beq (List.mem_filter.mp hz).2)
      have hw_U : sumW7 U = w7e (k + 1) * U.length := by
        have haux : ∀ xs : List Nat, (∀ z ∈ xs, popCount7 z = k + 1) → sumW7 xs = w7e (k + 1) * xs.length := by
          intro xs; induction xs with | nil => intro _; simp [sumW7] | cons z rs ih =>
            intro h; simp only [sumW7, show w7 z = w7e (k + 1) from by change w7e (popCount7 z) = w7e (k + 1); rw [h z List.mem_cons_self],
              ih (fun w hw => h w (List.mem_cons_of_mem z hw)), List.length_cons, Nat.mul_add, Nat.mul_one]; omega
        exact haux U (fun z hz => eq_of_beq (Bool.and_eq_true _ _ |>.mp (List.mem_filter.mp hz).2).1)
      have hwk_rel : (7 - k) * w7e (k + 1) = (k + 1) * w7e k := by
        have hk5 : k=1∨k=2∨k=3∨k=4∨k=5 := by omega
        rcases hk5 with rfl|rfl|rfl|rfl|rfl <;> decide
      have hwk_pos : 0 < w7e (k + 1) := by
        have hk5 : k=1∨k=2∨k=3∨k=4∨k=5 := by omega
        rcases hk5 with rfl|rfl|rfl|rfl|rfl <;> decide
      -- From hcount_le and hwk_rel: (7 - k) * sumW7 S <= (7 - k) * sumW7 U, so sumW7 S <= sumW7 U
      have hSU_mul : (k + 1) * sumW7 S ≤ (k + 1) * sumW7 U := by
        have hA : (k + 1) * sumW7 S = w7e (k + 1) * ((7 - k) * S.length) := by
          rw [hw_S, ← Nat.mul_assoc, ← hwk_rel, Nat.mul_comm (7 - k), Nat.mul_assoc]
        have hB : (k + 1) * sumW7 U = w7e (k + 1) * ((k + 1) * U.length) := by
          rw [hw_U, Nat.mul_comm (k + 1) (w7e (k + 1) * U.length), Nat.mul_assoc, Nat.mul_comm U.length]
        rw [hA, hB]; exact Nat.mul_le_mul_left _ hcount_le
      have hSU_le : sumW7 S ≤ sumW7 U := Nat.le_of_mul_le_mul_left hSU_mul (by omega)
      have hSU_eq_w : sumW7 S = sumW7 U := by omega
      have hcount_eq : (7 - k) * S.length = (k + 1) * U.length := by
        have hA : (k + 1) * sumW7 S = w7e (k + 1) * ((7 - k) * S.length) := by
          rw [hw_S, ← Nat.mul_assoc, ← hwk_rel, Nat.mul_comm (7 - k), Nat.mul_assoc]
        have hB : (k + 1) * sumW7 U = w7e (k + 1) * ((k + 1) * U.length) := by
          rw [hw_U, Nat.mul_comm (k + 1) (w7e (k + 1) * U.length), Nat.mul_assoc, Nat.mul_comm U.length]
        exact Nat.eq_of_mul_eq_mul_left hwk_pos (by rw [← hA, ← hB, hSU_eq_w])
      -- Every u in U has ALL k-subsets in S!
      have hall_down : ∀ u ∈ U, ∀ s, 1 ≤ s ∧ s ≤ 126 → popCount7 s = k → isSub s u = true → s ∈ S := by
        intro u hu s hs hspc hsu
        have hdeg_eq : (S.filter (fun t => isSub t u)).length = k + 1 := by
          by_cases he : (S.filter (fun t => isSub t u)).length = k + 1; exact he
          exfalso; have hlt : (S.filter (fun t => isSub t u)).length < k + 1 := Nat.lt_of_le_of_ne (hU_deg u hu) he
          have hstrict : ∀ (zs : List Nat), u ∈ zs → (∀ v ∈ zs, (S.filter (fun t => isSub t v)).length ≤ k + 1) →
              (zs.map (fun v => (S.filter (fun t => isSub t v)).length)).sum < (k + 1) * zs.length := by
            intro zs; induction zs with | nil => intro h; cases h | cons v vr ihv =>
              intro hm hall; rcases List.mem_cons.mp hm with rfl | hvr
              · have hr : ∀ ws : List Nat, (∀ w ∈ ws, (S.filter (fun t => isSub t w)).length ≤ k + 1) →
                    (ws.map (fun w => (S.filter (fun t => isSub t w)).length)).sum ≤ (k + 1) * ws.length := by
                  intro ws; induction ws with | nil => intro _; simp | cons w wr ihw =>
                    intro hw; have := hw w List.mem_cons_self; have := ihw (fun y hy => hw y (List.mem_cons_of_mem w hy))
                    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_add, Nat.mul_one]; omega
                have := hr vr (fun y hy => hall y (List.mem_cons_of_mem u hy))
                simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_add, Nat.mul_one]; omega
              · have := hall v List.mem_cons_self; have := ihv hvr (fun y hy => hall y (List.mem_cons_of_mem v hy))
                simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_add, Nat.mul_one]; omega
          have hs_lt := hstrict U hu hU_deg
          rw [← hswap_cnt, hS_cnt] at hs_lt; omega
        by_cases hsm : s ∈ S; exact hsm
        exfalso
        have ⟨hu1, hu2⟩ := List.mem_range'.mp (List.mem_filter.mp hu).1
        have hupc := eq_of_beq (Bool.and_eq_true _ _ |>.mp (List.mem_filter.mp hu).2).1
        have hle := len_le_of_nodup_sub (S.filter (fun t => isSub t u))
          (((List.range' 1 126).filter (fun t => (popCount7 t == k) && isSub t u)).erase s) ((hnd.filter _).filter _)
          (fun t ht => by
            have htS := (List.mem_filter.mp ht).1; have htA := (List.mem_filter.mp htS).1
            have ht1 := (hsub t htA).1; have ht2 := (hsub t htA).2
            exact (List.mem_erase_of_ne (fun (e : t = s) => hsm (e ▸ htS))).mpr
              (List.mem_filter.mpr ⟨List.mem_range'.mpr ⟨t - 1, by omega, by omega⟩, by simp [(List.mem_filter.mp htS).2, (List.mem_filter.mp ht).2]⟩))
        have hsin : s ∈ (List.range' 1 126).filter (fun t => (popCount7 t == k) && isSub t u) :=
          List.mem_filter.mpr ⟨List.mem_range'.mpr ⟨s - 1, by omega, by omega⟩, by simp [hspc, hsu]⟩
        have he := List.length_erase_of_mem hsin
        rw [down_covers_count (by omega) (by omega) hupc hk1] at he; omega
      -- Bit-swap reachability: x0 in S -> xmiss in S -> contradiction!
      have hswap_in : ∀ s ∈ S, ∀ i < 7, ∀ j < 7, s.testBit i = true → s.testBit j = false →
          (s ^^^ (1 <<< i) ^^^ (1 <<< j)) ∈ S := fun s hs i hi j hj hsi hsj => by
        have hne_ij : i ≠ j := fun e => by subst e; rw [hsi] at hsj; cases hsj
        have ⟨hsA, hsk⟩ := List.mem_filter.mp hs; have hspc := eq_of_beq hsk
        let u := s ||| (1 <<< j)
        have h1 : 1 <<< j < 2 ^ 7 := by rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.pow_lt_pow_right (by decide : 1 < 2) hj
        have hlt_u : u < 128 := Nat.or_lt_two_pow (by have := (hsub s hsA).2; omega) h1
        have hpc_u : popCount7 u = k + 1 := by
          rw [pc_eq_len u hlt_u]
          have hsub1 : ∀ b ∈ (List.range 7).filter (fun b => s.testBit b), b ∈ ((List.range 7).filter (fun b => u.testBit b)).erase j := fun b hb => by
            have ⟨hbr, hbt⟩ := List.mem_filter.mp hb
            exact (List.mem_erase_of_ne (fun (e : b = j) => by subst e; rw [hbt] at hsj; cases hsj)).mpr (List.mem_filter.mpr ⟨hbr, by simp [u, Nat.testBit_or, hbt]⟩)
          have hsub2 : ∀ b ∈ ((List.range 7).filter (fun b => u.testBit b)).erase j, b ∈ (List.range 7).filter (fun b => s.testBit b) := fun b hb => by
            have hne := (List.Nodup.mem_erase_iff ((List.nodup_range (n := 7)).filter _)).mp hb |>.1
            have ⟨hbr, hbt⟩ := List.mem_filter.mp (List.mem_of_mem_erase hb)
            refine List.mem_filter.mpr ⟨hbr, ?_⟩
            simp only [u, Nat.testBit_or, M2ExactRamsey.testBit_one_shiftLeft] at hbt
            have hf : (b == j) = false := beq_false_of_ne hne
            simpa [hf] using hbt
          have hjm : j ∈ (List.range 7).filter (fun b => u.testBit b) := List.mem_filter.mpr ⟨List.mem_range.mpr hj, by simp [u, Nat.testBit_or]⟩
          have hl1 := len_le_of_nodup_sub _ _ ((List.nodup_range (n := 7)).filter _) hsub1
          have hl2 := len_le_of_nodup_sub _ _ (((List.nodup_range (n := 7)).filter _).erase _) hsub2
          have he := List.length_erase_of_mem hjm; have hp := List.length_pos_of_mem hjm
          have := pc_eq_len s (by have := (hsub s hsA).2; omega); omega
        have hsu : isSub s u = true := by
          rw [isSub_iff_and]; apply Nat.eq_of_testBit_eq; intro b; rw [Nat.testBit_and, Nat.testBit_or]; cases s.testBit b <;> simp
        have hne127 : u ≠ 127 := fun e => by
          have h127 : popCount7 127 = 7 := by decide
          rw [e, h127] at hpc_u; omega
        have hge1 : 1 ≤ u := by have := (isSub_iff_and _ _).mp hsu; have := Nat.and_le_right (n := s) (m := u); have := (hsub s hsA).1; omega
        have hu_in : u ∈ U := List.mem_filter.mpr ⟨List.mem_range'.mpr ⟨u - 1, by omega, by omega⟩, by
          simp only [Bool.and_eq_true, beq_iff_eq, List.any_eq_true]; exact ⟨hpc_u, ⟨s, hs, hsu⟩⟩⟩
        let s' := s ^^^ (1 <<< i) ^^^ (1 <<< j)
        have hlt_s' : s' < 2 ^ 7 := by
          have h1 : 1 <<< i < 2 ^ 7 := by rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.pow_lt_pow_right (by decide : 1 < 2) hi
          have h2 : 1 <<< j < 2 ^ 7 := by rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.pow_lt_pow_right (by decide : 1 < 2) hj
          have hs_lt : s < 2 ^ 7 := by have := (hsub s hsA).2; omega
          exact Nat.xor_lt_two_pow (Nat.xor_lt_two_pow hs_lt h1) h2
        have hpc_s' : popCount7 s' = k := by
          rw [pc_eq_len s' hlt_s']
          have hsub1 : ∀ b ∈ (List.range 7).filter (fun b => s'.testBit b), b ∈ ((List.range 7).filter (fun b => u.testBit b)).erase i := fun b hb => by
            have ⟨hbr, hbt⟩ := List.mem_filter.mp hb
            simp only [s', Nat.testBit_xor, M2ExactRamsey.testBit_one_shiftLeft] at hbt
            by_cases hbi : b = i; subst hbi; simp [hsi, hne_ij] at hbt
            refine (List.mem_erase_of_ne hbi).mpr (List.mem_filter.mpr ⟨hbr, ?_⟩)
            by_cases hbj : b = j; subst hbj; simp [u, Nat.testBit_or]
            have hbi_b : (b == i) = false := beq_false_of_ne hbi
            have hbj_b : (b == j) = false := beq_false_of_ne hbj
            rw [hbi_b, hbj_b, Bool.xor_false, Bool.xor_false] at hbt
            simp [u, Nat.testBit_or, hbt]
          have hsub2 : ∀ b ∈ ((List.range 7).filter (fun b => u.testBit b)).erase i, b ∈ (List.range 7).filter (fun b => s'.testBit b) := fun b hb => by
            have hne := (List.Nodup.mem_erase_iff ((List.nodup_range (n := 7)).filter _)).mp hb |>.1
            have ⟨hbr, hbt⟩ := List.mem_filter.mp (List.mem_of_mem_erase hb)
            refine List.mem_filter.mpr ⟨hbr, ?_⟩
            simp only [s', Nat.testBit_xor, M2ExactRamsey.testBit_one_shiftLeft]
            by_cases hbj : b = j; subst hbj; simp [hsj, hne_ij.symm]
            have hne_b : (b == i) = false := beq_false_of_ne hne
            have hbj_b : (b == j) = false := beq_false_of_ne hbj
            rw [hne_b, hbj_b, Bool.xor_false, Bool.xor_false]
            simp only [u, Nat.testBit_or, M2ExactRamsey.testBit_one_shiftLeft, hbj_b, Bool.or_false] at hbt
            exact hbt
          have him : i ∈ (List.range 7).filter (fun b => u.testBit b) := List.mem_filter.mpr ⟨List.mem_range.mpr hi, by simp [u, Nat.testBit_or, hsi]⟩
          have hl1 := len_le_of_nodup_sub _ _ ((List.nodup_range (n := 7)).filter _) hsub1
          have hl2 := len_le_of_nodup_sub _ _ (((List.nodup_range (n := 7)).filter _).erase _) hsub2
          have he := List.length_erase_of_mem him; have hp := List.length_pos_of_mem him
          have := pc_eq_len u hlt_u; omega
        have hs'_sub : isSub s' u = true := by
          rw [isSub_iff_and]; apply Nat.eq_of_testBit_eq; intro b
          rw [Nat.testBit_and]; simp only [s', u, Nat.testBit_xor, Nat.testBit_or, M2ExactRamsey.testBit_one_shiftLeft]
          by_cases hbi : b = i; subst hbi; simp [hsi]
          by_cases hbj : b = j; subst hbj; simp [hsj]
          have hbi_b : (b == i) = false := beq_false_of_ne hbi
          have hbj_b : (b == j) = false := beq_false_of_ne hbj
          rw [hbi_b, hbj_b, Bool.xor_false, Bool.xor_false, Bool.or_false, Bool.and_self]
        have hs'_ne0 : s' ≠ 0 := fun e => by
          have h0 : popCount7 0 = 0 := by decide
          rw [e, h0] at hpc_s'; omega
        have hs'_ne127 : s' ≠ 127 := fun e => by
          have h127 : popCount7 127 = 7 := by decide
          rw [e, h127] at hpc_s'; omega
        exact hall_down u hu_in s' ⟨by omega, by omega⟩ hpc_s' hs'_sub
      have hreach : ∀ (dist : Nat) (s : Nat), s ∈ S → popCount7 (s ^^^ xmiss) ≤ dist → xmiss ∈ S := by
        intro dist; induction dist with
        | zero =>
          intro s hs hd0
          have h0 : s ^^^ xmiss = 0 := by
            have hs_lt : s < 2 ^ 7 := by have := (hsub s (List.mem_filter.mp hs).1).2; omega
            have hlt : s ^^^ xmiss < 128 := Nat.xor_lt_two_pow hs_lt (by omega : xmiss < 2 ^ 7)
            have hc : (List.range 128).all (fun t => !(popCount7 t == 0) || t == 0) = true := by decide
            have hr := List.all_eq_true.mp hc (s ^^^ xmiss) (List.mem_range.mpr hlt)
            simp [show popCount7 (s ^^^ xmiss) = 0 from by omega] at hr; exact hr
          have heq : s = xmiss := Nat.eq_of_testBit_eq (fun b => by
            have := congrArg (fun w => w.testBit b) h0; rw [Nat.testBit_xor, Nat.zero_testBit] at this
            cases hs' : s.testBit b <;> cases hx' : xmiss.testBit b <;> simp_all)
          exact heq ▸ hs
        | succ dist ihd =>
          intro s hs hdd
          by_cases hse : s = xmiss; exact hse ▸ hs
          have ⟨hsA, hsk⟩ := List.mem_filter.mp hs; have hspc := eq_of_beq hsk
          have hex_i : ∃ i < 7, s.testBit i = true ∧ xmiss.testBit i = false := by
            cases h : (List.range 7).any (fun i => s.testBit i && !xmiss.testBit i)
            · exfalso
              have hsub_sx : isSub s xmiss = true := by
                rw [isSub_iff_and]; apply Nat.eq_of_testBit_eq; intro b
                by_cases hb : b < 7
                · have hf := List.any_eq_false.mp h b (List.mem_range.mpr hb)
                  rw [Nat.testBit_and]; cases hs' : s.testBit b <;> cases hx' : xmiss.testBit b <;> simp_all
                · have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 7 ≤ b)
                  rw [Nat.testBit_and, Nat.testBit_lt_two_pow (by have := (hsub s hsA).2; omega : s < 2^b)]; simp
              have := pc_lt_of_sub_ne (by have := (hsub s hsA).2; omega) (by omega) hsub_sx hse; omega
            · obtain ⟨i, hi, hit⟩ := List.any_eq_true.mp h
              simp only [Bool.and_eq_true, Bool.not_eq_true'] at hit
              exact ⟨i, List.mem_range.mp hi, hit.1, hit.2⟩
          have hex_j : ∃ j < 7, s.testBit j = false ∧ xmiss.testBit j = true := by
            cases h : (List.range 7).any (fun j => !s.testBit j && xmiss.testBit j)
            · exfalso
              have hsub_xs : isSub xmiss s = true := by
                rw [isSub_iff_and]; apply Nat.eq_of_testBit_eq; intro b
                by_cases hb : b < 7
                · have hf := List.any_eq_false.mp h b (List.mem_range.mpr hb)
                  rw [Nat.testBit_and]; cases hs' : s.testBit b <;> cases hx' : xmiss.testBit b <;> simp_all
                · have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 7 ≤ b)
                  rw [Nat.testBit_and, Nat.testBit_lt_two_pow (by omega : xmiss < 2^b)]; simp
              have := pc_lt_of_sub_ne (by omega) (by have := (hsub s hsA).2; omega) hsub_xs (Ne.symm hse); omega
            · obtain ⟨j, hj, hjt⟩ := List.any_eq_true.mp h
              simp only [Bool.and_eq_true, Bool.not_eq_true'] at hjt
              exact ⟨j, List.mem_range.mp hj, hjt.1, hjt.2⟩
          obtain ⟨i, hi, hsi, hxi⟩ := hex_i
          obtain ⟨j, hj, hsj, hxj⟩ := hex_j
          let s' := s ^^^ (1 <<< i) ^^^ (1 <<< j)
          have hne_ij : i ≠ j := fun e => by subst e; rw [hsi] at hsj; cases hsj
          have hs_lt : s < 2 ^ 7 := by have := (hsub s hsA).2; omega
          have hs'_lt : s' < 2 ^ 7 := by
            have h1 : 1 <<< i < 2 ^ 7 := by rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.pow_lt_pow_right (by decide : 1 < 2) hi
            have h2 : 1 <<< j < 2 ^ 7 := by rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.pow_lt_pow_right (by decide : 1 < 2) hj
            exact Nat.xor_lt_two_pow (Nat.xor_lt_two_pow hs_lt h1) h2
          have hdec : popCount7 (s' ^^^ xmiss) < popCount7 (s ^^^ xmiss) := by
            rw [pc_eq_len (s' ^^^ xmiss) (Nat.xor_lt_two_pow hs'_lt (by omega : xmiss < 2 ^ 7)),
                pc_eq_len (s ^^^ xmiss) (Nat.xor_lt_two_pow hs_lt (by omega : xmiss < 2 ^ 7))]
            have hsub_f : ∀ b ∈ (List.range 7).filter (fun b => (s' ^^^ xmiss).testBit b), b ∈ ((List.range 7).filter (fun b => (s ^^^ xmiss).testBit b)).erase i := fun b hb => by
              have ⟨hbr, hbt⟩ := List.mem_filter.mp hb
              simp only [s', Nat.testBit_xor, M2ExactRamsey.testBit_one_shiftLeft] at hbt
              by_cases hbi : b = i; subst hbi; simp [hsi, hxi, hne_ij] at hbt
              by_cases hbj : b = j; subst hbj; simp [hsj, hxj, hne_ij.symm] at hbt
              exact (List.mem_erase_of_ne hbi).mpr (List.mem_filter.mpr ⟨hbr, by
                have hbi_b : (b == i) = false := beq_false_of_ne hbi
                have hbj_b : (b == j) = false := beq_false_of_ne hbj
                rw [hbi_b, hbj_b] at hbt
                rw [Nat.testBit_xor]; simpa using hbt⟩)
            have hi_m : i ∈ (List.range 7).filter (fun b => (s ^^^ xmiss).testBit b) :=
              List.mem_filter.mpr ⟨List.mem_range.mpr hi, by rw [Nat.testBit_xor, hsi, hxi]; rfl⟩
            have hle := len_le_of_nodup_sub _ _ ((List.nodup_range (n := 7)).filter _) hsub_f
            have he := List.length_erase_of_mem hi_m; have hp := List.length_pos_of_mem hi_m; omega
          exact ihd s' (hswap_in s hs i hi j hj hsi hsj) (by omega)
      have hx_in_S := hreach (popCount7 (x0 ^^^ xmiss)) x0 (List.mem_filter.mpr ⟨hx0A, beq_iff_eq.mpr hx0k⟩) (Nat.le_refl _)
      exact hxmno (List.mem_filter.mp hx_in_S).1
  · omega

end R4Exact

#print axioms R4Exact.lym_lt_105_of_no_complete_level
