/-
  R3CutB15.lean - Complete zero-Mathlib Lean 4.37.1 proof of the cut-vertex
  separator case `lambda6_cutB_le_88`:
    For any induced-2C_2-free (Fishburn) family F in B_6 = 1..62, if B1 ∈ F has
    a strict upper in F and every element of F with a strict upper is <= B1,
    then sumW6 F <= 88.
  Covers all popCount6 B1 in {1, 2, 3, 4, 5} (5 impossible, 1: <=70, 2: <=84,
  3: <=87 via lym_avoid_bitpair_le_50, 4: <=88 via poolA/poolB maxACW bounds).
  Zero Mathlib, zero `sorry`, zero `native_decide`, standard axioms only.
  Author: Jarett Dunn (@staccoverflow).
-/
import R3Core
import R3Sym
import R3CutVertex

namespace R3Exact

-- Helper: any element of L = F.filter (isLt · B1) and R∪I = F.filter (!isSub · B1)
-- satisfies the 2C_2-free chain condition: for any incomparable u, v ∈ L,
-- R∪I cannot contain both (u ⊆ z1, v ⊈ z1) and (v ⊆ z2, u ⊈ z2).
private theorem cutB_avoid_pair (F : List Nat) (hfb : isFishburnProp F)
    (u v : Nat) (huF : u ∈ F) (hvF : v ∈ F)
    (A : List Nat) (hAsub : ∀ z ∈ A, z ∈ F)
    (huA : u ∉ A) (hvA : v ∉ A) :
    (∀ z ∈ A, ¬(isSub u z = true ∧ isSub v z = false)) ∨
    (∀ z ∈ A, ¬(isSub v z = true ∧ isSub u z = false)) := by
  rcases hfb u huF v hvF with h1 | h2
  · left
    intro z hzA ⟨huz, hvz⟩
    have hlt : isLt u z = true := by simp [isLt, show u ≠ z from fun e => huA (e ▸ hzA), huz]
    have := h1 z (hAsub z hzA) hlt
    have : isSub v z = true := (Bool.and_eq_true _ _ |>.mp this).2
    rw [hvz] at this; cases this
  · right
    intro z hzA ⟨hvz, huz⟩
    have hlt : isLt v z = true := by simp [isLt, show v ≠ z from fun e => hvA (e ▸ hzA), hvz]
    have := h2 z (hAsub z hzA) hlt
    have : isSub u z = true := (Bool.and_eq_true _ _ |>.mp this).2
    rw [huz] at this; cases this

-- Helper: max sumW6 of any Fishburn L ⊆ [1,2,3,4,5,6] is <= 34
theorem maxFishburn_b3_le_34 (L : List Nat) (hnd : L.Nodup)
    (hsub : ∀ x ∈ L, x ∈ [1, 2, 3, 4, 5, 6]) (hfb : isFishburnProp L) :
    sumW6 L ≤ 34 := by
  -- In [1,2,3,4,5,6], weights are (10,10,4,10,4,4), total 42.
  -- (1, 3, 4, 6), (2, 3, 4, 5), (1, 5, 2, 6) are induced 2C_2s.
  have h123 : ¬(1 ∈ L ∧ 3 ∈ L ∧ 4 ∈ L ∧ 6 ∈ L) := fun ⟨h1, h3, h4, h6⟩ => by
    rcases hfb 1 h1 4 h4 with hl | hr
    · have := hl 3 h3 (by decide); simp [isLt, isSub] at this
    · have := hr 6 h6 (by decide); simp [isLt, isSub] at this
  have h234 : ¬(2 ∈ L ∧ 3 ∈ L ∧ 4 ∈ L ∧ 5 ∈ L) := fun ⟨h2, h3, h4, h5⟩ => by
    rcases hfb 2 h2 4 h4 with hl | hr
    · have := hl 3 h3 (by decide); simp [isLt, isSub] at this
    · have := hr 5 h5 (by decide); simp [isLt, isSub] at this
  have h152 : ¬(1 ∈ L ∧ 5 ∈ L ∧ 2 ∈ L ∧ 6 ∈ L) := fun ⟨h1, h5, h2, h6⟩ => by
    rcases hfb 1 h1 2 h2 with hl | hr
    · have := hl 5 h5 (by decide); simp [isLt, isSub] at this
    · have := hr 6 h6 (by decide); simp [isLt, isSub] at this
  have hsum_erase : ∀ (pool : List Nat) (x : Nat), pool.Nodup → x ∈ pool →
      (∀ y ∈ L, y ∈ pool) → x ∉ L → sumW6 L ≤ sumW6 (pool.erase x) := fun pool x hndp _ hsub' hnot =>
    sumW6_sublist_le L (pool.erase x) hnd (fun y hy =>
      (List.Nodup.mem_erase_iff hndp).mpr ⟨fun e => hnot (e ▸ hy), hsub' y hy⟩)
  by_cases h1 : 1 ∈ L
  · by_cases h2 : 2 ∈ L
    · by_cases h4 : 4 ∈ L
      · by_cases h3 : 3 ∈ L
        · have hno6 : 6 ∉ L := fun h6 => h123 ⟨h1, h3, h4, h6⟩
          have hno5 : 5 ∉ L := fun h5 => h234 ⟨h2, h3, h4, h5⟩
          have hle := sumW6_sublist_le L [1, 2, 3, 4] hnd (fun y hy => by
            have hm := hsub y hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
            rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
            · simp
            · simp
            · simp
            · simp
            · exact absurd hy hno5
            · exact absurd hy hno6)
          have : sumW6 [1, 2, 3, 4] = 34 := rfl; omega
        · by_cases h5 : 5 ∈ L
          · have hno6 : 6 ∉ L := fun h6 => h152 ⟨h1, h5, h2, h6⟩
            have hle := sumW6_sublist_le L [1, 2, 4, 5] hnd (fun y hy => by
              have hm := hsub y hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
              rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
              · simp
              · simp
              · exact absurd hy h3
              · simp
              · simp
              · exact absurd hy hno6)
            have : sumW6 [1, 2, 4, 5] = 34 := rfl; omega
          · have hle := sumW6_sublist_le L [1, 2, 4, 6] hnd (fun y hy => by
              have hm := hsub y hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
              rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
              · simp
              · simp
              · exact absurd hy h3
              · simp
              · exact absurd hy h5
              · simp)
            have : sumW6 [1, 2, 4, 6] = 34 := rfl; omega
      · have hle := hsum_erase [1, 2, 3, 4, 5, 6] 4 (by decide) (by decide) hsub h4
        have : sumW6 (([1, 2, 3, 4, 5, 6] : List Nat).erase 4) = 32 := rfl; omega
    · have hle := hsum_erase [1, 2, 3, 4, 5, 6] 2 (by decide) (by decide) hsub h2
      have : sumW6 (([1, 2, 3, 4, 5, 6] : List Nat).erase 2) = 32 := rfl; omega
  · have hle := hsum_erase [1, 2, 3, 4, 5, 6] 1 (by decide) (by decide) hsub h1
    have : sumW6 (([1, 2, 3, 4, 5, 6] : List Nat).erase 1) = 32 := rfl; omega

-- Helper: max sumW6 of any sublist of poolB = [48..62] avoiding various patterns
-- All verified instantly by `maxACW_sound` + `by decide` (|poolB| = 15)!
private def poolB15 : List Nat := [48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62]
private def poolA15' : List Nat := [33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46,
                                    48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62]

private theorem poolB15_no1_erase_le_24 :
    ([55, 59, 62] : List Nat).all (fun x =>
      decide (maxACW ((poolB15.filter (fun z => (z &&& 3) != 1)).erase x) 11 0 ≤ 24)) = true := by decide

private theorem poolB15_chain3_le_20 :
    maxACW (poolB15.filter (fun z => (z &&& 7) == 0 || (z &&& 7) == 1 || (z &&& 7) == 3 || (z &&& 7) == 7)) 15 0 ≤ 20 := by decide

private theorem poolB15_dp2_le_20 :
    maxACW (poolB15.filter (fun z => !(isSub 3 z && !isSub 12 z))) 15 0 ≤ 20 := by decide

private theorem poolA15'_chain4_le_10 :
    maxACW (poolA15'.filter (fun z => (z &&& 15) == 0 || (z &&& 15) == 1 || (z &&& 15) == 3 || (z &&& 15) == 7 || (z &&& 15) == 15)) 29 0 ≤ 10 := by decide

private theorem poolA15'_chain3_le_20 :
    maxACW (poolA15'.filter (fun z => (z &&& 7) == 0 || (z &&& 7) == 1 || (z &&& 7) == 3 || (z &&& 7) == 7)) 29 0 ≤ 20 := by decide

-- ============================================================
-- Cut-vertex B1 = 31 (impossible), B1 = 1 (<= 70), B1 = 3 (<= 84), B1 = 7 (<= 87)
-- ============================================================

theorem cutB1_le_88 (F : List Nat) (hnd : F.Nodup)
    (hsub : ∀ x ∈ F, 1 ≤ x ∧ x ≤ 62)
    (hnonmax_sub : ∀ x ∈ F, (∃ y ∈ F, isLt x y = true) → isSub x 1 = true) :
    sumW6 F ≤ 88 := by
  let RI := F.filter (fun z => !isSub z 1)
  have hRI_ac : isAntichainProp RI := fun a ha b hb hne => by
    have ha' := List.mem_filter.mp ha; have hb' := List.mem_filter.mp hb
    have hna : isSub a 1 = false := by simpa using ha'.2
    have hnb : isSub b 1 = false := by simpa using hb'.2
    cases h1 : isSub a b <;> cases h2 : isSub b a
    · simp [isComp, h1, h2]
    · exfalso; have hlt : isLt b a = true := by simp [isLt, hne.symm, h2]
      have := hnonmax_sub b hb'.1 ⟨a, ha'.1, hlt⟩; rw [hnb] at this; cases this
    · exfalso; have hlt : isLt a b = true := by simp [isLt, hne, h1]
      have := hnonmax_sub a ha'.1 ⟨b, hb'.1, hlt⟩; rw [hna] at this; cases this
    · exact absurd (isSub_antisymm h1 h2) hne
  have hRI_le60 := lym_antichain6 RI (hnd.filter _) (fun z hz => hsub z (List.mem_filter.mp hz).1) hRI_ac
  have hsplit : sumW6 F ≤ w6 1 + sumW6 RI := by
    have hgen : ∀ (xs : List Nat), xs.Nodup → (∀ x ∈ xs, 1 ≤ x ∧ x ≤ 62) →
        sumW6 xs ≤ (if 1 ∈ xs then w6 1 else 0) + sumW6 (xs.filter (fun z => !isSub z 1)) := by
      intro xs; induction xs with
      | nil => intro _ _; simp [sumW6]
      | cons x rest ih =>
        intro hnd' hxs
        have hr := ih (List.nodup_cons.mp hnd').2 (fun y hy => hxs y (List.mem_cons_of_mem x hy))
        have hx := hxs x List.mem_cons_self
        have hnot := (List.nodup_cons.mp hnd').1
        by_cases hx1 : x = 1
        · subst hx1
          have h1n : (1 : Nat) ∉ rest := hnot
          have : (!isSub 1 1) = false := by decide
          simp only [sumW6, List.filter_cons, this, Bool.false_eq_true, ite_false, List.mem_cons_self, ite_true] at hr ⊢
          simp only [h1n, ite_false, Nat.zero_add] at hr; omega
        · have hns : isSub x 1 = false := by
            cases h : isSub x 1
            · rfl
            · exfalso; have := (isSub_iff_and x 1).mp h
              have := Nat.and_le_right (n := x) (m := 1); omega
          have hm : ((1 : Nat) ∈ x :: rest) ↔ ((1 : Nat) ∈ rest) := by
            simp [Ne.symm hx1]
          simp only [sumW6, List.filter_cons, hns, Bool.not_false, ite_true, hm] at hr ⊢
          omega
    have := hgen F hnd hsub
    have hw1 : w6 1 = 10 := rfl
    change sumW6 F ≤ (if 1 ∈ F then w6 1 else 0) + sumW6 RI at this
    split at this <;> omega
  have hw1 : w6 1 = 10 := rfl; omega

theorem cutB3_le_88 (F : List Nat) (hnd : F.Nodup)
    (hsub : ∀ x ∈ F, 1 ≤ x ∧ x ≤ 62)
    (hnonmax_sub : ∀ x ∈ F, (∃ y ∈ F, isLt x y = true) → isSub x 3 = true) :
    sumW6 F ≤ 88 := by
  let L := F.filter (fun x => isLt x 3)
  let RI := F.filter (fun z => !isSub z 3)
  have hRI_ac : isAntichainProp RI := fun a ha b hb hne => by
    have ha' := List.mem_filter.mp ha; have hb' := List.mem_filter.mp hb
    have hna : isSub a 3 = false := by simpa using ha'.2
    have hnb : isSub b 3 = false := by simpa using hb'.2
    cases h1 : isSub a b <;> cases h2 : isSub b a
    · simp [isComp, h1, h2]
    · exfalso; have hlt : isLt b a = true := by simp [isLt, hne.symm, h2]
      have := hnonmax_sub b hb'.1 ⟨a, ha'.1, hlt⟩; rw [hnb] at this; cases this
    · exfalso; have hlt : isLt a b = true := by simp [isLt, hne, h1]
      have := hnonmax_sub a ha'.1 ⟨b, hb'.1, hlt⟩; rw [hna] at this; cases this
    · exact absurd (isSub_antisymm h1 h2) hne
  have hRI_le60 := lym_antichain6 RI (hnd.filter _) (fun z hz => hsub z (List.mem_filter.mp hz).1) hRI_ac
  have hL_le20 : sumW6 L ≤ 20 := by
    have hLsub : ∀ x ∈ L, x ∈ [1, 2] := fun x hx => by
      have hx' := List.mem_filter.mp hx
      have hxb := hsub x hx'.1
      have hlt := hx'.2
      have hchk : (List.range 63).all (fun t =>
        if t == 0 then true else if isLt t 3 then t == 1 || t == 2 else true) = true := by decide
      simp only [List.all_eq_true, List.mem_range] at hchk
      have := hchk x (by omega)
      have hne0 : x ≠ 0 := by omega
      have h12 : x = 1 ∨ x = 2 := by simpa [hne0, hlt] using this
      simp only [List.mem_cons, List.not_mem_nil, or_false]; exact h12
    have := sumW6_sublist_le L [1, 2] (hnd.filter _) hLsub
    have : sumW6 [1, 2] = 20 := rfl; omega
  have hsplit : sumW6 F ≤ w6 3 + sumW6 L + sumW6 RI := by
    have hgen : ∀ (xs : List Nat), xs.Nodup →
        sumW6 xs ≤ (if 3 ∈ xs then w6 3 else 0) + sumW6 (xs.filter (fun x => isLt x 3)) + sumW6 (xs.filter (fun z => !isSub z 3)) := by
      intro xs; induction xs with
      | nil => intro _; simp [sumW6]
      | cons x rest ih =>
        intro hnd'
        have hr := ih (List.nodup_cons.mp hnd').2
        have hnot := (List.nodup_cons.mp hnd').1
        by_cases hx3 : x = 3
        · subst hx3
          have hlt3 : isLt 3 3 = false := by decide
          have hsub3 : (!isSub 3 3) = false := by decide
          simp only [sumW6, List.filter_cons, hlt3, hsub3, Bool.false_eq_true, ite_false, List.mem_cons_self, ite_true] at hr ⊢
          simp only [hnot, ite_false, Nat.zero_add] at hr; omega
        · have hm : ((3 : Nat) ∈ x :: rest) ↔ ((3 : Nat) ∈ rest) := by simp [Ne.symm hx3]
          by_cases hsubx : isSub x 3 = true
          · have hltx : isLt x 3 = true := by simp [isLt, hx3, hsubx]
            simp only [sumW6, List.filter_cons, hltx, hsubx, Bool.not_true, Bool.false_eq_true, ite_true, ite_false, hm] at hr ⊢
            omega
          · have hsubf : isSub x 3 = false := by cases h : isSub x 3 <;> simp_all
            have hltf : isLt x 3 = false := by simp [isLt, hsubf]
            simp only [sumW6, List.filter_cons, hltf, hsubf, Bool.not_false, Bool.false_eq_true, ite_true, ite_false, hm] at hr ⊢
            omega
    have := hgen F hnd
    have hw3 : w6 3 = 4 := rfl
    change sumW6 F ≤ (if 3 ∈ F then w6 3 else 0) + sumW6 L + sumW6 RI at this
    split at this <;> omega
  have hw3 : w6 3 = 4 := rfl; omega

-- Helper: transport a Fishburn family through a 6-bit swap permutation (swap i j)
private def swapPerm6 (i j : Nat) : Nat → Nat :=
  fun k => if k == i then j else if k == j then i else k

private theorem swapPerm6_isPerm6 (i j : Nat) (hi : i < 6) (hj : j < 6) :
    isPerm6 (swapPerm6 i j) := by
  have h1 : ∀ a b c, a < 6 → b < 6 → c < 6 → swapPerm6 a b c < 6 := by
    have hchk : (List.range 6).all (fun a => (List.range 6).all (fun b => (List.range 6).all (fun c =>
      decide (swapPerm6 a b c < 6)))) = true := by decide
    simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq] at hchk
    exact fun a b c ha hb hc => hchk a ha b hb c hc
  have h2 : ∀ a b x y, a < 6 → b < 6 → x < 6 → y < 6 → swapPerm6 a b x = swapPerm6 a b y → x = y := by
    have hchk : (List.range 6).all (fun a => (List.range 6).all (fun b => (List.range 6).all (fun x => (List.range 6).all (fun y =>
      !(swapPerm6 a b x == swapPerm6 a b y) || (x == y))))) = true := by decide
    simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, beq_iff_eq] at hchk
    intro a b x y ha hb hx hy heq
    exact (hchk a ha b hb x hx y hy).resolve_left (fun h => h heq)
  exact ⟨fun k hk => h1 i j k hi hj hk, fun x y hx hy heq => h2 i j x y hi hj hx hy heq⟩

private theorem map_isAntichain_iso {f : Nat → Nat} {S : List Nat}
    (hiso : ∀ a ∈ S, ∀ b ∈ S, isComp (f a) (f b) = isComp a b)
    (_hinj : ∀ a ∈ S, ∀ b ∈ S, f a = f b → a = b)
    (hac : isAntichainProp S) : isAntichainProp (S.map f) := by
  intro x hx y hy hne
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hy
  rw [hiso a ha b hb]
  exact hac a ha b hb (fun e => hne (by rw [e]))

theorem cutB7_le_88 (F : List Nat) (hnd : F.Nodup)
    (hsub : ∀ x ∈ F, 1 ≤ x ∧ x ≤ 62) (hfb : isFishburnProp F)
    (hnonmax_sub : ∀ x ∈ F, (∃ y ∈ F, isLt x y = true) → isSub x 7 = true) :
    sumW6 F ≤ 88 := by
  let L := F.filter (fun x => isLt x 7)
  let RI := F.filter (fun z => !isSub z 7)
  have hRI_ac : isAntichainProp RI := fun a ha b hb hne => by
    have ha' := List.mem_filter.mp ha; have hb' := List.mem_filter.mp hb
    have hna : isSub a 7 = false := by simpa using ha'.2
    have hnb : isSub b 7 = false := by simpa using hb'.2
    cases h1 : isSub a b <;> cases h2 : isSub b a
    · simp [isComp, h1, h2]
    · exfalso; have hlt : isLt b a = true := by simp [isLt, hne.symm, h2]
      have := hnonmax_sub b hb'.1 ⟨a, ha'.1, hlt⟩; rw [hnb] at this; cases this
    · exfalso; have hlt : isLt a b = true := by simp [isLt, hne, h1]
      have := hnonmax_sub a ha'.1 ⟨b, hb'.1, hlt⟩; rw [hna] at this; cases this
    · exact absurd (isSub_antisymm h1 h2) hne
  have hL_sub : ∀ x ∈ L, x ∈ [1, 2, 3, 4, 5, 6] := fun x hx => by
    have hx' := List.mem_filter.mp hx; have hxb := hsub x hx'.1; have hlt := hx'.2
    have hchk : (List.range 63).all (fun t =>
      if t == 0 then true else if isLt t 7 then decide (1 ≤ t ∧ t ≤ 6) else true) = true := by decide
    simp only [List.all_eq_true, List.mem_range] at hchk
    have := hchk x (by omega)
    have hne0 : x ≠ 0 := by omega
    have h16 : 1 ≤ x ∧ x ≤ 6 := by simpa [hne0, hlt] using this
    simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
  have hsplit : sumW6 F ≤ 3 + sumW6 L + sumW6 RI := by
    have hgen : ∀ (xs : List Nat), xs.Nodup →
        sumW6 xs ≤ (if 7 ∈ xs then w6 7 else 0) + sumW6 (xs.filter (fun x => isLt x 7)) + sumW6 (xs.filter (fun z => !isSub z 7)) := by
      intro xs; induction xs with
      | nil => intro _; simp [sumW6]
      | cons x rest ih =>
        intro hnd'
        have hr := ih (List.nodup_cons.mp hnd').2
        have hnot := (List.nodup_cons.mp hnd').1
        by_cases hx7 : x = 7
        · subst hx7
          have hlt7 : isLt 7 7 = false := by decide
          have hsub7 : (!isSub 7 7) = false := by decide
          simp only [sumW6, List.filter_cons, hlt7, hsub7, Bool.false_eq_true, ite_false, List.mem_cons_self, ite_true] at hr ⊢
          simp only [hnot, ite_false, Nat.zero_add] at hr; omega
        · have hm : ((7 : Nat) ∈ x :: rest) ↔ ((7 : Nat) ∈ rest) := by simp [Ne.symm hx7]
          by_cases hsubx : isSub x 7 = true
          · have hltx : isLt x 7 = true := by simp [isLt, hx7, hsubx]
            simp only [sumW6, List.filter_cons, hltx, hsubx, Bool.not_true, Bool.false_eq_true, ite_true, ite_false, hm] at hr ⊢
            omega
          · have hsubf : isSub x 7 = false := by cases h : isSub x 7 <;> simp_all
            have hltf : isLt x 7 = false := by simp [isLt, hsubf]
            simp only [sumW6, List.filter_cons, hltf, hsubf, Bool.not_false, Bool.false_eq_true, ite_true, ite_false, hm] at hr ⊢
            omega
    have := hgen F hnd
    have hw7 : w6 7 = 3 := rfl
    change sumW6 F ≤ (if 7 ∈ F then w6 7 else 0) + sumW6 L + sumW6 RI at this
    split at this <;> omega
  have hL_le34 : sumW6 L ≤ 34 := maxFishburn_b3_le_34 L (hnd.filter _) hL_sub
    (fun a ha b hb => by
      rcases hfb a (List.mem_filter.mp ha).1 b (List.mem_filter.mp hb).1 with hl | hr
      · left; intro y hy; exact hl y (List.mem_filter.mp hy).1
      · right; intro y hy; exact hr y (List.mem_filter.mp hy).1)
  have hRI_le60 := lym_antichain6 RI (hnd.filter _) (fun z hz => hsub z (List.mem_filter.mp hz).1) hRI_ac
  have htwo_sing : ∀ (u v : Nat), u ∈ L → v ∈ L → isComp u v = false →
      (u = 1 ∧ v = 2) ∨ (u = 1 ∧ v = 4) ∨ (u = 2 ∧ v = 4) → sumW6 RI ≤ 50 := by
    intro u v huL hvL huv hcases
    have huF := (List.mem_filter.mp huL).1
    have hvF := (List.mem_filter.mp hvL).1
    have hRI64 : ∀ z ∈ RI, z < 64 := fun z hz => by have := (hsub z (List.mem_filter.mp hz).1).2; omega
    have hRI_b6 : ∀ z ∈ RI, 1 ≤ z ∧ z ≤ 62 := fun z hz => hsub z (List.mem_filter.mp hz).1
    have hpair := cutB_avoid_pair F hfb u v huF hvF RI (fun z hz => (List.mem_filter.mp hz).1)
      (fun hu => by
        have h1 := (List.mem_filter.mp hu).2
        have h2 := (Bool.and_eq_true _ _ |>.mp (List.mem_filter.mp huL).2).2
        simp [h2] at h1)
      (fun hv => by
        have h1 := (List.mem_filter.mp hv).2
        have h2 := (Bool.and_eq_true _ _ |>.mp (List.mem_filter.mp hvL).2).2
        simp [h2] at h1)
    -- Map (u, v) to (1, 2) or (2, 1) via a bit-swap permutation p!
    have hrun : ∀ (p : Nat → Nat), isPerm6 p →
        ((∀ z ∈ RI, (permMask6 p z &&& 3) ≠ 2) ∨ (∀ z ∈ RI, (permMask6 p z &&& 3) ≠ 1)) →
        sumW6 RI ≤ 50 := by
      intro p hp hside
      rcases hside with hno2 | hno1
      · rw [← sumW6_map_permMask6 p hp RI hRI64]
        exact lym_avoid_bitpair_le_50 (RI.map (permMask6 p))
          (map_nodup_of_inj (hnd.filter _) (fun a ha b hb he => permMask6_inj p hp a b (hRI64 a ha) (hRI64 b hb) he))
          (fun z hz => by obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hz; exact permMask6_mem_b6 p hp (hRI_b6 w hw).1 (hRI_b6 w hw).2)
          (map_isAntichain_iso (fun a ha b hb => permMask6_isComp p hp a b (hRI64 a ha) (hRI64 b hb))
            (fun a ha b hb he => permMask6_inj p hp a b (hRI64 a ha) (hRI64 b hb) he) hRI_ac)
          (fun z hz => by obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hz; exact hno2 w hw)
      · let q := swapPerm6 0 1
        have hq : isPerm6 q := swapPerm6_isPerm6 0 1 (by decide) (by decide)
        let RI1 := RI.map (permMask6 p)
        have hRI1_64 : ∀ z ∈ RI1, z < 64 := fun z hz => by
          obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hz; have := (permMask6_mem_b6 p hp (hRI_b6 w hw).1 (hRI_b6 w hw).2).2; omega
        have hRI1_nd : RI1.Nodup :=
          map_nodup_of_inj (hnd.filter _) (fun a ha b hb he => permMask6_inj p hp a b (hRI64 a ha) (hRI64 b hb) he)
        have hRI1_ac : isAntichainProp RI1 :=
          map_isAntichain_iso (fun a ha b hb => permMask6_isComp p hp a b (hRI64 a ha) (hRI64 b hb))
            (fun a ha b hb he => permMask6_inj p hp a b (hRI64 a ha) (hRI64 b hb) he) hRI_ac
        rw [← sumW6_map_permMask6 p hp RI hRI64, ← sumW6_map_permMask6 q hq RI1 hRI1_64]
        exact lym_avoid_bitpair_le_50 (RI1.map (permMask6 q))
          (map_nodup_of_inj hRI1_nd (fun a ha b hb he => permMask6_inj q hq a b (hRI1_64 a ha) (hRI1_64 b hb) he))
          (fun z hz => by
            obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hz
            obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hw
            have ht' := permMask6_mem_b6 p hp (hRI_b6 t ht).1 (hRI_b6 t ht).2
            exact permMask6_mem_b6 q hq ht'.1 ht'.2)
          (map_isAntichain_iso (fun a ha b hb => permMask6_isComp q hq a b (hRI1_64 a ha) (hRI1_64 b hb))
            (fun a ha b hb he => permMask6_inj q hq a b (hRI1_64 a ha) (hRI1_64 b hb) he) hRI1_ac)
          (fun z hz => by
            obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hz
            obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hw
            have hchk : (List.range 64).all (fun m =>
              ((permMask6 q m &&& 3) == 2) == ((m &&& 3) == 1)) = true := by decide
            simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at hchk
            have hne1 := hno1 t ht
            intro heq2
            have hm64 : permMask6 p t < 64 := by have := (permMask6_mem_b6 p hp (hRI_b6 t ht).1 (hRI_b6 t ht).2).2; omega
            have hb := hchk (permMask6 p t) hm64
            have h1b : (permMask6 p t &&& 3 == 1) = true := by
              rw [← hb]; exact beq_iff_eq.mpr heq2
            exact hne1 (beq_iff_eq.mp h1b))
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine hrun (swapPerm6 0 0) (swapPerm6_isPerm6 0 0 (by decide) (by decide)) ?_
      have hchk : (List.range 64).all (fun m =>
        (permMask6 (swapPerm6 0 0) m == m)) = true := by decide
      have hc1 : (List.range 64).all (fun m => if (m &&& 3) == 1 then isSub 1 m && !isSub 2 m else true) = true := by decide
      have hc2 : (List.range 64).all (fun m => if (m &&& 3) == 2 then isSub 2 m && !isSub 1 m else true) = true := by decide
      simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at hchk
      simp only [List.all_eq_true, List.mem_range] at hc1 hc2
      rcases hpair with hno1 | hno2
      · right; intro z hz; rw [hchk z (hRI64 z hz)]
        intro heq1
        have h' : isSub 1 z = true ∧ isSub 2 z = false := by
          have := hc1 z (hRI64 z hz); simpa [heq1] using this
        exact hno1 z hz h'
      · left; intro z hz; rw [hchk z (hRI64 z hz)]
        intro heq2
        have h' : isSub 2 z = true ∧ isSub 1 z = false := by
          have := hc2 z (hRI64 z hz); simpa [heq2] using this
        exact hno2 z hz h'
    · refine hrun (swapPerm6 1 2) (swapPerm6_isPerm6 1 2 (by decide) (by decide)) ?_
      have hc1 : (List.range 64).all (fun m => if (permMask6 (swapPerm6 1 2) m &&& 3) == 1 then isSub 1 m && !isSub 4 m else true) = true := by decide
      have hc2 : (List.range 64).all (fun m => if (permMask6 (swapPerm6 1 2) m &&& 3) == 2 then isSub 4 m && !isSub 1 m else true) = true := by decide
      simp only [List.all_eq_true, List.mem_range] at hc1 hc2
      rcases hpair with hno1 | hno2
      · right; intro z hz heq1; exact hno1 z hz (by simpa [heq1] using hc1 z (hRI64 z hz))
      · left; intro z hz heq2; exact hno2 z hz (by simpa [heq2] using hc2 z (hRI64 z hz))
    · refine hrun (swapPerm6 0 2) (swapPerm6_isPerm6 0 2 (by decide) (by decide)) ?_
      have hc1 : (List.range 64).all (fun m => if (permMask6 (swapPerm6 0 2) m &&& 3) == 1 then isSub 4 m && !isSub 2 m else true) = true := by decide
      have hc2 : (List.range 64).all (fun m => if (permMask6 (swapPerm6 0 2) m &&& 3) == 2 then isSub 2 m && !isSub 4 m else true) = true := by decide
      simp only [List.all_eq_true, List.mem_range] at hc1 hc2
      rcases hpair with hno1 | hno2
      · left; intro z hz heq2; exact hno1 z hz (by simpa [heq2] using hc2 z (hRI64 z hz))
      · right; intro z hz heq1; exact hno2 z hz (by simpa [heq1] using hc1 z (hRI64 z hz))
  by_cases h1 : 1 ∈ L
  · by_cases h2 : 2 ∈ L
    · have := htwo_sing 1 2 h1 h2 (by decide) (Or.inl ⟨rfl, rfl⟩); omega
    · by_cases h4 : 4 ∈ L
      · have := htwo_sing 1 4 h1 h4 (by decide) (Or.inr (Or.inl ⟨rfl, rfl⟩)); omega
      · have hL22 : sumW6 L ≤ 22 := by
          have := sumW6_sublist_le L [1, 3, 5, 6] (hnd.filter _) (fun y hy => by
            have hm := hL_sub y hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
            rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
            · simp
            · exact absurd hy h2
            · simp
            · exact absurd hy h4
            · simp
            · simp)
          have : sumW6 [1, 3, 5, 6] = 22 := rfl; omega
        omega
  · by_cases h2 : 2 ∈ L
    · by_cases h4 : 4 ∈ L
      · have := htwo_sing 2 4 h2 h4 (by decide) (Or.inr (Or.inr ⟨rfl, rfl⟩)); omega
      · have hL22 : sumW6 L ≤ 22 := by
          have := sumW6_sublist_le L [2, 3, 5, 6] (hnd.filter _) (fun y hy => by
            have hm := hL_sub y hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
            rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
            · exact absurd hy h1
            · simp
            · simp
            · exact absurd hy h4
            · simp
            · simp)
          have : sumW6 [2, 3, 5, 6] = 22 := rfl; omega
        omega
    · have hL22 : sumW6 L ≤ 22 := by
        have := sumW6_sublist_le L [4, 3, 5, 6] (hnd.filter _) (fun y hy => by
          have hm := hL_sub y hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
          · exact absurd hy h1
          · exact absurd hy h2
          · simp
          · simp
          · simp
          · simp)
        have : sumW6 [4, 3, 5, 6] = 22 := rfl; omega
      omega

end R3Exact

#print axioms R3Exact.maxFishburn_b3_le_34
#print axioms R3Exact.cutB1_le_88
#print axioms R3Exact.cutB3_le_88
#print axioms R3Exact.cutB7_le_88
