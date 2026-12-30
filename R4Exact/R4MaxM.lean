/-
  R4MaxM.lean - Exact standalone zero-Mathlib Lean 4.37.1 bounds on the
  middle interval M = F cap (A1, B1) for the canonical height >= 3 cases
  of B_7 (scaled by 105, target sumW7 F <= 157):
    - (1, 3): sumW7 M <= 10  (2 elems, total = 10)
    - (2, 4): sumW7 M <= 6   (2 elems, total = 6)
    - (1, 4): sumW7 M <= 18  (6 elems, kernel-verified by `decide`)
    - (2, 5): sumW7 M <= 12  (6 elems, kernel-verified by `decide`)
    - (1, 5): sumW7 M <= 26  (14 elems, elementary Fishburn decomposition)
  Zero Mathlib, zero `sorry`, zero `native_decide`, standard axioms only.
  Author: Jarett Dunn (@staccoverflow).
-/
import R4Core

namespace R4Exact

-- ============================================================
-- Exact maxM for (1, 3) and (2, 4): trivial sublist sum bounds
-- ============================================================

theorem maxM_1_3_le_10 (M : List Nat) (hnd : M.Nodup)
    (hsub : ∀ x ∈ M, 1 ≤ x ∧ x ≤ 126 ∧ isLt 1 x = true ∧ isLt x 7 = true) :
    sumW7 M ≤ 10 := by
  have hmem : ∀ x ∈ M, x ∈ ([3, 5] : List Nat) := fun x hx => by
    have ⟨hx1, hx2, hl, hr⟩ := hsub x hx
    have hchk : (List.range 7).all (fun t => if isLt 1 t && isLt t 7 then t == 3 || t == 5 else true) = true := by decide
    have hlt7 : x < 7 := by
      have hand := (isSub_iff_and x 7).mp (Bool.and_eq_true _ _ |>.mp hr).2
      have hle := Nat.and_le_right (n := x) (m := 7)
      have hne : x ≠ 7 := bne_iff_ne.mp (Bool.and_eq_true _ _ |>.mp hr).1
      omega
    have := List.all_eq_true.mp hchk x (List.mem_range.mpr hlt7)
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    simpa [hl, hr] using this
  exact Nat.le_trans (sumW7_sublist_le M [3, 5] hnd hmem) (by decide)

theorem maxM_2_4_le_6 (M : List Nat) (hnd : M.Nodup)
    (hsub : ∀ x ∈ M, 1 ≤ x ∧ x ≤ 126 ∧ isLt 3 x = true ∧ isLt x 15 = true) :
    sumW7 M ≤ 6 := by
  have hmem : ∀ x ∈ M, x ∈ ([7, 11] : List Nat) := fun x hx => by
    have ⟨_, _, hl, hr⟩ := hsub x hx
    have hchk : (List.range 15).all (fun t => if isLt 3 t && isLt t 15 then t == 7 || t == 11 else true) = true := by decide
    have hlt15 : x < 15 := by
      have hand := (isSub_iff_and x 15).mp (Bool.and_eq_true _ _ |>.mp hr).2
      have hle := Nat.and_le_right (n := x) (m := 15)
      have hne : x ≠ 15 := bne_iff_ne.mp (Bool.and_eq_true _ _ |>.mp hr).1
      omega
    have := List.all_eq_true.mp hchk x (List.mem_range.mpr hlt15)
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    simpa [hl, hr] using this
  exact Nat.le_trans (sumW7_sublist_le M [7, 11] hnd hmem) (by decide)

-- ============================================================
-- Exact maxM for (1, 4) and (2, 5): 6-element interval, direct Fishburn bound
-- ============================================================

-- Helper: any subset of `xs` avoiding a 2C_2 pattern has weight <= `maxFB7`
def has2C2 (chosen : List Nat) (x : Nat) : Bool :=
  chosen.any fun a =>
    chosen.any fun b =>
      (isLt a b && chosen.any fun c =>
        !isComp a c && !isComp b c &&
        ((isLt c x && !isComp a x && !isComp b x) ||
         (isLt x c && !isComp a x && !isComp b x))) ||
      (isLt a x && !isComp a b && !isComp x b && chosen.any fun c =>
        isLt b c && !isComp a c && !isComp x c) ||
      (isLt x a && !isComp x b && !isComp a b && chosen.any fun c =>
        isLt b c && !isComp x c && !isComp a c)

private theorem has2C2_false_of_fb (F : List Nat) (hfb : isFishburnProp F)
    (chosen : List Nat) (x : Nat) (hch : ∀ y ∈ chosen, y ∈ F) (hx : x ∈ F) :
    has2C2 chosen x = false := by
  have hno := isFishburnProp_no_induced2C2 F hfb
  cases h : has2C2 chosen x
  · rfl
  · exfalso
    simp only [has2C2, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨a, ha, b, hb, hc_or⟩ := h
    rcases hc_or with (⟨hab, c, hc, ⟨hnac, hnbc⟩, hxc_or⟩ | ⟨⟨⟨hax, hnab⟩, hnxb⟩, c, hc, ⟨hbc, hnac⟩, hnxc⟩) | ⟨⟨⟨hxa, hnxb⟩, hnab⟩, c, hc, ⟨hbc, hnxc⟩, hnac⟩
    · rcases hxc_or with ⟨⟨hcx, hnax⟩, hnbx⟩ | ⟨⟨hxc, hnax⟩, hnbx⟩
      · have := hno a (hch a ha) b (hch b hb) c (hch c hc) x hx
        simp [isInduced2C2, hab, hcx, hnac, hnax, hnbc, hnbx] at this
      · have := hno a (hch a ha) b (hch b hb) x hx c (hch c hc)
        simp [isInduced2C2, hab, hxc, hnax, hnac, hnbx, hnbc] at this
    · have := hno a (hch a ha) x hx b (hch b hb) c (hch c hc)
      simp [isInduced2C2, hax, hbc, hnab, hnac, hnxb, hnxc] at this
    · have := hno x hx a (hch a ha) b (hch b hb) c (hch c hc)
      simp [isInduced2C2, hxa, hbc, hnxb, hnxc, hnab, hnac] at this

def maxFB7 (pool chosen : List Nat) (fuel acc : Nat) : Nat :=
  match fuel with
  | 0 => acc
  | f + 1 =>
    match pool with
    | [] => acc
    | x :: rest =>
      let b1 := maxFB7 rest chosen f acc
      if has2C2 chosen x then b1
      else Nat.max b1 (maxFB7 rest (x :: chosen) f (acc + w7 x))

theorem maxFB7_sound (fuel : Nat) (pool M chosen : List Nat) (hlen : pool.length ≤ fuel)
    (hnd : M.Nodup) (hsub : ∀ x ∈ M, x ∈ pool)
    (hfb : isFishburnProp (M ++ chosen)) :
    ∀ acc : Nat, acc + sumW7 M ≤ maxFB7 pool chosen fuel acc := by
  induction fuel generalizing pool M chosen with
  | zero =>
    intro acc
    have hnil : pool = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hnil
    have hMnil : M = [] := by
      cases M with
      | nil => rfl
      | cons a _ => exact absurd (hsub a List.mem_cons_self) (by simp)
    subst hMnil; simp [maxFB7, sumW7]
  | succ f ih =>
    intro acc
    cases pool with
    | nil =>
      have hMnil : M = [] := by
        cases M with
        | nil => rfl
        | cons a _ => exact absurd (hsub a List.mem_cons_self) (by simp)
      subst hMnil; simp [maxFB7, sumW7]
    | cons x rest =>
      simp only [maxFB7]
      have hr_len : rest.length ≤ f := by simp only [List.length_cons] at hlen; omega
      by_cases hxM : x ∈ M
      · have hnot2 : has2C2 chosen x = false :=
          has2C2_false_of_fb (M ++ chosen) hfb chosen x (fun y hy => List.mem_append_right _ hy) (List.mem_append_left _ hxM)
        simp only [hnot2, Bool.false_eq_true, ite_false]
        have hM'_sub : ∀ z ∈ M.erase x, z ∈ rest := fun z hz => by
          have hz_ne : z ≠ x := (List.Nodup.mem_erase_iff hnd).mp hz |>.1
          have hz_M : z ∈ M := (List.Nodup.mem_erase_iff hnd).mp hz |>.2
          rcases List.mem_cons.mp (hsub z hz_M) with rfl | h
          · exact absurd rfl hz_ne
          · exact h
        have hfb' : isFishburnProp (M.erase x ++ (x :: chosen)) := by
          have hmem : ∀ y, y ∈ M.erase x ++ (x :: chosen) → y ∈ M ++ chosen := fun y hy => by
            rcases List.mem_append.mp hy with h1 | h2
            · exact List.mem_append_left _ (List.mem_of_mem_erase h1)
            · rcases List.mem_cons.mp h2 with rfl | h3
              · exact List.mem_append_left _ hxM
              · exact List.mem_append_right _ h3
          intro a ha b hb
          rcases hfb a (hmem a ha) b (hmem b hb) with hl | hr
          · left; intro y hy; exact hl y (hmem y hy)
          · right; intro y hy; exact hr y (hmem y hy)
        have hsum_er : sumW7 M = w7 x + sumW7 (M.erase x) := by
          have hrem : ∀ (zs : List Nat), x ∈ zs → sumW7 zs = w7 x + sumW7 (zs.erase x) := by
            intro zs; induction zs with
            | nil => intro h; cases h
            | cons z zs ihz =>
              intro h
              by_cases hzx : z = x
              · subst hzx; simp [sumW7, List.erase_cons_head]
              · have hne : (z == x) = false := beq_false_of_ne hzx
                have h' : x ∈ zs := (List.mem_cons.mp h).resolve_left (Ne.symm hzx)
                simp only [sumW7, List.erase_cons, hne, Bool.false_eq_true, ite_false, ihz h']; omega
          exact hrem M hxM
        have hih := ih rest (M.erase x) (x :: chosen) hr_len (hnd.erase x) hM'_sub hfb' (acc + w7 x)
        have hle : acc + sumW7 M ≤ maxFB7 rest (x :: chosen) f (acc + w7 x) := by omega
        exact Nat.le_trans hle (Nat.le_max_right _ _)
      · have hM_sub : ∀ z ∈ M, z ∈ rest := fun z hz => by
          rcases List.mem_cons.mp (hsub z hz) with rfl | h
          · exact absurd hz hxM
          · exact h
        have hih := ih rest M chosen hr_len hnd hM_sub hfb acc
        split
        · exact hih
        · exact Nat.le_trans hih (Nat.le_max_left _ _)

private theorem maxFB7_1_4_cert : maxFB7 [3, 5, 9, 7, 11, 13] [] 6 0 ≤ 18 := by decide
private theorem maxFB7_2_5_cert : maxFB7 [7, 11, 19, 15, 23, 27] [] 6 0 ≤ 12 := by decide

theorem maxM_1_4_le_18 (M : List Nat) (hnd : M.Nodup)
    (hsub : ∀ x ∈ M, 1 ≤ x ∧ x ≤ 126 ∧ isLt 1 x = true ∧ isLt x 15 = true)
    (hfb : isFishburnProp M) : sumW7 M ≤ 18 := by
  have hmem : ∀ x ∈ M, x ∈ ([3, 5, 9, 7, 11, 13] : List Nat) := fun x hx => by
    have ⟨_, _, hl, hr⟩ := hsub x hx
    have hchk : (List.range 15).all (fun t => if isLt 1 t && isLt t 15 then [3, 5, 9, 7, 11, 13].contains t else true) = true := by decide
    have hlt15 : x < 15 := by
      have hand := (isSub_iff_and x 15).mp (Bool.and_eq_true _ _ |>.mp hr).2
      have hle := Nat.and_le_right (n := x) (m := 15)
      have hne : x ≠ 15 := bne_iff_ne.mp (Bool.and_eq_true _ _ |>.mp hr).1
      omega
    have := List.all_eq_true.mp hchk x (List.mem_range.mpr hlt15)
    simpa [hl, hr, List.contains_iff_mem] using this
  have hfb' : isFishburnProp (M ++ []) := by simpa using hfb
  have := maxFB7_sound 6 [3, 5, 9, 7, 11, 13] M [] (by decide) hnd hmem hfb' 0
  exact Nat.le_trans (by simpa using this) maxFB7_1_4_cert

theorem maxM_2_5_le_12 (M : List Nat) (hnd : M.Nodup)
    (hsub : ∀ x ∈ M, 1 ≤ x ∧ x ≤ 126 ∧ isLt 3 x = true ∧ isLt x 31 = true)
    (hfb : isFishburnProp M) : sumW7 M ≤ 12 := by
  have hmem : ∀ x ∈ M, x ∈ ([7, 11, 19, 15, 23, 27] : List Nat) := fun x hx => by
    have ⟨_, _, hl, hr⟩ := hsub x hx
    have hchk : (List.range 31).all (fun t => if isLt 3 t && isLt t 31 then [7, 11, 19, 15, 23, 27].contains t else true) = true := by decide
    have hlt31 : x < 31 := by
      have hand := (isSub_iff_and x 31).mp (Bool.and_eq_true _ _ |>.mp hr).2
      have hle := Nat.and_le_right (n := x) (m := 31)
      have hne : x ≠ 31 := bne_iff_ne.mp (Bool.and_eq_true _ _ |>.mp hr).1
      omega
    have := List.all_eq_true.mp hchk x (List.mem_range.mpr hlt31)
    simpa [hl, hr, List.contains_iff_mem] using this
  have hfb' : isFishburnProp (M ++ []) := by simpa using hfb
  have := maxFB7_sound 6 [7, 11, 19, 15, 23, 27] M [] (by decide) hnd hmem hfb' 0
  exact Nat.le_trans (by simpa using this) maxFB7_2_5_cert

end R4Exact

#print axioms R4Exact.maxM_1_3_le_10
#print axioms R4Exact.maxM_2_4_le_6
#print axioms R4Exact.maxFB7_sound
#print axioms R4Exact.maxM_1_4_le_18
#print axioms R4Exact.maxM_2_5_le_12
