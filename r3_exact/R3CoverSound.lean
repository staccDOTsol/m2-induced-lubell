/-
  R3CoverSound.lean - Complete kernel-verified antichain enumeration & soundness
  theorem (`checkACCover_sound`, `checkACCoverUnion_sound`), proving every valid
  LYM-hard antichain N for all 7 families (h2_13, h2_14, h2_15, ab_13, ab_24,
  ab_14, ab_15) is covered up to stabilizer permutation by the certified orbit tables.
  Zero Mathlib, zero `sorry`, zero `native_decide`, standard axioms only.
  Author: Jarett Dunn (@staccoverflow).
-/
import R3Core
import R3OrbitCover
import R3SmallOrbitCover

namespace R3Exact

def sameSet (A B : List Nat) : Bool :=
  A.all (fun x => B.contains x) && B.all (fun x => A.contains x)

theorem sameSet_iff {A B : List Nat} :
    sameSet A B = true ↔ (∀ x, x ∈ A ↔ x ∈ B) := by
  simp only [sameSet, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem]
  exact ⟨fun ⟨h1, h2⟩ x => ⟨h1 x, h2 x⟩, fun h => ⟨fun x hx => (h x).mp hx, fun x hx => (h x).mpr hx⟩⟩

-- Fuel-indexed structural checker (reduces instantly in `by decide`!)
def checkACCoverF (cap : Nat) (table : List (List Nat)) : Nat → List Nat → List Nat → Bool
  | 0, base, avail =>
    if sumW6 base + sumW6 avail ≤ cap then true
    else match avail with
      | [] => table.any (fun row => sameSet base row)
      | _ :: _ => false
  | n + 1, base, avail =>
    if sumW6 base + sumW6 avail ≤ cap then true
    else match avail with
      | [] => table.any (fun row => sameSet base row)
      | x :: rest =>
        checkACCoverF cap table n (x :: base) (rest.filter (fun y => !isComp x y)) &&
        checkACCoverF cap table n base rest

theorem checkACCoverF_sound (cap : Nat) (table : List (List Nat)) :
    ∀ (fuel : Nat) (avail base S : List Nat),
      avail.length ≤ fuel →
      checkACCoverF cap table fuel base avail = true →
      S.Nodup →
      (∀ y ∈ S, y ∈ avail) →
      (∀ y ∈ S, y ∉ base) →
      isAntichainProp (base ++ S) →
      sumW6 (base ++ S) ≤ cap ∨ ∃ row ∈ table, ∀ z, z ∈ (base ++ S) ↔ z ∈ row
  | 0, avail, base, S, hlen, hok, _, hsub, _, _ => by
    have hAnil : avail = [] := by
      cases avail with
      | nil => rfl
      | cons _ _ => simp at hlen
    subst hAnil
    have hSnil : S = [] := by
      cases S with
      | nil => rfl
      | cons y _ => exact absurd (hsub y List.mem_cons_self) (by simp)
    subst hSnil
    simp only [checkACCoverF, sumW6, Nat.add_zero] at hok
    by_cases hle : sumW6 base ≤ cap
    · left; simpa using hle
    · right
      simp only [hle, ↓reduceIte, List.any_eq_true] at hok
      obtain ⟨row, hrowM, hss⟩ := hok
      exact ⟨row, hrowM, by simpa using sameSet_iff.mp hss⟩
  | n + 1, [], base, S, _, hok, _, hsub, _, _ => by
    have hSnil : S = [] := by
      cases S with
      | nil => rfl
      | cons y _ => exact absurd (hsub y List.mem_cons_self) (by simp)
    subst hSnil
    simp only [checkACCoverF, sumW6, Nat.add_zero] at hok
    by_cases hle : sumW6 base ≤ cap
    · left; simpa using hle
    · right
      simp only [hle, ↓reduceIte, List.any_eq_true] at hok
      obtain ⟨row, hrowM, hss⟩ := hok
      exact ⟨row, hrowM, by simpa using sameSet_iff.mp hss⟩
  | n + 1, x :: rest, base, S, hlen, hok, hndS, hsub, hdisj, hac => by
    have hrest_len : rest.length ≤ n := by simp at hlen; omega
    have hfilt_len : (rest.filter (fun y => !isComp x y)).length ≤ n :=
      Nat.le_trans (List.length_filter_le _ _) hrest_len
    by_cases hle : sumW6 base + sumW6 (x :: rest) ≤ cap
    · left
      have hS_le : sumW6 S ≤ sumW6 (x :: rest) := sumW6_sublist_le S (x :: rest) hndS hsub
      rw [sumW6_append]; omega
    · simp only [checkACCoverF, hle, ↓reduceIte, Bool.and_eq_true] at hok
      obtain ⟨hok_in, hok_out⟩ := hok
      by_cases hxS : x ∈ S
      · let S' := S.erase x
        have hndS' : S'.Nodup := hndS.erase x
        have hsub' : ∀ y ∈ S', y ∈ rest.filter (fun z => !isComp x z) := by
          intro y hy
          have hne : y ≠ x := ((List.Nodup.mem_erase_iff hndS).mp hy).1
          have hyS : y ∈ S := List.mem_of_mem_erase hy
          have hyRest : y ∈ rest := (List.mem_cons.mp (hsub y hyS)).resolve_left hne
          have hnc : isComp x y = false :=
            hac x (List.mem_append_right _ hxS) y (List.mem_append_right _ hyS) hne.symm
          exact List.mem_filter.mpr ⟨hyRest, by simp [hnc]⟩
        have hdisj' : ∀ y ∈ S', y ∉ x :: base := by
          intro y hy hm
          have hne : y ≠ x := ((List.Nodup.mem_erase_iff hndS).mp hy).1
          have hyS : y ∈ S := List.mem_of_mem_erase hy
          rcases List.mem_cons.mp hm with rfl | hb
          · exact hne rfl
          · exact hdisj y hyS hb
        have hmem_iff : ∀ z, z ∈ (x :: base) ++ S' ↔ z ∈ base ++ S := by
          intro z; constructor
          · intro hz
            rcases List.mem_append.mp hz with hzb | hzs
            · rcases List.mem_cons.mp hzb with rfl | hzb'
              · exact List.mem_append_right _ hxS
              · exact List.mem_append_left _ hzb'
            · exact List.mem_append_right _ (List.mem_of_mem_erase hzs)
          · intro hz
            rcases List.mem_append.mp hz with hzb | hzs
            · exact List.mem_append_left _ (List.mem_cons_of_mem x hzb)
            · by_cases hzx : z = x
              · subst hzx; exact List.mem_append_left _ List.mem_cons_self
              · exact List.mem_append_right _ ((List.mem_erase_of_ne hzx).mpr hzs)
        have hac' : isAntichainProp ((x :: base) ++ S') := fun a ha b hb hne =>
          hac a ((hmem_iff a).mp ha) b ((hmem_iff b).mp hb) hne
        have hres := checkACCoverF_sound cap table n (rest.filter (fun z => !isComp x z)) (x :: base) S'
          hfilt_len hok_in hndS' hsub' hdisj' hac'
        have hw_eq : sumW6 ((x :: base) ++ S') = sumW6 (base ++ S) := by
          rw [sumW6_append, sumW6_append]
          have her := sumW6_erase S x hxS
          simp only [sumW6, S']; omega
        rcases hres with hcap | ⟨row, hrowM, hrowIff⟩
        · left; omega
        · right; exact ⟨row, hrowM, fun z => (hmem_iff z).symm.trans (hrowIff z)⟩
      · have hsub' : ∀ y ∈ S, y ∈ rest := fun y hy =>
          (List.mem_cons.mp (hsub y hy)).resolve_left (fun e => hxS (e ▸ hy))
        exact checkACCoverF_sound cap table n rest base S hrest_len hok_out hndS hsub' hdisj hac

-- Union-filtered fuel-indexed structural checker
def orSubA1 (A1 : Nat) (L : List Nat) : Nat :=
  L.foldl (fun a x => if isSub x A1 then a ||| x else a) 0

def checkACCoverUnionF (cap A1 : Nat) (table : List (List Nat)) : Nat → List Nat → List Nat → Bool
  | 0, base, avail =>
    if sumW6 base + sumW6 avail ≤ cap then true
    else if (orSubA1 A1 base ||| orSubA1 A1 avail) != A1 then true
    else match avail with
      | [] => table.any (fun row => sameSet base row)
      | _ :: _ => false
  | n + 1, base, avail =>
    if sumW6 base + sumW6 avail ≤ cap then true
    else if (orSubA1 A1 base ||| orSubA1 A1 avail) != A1 then true
    else match avail with
      | [] => table.any (fun row => sameSet base row)
      | x :: rest =>
        checkACCoverUnionF cap A1 table n (x :: base) (rest.filter (fun y => !isComp x y)) &&
        checkACCoverUnionF cap A1 table n base rest

private theorem bit_or_fold_sub (A1 : Nat) :
    ∀ (L : List Nat) (acc : Nat),
      isSub acc A1 = true →
      isSub (L.foldl (fun a x => if isSub x A1 then a ||| x else a) acc) A1 = true
  | [], _, hacc => hacc
  | x :: xs, acc, hacc => by
    apply bit_or_fold_sub A1 xs
    by_cases hx : isSub x A1 = true
    · simp only [hx, ↓reduceIte, isSub_iff_and] at hacc ⊢
      have hxa := (isSub_iff_and x A1).mp hx
      apply Nat.eq_of_testBit_eq; intro k
      have ha := congrArg (fun z => z.testBit k) hacc
      have hxb := congrArg (fun z => z.testBit k) hxa
      simp only [Nat.testBit_and, Nat.testBit_or] at ha hxb ⊢
      cases h1 : acc.testBit k <;> cases h2 : x.testBit k <;> cases h3 : A1.testBit k <;> simp_all
    · simp [hx, hacc]

private theorem testBit_foldl_or_sub (A1 k : Nat) :
    ∀ (L : List Nat) (acc : Nat),
      (L.foldl (fun a x => if isSub x A1 then a ||| x else a) acc).testBit k =
      (acc.testBit k || L.any (fun x => isSub x A1 && x.testBit k))
  | [], acc => by simp
  | x :: xs, acc => by
    simp only [List.foldl_cons, List.any_cons]
    rw [testBit_foldl_or_sub A1 k xs]
    by_cases hx : isSub x A1 = true
    · simp [hx, Nat.testBit_or, Bool.or_assoc]
    · simp [hx]

theorem orSubA1_ne_implies (A1 : Nat) (base avail S : List Nat)
    (hsub : ∀ y ∈ S, y ∈ avail)
    (hne : (orSubA1 A1 base ||| orSubA1 A1 avail) ≠ A1) :
    orSubA1 A1 (base ++ S) ≠ A1 := by
  intro heq
  apply hne
  have hsubBA : ∀ k, (orSubA1 A1 base ||| orSubA1 A1 avail).testBit k = true → A1.testBit k = true := by
    intro k hk
    have hb := bit_or_fold_sub A1 base 0 (by simp [isSub])
    have ha := bit_or_fold_sub A1 avail 0 (by simp [isSub])
    rw [isSub_iff_and] at hb ha
    have hbk := congrArg (fun z => z.testBit k) hb
    have hak := congrArg (fun z => z.testBit k) ha
    simp only [Nat.testBit_and] at hbk hak
    simp only [Nat.testBit_or, orSubA1] at hk ⊢
    cases h1 : (base.foldl (fun a x => if isSub x A1 then a ||| x else a) 0).testBit k <;>
    cases h2 : (avail.foldl (fun a x => if isSub x A1 then a ||| x else a) 0).testBit k <;>
    cases h3 : A1.testBit k <;> simp_all
  apply Nat.eq_of_testBit_eq; intro k
  cases hA : A1.testBit k
  · cases hL : (orSubA1 A1 base ||| orSubA1 A1 avail).testBit k
    · rfl
    · have := hsubBA k hL; rw [hA] at this; exact absurd this (by decide)
  · have hBS := congrArg (fun z => z.testBit k) heq
    rw [hA, orSubA1, testBit_foldl_or_sub] at hBS
    simp only [Nat.zero_testBit, Bool.false_or, List.any_eq_true, List.mem_append,
               Bool.and_eq_true] at hBS
    obtain ⟨z, hz, hzSub, hzBit⟩ := hBS
    simp only [Nat.testBit_or, orSubA1, testBit_foldl_or_sub, Nat.zero_testBit, Bool.false_or,
               Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true]
    rcases hz with hzb | hzs
    · left; exact ⟨z, hzb, hzSub, hzBit⟩
    · right; exact ⟨z, hsub z hzs, hzSub, hzBit⟩

theorem checkACCoverUnionF_sound (cap A1 : Nat) (table : List (List Nat)) :
    ∀ (fuel : Nat) (avail base S : List Nat),
      avail.length ≤ fuel →
      checkACCoverUnionF cap A1 table fuel base avail = true →
      S.Nodup →
      (∀ y ∈ S, y ∈ avail) →
      (∀ y ∈ S, y ∉ base) →
      isAntichainProp (base ++ S) →
      orSubA1 A1 (base ++ S) = A1 →
      sumW6 (base ++ S) ≤ cap ∨ ∃ row ∈ table, ∀ z, z ∈ (base ++ S) ↔ z ∈ row
  | 0, avail, base, S, hlen, hok, _, hsub, _, _, hU => by
    have hAnil : avail = [] := by
      cases avail with | nil => rfl | cons _ _ => simp at hlen
    subst hAnil
    have hSnil : S = [] := by
      cases S with | nil => rfl | cons y _ => exact absurd (hsub y List.mem_cons_self) (by simp)
    subst hSnil
    simp only [checkACCoverUnionF, sumW6, Nat.add_zero] at hok
    by_cases hle : sumW6 base ≤ cap
    · left; simpa using hle
    · have hU' : (orSubA1 A1 base ||| orSubA1 A1 []) = A1 := by
        have h0 : orSubA1 A1 [] = 0 := rfl
        rw [h0, Nat.or_zero]; simpa using hU
      have hne : ((orSubA1 A1 base ||| orSubA1 A1 []) != A1) = false := by
        simp [hU']
      simp only [hle, ↓reduceIte, hne, Bool.false_eq_true, List.any_eq_true] at hok
      obtain ⟨row, hrowM, hss⟩ := hok
      exact Or.inr ⟨row, hrowM, by simpa using sameSet_iff.mp hss⟩
  | n + 1, [], base, S, _, hok, _, hsub, _, _, hU => by
    have hSnil : S = [] := by
      cases S with | nil => rfl | cons y _ => exact absurd (hsub y List.mem_cons_self) (by simp)
    subst hSnil
    simp only [checkACCoverUnionF, sumW6, Nat.add_zero] at hok
    by_cases hle : sumW6 base ≤ cap
    · left; simpa using hle
    · have hU' : (orSubA1 A1 base ||| orSubA1 A1 []) = A1 := by
        have h0 : orSubA1 A1 [] = 0 := rfl
        rw [h0, Nat.or_zero]; simpa using hU
      have hne : ((orSubA1 A1 base ||| orSubA1 A1 []) != A1) = false := by
        simp [hU']
      simp only [hle, ↓reduceIte, hne, Bool.false_eq_true, List.any_eq_true] at hok
      obtain ⟨row, hrowM, hss⟩ := hok
      exact Or.inr ⟨row, hrowM, by simpa using sameSet_iff.mp hss⟩
  | n + 1, x :: rest, base, S, hlen, hok, hndS, hsub, hdisj, hac, hU => by
    have hrest_len : rest.length ≤ n := by simp at hlen; omega
    have hfilt_len : (rest.filter (fun y => !isComp x y)).length ≤ n :=
      Nat.le_trans (List.length_filter_le _ _) hrest_len
    by_cases hle : sumW6 base + sumW6 (x :: rest) ≤ cap
    · left
      have hS_le : sumW6 S ≤ sumW6 (x :: rest) := sumW6_sublist_le S (x :: rest) hndS hsub
      rw [sumW6_append]; omega
    · simp only [checkACCoverUnionF, hle, ↓reduceIte] at hok
      by_cases hUne : ((orSubA1 A1 base ||| orSubA1 A1 (x :: rest)) != A1) = true
      · exfalso
        exact orSubA1_ne_implies A1 base (x :: rest) S hsub (bne_iff_ne.mp hUne) hU
      · have hUfalse : ((orSubA1 A1 base ||| orSubA1 A1 (x :: rest)) != A1) = false := by
          cases h : ((orSubA1 A1 base ||| orSubA1 A1 (x :: rest)) != A1)
          · rfl
          · exact absurd h hUne
        simp only [hUfalse, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hok
        obtain ⟨hok_in, hok_out⟩ := hok
        by_cases hxS : x ∈ S
        · let S' := S.erase x
          have hndS' : S'.Nodup := hndS.erase x
          have hsub' : ∀ y ∈ S', y ∈ rest.filter (fun z => !isComp x z) := by
            intro y hy
            have hne : y ≠ x := ((List.Nodup.mem_erase_iff hndS).mp hy).1
            have hyS : y ∈ S := List.mem_of_mem_erase hy
            have hyRest : y ∈ rest := (List.mem_cons.mp (hsub y hyS)).resolve_left hne
            have hnc : isComp x y = false :=
              hac x (List.mem_append_right _ hxS) y (List.mem_append_right _ hyS) hne.symm
            exact List.mem_filter.mpr ⟨hyRest, by simp [hnc]⟩
          have hdisj' : ∀ y ∈ S', y ∉ x :: base := by
            intro y hy hm
            have hne : y ≠ x := ((List.Nodup.mem_erase_iff hndS).mp hy).1
            have hyS : y ∈ S := List.mem_of_mem_erase hy
            rcases List.mem_cons.mp hm with rfl | hb
            · exact hne rfl
            · exact hdisj y hyS hb
          have hmem_iff : ∀ z, z ∈ (x :: base) ++ S' ↔ z ∈ base ++ S := by
            intro z; constructor
            · intro hz
              rcases List.mem_append.mp hz with hzb | hzs
              · rcases List.mem_cons.mp hzb with rfl | hzb'
                · exact List.mem_append_right _ hxS
                · exact List.mem_append_left _ hzb'
              · exact List.mem_append_right _ (List.mem_of_mem_erase hzs)
            · intro hz
              rcases List.mem_append.mp hz with hzb | hzs
              · exact List.mem_append_left _ (List.mem_cons_of_mem x hzb)
              · by_cases hzx : z = x
                · subst hzx; exact List.mem_append_left _ List.mem_cons_self
                · exact List.mem_append_right _ ((List.mem_erase_of_ne hzx).mpr hzs)
          have hac' : isAntichainProp ((x :: base) ++ S') := fun a ha b hb hne =>
            hac a ((hmem_iff a).mp ha) b ((hmem_iff b).mp hb) hne
          have hU' : orSubA1 A1 ((x :: base) ++ S') = A1 := by
            have heqU : orSubA1 A1 ((x :: base) ++ S') = orSubA1 A1 (base ++ S) := by
              apply Nat.eq_of_testBit_eq; intro k
              simp only [orSubA1, testBit_foldl_or_sub, Nat.zero_testBit, Bool.false_or]
              cases h1 : ((x :: base) ++ S').any (fun y => isSub y A1 && y.testBit k)
              · cases h2 : (base ++ S).any (fun y => isSub y A1 && y.testBit k)
                · rfl
                · obtain ⟨z, hz, hprop⟩ := List.any_eq_true.mp h2
                  have hz' := (hmem_iff z).mpr hz
                  have : ((x :: base) ++ S').any (fun y => isSub y A1 && y.testBit k) = true :=
                    List.any_eq_true.mpr ⟨z, hz', hprop⟩
                  rw [h1] at this; exact absurd this (by decide)
              · obtain ⟨z, hz, hprop⟩ := List.any_eq_true.mp h1
                have hz' := (hmem_iff z).mp hz
                exact (List.any_eq_true.mpr ⟨z, hz', hprop⟩).symm
            exact heqU.trans hU
          have hres := checkACCoverUnionF_sound cap A1 table n (rest.filter (fun z => !isComp x z)) (x :: base) S'
            hfilt_len hok_in hndS' hsub' hdisj' hac' hU'
          have hw_eq : sumW6 ((x :: base) ++ S') = sumW6 (base ++ S) := by
            rw [sumW6_append, sumW6_append]
            have her := sumW6_erase S x hxS
            simp only [sumW6, S']; omega
          rcases hres with hcap | ⟨row, hrowM, hrowIff⟩
          · left; omega
          · right; exact ⟨row, hrowM, fun z => (hmem_iff z).symm.trans (hrowIff z)⟩
        · have hsub' : ∀ y ∈ S, y ∈ rest := fun y hy =>
            (List.mem_cons.mp (hsub y hy)).resolve_left (fun e => hxS (e ▸ hy))
          exact checkACCoverUnionF_sound cap A1 table n rest base S hrest_len hok_out hndS hsub' hdisj hac hU

-- ============================================================
-- Exact completeness theorems for ALL 7 families (by decide!)
-- ============================================================

theorem h2_13_cover_ok :
    checkACCoverF 28 (h2_13Table.map Prod.fst) 3 [1] [2, 4, 6] = true := by decide

theorem h2_14_cover_ok :
    checkACCoverF 28 (h2_14Table.map Prod.fst) 7 [1] [2, 4, 6, 8, 10, 12, 14] = true := by decide

theorem h2_15_cover_ok :
    checkACCoverF 28 (h2_15Table.map Prod.fst) 15 [1]
      [2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30] = true := by decide

theorem ab_13_cover_ok :
    checkACCoverUnionF 20 1 (ab_13Table.map Prod.fst) 3 [1] [2, 4, 6] = true := by decide

theorem ab_24_cover_ok :
    checkACCoverUnionF 22 3 (ab_24Table.map Prod.fst) 9 []
      [1, 2, 4, 5, 6, 8, 9, 10, 12] = true := by decide

theorem ab_14_cover_ok :
    checkACCoverUnionF 13 1 (ab_14Table.map Prod.fst) 7 [1] [2, 4, 6, 8, 10, 12, 14] = true := by decide

theorem ab_15_cover_ok :
    checkACCoverUnionF 22 1 (ab15ACTable.map (fun r => 1 :: r.1)) 15 [1]
      [2, 4, 6, 8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30] = true := by decide

end R3Exact

#print axioms R3Exact.checkACCoverF_sound
#print axioms R3Exact.checkACCoverUnionF_sound
#print axioms R3Exact.h2_15_cover_ok
#print axioms R3Exact.ab_24_cover_ok
#print axioms R3Exact.ab_14_cover_ok
#print axioms R3Exact.ab_15_cover_ok
