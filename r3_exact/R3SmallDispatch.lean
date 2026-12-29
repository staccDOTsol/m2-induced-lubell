/-
  R3SmallDispatch.lean - Dispatches all remaining 25 exact case theorems from
  R3CertsSmall.lean (h2_24_pruned + all 24 ExtCert theorems for h2(1,3), h2(1,4),
  h2(1,5), ab(1,3), ab(2,4), ab(1,4)) through R3Core.checkAC_sound / checkExt_sound.
  Zero Mathlib, zero `sorry`, zero `native_decide`, standard axioms only.
  Author: Jarett Dunn (@staccoverflow).
-/
import R3Core
import R3CertsSmall

namespace R3Exact

theorem h2_24_le_28 (S : List Nat) (hnd : S.Nodup)
    (hsub : ∀ y ∈ S, y ∈ [4, 5, 6, 8, 9, 10, 12, 13, 14])
    (hac : isAntichainProp (3 :: S)) : sumW6 (3 :: S) ≤ 28 := by
  have hdisj : ∀ y ∈ S, y ∉ [3] := fun y hy hm => by
    simp only [List.mem_singleton] at hm; subst hm
    have := hsub 3 hy; simp at this
  have := checkAC_sound 28 _ [3] [4, 5, 6, 8, 9, 10, 12, 13, 14] S h2_24_pruned hnd hsub hdisj hac
  simpa [sumW6] using this

theorem h2_13_o0_bound (TS IS : List Nat)
    (hndT : TS.Nodup) (hsubT : ∀ y ∈ TS, y ∈ [9, 11, 13, 17, 19, 21, 25, 27, 29, 33, 35, 37, 41, 43, 45, 49, 51, 53, 57, 59, 61])
    (hndI : IS.Nodup) (hsubI : ∀ z ∈ IS, z ∈ [8, 16, 24, 32, 40, 48, 56])
    (hT_ac : isAntichainProp (7 :: TS))
    (hI_ac : isAntichainProp IS)
    (hIT : ∀ z ∈ IS, ∀ y ∈ (7 :: TS), isComp y z = false)
    (hfb : isFishburnProp ([1, 2, 4] ++ (7 :: TS)))
    (hTcap : sumW6 (7 :: TS) ≤ 60)
    (hIcap : sumW6 IS ≤ 30)
    (hTIcap : sumW6 (7 :: TS) + sumW6 IS ≤ 60) :
    sumW6 [1, 2, 4] + sumW6 (7 :: TS) + sumW6 IS ≤ 88 := by
  have hnot : 7 ∉ [9, 11, 13, 17, 19, 21, 25, 27, 29, 33, 35, 37, 41, 43, 45, 49, 51, 53, 57, 59, 61] := by decide
  have hdisjT : ∀ y ∈ TS, y ∉ [7] := fun y hy hm => by
    simp only [List.mem_singleton] at hm; subst hm
    exact hnot (hsubT 7 hy)
  have h := checkExt_sound 60 0 30 _ [1, 2, 4] [7] [] [9, 11, 13, 17, 19, 21, 25, 27, 29, 33, 35, 37, 41, 43, 45, 49, 51, 53, 57, 59, 61] [] [8, 16, 24, 32, 40, 48, 56]
    TS [] IS h2_13_o0 hndT hsubT hdisjT List.nodup_nil (fun _ h => by simp at h)
    hndI hsubI hT_ac hI_ac hIT (fun _ _ _ h => by simp at h)
    (by simpa using hfb) hTcap (by simp [sumW6]) hIcap hTIcap
  simpa [sumW6] using h

theorem h2_14_o0_bound (TS IS : List Nat)
    (hndT : TS.Nodup) (hsubT : ∀ y ∈ TS, y ∈ [17, 19, 21, 23, 25, 27, 29, 33, 35, 37, 39, 41, 43, 45, 49, 51, 53, 55, 57, 59, 61])
    (hndI : IS.Nodup) (hsubI : ∀ z ∈ IS, z ∈ [16, 24, 32, 40, 48, 56])
    (hT_ac : isAntichainProp (15 :: TS))
    (hI_ac : isAntichainProp IS)
    (hIT : ∀ z ∈ IS, ∀ y ∈ (15 :: TS), isComp y z = false)
    (hfb : isFishburnProp ([1, 2, 4] ++ (15 :: TS)))
    (hTcap : sumW6 (15 :: TS) ≤ 60)
    (hIcap : sumW6 IS ≤ 30)
    (hTIcap : sumW6 (15 :: TS) + sumW6 IS ≤ 60) :
    sumW6 [1, 2, 4] + sumW6 (15 :: TS) + sumW6 IS ≤ 88 := by
  have hnot : 15 ∉ [17, 19, 21, 23, 25, 27, 29, 33, 35, 37, 39, 41, 43, 45, 49, 51, 53, 55, 57, 59, 61] := by decide
  have hdisjT : ∀ y ∈ TS, y ∉ [15] := fun y hy hm => by
    simp only [List.mem_singleton] at hm; subst hm
    exact hnot (hsubT 15 hy)
  have h := checkExt_sound 60 0 30 _ [1, 2, 4] [15] [] [17, 19, 21, 23, 25, 27, 29, 33, 35, 37, 39, 41, 43, 45, 49, 51, 53, 55, 57, 59, 61] [] [16, 24, 32, 40, 48, 56]
    TS [] IS h2_14_o0 hndT hsubT hdisjT List.nodup_nil (fun _ h => by simp at h)
    hndI hsubI hT_ac hI_ac hIT (fun _ _ _ h => by simp at h)
    (by simpa using hfb) hTcap (by simp [sumW6]) hIcap hTIcap
  simpa [sumW6] using h

theorem h2_14_o1_bound (TS IS : List Nat)
    (hndT : TS.Nodup) (hsubT : ∀ y ∈ TS, y ∈ [17, 19, 21, 23, 25, 27, 29, 33, 35, 37, 39, 41, 43, 45, 49, 51, 53, 55, 57, 59, 61])
    (hndI : IS.Nodup) (hsubI : ∀ z ∈ IS, z ∈ [16, 32, 48])
    (hT_ac : isAntichainProp (15 :: TS))
    (hI_ac : isAntichainProp IS)
    (hIT : ∀ z ∈ IS, ∀ y ∈ (15 :: TS), isComp y z = false)
    (hfb : isFishburnProp ([1, 2, 4, 8] ++ (15 :: TS)))
    (hTcap : sumW6 (15 :: TS) ≤ 60)
    (hIcap : sumW6 IS ≤ 20)
    (hTIcap : sumW6 (15 :: TS) + sumW6 IS ≤ 60) :
    sumW6 [1, 2, 4, 8] + sumW6 (15 :: TS) + sumW6 IS ≤ 88 := by
  have hnot : 15 ∉ [17, 19, 21, 23, 25, 27, 29, 33, 35, 37, 39, 41, 43, 45, 49, 51, 53, 55, 57, 59, 61] := by decide
  have hdisjT : ∀ y ∈ TS, y ∉ [15] := fun y hy hm => by
    simp only [List.mem_singleton] at hm; subst hm
    exact hnot (hsubT 15 hy)
  have h := checkExt_sound 60 0 20 _ [1, 2, 4, 8] [15] [] [17, 19, 21, 23, 25, 27, 29, 33, 35, 37, 39, 41, 43, 45, 49, 51, 53, 55, 57, 59, 61] [] [16, 32, 48]
    TS [] IS h2_14_o1 hndT hsubT hdisjT List.nodup_nil (fun _ h => by simp at h)
    hndI hsubI hT_ac hI_ac hIT (fun _ _ _ h => by simp at h)
    (by simpa using hfb) hTcap (by simp [sumW6]) hIcap hTIcap
  simpa [sumW6] using h

theorem h2_15_o0_bound (TS IS : List Nat)
    (hndT : TS.Nodup) (hsubT : ∀ y ∈ TS, y ∈ [33, 35, 37, 39, 41, 43, 45, 47, 49, 51, 53, 55, 57, 59, 61])
    (hndI : IS.Nodup) (hsubI : ∀ z ∈ IS, z ∈ [32, 40, 48, 56])
    (hT_ac : isAntichainProp (31 :: TS))
    (hI_ac : isAntichainProp IS)
    (hIT : ∀ z ∈ IS, ∀ y ∈ (31 :: TS), isComp y z = false)
    (hfb : isFishburnProp ([1, 2, 4] ++ (31 :: TS)))
    (hTcap : sumW6 (31 :: TS) ≤ 60)
    (hIcap : sumW6 IS ≤ 30)
    (hTIcap : sumW6 (31 :: TS) + sumW6 IS ≤ 60) :
    sumW6 [1, 2, 4] + sumW6 (31 :: TS) + sumW6 IS ≤ 88 := by
  have hnot : 31 ∉ [33, 35, 37, 39, 41, 43, 45, 47, 49, 51, 53, 55, 57, 59, 61] := by decide
  have hdisjT : ∀ y ∈ TS, y ∉ [31] := fun y hy hm => by
    simp only [List.mem_singleton] at hm; subst hm
    exact hnot (hsubT 31 hy)
  have h := checkExt_sound 60 0 30 _ [1, 2, 4] [31] [] [33, 35, 37, 39, 41, 43, 45, 47, 49, 51, 53, 55, 57, 59, 61] [] [32, 40, 48, 56]
    TS [] IS h2_15_o0 hndT hsubT hdisjT List.nodup_nil (fun _ h => by simp at h)
    hndI hsubI hT_ac hI_ac hIT (fun _ _ _ h => by simp at h)
    (by simpa using hfb) hTcap (by simp [sumW6]) hIcap hTIcap
  simpa [sumW6] using h

theorem h2_15_o1_bound (TS IS : List Nat)
    (hndT : TS.Nodup) (hsubT : ∀ y ∈ TS, y ∈ [33, 35, 37, 39, 41, 43, 45, 47, 49, 51, 53, 55, 57, 59, 61])
    (hndI : IS.Nodup) (hsubI : ∀ z ∈ IS, z ∈ [32, 48])
    (hT_ac : isAntichainProp (31 :: TS))
    (hI_ac : isAntichainProp IS)
    (hIT : ∀ z ∈ IS, ∀ y ∈ (31 :: TS), isComp y z = false)
    (hfb : isFishburnProp ([1, 2, 4, 8] ++ (31 :: TS)))
    (hTcap : sumW6 (31 :: TS) ≤ 60)
    (hIcap : sumW6 IS ≤ 20)
    (hTIcap : sumW6 (31 :: TS) + sumW6 IS ≤ 60) :
    sumW6 [1, 2, 4, 8] + sumW6 (31 :: TS) + sumW6 IS ≤ 88 := by
  have hnot : 31 ∉ [33, 35, 37, 39, 41, 43, 45, 47, 49, 51, 53, 55, 57, 59, 61] := by decide
  have hdisjT : ∀ y ∈ TS, y ∉ [31] := fun y hy hm => by
    simp only [List.mem_singleton] at hm; subst hm
    exact hnot (hsubT 31 hy)
  have h := checkExt_sound 60 0 20 _ [1, 2, 4, 8] [31] [] [33, 35, 37, 39, 41, 43, 45, 47, 49, 51, 53, 55, 57, 59, 61] [] [32, 48]
    TS [] IS h2_15_o1 hndT hsubT hdisjT List.nodup_nil (fun _ h => by simp at h)
    hndI hsubI hT_ac hI_ac hIT (fun _ _ _ h => by simp at h)
    (by simpa using hfb) hTcap (by simp [sumW6]) hIcap hTIcap
  simpa [sumW6] using h

theorem h2_15_o2_bound (TS IS : List Nat)
    (hndT : TS.Nodup) (hsubT : ∀ y ∈ TS, y ∈ [33, 35, 37, 39, 41, 43, 45, 47, 49, 51, 53, 55, 57, 59, 61])
    (hndI : IS.Nodup) (hsubI : ∀ z ∈ IS, z ∈ [32])
    (hT_ac : isAntichainProp (31 :: TS))
    (hI_ac : isAntichainProp IS)
    (hIT : ∀ z ∈ IS, ∀ y ∈ (31 :: TS), isComp y z = false)
    (hfb : isFishburnProp ([1, 2, 4, 8, 16] ++ (31 :: TS)))
    (hTcap : sumW6 (31 :: TS) ≤ 60)
    (hIcap : sumW6 IS ≤ 10)
    (hTIcap : sumW6 (31 :: TS) + sumW6 IS ≤ 60) :
    sumW6 [1, 2, 4, 8, 16] + sumW6 (31 :: TS) + sumW6 IS ≤ 88 := by
  have hnot : 31 ∉ [33, 35, 37, 39, 41, 43, 45, 47, 49, 51, 53, 55, 57, 59, 61] := by decide
  have hdisjT : ∀ y ∈ TS, y ∉ [31] := fun y hy hm => by
    simp only [List.mem_singleton] at hm; subst hm
    exact hnot (hsubT 31 hy)
  have h := checkExt_sound 60 0 10 _ [1, 2, 4, 8, 16] [31] [] [33, 35, 37, 39, 41, 43, 45, 47, 49, 51, 53, 55, 57, 59, 61] [] [32]
    TS [] IS h2_15_o2 hndT hsubT hdisjT List.nodup_nil (fun _ h => by simp at h)
    hndI hsubI hT_ac hI_ac hIT (fun _ _ _ h => by simp at h)
    (by simpa using hfb) hTcap (by simp [sumW6]) hIcap hTIcap
  simpa [sumW6] using h

theorem h2_15_o3_bound (TS IS : List Nat)
    (hndT : TS.Nodup) (hsubT : ∀ y ∈ TS, y ∈ [33, 35, 37, 39, 41, 43, 45, 47, 49, 51, 53, 55, 57, 59, 61])
    (hndI : IS.Nodup) (hsubI : ∀ z ∈ IS, z ∈ [32, 34, 36])
    (hT_ac : isAntichainProp (31 :: TS))
    (hI_ac : isAntichainProp IS)
    (hIT : ∀ z ∈ IS, ∀ y ∈ (31 :: TS), isComp y z = false)
    (hfb : isFishburnProp ([1, 6, 8, 16] ++ (31 :: TS)))
    (hTcap : sumW6 (31 :: TS) ≤ 60)
    (hIcap : sumW6 IS ≤ 26)
    (hTIcap : sumW6 (31 :: TS) + sumW6 IS ≤ 60) :
    sumW6 [1, 6, 8, 16] + sumW6 (31 :: TS) + sumW6 IS ≤ 88 := by
  have hnot : 31 ∉ [33, 35, 37, 39, 41, 43, 45, 47, 49, 51, 53, 55, 57, 59, 61] := by decide
  have hdisjT : ∀ y ∈ TS, y ∉ [31] := fun y hy hm => by
    simp only [List.mem_singleton] at hm; subst hm
    exact hnot (hsubT 31 hy)
  have h := checkExt_sound 60 0 26 _ [1, 6, 8, 16] [31] [] [33, 35, 37, 39, 41, 43, 45, 47, 49, 51, 53, 55, 57, 59, 61] [] [32, 34, 36]
    TS [] IS h2_15_o3 hndT hsubT hdisjT List.nodup_nil (fun _ h => by simp at h)
    hndI hsubI hT_ac hI_ac hIT (fun _ _ _ h => by simp at h)
    (by simpa using hfb) hTcap (by simp [sumW6]) hIcap hTIcap
  simpa [sumW6] using h

theorem h2_15_o4_bound (TS IS : List Nat)
    (hndT : TS.Nodup) (hsubT : ∀ y ∈ TS, y ∈ [33, 35, 37, 39, 41, 43, 45, 47, 49, 51, 53, 55, 57, 59, 61])
    (hndI : IS.Nodup) (hsubI : ∀ z ∈ IS, z ∈ [32, 34, 36, 40])
    (hT_ac : isAntichainProp (31 :: TS))
    (hI_ac : isAntichainProp IS)
    (hIT : ∀ z ∈ IS, ∀ y ∈ (31 :: TS), isComp y z = false)
    (hfb : isFishburnProp ([1, 6, 10, 12, 16] ++ (31 :: TS)))
    (hTcap : sumW6 (31 :: TS) ≤ 60)
    (hIcap : sumW6 IS ≤ 28)
    (hTIcap : sumW6 (31 :: TS) + sumW6 IS ≤ 60) :
    sumW6 [1, 6, 10, 12, 16] + sumW6 (31 :: TS) + sumW6 IS ≤ 88 := by
  have hnot : 31 ∉ [33, 35, 37, 39, 41, 43, 45, 47, 49, 51, 53, 55, 57, 59, 61] := by decide
  have hdisjT : ∀ y ∈ TS, y ∉ [31] := fun y hy hm => by
    simp only [List.mem_singleton] at hm; subst hm
    exact hnot (hsubT 31 hy)
  have h := checkExt_sound 60 0 28 _ [1, 6, 10, 12, 16] [31] [] [33, 35, 37, 39, 41, 43, 45, 47, 49, 51, 53, 55, 57, 59, 61] [] [32, 34, 36, 40]
    TS [] IS h2_15_o4 hndT hsubT hdisjT List.nodup_nil (fun _ h => by simp at h)
    hndI hsubI hT_ac hI_ac hIT (fun _ _ _ h => by simp at h)
    (by simpa using hfb) hTcap (by simp [sumW6]) hIcap hTIcap
  simpa [sumW6] using h

theorem h2_15_o5_bound (TS IS : List Nat)
    (hndT : TS.Nodup) (hsubT : ∀ y ∈ TS, y ∈ [33, 35, 37, 39, 41, 43, 45, 47, 49, 51, 53, 55, 57, 59, 61])
    (hndI : IS.Nodup) (hsubI : ∀ z ∈ IS, z ∈ [32, 34, 36, 40, 48, 56])
    (hT_ac : isAntichainProp (31 :: TS))
    (hI_ac : isAntichainProp IS)
    (hIT : ∀ z ∈ IS, ∀ y ∈ (31 :: TS), isComp y z = false)
    (hfb : isFishburnProp ([1, 6, 10, 12, 18, 20] ++ (31 :: TS)))
    (hTcap : sumW6 (31 :: TS) ≤ 60)
    (hIcap : sumW6 IS ≤ 30)
    (hTIcap : sumW6 (31 :: TS) + sumW6 IS ≤ 60) :
    sumW6 [1, 6, 10, 12, 18, 20] + sumW6 (31 :: TS) + sumW6 IS ≤ 88 := by
  have hnot : 31 ∉ [33, 35, 37, 39, 41, 43, 45, 47, 49, 51, 53, 55, 57, 59, 61] := by decide
  have hdisjT : ∀ y ∈ TS, y ∉ [31] := fun y hy hm => by
    simp only [List.mem_singleton] at hm; subst hm
    exact hnot (hsubT 31 hy)
  have h := checkExt_sound 60 0 30 _ [1, 6, 10, 12, 18, 20] [31] [] [33, 35, 37, 39, 41, 43, 45, 47, 49, 51, 53, 55, 57, 59, 61] [] [32, 34, 36, 40, 48, 56]
    TS [] IS h2_15_o5 hndT hsubT hdisjT List.nodup_nil (fun _ h => by simp at h)
    hndI hsubI hT_ac hI_ac hIT (fun _ _ _ h => by simp at h)
    (by simpa using hfb) hTcap (by simp [sumW6]) hIcap hTIcap
  simpa [sumW6] using h

theorem h2_15_o6_bound (TS IS : List Nat)
    (hndT : TS.Nodup) (hsubT : ∀ y ∈ TS, y ∈ [33, 35, 37, 39, 41, 43, 45, 47, 49, 51, 53, 55, 57, 59, 61])
    (hndI : IS.Nodup) (hsubI : ∀ z ∈ IS, z ∈ [32, 34, 36, 40, 48])
    (hT_ac : isAntichainProp (31 :: TS))
    (hI_ac : isAntichainProp IS)
    (hIT : ∀ z ∈ IS, ∀ y ∈ (31 :: TS), isComp y z = false)
    (hfb : isFishburnProp ([1, 6, 10, 12, 18, 20, 24] ++ (31 :: TS)))
    (hTcap : sumW6 (31 :: TS) ≤ 60)
    (hIcap : sumW6 IS ≤ 26)
    (hTIcap : sumW6 (31 :: TS) + sumW6 IS ≤ 60) :
    sumW6 [1, 6, 10, 12, 18, 20, 24] + sumW6 (31 :: TS) + sumW6 IS ≤ 88 := by
  have hnot : 31 ∉ [33, 35, 37, 39, 41, 43, 45, 47, 49, 51, 53, 55, 57, 59, 61] := by decide
  have hdisjT : ∀ y ∈ TS, y ∉ [31] := fun y hy hm => by
    simp only [List.mem_singleton] at hm; subst hm
    exact hnot (hsubT 31 hy)
  have h := checkExt_sound 60 0 26 _ [1, 6, 10, 12, 18, 20, 24] [31] [] [33, 35, 37, 39, 41, 43, 45, 47, 49, 51, 53, 55, 57, 59, 61] [] [32, 34, 36, 40, 48]
    TS [] IS h2_15_o6 hndT hsubT hdisjT List.nodup_nil (fun _ h => by simp at h)
    hndI hsubI hT_ac hI_ac hIT (fun _ _ _ h => by simp at h)
    (by simpa using hfb) hTcap (by simp [sumW6]) hIcap hTIcap
  simpa [sumW6] using h

theorem ab_13_n0_bound (TS MS IS : List Nat)
    (hndT : TS.Nodup) (hsubT : ∀ y ∈ TS, y ∈ [7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35, 37, 39, 41, 43, 45, 47, 49, 51, 53, 55, 57, 59, 61])
    (hndM : MS.Nodup) (hsubM : ∀ y ∈ MS, y ∈ [3, 5])
    (hndI : IS.Nodup) (hsubI : ∀ z ∈ IS, z ∈ [8, 16, 24, 32, 40, 48, 56])
    (hT_ac : isAntichainProp TS)
    (hI_ac : isAntichainProp IS)
    (hIT : ∀ z ∈ IS, ∀ y ∈ TS, isComp y z = false)
    (hIM : ∀ z ∈ IS, ∀ y ∈ MS, isComp y z = false)
    (hfb : isFishburnProp ([1, 2, 4] ++ TS ++ MS))
    (hTcap : sumW6 TS ≤ 60)
    (hMcap : sumW6 MS ≤ 8)
    (hIcap : sumW6 IS ≤ 30)
    (hTIcap : sumW6 TS + sumW6 IS ≤ 60) :
    sumW6 [1, 2, 4] + sumW6 TS + sumW6 MS + sumW6 IS ≤ 88 := by
  have h := checkExt_sound 60 8 30 _ [1, 2, 4] [] [] [7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35, 37, 39, 41, 43, 45, 47, 49, 51, 53, 55, 57, 59, 61] [3, 5] [8, 16, 24, 32, 40, 48, 56]
    TS MS IS ab_13_n0 hndT hsubT (fun _ _ hm => by simp at hm) hndM hsubM
    hndI hsubI (by simpa using hT_ac) hI_ac (by simpa using hIT) (by simpa using hIM)
    (by simpa using hfb) (by simpa using hTcap) (by simpa using hMcap) hIcap (by simpa using hTIcap)
  simpa [sumW6] using h

theorem ab_24_n0_bound (TS MS IS : List Nat)
    (hndT : TS.Nodup) (hsubT : ∀ y ∈ TS, y ∈ [15, 19, 23, 27, 31, 35, 39, 43, 47, 51, 55, 59])
    (hndM : MS.Nodup) (hsubM : ∀ y ∈ MS, y ∈ [7, 11])
    (hndI : IS.Nodup) (hsubI : ∀ z ∈ IS, z ∈ [16, 24, 32, 40, 48, 56])
    (hT_ac : isAntichainProp TS)
    (hI_ac : isAntichainProp IS)
    (hIT : ∀ z ∈ IS, ∀ y ∈ TS, isComp y z = false)
    (hIM : ∀ z ∈ IS, ∀ y ∈ MS, isComp y z = false)
    (hfb : isFishburnProp ([1, 2, 4] ++ TS ++ MS))
    (hTcap : sumW6 TS ≤ 60)
    (hMcap : sumW6 MS ≤ 6)
    (hIcap : sumW6 IS ≤ 30)
    (hTIcap : sumW6 TS + sumW6 IS ≤ 60) :
    sumW6 [1, 2, 4] + sumW6 TS + sumW6 MS + sumW6 IS ≤ 88 := by
  have h := checkExt_sound 60 6 30 _ [1, 2, 4] [] [] [15, 19, 23, 27, 31, 35, 39, 43, 47, 51, 55, 59] [7, 11] [16, 24, 32, 40, 48, 56]
    TS MS IS ab_24_n0 hndT hsubT (fun _ _ hm => by simp at hm) hndM hsubM
    hndI hsubI (by simpa using hT_ac) hI_ac (by simpa using hIT) (by simpa using hIM)
    (by simpa using hfb) (by simpa using hTcap) (by simpa using hMcap) hIcap (by simpa using hTIcap)
  simpa [sumW6] using h

theorem ab_24_n1_bound (TS MS IS : List Nat)
    (hndT : TS.Nodup) (hsubT : ∀ y ∈ TS, y ∈ [15, 19, 23, 27, 31, 35, 39, 43, 47, 51, 55, 59])
    (hndM : MS.Nodup) (hsubM : ∀ y ∈ MS, y ∈ [7, 11])
    (hndI : IS.Nodup) (hsubI : ∀ z ∈ IS, z ∈ [16, 32, 48])
    (hT_ac : isAntichainProp TS)
    (hI_ac : isAntichainProp IS)
    (hIT : ∀ z ∈ IS, ∀ y ∈ TS, isComp y z = false)
    (hIM : ∀ z ∈ IS, ∀ y ∈ MS, isComp y z = false)
    (hfb : isFishburnProp ([1, 2, 4, 8] ++ TS ++ MS))
    (hTcap : sumW6 TS ≤ 60)
    (hMcap : sumW6 MS ≤ 6)
    (hIcap : sumW6 IS ≤ 20)
    (hTIcap : sumW6 TS + sumW6 IS ≤ 60) :
    sumW6 [1, 2, 4, 8] + sumW6 TS + sumW6 MS + sumW6 IS ≤ 88 := by
  have h := checkExt_sound 60 6 20 _ [1, 2, 4, 8] [] [] [15, 19, 23, 27, 31, 35, 39, 43, 47, 51, 55, 59] [7, 11] [16, 32, 48]
    TS MS IS ab_24_n1 hndT hsubT (fun _ _ hm => by simp at hm) hndM hsubM
    hndI hsubI (by simpa using hT_ac) hI_ac (by simpa using hIT) (by simpa using hIM)
    (by simpa using hfb) (by simpa using hTcap) (by simpa using hMcap) hIcap (by simpa using hTIcap)
  simpa [sumW6] using h

theorem ab_24_n2_bound (TS MS IS : List Nat)
    (hndT : TS.Nodup) (hsubT : ∀ y ∈ TS, y ∈ [15, 19, 23, 27, 31, 35, 39, 43, 47, 51, 55, 59])
    (hndM : MS.Nodup) (hsubM : ∀ y ∈ MS, y ∈ [7, 11])
    (hndI : IS.Nodup) (hsubI : ∀ z ∈ IS, z ∈ [16, 20, 32, 36, 48, 52])
    (hT_ac : isAntichainProp TS)
    (hI_ac : isAntichainProp IS)
    (hIT : ∀ z ∈ IS, ∀ y ∈ TS, isComp y z = false)
    (hIM : ∀ z ∈ IS, ∀ y ∈ MS, isComp y z = false)
    (hfb : isFishburnProp ([1, 2, 8] ++ TS ++ MS))
    (hTcap : sumW6 TS ≤ 60)
    (hMcap : sumW6 MS ≤ 6)
    (hIcap : sumW6 IS ≤ 30)
    (hTIcap : sumW6 TS + sumW6 IS ≤ 60) :
    sumW6 [1, 2, 8] + sumW6 TS + sumW6 MS + sumW6 IS ≤ 88 := by
  have h := checkExt_sound 60 6 30 _ [1, 2, 8] [] [] [15, 19, 23, 27, 31, 35, 39, 43, 47, 51, 55, 59] [7, 11] [16, 20, 32, 36, 48, 52]
    TS MS IS ab_24_n2 hndT hsubT (fun _ _ hm => by simp at hm) hndM hsubM
    hndI hsubI (by simpa using hT_ac) hI_ac (by simpa using hIT) (by simpa using hIM)
    (by simpa using hfb) (by simpa using hTcap) (by simpa using hMcap) hIcap (by simpa using hTIcap)
  simpa [sumW6] using h

theorem ab_24_n3_bound (TS MS IS : List Nat)
    (hndT : TS.Nodup) (hsubT : ∀ y ∈ TS, y ∈ [15, 19, 23, 27, 31, 35, 39, 43, 47, 51, 55, 59])
    (hndM : MS.Nodup) (hsubM : ∀ y ∈ MS, y ∈ [7, 11])
    (hndI : IS.Nodup) (hsubI : ∀ z ∈ IS, z ∈ [16, 20, 24, 32, 36, 40, 48, 52, 56])
    (hT_ac : isAntichainProp TS)
    (hI_ac : isAntichainProp IS)
    (hIT : ∀ z ∈ IS, ∀ y ∈ TS, isComp y z = false)
    (hIM : ∀ z ∈ IS, ∀ y ∈ MS, isComp y z = false)
    (hfb : isFishburnProp ([1, 2, 12] ++ TS ++ MS))
    (hTcap : sumW6 TS ≤ 60)
    (hMcap : sumW6 MS ≤ 6)
    (hIcap : sumW6 IS ≤ 36)
    (hTIcap : sumW6 TS + sumW6 IS ≤ 60) :
    sumW6 [1, 2, 12] + sumW6 TS + sumW6 MS + sumW6 IS ≤ 88 := by
  have h := checkExt_sound 60 6 36 _ [1, 2, 12] [] [] [15, 19, 23, 27, 31, 35, 39, 43, 47, 51, 55, 59] [7, 11] [16, 20, 24, 32, 36, 40, 48, 52, 56]
    TS MS IS ab_24_n3 hndT hsubT (fun _ _ hm => by simp at hm) hndM hsubM
    hndI hsubI (by simpa using hT_ac) hI_ac (by simpa using hIT) (by simpa using hIM)
    (by simpa using hfb) (by simpa using hTcap) (by simpa using hMcap) hIcap (by simpa using hTIcap)
  simpa [sumW6] using h

theorem ab_24_n4_bound (TS MS IS : List Nat)
    (hndT : TS.Nodup) (hsubT : ∀ y ∈ TS, y ∈ [15, 19, 23, 27, 31, 35, 39, 43, 47, 51, 55, 59])
    (hndM : MS.Nodup) (hsubM : ∀ y ∈ MS, y ∈ [7, 11])
    (hndI : IS.Nodup) (hsubI : ∀ z ∈ IS, z ∈ [16, 17, 18, 32, 33, 34, 48, 49, 50])
    (hT_ac : isAntichainProp TS)
    (hI_ac : isAntichainProp IS)
    (hIT : ∀ z ∈ IS, ∀ y ∈ TS, isComp y z = false)
    (hIM : ∀ z ∈ IS, ∀ y ∈ MS, isComp y z = false)
    (hfb : isFishburnProp ([3, 4, 8] ++ TS ++ MS))
    (hTcap : sumW6 TS ≤ 60)
    (hMcap : sumW6 MS ≤ 6)
    (hIcap : sumW6 IS ≤ 36)
    (hTIcap : sumW6 TS + sumW6 IS ≤ 60) :
    sumW6 [3, 4, 8] + sumW6 TS + sumW6 MS + sumW6 IS ≤ 88 := by
  have h := checkExt_sound 60 6 36 _ [3, 4, 8] [] [] [15, 19, 23, 27, 31, 35, 39, 43, 47, 51, 55, 59] [7, 11] [16, 17, 18, 32, 33, 34, 48, 49, 50]
    TS MS IS ab_24_n4 hndT hsubT (fun _ _ hm => by simp at hm) hndM hsubM
    hndI hsubI (by simpa using hT_ac) hI_ac (by simpa using hIT) (by simpa using hIM)
    (by simpa using hfb) (by simpa using hTcap) (by simpa using hMcap) hIcap (by simpa using hTIcap)
  simpa [sumW6] using h

theorem ab_24_n5_bound (TS MS IS : List Nat)
    (hndT : TS.Nodup) (hsubT : ∀ y ∈ TS, y ∈ [15, 19, 23, 27, 31, 35, 39, 43, 47, 51, 55, 59])
    (hndM : MS.Nodup) (hsubM : ∀ y ∈ MS, y ∈ [7, 11])
    (hndI : IS.Nodup) (hsubI : ∀ z ∈ IS, z ∈ [16, 17, 18, 20, 24, 32, 33, 34, 36, 40, 48, 49, 50, 52, 56])
    (hT_ac : isAntichainProp TS)
    (hI_ac : isAntichainProp IS)
    (hIT : ∀ z ∈ IS, ∀ y ∈ TS, isComp y z = false)
    (hIM : ∀ z ∈ IS, ∀ y ∈ MS, isComp y z = false)
    (hfb : isFishburnProp ([3, 5, 6, 9, 10, 12] ++ TS ++ MS))
    (hTcap : sumW6 TS ≤ 60)
    (hMcap : sumW6 MS ≤ 6)
    (hIcap : sumW6 IS ≤ 36)
    (hTIcap : sumW6 TS + sumW6 IS ≤ 60) :
    sumW6 [3, 5, 6, 9, 10, 12] + sumW6 TS + sumW6 MS + sumW6 IS ≤ 88 := by
  have h := checkExt_sound 60 6 36 _ [3, 5, 6, 9, 10, 12] [] [] [15, 19, 23, 27, 31, 35, 39, 43, 47, 51, 55, 59] [7, 11] [16, 17, 18, 20, 24, 32, 33, 34, 36, 40, 48, 49, 50, 52, 56]
    TS MS IS ab_24_n5 hndT hsubT (fun _ _ hm => by simp at hm) hndM hsubM
    hndI hsubI (by simpa using hT_ac) hI_ac (by simpa using hIT) (by simpa using hIM)
    (by simpa using hfb) (by simpa using hTcap) (by simpa using hMcap) hIcap (by simpa using hTIcap)
  simpa [sumW6] using h

theorem ab_14_n0_bound (TS MS IS : List Nat)
    (hndT : TS.Nodup) (hsubT : ∀ y ∈ TS, y ∈ [15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35, 37, 39, 41, 43, 45, 47, 49, 51, 53, 55, 57, 59, 61])
    (hndM : MS.Nodup) (hsubM : ∀ y ∈ MS, y ∈ [3, 5, 7, 9, 11, 13])
    (hndI : IS.Nodup) (hsubI : ∀ z ∈ IS, z ∈ [16, 20, 24, 28, 32, 36, 40, 44, 48, 52, 56, 60])
    (hT_ac : isAntichainProp TS)
    (hI_ac : isAntichainProp IS)
    (hIT : ∀ z ∈ IS, ∀ y ∈ TS, isComp y z = false)
    (hIM : ∀ z ∈ IS, ∀ y ∈ MS, isComp y z = false)
    (hfb : isFishburnProp ([1, 2] ++ TS ++ MS))
    (hTcap : sumW6 TS ≤ 60)
    (hMcap : sumW6 MS ≤ 15)
    (hIcap : sumW6 IS ≤ 40)
    (hTIcap : sumW6 TS + sumW6 IS ≤ 60) :
    sumW6 [1, 2] + sumW6 TS + sumW6 MS + sumW6 IS ≤ 88 := by
  have h := checkExt_sound 60 15 40 _ [1, 2] [] [] [15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35, 37, 39, 41, 43, 45, 47, 49, 51, 53, 55, 57, 59, 61] [3, 5, 7, 9, 11, 13] [16, 20, 24, 28, 32, 36, 40, 44, 48, 52, 56, 60]
    TS MS IS ab_14_n0 hndT hsubT (fun _ _ hm => by simp at hm) hndM hsubM
    hndI hsubI (by simpa using hT_ac) hI_ac (by simpa using hIT) (by simpa using hIM)
    (by simpa using hfb) (by simpa using hTcap) (by simpa using hMcap) hIcap (by simpa using hTIcap)
  simpa [sumW6] using h

theorem ab_14_n1_bound (TS MS IS : List Nat)
    (hndT : TS.Nodup) (hsubT : ∀ y ∈ TS, y ∈ [15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35, 37, 39, 41, 43, 45, 47, 49, 51, 53, 55, 57, 59, 61])
    (hndM : MS.Nodup) (hsubM : ∀ y ∈ MS, y ∈ [3, 5, 7, 9, 11, 13])
    (hndI : IS.Nodup) (hsubI : ∀ z ∈ IS, z ∈ [16, 24, 32, 40, 48, 56])
    (hT_ac : isAntichainProp TS)
    (hI_ac : isAntichainProp IS)
    (hIT : ∀ z ∈ IS, ∀ y ∈ TS, isComp y z = false)
    (hIM : ∀ z ∈ IS, ∀ y ∈ MS, isComp y z = false)
    (hfb : isFishburnProp ([1, 2, 4] ++ TS ++ MS))
    (hTcap : sumW6 TS ≤ 60)
    (hMcap : sumW6 MS ≤ 15)
    (hIcap : sumW6 IS ≤ 30)
    (hTIcap : sumW6 TS + sumW6 IS ≤ 60) :
    sumW6 [1, 2, 4] + sumW6 TS + sumW6 MS + sumW6 IS ≤ 88 := by
  have h := checkExt_sound 60 15 30 _ [1, 2, 4] [] [] [15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35, 37, 39, 41, 43, 45, 47, 49, 51, 53, 55, 57, 59, 61] [3, 5, 7, 9, 11, 13] [16, 24, 32, 40, 48, 56]
    TS MS IS ab_14_n1 hndT hsubT (fun _ _ hm => by simp at hm) hndM hsubM
    hndI hsubI (by simpa using hT_ac) hI_ac (by simpa using hIT) (by simpa using hIM)
    (by simpa using hfb) (by simpa using hTcap) (by simpa using hMcap) hIcap (by simpa using hTIcap)
  simpa [sumW6] using h

theorem ab_14_n2_bound (TS MS IS : List Nat)
    (hndT : TS.Nodup) (hsubT : ∀ y ∈ TS, y ∈ [15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35, 37, 39, 41, 43, 45, 47, 49, 51, 53, 55, 57, 59, 61])
    (hndM : MS.Nodup) (hsubM : ∀ y ∈ MS, y ∈ [3, 5, 7, 9, 11, 13])
    (hndI : IS.Nodup) (hsubI : ∀ z ∈ IS, z ∈ [16, 32, 48])
    (hT_ac : isAntichainProp TS)
    (hI_ac : isAntichainProp IS)
    (hIT : ∀ z ∈ IS, ∀ y ∈ TS, isComp y z = false)
    (hIM : ∀ z ∈ IS, ∀ y ∈ MS, isComp y z = false)
    (hfb : isFishburnProp ([1, 2, 4, 8] ++ TS ++ MS))
    (hTcap : sumW6 TS ≤ 60)
    (hMcap : sumW6 MS ≤ 15)
    (hIcap : sumW6 IS ≤ 20)
    (hTIcap : sumW6 TS + sumW6 IS ≤ 60) :
    sumW6 [1, 2, 4, 8] + sumW6 TS + sumW6 MS + sumW6 IS ≤ 88 := by
  have h := checkExt_sound 60 15 20 _ [1, 2, 4, 8] [] [] [15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35, 37, 39, 41, 43, 45, 47, 49, 51, 53, 55, 57, 59, 61] [3, 5, 7, 9, 11, 13] [16, 32, 48]
    TS MS IS ab_14_n2 hndT hsubT (fun _ _ hm => by simp at hm) hndM hsubM
    hndI hsubI (by simpa using hT_ac) hI_ac (by simpa using hIT) (by simpa using hIM)
    (by simpa using hfb) (by simpa using hTcap) (by simpa using hMcap) hIcap (by simpa using hTIcap)
  simpa [sumW6] using h

theorem ab_14_n3_bound (TS MS IS : List Nat)
    (hndT : TS.Nodup) (hsubT : ∀ y ∈ TS, y ∈ [15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35, 37, 39, 41, 43, 45, 47, 49, 51, 53, 55, 57, 59, 61])
    (hndM : MS.Nodup) (hsubM : ∀ y ∈ MS, y ∈ [3, 5, 7, 9, 11, 13])
    (hndI : IS.Nodup) (hsubI : ∀ z ∈ IS, z ∈ [16, 18, 20, 32, 34, 36, 48, 50, 52])
    (hT_ac : isAntichainProp TS)
    (hI_ac : isAntichainProp IS)
    (hIT : ∀ z ∈ IS, ∀ y ∈ TS, isComp y z = false)
    (hIM : ∀ z ∈ IS, ∀ y ∈ MS, isComp y z = false)
    (hfb : isFishburnProp ([1, 6, 8] ++ TS ++ MS))
    (hTcap : sumW6 TS ≤ 60)
    (hMcap : sumW6 MS ≤ 15)
    (hIcap : sumW6 IS ≤ 36)
    (hTIcap : sumW6 TS + sumW6 IS ≤ 60) :
    sumW6 [1, 6, 8] + sumW6 TS + sumW6 MS + sumW6 IS ≤ 88 := by
  have h := checkExt_sound 60 15 36 _ [1, 6, 8] [] [] [15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35, 37, 39, 41, 43, 45, 47, 49, 51, 53, 55, 57, 59, 61] [3, 5, 7, 9, 11, 13] [16, 18, 20, 32, 34, 36, 48, 50, 52]
    TS MS IS ab_14_n3 hndT hsubT (fun _ _ hm => by simp at hm) hndM hsubM
    hndI hsubI (by simpa using hT_ac) hI_ac (by simpa using hIT) (by simpa using hIM)
    (by simpa using hfb) (by simpa using hTcap) (by simpa using hMcap) hIcap (by simpa using hTIcap)
  simpa [sumW6] using h

theorem ab_14_n4_bound (TS MS IS : List Nat)
    (hndT : TS.Nodup) (hsubT : ∀ y ∈ TS, y ∈ [15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35, 37, 39, 41, 43, 45, 47, 49, 51, 53, 55, 57, 59, 61])
    (hndM : MS.Nodup) (hsubM : ∀ y ∈ MS, y ∈ [3, 5, 7, 9, 11, 13])
    (hndI : IS.Nodup) (hsubI : ∀ z ∈ IS, z ∈ [16, 18, 20, 24, 26, 28, 32, 34, 36, 40, 42, 44, 48, 50, 52, 56, 58, 60])
    (hT_ac : isAntichainProp TS)
    (hI_ac : isAntichainProp IS)
    (hIT : ∀ z ∈ IS, ∀ y ∈ TS, isComp y z = false)
    (hIM : ∀ z ∈ IS, ∀ y ∈ MS, isComp y z = false)
    (hfb : isFishburnProp ([1, 6] ++ TS ++ MS))
    (hTcap : sumW6 TS ≤ 60)
    (hMcap : sumW6 MS ≤ 15)
    (hIcap : sumW6 IS ≤ 46)
    (hTIcap : sumW6 TS + sumW6 IS ≤ 60) :
    sumW6 [1, 6] + sumW6 TS + sumW6 MS + sumW6 IS ≤ 88 := by
  have h := checkExt_sound 60 15 46 _ [1, 6] [] [] [15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35, 37, 39, 41, 43, 45, 47, 49, 51, 53, 55, 57, 59, 61] [3, 5, 7, 9, 11, 13] [16, 18, 20, 24, 26, 28, 32, 34, 36, 40, 42, 44, 48, 50, 52, 56, 58, 60]
    TS MS IS ab_14_n4 hndT hsubT (fun _ _ hm => by simp at hm) hndM hsubM
    hndI hsubI (by simpa using hT_ac) hI_ac (by simpa using hIT) (by simpa using hIM)
    (by simpa using hfb) (by simpa using hTcap) (by simpa using hMcap) hIcap (by simpa using hTIcap)
  simpa [sumW6] using h

theorem ab_14_n5_bound (TS MS IS : List Nat)
    (hndT : TS.Nodup) (hsubT : ∀ y ∈ TS, y ∈ [15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35, 37, 39, 41, 43, 45, 47, 49, 51, 53, 55, 57, 59, 61])
    (hndM : MS.Nodup) (hsubM : ∀ y ∈ MS, y ∈ [3, 5, 7, 9, 11, 13])
    (hndI : IS.Nodup) (hsubI : ∀ z ∈ IS, z ∈ [16, 18, 20, 24, 28, 32, 34, 36, 40, 44, 48, 50, 52, 56, 60])
    (hT_ac : isAntichainProp TS)
    (hI_ac : isAntichainProp IS)
    (hIT : ∀ z ∈ IS, ∀ y ∈ TS, isComp y z = false)
    (hIM : ∀ z ∈ IS, ∀ y ∈ MS, isComp y z = false)
    (hfb : isFishburnProp ([1, 6, 10] ++ TS ++ MS))
    (hTcap : sumW6 TS ≤ 60)
    (hMcap : sumW6 MS ≤ 15)
    (hIcap : sumW6 IS ≤ 42)
    (hTIcap : sumW6 TS + sumW6 IS ≤ 60) :
    sumW6 [1, 6, 10] + sumW6 TS + sumW6 MS + sumW6 IS ≤ 88 := by
  have h := checkExt_sound 60 15 42 _ [1, 6, 10] [] [] [15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35, 37, 39, 41, 43, 45, 47, 49, 51, 53, 55, 57, 59, 61] [3, 5, 7, 9, 11, 13] [16, 18, 20, 24, 28, 32, 34, 36, 40, 44, 48, 50, 52, 56, 60]
    TS MS IS ab_14_n5 hndT hsubT (fun _ _ hm => by simp at hm) hndM hsubM
    hndI hsubI (by simpa using hT_ac) hI_ac (by simpa using hIT) (by simpa using hIM)
    (by simpa using hfb) (by simpa using hTcap) (by simpa using hMcap) hIcap (by simpa using hTIcap)
  simpa [sumW6] using h

theorem ab_14_n6_bound (TS MS IS : List Nat)
    (hndT : TS.Nodup) (hsubT : ∀ y ∈ TS, y ∈ [15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35, 37, 39, 41, 43, 45, 47, 49, 51, 53, 55, 57, 59, 61])
    (hndM : MS.Nodup) (hsubM : ∀ y ∈ MS, y ∈ [3, 5, 7, 9, 11, 13])
    (hndI : IS.Nodup) (hsubI : ∀ z ∈ IS, z ∈ [16, 18, 20, 24, 32, 34, 36, 40, 48, 50, 52, 56])
    (hT_ac : isAntichainProp TS)
    (hI_ac : isAntichainProp IS)
    (hIT : ∀ z ∈ IS, ∀ y ∈ TS, isComp y z = false)
    (hIM : ∀ z ∈ IS, ∀ y ∈ MS, isComp y z = false)
    (hfb : isFishburnProp ([1, 6, 10, 12] ++ TS ++ MS))
    (hTcap : sumW6 TS ≤ 60)
    (hMcap : sumW6 MS ≤ 15)
    (hIcap : sumW6 IS ≤ 38)
    (hTIcap : sumW6 TS + sumW6 IS ≤ 60) :
    sumW6 [1, 6, 10, 12] + sumW6 TS + sumW6 MS + sumW6 IS ≤ 88 := by
  have h := checkExt_sound 60 15 38 _ [1, 6, 10, 12] [] [] [15, 17, 19, 21, 23, 25, 27, 29, 31, 33, 35, 37, 39, 41, 43, 45, 47, 49, 51, 53, 55, 57, 59, 61] [3, 5, 7, 9, 11, 13] [16, 18, 20, 24, 32, 34, 36, 40, 48, 50, 52, 56]
    TS MS IS ab_14_n6 hndT hsubT (fun _ _ hm => by simp at hm) hndM hsubM
    hndI hsubI (by simpa using hT_ac) hI_ac (by simpa using hIT) (by simpa using hIM)
    (by simpa using hfb) (by simpa using hTcap) (by simpa using hMcap) hIcap (by simpa using hTIcap)
  simpa [sumW6] using h

end R3Exact

#print axioms R3Exact.h2_24_le_28
#print axioms R3Exact.h2_13_o0_bound
#print axioms R3Exact.ab_14_n6_bound
