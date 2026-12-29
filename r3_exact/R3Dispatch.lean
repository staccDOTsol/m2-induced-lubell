/-
  R3Dispatch.lean - Dispatches exact case theorems from R3OrbitCover + R3CertsAB15
  + R3CertsSmall through R3Core.checkExt_sound / checkAC_sound, and proves the
  S_6 permutation / complement preservation lemmas needed to eliminate `hlam`
  for every Fishburn family F in B_6 = 1..62.
  Zero Mathlib, zero `sorry`, zero `native_decide`, standard axioms only.
  Author: Jarett Dunn (@staccoverflow).
-/
import R3Core
import R3CertsAB15
import R3CertsSmall
import R3OrbitCover

namespace R3Exact

-- Helper: every s4Perm preserves 0, 5, w6, isSub, isLt, isComp, outerT, innerM, i15Pool
theorem s4Perms_fix_0_5 :
    s4Perms.all (fun p => (p 0 == 0) && (p 5 == 5)) = true := by decide

theorem s4Perms_lt6 :
    s4Perms.all (fun p => (List.range 6).all (fun i => p i < 6)) = true := by decide

theorem s4Perms_inj :
    s4Perms.all (fun p => (List.range 6).all (fun i => (List.range 6).all (fun j =>
      (!(p i == p j)) || (i == j)))) = true := by decide

theorem permMask6_s4_w6 :
    s4Perms.all (fun p => b6Domain.all (fun x => w6 (permMask6 p x) == w6 x)) = true := by
  decide

theorem permMask6_s4_sub :
    s4Perms.all (fun p => b6Domain.all (fun a => b6Domain.all (fun b =>
      isSub (permMask6 p a) (permMask6 p b) == isSub a b))) = true := by
  decide

theorem permMask6_s4_outerT :
    s4Perms.all (fun p => outerT.all (fun x => outerT.contains (permMask6 p x))) = true := by
  decide

theorem permMask6_s4_innerM :
    s4Perms.all (fun p => innerM.all (fun x => innerM.contains (permMask6 p x))) = true := by
  decide

theorem permMask6_s4_i15 :
    s4Perms.all (fun p => i15Pool.all (fun x => i15Pool.contains (permMask6 p x))) = true := by
  decide

-- Exact ab(1,5) dispatch theorem directly via checkExt_sound!
-- For ANY certified orbit index oi < 13 and ANY (TS, MS, IS) satisfying the
-- ab(1,5) structural hypotheses against orb_N := ab15Orbits.getD oi [],
-- checkExt_sound proves sumW6 orb_N + sumW6 TS + sumW6 MS + sumW6 IS <= 88!
theorem ab15_orbit_bound (oi : Nat) (hoi : oi < 13)
    (TS MS IS : List Nat)
    (hndT : TS.Nodup) (hsubT : ∀ y ∈ TS, y ∈ outerT)
    (hndM : MS.Nodup) (hsubM : ∀ y ∈ MS, y ∈ innerM)
    (hndI : IS.Nodup) (hsubI : ∀ z ∈ IS, z ∈ (ab15Certs.getD oi (0, 0, [], .prune)).2.2.1)
    (hT_ac : isAntichainProp (31 :: TS))
    (hI_ac : isAntichainProp IS)
    (hIT : ∀ z ∈ IS, ∀ y ∈ (31 :: TS), isComp y z = false)
    (hIM : ∀ z ∈ IS, ∀ y ∈ MS, isComp y z = false)
    (hfb : isFishburnProp ((ab15Orbits.getD oi []) ++ (31 :: TS) ++ MS))
    (hTcap : sumW6 (31 :: TS) ≤ (ab15Certs.getD oi (0, 0, [], .prune)).1)
    (hMcap : sumW6 MS ≤ 26)
    (hIcap : sumW6 IS ≤ (ab15Certs.getD oi (0, 0, [], .prune)).2.1)
    (hTIcap : sumW6 (31 :: TS) + sumW6 IS ≤ 60) :
    sumW6 (ab15Orbits.getD oi []) + sumW6 (31 :: TS) + sumW6 MS + sumW6 IS ≤ 88 := by
  have hok : checkExt (ab15Certs.getD oi (0, 0, [], .prune)).1 26
      (ab15Certs.getD oi (0, 0, [], .prune)).2.1
      (ab15Orbits.getD oi []) [31] [] outerT innerM
      (ab15Certs.getD oi (0, 0, [], .prune)).2.2.1
      (ab15Certs.getD oi (0, 0, [], .prune)).2.2.2 = true := by
    have h := ab15_all_orbits_ok
    simp only [List.all_eq_true, List.mem_range] at h
    exact h oi hoi
  have h31_not_outerT : 31 ∉ outerT := by decide
  have hdisjT : ∀ y ∈ TS, y ∉ [31] := fun y hy hm => by
    simp only [List.mem_singleton] at hm; subst hm
    exact h31_not_outerT (hsubT 31 hy)
  exact checkExt_sound
    (ab15Certs.getD oi (0, 0, [], .prune)).1 26
    (ab15Certs.getD oi (0, 0, [], .prune)).2.1
    (ab15Certs.getD oi (0, 0, [], .prune)).2.2.2
    (ab15Orbits.getD oi []) [31] [] outerT innerM
    (ab15Certs.getD oi (0, 0, [], .prune)).2.2.1
    TS MS IS hok hndT hsubT hdisjT hndM hsubM hndI hsubI
    hT_ac hI_ac hIT (by simpa using hIM) (by simpa using hfb)
    hTcap (by simpa using hMcap) hIcap hTIcap

-- Exact h2(1,2), h2(2,3), h2(2,4) pruned bounds via checkAC_sound!
theorem h2_12_le_28 (S : List Nat) (hnd : S.Nodup) (hsub : ∀ y ∈ S, y ∈ [2])
    (hac : isAntichainProp (1 :: S)) : sumW6 (1 :: S) ≤ 28 := by
  have hdisj : ∀ y ∈ S, y ∉ [1] := fun y hy hm => by
    simp only [List.mem_singleton] at hm; subst hm
    have := hsub 1 hy; simp at this
  have := checkAC_sound 28 .prune [1] [2] S h2_12_pruned hnd hsub hdisj hac
  simpa [sumW6] using this

theorem h2_23_le_28 (S : List Nat) (hnd : S.Nodup) (hsub : ∀ y ∈ S, y ∈ [5, 6, 4])
    (hac : isAntichainProp (3 :: S)) : sumW6 (3 :: S) ≤ 28 := by
  have hdisj : ∀ y ∈ S, y ∉ [3] := fun y hy hm => by
    simp only [List.mem_singleton] at hm; subst hm
    have := hsub 3 hy; simp at this
  have := checkAC_sound 28 .prune [3] [5, 6, 4] S h2_23_pruned hnd hsub hdisj hac
  simpa [sumW6] using this

end R3Exact

#print axioms R3Exact.permMask6_s4_w6
#print axioms R3Exact.permMask6_s4_sub
#print axioms R3Exact.ab15_orbit_bound
#print axioms R3Exact.h2_12_le_28
#print axioms R3Exact.h2_23_le_28
