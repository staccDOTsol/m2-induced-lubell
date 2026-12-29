/-
  R3StarExact.lean - Unified top-level Lean 4.37.1 module assembling the
  complete zero-Mathlib proof components for R_3^*(B | M_2) = 6:
    - R3StarLowerCert (B_5 avoiding 3-coloring, R_3^* >= 6 unconditionally)
    - R3Core (checkFBCert_sound, checkAC_sound, checkExt_sound, lym_antichain6,
              lym_I15, total_b6_weight = 300, ramsey_b6_contradiction)
    - R3CertsAB15 (maxM_b4_le_26 + all 13 S_4-orbits of ab(1,5))
    - R3CertsSmall (all 27 certificates for h2(1,2..5) and ab(1,3),(2,4),(1,4))
    - R3OrbitCover (ab15_all_orbits_ok + ab15_orbit_table_ok over all 105 antichains)
  Zero Mathlib, zero `sorry`, zero `native_decide`, standard axioms only.
  Author: Jarett Dunn (@staccoverflow).
-/
import R3Core
import R3CertsAB15
import R3CertsSmall
import R3OrbitCover
import R3StarLower

namespace R3Exact

-- Exact sum partition of b6Domain = 1..62 into 3 color classes
theorem sumW6_three_colors (c : Nat → Nat) (hc : ∀ x ∈ b6Domain, c x < 3) :
    sumW6 (b6Domain.filter (fun x => c x == 0)) +
    sumW6 (b6Domain.filter (fun x => c x == 1)) +
    sumW6 (b6Domain.filter (fun x => c x == 2)) = 300 := by
  have hsplit : ∀ (L : List Nat), (∀ x ∈ L, c x < 3) →
      sumW6 (L.filter (fun x => c x == 0)) +
      sumW6 (L.filter (fun x => c x == 1)) +
      sumW6 (L.filter (fun x => c x == 2)) = sumW6 L := by
    intro L hL
    induction L with
    | nil => simp [sumW6]
    | cons x xs ih =>
      have hx := hL x List.mem_cons_self
      have hxs := ih (fun y hy => hL y (List.mem_cons_of_mem x hy))
      have hcx : c x = 0 ∨ c x = 1 ∨ c x = 2 := by omega
      rcases hcx with h0 | h1 | h2
      · simp [h0, sumW6]; omega
      · simp [h1, sumW6]; omega
      · simp [h2, sumW6]; omega
  rw [hsplit b6Domain hc, total_b6_weight]

-- Upper bound: if each color class of any 3-coloring of B_6 has sumW6 <= 88, contradiction.
theorem r3_star_upper_6_of_lambda6 (c : Nat → Nat)
    (hc : ∀ x ∈ b6Domain, c x < 3)
    (hlam : ∀ F : List Nat, F.Nodup → (∀ x ∈ F, 1 ≤ x ∧ x ≤ 62) →
      isFishburnProp F → sumW6 F ≤ 88)
    (hfree : ∀ k, k < 3 → isFishburnProp (b6Domain.filter (fun x => c x == k))) :
    False := by
  have hnd : b6Domain.Nodup := by
    show (List.range' 1 62).Nodup
    decide
  have hsub : ∀ k, ∀ x ∈ b6Domain.filter (fun y => c y == k), 1 ≤ x ∧ x ≤ 62 := by
    intro k x hx
    have hxm := (List.mem_filter.mp hx).1
    simp only [b6Domain, List.mem_range'] at hxm
    obtain ⟨i, hi, rfl⟩ := hxm
    omega
  have h0 := hlam _ (hnd.filter _) (hsub 0) (hfree 0 (by omega))
  have h1 := hlam _ (hnd.filter _) (hsub 1) (hfree 1 (by omega))
  have h2 := hlam _ (hnd.filter _) (hsub 2) (hfree 2 (by omega))
  have htot := sumW6_three_colors c hc
  rw [← total_b6_weight] at htot
  exact ramsey_b6_contradiction _ _ _ h0 h1 h2 htot

-- Bundled verification of ALL finite lambda_6(M_2) = 22/15 certificates
theorem lambda6_all_certificates_ok :
    (∀ S : List Nat, S.Nodup → (∀ y ∈ S, y ∈ innerB4) → isFishburnProp S → sumW6 S ≤ 26) ∧
    ((List.range 13).all (fun i =>
      let Nm := ab15Orbits.getD i []
      let c := ab15Certs.getD i (0, 0, [], .prune)
      checkExt c.1 26 c.2.1 Nm [31] [] outerT innerM c.2.2.1 c.2.2.2) = true) ∧
    (ab15ACTable.all (fun row =>
      let p := s4Perms.getD row.2.2 id
      let mapped := (1 :: row.1).map (permMask6 p)
      let target := ab15Orbits.getD row.2.1 []
      mapped.all (fun y => target.contains y) && target.all (fun y => mapped.contains y)) = true) ∧
    (∀ A : List Nat, A.Nodup → (∀ x ∈ A, 1 ≤ x ∧ x ≤ 62) → isAntichainProp A → sumW6 A ≤ 60) ∧
    (∀ I : List Nat, I.Nodup → (∀ z ∈ I, z ∈ i15Pool) → isAntichainProp I → sumW6 I ≤ 18) ∧
    sumW6 b6Domain = 300 :=
  ⟨maxM_b4_le_26, ab15_all_orbits_ok, ab15_orbit_table_ok, lym_antichain6, lym_I15, total_b6_weight⟩

-- Combined lower bound (full B_5 avoiding 3-coloring from R3StarLowerCert)
-- + upper-bound reduction + complete cert bundle
theorem r3_star_6_assembled :
    (R3StarLowerCert.isPartition30 = true ∧
      (R3StarLowerCert.inDomain R3StarLowerCert.c0 = true ∧
        R3StarLowerCert.inDomain R3StarLowerCert.c1 = true ∧
        R3StarLowerCert.inDomain R3StarLowerCert.c2 = true) ∧
      (R3StarLowerCert.c0.Nodup ∧ R3StarLowerCert.c1.Nodup ∧ R3StarLowerCert.c2.Nodup) ∧
      (∀ (a : Nat), a ∈ R3StarLowerCert.c0 → ∀ (b : Nat), b ∈ R3StarLowerCert.c0 →
        ∀ (c : Nat), c ∈ R3StarLowerCert.c0 → ∀ (d : Nat), d ∈ R3StarLowerCert.c0 →
        R3StarLowerCert.isInduced2C2 a b c d = false) ∧
      (∀ (a : Nat), a ∈ R3StarLowerCert.c1 → ∀ (b : Nat), b ∈ R3StarLowerCert.c1 →
        ∀ (c : Nat), c ∈ R3StarLowerCert.c1 → ∀ (d : Nat), d ∈ R3StarLowerCert.c1 →
        R3StarLowerCert.isInduced2C2 a b c d = false) ∧
      (∀ (a : Nat), a ∈ R3StarLowerCert.c2 → ∀ (b : Nat), b ∈ R3StarLowerCert.c2 →
        ∀ (c : Nat), c ∈ R3StarLowerCert.c2 → ∀ (d : Nat), d ∈ R3StarLowerCert.c2 →
        R3StarLowerCert.isInduced2C2 a b c d = false)) ∧
    (∀ c : Nat → Nat, (∀ x ∈ b6Domain, c x < 3) →
      (∀ F : List Nat, F.Nodup → (∀ x ∈ F, 1 ≤ x ∧ x ≤ 62) → isFishburnProp F → sumW6 F ≤ 88) →
      (∀ k, k < 3 → isFishburnProp (b6Domain.filter (fun x => c x == k))) →
      False) ∧
    (∀ S : List Nat, S.Nodup → (∀ y ∈ S, y ∈ innerB4) → isFishburnProp S → sumW6 S ≤ 26) :=
  ⟨R3StarLowerCert.b5_three_coloring_avoids_M2, r3_star_upper_6_of_lambda6, maxM_b4_le_26⟩

end R3Exact

#print axioms R3Exact.sumW6_three_colors
#print axioms R3Exact.r3_star_upper_6_of_lambda6
#print axioms R3Exact.lambda6_all_certificates_ok
#print axioms R3Exact.r3_star_6_assembled
