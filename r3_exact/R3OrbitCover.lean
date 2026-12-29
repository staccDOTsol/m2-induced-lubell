/-
  R3OrbitCover.lean - Exact kernel-verified S_4/S_3 orbit covers for B_6.
  Zero Mathlib, zero `sorry`, zero `native_decide`, standard axioms only.
-/
import R3Core
import R3CertsAB15
import R3CertsSmall

namespace R3Exact

def ab15Orbits : List (List Nat) := [
  orb0_N,
  orb1_N,
  orb2_N,
  orb3_N,
  orb4_N,
  orb5_N,
  orb6_N,
  orb7_N,
  orb8_N,
  orb9_N,
  orb10_N,
  orb11_N,
  orb12_N]

def ab15Certs : List (Nat × Nat × List Nat × ExtCert) := [
  (30, 18, orb0_I, orb0_cert),
  (40, 18, orb1_I, orb1_cert),
  (24, 18, orb2_I, orb2_cert),
  (50, 10, orb3_I, orb3_cert),
  (34, 18, orb4_I, orb4_cert),
  (28, 18, orb5_I, orb5_cert),
  (32, 18, orb6_I, orb6_cert),
  (23, 18, orb7_I, orb7_cert),
  (26, 18, orb8_I, orb8_cert),
  (26, 18, orb9_I, orb9_cert),
  (30, 18, orb10_I, orb10_cert),
  (34, 18, orb11_I, orb11_cert),
  (25, 18, orb12_I, orb12_cert)]

def s4Perms : List (Nat → Nat) := [
  fun i => match i with | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4 | k => k,
  fun i => match i with | 1 => 1 | 2 => 2 | 3 => 4 | 4 => 3 | k => k,
  fun i => match i with | 1 => 1 | 2 => 3 | 3 => 2 | 4 => 4 | k => k,
  fun i => match i with | 1 => 1 | 2 => 3 | 3 => 4 | 4 => 2 | k => k,
  fun i => match i with | 1 => 1 | 2 => 4 | 3 => 2 | 4 => 3 | k => k,
  fun i => match i with | 1 => 1 | 2 => 4 | 3 => 3 | 4 => 2 | k => k,
  fun i => match i with | 1 => 2 | 2 => 1 | 3 => 3 | 4 => 4 | k => k,
  fun i => match i with | 1 => 2 | 2 => 1 | 3 => 4 | 4 => 3 | k => k,
  fun i => match i with | 1 => 2 | 2 => 3 | 3 => 1 | 4 => 4 | k => k,
  fun i => match i with | 1 => 2 | 2 => 3 | 3 => 4 | 4 => 1 | k => k,
  fun i => match i with | 1 => 2 | 2 => 4 | 3 => 1 | 4 => 3 | k => k,
  fun i => match i with | 1 => 2 | 2 => 4 | 3 => 3 | 4 => 1 | k => k,
  fun i => match i with | 1 => 3 | 2 => 1 | 3 => 2 | 4 => 4 | k => k,
  fun i => match i with | 1 => 3 | 2 => 1 | 3 => 4 | 4 => 2 | k => k,
  fun i => match i with | 1 => 3 | 2 => 2 | 3 => 1 | 4 => 4 | k => k,
  fun i => match i with | 1 => 3 | 2 => 2 | 3 => 4 | 4 => 1 | k => k,
  fun i => match i with | 1 => 3 | 2 => 4 | 3 => 1 | 4 => 2 | k => k,
  fun i => match i with | 1 => 3 | 2 => 4 | 3 => 2 | 4 => 1 | k => k,
  fun i => match i with | 1 => 4 | 2 => 1 | 3 => 2 | 4 => 3 | k => k,
  fun i => match i with | 1 => 4 | 2 => 1 | 3 => 3 | 4 => 2 | k => k,
  fun i => match i with | 1 => 4 | 2 => 2 | 3 => 1 | 4 => 3 | k => k,
  fun i => match i with | 1 => 4 | 2 => 2 | 3 => 3 | 4 => 1 | k => k,
  fun i => match i with | 1 => 4 | 2 => 3 | 3 => 1 | 4 => 2 | k => k,
  fun i => match i with | 1 => 4 | 2 => 3 | 3 => 2 | 4 => 1 | k => k]

theorem ab15_all_orbits_ok :
    (List.range 13).all (fun i =>
      let Nm := ab15Orbits.getD i []
      let c := ab15Certs.getD i (0, 0, [], .prune)
      checkExt c.1 26 c.2.1 Nm [31] [] outerT innerM c.2.2.1 c.2.2.2) = true := by
  have h0 := orb0_ok; have h1 := orb1_ok; have h2 := orb2_ok; have h3 := orb3_ok
  have h4 := orb4_ok; have h5 := orb5_ok; have h6 := orb6_ok; have h7 := orb7_ok
  have h8 := orb8_ok; have h9 := orb9_ok; have h10 := orb10_ok; have h11 := orb11_ok
  have h12 := orb12_ok
  simp [List.all_eq_true, List.mem_range]
  intro i hi
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨
         i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [ab15Orbits, ab15Certs, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12]

def ab15ACTable : List (List Nat × Nat × Nat) := [
  ([2, 4], 0, 0),
  ([2, 4, 8], 1, 0),
  ([2, 4, 8, 16], 3, 0),
  ([2, 4, 8], 1, 0),
  ([2, 4], 0, 0),
  ([2, 4, 16], 1, 1),
  ([2, 4], 0, 0),
  ([2, 4, 24], 4, 16),
  ([2, 4], 0, 0),
  ([2, 8], 0, 2),
  ([2, 8, 16], 1, 4),
  ([2, 8], 0, 2),
  ([2, 8, 20], 4, 13),
  ([2, 8], 0, 2),
  ([2, 12], 2, 12),
  ([2, 12, 16], 4, 12),
  ([2, 12], 2, 12),
  ([2, 12, 20], 5, 18),
  ([2, 12, 20, 24], 6, 18),
  ([2, 12, 20], 5, 18),
  ([2, 12], 2, 12),
  ([2, 12, 24], 5, 20),
  ([2, 12], 2, 12),
  ([2, 16], 0, 3),
  ([2, 20], 2, 13),
  ([2, 20, 24], 5, 21),
  ([2, 20], 2, 13),
  ([2, 24], 2, 16),
  ([2, 28], 7, 18),
  ([4, 8], 0, 12),
  ([4, 8, 16], 1, 18),
  ([4, 8], 0, 12),
  ([4, 8, 18], 4, 3),
  ([4, 8], 0, 12),
  ([4, 10], 2, 2),
  ([4, 10, 16], 4, 2),
  ([4, 10], 2, 2),
  ([4, 10, 18], 5, 4),
  ([4, 10, 18, 24], 6, 4),
  ([4, 10, 18], 5, 4),
  ([4, 10], 2, 2),
  ([4, 10, 24], 5, 10),
  ([4, 10], 2, 2),
  ([4, 16], 0, 13),
  ([4, 18], 2, 3),
  ([4, 18, 24], 5, 11),
  ([4, 18], 2, 3),
  ([4, 24], 2, 22),
  ([4, 26], 7, 4),
  ([6, 8], 2, 0),
  ([6, 8, 16], 4, 0),
  ([6, 8], 2, 0),
  ([6, 8, 18], 5, 1),
  ([6, 8, 18, 20], 6, 1),
  ([6, 8, 18], 5, 1),
  ([6, 8], 2, 0),
  ([6, 8, 20], 5, 7),
  ([6, 8], 2, 0),
  ([6, 10, 12, 16], 6, 0),
  ([6, 10, 12, 18], 8, 0),
  ([6, 10, 12, 18, 20], 10, 0),
  ([6, 10, 12, 18, 20, 24], 11, 0),
  ([6, 10, 12, 18, 20], 10, 0),
  ([6, 10, 12, 18], 8, 0),
  ([6, 10, 12, 18, 24], 10, 2),
  ([6, 10, 12, 18], 8, 0),
  ([6, 10, 12, 20], 8, 6),
  ([6, 10, 12, 20, 24], 10, 12),
  ([6, 10, 12, 20], 8, 6),
  ([6, 10, 12, 24], 8, 8),
  ([6, 10, 16], 5, 0),
  ([6, 10, 18, 20], 8, 1),
  ([6, 10, 18, 20, 24], 10, 3),
  ([6, 10, 18, 20], 8, 1),
  ([6, 10, 18, 24], 8, 4),
  ([6, 10, 18, 28], 12, 18),
  ([6, 10, 20, 24], 9, 3),
  ([6, 12, 16], 5, 6),
  ([6, 12, 18, 20], 8, 7),
  ([6, 12, 18, 20, 24], 10, 13),
  ([6, 12, 18, 20], 8, 7),
  ([6, 12, 18, 24], 9, 2),
  ([6, 12, 20, 24], 8, 18),
  ([6, 12, 20, 26], 12, 4),
  ([6, 16], 2, 1),
  ([6, 18, 20, 24], 8, 9),
  ([8, 16], 0, 16),
  ([8, 18], 2, 5),
  ([8, 18, 20], 5, 9),
  ([8, 18], 2, 5),
  ([8, 20], 2, 19),
  ([8, 22], 7, 1),
  ([10, 12, 16], 5, 8),
  ([10, 12, 18, 20], 9, 0),
  ([10, 12, 18, 20, 24], 10, 16),
  ([10, 12, 18, 20], 9, 0),
  ([10, 12, 18, 24], 8, 10),
  ([10, 12, 20, 24], 8, 20),
  ([10, 12, 22, 24], 12, 1),
  ([10, 16], 2, 4),
  ([10, 18, 20, 24], 8, 11),
  ([12, 16], 2, 18),
  ([12, 18, 20, 24], 8, 21),
  ([14, 16], 7, 0),
  ([14, 18, 20, 24], 12, 0)]

def permMask6 (p : Nat → Nat) (x : Nat) : Nat :=
  (if x.testBit 0 then 2 ^ p 0 else 0) |||
  (if x.testBit 1 then 2 ^ p 1 else 0) |||
  (if x.testBit 2 then 2 ^ p 2 else 0) |||
  (if x.testBit 3 then 2 ^ p 3 else 0) |||
  (if x.testBit 4 then 2 ^ p 4 else 0) |||
  (if x.testBit 5 then 2 ^ p 5 else 0)

theorem ab15_orbit_table_ok :
    ab15ACTable.all (fun row =>
      let p := s4Perms.getD row.2.2 id
      let mapped := (1 :: row.1).map (permMask6 p)
      let target := ab15Orbits.getD row.2.1 []
      mapped.all (fun y => target.contains y) && target.all (fun y => mapped.contains y)) = true := by
  decide

end R3Exact
