/-
  R3SmallOrbitCover.lean - Exact kernel-verified stabilizer orbit tables
  covering every LYM-hard antichain N for h2(1,3), h2(1,4), h2(1,5),
  ab(1,3), ab(2,4), and ab(1,4).
  Zero Mathlib, zero `sorry`, zero `native_decide`, standard axioms only.
  Author: Jarett Dunn (@staccoverflow).
-/
import R3Core
import R3OrbitCover

namespace R3Exact

def h2_13Perms : List (Nat → Nat) := [
  fun i => match i with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4 | 5 => 5 | k => k]

def h2_13Orbits : List (List Nat) := [
  [1, 2, 4]]

def h2_13Table : List (List Nat × Nat × Nat) := [
  ([1, 2, 4], 0, 0)]

theorem h2_13Perms_valid :
    h2_13Perms.all (fun p =>
      ((List.range 6).all (fun i => p i < 6)) &&
      ((List.range 6).all (fun i => (List.range 6).all (fun j => !(p i == p j) || (i == j)))) &&
      (permMask6 p 1 == 1) && (permMask6 p 7 == 7)) = true := by decide

theorem h2_13_orbit_table_ok :
    h2_13Table.all (fun row =>
      let p := h2_13Perms.getD row.2.2 id
      let mapped := row.1.map (permMask6 p)
      let target := h2_13Orbits.getD row.2.1 []
      mapped.all (fun y => target.contains y) && target.all (fun y => mapped.contains y)) = true := by
  decide

def h2_14Perms : List (Nat → Nat) := [
  fun i => match i with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4 | 5 => 5 | k => k,
  fun i => match i with | 0 => 0 | 1 => 1 | 2 => 3 | 3 => 2 | 4 => 4 | 5 => 5 | k => k,
  fun i => match i with | 0 => 0 | 1 => 3 | 2 => 1 | 3 => 2 | 4 => 4 | 5 => 5 | k => k]

def h2_14Orbits : List (List Nat) := [
  [1, 2, 4],
  [1, 2, 4, 8]]

def h2_14Table : List (List Nat × Nat × Nat) := [
  ([1, 2, 4], 0, 0),
  ([1, 2, 4, 8], 1, 0),
  ([1, 2, 8], 0, 1),
  ([1, 4, 8], 0, 2)]

theorem h2_14Perms_valid :
    h2_14Perms.all (fun p =>
      ((List.range 6).all (fun i => p i < 6)) &&
      ((List.range 6).all (fun i => (List.range 6).all (fun j => !(p i == p j) || (i == j)))) &&
      (permMask6 p 1 == 1) && (permMask6 p 15 == 15)) = true := by decide

theorem h2_14_orbit_table_ok :
    h2_14Table.all (fun row =>
      let p := h2_14Perms.getD row.2.2 id
      let mapped := row.1.map (permMask6 p)
      let target := h2_14Orbits.getD row.2.1 []
      mapped.all (fun y => target.contains y) && target.all (fun y => mapped.contains y)) = true := by
  decide

def h2_15Perms : List (Nat → Nat) := [
  fun i => match i with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4 | 5 => 5 | k => k,
  fun i => match i with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 4 | 4 => 3 | 5 => 5 | k => k,
  fun i => match i with | 0 => 0 | 1 => 3 | 2 => 4 | 3 => 1 | 4 => 2 | 5 => 5 | k => k,
  fun i => match i with | 0 => 0 | 1 => 1 | 2 => 3 | 3 => 2 | 4 => 4 | 5 => 5 | k => k,
  fun i => match i with | 0 => 0 | 1 => 1 | 2 => 4 | 3 => 2 | 4 => 3 | 5 => 5 | k => k,
  fun i => match i with | 0 => 0 | 1 => 3 | 2 => 1 | 3 => 4 | 4 => 2 | 5 => 5 | k => k,
  fun i => match i with | 0 => 0 | 1 => 3 | 2 => 1 | 3 => 2 | 4 => 4 | 5 => 5 | k => k,
  fun i => match i with | 0 => 0 | 1 => 4 | 2 => 1 | 3 => 2 | 4 => 3 | 5 => 5 | k => k,
  fun i => match i with | 0 => 0 | 1 => 1 | 2 => 3 | 3 => 4 | 4 => 2 | 5 => 5 | k => k]

def h2_15Orbits : List (List Nat) := [
  [1, 2, 4],
  [1, 2, 4, 8],
  [1, 2, 4, 8, 16],
  [1, 6, 8, 16],
  [1, 6, 10, 12, 16],
  [1, 6, 10, 12, 18, 20],
  [1, 6, 10, 12, 18, 20, 24]]

def h2_15Table : List (List Nat × Nat × Nat) := [
  ([1, 2, 4], 0, 0),
  ([1, 2, 4, 8], 1, 0),
  ([1, 2, 4, 8, 16], 2, 0),
  ([1, 2, 4, 16], 1, 1),
  ([1, 2, 4, 24], 3, 2),
  ([1, 2, 8], 0, 3),
  ([1, 2, 8, 16], 1, 4),
  ([1, 2, 8, 20], 3, 5),
  ([1, 2, 12, 16], 3, 6),
  ([1, 2, 12, 20, 24], 4, 7),
  ([1, 2, 16], 0, 8),
  ([1, 4, 8], 0, 6),
  ([1, 4, 8, 16], 1, 7),
  ([1, 4, 8, 18], 3, 8),
  ([1, 4, 10, 16], 3, 3),
  ([1, 4, 10, 18, 24], 4, 4),
  ([1, 4, 16], 0, 5),
  ([1, 6, 8, 16], 3, 0),
  ([1, 6, 8, 18, 20], 4, 1),
  ([1, 6, 10, 12, 16], 4, 0),
  ([1, 6, 10, 12, 18, 20], 5, 0),
  ([1, 6, 10, 12, 18, 20, 24], 6, 0),
  ([1, 6, 10, 12, 18, 24], 5, 3),
  ([1, 6, 10, 12, 20, 24], 5, 6),
  ([1, 6, 10, 18, 20, 24], 5, 8),
  ([1, 6, 12, 18, 20, 24], 5, 5),
  ([1, 8, 16], 0, 2),
  ([1, 10, 12, 18, 20, 24], 5, 2)]

theorem h2_15Perms_valid :
    h2_15Perms.all (fun p =>
      ((List.range 6).all (fun i => p i < 6)) &&
      ((List.range 6).all (fun i => (List.range 6).all (fun j => !(p i == p j) || (i == j)))) &&
      (permMask6 p 1 == 1) && (permMask6 p 31 == 31)) = true := by decide

theorem h2_15_orbit_table_ok :
    h2_15Table.all (fun row =>
      let p := h2_15Perms.getD row.2.2 id
      let mapped := row.1.map (permMask6 p)
      let target := h2_15Orbits.getD row.2.1 []
      mapped.all (fun y => target.contains y) && target.all (fun y => mapped.contains y)) = true := by
  decide

def ab_13Perms : List (Nat → Nat) := [
  fun i => match i with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4 | 5 => 5 | k => k]

def ab_13Orbits : List (List Nat) := [
  [1, 2, 4]]

def ab_13Table : List (List Nat × Nat × Nat) := [
  ([1, 2, 4], 0, 0)]

theorem ab_13Perms_valid :
    ab_13Perms.all (fun p =>
      ((List.range 6).all (fun i => p i < 6)) &&
      ((List.range 6).all (fun i => (List.range 6).all (fun j => !(p i == p j) || (i == j)))) &&
      (permMask6 p 1 == 1) && (permMask6 p 7 == 7)) = true := by decide

theorem ab_13_orbit_table_ok :
    ab_13Table.all (fun row =>
      let p := ab_13Perms.getD row.2.2 id
      let mapped := row.1.map (permMask6 p)
      let target := ab_13Orbits.getD row.2.1 []
      mapped.all (fun y => target.contains y) && target.all (fun y => mapped.contains y)) = true := by
  decide

def ab_24Perms : List (Nat → Nat) := [
  fun i => match i with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4 | 5 => 5 | k => k,
  fun i => match i with | 0 => 0 | 1 => 1 | 2 => 3 | 3 => 2 | 4 => 4 | 5 => 5 | k => k]

def ab_24Orbits : List (List Nat) := [
  [1, 2, 4],
  [1, 2, 4, 8],
  [1, 2, 8],
  [1, 2, 12],
  [3, 4, 8],
  [3, 5, 6, 9, 10, 12]]

def ab_24Table : List (List Nat × Nat × Nat) := [
  ([1, 2, 4], 0, 0),
  ([1, 2, 4, 8], 1, 0),
  ([1, 2, 8], 0, 1),
  ([1, 2, 12], 3, 0),
  ([3, 4, 8], 4, 0),
  ([3, 5, 6, 9, 10, 12], 5, 0)]

theorem ab_24Perms_valid :
    ab_24Perms.all (fun p =>
      ((List.range 6).all (fun i => p i < 6)) &&
      ((List.range 6).all (fun i => (List.range 6).all (fun j => !(p i == p j) || (i == j)))) &&
      (permMask6 p 3 == 3) && (permMask6 p 15 == 15)) = true := by decide

theorem ab_24_orbit_table_ok :
    ab_24Table.all (fun row =>
      let p := ab_24Perms.getD row.2.2 id
      let mapped := row.1.map (permMask6 p)
      let target := ab_24Orbits.getD row.2.1 []
      mapped.all (fun y => target.contains y) && target.all (fun y => mapped.contains y)) = true := by
  decide

def ab_14Perms : List (Nat → Nat) := [
  fun i => match i with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4 | 5 => 5 | k => k,
  fun i => match i with | 0 => 0 | 1 => 1 | 2 => 3 | 3 => 2 | 4 => 4 | 5 => 5 | k => k,
  fun i => match i with | 0 => 0 | 1 => 3 | 2 => 1 | 3 => 2 | 4 => 4 | 5 => 5 | k => k,
  fun i => match i with | 0 => 0 | 1 => 2 | 2 => 1 | 3 => 3 | 4 => 4 | 5 => 5 | k => k,
  fun i => match i with | 0 => 0 | 1 => 2 | 2 => 3 | 3 => 1 | 4 => 4 | 5 => 5 | k => k]

def ab_14Orbits : List (List Nat) := [
  [1, 2],
  [1, 2, 4],
  [1, 2, 4, 8],
  [1, 6, 8],
  [1, 6],
  [1, 6, 10],
  [1, 6, 10, 12]]

def ab_14Table : List (List Nat × Nat × Nat) := [
  ([1, 2], 0, 0),
  ([1, 2, 4], 1, 0),
  ([1, 2, 4, 8], 2, 0),
  ([1, 2, 8], 1, 1),
  ([1, 2, 12], 3, 2),
  ([1, 4], 0, 3),
  ([1, 4, 8], 1, 2),
  ([1, 4, 10], 3, 1),
  ([1, 6], 4, 0),
  ([1, 6, 8], 3, 0),
  ([1, 6, 10], 5, 0),
  ([1, 6, 10, 12], 6, 0),
  ([1, 6, 12], 5, 3),
  ([1, 8], 0, 4),
  ([1, 10], 4, 1),
  ([1, 10, 12], 5, 4),
  ([1, 12], 4, 2)]

theorem ab_14Perms_valid :
    ab_14Perms.all (fun p =>
      ((List.range 6).all (fun i => p i < 6)) &&
      ((List.range 6).all (fun i => (List.range 6).all (fun j => !(p i == p j) || (i == j)))) &&
      (permMask6 p 1 == 1) && (permMask6 p 15 == 15)) = true := by decide

theorem ab_14_orbit_table_ok :
    ab_14Table.all (fun row =>
      let p := ab_14Perms.getD row.2.2 id
      let mapped := row.1.map (permMask6 p)
      let target := ab_14Orbits.getD row.2.1 []
      mapped.all (fun y => target.contains y) && target.all (fun y => mapped.contains y)) = true := by
  decide

end R3Exact
