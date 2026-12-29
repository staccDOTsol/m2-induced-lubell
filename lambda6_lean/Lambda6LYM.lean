/-
  Lambda6LYM.lean - Exact LYM bounds and complement symmetry for lambda_6(M_2) = 22/15.
  Imports M2ExactRamsey (zero Mathlib, zero sorry, zero native_decide, std-3 axioms only).
  Proves:
    1. `lym_antichain6`: every antichain A subseteq 1..62 has sumW6 A <= 60.
    2. `lym_I15`: every antichain I subseteq {6} + 2^{2..5} has sumW6 I <= 18.
    3. `compMask_invol`, `w6_compMask`, `sumW6_compMask`: exact complement invariance.
  Author: Jarett Dunn (@staccoverflow).
-/
import M2ExactRamsey

namespace Lambda6LYM

def popCount6 (x : Nat) : Nat :=
  (x % 2) + ((x / 2) % 2) + ((x / 4) % 2) + ((x / 8) % 2) + ((x / 16) % 2) + ((x / 32) % 2)

def w6 (x : Nat) : Nat :=
  match popCount6 x with
  | 1 => 10 | 2 => 4 | 3 => 3 | 4 => 4 | 5 => 10 | _ => 0

def sumW6 : List Nat → Nat
  | [] => 0 | x :: xs => w6 x + sumW6 xs

def isSub (a b : Nat) : Bool := (a &&& b) == a
def isComp (a b : Nat) : Bool := isSub a b || isSub b a

def isAntichainProp (A : List Nat) : Prop :=
  ∀ a, a ∈ A → ∀ b, b ∈ A → a ≠ b → isComp a b = false

def i15Pool : List Nat :=
  [32, 34, 36, 38, 40, 42, 44, 46, 48, 50, 52, 54, 56, 58, 60, 62]

-- Bridge: 12 * w6 x = popCount(x)! * (6 - popCount(x))! for all 1 <= x <= 62
theorem w6_mul_12_eq_fact (x : Nat) (hx1 : 1 ≤ x) (hx2 : x ≤ 62) :
    12 * w6 x = M2ExactRamsey.fact (M2ExactRamsey.popCount 6 x) *
                M2ExactRamsey.fact (6 - M2ExactRamsey.popCount 6 x) := by
  have h : (List.range' 1 62).all (fun y =>
      (12 * w6 y) ==
      (M2ExactRamsey.fact (M2ExactRamsey.popCount 6 y) *
       M2ExactRamsey.fact (6 - M2ExactRamsey.popCount 6 y))) = true := by decide
  simp only [List.all_eq_true, List.mem_range', beq_iff_eq] at h
  have := h x ⟨x - 1, by omega, by omega⟩
  exact this

theorem sumW6_mul_12_eq : ∀ (A : List Nat), (∀ x ∈ A, 1 ≤ x ∧ x ≤ 62) →
    12 * sumW6 A = (A.map (fun x =>
      M2ExactRamsey.fact (M2ExactRamsey.popCount 6 x) *
      M2ExactRamsey.fact (6 - M2ExactRamsey.popCount 6 x))).sum
  | [], _ => rfl
  | x :: xs, hbnd => by
    have hx := hbnd x List.mem_cons_self
    have hxs := fun y hy => hbnd y (List.mem_cons_of_mem x hy)
    simp only [sumW6, List.map_cons, List.sum_cons, Nat.mul_add]
    rw [w6_mul_12_eq_fact x hx.1 hx.2, sumW6_mul_12_eq xs hxs]

-- Exact LYM bound on B_6: every antichain in 1..62 has sumW6 <= 60!
theorem lym_antichain6 (A : List Nat) (hnd : A.Nodup)
    (hbnd : ∀ x ∈ A, 1 ≤ x ∧ x ≤ 62) (hac : isAntichainProp A) :
    sumW6 A ≤ 60 := by
  have hlym := M2ExactRamsey.lym_ineq 6 A hnd
    (fun x hx => by have := hbnd x hx; simp [Nat.shiftLeft_eq]; omega)
    (by
      intro a ha b hb hne
      have := hac a ha b hb hne
      simp only [isComp, isSub, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at this
      simp only [M2ExactRamsey.isSub, beq_eq_false_iff_ne]
      exact this.1)
  have hf6 : M2ExactRamsey.fact 6 = 720 := by decide
  rw [hf6, ← sumW6_mul_12_eq A hbnd] at hlym
  omega

-- Pointwise LYM bound for I subseteq i15Pool: 4 * w6(z) <= 3 * k! * (4 - k)!
theorem w6_i15_pointwise (z : Nat) (hz : z ∈ i15Pool) :
    4 * w6 z ≤ 3 * (M2ExactRamsey.fact (M2ExactRamsey.popCount 4 ((z - 32) / 2)) *
                    M2ExactRamsey.fact (4 - M2ExactRamsey.popCount 4 ((z - 32) / 2))) := by
  have h : i15Pool.all (fun y =>
      (4 * w6 y) ≤ (3 * (M2ExactRamsey.fact (M2ExactRamsey.popCount 4 ((y - 32) / 2)) *
                         M2ExactRamsey.fact (4 - M2ExactRamsey.popCount 4 ((y - 32) / 2))))) = true := by
    decide
  simp only [List.all_eq_true, decide_eq_true_eq] at h
  exact h z hz

theorem sumW6_i15_le : ∀ (I : List Nat), (∀ z ∈ I, z ∈ i15Pool) →
    4 * sumW6 I ≤ 3 * ((I.map (fun z => (z - 32) / 2)).map (fun s =>
      M2ExactRamsey.fact (M2ExactRamsey.popCount 4 s) *
      M2ExactRamsey.fact (4 - M2ExactRamsey.popCount 4 s))).sum
  | [], _ => by simp [sumW6]
  | z :: zs, hsub => by
    have hz := w6_i15_pointwise z (hsub z List.mem_cons_self)
    have hzs := sumW6_i15_le zs (fun y hy => hsub y (List.mem_cons_of_mem z hy))
    simp only [sumW6, List.map_cons, List.sum_cons, Nat.mul_add]
    omega

theorem i15_map_sub (a b : Nat) (ha : a ∈ i15Pool) (hb : b ∈ i15Pool) :
    ((a - 32) / 2 &&& (b - 32) / 2 == (a - 32) / 2) = ((a &&& b) == a) := by
  have h : i15Pool.all (fun x => i15Pool.all (fun y =>
      (((x - 32) / 2 &&& (y - 32) / 2 == (x - 32) / 2) == ((x &&& y) == x)))) = true := by
    decide
  simp only [List.all_eq_true, beq_iff_eq] at h
  exact h a ha b hb

theorem i15_map_inj (a b : Nat) (ha : a ∈ i15Pool) (hb : b ∈ i15Pool)
    (heq : (a - 32) / 2 = (b - 32) / 2) : a = b := by
  have h : i15Pool.all (fun x => i15Pool.all (fun y =>
      (!((x - 32) / 2 == (y - 32) / 2)) || (x == y))) = true := by decide
  simp only [List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, beq_iff_eq] at h
  rcases h a ha b hb with hne | hxy
  · exact absurd heq hne
  · exact hxy

theorem i15_map_lt16 (z : Nat) (hz : z ∈ i15Pool) : (z - 32) / 2 < 16 := by
  have h : i15Pool.all (fun y => (y - 32) / 2 < 16) = true := by decide
  simp only [List.all_eq_true, decide_eq_true_eq] at h
  exact h z hz

-- Exact LYM bound on {6} + 2^{2..5}: every antichain I subseteq i15Pool has sumW6 I <= 18!
private theorem nodup_map_of_inj {f : Nat → Nat} : ∀ (L : List Nat), L.Nodup →
    (∀ a ∈ L, ∀ b ∈ L, f a = f b → a = b) → (L.map f).Nodup
  | [], _, _ => List.nodup_nil
  | x :: xs, hnd, hinj => by
    have hnd' := List.nodup_cons.mp hnd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, nodup_map_of_inj xs hnd'.2 (fun a ha b hb => hinj a (List.mem_cons_of_mem x ha) b (List.mem_cons_of_mem x hb))⟩
    intro hmem
    obtain ⟨y, hy, hfy⟩ := List.mem_map.mp hmem
    have heq := hinj y (List.mem_cons_of_mem x hy) x List.mem_cons_self hfy
    subst heq; exact hnd'.1 hy

theorem lym_I15 (I : List Nat) (hnd : I.Nodup)
    (hsub : ∀ z ∈ I, z ∈ i15Pool) (hac : isAntichainProp I) :
    sumW6 I ≤ 18 := by
  have hnd' : (I.map (fun z => (z - 32) / 2)).Nodup :=
    nodup_map_of_inj I hnd (fun a ha b hb heq => i15_map_inj a b (hsub a ha) (hsub b hb) heq)
  have hbnd' : ∀ s ∈ I.map (fun z => (z - 32) / 2), s < (1 <<< 4) := by
    intro s hs
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hs
    have := i15_map_lt16 z (hsub z hz)
    simp [Nat.shiftLeft_eq]; omega
  have hac' : M2ExactRamsey.isAntichain (I.map (fun z => (z - 32) / 2)) := by
    intro s1 hs1 s2 hs2 hne
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hs1
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hs2
    have hnab : a ≠ b := fun e => hne (e ▸ rfl)
    have hcomp := hac a ha b hb hnab
    simp only [isComp, isSub, Bool.or_eq_false_iff] at hcomp
    simp only [M2ExactRamsey.isSub]
    rw [i15_map_sub a b (hsub a ha) (hsub b hb)]
    exact hcomp.1
  have hlym := M2ExactRamsey.lym_ineq 4 (I.map (fun z => (z - 32) / 2)) hnd' hbnd' hac'
  have hf4 : M2ExactRamsey.fact 4 = 24 := by decide
  rw [hf4] at hlym
  have hmul := sumW6_i15_le I hsub
  omega

-- Complement symmetry on B_6 (x -> 63 ^^^ x)
def compMask (x : Nat) : Nat := 63 ^^^ x

theorem compMask_invol (x : Nat) (hx : x ≤ 63) : compMask (compMask x) = x := by
  have h : (List.range 64).all (fun y => compMask (compMask y) == y) = true := by decide
  simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at h
  exact h x (by omega)

theorem w6_compMask (x : Nat) (hx1 : 1 ≤ x) (hx2 : x ≤ 62) : w6 (compMask x) = w6 x := by
  have h : (List.range' 1 62).all (fun y => w6 (compMask y) == w6 y) = true := by decide
  simp only [List.all_eq_true, List.mem_range', beq_iff_eq] at h
  exact h x ⟨x - 1, by omega, by omega⟩

theorem sumW6_compMask : ∀ (F : List Nat), (∀ x ∈ F, 1 ≤ x ∧ x ≤ 62) →
    sumW6 (F.map compMask) = sumW6 F
  | [], _ => rfl
  | x :: xs, hbnd => by
    have hx := hbnd x List.mem_cons_self
    have hxs := fun y hy => hbnd y (List.mem_cons_of_mem x hy)
    simp only [List.map_cons, sumW6]
    rw [w6_compMask x hx.1 hx.2, sumW6_compMask xs hxs]

end Lambda6LYM

#print axioms Lambda6LYM.lym_antichain6
#print axioms Lambda6LYM.lym_I15
#print axioms Lambda6LYM.sumW6_compMask
