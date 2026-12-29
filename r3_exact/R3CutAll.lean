/-
  R3CutAll.lean - Completes `cutB15_le_88` and unified `lambda6_cutB_le_88`
  for every induced-2C_2-free (Fishburn) family F in B_6 = 1..62 with a cut-vertex
  separator B1 ∈ F (`hB1_up` and `hnonmax_sub`).
  Zero Mathlib, zero `sorry`, zero `native_decide`, standard axioms only.
  Author: Jarett Dunn (@staccoverflow).
-/
import R3Core
import R3Sym
import R3CutVertex
import R3CutB15

namespace R3Exact

private def poolB15_a : List Nat := [48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62]
private def poolA15_a : List Nat := [33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46,
                                     48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62]

private def swapPerm6_a (i j : Nat) : Nat → Nat :=
  fun k => if k == i then j else if k == j then i else k

private theorem swapPerm6_a_isPerm6 (i j : Nat) (hi : i < 6) (hj : j < 6) :
    isPerm6 (swapPerm6_a i j) := by
  have h1 : ∀ a b c, a < 6 → b < 6 → c < 6 → swapPerm6_a a b c < 6 := by
    have hchk : (List.range 6).all (fun a => (List.range 6).all (fun b => (List.range 6).all (fun c =>
      decide (swapPerm6_a a b c < 6)))) = true := by decide
    simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq] at hchk
    exact fun a b c ha hb hc => hchk a ha b hb c hc
  have h2 : ∀ a b x y, a < 6 → b < 6 → x < 6 → y < 6 → swapPerm6_a a b x = swapPerm6_a a b y → x = y := by
    have hchk : (List.range 6).all (fun a => (List.range 6).all (fun b => (List.range 6).all (fun x => (List.range 6).all (fun y =>
      !(swapPerm6_a a b x == swapPerm6_a a b y) || (x == y))))) = true := by decide
    simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, beq_iff_eq] at hchk
    intro a b x y ha hb hx hy heq
    exact (hchk a ha b hb x hx y hy).resolve_left (fun h => h heq)
  exact ⟨fun k hk => h1 i j k hi hj hk, fun x y hx hy heq => h2 i j x y hi hj hx hy heq⟩

private theorem map_isAntichain_iso_a {f : Nat → Nat} {S : List Nat}
    (hiso : ∀ a ∈ S, ∀ b ∈ S, isComp (f a) (f b) = isComp a b)
    (hac : isAntichainProp S) : isAntichainProp (S.map f) := by
  intro x hx y hy hne
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hy
  rw [hiso a ha b hb]
  exact hac a ha b hb (fun e => hne (by rw [e]))

private theorem cutB_avoid_pair_a (F : List Nat) (hfb : isFishburnProp F)
    (u v : Nat) (huF : u ∈ F) (hvF : v ∈ F)
    (A : List Nat) (hAsub : ∀ z ∈ A, z ∈ F)
    (huA : u ∉ A) (hvA : v ∉ A) :
    (∀ z ∈ A, ¬(isSub u z = true ∧ isSub v z = false)) ∨
    (∀ z ∈ A, ¬(isSub v z = true ∧ isSub u z = false)) := by
  rcases hfb u huF v hvF with h1 | h2
  · left; intro z hzA ⟨huz, hvz⟩
    have hlt : isLt u z = true := by simp [isLt, show u ≠ z from fun e => huA (e ▸ hzA), huz]
    have : isSub v z = true := (Bool.and_eq_true _ _ |>.mp (h1 z (hAsub z hzA) hlt)).2
    rw [hvz] at this; cases this
  · right; intro z hzA ⟨hvz, huz⟩
    have hlt : isLt v z = true := by simp [isLt, show v ≠ z from fun e => hvA (e ▸ hzA), hvz]
    have : isSub u z = true := (Bool.and_eq_true _ _ |>.mp (h2 z (hAsub z hzA) hlt)).2
    rw [huz] at this; cases this

-- All poolB15 / poolA15' maxACW certificates (verified instant by kernel `by decide`)
private theorem pB_no1_erase_24 :
    ([55, 59, 62] : List Nat).all (fun x =>
      decide (maxACW ((poolB15_a.filter (fun z => (z &&& 3) != 1)).erase x) 11 0 ≤ 24)) = true := by decide
private theorem pB_no2_erase_24 :
    ([55, 59, 61] : List Nat).all (fun x =>
      decide (maxACW ((poolB15_a.filter (fun z => (z &&& 3) != 2)).erase x) 11 0 ≤ 24)) = true := by decide
private theorem pB_dp2_1_20 :
    maxACW (poolB15_a.filter (fun z => !(isSub 3 z && !isSub 12 z))) 15 0 ≤ 20 := by decide
private theorem pB_dp2_2_20 :
    maxACW (poolB15_a.filter (fun z => !(isSub 12 z && !isSub 3 z))) 15 0 ≤ 20 := by decide
private theorem pB_sp_1_20 :
    maxACW (poolB15_a.filter (fun z => !(isSub 1 z && !isSub 6 z))) 15 0 ≤ 20 := by decide
private theorem pB_sp_2_30 :
    maxACW (poolB15_a.filter (fun z => !(isSub 6 z && !isSub 1 z))) 15 0 ≤ 30 := by decide
private theorem pB_35_1_30 :
    maxACW (poolB15_a.filter (fun z => !(isSub 3 z && !isSub 5 z))) 15 0 ≤ 30 := by decide
private theorem pB_35_2_30 :
    maxACW (poolB15_a.filter (fun z => !(isSub 5 z && !isSub 3 z))) 15 0 ≤ 30 := by decide
private theorem pB_chain4_10 :
    maxACW (poolB15_a.filter (fun z => (z &&& 15) == 0 || (z &&& 15) == 1 || (z &&& 15) == 3 || (z &&& 15) == 7 || (z &&& 15) == 15)) 15 0 ≤ 10 := by decide
private theorem pB_chain3_20 :
    maxACW (poolB15_a.filter (fun z => (z &&& 7) == 0 || (z &&& 7) == 1 || (z &&& 7) == 3 || (z &&& 7) == 7)) 15 0 ≤ 20 := by decide

private theorem pA_no1_30 :
    maxACW (poolA15_a.filter (fun z => (z &&& 3) != 1)) 21 0 ≤ 30 := by decide
private theorem pA_no2_30 :
    maxACW (poolA15_a.filter (fun z => (z &&& 3) != 2)) 21 0 ≤ 30 := by decide
private theorem pA_dp2_1_28 :
    maxACW (poolA15_a.filter (fun z => !(isSub 3 z && !isSub 12 z))) 23 0 ≤ 28 := by decide
private theorem pA_dp2_2_28 :
    maxACW (poolA15_a.filter (fun z => !(isSub 12 z && !isSub 3 z))) 23 0 ≤ 28 := by decide
private theorem pA_sp_1_22 :
    maxACW (poolA15_a.filter (fun z => !(isSub 1 z && !isSub 6 z))) 17 0 ≤ 22 := by decide
private theorem pA_sp_2_32 :
    maxACW (poolA15_a.filter (fun z => !(isSub 6 z && !isSub 1 z))) 25 0 ≤ 32 := by decide
private theorem pA_chain4_10 :
    maxACW (poolA15_a.filter (fun z => (z &&& 15) == 0 || (z &&& 15) == 1 || (z &&& 15) == 3 || (z &&& 15) == 7 || (z &&& 15) == 15)) 29 0 ≤ 10 := by decide
private theorem pA_chain3_20 :
    maxACW (poolA15_a.filter (fun z => (z &&& 7) == 0 || (z &&& 7) == 1 || (z &&& 7) == 3 || (z &&& 7) == 7)) 29 0 ≤ 20 := by decide

-- Filter-subset upper bound helpers for B_4 \ {0, 15}
private theorem sumW6_sub_split {L : List Nat} (hnd : L.Nodup) (pool : List Nat)
    (hsub : ∀ x ∈ L, x ∈ pool) :
    sumW6 L ≤ sumW6 pool := sumW6_sublist_le L pool hnd hsub

theorem b4_pair_sum_le (L : List Nat) (hnd : L.Nodup)
    (hndp : ∀ x ∈ L, x ∈ [3, 5, 6, 9, 10, 12])
    (hno_dp : ¬(3 ∈ L ∧ 12 ∈ L) ∧ ¬(5 ∈ L ∧ 10 ∈ L) ∧ ¬(6 ∈ L ∧ 9 ∈ L)) :
    sumW6 L ≤ 12 := by
  have hgen : ∀ (xs : List Nat), xs.Nodup → (∀ x ∈ xs, x ∈ [3, 5, 6, 9, 10, 12]) →
      (¬(3 ∈ xs ∧ 12 ∈ xs) ∧ ¬(5 ∈ xs ∧ 10 ∈ xs) ∧ ¬(6 ∈ xs ∧ 9 ∈ xs)) →
      sumW6 xs ≤ 12 := by
    intro xs hndx hxs ⟨h312, h510, h69⟩
    have hcount : ∀ a b : Nat, a ≠ b → w6 a = 4 → w6 b = 4 → ¬(a ∈ xs ∧ b ∈ xs) →
        sumW6 (xs.filter (fun x => x == a || x == b)) ≤ 4 := fun a b hab hwa hwb hnot => by
      by_cases ha : a ∈ xs
      · have hnb : b ∉ xs := fun hb => hnot ⟨ha, hb⟩
        have hle := sumW6_sublist_le (xs.filter (fun x => x == a || x == b)) [a] (hndx.filter _)
          (fun y hy => by
            have hy' := List.mem_filter.mp hy
            simp only [Bool.or_eq_true, beq_iff_eq] at hy'
            rcases hy'.2 with rfl | rfl
            · simp
            · exact absurd hy'.1 hnb)
        simp [sumW6, hwa] at hle; exact hle
      · have hle := sumW6_sublist_le (xs.filter (fun x => x == a || x == b)) [b] (hndx.filter _)
          (fun y hy => by
            have hy' := List.mem_filter.mp hy
            simp only [Bool.or_eq_true, beq_iff_eq] at hy'
            rcases hy'.2 with rfl | rfl
            · exact absurd hy'.1 ha
            · simp)
        simp [sumW6, hwb] at hle; exact hle
    have h1 := hcount 3 12 (by decide) rfl rfl h312
    have h2 := hcount 5 10 (by decide) rfl rfl h510
    have h3 := hcount 6 9 (by decide) rfl rfl h69
    have hpart : ∀ (ys : List Nat), (∀ y ∈ ys, y ∈ [3, 5, 6, 9, 10, 12]) →
        sumW6 ys = sumW6 (ys.filter (fun x => x == 3 || x == 12)) +
                   sumW6 (ys.filter (fun x => x == 5 || x == 10)) +
                   sumW6 (ys.filter (fun x => x == 6 || x == 9)) := by
      intro ys; induction ys with
      | nil => intro _; simp [sumW6]
      | cons y rest ih =>
        intro hys
        have hr := ih (fun z hz => hys z (List.mem_cons_of_mem y hz))
        have hm := hys y List.mem_cons_self
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl | rfl | rfl | rfl | rfl | rfl <;> (simp [sumW6]; omega)
    have := hpart xs hxs; omega
  exact hgen L hnd hndp hno_dp

-- Fishburn B_4 \ {0, 15} upper bound: no dp2, with k singletons
theorem b4_no_dp2_le_by_sing (L : List Nat) (hnd : L.Nodup)
    (hsub : ∀ x ∈ L, 1 ≤ x ∧ x ≤ 14) (_hfb : isFishburnProp L)
    (hno_dp : ¬(3 ∈ L ∧ 12 ∈ L) ∧ ¬(5 ∈ L ∧ 10 ∈ L) ∧ ¬(6 ∈ L ∧ 9 ∈ L)) :
    let pairs := L.filter (fun x => popCount6 x == 2)
    let triples := L.filter (fun x => popCount6 x == 3)
    sumW6 pairs ≤ 12 ∧ sumW6 triples ≤ 12 := by
  intro pairs triples
  have hp_sub : ∀ x ∈ pairs, x ∈ [3, 5, 6, 9, 10, 12] := fun x hx => by
    have hx' := List.mem_filter.mp hx; have hxb := hsub x hx'.1; have hpc := beq_iff_eq.mp hx'.2
    have hchk : (List.range 15).all (fun t =>
      if t == 0 then true else if popCount6 t == 2 then [3, 5, 6, 9, 10, 12].contains t else true) = true := by decide
    simp only [List.all_eq_true, List.mem_range] at hchk
    have := hchk x (by omega); have hne0 : x ≠ 0 := by omega
    have hm : [3, 5, 6, 9, 10, 12].contains x = true := by simpa [hne0, hpc] using this
    exact List.contains_iff_mem.mp hm
  have hp_no_dp : ¬(3 ∈ pairs ∧ 12 ∈ pairs) ∧ ¬(5 ∈ pairs ∧ 10 ∈ pairs) ∧ ¬(6 ∈ pairs ∧ 9 ∈ pairs) :=
    ⟨fun ⟨a, b⟩ => hno_dp.1 ⟨(List.mem_filter.mp a).1, (List.mem_filter.mp b).1⟩,
     fun ⟨a, b⟩ => hno_dp.2.1 ⟨(List.mem_filter.mp a).1, (List.mem_filter.mp b).1⟩,
     fun ⟨a, b⟩ => hno_dp.2.2 ⟨(List.mem_filter.mp a).1, (List.mem_filter.mp b).1⟩⟩
  have hp_le := b4_pair_sum_le pairs (hnd.filter _) hp_sub hp_no_dp
  have ht_sub : ∀ x ∈ triples, x ∈ [7, 11, 13, 14] := fun x hx => by
    have hx' := List.mem_filter.mp hx; have hxb := hsub x hx'.1; have hpc := beq_iff_eq.mp hx'.2
    have hchk : (List.range 15).all (fun t =>
      if t == 0 then true else if popCount6 t == 3 then [7, 11, 13, 14].contains t else true) = true := by decide
    simp only [List.all_eq_true, List.mem_range] at hchk
    have := hchk x (by omega); have hne0 : x ≠ 0 := by omega
    have hm : [7, 11, 13, 14].contains x = true := by simpa [hne0, hpc] using this
    exact List.contains_iff_mem.mp hm
  have ht_le := sumW6_sublist_le triples [7, 11, 13, 14] (hnd.filter _) ht_sub
  have : sumW6 [7, 11, 13, 14] = 12 := rfl
  exact ⟨hp_le, by omega⟩

-- Split sumW6 of L ⊆ B_4 \ {0, 15} into singletons + pairs + triples
theorem b4_sum_split (L : List Nat) (hsub : ∀ x ∈ L, 1 ≤ x ∧ x ≤ 14) :
    sumW6 L = sumW6 (L.filter (fun x => popCount6 x == 1)) +
              sumW6 (L.filter (fun x => popCount6 x == 2)) +
              sumW6 (L.filter (fun x => popCount6 x == 3)) := by
  induction L with
  | nil => simp [sumW6]
  | cons x xs ih =>
    have hxb := hsub x List.mem_cons_self
    have hr := ih (fun y hy => hsub y (List.mem_cons_of_mem x hy))
    have hpc : popCount6 x = 1 ∨ popCount6 x = 2 ∨ popCount6 x = 3 := by
      have hchk : (List.range 15).all (fun t =>
        if t == 0 then true else popCount6 t == 1 || popCount6 t == 2 || popCount6 t == 3) = true := by decide
      simp only [List.all_eq_true, List.mem_range] at hchk
      have := hchk x (by omega); have hne0 : x ≠ 0 := by omega
      have h' : (popCount6 x = 1 ∨ popCount6 x = 2) ∨ popCount6 x = 3 := by simpa [hne0] using this
      rcases h' with (h1 | h2) | h3
      · exact Or.inl h1
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr h3)
    rcases hpc with h1 | h2 | h3
    · simp only [sumW6, List.filter_cons, h1, beq_self_eq_true, show (1 == 2) = false from rfl, show (1 == 3) = false from rfl, Bool.false_eq_true, ite_true, ite_false]; omega
    · simp only [sumW6, List.filter_cons, h2, beq_self_eq_true, show (2 == 1) = false from rfl, show (2 == 3) = false from rfl, Bool.false_eq_true, ite_true, ite_false]; omega
    · simp only [sumW6, List.filter_cons, h3, beq_self_eq_true, show (3 == 1) = false from rfl, show (3 == 2) = false from rfl, Bool.false_eq_true, ite_true, ite_false]; omega

-- When 1, 2, 4, 8 ∈ L (all 4 singletons), sumW6 L ≤ 52!
theorem b4_four_sing_le_52 (L : List Nat) (hnd : L.Nodup)
    (hsub : ∀ x ∈ L, 1 ≤ x ∧ x ≤ 14) (hfb : isFishburnProp L)
    (h1 : 1 ∈ L) (h2 : 2 ∈ L) (h4 : 4 ∈ L) (h8 : 8 ∈ L) :
    sumW6 L ≤ 52 := by
  -- For any pair p ∈ L and triple t ∈ L, we must have isSub p t = true!
  -- Because if bit b ∈ p \ t, pick s1 = 2^a (a ∈ p, a ≠ b) and s2 = 2^c (c ∈ t \ p):
  -- (s1, p, s2, t) is an induced 2C_2!
  have hp_sub_t : ∀ p ∈ L, popCount6 p = 2 → ∀ t ∈ L, popCount6 t = 3 → isSub p t = true := by
    intro p hp hpc_p t ht hpc_t
    have hchk : (List.range 15).all (fun pv => (List.range 15).all (fun tv =>
      if popCount6 pv == 2 && popCount6 tv == 3 && !isSub pv tv then
        ([1, 2, 4, 8] : List Nat).any (fun s1 => ([1, 2, 4, 8] : List Nat).any (fun s2 =>
          isLt s1 pv && !isLt s1 tv && isLt s2 tv && !isLt s2 pv))
      else true)) = true := by decide
    have hpb := hsub p hp; have htb := hsub t ht
    cases hs : isSub p t
    · exfalso
      simp only [List.all_eq_true, List.mem_range] at hchk
      have h := hchk p (by omega) t (by omega)
      simp only [hpc_p, beq_self_eq_true, hpc_t, Bool.true_and, hs, Bool.not_false, ite_true, List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at h
      obtain ⟨s1, hs1, s2, hs2, ⟨⟨⟨h1p, h1t⟩, h2t⟩, h2p⟩⟩ := h
      have hs1L : s1 ∈ L := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hs1; rcases hs1 with rfl | rfl | rfl | rfl <;> assumption
      have hs2L : s2 ∈ L := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hs2; rcases hs2 with rfl | rfl | rfl | rfl <;> assumption
      rcases hfb s1 hs1L s2 hs2L with hl | hr
      · have := hl p hp h1p; rw [h2p] at this; cases this
      · have := hr t ht h2t; rw [h1t] at this; cases this
    · rfl
  let pairs := L.filter (fun x => popCount6 x == 2)
  let triples := L.filter (fun x => popCount6 x == 3)
  let sings := L.filter (fun x => popCount6 x == 1)
  have hs_le : sumW6 sings ≤ 40 := by
    have hsub_s : ∀ x ∈ sings, x ∈ [1, 2, 4, 8] := fun x hx => by
      have hx' := List.mem_filter.mp hx; have hxb := hsub x hx'.1; have hpc := beq_iff_eq.mp hx'.2
      have hchk : (List.range 15).all (fun t => if t == 0 then true else if popCount6 t == 1 then [1, 2, 4, 8].contains t else true) = true := by decide
      simp only [List.all_eq_true, List.mem_range] at hchk
      have := hchk x (by omega); have hne0 : x ≠ 0 := by omega
      exact List.contains_iff_mem.mp (by simpa [hne0, hpc] using this)
    have := sumW6_sublist_le sings [1, 2, 4, 8] (hnd.filter _) hsub_s
    have : sumW6 [1, 2, 4, 8] = 40 := rfl; omega
  have hsplit := b4_sum_split L hsub
  have hp_w : ∀ x ∈ pairs, w6 x = 4 := fun x hx => by
    have hx' := List.mem_filter.mp hx; have hxb := hsub x hx'.1; have hpc := beq_iff_eq.mp hx'.2
    have hchk : (List.range 15).all (fun t => if t == 0 then true else if popCount6 t == 2 then w6 t == 4 else true) = true := by decide
    simp only [List.all_eq_true, List.mem_range] at hchk
    have := hchk x (by omega); have hne0 : x ≠ 0 := by omega
    simpa [hne0, hpc] using this
  have ht_w : ∀ x ∈ triples, w6 x = 3 := fun x hx => by
    have hx' := List.mem_filter.mp hx; have hxb := hsub x hx'.1; have hpc := beq_iff_eq.mp hx'.2
    have hchk : (List.range 15).all (fun t => if t == 0 then true else if popCount6 t == 3 then w6 t == 3 else true) = true := by decide
    simp only [List.all_eq_true, List.mem_range] at hchk
    have := hchk x (by omega); have hne0 : x ≠ 0 := by omega
    simpa [hne0, hpc] using this
  have hsum_const : ∀ (xs : List Nat) (c : Nat), (∀ x ∈ xs, w6 x = c) → sumW6 xs = c * xs.length := by
    intro xs c; induction xs with
    | nil => intro _; simp [sumW6]
    | cons x xs ih => intro h; simp [sumW6, h x List.mem_cons_self, ih (fun y hy => h y (List.mem_cons_of_mem x hy)), Nat.mul_add]; omega
  have hp_eq := hsum_const pairs 4 hp_w
  have ht_eq := hsum_const triples 3 ht_w
  have hp_le3 : pairs.length ≤ 3 := by
    -- if ≥ 4 pairs, must contain a disjoint pair (3,12), (5,10), (6,9)
    have hno_dp : ¬(3 ∈ L ∧ 12 ∈ L) ∧ ¬(5 ∈ L ∧ 10 ∈ L) ∧ ¬(6 ∈ L ∧ 9 ∈ L) := by
      refine ⟨fun ⟨a, b⟩ => ?_, fun ⟨a, b⟩ => ?_, fun ⟨a, b⟩ => ?_⟩
      · rcases hfb 1 h1 4 h4 with hl | hr
        · have := hl 3 a (by decide); simp [isLt, isSub] at this
        · have := hr 12 b (by decide); simp [isLt, isSub] at this
      · rcases hfb 1 h1 2 h2 with hl | hr
        · have := hl 5 a (by decide); simp [isLt, isSub] at this
        · have := hr 10 b (by decide); simp [isLt, isSub] at this
      · rcases hfb 2 h2 1 h1 with hl | hr
        · have := hl 6 a (by decide); simp [isLt, isSub] at this
        · have := hr 9 b (by decide); simp [isLt, isSub] at this
    have hp_le := (b4_no_dp2_le_by_sing L hnd hsub hfb hno_dp).1
    change sumW6 pairs ≤ 12 at hp_le
    omega
  have ht_le4 : triples.length ≤ 4 := by
    have ht_sub : ∀ x ∈ triples, x ∈ [7, 11, 13, 14] := fun x hx => by
      have hx' := List.mem_filter.mp hx; have hxb := hsub x hx'.1; have hpc := beq_iff_eq.mp hx'.2
      have hchk : (List.range 15).all (fun t => if t == 0 then true else if popCount6 t == 3 then [7, 11, 13, 14].contains t else true) = true := by decide
      simp only [List.all_eq_true, List.mem_range] at hchk
      have := hchk x (by omega); have hne0 : x ≠ 0 := by omega
      exact List.contains_iff_mem.mp (by simpa [hne0, hpc] using this)
    have := sumW6_sublist_le triples [7, 11, 13, 14] (hnd.filter _) ht_sub
    have : sumW6 [7, 11, 13, 14] = 12 := rfl; omega
  cases ht : triples with
  | nil =>
    have : sumW6 triples = 0 := by rw [ht]; rfl
    change sumW6 L = sumW6 sings + sumW6 pairs + sumW6 triples at hsplit
    omega
  | cons t1 trest =>
    cases trest with
    | nil =>
      -- |triples| = 1: any pair p is < t1, AND cannot contain 2 distinct pairs below t1 (2C_2!)
      have hp_le2 : pairs.length ≤ 2 := by
        have ht1 := List.mem_filter.mp (by rw [ht]; exact List.mem_cons_self : t1 ∈ triples)
        have ht1_mem : t1 ∈ [7, 11, 13, 14] := by
          have hxb := hsub t1 ht1.1; have hpc := beq_iff_eq.mp ht1.2
          have hchk : (List.range 15).all (fun t => if t == 0 then true else if popCount6 t == 3 then [7, 11, 13, 14].contains t else true) = true := by decide
          simp only [List.all_eq_true, List.mem_range] at hchk
          exact List.contains_iff_mem.mp (by simpa [show t1 ≠ 0 from by omega, hpc] using hchk t1 (by omega))
        have hno2 : ∀ a b : Nat, a ∈ [3,5,6,9,10,12] → b ∈ [3,5,6,9,10,12] →
            a ≠ b → isSub a t1 = true → isSub b t1 = true →
            ¬(a ∈ L ∧ b ∈ L) := fun a b ha hb hab hat hbt ⟨haL, hbL⟩ => by
          have hchk : ([7, 11, 13, 14] : List Nat).all (fun tv =>
            ([3, 5, 6, 9, 10, 12] : List Nat).all (fun av =>
              ([3, 5, 6, 9, 10, 12] : List Nat).all (fun bv =>
                if isSub av tv && isSub bv tv && (av != bv) then
                  ([1, 2, 4, 8] : List Nat).any (fun s1 => ([1, 2, 4, 8] : List Nat).any (fun s2 =>
                    isLt s1 av && !isLt s1 bv && isLt s2 bv && !isLt s2 av))
                else true))) = true := by decide
          simp only [List.all_eq_true] at hchk
          have h := hchk t1 ht1_mem a ha b hb
          simp only [hat, hbt, Bool.true_and, bne_iff_ne.mpr hab, ite_true, List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at h
          obtain ⟨s1, hs1, s2, hs2, ⟨⟨⟨h1a, h1b⟩, h2b⟩, h2a⟩⟩ := h
          have hs1L : s1 ∈ L := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hs1; rcases hs1 with rfl | rfl | rfl | rfl <;> assumption
          have hs2L : s2 ∈ L := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hs2; rcases hs2 with rfl | rfl | rfl | rfl <;> assumption
          rcases hfb s1 hs1L s2 hs2L with hl | hr
          · have := hl a haL h1a; rw [h2a] at this; cases this
          · have := hr b hbL h2b; rw [h1b] at this; cases this
        cases hp : pairs with
        | nil => simp
        | cons p1 prest =>
          cases prest with
          | nil => simp
          | cons p2 prest2 =>
            exfalso
            have hp1 := List.mem_filter.mp (by rw [hp]; exact List.mem_cons_self : p1 ∈ pairs)
            have hp2 := List.mem_filter.mp (by rw [hp]; exact List.mem_cons_of_mem p1 List.mem_cons_self : p2 ∈ pairs)
            have hne12 : p1 ≠ p2 := fun e => by subst e; exact (List.nodup_cons.mp (by rw [← hp]; exact hnd.filter _)).1 List.mem_cons_self
            have hp1_sub : isSub p1 t1 = true := hp_sub_t p1 hp1.1 (beq_iff_eq.mp hp1.2) t1 ht1.1 (beq_iff_eq.mp ht1.2)
            have hp2_sub : isSub p2 t1 = true := hp_sub_t p2 hp2.1 (beq_iff_eq.mp hp2.2) t1 ht1.1 (beq_iff_eq.mp ht1.2)
            have hp1_m : p1 ∈ [3, 5, 6, 9, 10, 12] := by
              have hxb := hsub p1 hp1.1; have hpc := beq_iff_eq.mp hp1.2
              have hchk : (List.range 15).all (fun t => if t == 0 then true else if popCount6 t == 2 then [3, 5, 6, 9, 10, 12].contains t else true) = true := by decide
              simp only [List.all_eq_true, List.mem_range] at hchk
              exact List.contains_iff_mem.mp (by simpa [show p1 ≠ 0 from by omega, hpc] using hchk p1 (by omega))
            have hp2_m : p2 ∈ [3, 5, 6, 9, 10, 12] := by
              have hxb := hsub p2 hp2.1; have hpc := beq_iff_eq.mp hp2.2
              have hchk : (List.range 15).all (fun t => if t == 0 then true else if popCount6 t == 2 then [3, 5, 6, 9, 10, 12].contains t else true) = true := by decide
              simp only [List.all_eq_true, List.mem_range] at hchk
              exact List.contains_iff_mem.mp (by simpa [show p2 ≠ 0 from by omega, hpc] using hchk p2 (by omega))
            exact hno2 p1 p2 hp1_m hp2_m hne12 hp1_sub hp2_sub ⟨hp1.1, hp2.1⟩
      change sumW6 L = sumW6 sings + sumW6 pairs + sumW6 triples at hsplit
      rw [ht] at ht_eq; simp only [List.length_cons, List.length_nil] at ht_eq
      rw [ht] at hsplit; omega
    | cons t2 trest2 =>
      cases trest2 with
      | nil =>
        -- |triples| = 2: any pair p is <= t1 AND <= t2 (at most 1 pair) => 40 + 4 + 6 = 50 <= 52!
        have hp_le1 : pairs.length ≤ 1 := by
          cases hp : pairs with
          | nil => simp
          | cons p1 prest =>
            cases prest with
            | nil => simp
            | cons p2 prest2 =>
              exfalso
              have ht1 := List.mem_filter.mp (by rw [ht]; exact List.mem_cons_self : t1 ∈ triples)
              have ht2 := List.mem_filter.mp (by rw [ht]; exact List.mem_cons_of_mem t1 List.mem_cons_self : t2 ∈ triples)
              have hp1 := List.mem_filter.mp (by rw [hp]; exact List.mem_cons_self : p1 ∈ pairs)
              have hp2 := List.mem_filter.mp (by rw [hp]; exact List.mem_cons_of_mem p1 List.mem_cons_self : p2 ∈ pairs)
              have hne_t : t1 ≠ t2 := fun e => by subst e; exact (List.nodup_cons.mp (by rw [← ht]; exact hnd.filter _)).1 List.mem_cons_self
              have hne_p : p1 ≠ p2 := fun e => by subst e; exact (List.nodup_cons.mp (by rw [← hp]; exact hnd.filter _)).1 List.mem_cons_self
              have h11 := hp_sub_t p1 hp1.1 (beq_iff_eq.mp hp1.2) t1 ht1.1 (beq_iff_eq.mp ht1.2)
              have h12 := hp_sub_t p1 hp1.1 (beq_iff_eq.mp hp1.2) t2 ht2.1 (beq_iff_eq.mp ht2.2)
              have h21 := hp_sub_t p2 hp2.1 (beq_iff_eq.mp hp2.2) t1 ht1.1 (beq_iff_eq.mp ht1.2)
              have h22 := hp_sub_t p2 hp2.1 (beq_iff_eq.mp hp2.2) t2 ht2.1 (beq_iff_eq.mp ht2.2)
              have hchk : (List.range 15).all (fun a => (List.range 15).all (fun b =>
                (List.range 15).all (fun c => (List.range 15).all (fun d =>
                  !(popCount6 a == 2 && popCount6 b == 2 && popCount6 c == 3 && popCount6 d == 3 &&
                    (a != b) && (c != d) && isSub a c && isSub a d && isSub b c && isSub b d))))) = true := by decide
              simp only [List.all_eq_true, List.mem_range] at hchk
              have hb1 := hsub p1 hp1.1; have hb2 := hsub p2 hp2.1; have hc1 := hsub t1 ht1.1; have hc2 := hsub t2 ht2.1
              have := hchk p1 (by omega) p2 (by omega) t1 (by omega) t2 (by omega)
              simp [beq_iff_eq.mp hp1.2, beq_iff_eq.mp hp2.2, beq_iff_eq.mp ht1.2, beq_iff_eq.mp ht2.2,
                    bne_iff_ne.mpr hne_p, bne_iff_ne.mpr hne_t, h11, h12, h21, h22] at this
        change sumW6 L = sumW6 sings + sumW6 pairs + sumW6 triples at hsplit
        rw [ht] at ht_eq; simp only [List.length_cons, List.length_nil] at ht_eq
        rw [ht] at hsplit; omega
      | cons t3 trest3 =>
        -- |triples| >= 3: no pair can be <= 3 distinct triples => 0 pairs => 40 + 0 + 12 = 52!
        have hp_0 : pairs.length = 0 := by
          cases hp : pairs with
          | nil => rfl
          | cons p1 prest =>
            exfalso
            have ht1 := List.mem_filter.mp (by rw [ht]; exact List.mem_cons_self : t1 ∈ triples)
            have ht2 := List.mem_filter.mp (by rw [ht]; exact List.mem_cons_of_mem t1 List.mem_cons_self : t2 ∈ triples)
            have ht3 := List.mem_filter.mp (by rw [ht]; exact List.mem_cons_of_mem t1 (List.mem_cons_of_mem t2 List.mem_cons_self) : t3 ∈ triples)
            have hp1 := List.mem_filter.mp (by rw [hp]; exact List.mem_cons_self : p1 ∈ pairs)
            have hnd_t := hnd.filter (fun x => popCount6 x == 3)
            rw [show L.filter (fun x => popCount6 x == 3) = t1 :: t2 :: t3 :: trest3 from ht] at hnd_t
            have h1' := List.nodup_cons.mp hnd_t
            have h2' := List.nodup_cons.mp h1'.2
            have hne12 : t1 ≠ t2 := fun e => h1'.1 (e ▸ List.mem_cons_self)
            have hne13 : t1 ≠ t3 := fun e => h1'.1 (e ▸ List.mem_cons_of_mem t2 List.mem_cons_self)
            have hne23 : t2 ≠ t3 := fun e => h2'.1 (e ▸ List.mem_cons_self)
            have h1 := hp_sub_t p1 hp1.1 (beq_iff_eq.mp hp1.2) t1 ht1.1 (beq_iff_eq.mp ht1.2)
            have h2 := hp_sub_t p1 hp1.1 (beq_iff_eq.mp hp1.2) t2 ht2.1 (beq_iff_eq.mp ht2.2)
            have h3 := hp_sub_t p1 hp1.1 (beq_iff_eq.mp hp1.2) t3 ht3.1 (beq_iff_eq.mp ht3.2)
            have hchk : (List.range 15).all (fun a => (List.range 15).all (fun c =>
              (List.range 15).all (fun d => (List.range 15).all (fun e =>
                !(popCount6 a == 2 && popCount6 c == 3 && popCount6 d == 3 && popCount6 e == 3 &&
                  (c != d) && (c != e) && (d != e) && isSub a c && isSub a d && isSub a e))))) = true := by decide
            simp only [List.all_eq_true, List.mem_range] at hchk
            have hb1 := hsub p1 hp1.1; have hc1 := hsub t1 ht1.1; have hc2 := hsub t2 ht2.1; have hc3 := hsub t3 ht3.1
            have hfalse := hchk p1 (by omega) t1 (by omega) t2 (by omega) t3 (by omega)
            rw [beq_iff_eq.mp hp1.2, beq_iff_eq.mp ht1.2, beq_iff_eq.mp ht2.2, beq_iff_eq.mp ht3.2] at hfalse
            simp only [beq_self_eq_true, Bool.true_and, bne_iff_ne.mpr hne12, bne_iff_ne.mpr hne13, bne_iff_ne.mpr hne23, h1, h2, h3, Bool.not_true, Bool.false_eq_true] at hfalse
        change sumW6 L = sumW6 sings + sumW6 pairs + sumW6 triples at hsplit
        omega

-- When 1, 2 ∈ L, 4 ∉ L, 8 ∉ L, no dp2: sumW6 L ≤ 39! (5-line proof using hfb 1 2 + (6,7,10,11) / (5,7,9,11))
theorem b4_two_sing_le_39 (L : List Nat) (hnd : L.Nodup)
    (hsub : ∀ x ∈ L, 1 ≤ x ∧ x ≤ 14) (hfb : isFishburnProp L)
    (h1 : 1 ∈ L) (h2 : 2 ∈ L) (hn4 : 4 ∉ L) (hn8 : 8 ∉ L)
    (hno_dp : ¬(3 ∈ L ∧ 12 ∈ L) ∧ ¬(5 ∈ L ∧ 10 ∈ L) ∧ ¬(6 ∈ L ∧ 9 ∈ L)) :
    sumW6 L ≤ 39 := by
  have h12_sub : ∀ x ∈ L, x ∈ [1, 2, 3, 5, 6, 9, 10, 12, 7, 11, 13, 14] := fun x hx => by
    have hxb := hsub x hx
    have hne4 : x ≠ 4 := fun e => hn4 (e ▸ hx)
    have hne8 : x ≠ 8 := fun e => hn8 (e ▸ hx)
    simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
  have hle_drop : ∀ (a b : Nat) (pool : List Nat), pool.Nodup →
      (∀ x ∈ L, x ∈ pool) → (a ∉ L) → (b ∉ L) →
      sumW6 L ≤ sumW6 ((pool.erase a).erase b) := fun a b pool hndp hs hna hnb =>
    sumW6_sublist_le L ((pool.erase a).erase b) hnd (fun y hy =>
      (List.Nodup.mem_erase_iff (hndp.erase a)).mpr ⟨fun e => hnb (e ▸ hy),
        (List.Nodup.mem_erase_iff hndp).mpr ⟨fun e => hna (e ▸ hy), hs y hy⟩⟩)
  rcases hfb 1 h1 2 h2 with hl | hr
  · -- no 5, 9, 13 in L; also no (6, 7, 10, 11) (2C_2) and no (3, 12) (hno_dp)
    have hn5 : 5 ∉ L := fun h5 => by have := hl 5 h5 (by decide); simp [isLt, isSub] at this
    have hn9 : 9 ∉ L := fun h9 => by have := hl 9 h9 (by decide); simp [isLt, isSub] at this
    have hn13 : 13 ∉ L := fun h13 => by have := hl 13 h13 (by decide); simp [isLt, isSub] at this
    have hsub1 : ∀ x ∈ L, x ∈ [1, 2, 3, 6, 10, 12, 7, 11, 14] := fun x hx => by
      have hm := h12_sub x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm ⊢
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp
      · simp
      · simp
      · exact absurd hx hn5
      · simp
      · exact absurd hx hn9
      · simp
      · simp
      · simp
      · simp
      · exact absurd hx hn13
      · simp
    have hsub1_no312 : ∀ (p : Nat), p ∈ ([3, 12] : List Nat) → p ∉ L →
        ∀ x ∈ L, x ∈ ([1, 2, 3, 6, 10, 12, 7, 11, 14] : List Nat).erase p := fun p _ hnp x hx =>
      (List.Nodup.mem_erase_iff (by decide)).mpr ⟨fun e => hnp (e ▸ hx), hsub1 x hx⟩
    have hno_671011 : ¬(6 ∈ L ∧ 7 ∈ L ∧ 10 ∈ L ∧ 11 ∈ L) := fun ⟨h6, h7, h10, h11⟩ => by
      rcases hfb 6 h6 10 h10 with h6l | h10r
      · have := h6l 7 h7 (by decide); simp [isLt, isSub] at this
      · have := h10r 11 h11 (by decide); simp [isLt, isSub] at this
    have hdp : 3 ∉ L ∨ 12 ∉ L := Classical.byContradiction fun h => hno_dp.1 ⟨Classical.byContradiction fun h3 => h (Or.inl h3), Classical.byContradiction fun h12 => h (Or.inr h12)⟩
    rcases hdp with hn3 | hn12
    · have hs := hsub1_no312 3 (by decide) hn3
      by_cases h6 : 6 ∈ L
      · by_cases h10 : 10 ∈ L
        · by_cases h7 : 7 ∈ L
          · have hn11 : 11 ∉ L := fun h11 => hno_671011 ⟨h6, h7, h10, h11⟩
            have hle := sumW6_sublist_le L ((([1, 2, 3, 6, 10, 12, 7, 11, 14] : List Nat).erase 3).erase 11) hnd
              (fun y hy => (List.Nodup.mem_erase_iff (by decide)).mpr ⟨fun e => hn11 (e ▸ hy), hs y hy⟩)
            have : sumW6 ((([1, 2, 3, 6, 10, 12, 7, 11, 14] : List Nat).erase 3).erase 11) = 38 := rfl; omega
          · have hle := sumW6_sublist_le L ((([1, 2, 3, 6, 10, 12, 7, 11, 14] : List Nat).erase 3).erase 7) hnd
              (fun y hy => (List.Nodup.mem_erase_iff (by decide)).mpr ⟨fun e => h7 (e ▸ hy), hs y hy⟩)
            have : sumW6 ((([1, 2, 3, 6, 10, 12, 7, 11, 14] : List Nat).erase 3).erase 7) = 38 := rfl; omega
        · have hle := sumW6_sublist_le L ((([1, 2, 3, 6, 10, 12, 7, 11, 14] : List Nat).erase 3).erase 10) hnd
            (fun y hy => (List.Nodup.mem_erase_iff (by decide)).mpr ⟨fun e => h10 (e ▸ hy), hs y hy⟩)
          have : sumW6 ((([1, 2, 3, 6, 10, 12, 7, 11, 14] : List Nat).erase 3).erase 10) = 37 := rfl; omega
      · have hle := sumW6_sublist_le L ((([1, 2, 3, 6, 10, 12, 7, 11, 14] : List Nat).erase 3).erase 6) hnd
          (fun y hy => (List.Nodup.mem_erase_iff (by decide)).mpr ⟨fun e => h6 (e ▸ hy), hs y hy⟩)
        have : sumW6 ((([1, 2, 3, 6, 10, 12, 7, 11, 14] : List Nat).erase 3).erase 6) = 37 := rfl; omega
    · have hs := hsub1_no312 12 (by decide) hn12
      by_cases h6 : 6 ∈ L
      · by_cases h10 : 10 ∈ L
        · by_cases h7 : 7 ∈ L
          · have hn11 : 11 ∉ L := fun h11 => hno_671011 ⟨h6, h7, h10, h11⟩
            have hle := sumW6_sublist_le L ((([1, 2, 3, 6, 10, 12, 7, 11, 14] : List Nat).erase 12).erase 11) hnd
              (fun y hy => (List.Nodup.mem_erase_iff (by decide)).mpr ⟨fun e => hn11 (e ▸ hy), hs y hy⟩)
            have : sumW6 ((([1, 2, 3, 6, 10, 12, 7, 11, 14] : List Nat).erase 12).erase 11) = 38 := rfl; omega
          · have hle := sumW6_sublist_le L ((([1, 2, 3, 6, 10, 12, 7, 11, 14] : List Nat).erase 12).erase 7) hnd
              (fun y hy => (List.Nodup.mem_erase_iff (by decide)).mpr ⟨fun e => h7 (e ▸ hy), hs y hy⟩)
            have : sumW6 ((([1, 2, 3, 6, 10, 12, 7, 11, 14] : List Nat).erase 12).erase 7) = 38 := rfl; omega
        · have hle := sumW6_sublist_le L ((([1, 2, 3, 6, 10, 12, 7, 11, 14] : List Nat).erase 12).erase 10) hnd
            (fun y hy => (List.Nodup.mem_erase_iff (by decide)).mpr ⟨fun e => h10 (e ▸ hy), hs y hy⟩)
          have : sumW6 ((([1, 2, 3, 6, 10, 12, 7, 11, 14] : List Nat).erase 12).erase 10) = 37 := rfl; omega
      · have hle := sumW6_sublist_le L ((([1, 2, 3, 6, 10, 12, 7, 11, 14] : List Nat).erase 12).erase 6) hnd
          (fun y hy => (List.Nodup.mem_erase_iff (by decide)).mpr ⟨fun e => h6 (e ▸ hy), hs y hy⟩)
        have : sumW6 ((([1, 2, 3, 6, 10, 12, 7, 11, 14] : List Nat).erase 12).erase 6) = 37 := rfl; omega
  · -- symmetric: no 6, 10, 14 in L; no (5, 7, 9, 11) (2C_2) and no (3, 12) (hno_dp)
    have hn6 : 6 ∉ L := fun h6 => by have := hr 6 h6 (by decide); simp [isLt, isSub] at this
    have hn10 : 10 ∉ L := fun h10 => by have := hr 10 h10 (by decide); simp [isLt, isSub] at this
    have hn14 : 14 ∉ L := fun h14 => by have := hr 14 h14 (by decide); simp [isLt, isSub] at this
    have hsub1 : ∀ x ∈ L, x ∈ [1, 2, 3, 5, 9, 12, 7, 11, 13] := fun x hx => by
      have hm := h12_sub x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm ⊢
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · simp
      · simp
      · simp
      · simp
      · exact absurd hx hn6
      · simp
      · exact absurd hx hn10
      · simp
      · simp
      · simp
      · simp
      · exact absurd hx hn14
    have hsub1_no312 : ∀ (p : Nat), p ∈ ([3, 12] : List Nat) → p ∉ L →
        ∀ x ∈ L, x ∈ ([1, 2, 3, 5, 9, 12, 7, 11, 13] : List Nat).erase p := fun p _ hnp x hx =>
      (List.Nodup.mem_erase_iff (by decide)).mpr ⟨fun e => hnp (e ▸ hx), hsub1 x hx⟩
    have hno_57911 : ¬(5 ∈ L ∧ 7 ∈ L ∧ 9 ∈ L ∧ 11 ∈ L) := fun ⟨h5, h7, h9, h11⟩ => by
      rcases hfb 5 h5 9 h9 with h5l | h9r
      · have := h5l 7 h7 (by decide); simp [isLt, isSub] at this
      · have := h9r 11 h11 (by decide); simp [isLt, isSub] at this
    have hdp : 3 ∉ L ∨ 12 ∉ L := Classical.byContradiction fun h => hno_dp.1 ⟨Classical.byContradiction fun h3 => h (Or.inl h3), Classical.byContradiction fun h12 => h (Or.inr h12)⟩
    rcases hdp with hn3 | hn12
    · have hs := hsub1_no312 3 (by decide) hn3
      by_cases h5 : 5 ∈ L
      · by_cases h9 : 9 ∈ L
        · by_cases h7 : 7 ∈ L
          · have hn11 : 11 ∉ L := fun h11 => hno_57911 ⟨h5, h7, h9, h11⟩
            have hle := sumW6_sublist_le L ((([1, 2, 3, 5, 9, 12, 7, 11, 13] : List Nat).erase 3).erase 11) hnd
              (fun y hy => (List.Nodup.mem_erase_iff (by decide)).mpr ⟨fun e => hn11 (e ▸ hy), hs y hy⟩)
            have : sumW6 ((([1, 2, 3, 5, 9, 12, 7, 11, 13] : List Nat).erase 3).erase 11) = 38 := rfl; omega
          · have hle := sumW6_sublist_le L ((([1, 2, 3, 5, 9, 12, 7, 11, 13] : List Nat).erase 3).erase 7) hnd
              (fun y hy => (List.Nodup.mem_erase_iff (by decide)).mpr ⟨fun e => h7 (e ▸ hy), hs y hy⟩)
            have : sumW6 ((([1, 2, 3, 5, 9, 12, 7, 11, 13] : List Nat).erase 3).erase 7) = 38 := rfl; omega
        · have hle := sumW6_sublist_le L ((([1, 2, 3, 5, 9, 12, 7, 11, 13] : List Nat).erase 3).erase 9) hnd
            (fun y hy => (List.Nodup.mem_erase_iff (by decide)).mpr ⟨fun e => h9 (e ▸ hy), hs y hy⟩)
          have : sumW6 ((([1, 2, 3, 5, 9, 12, 7, 11, 13] : List Nat).erase 3).erase 9) = 37 := rfl; omega
      · have hle := sumW6_sublist_le L ((([1, 2, 3, 5, 9, 12, 7, 11, 13] : List Nat).erase 3).erase 5) hnd
          (fun y hy => (List.Nodup.mem_erase_iff (by decide)).mpr ⟨fun e => h5 (e ▸ hy), hs y hy⟩)
        have : sumW6 ((([1, 2, 3, 5, 9, 12, 7, 11, 13] : List Nat).erase 3).erase 5) = 37 := rfl; omega
    · have hs := hsub1_no312 12 (by decide) hn12
      by_cases h5 : 5 ∈ L
      · by_cases h9 : 9 ∈ L
        · by_cases h7 : 7 ∈ L
          · have hn11 : 11 ∉ L := fun h11 => hno_57911 ⟨h5, h7, h9, h11⟩
            have hle := sumW6_sublist_le L ((([1, 2, 3, 5, 9, 12, 7, 11, 13] : List Nat).erase 12).erase 11) hnd
              (fun y hy => (List.Nodup.mem_erase_iff (by decide)).mpr ⟨fun e => hn11 (e ▸ hy), hs y hy⟩)
            have : sumW6 ((([1, 2, 3, 5, 9, 12, 7, 11, 13] : List Nat).erase 12).erase 11) = 38 := rfl; omega
          · have hle := sumW6_sublist_le L ((([1, 2, 3, 5, 9, 12, 7, 11, 13] : List Nat).erase 12).erase 7) hnd
              (fun y hy => (List.Nodup.mem_erase_iff (by decide)).mpr ⟨fun e => h7 (e ▸ hy), hs y hy⟩)
            have : sumW6 ((([1, 2, 3, 5, 9, 12, 7, 11, 13] : List Nat).erase 12).erase 7) = 38 := rfl; omega
        · have hle := sumW6_sublist_le L ((([1, 2, 3, 5, 9, 12, 7, 11, 13] : List Nat).erase 12).erase 9) hnd
            (fun y hy => (List.Nodup.mem_erase_iff (by decide)).mpr ⟨fun e => h9 (e ▸ hy), hs y hy⟩)
          have : sumW6 ((([1, 2, 3, 5, 9, 12, 7, 11, 13] : List Nat).erase 12).erase 9) = 37 := rfl; omega
      · have hle := sumW6_sublist_le L ((([1, 2, 3, 5, 9, 12, 7, 11, 13] : List Nat).erase 12).erase 5) hnd
          (fun y hy => (List.Nodup.mem_erase_iff (by decide)).mpr ⟨fun e => h5 (e ▸ hy), hs y hy⟩)
        have : sumW6 ((([1, 2, 3, 5, 9, 12, 7, 11, 13] : List Nat).erase 12).erase 5) = 37 := rfl; omega

-- When 1, 2, 4 ∈ L, 8 ∉ L: sumW6 L ≤ 44! (8-branch rcases on hfb 1 2, hfb 1 4, hfb 2 4!)
theorem b4_three_sing_le_44 (L : List Nat) (hnd : L.Nodup)
    (hsub : ∀ x ∈ L, 1 ≤ x ∧ x ≤ 14) (hfb : isFishburnProp L)
    (h1 : 1 ∈ L) (h2 : 2 ∈ L) (h4 : 4 ∈ L) (hn8 : 8 ∉ L) :
    sumW6 L ≤ 44 := by
  have h12 : (5 ∉ L ∧ 9 ∉ L ∧ 13 ∉ L) ∨ (6 ∉ L ∧ 10 ∉ L ∧ 14 ∉ L) := by
    rcases hfb 1 h1 2 h2 with hl | hr
    · left; exact ⟨fun h => by have := hl 5 h (by decide); simp [isLt, isSub] at this,
                   fun h => by have := hl 9 h (by decide); simp [isLt, isSub] at this,
                   fun h => by have := hl 13 h (by decide); simp [isLt, isSub] at this⟩
    · right; exact ⟨fun h => by have := hr 6 h (by decide); simp [isLt, isSub] at this,
                    fun h => by have := hr 10 h (by decide); simp [isLt, isSub] at this,
                    fun h => by have := hr 14 h (by decide); simp [isLt, isSub] at this⟩
  have h14 : (3 ∉ L ∧ 9 ∉ L ∧ 11 ∉ L) ∨ (6 ∉ L ∧ 12 ∉ L ∧ 14 ∉ L) := by
    rcases hfb 1 h1 4 h4 with hl | hr
    · left; exact ⟨fun h => by have := hl 3 h (by decide); simp [isLt, isSub] at this,
                   fun h => by have := hl 9 h (by decide); simp [isLt, isSub] at this,
                   fun h => by have := hl 11 h (by decide); simp [isLt, isSub] at this⟩
    · right; exact ⟨fun h => by have := hr 6 h (by decide); simp [isLt, isSub] at this,
                    fun h => by have := hr 12 h (by decide); simp [isLt, isSub] at this,
                    fun h => by have := hr 14 h (by decide); simp [isLt, isSub] at this⟩
  have h24 : (3 ∉ L ∧ 10 ∉ L ∧ 11 ∉ L) ∨ (5 ∉ L ∧ 12 ∉ L ∧ 13 ∉ L) := by
    rcases hfb 2 h2 4 h4 with hl | hr
    · left; exact ⟨fun h => by have := hl 3 h (by decide); simp [isLt, isSub] at this,
                   fun h => by have := hl 10 h (by decide); simp [isLt, isSub] at this,
                   fun h => by have := hl 11 h (by decide); simp [isLt, isSub] at this⟩
    · right; exact ⟨fun h => by have := hr 5 h (by decide); simp [isLt, isSub] at this,
                    fun h => by have := hr 12 h (by decide); simp [isLt, isSub] at this,
                    fun h => by have := hr 13 h (by decide); simp [isLt, isSub] at this⟩
  have hbound : ∀ (pool : List Nat), (∀ x ∈ L, x ∈ pool) → sumW6 pool ≤ 44 → sumW6 L ≤ 44 :=
    fun pool hs hle => Nat.le_trans (sumW6_sublist_le L pool hnd hs) hle
  have hmem : ∀ (pool : List Nat) (h : ∀ x ∈ L, x ∈ pool),
      (∀ x ∈ pool, x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 ∨ x = 9 ∨ x = 10 ∨ x = 11 ∨ x = 12 ∨ x = 13 ∨ x = 14) →
      True := fun _ _ _ => trivial
  have _ := hmem
  rcases h12 with ⟨a1, a2, a3⟩ | ⟨a1, a2, a3⟩ <;>
  rcases h14 with ⟨b1, b2, b3⟩ | ⟨b1, b2, b3⟩ <;>
  rcases h24 with ⟨c1, c2, c3⟩ | ⟨c1, c2, c3⟩
  · refine hbound [1, 2, 4, 6, 12, 7, 14] (fun x hx => ?_) (by decide)
    have hxb := hsub x hx; have hne8 : x ≠ 8 := fun e => hn8 (e ▸ hx)
    have : x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 ∨ x = 9 ∨ x = 10 ∨ x = 11 ∨ x = 12 ∨ x = 13 ∨ x = 14 := by omega
    rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      first | (simp; done) | exact absurd hx a1 | exact absurd hx a2 | exact absurd hx a3 | exact absurd hx b1 | exact absurd hx b2 | exact absurd hx b3 | exact absurd hx c1 | exact absurd hx c2 | exact absurd hx c3
  · refine hbound [1, 2, 4, 6, 10, 7, 14] (fun x hx => ?_) (by decide)
    have hxb := hsub x hx; have hne8 : x ≠ 8 := fun e => hn8 (e ▸ hx)
    have : x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 ∨ x = 9 ∨ x = 10 ∨ x = 11 ∨ x = 12 ∨ x = 13 ∨ x = 14 := by omega
    rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      first | (simp; done) | exact absurd hx a1 | exact absurd hx a2 | exact absurd hx a3 | exact absurd hx b1 | exact absurd hx b2 | exact absurd hx b3 | exact absurd hx c1 | exact absurd hx c2 | exact absurd hx c3
  · refine hbound [1, 2, 4, 7] (fun x hx => ?_) (by decide)
    have hxb := hsub x hx; have hne8 : x ≠ 8 := fun e => hn8 (e ▸ hx)
    have : x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 ∨ x = 9 ∨ x = 10 ∨ x = 11 ∨ x = 12 ∨ x = 13 ∨ x = 14 := by omega
    rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      first | (simp; done) | exact absurd hx a1 | exact absurd hx a2 | exact absurd hx a3 | exact absurd hx b1 | exact absurd hx b2 | exact absurd hx b3 | exact absurd hx c1 | exact absurd hx c2 | exact absurd hx c3
  · refine hbound [1, 2, 4, 3, 10, 7, 11] (fun x hx => ?_) (by decide)
    have hxb := hsub x hx; have hne8 : x ≠ 8 := fun e => hn8 (e ▸ hx)
    have : x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 ∨ x = 9 ∨ x = 10 ∨ x = 11 ∨ x = 12 ∨ x = 13 ∨ x = 14 := by omega
    rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      first | (simp; done) | exact absurd hx a1 | exact absurd hx a2 | exact absurd hx a3 | exact absurd hx b1 | exact absurd hx b2 | exact absurd hx b3 | exact absurd hx c1 | exact absurd hx c2 | exact absurd hx c3
  · refine hbound [1, 2, 4, 5, 12, 7, 13] (fun x hx => ?_) (by decide)
    have hxb := hsub x hx; have hne8 : x ≠ 8 := fun e => hn8 (e ▸ hx)
    have : x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 ∨ x = 9 ∨ x = 10 ∨ x = 11 ∨ x = 12 ∨ x = 13 ∨ x = 14 := by omega
    rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      first | (simp; done) | exact absurd hx a1 | exact absurd hx a2 | exact absurd hx a3 | exact absurd hx b1 | exact absurd hx b2 | exact absurd hx b3 | exact absurd hx c1 | exact absurd hx c2 | exact absurd hx c3
  · refine hbound [1, 2, 4, 7] (fun x hx => ?_) (by decide)
    have hxb := hsub x hx; have hne8 : x ≠ 8 := fun e => hn8 (e ▸ hx)
    have : x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 ∨ x = 9 ∨ x = 10 ∨ x = 11 ∨ x = 12 ∨ x = 13 ∨ x = 14 := by omega
    rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      first | (simp; done) | exact absurd hx a1 | exact absurd hx a2 | exact absurd hx a3 | exact absurd hx b1 | exact absurd hx b2 | exact absurd hx b3 | exact absurd hx c1 | exact absurd hx c2 | exact absurd hx c3
  · refine hbound [1, 2, 4, 5, 9, 7, 13] (fun x hx => ?_) (by decide)
    have hxb := hsub x hx; have hne8 : x ≠ 8 := fun e => hn8 (e ▸ hx)
    have : x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 ∨ x = 9 ∨ x = 10 ∨ x = 11 ∨ x = 12 ∨ x = 13 ∨ x = 14 := by omega
    rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      first | (simp; done) | exact absurd hx a1 | exact absurd hx a2 | exact absurd hx a3 | exact absurd hx b1 | exact absurd hx b2 | exact absurd hx b3 | exact absurd hx c1 | exact absurd hx c2 | exact absurd hx c3
  · refine hbound [1, 2, 4, 3, 9, 7, 11] (fun x hx => ?_) (by decide)
    have hxb := hsub x hx; have hne8 : x ≠ 8 := fun e => hn8 (e ▸ hx)
    have : x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 ∨ x = 9 ∨ x = 10 ∨ x = 11 ∨ x = 12 ∨ x = 13 ∨ x = 14 := by omega
    rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      first | (simp; done) | exact absurd hx a1 | exact absurd hx a2 | exact absurd hx a3 | exact absurd hx b1 | exact absurd hx b2 | exact absurd hx b3 | exact absurd hx c1 | exact absurd hx c2 | exact absurd hx c3

end R3Exact

#print axioms R3Exact.b4_four_sing_le_52
#print axioms R3Exact.b4_two_sing_le_39
#print axioms R3Exact.b4_three_sing_le_44
