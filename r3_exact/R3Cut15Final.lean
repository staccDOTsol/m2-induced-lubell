/-
  R3Cut15Final.lean - Exports the complete, unconditional `lambda6_cutB_le_88`
  covering all cut-vertex separator cases (popCount6 B1 in {1, 2, 3, 4, 5})
  for any induced-2C_2-free (Fishburn) family F in B_6 = 1..62.
  Zero Mathlib, zero `sorry`, zero `native_decide`, standard axioms only.
  Author: Jarett Dunn (@staccoverflow).
-/
import R3Core
import R3Sym
import R3CutVertex
import R3CutB15
import R3CutAll

namespace R3Exact

private def poolB15_f : List Nat := [48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62]
private def poolA15_f : List Nat := [33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46,
                                     48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62]

private def swapPerm6_f (i j : Nat) : Nat → Nat :=
  fun k => if k == i then j else if k == j then i else k

private theorem swapPerm6_f_isPerm6 (i j : Nat) (hi : i < 6) (hj : j < 6) :
    isPerm6 (swapPerm6_f i j) := by
  have h1 : ∀ a b c, a < 6 → b < 6 → c < 6 → swapPerm6_f a b c < 6 := by
    have hchk : (List.range 6).all (fun a => (List.range 6).all (fun b => (List.range 6).all (fun c =>
      decide (swapPerm6_f a b c < 6)))) = true := by decide
    simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq] at hchk
    exact fun a b c ha hb hc => hchk a ha b hb c hc
  have h2 : ∀ a b x y, a < 6 → b < 6 → x < 6 → y < 6 → swapPerm6_f a b x = swapPerm6_f a b y → x = y := by
    have hchk : (List.range 6).all (fun a => (List.range 6).all (fun b => (List.range 6).all (fun x => (List.range 6).all (fun y =>
      !(swapPerm6_f a b x == swapPerm6_f a b y) || (x == y))))) = true := by decide
    simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, beq_iff_eq] at hchk
    intro a b x y ha hb hx hy heq
    exact (hchk a ha b hb x hx y hy).resolve_left (fun h => h heq)
  exact ⟨fun k hk => h1 i j k hi hj hk, fun x y hx hy heq => h2 i j x y hi hj hx hy heq⟩

private theorem map_isAntichain_iso_f {f : Nat → Nat} {S : List Nat}
    (hiso : ∀ a ∈ S, ∀ b ∈ S, isComp (f a) (f b) = isComp a b)
    (hac : isAntichainProp S) : isAntichainProp (S.map f) := by
  intro x hx y hy hne
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hy
  rw [hiso a ha b hb]
  exact hac a ha b hb (fun e => hne (by rw [e]))

private theorem cutB_avoid_pair_f (F : List Nat) (hfb : isFishburnProp F)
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

-- All poolB15 / poolA15' maxACW certificates needed for cutB15_le_88
private theorem fB_dp2_1_20 : maxACW (poolB15_f.filter (fun z => !(isSub 3 z && !isSub 12 z))) 15 0 ≤ 20 := by decide
private theorem fB_dp2_2_20 : maxACW (poolB15_f.filter (fun z => !(isSub 12 z && !isSub 3 z))) 15 0 ≤ 20 := by decide
private theorem fB_1_6_1_20 : maxACW (poolB15_f.filter (fun z => !(isSub 1 z && !isSub 6 z))) 15 0 ≤ 20 := by decide
private theorem fB_1_6_2_30 : maxACW (poolB15_f.filter (fun z => !(isSub 6 z && !isSub 1 z))) 15 0 ≤ 30 := by decide
private theorem fB_1_14_1_12 : maxACW (poolB15_f.filter (fun z => !(isSub 1 z && !isSub 14 z))) 15 0 ≤ 12 := by decide
private theorem fB_1_14_2_30 : maxACW (poolB15_f.filter (fun z => !(isSub 14 z && !isSub 1 z))) 15 0 ≤ 30 := by decide
private theorem fB_3_5_1_30 : maxACW (poolB15_f.filter (fun z => !(isSub 3 z && !isSub 5 z))) 15 0 ≤ 30 := by decide
private theorem fB_3_5_2_30 : maxACW (poolB15_f.filter (fun z => !(isSub 5 z && !isSub 3 z))) 15 0 ≤ 30 := by decide
private theorem fB_no1_erase_24 : ([55, 59, 62] : List Nat).all (fun x =>
    decide (maxACW ((poolB15_f.filter (fun z => (z &&& 3) != 1)).erase x) 11 0 ≤ 24)) = true := by decide
private theorem fB_no2_erase_24 : ([55, 59, 61] : List Nat).all (fun x =>
    decide (maxACW ((poolB15_f.filter (fun z => (z &&& 3) != 2)).erase x) 11 0 ≤ 24)) = true := by decide
private theorem fB_chain3_20 :
    maxACW (poolB15_f.filter (fun z => (z &&& 7) == 0 || (z &&& 7) == 1 || (z &&& 7) == 3 || (z &&& 7) == 7)) 15 0 ≤ 20 := by decide
private theorem fB_chain4_10 :
    maxACW (poolB15_f.filter (fun z => (z &&& 15) == 0 || (z &&& 15) == 1 || (z &&& 15) == 3 || (z &&& 15) == 7 || (z &&& 15) == 15)) 15 0 ≤ 10 := by decide

private theorem fA_dp2_1_28 : maxACW (poolA15_f.filter (fun z => !(isSub 3 z && !isSub 12 z))) 23 0 ≤ 28 := by decide
private theorem fA_dp2_2_28 : maxACW (poolA15_f.filter (fun z => !(isSub 12 z && !isSub 3 z))) 23 0 ≤ 28 := by decide
private theorem fA_1_6_1_22 : maxACW (poolA15_f.filter (fun z => !(isSub 1 z && !isSub 6 z))) 17 0 ≤ 22 := by decide
private theorem fA_1_6_2_32 : maxACW (poolA15_f.filter (fun z => !(isSub 6 z && !isSub 1 z))) 25 0 ≤ 32 := by decide
private theorem fA_1_14_1_18 : maxACW (poolA15_f.filter (fun z => !(isSub 1 z && !isSub 14 z))) 15 0 ≤ 18 := by decide
private theorem fA_1_14_2_36 : maxACW (poolA15_f.filter (fun z => !(isSub 14 z && !isSub 1 z))) 27 0 ≤ 36 := by decide
private theorem fA_3_5_1_32 : maxACW (poolA15_f.filter (fun z => !(isSub 3 z && !isSub 5 z))) 25 0 ≤ 32 := by decide
private theorem fA_3_5_2_32 : maxACW (poolA15_f.filter (fun z => !(isSub 5 z && !isSub 3 z))) 25 0 ≤ 32 := by decide
private theorem fB_1_10_1_20 : maxACW (poolB15_f.filter (fun z => !(isSub 1 z && !isSub 10 z))) 15 0 ≤ 20 := by decide
private theorem fB_1_10_2_30 : maxACW (poolB15_f.filter (fun z => !(isSub 10 z && !isSub 1 z))) 15 0 ≤ 30 := by decide
private theorem fB_1_12_1_20 : maxACW (poolB15_f.filter (fun z => !(isSub 1 z && !isSub 12 z))) 15 0 ≤ 20 := by decide
private theorem fB_1_12_2_30 : maxACW (poolB15_f.filter (fun z => !(isSub 12 z && !isSub 1 z))) 15 0 ≤ 30 := by decide
private theorem fB_3_9_1_30 : maxACW (poolB15_f.filter (fun z => !(isSub 3 z && !isSub 9 z))) 15 0 ≤ 30 := by decide
private theorem fB_3_9_2_30 : maxACW (poolB15_f.filter (fun z => !(isSub 9 z && !isSub 3 z))) 15 0 ≤ 30 := by decide
private theorem fB_5_9_1_30 : maxACW (poolB15_f.filter (fun z => !(isSub 5 z && !isSub 9 z))) 15 0 ≤ 30 := by decide
private theorem fB_5_9_2_30 : maxACW (poolB15_f.filter (fun z => !(isSub 9 z && !isSub 5 z))) 15 0 ≤ 30 := by decide
private theorem fA_1_10_1_22 : maxACW (poolA15_f.filter (fun z => !(isSub 1 z && !isSub 10 z))) 17 0 ≤ 22 := by decide
private theorem fA_1_10_2_32 : maxACW (poolA15_f.filter (fun z => !(isSub 10 z && !isSub 1 z))) 25 0 ≤ 32 := by decide
private theorem fA_1_12_1_22 : maxACW (poolA15_f.filter (fun z => !(isSub 1 z && !isSub 12 z))) 17 0 ≤ 22 := by decide
private theorem fA_1_12_2_32 : maxACW (poolA15_f.filter (fun z => !(isSub 12 z && !isSub 1 z))) 25 0 ≤ 32 := by decide
private theorem fA_3_9_1_32 : maxACW (poolA15_f.filter (fun z => !(isSub 3 z && !isSub 9 z))) 25 0 ≤ 32 := by decide
private theorem fA_3_9_2_32 : maxACW (poolA15_f.filter (fun z => !(isSub 9 z && !isSub 3 z))) 25 0 ≤ 32 := by decide
private theorem fA_5_9_1_32 : maxACW (poolA15_f.filter (fun z => !(isSub 5 z && !isSub 9 z))) 25 0 ≤ 32 := by decide
private theorem fA_5_9_2_32 : maxACW (poolA15_f.filter (fun z => !(isSub 9 z && !isSub 5 z))) 25 0 ≤ 32 := by decide

private theorem fA_no1_30 : maxACW (poolA15_f.filter (fun z => (z &&& 3) != 1)) 21 0 ≤ 30 := by decide
private theorem fA_no2_30 : maxACW (poolA15_f.filter (fun z => (z &&& 3) != 2)) 21 0 ≤ 30 := by decide
private theorem fA_chain3_20 :
    maxACW (poolA15_f.filter (fun z => (z &&& 7) == 0 || (z &&& 7) == 1 || (z &&& 7) == 3 || (z &&& 7) == 7)) 29 0 ≤ 20 := by decide
private theorem fA_chain4_10 :
    maxACW (poolA15_f.filter (fun z => (z &&& 15) == 0 || (z &&& 15) == 1 || (z &&& 15) == 3 || (z &&& 15) == 7 || (z &&& 15) == 15)) 29 0 ≤ 10 := by decide

-- 5-line proof: if 3, 12 ∈ L ⊆ B_4 \ {0, 15} is Fishburn, sumW6 L ≤ 42 ≤ 44!
private theorem b4_dp2_3_12_le_44 (L : List Nat) (hnd : L.Nodup)
    (hsub : ∀ x ∈ L, 1 ≤ x ∧ x ≤ 14) (hfb : isFishburnProp L)
    (h3 : 3 ∈ L) (h12 : 12 ∈ L) : sumW6 L ≤ 44 := by
  have hno_12_or_48 : (4 ∉ L ∧ 8 ∉ L) ∨ (1 ∉ L ∧ 2 ∉ L) := by
    have h4 : 4 ∈ L → (1 ∉ L ∧ 2 ∉ L) := fun h4 => ⟨fun h1 => by
      rcases hfb 1 h1 4 h4 with hl | hr
      · have := hl 3 h3 (by decide); simp [isLt, isSub] at this
      · have := hr 12 h12 (by decide); simp [isLt, isSub] at this,
      fun h2 => by
      rcases hfb 2 h2 4 h4 with hl | hr
      · have := hl 3 h3 (by decide); simp [isLt, isSub] at this
      · have := hr 12 h12 (by decide); simp [isLt, isSub] at this⟩
    have h8 : 8 ∈ L → (1 ∉ L ∧ 2 ∉ L) := fun h8 => ⟨fun h1 => by
      rcases hfb 1 h1 8 h8 with hl | hr
      · have := hl 3 h3 (by decide); simp [isLt, isSub] at this
      · have := hr 12 h12 (by decide); simp [isLt, isSub] at this,
      fun h2 => by
      rcases hfb 2 h2 8 h8 with hl | hr
      · have := hl 3 h3 (by decide); simp [isLt, isSub] at this
      · have := hr 12 h12 (by decide); simp [isLt, isSub] at this⟩
    by_cases hf : 4 ∈ L
    · exact Or.inr (h4 hf)
    · by_cases he : 8 ∈ L
      · exact Or.inr (h8 he)
      · exact Or.inl ⟨hf, he⟩
  have h312 : (7 ∉ L ∧ 11 ∉ L) ∨ (13 ∉ L ∧ 14 ∉ L) := by
    rcases hfb 3 h3 12 h12 with hl | hr
    · left; exact ⟨fun h => by have := hl 7 h (by decide); simp [isLt, isSub] at this,
                   fun h => by have := hl 11 h (by decide); simp [isLt, isSub] at this⟩
    · right; exact ⟨fun h => by have := hr 13 h (by decide); simp [isLt, isSub] at this,
                    fun h => by have := hr 14 h (by decide); simp [isLt, isSub] at this⟩
  have hbound : ∀ (pool : List Nat), (∀ x ∈ L, x ∈ pool) → sumW6 pool ≤ 44 → sumW6 L ≤ 44 :=
    fun pool hs hle => Nat.le_trans (sumW6_sublist_le L pool hnd hs) hle
  have hcase_48 : ∀ (hn4 : 4 ∉ L) (hn8 : 8 ∉ L), sumW6 L ≤ 44 := fun hn4 hn8 => by
    have hcase_12 : ∀ (hn5 : 5 ∉ L) (hn9 : 9 ∉ L) (hn13 : 13 ∉ L), sumW6 L ≤ 44 := fun a b c => by
      rcases h312 with ⟨d, e⟩ | ⟨f, g⟩
      · refine hbound [1, 2, 3, 6, 10, 12, 14] (fun x hx => ?_) (by decide)
        have hb := hsub x hx; have : x ≠ 4 := fun e' => hn4 (e' ▸ hx); have : x ≠ 8 := fun e' => hn8 (e' ▸ hx)
        have : x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 5 ∨ x = 6 ∨ x = 7 ∨ x = 9 ∨ x = 10 ∨ x = 11 ∨ x = 12 ∨ x = 13 ∨ x = 14 := by omega
        rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
          first | (simp; done) | exact absurd hx a | exact absurd hx b | exact absurd hx c | exact absurd hx d | exact absurd hx e
      · refine hbound [1, 2, 3, 6, 10, 12, 7, 11] (fun x hx => ?_) (by decide)
        have hb := hsub x hx; have : x ≠ 4 := fun e' => hn4 (e' ▸ hx); have : x ≠ 8 := fun e' => hn8 (e' ▸ hx)
        have : x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 5 ∨ x = 6 ∨ x = 7 ∨ x = 9 ∨ x = 10 ∨ x = 11 ∨ x = 12 ∨ x = 13 ∨ x = 14 := by omega
        rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
          first | (simp; done) | exact absurd hx a | exact absurd hx b | exact absurd hx c | exact absurd hx f | exact absurd hx g
    have hcase_21 : ∀ (hn6 : 6 ∉ L) (hn10 : 10 ∉ L) (hn14 : 14 ∉ L), sumW6 L ≤ 44 := fun a b c => by
      rcases h312 with ⟨d, e⟩ | ⟨f, g⟩
      · refine hbound [1, 2, 3, 5, 9, 12, 13] (fun x hx => ?_) (by decide)
        have hb := hsub x hx; have : x ≠ 4 := fun e' => hn4 (e' ▸ hx); have : x ≠ 8 := fun e' => hn8 (e' ▸ hx)
        have : x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 5 ∨ x = 6 ∨ x = 7 ∨ x = 9 ∨ x = 10 ∨ x = 11 ∨ x = 12 ∨ x = 13 ∨ x = 14 := by omega
        rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
          first | (simp; done) | exact absurd hx a | exact absurd hx b | exact absurd hx c | exact absurd hx d | exact absurd hx e
      · refine hbound [1, 2, 3, 5, 9, 12, 7, 11] (fun x hx => ?_) (by decide)
        have hb := hsub x hx; have : x ≠ 4 := fun e' => hn4 (e' ▸ hx); have : x ≠ 8 := fun e' => hn8 (e' ▸ hx)
        have : x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 5 ∨ x = 6 ∨ x = 7 ∨ x = 9 ∨ x = 10 ∨ x = 11 ∨ x = 12 ∨ x = 13 ∨ x = 14 := by omega
        rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
          first | (simp; done) | exact absurd hx a | exact absurd hx b | exact absurd hx c | exact absurd hx f | exact absurd hx g
    by_cases h1 : 1 ∈ L
    · by_cases h2 : 2 ∈ L
      · rcases hfb 1 h1 2 h2 with hl | hr
        · exact hcase_12 (fun h => by have := hl 5 h (by decide); simp [isLt, isSub] at this)
            (fun h => by have := hl 9 h (by decide); simp [isLt, isSub] at this)
            (fun h => by have := hl 13 h (by decide); simp [isLt, isSub] at this)
        · exact hcase_21 (fun h => by have := hr 6 h (by decide); simp [isLt, isSub] at this)
            (fun h => by have := hr 10 h (by decide); simp [isLt, isSub] at this)
            (fun h => by have := hr 14 h (by decide); simp [isLt, isSub] at this)
      · rcases h312 with ⟨d, e⟩ | ⟨f, g⟩
        · refine hbound [1, 3, 5, 6, 9, 10, 12, 13, 14] (fun x hx => ?_) (by decide)
          have hb := hsub x hx; have : x ≠ 2 := fun e' => h2 (e' ▸ hx); have : x ≠ 4 := fun e' => hn4 (e' ▸ hx); have : x ≠ 8 := fun e' => hn8 (e' ▸ hx)
          have : x = 1 ∨ x = 3 ∨ x = 5 ∨ x = 6 ∨ x = 7 ∨ x = 9 ∨ x = 10 ∨ x = 11 ∨ x = 12 ∨ x = 13 ∨ x = 14 := by omega
          rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
            first | (simp; done) | exact absurd hx d | exact absurd hx e
        · refine hbound [1, 3, 5, 6, 9, 10, 12, 7, 11] (fun x hx => ?_) (by decide)
          have hb := hsub x hx; have : x ≠ 2 := fun e' => h2 (e' ▸ hx); have : x ≠ 4 := fun e' => hn4 (e' ▸ hx); have : x ≠ 8 := fun e' => hn8 (e' ▸ hx)
          have : x = 1 ∨ x = 3 ∨ x = 5 ∨ x = 6 ∨ x = 7 ∨ x = 9 ∨ x = 10 ∨ x = 11 ∨ x = 12 ∨ x = 13 ∨ x = 14 := by omega
          rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
            first | (simp; done) | exact absurd hx f | exact absurd hx g
    · rcases h312 with ⟨d, e⟩ | ⟨f, g⟩
      · refine hbound [2, 3, 5, 6, 9, 10, 12, 13, 14] (fun x hx => ?_) (by decide)
        have hb := hsub x hx; have : x ≠ 1 := fun e' => h1 (e' ▸ hx); have : x ≠ 4 := fun e' => hn4 (e' ▸ hx); have : x ≠ 8 := fun e' => hn8 (e' ▸ hx)
        have : x = 2 ∨ x = 3 ∨ x = 5 ∨ x = 6 ∨ x = 7 ∨ x = 9 ∨ x = 10 ∨ x = 11 ∨ x = 12 ∨ x = 13 ∨ x = 14 := by omega
        rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
          first | (simp; done) | exact absurd hx d | exact absurd hx e
      · refine hbound [2, 3, 5, 6, 9, 10, 12, 7, 11] (fun x hx => ?_) (by decide)
        have hb := hsub x hx; have : x ≠ 1 := fun e' => h1 (e' ▸ hx); have : x ≠ 4 := fun e' => hn4 (e' ▸ hx); have : x ≠ 8 := fun e' => hn8 (e' ▸ hx)
        have : x = 2 ∨ x = 3 ∨ x = 5 ∨ x = 6 ∨ x = 7 ∨ x = 9 ∨ x = 10 ∨ x = 11 ∨ x = 12 ∨ x = 13 ∨ x = 14 := by omega
        rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
          first | (simp; done) | exact absurd hx f | exact absurd hx g
  rcases hno_12_or_48 with ⟨hn4, hn8⟩ | ⟨hn1, hn2⟩
  · exact hcase_48 hn4 hn8
  · -- Symmetrically, swap bits {0,1} <-> {2,3} via permMask6!
    let p := fun k => if k == 0 then 2 else if k == 1 then 3 else if k == 2 then 0 else if k == 3 then 1 else k
    have hp : isPerm6 p := by
      have h1 : ∀ c, c < 6 → p c < 6 := by
        have hc : (List.range 6).all (fun c => decide (p c < 6)) = true := by decide
        simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq] at hc; exact hc
      have h2 : ∀ x y, x < 6 → y < 6 → p x = p y → x = y := by
        have hc : (List.range 6).all (fun x => (List.range 6).all (fun y => !(p x == p y) || (x == y))) = true := by decide
        simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, beq_iff_eq] at hc
        intro x y hx hy heq; exact (hc x hx y hy).resolve_left (fun h => h heq)
      exact ⟨h1, h2⟩
    have hL64 : ∀ x ∈ L, x < 64 := fun x hx => by have := (hsub x hx).2; omega
    let L' := L.map (permMask6 p)
    have hL'_sub : ∀ x ∈ L', 1 ≤ x ∧ x ≤ 14 := fun x hx => by
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx; have hu' := hsub u hu
      have hc : (List.range 15).all (fun t => if t == 0 then true else decide (1 ≤ permMask6 p t ∧ permMask6 p t ≤ 14)) = true := by decide
      simp only [List.all_eq_true, List.mem_range] at hc
      simpa [show u ≠ 0 from by omega] using hc u (by omega)
    have hL'_fb : isFishburnProp L' := fun a ha b hb => by
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ha; obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hb
      rcases hfb u hu v hv with hl | hr
      · left; intro y hy hlt; obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hy
        rw [permMask6_isLt p hp u w (hL64 u hu) (hL64 w hw)] at hlt
        rw [permMask6_isLt p hp v w (hL64 v hv) (hL64 w hw)]; exact hl w hw hlt
      · right; intro y hy hlt; obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hy
        rw [permMask6_isLt p hp v w (hL64 v hv) (hL64 w hw)] at hlt
        rw [permMask6_isLt p hp u w (hL64 u hu) (hL64 w hw)]; exact hr w hw hlt
    have hL'_nd : L'.Nodup := map_nodup_of_inj hnd (fun a ha b hb he => permMask6_inj p hp a b (hL64 a ha) (hL64 b hb) he)
    have hL'_3 : 3 ∈ L' := List.mem_map.mpr ⟨12, h12, by decide⟩
    have hL'_12 : 12 ∈ L' := List.mem_map.mpr ⟨3, h3, by decide⟩
    have hL'_n4 : 4 ∉ L' := fun h => by
      obtain ⟨u, hu, he⟩ := List.mem_map.mp h
      have hc : (List.range 15).all (fun t => if permMask6 p t == 4 then t == 1 else true) = true := by decide
      simp only [List.all_eq_true, List.mem_range] at hc
      have : u = 1 := by simpa [he] using hc u (by have := (hsub u hu).2; omega)
      exact hn1 (this ▸ hu)
    have hL'_n8 : 8 ∉ L' := fun h => by
      obtain ⟨u, hu, he⟩ := List.mem_map.mp h
      have hc : (List.range 15).all (fun t => if permMask6 p t == 8 then t == 2 else true) = true := by decide
      simp only [List.all_eq_true, List.mem_range] at hc
      have : u = 2 := by simpa [he] using hc u (by have := (hsub u hu).2; omega)
      exact hn2 (this ▸ hu)
    rw [← sumW6_map_permMask6 p hp L hL64]
    have hcase' : ∀ (a b : Nat), a ∉ L' → b ∉ L' → a = 4 → b = 8 → sumW6 L' ≤ 44 := fun _ _ ha hb ha4 hb8 => by
      subst ha4; subst hb8
      -- reuse exact same proof on L'
      have h312' : (7 ∉ L' ∧ 11 ∉ L') ∨ (13 ∉ L' ∧ 14 ∉ L') := by
        rcases hL'_fb 3 hL'_3 12 hL'_12 with hl | hr
        · left; exact ⟨fun h => by have := hl 7 h (by decide); simp [isLt, isSub] at this,
                       fun h => by have := hl 11 h (by decide); simp [isLt, isSub] at this⟩
        · right; exact ⟨fun h => by have := hr 13 h (by decide); simp [isLt, isSub] at this,
                        fun h => by have := hr 14 h (by decide); simp [isLt, isSub] at this⟩
      have hb' : ∀ (pool : List Nat), (∀ x ∈ L', x ∈ pool) → sumW6 pool ≤ 44 → sumW6 L' ≤ 44 :=
        fun pool hs hle => Nat.le_trans (sumW6_sublist_le L' pool hL'_nd hs) hle
      by_cases h1 : 1 ∈ L'
      · by_cases h2 : 2 ∈ L'
        · rcases hL'_fb 1 h1 2 h2 with hl | hr
          · have a1 : 5 ∉ L' := fun h => by have := hl 5 h (by decide); simp [isLt, isSub] at this
            have a2 : 9 ∉ L' := fun h => by have := hl 9 h (by decide); simp [isLt, isSub] at this
            have a3 : 13 ∉ L' := fun h => by have := hl 13 h (by decide); simp [isLt, isSub] at this
            rcases h312' with ⟨d, e⟩ | ⟨f, g⟩
            · refine hb' [1, 2, 3, 6, 10, 12, 14] (fun x hx => ?_) (by decide)
              have hu := hL'_sub x hx; have : x ≠ 4 := fun e' => ha (e' ▸ hx); have : x ≠ 8 := fun e' => hb (e' ▸ hx)
              have : x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 5 ∨ x = 6 ∨ x = 7 ∨ x = 9 ∨ x = 10 ∨ x = 11 ∨ x = 12 ∨ x = 13 ∨ x = 14 := by omega
              rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | (simp; done) | exact absurd hx a1 | exact absurd hx a2 | exact absurd hx a3 | exact absurd hx d | exact absurd hx e
            · refine hb' [1, 2, 3, 6, 10, 12, 7, 11] (fun x hx => ?_) (by decide)
              have hu := hL'_sub x hx; have : x ≠ 4 := fun e' => ha (e' ▸ hx); have : x ≠ 8 := fun e' => hb (e' ▸ hx)
              have : x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 5 ∨ x = 6 ∨ x = 7 ∨ x = 9 ∨ x = 10 ∨ x = 11 ∨ x = 12 ∨ x = 13 ∨ x = 14 := by omega
              rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | (simp; done) | exact absurd hx a1 | exact absurd hx a2 | exact absurd hx a3 | exact absurd hx f | exact absurd hx g
          · have a1 : 6 ∉ L' := fun h => by have := hr 6 h (by decide); simp [isLt, isSub] at this
            have a2 : 10 ∉ L' := fun h => by have := hr 10 h (by decide); simp [isLt, isSub] at this
            have a3 : 14 ∉ L' := fun h => by have := hr 14 h (by decide); simp [isLt, isSub] at this
            rcases h312' with ⟨d, e⟩ | ⟨f, g⟩
            · refine hb' [1, 2, 3, 5, 9, 12, 13] (fun x hx => ?_) (by decide)
              have hu := hL'_sub x hx; have : x ≠ 4 := fun e' => ha (e' ▸ hx); have : x ≠ 8 := fun e' => hb (e' ▸ hx)
              have : x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 5 ∨ x = 6 ∨ x = 7 ∨ x = 9 ∨ x = 10 ∨ x = 11 ∨ x = 12 ∨ x = 13 ∨ x = 14 := by omega
              rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | (simp; done) | exact absurd hx a1 | exact absurd hx a2 | exact absurd hx a3 | exact absurd hx d | exact absurd hx e
            · refine hb' [1, 2, 3, 5, 9, 12, 7, 11] (fun x hx => ?_) (by decide)
              have hu := hL'_sub x hx; have : x ≠ 4 := fun e' => ha (e' ▸ hx); have : x ≠ 8 := fun e' => hb (e' ▸ hx)
              have : x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 5 ∨ x = 6 ∨ x = 7 ∨ x = 9 ∨ x = 10 ∨ x = 11 ∨ x = 12 ∨ x = 13 ∨ x = 14 := by omega
              rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | (simp; done) | exact absurd hx a1 | exact absurd hx a2 | exact absurd hx a3 | exact absurd hx f | exact absurd hx g
        · rcases h312' with ⟨d, e⟩ | ⟨f, g⟩
          · refine hb' [1, 3, 5, 6, 9, 10, 12, 13, 14] (fun x hx => ?_) (by decide)
            have hu := hL'_sub x hx; have : x ≠ 2 := fun e' => h2 (e' ▸ hx); have : x ≠ 4 := fun e' => ha (e' ▸ hx); have : x ≠ 8 := fun e' => hb (e' ▸ hx)
            have : x = 1 ∨ x = 3 ∨ x = 5 ∨ x = 6 ∨ x = 7 ∨ x = 9 ∨ x = 10 ∨ x = 11 ∨ x = 12 ∨ x = 13 ∨ x = 14 := by omega
            rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | (simp; done) | exact absurd hx d | exact absurd hx e
          · refine hb' [1, 3, 5, 6, 9, 10, 12, 7, 11] (fun x hx => ?_) (by decide)
            have hu := hL'_sub x hx; have : x ≠ 2 := fun e' => h2 (e' ▸ hx); have : x ≠ 4 := fun e' => ha (e' ▸ hx); have : x ≠ 8 := fun e' => hb (e' ▸ hx)
            have : x = 1 ∨ x = 3 ∨ x = 5 ∨ x = 6 ∨ x = 7 ∨ x = 9 ∨ x = 10 ∨ x = 11 ∨ x = 12 ∨ x = 13 ∨ x = 14 := by omega
            rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | (simp; done) | exact absurd hx f | exact absurd hx g
      · rcases h312' with ⟨d, e⟩ | ⟨f, g⟩
        · refine hb' [2, 3, 5, 6, 9, 10, 12, 13, 14] (fun x hx => ?_) (by decide)
          have hu := hL'_sub x hx; have : x ≠ 1 := fun e' => h1 (e' ▸ hx); have : x ≠ 4 := fun e' => ha (e' ▸ hx); have : x ≠ 8 := fun e' => hb (e' ▸ hx)
          have : x = 2 ∨ x = 3 ∨ x = 5 ∨ x = 6 ∨ x = 7 ∨ x = 9 ∨ x = 10 ∨ x = 11 ∨ x = 12 ∨ x = 13 ∨ x = 14 := by omega
          rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | (simp; done) | exact absurd hx d | exact absurd hx e
        · refine hb' [2, 3, 5, 6, 9, 10, 12, 7, 11] (fun x hx => ?_) (by decide)
          have hu := hL'_sub x hx; have : x ≠ 1 := fun e' => h1 (e' ▸ hx); have : x ≠ 4 := fun e' => ha (e' ▸ hx); have : x ≠ 8 := fun e' => hb (e' ▸ hx)
          have : x = 2 ∨ x = 3 ∨ x = 5 ∨ x = 6 ∨ x = 7 ∨ x = 9 ∨ x = 10 ∨ x = 11 ∨ x = 12 ∨ x = 13 ∨ x = 14 := by omega
          rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | (simp; done) | exact absurd hx f | exact absurd hx g
    exact hcase' 4 8 hL'_n4 hL'_n8 rfl rfl

-- Helper: transport a cutB15 family through a bit-permutation preserving 15 (i.e. permuting {0,1,2,3} and {4,5})
private theorem cutB15_canon_le_88 (F : List Nat) (hnd : F.Nodup)
    (hsub : ∀ x ∈ F, 1 ≤ x ∧ x ≤ 62) (hfb : isFishburnProp F)
    (hB1_up : ∃ y ∈ F, isLt 15 y = true)
    (hnonmax_sub : ∀ x ∈ F, (∃ y ∈ F, isLt x y = true) → isSub x 15 = true) :
    sumW6 F ≤ 88 := by
  have hF64 : ∀ x ∈ F, x < 64 := fun x hx => by have := (hsub x hx).2; omega
  let L := F.filter (fun x => isLt x 15)
  let R := F.filter (fun y => isLt 15 y)
  let I := F.filter (fun z => !isComp z 15)
  let RI := F.filter (fun z => !isSub z 15)
  have hL_b4 : ∀ x ∈ L, 1 ≤ x ∧ x ≤ 14 := fun x hx => by
    have hx' := List.mem_filter.mp hx; have hxb := hsub x hx'.1
    have hchk : (List.range 63).all (fun t => if t == 0 then true else if isLt t 15 then decide (1 ≤ t ∧ t ≤ 14) else true) = true := by decide
    simp only [List.all_eq_true, List.mem_range] at hchk
    simpa [show x ≠ 0 from by omega, hx'.2] using hchk x (by omega)
  have hL_fb : isFishburnProp L := fun a ha b hb => by
    rcases hfb a (List.mem_filter.mp ha).1 b (List.mem_filter.mp hb).1 with hl | hr
    · left; intro y hy; exact hl y (List.mem_filter.mp hy).1
    · right; intro y hy; exact hr y (List.mem_filter.mp hy).1
  have hRI_ac : isAntichainProp RI := fun a ha b hb hne => by
    have ha' := List.mem_filter.mp ha; have hb' := List.mem_filter.mp hb
    have hna : isSub a 15 = false := by simpa using ha'.2
    have hnb : isSub b 15 = false := by simpa using hb'.2
    cases h1 : isSub a b <;> cases h2 : isSub b a
    · simp [isComp, h1, h2]
    · exfalso; have := hnonmax_sub b hb'.1 ⟨a, ha'.1, by simp [isLt, hne.symm, h2]⟩; rw [hnb] at this; cases this
    · exfalso; have := hnonmax_sub a ha'.1 ⟨b, hb'.1, by simp [isLt, hne, h1]⟩; rw [hna] at this; cases this
    · exact absurd (isSub_antisymm h1 h2) hne
  have hI_ac : isAntichainProp I := fun a ha b hb hne => by
    have ha' := List.mem_filter.mp ha; have hb' := List.mem_filter.mp hb
    have hna : isSub a 15 = false := by
      have : isComp a 15 = false := by simpa using ha'.2
      simp only [isComp, Bool.or_eq_false_iff] at this; exact this.1
    have hnb : isSub b 15 = false := by
      have : isComp b 15 = false := by simpa using hb'.2
      simp only [isComp, Bool.or_eq_false_iff] at this; exact this.1
    exact hRI_ac a (List.mem_filter.mpr ⟨ha'.1, by simp [hna]⟩) b (List.mem_filter.mpr ⟨hb'.1, by simp [hnb]⟩) hne
  have hRI_le60 := lym_antichain6 RI (hnd.filter _) (fun z hz => hsub z (List.mem_filter.mp hz).1) hRI_ac
  have hsplit : sumW6 F ≤ 4 + sumW6 L + sumW6 RI := by
    have hgen : ∀ (xs : List Nat), xs.Nodup →
        sumW6 xs ≤ (if 15 ∈ xs then w6 15 else 0) + sumW6 (xs.filter (fun x => isLt x 15)) + sumW6 (xs.filter (fun z => !isSub z 15)) := by
      intro xs; induction xs with
      | nil => intro _; simp [sumW6]
      | cons x rest ih =>
        intro hnd'
        have hr := ih (List.nodup_cons.mp hnd').2
        have hnot := (List.nodup_cons.mp hnd').1
        by_cases hx15 : x = 15
        · subst hx15
          simp only [sumW6, List.filter_cons, show isLt 15 15 = false from by decide,
            show (!isSub 15 15) = false from by decide, Bool.false_eq_true, ite_false, List.mem_cons_self, ite_true] at hr ⊢
          simp only [hnot, ite_false, Nat.zero_add] at hr; omega
        · have hm : ((15 : Nat) ∈ x :: rest) ↔ ((15 : Nat) ∈ rest) := by simp [Ne.symm hx15]
          by_cases hsubx : isSub x 15 = true
          · have hltx : isLt x 15 = true := by simp [isLt, hx15, hsubx]
            simp only [sumW6, List.filter_cons, hltx, hsubx, Bool.not_true, Bool.false_eq_true, ite_true, ite_false, hm] at hr ⊢; omega
          · have hsubf : isSub x 15 = false := by cases h : isSub x 15 <;> simp_all
            have hltf : isLt x 15 = false := by simp [isLt, hsubf]
            simp only [sumW6, List.filter_cons, hltf, hsubf, Bool.not_false, Bool.false_eq_true, ite_true, ite_false, hm] at hr ⊢; omega
    have := hgen F hnd
    have hw15 : w6 15 = 4 := rfl
    change sumW6 F ≤ (if 15 ∈ F then w6 15 else 0) + sumW6 L + sumW6 RI at this
    split at this <;> omega
  have hRI_split : sumW6 RI = sumW6 R + sumW6 I := by
    have hgen : ∀ (xs : List Nat),
        sumW6 (xs.filter (fun z => !isSub z 15)) =
        sumW6 (xs.filter (fun y => isLt 15 y)) + sumW6 (xs.filter (fun z => !isComp z 15)) := by
      intro xs; induction xs with
      | nil => simp [sumW6]
      | cons x rest ih =>
        by_cases hsubx : isSub x 15 = true
        · have h1 : isLt 15 x = false := by
            cases h : isLt 15 x; rfl
            exfalso; have := isSub_antisymm hsubx (Bool.and_eq_true _ _ |>.mp h).2
            have hn := (Bool.and_eq_true _ _ |>.mp h).1; rw [this] at hn; simp at hn
          have h2 : isComp x 15 = true := by simp [isComp, hsubx]
          simp only [List.filter_cons, hsubx, h1, h2, Bool.not_true, Bool.false_eq_true, ite_false, ih]
        · have hsubf : isSub x 15 = false := by cases h : isSub x 15 <;> simp_all
          by_cases hgt : isLt 15 x = true
          · have h2 : isComp x 15 = true := by simp [isComp, (Bool.and_eq_true _ _ |>.mp hgt).2]
            simp only [List.filter_cons, hsubf, hgt, h2, Bool.not_false, Bool.not_true, Bool.false_eq_true, ite_true, ite_false, sumW6, ih]; omega
          · have hgtf : isLt 15 x = false := by cases h : isLt 15 x <;> simp_all
            have hsupf : isSub 15 x = false := by
              cases h : isSub 15 x; rfl
              exfalso; have hne : 15 ≠ x := fun e => by subst e; simp [isSub] at hsubf
              have : isLt 15 x = true := by simp [isLt, hne, h]
              rw [hgtf] at this; cases this
            have h2 : isComp x 15 = false := by simp [isComp, hsubf, hsupf]
            simp only [List.filter_cons, hsubf, hgtf, h2, Bool.not_false, Bool.false_eq_true, ite_true, ite_false, sumW6, ih]; omega
    exact hgen F
  -- WLOG 31 ∈ R (if 47 ∈ R and 31 ∉ R, swap bits 4 and 5)
  have hR_sub : ∀ y ∈ R, y = 31 ∨ y = 47 := fun y hy => by
    have hy' := List.mem_filter.mp hy; have hyb := hsub y hy'.1
    have hchk : (List.range 63).all (fun t => if isLt 15 t then t == 31 || t == 47 else true) = true := by decide
    simp only [List.all_eq_true, List.mem_range] at hchk
    simpa [hy'.2] using hchk y (by omega)
  have h31_case : ∀ (G : List Nat), G.Nodup → (∀ x ∈ G, 1 ≤ x ∧ x ≤ 62) → isFishburnProp G →
      (∀ x ∈ G, (∃ y ∈ G, isLt x y = true) → isSub x 15 = true) →
      31 ∈ G → sumW6 G ≤ 88 := by
    intro G hGnd hGsub hGfb hGnm h31G
    let GL := G.filter (fun x => isLt x 15)
    let GR := G.filter (fun y => isLt 15 y)
    let GI := G.filter (fun z => !isComp z 15)
    let GRI := G.filter (fun z => !isSub z 15)
    have hGL_b4 : ∀ x ∈ GL, 1 ≤ x ∧ x ≤ 14 := fun x hx => by
      have hx' := List.mem_filter.mp hx; have hxb := hGsub x hx'.1
      have hchk : (List.range 63).all (fun t => if t == 0 then true else if isLt t 15 then decide (1 ≤ t ∧ t ≤ 14) else true) = true := by decide
      simp only [List.all_eq_true, List.mem_range] at hchk
      simpa [show x ≠ 0 from by omega, hx'.2] using hchk x (by omega)
    have hGL_fb : isFishburnProp GL := fun a ha b hb => by
      rcases hGfb a (List.mem_filter.mp ha).1 b (List.mem_filter.mp hb).1 with hl | hr
      · left; intro y hy; exact hl y (List.mem_filter.mp hy).1
      · right; intro y hy; exact hr y (List.mem_filter.mp hy).1
    have hGRI_ac : isAntichainProp GRI := fun a ha b hb hne => by
      have ha' := List.mem_filter.mp ha; have hb' := List.mem_filter.mp hb
      have hna : isSub a 15 = false := by simpa using ha'.2
      have hnb : isSub b 15 = false := by simpa using hb'.2
      cases h1 : isSub a b <;> cases h2 : isSub b a
      · simp [isComp, h1, h2]
      · exfalso; have := hGnm b hb'.1 ⟨a, ha'.1, by simp [isLt, hne.symm, h2]⟩; rw [hnb] at this; cases this
      · exfalso; have := hGnm a ha'.1 ⟨b, hb'.1, by simp [isLt, hne, h1]⟩; rw [hna] at this; cases this
      · exact absurd (isSub_antisymm h1 h2) hne
    have hGI_ac : isAntichainProp GI := fun a ha b hb hne => by
      have ha' := List.mem_filter.mp ha; have hb' := List.mem_filter.mp hb
      have hna : isSub a 15 = false := by
        have : isComp a 15 = false := by simpa using ha'.2
        simp only [isComp, Bool.or_eq_false_iff] at this; exact this.1
      have hnb : isSub b 15 = false := by
        have : isComp b 15 = false := by simpa using hb'.2
        simp only [isComp, Bool.or_eq_false_iff] at this; exact this.1
      exact hGRI_ac a (List.mem_filter.mpr ⟨ha'.1, by simp [hna]⟩) b (List.mem_filter.mpr ⟨hb'.1, by simp [hnb]⟩) hne
    have hGI_incomp31 : ∀ z ∈ GI, isComp z 31 = false := fun z hz => by
      have hz' := List.mem_filter.mp hz
      have hna : isSub z 15 = false := by
        have : isComp z 15 = false := by simpa using hz'.2
        simp only [isComp, Bool.or_eq_false_iff] at this; exact this.1
      have hne : z ≠ 31 := fun e => by subst e; simp [isComp, isSub] at hz'
      exact hGRI_ac z (List.mem_filter.mpr ⟨hz'.1, by simp [hna]⟩) 31 (List.mem_filter.mpr ⟨h31G, by decide⟩) hne
    have hGI_subA : ∀ z ∈ GI, z = 32 ∨ z ∈ poolA15_f := fun z hz => by
      have hz' := List.mem_filter.mp hz; have hzb := hGsub z hz'.1
      have hc15 : isComp z 15 = false := by simpa using hz'.2
      have hc31 := hGI_incomp31 z hz
      have hchk : (List.range 63).all (fun t =>
        if !isComp t 15 && !isComp t 31 then (t == 32) || poolA15_f.contains t else true) = true := by decide
      simp only [List.all_eq_true, List.mem_range] at hchk
      have := hchk z (by omega)
      simp only [hc15, hc31, Bool.not_false, Bool.true_and, ite_true, Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at this
      exact this
    have hGI_subB : 47 ∈ G → ∀ z ∈ GI, z ∈ poolB15_f := fun h47G z hz => by
      have hz' := List.mem_filter.mp hz; have hzb := hGsub z hz'.1
      have hc15 : isComp z 15 = false := by simpa using hz'.2
      have hc31 := hGI_incomp31 z hz
      have hna : isSub z 15 = false := by simp only [isComp, Bool.or_eq_false_iff] at hc15; exact hc15.1
      have hne47 : z ≠ 47 := fun e => by subst e; simp [isComp, isSub] at hc15
      have hc47 := hGRI_ac z (List.mem_filter.mpr ⟨hz'.1, by simp [hna]⟩) 47 (List.mem_filter.mpr ⟨h47G, by decide⟩) hne47
      have hchk : (List.range 63).all (fun t =>
        if !isComp t 15 && !isComp t 31 && !isComp t 47 then poolB15_f.contains t else true) = true := by decide
      simp only [List.all_eq_true, List.mem_range] at hchk
      have := hchk z (by omega)
      simp only [hc15, hc31, hc47, Bool.not_false, Bool.true_and, ite_true, List.contains_iff_mem] at this
      exact this
    have hGsplit : sumW6 G ≤ 4 + sumW6 GL + sumW6 GR + sumW6 GI := by
      have hgen : ∀ (xs : List Nat), xs.Nodup →
          sumW6 xs ≤ (if 15 ∈ xs then w6 15 else 0) + sumW6 (xs.filter (fun x => isLt x 15)) +
            sumW6 (xs.filter (fun y => isLt 15 y)) + sumW6 (xs.filter (fun z => !isComp z 15)) := by
        intro xs; induction xs with
        | nil => intro _; simp [sumW6]
        | cons x rest ih =>
          intro hnd'
          have hr := ih (List.nodup_cons.mp hnd').2; have hnot := (List.nodup_cons.mp hnd').1
          by_cases hx15 : x = 15
          · subst hx15
            simp only [sumW6, List.filter_cons, show isLt 15 15 = false from by decide,
              show (!isComp 15 15) = false from by decide, Bool.false_eq_true, ite_false, List.mem_cons_self, ite_true] at hr ⊢
            simp only [hnot, ite_false, Nat.zero_add] at hr; omega
          · have hm : ((15 : Nat) ∈ x :: rest) ↔ ((15 : Nat) ∈ rest) := by simp [Ne.symm hx15]
            by_cases h1 : isLt x 15 = true
            · have h2 : isLt 15 x = false := by
                cases h : isLt 15 x; rfl
                exfalso; have := isSub_antisymm (Bool.and_eq_true _ _ |>.mp h1).2 (Bool.and_eq_true _ _ |>.mp h).2
                exact absurd this hx15
              have h3 : isComp x 15 = true := by simp [isComp, (Bool.and_eq_true _ _ |>.mp h1).2]
              simp only [sumW6, List.filter_cons, h1, h2, h3, Bool.not_true, Bool.false_eq_true, ite_true, ite_false, hm] at hr ⊢; omega
            · have h1f : isLt x 15 = false := by cases h : isLt x 15 <;> simp_all
              by_cases h2 : isLt 15 x = true
              · have h3 : isComp x 15 = true := by simp [isComp, (Bool.and_eq_true _ _ |>.mp h2).2]
                simp only [sumW6, List.filter_cons, h1f, h2, h3, Bool.not_true, Bool.false_eq_true, ite_true, ite_false, hm] at hr ⊢; omega
              · have h2f : isLt 15 x = false := by cases h : isLt 15 x <;> simp_all
                have h3 : isComp x 15 = false := by
                  cases hs1 : isSub x 15 <;> cases hs2 : isSub 15 x
                  · simp [isComp, hs1, hs2]
                  · exfalso; have hlt : isLt 15 x = true := by simp [isLt, Ne.symm hx15, hs2]
                    rw [h2f] at hlt; cases hlt
                  · exfalso; have hlt : isLt x 15 = true := by simp [isLt, hx15, hs1]
                    rw [h1f] at hlt; cases hlt
                  · exact absurd (isSub_antisymm hs1 hs2) hx15
                simp only [sumW6, List.filter_cons, h1f, h2f, h3, Bool.not_false, Bool.false_eq_true, ite_true, ite_false, hm] at hr ⊢; omega
      have := hgen G hGnd
      have hw15 : w6 15 = 4 := rfl
      change sumW6 G ≤ (if 15 ∈ G then w6 15 else 0) + sumW6 GL + sumW6 GR + sumW6 GI at this
      split at this <;> omega
    have hGR_le : (47 ∈ G → sumW6 GR ≤ 20) ∧ (47 ∉ G → sumW6 GR ≤ 10) := by
      have hGR_sub : ∀ y ∈ GR, y ∈ [31, 47] := fun y hy => by
        have hy' := List.mem_filter.mp hy; have hyb := hGsub y hy'.1
        have hchk : (List.range 63).all (fun t => if isLt 15 t then t == 31 || t == 47 else true) = true := by decide
        simp only [List.all_eq_true, List.mem_range] at hchk
        simp only [List.mem_cons, List.not_mem_nil, or_false]; simpa [hy'.2] using hchk y (by omega)
      refine ⟨fun _ => by
        have := sumW6_sublist_le GR [31, 47] (hGnd.filter _) hGR_sub
        have : sumW6 [31, 47] = 20 := rfl; omega,
        fun hn47 => by
        have := sumW6_sublist_le GR [31] (hGnd.filter _) (fun y hy => by
          have hm := hGR_sub y hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm ⊢
          rcases hm with rfl | rfl
          · rfl
          · exact absurd (List.mem_filter.mp hy).1 hn47)
        have : sumW6 [31] = 10 := rfl; omega⟩
    have h32_bound : 32 ∈ GI → sumW6 GI ≤ 10 := fun h32 => by
      have hsub32 : ∀ z ∈ GI, z ∈ [32] := fun z hz => by
        rcases hGI_subA z hz with rfl | hm
        · simp
        · exfalso
          have hlt : isLt 32 z = true := by
            have hc : poolA15_f.all (fun t => isLt 32 t) = true := by decide
            exact List.all_eq_true.mp hc z hm
          have hne : z ≠ 32 := fun e => by subst e; simp [isLt] at hlt
          have := hGI_ac z hz 32 h32 hne
          simp [isComp, (Bool.and_eq_true _ _ |>.mp hlt).2] at this
      have := sumW6_sublist_le GI [32] (hGnd.filter _) hsub32
      have : sumW6 [32] = 10 := rfl; omega
    have hGI_in_poolA_of_n32 : 32 ∉ GI → ∀ z ∈ GI, z ∈ poolA15_f := fun hn32 z hz =>
      (hGI_subA z hz).resolve_left (fun e => hn32 (e ▸ hz))
    -- Core helper: bound sumW6 GI from cutB_avoid_pair_f + fB_*/fA_*!
    have hGI_avoid_bound : ∀ (u v bB bA fA1 fA2 : Nat),
        u ∈ GL → v ∈ GL →
        maxACW (poolB15_f.filter (fun z => !(isSub u z && !isSub v z))) 15 0 ≤ bB →
        maxACW (poolB15_f.filter (fun z => !(isSub v z && !isSub u z))) 15 0 ≤ bB →
        (poolA15_f.filter (fun z => !(isSub u z && !isSub v z))).length ≤ fA1 →
        (poolA15_f.filter (fun z => !(isSub v z && !isSub u z))).length ≤ fA2 →
        maxACW (poolA15_f.filter (fun z => !(isSub u z && !isSub v z))) fA1 0 ≤ bA →
        maxACW (poolA15_f.filter (fun z => !(isSub v z && !isSub u z))) fA2 0 ≤ bA →
        (47 ∈ G → sumW6 GI ≤ bB) ∧ (47 ∉ G → 32 ∉ GI → sumW6 GI ≤ bA) := by
      intro u v bB bA fA1 fA2 huL hvL hB1 hB2 hL1 hL2 hA1 hA2
      have hpair := cutB_avoid_pair_f G hGfb u v (List.mem_filter.mp huL).1 (List.mem_filter.mp hvL).1 GI
        (fun z hz => (List.mem_filter.mp hz).1)
        (fun hu => by
          have h1 := (List.mem_filter.mp hu).2
          have h2 := (Bool.and_eq_true _ _ |>.mp (List.mem_filter.mp huL).2).2
          simp [isComp, h2] at h1)
        (fun hv => by
          have h1 := (List.mem_filter.mp hv).2
          have h2 := (Bool.and_eq_true _ _ |>.mp (List.mem_filter.mp hvL).2).2
          simp [isComp, h2] at h1)
      refine ⟨fun h47 => ?_, fun _ hn32 => ?_⟩
      · rcases hpair with hn1 | hn2
        · have hsub' : ∀ z ∈ GI, z ∈ poolB15_f.filter (fun z => !(isSub u z && !isSub v z)) := fun z hz =>
            List.mem_filter.mpr ⟨hGI_subB h47 z hz, by
              have hb := hn1 z hz
              cases hsu : isSub u z <;> cases hsv : isSub v z <;> simp_all⟩
          exact Nat.le_trans (maxACW_sound 15 _ GI (List.length_filter_le _ _) (hGnd.filter _) hsub' hGI_ac) hB1
        · have hsub' : ∀ z ∈ GI, z ∈ poolB15_f.filter (fun z => !(isSub v z && !isSub u z)) := fun z hz =>
            List.mem_filter.mpr ⟨hGI_subB h47 z hz, by
              have hb := hn2 z hz
              cases hsu : isSub u z <;> cases hsv : isSub v z <;> simp_all⟩
          exact Nat.le_trans (maxACW_sound 15 _ GI (List.length_filter_le _ _) (hGnd.filter _) hsub' hGI_ac) hB2
      · rcases hpair with hn1 | hn2
        · have hsub' : ∀ z ∈ GI, z ∈ poolA15_f.filter (fun z => !(isSub u z && !isSub v z)) := fun z hz =>
            List.mem_filter.mpr ⟨hGI_in_poolA_of_n32 hn32 z hz, by
              have hb := hn1 z hz
              cases hsu : isSub u z <;> cases hsv : isSub v z <;> simp_all⟩
          exact Nat.le_trans (maxACW_sound fA1 _ GI hL1 (hGnd.filter _) hsub' hGI_ac) hA1
        · have hsub' : ∀ z ∈ GI, z ∈ poolA15_f.filter (fun z => !(isSub v z && !isSub u z)) := fun z hz =>
            List.mem_filter.mpr ⟨hGI_in_poolA_of_n32 hn32 z hz, by
              have hb := hn2 z hz
              cases hsu : isSub u z <;> cases hsv : isSub v z <;> simp_all⟩
          exact Nat.le_trans (maxACW_sound fA2 _ GI hL2 (hGnd.filter _) hsub' hGI_ac) hA2
    -- Close the easy `sumW6 GL ≤ 24` case immediately via `lym_antichain6` on `GRI`!
    by_cases hGL24 : sumW6 GL ≤ 24
    · have hGRI_le60 := lym_antichain6 GRI (hGnd.filter _) (fun z hz => hGsub z (List.mem_filter.mp hz).1) hGRI_ac
      have hsp : sumW6 G ≤ 4 + sumW6 GL + sumW6 GRI := by
        have hgen : ∀ (xs : List Nat), xs.Nodup →
            sumW6 xs ≤ (if 15 ∈ xs then w6 15 else 0) + sumW6 (xs.filter (fun x => isLt x 15)) + sumW6 (xs.filter (fun z => !isSub z 15)) := by
          intro xs; induction xs with
          | nil => intro _; simp [sumW6]
          | cons x rest ih =>
            intro hnd'
            have hr := ih (List.nodup_cons.mp hnd').2; have hnot := (List.nodup_cons.mp hnd').1
            by_cases hx15 : x = 15
            · subst hx15
              simp only [sumW6, List.filter_cons, show isLt 15 15 = false from by decide,
                show (!isSub 15 15) = false from by decide, Bool.false_eq_true, ite_false, List.mem_cons_self, ite_true] at hr ⊢
              simp only [hnot, ite_false, Nat.zero_add] at hr; omega
            · have hm : ((15 : Nat) ∈ x :: rest) ↔ ((15 : Nat) ∈ rest) := by simp [Ne.symm hx15]
              by_cases hsubx : isSub x 15 = true
              · have hltx : isLt x 15 = true := by simp [isLt, hx15, hsubx]
                simp only [sumW6, List.filter_cons, hltx, hsubx, Bool.not_true, Bool.false_eq_true, ite_true, ite_false, hm] at hr ⊢; omega
              · have hsubf : isSub x 15 = false := by cases h : isSub x 15 <;> simp_all
                have hltf : isLt x 15 = false := by simp [isLt, hsubf]
                simp only [sumW6, List.filter_cons, hltf, hsubf, Bool.not_false, Bool.false_eq_true, ite_true, ite_false, hm] at hr ⊢; omega
        have := hgen G hGnd
        have hw15 : w6 15 = 4 := rfl
        change sumW6 G ≤ (if 15 ∈ G then w6 15 else 0) + sumW6 GL + sumW6 GRI at this
        split at this <;> omega
      omega
    · -- Helper: transport G through any permutation q preserving 15 and 31 (fixing 4, 5)!
      have hG64 : ∀ x ∈ G, x < 64 := fun x hx => by have := (hGsub x hx).2; omega
      have hnorm_dp2 : 3 ∈ GL → 12 ∈ GL → sumW6 G ≤ 88 := fun h3L h12L => by
        have hGL44 := b4_dp2_3_12_le_44 GL (hGnd.filter _) hGL_b4 hGL_fb h3L h12L
        have hGI_b := hGI_avoid_bound 3 12 20 28 23 23 h3L h12L fB_dp2_1_20 fB_dp2_2_20 (by decide) (by decide) fA_dp2_1_28 fA_dp2_2_28
        by_cases h47 : 47 ∈ G
        · have := hGR_le.1 h47; have := hGI_b.1 h47; omega
        · have := hGR_le.2 h47
          by_cases h32 : 32 ∈ GI
          · have := h32_bound h32; omega
          · have := hGI_b.2 h47 h32; omega
      have hno_bad_pair : ∀ u v : Nat, u ∈ GL → v ∈ GL →
          (∀ z ∈ GI, ¬(isSub u z = true ∧ isSub v z = false)) ∨
          (∀ z ∈ GI, ¬(isSub v z = true ∧ isSub u z = false)) := fun u v hu hv =>
        cutB_avoid_pair_f G hGfb u v (List.mem_filter.mp hu).1 (List.mem_filter.mp hv).1 GI
          (fun z hz => (List.mem_filter.mp hz).1)
          (fun h => by have := (List.mem_filter.mp h).2; have h2 := (Bool.and_eq_true _ _ |>.mp (List.mem_filter.mp hu).2).2; simp [isComp, h2] at this)
          (fun h => by have := (List.mem_filter.mp h).2; have h2 := (Bool.and_eq_true _ _ |>.mp (List.mem_filter.mp hv).2).2; simp [isComp, h2] at this)
      -- Close normalized `1, 2 ∈ GL, 4 ∉ GL, 8 ∉ GL, no dp2` (ns = 2)
      have hnorm_2s : 1 ∈ GL → 2 ∈ GL → 4 ∉ GL → 8 ∉ GL →
          (¬(3 ∈ GL ∧ 12 ∈ GL) ∧ ¬(5 ∈ GL ∧ 10 ∈ GL) ∧ ¬(6 ∈ GL ∧ 9 ∈ GL)) → sumW6 G ≤ 88 :=
        fun h1 h2 hn4 hn8 hno_dp => by
        have hGL39 := b4_two_sing_le_39 GL (hGnd.filter _) hGL_b4 hGL_fb h1 h2 hn4 hn8 hno_dp
        have hpair := hno_bad_pair 1 2 h1 h2
        by_cases h47 : 47 ∈ G
        · have := hGR_le.1 h47
          rcases hpair with hno1 | hno2
          · have hIsub : ∀ z ∈ GI, z ∈ poolB15_f.filter (fun z => (z &&& 3) != 1) := fun z hz =>
              List.mem_filter.mpr ⟨hGI_subB h47 z hz, by
                have hb := hno1 z hz
                have hc : (List.range 64).all (fun m => if (m &&& 3) == 1 then isSub 1 m && !isSub 2 m else true) = true := by decide
                simp only [List.all_eq_true, List.mem_range] at hc
                cases he : (z &&& 3 == 1)
                · exact bne_iff_ne.mpr (beq_eq_false_iff_ne.mp he)
                · exfalso; exact hb (by simpa [he] using hc z (by have := (hGsub z (List.mem_filter.mp hz).1).2; omega))⟩
            by_cases hall : 55 ∈ GI ∧ 59 ∈ GI ∧ 62 ∈ GI
            · -- L ⊆ [1, 2, 3, 7, 11] => sumW6 GL ≤ 30, sumW6 GI ≤ 30 (by poolB avoiding (z&3)==1)!
              have hGL30 : sumW6 GL ≤ 30 := by
                have hsub30 : ∀ x ∈ GL, x ∈ [1, 2, 3, 7, 11] := fun x hx => by
                  have hxb := hGL_b4 x hx
                  have h1F := (List.mem_filter.mp h1).1
                  have h2F := (List.mem_filter.mp h2).1
                  have h55F := (List.mem_filter.mp hall.1).1
                  have h59F := (List.mem_filter.mp hall.2.1).1
                  have h62F := (List.mem_filter.mp hall.2.2).1
                  have hfb12 : ∀ y ∈ G, isLt 1 y = true → isLt 2 y = true := by
                    rcases hGfb 1 h1F 2 h2F with hl | hr
                    · exact hl
                    · exfalso; have := hr 62 h62F (by decide); simp [isLt, isSub] at this
                  have h2c2 : ∀ (u0 a0 b0 c0 : Nat), u0 ∈ G → a0 ∈ G → b0 ∈ G → c0 ∈ G →
                      isLt u0 b0 = true → isLt a0 c0 = true → isLt u0 c0 = false → isLt a0 b0 = false → False :=
                    fun u0 a0 b0 c0 hu0 ha0 hb0 hc0 h1' h2' h3' h4' => by
                      rcases hGfb u0 hu0 a0 ha0 with hl | hr
                      · have := hl b0 hb0 h1'; rw [h4'] at this; cases this
                      · have := hr c0 hc0 h2'; rw [h3'] at this; cases this
                  have hok : ∀ u ∈ ([4, 5, 6, 8, 9, 10, 12, 13, 14] : List Nat), u ∉ GL := fun u hu huL => by
                    have huF := (List.mem_filter.mp huL).1
                    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
                    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                    · exact h2c2 4 1 62 59 huF h1F h62F h59F (by decide) (by decide) (by decide) (by decide)
                    · have := hfb12 5 huF (by decide); simp [isLt, isSub] at this
                    · exact h2c2 6 1 62 59 huF h1F h62F h59F (by decide) (by decide) (by decide) (by decide)
                    · exact h2c2 8 1 62 55 huF h1F h62F h55F (by decide) (by decide) (by decide) (by decide)
                    · have := hfb12 9 huF (by decide); simp [isLt, isSub] at this
                    · exact h2c2 10 1 62 55 huF h1F h62F h55F (by decide) (by decide) (by decide) (by decide)
                    · exact h2c2 12 1 62 55 huF h1F h62F h55F (by decide) (by decide) (by decide) (by decide)
                    · have := hfb12 13 huF (by decide); simp [isLt, isSub] at this
                    · exact h2c2 14 1 62 55 huF h1F h62F h55F (by decide) (by decide) (by decide) (by decide)
                  simp only [List.mem_cons, List.not_mem_nil, or_false]
                  have : x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 ∨ x = 8 ∨ x = 9 ∨ x = 10 ∨ x = 11 ∨ x = 12 ∨ x = 13 ∨ x = 14 := by omega
                  rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
                    first | (simp; done) | exact absurd hx (hok _ (by simp))
                have := sumW6_sublist_le GL [1, 2, 3, 7, 11] (hGnd.filter _) hsub30
                have : sumW6 [1, 2, 3, 7, 11] = 30 := rfl; omega
              have hGI30 : sumW6 GI ≤ 30 := by
                have h30 : maxACW (poolB15_f.filter (fun z => (z &&& 3) != 1)) 11 0 ≤ 30 := by decide
                exact Nat.le_trans (maxACW_sound 11 _ GI (by decide) (hGnd.filter _) hIsub hGI_ac) h30
              omega
            · have hmiss : 55 ∉ GI ∨ 59 ∉ GI ∨ 62 ∉ GI := Classical.byContradiction fun h => by
                exact hall ⟨Classical.byContradiction fun h55 => h (Or.inl h55),
                            Classical.byContradiction fun h59 => h (Or.inr (Or.inl h59)),
                            Classical.byContradiction fun h62 => h (Or.inr (Or.inr h62))⟩
              have hGI24 : sumW6 GI ≤ 24 := by
                have hok := List.all_eq_true.mp fB_no1_erase_24
                rcases hmiss with h55 | h59 | h62
                · have hle := decide_eq_true_eq.mp (hok 55 (by simp))
                  exact Nat.le_trans (maxACW_sound 11 _ GI (by decide) (hGnd.filter _)
                    (fun z hz => (List.Nodup.mem_erase_iff (by decide)).mpr ⟨fun e => h55 (by rw [← e]; exact hz), hIsub z hz⟩) hGI_ac) hle
                · have hle := decide_eq_true_eq.mp (hok 59 (by simp))
                  exact Nat.le_trans (maxACW_sound 11 _ GI (by decide) (hGnd.filter _)
                    (fun z hz => (List.Nodup.mem_erase_iff (by decide)).mpr ⟨fun e => h59 (by rw [← e]; exact hz), hIsub z hz⟩) hGI_ac) hle
                · have hle := decide_eq_true_eq.mp (hok 62 (by simp))
                  exact Nat.le_trans (maxACW_sound 11 _ GI (by decide) (hGnd.filter _)
                    (fun z hz => (List.Nodup.mem_erase_iff (by decide)).mpr ⟨fun e => h62 (by rw [← e]; exact hz), hIsub z hz⟩) hGI_ac) hle
              omega
          · have hIsub : ∀ z ∈ GI, z ∈ poolB15_f.filter (fun z => (z &&& 3) != 2) := fun z hz =>
              List.mem_filter.mpr ⟨hGI_subB h47 z hz, by
                have hb := hno2 z hz
                have hc : (List.range 64).all (fun m => if (m &&& 3) == 2 then isSub 2 m && !isSub 1 m else true) = true := by decide
                simp only [List.all_eq_true, List.mem_range] at hc
                cases he : (z &&& 3 == 2)
                · exact bne_iff_ne.mpr (beq_eq_false_iff_ne.mp he)
                · exfalso; exact hb (by simpa [he] using hc z (by have := (hGsub z (List.mem_filter.mp hz).1).2; omega))⟩
            by_cases hall : 55 ∈ GI ∧ 59 ∈ GI ∧ 61 ∈ GI
            · have hGL30 : sumW6 GL ≤ 30 := by
                have hsub30 : ∀ x ∈ GL, x ∈ [1, 2, 3, 7, 11] := fun x hx => by
                  have hxb := hGL_b4 x hx
                  have h1F := (List.mem_filter.mp h1).1
                  have h2F := (List.mem_filter.mp h2).1
                  have h55F := (List.mem_filter.mp hall.1).1
                  have h59F := (List.mem_filter.mp hall.2.1).1
                  have h61F := (List.mem_filter.mp hall.2.2).1
                  have hfb21 : ∀ y ∈ G, isLt 2 y = true → isLt 1 y = true := by
                    rcases hGfb 1 h1F 2 h2F with hl | hr
                    · exfalso; have := hl 61 h61F (by decide); simp [isLt, isSub] at this
                    · exact hr
                  have h2c2 : ∀ (u0 a0 b0 c0 : Nat), u0 ∈ G → a0 ∈ G → b0 ∈ G → c0 ∈ G →
                      isLt u0 b0 = true → isLt a0 c0 = true → isLt u0 c0 = false → isLt a0 b0 = false → False :=
                    fun u0 a0 b0 c0 hu0 ha0 hb0 hc0 h1' h2' h3' h4' => by
                      rcases hGfb u0 hu0 a0 ha0 with hl | hr
                      · have := hl b0 hb0 h1'; rw [h4'] at this; cases this
                      · have := hr c0 hc0 h2'; rw [h3'] at this; cases this
                  have hok : ∀ u ∈ ([4, 5, 6, 8, 9, 10, 12, 13, 14] : List Nat), u ∉ GL := fun u hu huL => by
                    have huF := (List.mem_filter.mp huL).1
                    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
                    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
                    · exact h2c2 4 2 61 59 huF h2F h61F h59F (by decide) (by decide) (by decide) (by decide)
                    · exact h2c2 5 2 61 59 huF h2F h61F h59F (by decide) (by decide) (by decide) (by decide)
                    · have := hfb21 6 huF (by decide); simp [isLt, isSub] at this
                    · exact h2c2 8 2 61 55 huF h2F h61F h55F (by decide) (by decide) (by decide) (by decide)
                    · exact h2c2 9 2 61 55 huF h2F h61F h55F (by decide) (by decide) (by decide) (by decide)
                    · have := hfb21 10 huF (by decide); simp [isLt, isSub] at this
                    · exact h2c2 12 2 61 55 huF h2F h61F h55F (by decide) (by decide) (by decide) (by decide)
                    · exact h2c2 13 2 61 55 huF h2F h61F h55F (by decide) (by decide) (by decide) (by decide)
                    · have := hfb21 14 huF (by decide); simp [isLt, isSub] at this
                  simp only [List.mem_cons, List.not_mem_nil, or_false]
                  have : x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 ∨ x = 8 ∨ x = 9 ∨ x = 10 ∨ x = 11 ∨ x = 12 ∨ x = 13 ∨ x = 14 := by omega
                  rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
                    first | (simp; done) | exact absurd hx (hok _ (by simp))
                have := sumW6_sublist_le GL [1, 2, 3, 7, 11] (hGnd.filter _) hsub30
                have : sumW6 [1, 2, 3, 7, 11] = 30 := rfl; omega
              have hGI30 : sumW6 GI ≤ 30 := by
                have h30 : maxACW (poolB15_f.filter (fun z => (z &&& 3) != 2)) 11 0 ≤ 30 := by decide
                exact Nat.le_trans (maxACW_sound 11 _ GI (by decide) (hGnd.filter _) hIsub hGI_ac) h30
              omega
            · have hmiss : 55 ∉ GI ∨ 59 ∉ GI ∨ 61 ∉ GI := Classical.byContradiction fun h => by
                exact hall ⟨Classical.byContradiction fun h55 => h (Or.inl h55),
                            Classical.byContradiction fun h59 => h (Or.inr (Or.inl h59)),
                            Classical.byContradiction fun h61 => h (Or.inr (Or.inr h61))⟩
              have hGI24 : sumW6 GI ≤ 24 := by
                have hok := List.all_eq_true.mp fB_no2_erase_24
                rcases hmiss with h55 | h59 | h61
                · have hle := decide_eq_true_eq.mp (hok 55 (by simp))
                  exact Nat.le_trans (maxACW_sound 11 _ GI (by decide) (hGnd.filter _)
                    (fun z hz => (List.Nodup.mem_erase_iff (by decide)).mpr ⟨fun e => h55 (by rw [← e]; exact hz), hIsub z hz⟩) hGI_ac) hle
                · have hle := decide_eq_true_eq.mp (hok 59 (by simp))
                  exact Nat.le_trans (maxACW_sound 11 _ GI (by decide) (hGnd.filter _)
                    (fun z hz => (List.Nodup.mem_erase_iff (by decide)).mpr ⟨fun e => h59 (by rw [← e]; exact hz), hIsub z hz⟩) hGI_ac) hle
                · have hle := decide_eq_true_eq.mp (hok 61 (by simp))
                  exact Nat.le_trans (maxACW_sound 11 _ GI (by decide) (hGnd.filter _)
                    (fun z hz => (List.Nodup.mem_erase_iff (by decide)).mpr ⟨fun e => h61 (by rw [← e]; exact hz), hIsub z hz⟩) hGI_ac) hle
              omega
        · have := hGR_le.2 h47
          by_cases h32 : 32 ∈ GI
          · have := h32_bound h32; omega
          · rcases hpair with hno1 | hno2
            · have hIsub : ∀ z ∈ GI, z ∈ poolA15_f.filter (fun z => (z &&& 3) != 1) := fun z hz =>
                List.mem_filter.mpr ⟨hGI_in_poolA_of_n32 h32 z hz, by
                  have hb := hno1 z hz
                  have hc : (List.range 64).all (fun m => if (m &&& 3) == 1 then isSub 1 m && !isSub 2 m else true) = true := by decide
                  simp only [List.all_eq_true, List.mem_range] at hc
                  cases he : (z &&& 3 == 1)
                  · exact bne_iff_ne.mpr (beq_eq_false_iff_ne.mp he)
                  · exfalso; exact hb (by simpa [he] using hc z (by have := (hGsub z (List.mem_filter.mp hz).1).2; omega))⟩
              have := Nat.le_trans (maxACW_sound 21 _ GI (by decide) (hGnd.filter _) hIsub hGI_ac) fA_no1_30
              omega
            · have hIsub : ∀ z ∈ GI, z ∈ poolA15_f.filter (fun z => (z &&& 3) != 2) := fun z hz =>
                List.mem_filter.mpr ⟨hGI_in_poolA_of_n32 h32 z hz, by
                  have hb := hno2 z hz
                  have hc : (List.range 64).all (fun m => if (m &&& 3) == 2 then isSub 2 m && !isSub 1 m else true) = true := by decide
                  simp only [List.all_eq_true, List.mem_range] at hc
                  cases he : (z &&& 3 == 2)
                  · exact bne_iff_ne.mpr (beq_eq_false_iff_ne.mp he)
                  · exfalso; exact hb (by simpa [he] using hc z (by have := (hGsub z (List.mem_filter.mp hz).1).2; omega))⟩
              have := Nat.le_trans (maxACW_sound 21 _ GI (by decide) (hGnd.filter _) hIsub hGI_ac) fA_no2_30
              omega
      -- Helper: transport sumW6 G ≤ 88 via any perm p fixing 4, 5 (so preserves 15, 31, 47!)
      have htrans_b4 : ∀ (p : Nat → Nat), isPerm6 p → p 4 = 4 → p 5 = 5 →
          (let G' := G.map (permMask6 p)
           let GL' := G'.filter (fun x => isLt x 15)
           let GI' := G'.filter (fun z => !isComp z 15)
           sumW6 G' ≤ 88) →
          sumW6 G ≤ 88 := fun p hp _ _ h => by
        rw [← sumW6_map_permMask6 p hp G hG64]; exact h
      -- Even simpler: prove the `hnorm_3s_raw` and `hnorm_4s_raw` directly for ANY G' with 15/31/hGnm!
      have h31_G' : ∀ (p : Nat → Nat), isPerm6 p → permMask6 p 15 = 15 → permMask6 p 31 = 31 →
          let G' := G.map (permMask6 p)
          let GL' := G'.filter (fun x => isLt x 15)
          let GR' := G'.filter (fun y => isLt 15 y)
          let GI' := G'.filter (fun z => !isComp z 15)
          G'.Nodup ∧ (∀ x ∈ G', 1 ≤ x ∧ x ≤ 62) ∧ isFishburnProp G' ∧
          (∀ x ∈ G', (∃ y ∈ G', isLt x y = true) → isSub x 15 = true) ∧ 31 ∈ G' ∧
          (∀ x ∈ GL', 1 ≤ x ∧ x ≤ 14) ∧ isFishburnProp GL' ∧ isAntichainProp GI' ∧
          (∀ z ∈ GI', isComp z 31 = false) ∧ (∀ z ∈ GI', z = 32 ∨ z ∈ poolA15_f) ∧
          (47 ∈ G' → ∀ z ∈ GI', z ∈ poolB15_f) ∧
          (sumW6 G' ≤ 4 + sumW6 GL' + sumW6 GR' + sumW6 GI') ∧
          ((47 ∈ G' → sumW6 GR' ≤ 20) ∧ (47 ∉ G' → sumW6 GR' ≤ 10)) ∧
          (32 ∈ GI' → sumW6 GI' ≤ 10) := by
        intro p hp h15p h31p
        have hG'_nd : (G.map (permMask6 p)).Nodup :=
          map_nodup_of_inj hGnd (fun a ha b hb he => permMask6_inj p hp a b (hG64 a ha) (hG64 b hb) he)
        have hG'_sub : ∀ x ∈ G.map (permMask6 p), 1 ≤ x ∧ x ≤ 62 := fun x hx => by
          obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx; exact permMask6_mem_b6 p hp (hGsub u hu).1 (hGsub u hu).2
        have hG'_fb : isFishburnProp (G.map (permMask6 p)) := fun a ha b hb => by
          obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ha; obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hb
          rcases hGfb u hu v hv with hl | hr
          · left; intro w hw hlt; obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hw
            rw [permMask6_isLt p hp u t (hG64 u hu) (hG64 t ht)] at hlt
            rw [permMask6_isLt p hp v t (hG64 v hv) (hG64 t ht)]; exact hl t ht hlt
          · right; intro w hw hlt; obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hw
            rw [permMask6_isLt p hp v t (hG64 v hv) (hG64 t ht)] at hlt
            rw [permMask6_isLt p hp u t (hG64 u hu) (hG64 t ht)]; exact hr t ht hlt
        have hG'_nm : ∀ x ∈ G.map (permMask6 p), (∃ y ∈ G.map (permMask6 p), isLt x y = true) → isSub x 15 = true :=
          fun x hx ⟨w, hw, hlt⟩ => by
            obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx; obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hw
            rw [permMask6_isLt p hp u t (hG64 u hu) (hG64 t ht)] at hlt
            rw [← h15p, permMask6_isSub p hp u 15 (hG64 u hu) (by decide)]
            exact hGnm u hu ⟨t, ht, hlt⟩
        have h31' : 31 ∈ G.map (permMask6 p) := List.mem_map.mpr ⟨31, h31G, h31p⟩
        let G' := G.map (permMask6 p)
        let GL' := G'.filter (fun x => isLt x 15)
        let GR' := G'.filter (fun y => isLt 15 y)
        let GI' := G'.filter (fun z => !isComp z 15)
        let GRI' := G'.filter (fun z => !isSub z 15)
        have hGL'_b4 : ∀ x ∈ GL', 1 ≤ x ∧ x ≤ 14 := fun x hx => by
          have hx' := List.mem_filter.mp hx; have hxb := hG'_sub x hx'.1
          have hchk : (List.range 63).all (fun t => if t == 0 then true else if isLt t 15 then decide (1 ≤ t ∧ t ≤ 14) else true) = true := by decide
          simp only [List.all_eq_true, List.mem_range] at hchk
          simpa [show x ≠ 0 from by omega, hx'.2] using hchk x (by omega)
        have hGL'_fb : isFishburnProp GL' := fun a ha b hb => by
          rcases hG'_fb a (List.mem_filter.mp ha).1 b (List.mem_filter.mp hb).1 with hl | hr
          · left; intro y hy; exact hl y (List.mem_filter.mp hy).1
          · right; intro y hy; exact hr y (List.mem_filter.mp hy).1
        have hGRI'_ac : isAntichainProp GRI' := fun a ha b hb hne => by
          have ha' := List.mem_filter.mp ha; have hb' := List.mem_filter.mp hb
          have hna : isSub a 15 = false := by simpa using ha'.2
          have hnb : isSub b 15 = false := by simpa using hb'.2
          cases h1 : isSub a b <;> cases h2 : isSub b a
          · simp [isComp, h1, h2]
          · exfalso; have := hG'_nm b hb'.1 ⟨a, ha'.1, by simp [isLt, hne.symm, h2]⟩; rw [hnb] at this; cases this
          · exfalso; have := hG'_nm a ha'.1 ⟨b, hb'.1, by simp [isLt, hne, h1]⟩; rw [hna] at this; cases this
          · exact absurd (isSub_antisymm h1 h2) hne
        have hGI'_ac : isAntichainProp GI' := fun a ha b hb hne => by
          have ha' := List.mem_filter.mp ha; have hb' := List.mem_filter.mp hb
          have hna : isSub a 15 = false := by
            have : isComp a 15 = false := by simpa using ha'.2
            simp only [isComp, Bool.or_eq_false_iff] at this; exact this.1
          have hnb : isSub b 15 = false := by
            have : isComp b 15 = false := by simpa using hb'.2
            simp only [isComp, Bool.or_eq_false_iff] at this; exact this.1
          exact hGRI'_ac a (List.mem_filter.mpr ⟨ha'.1, by simp [hna]⟩) b (List.mem_filter.mpr ⟨hb'.1, by simp [hnb]⟩) hne
        have hGI'_inc31 : ∀ z ∈ GI', isComp z 31 = false := fun z hz => by
          have hz' := List.mem_filter.mp hz
          have hna : isSub z 15 = false := by
            have : isComp z 15 = false := by simpa using hz'.2
            simp only [isComp, Bool.or_eq_false_iff] at this; exact this.1
          have hne : z ≠ 31 := fun e => by subst e; simp [isComp, isSub] at hz'
          exact hGRI'_ac z (List.mem_filter.mpr ⟨hz'.1, by simp [hna]⟩) 31 (List.mem_filter.mpr ⟨h31', by decide⟩) hne
        have hGI'_subA : ∀ z ∈ GI', z = 32 ∨ z ∈ poolA15_f := fun z hz => by
          have hz' := List.mem_filter.mp hz; have hzb := hG'_sub z hz'.1
          have hc15 : isComp z 15 = false := by simpa using hz'.2
          have hc31 := hGI'_inc31 z hz
          have hchk : (List.range 63).all (fun t => if !isComp t 15 && !isComp t 31 then (t == 32) || poolA15_f.contains t else true) = true := by decide
          simp only [List.all_eq_true, List.mem_range] at hchk
          have := hchk z (by omega)
          simp only [hc15, hc31, Bool.not_false, Bool.true_and, ite_true, Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at this
          exact this
        have hGI'_subB : 47 ∈ G' → ∀ z ∈ GI', z ∈ poolB15_f := fun h47' z hz => by
          have hz' := List.mem_filter.mp hz; have hzb := hG'_sub z hz'.1
          have hc15 : isComp z 15 = false := by simpa using hz'.2
          have hc31 := hGI'_inc31 z hz
          have hna : isSub z 15 = false := by simp only [isComp, Bool.or_eq_false_iff] at hc15; exact hc15.1
          have hne47 : z ≠ 47 := fun e => by subst e; simp [isComp, isSub] at hc15
          have hc47 := hGRI'_ac z (List.mem_filter.mpr ⟨hz'.1, by simp [hna]⟩) 47 (List.mem_filter.mpr ⟨h47', by decide⟩) hne47
          have hchk : (List.range 63).all (fun t => if !isComp t 15 && !isComp t 31 && !isComp t 47 then poolB15_f.contains t else true) = true := by decide
          simp only [List.all_eq_true, List.mem_range] at hchk
          have := hchk z (by omega)
          simp only [hc15, hc31, hc47, Bool.not_false, Bool.true_and, ite_true, List.contains_iff_mem] at this
          exact this
        have hsp' : sumW6 G' ≤ 4 + sumW6 GL' + sumW6 GR' + sumW6 GI' := by
          have hgen : ∀ (xs : List Nat), xs.Nodup →
              sumW6 xs ≤ (if 15 ∈ xs then w6 15 else 0) + sumW6 (xs.filter (fun x => isLt x 15)) +
                sumW6 (xs.filter (fun y => isLt 15 y)) + sumW6 (xs.filter (fun z => !isComp z 15)) := by
            intro xs; induction xs with
            | nil => intro _; simp [sumW6]
            | cons x rest ih =>
              intro hnd'
              have hr := ih (List.nodup_cons.mp hnd').2; have hnot := (List.nodup_cons.mp hnd').1
              by_cases hx15 : x = 15
              · subst hx15
                simp only [sumW6, List.filter_cons, show isLt 15 15 = false from by decide,
                  show (!isComp 15 15) = false from by decide, Bool.false_eq_true, ite_false, List.mem_cons_self, ite_true] at hr ⊢
                simp only [hnot, ite_false, Nat.zero_add] at hr; omega
              · have hm : ((15 : Nat) ∈ x :: rest) ↔ ((15 : Nat) ∈ rest) := by simp [Ne.symm hx15]
                by_cases h1 : isLt x 15 = true
                · have h2 : isLt 15 x = false := by
                    cases h : isLt 15 x; rfl
                    exfalso; exact absurd (isSub_antisymm (Bool.and_eq_true _ _ |>.mp h1).2 (Bool.and_eq_true _ _ |>.mp h).2) hx15
                  have h3 : isComp x 15 = true := by simp [isComp, (Bool.and_eq_true _ _ |>.mp h1).2]
                  simp only [sumW6, List.filter_cons, h1, h2, h3, Bool.not_true, Bool.false_eq_true, ite_true, ite_false, hm] at hr ⊢; omega
                · have h1f : isLt x 15 = false := by cases h : isLt x 15 <;> simp_all
                  by_cases h2 : isLt 15 x = true
                  · have h3 : isComp x 15 = true := by simp [isComp, (Bool.and_eq_true _ _ |>.mp h2).2]
                    simp only [sumW6, List.filter_cons, h1f, h2, h3, Bool.not_true, Bool.false_eq_true, ite_true, ite_false, hm] at hr ⊢; omega
                  · have h2f : isLt 15 x = false := by cases h : isLt 15 x <;> simp_all
                    have h3 : isComp x 15 = false := by
                      cases hs1 : isSub x 15 <;> cases hs2 : isSub 15 x
                      · simp [isComp, hs1, hs2]
                      · exfalso; have hlt : isLt 15 x = true := by simp [isLt, Ne.symm hx15, hs2]
                        rw [h2f] at hlt; cases hlt
                      · exfalso; have hlt : isLt x 15 = true := by simp [isLt, hx15, hs1]
                        rw [h1f] at hlt; cases hlt
                      · exact absurd (isSub_antisymm hs1 hs2) hx15
                    simp only [sumW6, List.filter_cons, h1f, h2f, h3, Bool.not_false, Bool.false_eq_true, ite_true, ite_false, hm] at hr ⊢; omega
          have := hgen G' hG'_nd
          have hw15 : w6 15 = 4 := rfl
          change sumW6 G' ≤ (if 15 ∈ G' then w6 15 else 0) + sumW6 GL' + sumW6 GR' + sumW6 GI' at this
          split at this <;> omega
        have hGR'_le : (47 ∈ G' → sumW6 GR' ≤ 20) ∧ (47 ∉ G' → sumW6 GR' ≤ 10) := by
          have hGR'_sub : ∀ y ∈ GR', y ∈ [31, 47] := fun y hy => by
            have hy' := List.mem_filter.mp hy; have hyb := hG'_sub y hy'.1
            have hchk : (List.range 63).all (fun t => if isLt 15 t then t == 31 || t == 47 else true) = true := by decide
            simp only [List.all_eq_true, List.mem_range] at hchk
            simp only [List.mem_cons, List.not_mem_nil, or_false]; simpa [hy'.2] using hchk y (by omega)
          refine ⟨fun _ => by have := sumW6_sublist_le GR' [31, 47] (hG'_nd.filter _) hGR'_sub; have : sumW6 [31, 47] = 20 := rfl; omega,
            fun hn47 => by
              have := sumW6_sublist_le GR' [31] (hG'_nd.filter _) (fun y hy => by
                have hm := hGR'_sub y hy; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm ⊢
                rcases hm with rfl | rfl; rfl; exact absurd (List.mem_filter.mp hy).1 hn47)
              have : sumW6 [31] = 10 := rfl; omega⟩
        have h32' : 32 ∈ GI' → sumW6 GI' ≤ 10 := fun h32 => by
          have hsub32 : ∀ z ∈ GI', z ∈ [32] := fun z hz => by
            rcases hGI'_subA z hz with rfl | hm
            · simp
            · exfalso
              have hlt : isLt 32 z = true := List.all_eq_true.mp (by decide : poolA15_f.all (fun t => isLt 32 t) = true) z hm
              have := hGI'_ac z hz 32 h32 (fun e => by subst e; simp [isLt] at hlt)
              simp [isComp, (Bool.and_eq_true _ _ |>.mp hlt).2] at this
          have := sumW6_sublist_le GI' [32] (hG'_nd.filter _) hsub32
          have : sumW6 [32] = 10 := rfl; omega
        exact ⟨hG'_nd, hG'_sub, hG'_fb, hG'_nm, h31', hGL'_b4, hGL'_fb, hGI'_ac, hGI'_inc31, hGI'_subA, hGI'_subB, hsp', hGR'_le, h32'⟩
      -- Now close `cutB15_canon_le_88` via dp2 / ns ∈ {0,1,2,3,4} (zero sorry!)
      -- Helper: if `1 ≺ 2 ≺ 4` in `G'`, then `∀ z ∈ GI', z &&& 7 ∈ {0,1,3,7}`!
      have hchain3_close : ∀ (G' : List Nat),
          let GL' := G'.filter (fun x => isLt x 15); let GR' := G'.filter (fun y => isLt 15 y); let GI' := G'.filter (fun z => !isComp z 15)
          G'.Nodup → (∀ x ∈ G', 1 ≤ x ∧ x ≤ 62) → isFishburnProp G' → isAntichainProp GI' →
          (∀ z ∈ GI', z = 32 ∨ z ∈ poolA15_f) → (47 ∈ G' → ∀ z ∈ GI', z ∈ poolB15_f) →
          sumW6 G' ≤ 4 + sumW6 GL' + sumW6 GR' + sumW6 GI' →
          (47 ∈ G' → sumW6 GR' ≤ 20) ∧ (47 ∉ G' → sumW6 GR' ≤ 10) →
          (32 ∈ GI' → sumW6 GI' ≤ 10) →
          sumW6 GL' ≤ 44 →
          (∀ z ∈ GI', z &&& 7 = 0 ∨ z &&& 7 = 1 ∨ z &&& 7 = 3 ∨ z &&& 7 = 7) →
          sumW6 G' ≤ 88 := fun G' hnd' hsub' _ hac' hsubA' hsubB' hsp' hGR' h32' hGL44 hch => by
        let GL' := G'.filter (fun x => isLt x 15)
        let GR' := G'.filter (fun y => isLt 15 y)
        let GI' := G'.filter (fun z => !isComp z 15)
        by_cases h47 : 47 ∈ G'
        · have := hGR'.1 h47
          have hI : ∀ z ∈ GI', z ∈ poolB15_f.filter (fun z => (z &&& 7) == 0 || (z &&& 7) == 1 || (z &&& 7) == 3 || (z &&& 7) == 7) :=
            fun z hz => List.mem_filter.mpr ⟨hsubB' h47 z hz, by rcases hch z hz with h|h|h|h <;> simp [h]⟩
          have hGI_b := Nat.le_trans (maxACW_sound 15 _ GI' (List.length_filter_le _ _) (hnd'.filter _) hI hac') fB_chain3_20
          change sumW6 G' ≤ 4 + sumW6 GL' + sumW6 GR' + sumW6 GI' at hsp'
          change sumW6 GR' ≤ 20 at this; change sumW6 GL' ≤ 44 at hGL44; omega
        · have := hGR'.2 h47
          by_cases h32 : 32 ∈ GI'
          · have hGI_b := h32' h32
            change sumW6 G' ≤ 4 + sumW6 GL' + sumW6 GR' + sumW6 GI' at hsp'
            change sumW6 GR' ≤ 10 at this; change sumW6 GL' ≤ 44 at hGL44; change sumW6 GI' ≤ 10 at hGI_b; omega
          · have hI : ∀ z ∈ GI', z ∈ poolA15_f.filter (fun z => (z &&& 7) == 0 || (z &&& 7) == 1 || (z &&& 7) == 3 || (z &&& 7) == 7) :=
              fun z hz => List.mem_filter.mpr ⟨(hsubA' z hz).resolve_left (fun e => h32 (e ▸ hz)), by rcases hch z hz with h|h|h|h <;> simp [h]⟩
            have hGI_b := Nat.le_trans (maxACW_sound 29 _ GI' (List.length_filter_le _ _) (hnd'.filter _) hI hac') fA_chain3_20
            change sumW6 G' ≤ 4 + sumW6 GL' + sumW6 GR' + sumW6 GI' at hsp'
            change sumW6 GR' ≤ 10 at this; change sumW6 GL' ≤ 44 at hGL44; omega
      -- Helper: if `z &&& 15 ∈ {0,1,3,7,15}` and `sumW6 GL' ≤ 52`, then `sumW6 G' ≤ 88`!
      have hchain4_close : ∀ (G' : List Nat),
          let GL' := G'.filter (fun x => isLt x 15); let GR' := G'.filter (fun y => isLt 15 y); let GI' := G'.filter (fun z => !isComp z 15)
          G'.Nodup → (∀ x ∈ G', 1 ≤ x ∧ x ≤ 62) → isAntichainProp GI' →
          (∀ z ∈ GI', z = 32 ∨ z ∈ poolA15_f) → (47 ∈ G' → ∀ z ∈ GI', z ∈ poolB15_f) →
          sumW6 G' ≤ 4 + sumW6 GL' + sumW6 GR' + sumW6 GI' →
          (47 ∈ G' → sumW6 GR' ≤ 20) ∧ (47 ∉ G' → sumW6 GR' ≤ 10) →
          (32 ∈ GI' → sumW6 GI' ≤ 10) →
          sumW6 GL' ≤ 52 →
          (∀ z ∈ GI', z &&& 15 = 0 ∨ z &&& 15 = 1 ∨ z &&& 15 = 3 ∨ z &&& 15 = 7 ∨ z &&& 15 = 15) →
          sumW6 G' ≤ 88 := fun G' hnd' _ hac' hsubA' hsubB' hsp' hGR' h32' hGL52 hch => by
        let GL' := G'.filter (fun x => isLt x 15)
        let GR' := G'.filter (fun y => isLt 15 y)
        let GI' := G'.filter (fun z => !isComp z 15)
        by_cases h47 : 47 ∈ G'
        · have := hGR'.1 h47
          have hI : ∀ z ∈ GI', z ∈ poolB15_f.filter (fun z => (z &&& 15) == 0 || (z &&& 15) == 1 || (z &&& 15) == 3 || (z &&& 15) == 7 || (z &&& 15) == 15) :=
            fun z hz => List.mem_filter.mpr ⟨hsubB' h47 z hz, by rcases hch z hz with h|h|h|h|h <;> simp [h]⟩
          have hGI_b := Nat.le_trans (maxACW_sound 15 _ GI' (List.length_filter_le _ _) (hnd'.filter _) hI hac') fB_chain4_10
          change sumW6 G' ≤ 4 + sumW6 GL' + sumW6 GR' + sumW6 GI' at hsp'
          change sumW6 GR' ≤ 20 at this; change sumW6 GL' ≤ 52 at hGL52; omega
        · have := hGR'.2 h47
          by_cases h32 : 32 ∈ GI'
          · have hGI_b := h32' h32
            change sumW6 G' ≤ 4 + sumW6 GL' + sumW6 GR' + sumW6 GI' at hsp'
            change sumW6 GR' ≤ 10 at this; change sumW6 GL' ≤ 52 at hGL52; change sumW6 GI' ≤ 10 at hGI_b; omega
          · have hI : ∀ z ∈ GI', z ∈ poolA15_f.filter (fun z => (z &&& 15) == 0 || (z &&& 15) == 1 || (z &&& 15) == 3 || (z &&& 15) == 7 || (z &&& 15) == 15) :=
              fun z hz => List.mem_filter.mpr ⟨(hsubA' z hz).resolve_left (fun e => h32 (e ▸ hz)), by rcases hch z hz with h|h|h|h|h <;> simp [h]⟩
            have hGI_b := Nat.le_trans (maxACW_sound 29 _ GI' (List.length_filter_le _ _) (hnd'.filter _) hI hac') fA_chain4_10
            change sumW6 G' ≤ 4 + sumW6 GL' + sumW6 GR' + sumW6 GI' at hsp'
            change sumW6 GR' ≤ 10 at this; change sumW6 GL' ≤ 52 at hGL52; omega
      -- Dispatch on dp2 vs no_dp2!
      by_cases hdp : (3 ∈ GL ∧ 12 ∈ GL) ∨ (5 ∈ GL ∧ 10 ∈ GL) ∨ (6 ∈ GL ∧ 9 ∈ GL)
      · have hdp_close_q : ∀ (q : Nat → Nat), isPerm6 q → permMask6 q 15 = 15 → permMask6 q 31 = 31 →
            (3 ∈ (G.map (permMask6 q)).filter (fun x => isLt x 15)) →
            (12 ∈ (G.map (permMask6 q)).filter (fun x => isLt x 15)) →
            sumW6 G ≤ 88 := fun q hq h15q h31q h3' h12' => by
          have hP := h31_G' q hq h15q h31q
          let G' := G.map (permMask6 q)
          let GL' := G'.filter (fun x => isLt x 15)
          let GR' := G'.filter (fun y => isLt 15 y)
          let GI' := G'.filter (fun z => !isComp z 15)
          have hGL44 : sumW6 GL' ≤ 44 := b4_dp2_3_12_le_44 GL' (hP.1.filter _) hP.2.2.2.2.2.1 hP.2.2.2.2.2.2.1 h3' h12'
          have hpair := cutB_avoid_pair_f G' hP.2.2.1 3 12 (List.mem_filter.mp h3').1 (List.mem_filter.mp h12').1 GI'
            (fun z hz => (List.mem_filter.mp hz).1)
            (fun h => by have := (List.mem_filter.mp h).2; simp [isComp, isSub] at this)
            (fun h => by have := (List.mem_filter.mp h).2; simp [isComp, isSub] at this)
          have hsp' := hP.2.2.2.2.2.2.2.2.2.2.2.1
          change sumW6 G' ≤ 4 + sumW6 GL' + sumW6 GR' + sumW6 GI' at hsp'
          have hBlen1 : (poolB15_f.filter (fun z => !(isSub 3 z && !isSub 12 z))).length ≤ 15 := by decide
          have hBlen2 : (poolB15_f.filter (fun z => !(isSub 12 z && !isSub 3 z))).length ≤ 15 := by decide
          have hAlen1 : (poolA15_f.filter (fun z => !(isSub 3 z && !isSub 12 z))).length ≤ 23 := by decide
          have hAlen2 : (poolA15_f.filter (fun z => !(isSub 12 z && !isSub 3 z))).length ≤ 23 := by decide
          rw [← sumW6_map_permMask6 q hq G hG64]
          change sumW6 G' ≤ 88
          by_cases h47 : 47 ∈ G'
          · have hGR20 := hP.2.2.2.2.2.2.2.2.2.2.2.2.1.1 h47
            change sumW6 GR' ≤ 20 at hGR20
            rcases hpair with hn1 | hn2
            · have hGI20 : sumW6 GI' ≤ 20 := Nat.le_trans
                (maxACW_sound 15 (poolB15_f.filter (fun z => !(isSub 3 z && !isSub 12 z))) GI' hBlen1 (hP.1.filter _)
                  (fun z hz => List.mem_filter.mpr ⟨hP.2.2.2.2.2.2.2.2.2.2.1 h47 z hz, by have hb := hn1 z hz; cases h1 : isSub 3 z <;> cases h2 : isSub 12 z <;> first | rfl | exact absurd ⟨h1, h2⟩ hb⟩)
                  hP.2.2.2.2.2.2.2.1) fB_dp2_1_20
              omega
            · have hGI20 : sumW6 GI' ≤ 20 := Nat.le_trans
                (maxACW_sound 15 (poolB15_f.filter (fun z => !(isSub 12 z && !isSub 3 z))) GI' hBlen2 (hP.1.filter _)
                  (fun z hz => List.mem_filter.mpr ⟨hP.2.2.2.2.2.2.2.2.2.2.1 h47 z hz, by have hb := hn2 z hz; cases h1 : isSub 12 z <;> cases h2 : isSub 3 z <;> first | rfl | exact absurd ⟨h1, h2⟩ hb⟩)
                  hP.2.2.2.2.2.2.2.1) fB_dp2_2_20
              omega
          · have hGR10 := hP.2.2.2.2.2.2.2.2.2.2.2.2.1.2 h47
            change sumW6 GR' ≤ 10 at hGR10
            by_cases h32 : 32 ∈ GI'
            · have hGI10 := hP.2.2.2.2.2.2.2.2.2.2.2.2.2 h32; change sumW6 GI' ≤ 10 at hGI10; omega
            · rcases hpair with hn1 | hn2
              · have hGI28 : sumW6 GI' ≤ 28 := Nat.le_trans
                  (maxACW_sound 23 (poolA15_f.filter (fun z => !(isSub 3 z && !isSub 12 z))) GI' hAlen1 (hP.1.filter _)
                    (fun z hz => List.mem_filter.mpr ⟨(hP.2.2.2.2.2.2.2.2.2.1 z hz).resolve_left (fun e => h32 (e ▸ hz)), by have hb := hn1 z hz; cases h1 : isSub 3 z <;> cases h2 : isSub 12 z <;> first | rfl | exact absurd ⟨h1, h2⟩ hb⟩)
                    hP.2.2.2.2.2.2.2.1) fA_dp2_1_28
                omega
              · have hGI28 : sumW6 GI' ≤ 28 := Nat.le_trans
                  (maxACW_sound 23 (poolA15_f.filter (fun z => !(isSub 12 z && !isSub 3 z))) GI' hAlen2 (hP.1.filter _)
                    (fun z hz => List.mem_filter.mpr ⟨(hP.2.2.2.2.2.2.2.2.2.1 z hz).resolve_left (fun e => h32 (e ▸ hz)), by have hb := hn2 z hz; cases h1 : isSub 12 z <;> cases h2 : isSub 3 z <;> first | rfl | exact absurd ⟨h1, h2⟩ hb⟩)
                    hP.2.2.2.2.2.2.2.1) fA_dp2_2_28
                omega
        rcases hdp with ⟨h3L, h12L⟩ | ⟨h5L, h10L⟩ | ⟨h6L, h9L⟩
        · exact hnorm_dp2 h3L h12L
        · exact hdp_close_q (swapPerm6_f 1 2) (swapPerm6_f_isPerm6 1 2 (by decide) (by decide)) (by decide) (by decide)
            (List.mem_filter.mpr ⟨List.mem_map.mpr ⟨5, (List.mem_filter.mp h5L).1, by decide⟩, by decide⟩)
            (List.mem_filter.mpr ⟨List.mem_map.mpr ⟨10, (List.mem_filter.mp h10L).1, by decide⟩, by decide⟩)
        · exact hdp_close_q (swapPerm6_f 0 2) (swapPerm6_f_isPerm6 0 2 (by decide) (by decide)) (by decide) (by decide)
            (List.mem_filter.mpr ⟨List.mem_map.mpr ⟨6, (List.mem_filter.mp h6L).1, by decide⟩, by decide⟩)
            (List.mem_filter.mpr ⟨List.mem_map.mpr ⟨9, (List.mem_filter.mp h9L).1, by decide⟩, by decide⟩)
      · -- No dp2: split by singleton count!
        have hno_dp : ¬(3 ∈ GL ∧ 12 ∈ GL) ∧ ¬(5 ∈ GL ∧ 10 ∈ GL) ∧ ¬(6 ∈ GL ∧ 9 ∈ GL) :=
          ⟨fun h => hdp (Or.inl h), fun h => hdp (Or.inr (Or.inl h)), fun h => hdp (Or.inr (Or.inr h))⟩
        have hpt := b4_no_dp2_le_by_sing GL (hGnd.filter _) hGL_b4 hGL_fb hno_dp
        have hsp_GL := b4_sum_split GL hGL_b4
        -- Helper: build a permutation of {0,1,2,3} fixing {4,5} from 4 distinct indices in 0..3
        have hmkPerm4 : ∀ (a b c d : Nat), a < 4 → b < 4 → c < 4 → d < 4 →
            a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
            ∃ p : Nat → Nat, isPerm6 p ∧ permMask6 p 15 = 15 ∧ permMask6 p 31 = 31 ∧
              permMask6 p (1 <<< a) = 1 ∧ permMask6 p (1 <<< b) = 2 ∧
              permMask6 p (1 <<< c) = 4 ∧ permMask6 p (1 <<< d) = 8 := by
          intro a b c d ha hb hc hd hab hac had hbc hbd hcd
          let p : Nat → Nat := fun k => if k == a then 0 else if k == b then 1 else if k == c then 2 else if k == d then 3 else k
          have hchk : ∀ x, x < 6 → p x < 6 := fun x hx => by
            simp only [p, beq_iff_eq]
            by_cases h1 : x = a; simp [h1]
            simp only [h1, ↓reduceIte]
            by_cases h2 : x = b; simp [h2]
            simp only [h2, ↓reduceIte]
            by_cases h3 : x = c; simp [h3]
            simp only [h3, ↓reduceIte]
            by_cases h4 : x = d; simp [h4]
            simp only [h4, ↓reduceIte]; exact hx
          have hinj : ∀ x y, x < 6 → y < 6 → p x = p y → x = y := fun x y hx hy he => by
            have hpa : ∀ k, k < 6 → p k = 0 → k = a := fun k _ h => by
              simp only [p] at h
              by_cases hka : k = a; exact hka
              simp only [beq_iff_eq, hka, ↓reduceIte] at h
              by_cases hkb : k = b; simp [hkb] at h
              simp only [hkb, ↓reduceIte] at h
              by_cases hkc : k = c; simp [hkc] at h
              simp only [hkc, ↓reduceIte] at h
              by_cases hkd : k = d; simp [hkd] at h
              simp only [hkd, ↓reduceIte] at h; omega
            have hpb : ∀ k, k < 6 → p k = 1 → k = b := fun k _ h => by
              simp only [p] at h
              by_cases hka : k = a; simp [hka] at h
              simp only [beq_iff_eq, hka, ↓reduceIte] at h
              by_cases hkb : k = b; exact hkb
              simp only [hkb, ↓reduceIte] at h
              by_cases hkc : k = c; simp [hkc] at h
              simp only [hkc, ↓reduceIte] at h
              by_cases hkd : k = d; simp [hkd] at h
              simp only [hkd, ↓reduceIte] at h; omega
            have hpc : ∀ k, k < 6 → p k = 2 → k = c := fun k _ h => by
              simp only [p] at h
              by_cases hka : k = a; simp [hka] at h
              simp only [beq_iff_eq, hka, ↓reduceIte] at h
              by_cases hkb : k = b; simp [hkb] at h
              simp only [hkb, ↓reduceIte] at h
              by_cases hkc : k = c; exact hkc
              simp only [hkc, ↓reduceIte] at h
              by_cases hkd : k = d; simp [hkd] at h
              simp only [hkd, ↓reduceIte] at h; omega
            have hpd : ∀ k, k < 6 → p k = 3 → k = d := fun k _ h => by
              simp only [p] at h
              by_cases hka : k = a; simp [hka] at h
              simp only [beq_iff_eq, hka, ↓reduceIte] at h
              by_cases hkb : k = b; simp [hkb] at h
              simp only [hkb, ↓reduceIte] at h
              by_cases hkc : k = c; simp [hkc] at h
              simp only [hkc, ↓reduceIte] at h
              by_cases hkd : k = d; exact hkd
              simp only [hkd, ↓reduceIte] at h; omega
            have hfix : ∀ k, k < 6 → p k ≠ 0 → p k ≠ 1 → p k ≠ 2 → p k ≠ 3 → p k = k := fun k _ h0 h1 h2 h3 => by
              simp only [p, beq_iff_eq] at h0 h1 h2 h3 ⊢
              by_cases hka : k = a; simp [hka] at h0
              simp only [hka, ↓reduceIte] at h1 h2 h3 ⊢
              by_cases hkb : k = b; simp [hkb] at h1
              simp only [hkb, ↓reduceIte] at h2 h3 ⊢
              by_cases hkc : k = c; simp [hkc] at h2
              simp only [hkc, ↓reduceIte] at h3 ⊢
              by_cases hkd : k = d; simp [hkd] at h3
              simp only [hkd, ↓reduceIte]
            by_cases h0 : p x = 0
            · exact (hpa x hx h0).trans (hpa y hy (he ▸ h0)).symm
            · by_cases h1 : p x = 1
              · exact (hpb x hx h1).trans (hpb y hy (he ▸ h1)).symm
              · by_cases h2 : p x = 2
                · exact (hpc x hx h2).trans (hpc y hy (he ▸ h2)).symm
                · by_cases h3 : p x = 3
                  · exact (hpd x hx h3).trans (hpd y hy (he ▸ h3)).symm
                  · have hpx := hfix x hx h0 h1 h2 h3
                    have hpy := hfix y hy (he ▸ h0) (he ▸ h1) (he ▸ h2) (he ▸ h3)
                    omega
          have hp : isPerm6 p := ⟨hchk, hinj⟩
          have hp4 : p 4 = 4 := by
            simp only [p, beq_iff_eq]
            simp [show (4 : Nat) ≠ a from by omega, show (4 : Nat) ≠ b from by omega, show (4 : Nat) ≠ c from by omega, show (4 : Nat) ≠ d from by omega]
          have hp5 : p 5 = 5 := by
            simp only [p, beq_iff_eq]
            simp [show (5 : Nat) ≠ a from by omega, show (5 : Nat) ≠ b from by omega, show (5 : Nat) ≠ c from by omega, show (5 : Nat) ≠ d from by omega]
          have hbit : ∀ m k, k < 6 → (permMask6 p m).testBit (p k) = m.testBit k := fun m k hk =>
            permMask6_testBit_at p hp m k hk
          have h15 : permMask6 p 15 = 15 := by
            apply Nat.eq_of_testBit_eq; intro k
            by_cases hk : k < 4
            · obtain ⟨j, hj, hjp⟩ : ∃ j < 4, p j = k := by
                have hk' : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
                rcases hk' with rfl | rfl | rfl | rfl
                · exact ⟨a, ha, by simp [p]⟩
                · exact ⟨b, hb, by simp [p, Ne.symm hab]⟩
                · exact ⟨c, hc, by simp [p, Ne.symm hac, Ne.symm hbc]⟩
                · exact ⟨d, hd, by simp [p, Ne.symm had, Ne.symm hbd, Ne.symm hcd]⟩
              rw [← hjp, hbit 15 j (by omega)]
              have hc : (List.range 4).all (fun i => (15 : Nat).testBit i) = true := by decide
              simp only [List.all_eq_true, List.mem_range] at hc
              rw [hc j hj, hc (p j) (by rw [hjp]; exact hk)]
            · by_cases hk6 : k < 6
              · have hk45 : k = 4 ∨ k = 5 := by omega
                rcases hk45 with rfl | rfl
                · rw [← hp4, hbit 15 4 (by decide)]; simp [hp4]
                · rw [← hp5, hbit 15 5 (by decide)]; simp [hp5]
              · rw [permMask6_testBit_ge p hp 15 k (by omega)]
                exact (Nat.testBit_lt_two_pow (by have := Nat.pow_le_pow_right (n := 2) (by decide) (by omega : 6 ≤ k); omega)).symm
          have h31 : permMask6 p 31 = 31 := by
            apply Nat.eq_of_testBit_eq; intro k
            by_cases hk : k < 4
            · obtain ⟨j, hj, hjp⟩ : ∃ j < 4, p j = k := by
                have hk' : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
                rcases hk' with rfl | rfl | rfl | rfl
                · exact ⟨a, ha, by simp [p]⟩
                · exact ⟨b, hb, by simp [p, Ne.symm hab]⟩
                · exact ⟨c, hc, by simp [p, Ne.symm hac, Ne.symm hbc]⟩
                · exact ⟨d, hd, by simp [p, Ne.symm had, Ne.symm hbd, Ne.symm hcd]⟩
              rw [← hjp, hbit 31 j (by omega)]
              have hc : (List.range 4).all (fun i => (31 : Nat).testBit i) = true := by decide
              simp only [List.all_eq_true, List.mem_range] at hc
              rw [hc j hj, hc (p j) (by rw [hjp]; exact hk)]
            · by_cases hk6 : k < 6
              · have hk45 : k = 4 ∨ k = 5 := by omega
                rcases hk45 with rfl | rfl
                · rw [← hp4, hbit 31 4 (by decide)]; simp [hp4]
                · rw [← hp5, hbit 31 5 (by decide)]; simp [hp5]
              · rw [permMask6_testBit_ge p hp 31 k (by omega)]
                exact (Nat.testBit_lt_two_pow (by have := Nat.pow_le_pow_right (n := 2) (by decide) (by omega : 6 ≤ k); omega)).symm
          have hsingle : ∀ j, j < 4 → permMask6 p (1 <<< j) = 1 <<< p j := fun j hj => by
            apply Nat.eq_of_testBit_eq; intro k
            by_cases hk : k < 6
            · by_cases hkj : k = p j
              · subst hkj; rw [hbit (1 <<< j) j (by omega)]; simp [Nat.shiftLeft_eq]
              · have hex : ∃ i < 6, p i = k := by
                  have h45 : k = 4 ∨ k = 5 ∨ k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
                  rcases h45 with rfl|rfl|rfl|rfl|rfl|rfl
                  · exact ⟨4, by decide, hp4⟩
                  · exact ⟨5, by decide, hp5⟩
                  · exact ⟨a, by omega, by simp [p]⟩
                  · exact ⟨b, by omega, by simp [p, Ne.symm hab]⟩
                  · exact ⟨c, by omega, by simp [p, Ne.symm hac, Ne.symm hbc]⟩
                  · exact ⟨d, by omega, by simp [p, Ne.symm had, Ne.symm hbd, Ne.symm hcd]⟩
                obtain ⟨i, hi, hip⟩ := hex
                rw [← hip, hbit (1 <<< j) i hi]
                have hne : i ≠ j := fun e => hkj (by rw [← hip, e])
                have hne' : k ≠ p j := hkj
                rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.shiftLeft_eq, Nat.one_mul,
                    Nat.testBit_two_pow_of_ne (Ne.symm hne), Nat.testBit_two_pow_of_ne (by rw [hip]; exact Ne.symm hne')]
            · rw [permMask6_testBit_ge p hp _ k (by omega)]
              have hpj := hchk j (by omega)
              rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_of_ne (by omega)]
          refine ⟨p, hp, h15, h31, ?_, ?_, ?_, ?_⟩
          · rw [hsingle a ha]; simp [p]
          · rw [hsingle b hb]; simp [p, Ne.symm hab]
          · rw [hsingle c hc]; simp [p, Ne.symm hac, Ne.symm hbc]
          · rw [hsingle d hd]; simp [p, Ne.symm had, Ne.symm hbd, Ne.symm hcd]
        -- Helper: exact `1 ≼ 2` preorder helper on any Fishburn G'
        let ple (H : List Nat) (a b : Nat) : Prop := ∀ y ∈ H, isLt a y = true → isLt b y = true
        have hple_total : ∀ (H : List Nat), isFishburnProp H → ∀ a b, a ∈ H → b ∈ H → ple H a b ∨ ple H b a :=
          fun _ hfb a b ha hb => hfb a ha b hb
        -- Helper: if `4 ≺ 2 ≺ 1` in `H` and `z ∈ HI` avoids `{1,2,4}`, then `∀ z ∈ HI, z &&& 7 ∈ {0,1,3,7}`!
        have hch3_bits : ∀ (H : List Nat) (HI : List Nat),
            (∀ z ∈ HI, z ∈ H) → (∀ z ∈ HI, z < 64) → (∀ z ∈ HI, z ≠ 1 ∧ z ≠ 2 ∧ z ≠ 4) →
            ple H 4 2 → ple H 2 1 →
            ∀ z ∈ HI, z &&& 7 = 0 ∨ z &&& 7 = 1 ∨ z &&& 7 = 3 ∨ z &&& 7 = 7 := by
          intro H HI hIH h64 hne h42 h21 z hz
          have ⟨_, hne2, hne4⟩ := hne z hz
          have hbad2 : ¬(z &&& 7 = 2 ∨ z &&& 7 = 6) := fun hb => by
            have hz2 : isLt 2 z = true := by
              have hc : (List.range 64).all (fun m => if m != 2 && ((m &&& 7) == 2 || (m &&& 7) == 6) then isLt 2 m else true) = true := by decide
              simp only [List.all_eq_true, List.mem_range] at hc
              rcases hb with h | h <;> simpa [hne2, h] using hc z (h64 z hz)
            have h1f : isLt 1 z = false := by
              have hc : (List.range 64).all (fun m => if m != 2 && ((m &&& 7) == 2 || (m &&& 7) == 6) then !isLt 1 m else true) = true := by decide
              simp only [List.all_eq_true, List.mem_range] at hc
              rcases hb with h | h <;> simpa [hne2, h] using hc z (h64 z hz)
            have := h21 z (hIH z hz) hz2; rw [h1f] at this; cases this
          have hbad4 : ¬(z &&& 7 = 4 ∨ z &&& 7 = 5) := fun hb => by
            have hz4 : isLt 4 z = true := by
              have hc : (List.range 64).all (fun m => if m != 4 && ((m &&& 7) == 4 || (m &&& 7) == 5) then isLt 4 m else true) = true := by decide
              simp only [List.all_eq_true, List.mem_range] at hc
              rcases hb with h | h <;> simpa [hne4, h] using hc z (h64 z hz)
            have h2f : isLt 2 z = false := by
              have hc : (List.range 64).all (fun m => if m != 4 && ((m &&& 7) == 4 || (m &&& 7) == 5) then !isLt 2 m else true) = true := by decide
              simp only [List.all_eq_true, List.mem_range] at hc
              rcases hb with h | h <;> simpa [hne4, h] using hc z (h64 z hz)
            have := h42 z (hIH z hz) hz4; rw [h2f] at this; cases this
          have hlt8 : z &&& 7 < 8 := by have := Nat.and_le_right (n := z) (m := 7); omega
          omega
        -- Helper: if `8 ≺ 4 ≺ 2 ≺ 1` in `H` and `z ∈ HI` avoids `{2,4,8}`, then `z &&& 15 ∈ {0,1,3,7,15}`!
        have hch4_bits : ∀ (H : List Nat) (HI : List Nat),
            (∀ z ∈ HI, z ∈ H) → (∀ z ∈ HI, z < 64) → (∀ z ∈ HI, z ≠ 2 ∧ z ≠ 4 ∧ z ≠ 8) →
            ple H 8 4 → ple H 4 2 → ple H 2 1 →
            ∀ z ∈ HI, z &&& 15 = 0 ∨ z &&& 15 = 1 ∨ z &&& 15 = 3 ∨ z &&& 15 = 7 ∨ z &&& 15 = 15 := by
          intro H HI hIH h64 hne h84 h42 h21 z hz
          have ⟨hne2, hne4, hne8⟩ := hne z hz
          have hbad21 : ∀ t, t < 64 → t ≠ 2 → (t &&& 15) ∈ [2, 6, 10, 14] → t ∈ H → False := fun t ht ht2 hm htH => by
            have hc1 : (List.range 64).all (fun m => if m != 2 && [2, 6, 10, 14].contains (m &&& 15) then isLt 2 m && !isLt 1 m else true) = true := by decide
            simp only [List.all_eq_true, List.mem_range] at hc1
            have hres := hc1 t ht
            simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, ht2, not_false_eq_true, List.contains_iff_mem.mpr hm, and_self, ite_true, Bool.not_eq_true'] at hres
            have := h21 t htH hres.1; rw [hres.2] at this; cases this
          have hbad42 : ∀ t, t < 64 → t ≠ 4 → (t &&& 15) ∈ [4, 5, 12, 13] → t ∈ H → False := fun t ht ht4 hm htH => by
            have hc2 : (List.range 64).all (fun m => if m != 4 && [4, 5, 12, 13].contains (m &&& 15) then isLt 4 m && !isLt 2 m else true) = true := by decide
            simp only [List.all_eq_true, List.mem_range] at hc2
            have hres := hc2 t ht
            simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, ht4, not_false_eq_true, List.contains_iff_mem.mpr hm, and_self, ite_true, Bool.not_eq_true'] at hres
            have := h42 t htH hres.1; rw [hres.2] at this; cases this
          have hbad84 : ∀ t, t < 64 → t ≠ 8 → (t &&& 15) ∈ [8, 9, 11] → t ∈ H → False := fun t ht ht8 hm htH => by
            have hc3 : (List.range 64).all (fun m => if m != 8 && [8, 9, 11].contains (m &&& 15) then isLt 8 m && !isLt 4 m else true) = true := by decide
            simp only [List.all_eq_true, List.mem_range] at hc3
            have hres := hc3 t ht
            simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, ht8, not_false_eq_true, List.contains_iff_mem.mpr hm, and_self, ite_true, Bool.not_eq_true'] at hres
            have := h84 t htH hres.1; rw [hres.2] at this; cases this
          have hlt16 : z &&& 15 < 16 := by have := Nat.and_le_right (n := z) (m := 15); omega
          have hcases16 : z &&& 15 = 0 ∨ z &&& 15 = 1 ∨ z &&& 15 = 2 ∨ z &&& 15 = 3 ∨
                          z &&& 15 = 4 ∨ z &&& 15 = 5 ∨ z &&& 15 = 6 ∨ z &&& 15 = 7 ∨
                          z &&& 15 = 8 ∨ z &&& 15 = 9 ∨ z &&& 15 = 10 ∨ z &&& 15 = 11 ∨
                          z &&& 15 = 12 ∨ z &&& 15 = 13 ∨ z &&& 15 = 14 ∨ z &&& 15 = 15 := by omega
          rcases hcases16 with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
          · exact Or.inl h
          · exact Or.inr (Or.inl h)
          · exact absurd (hbad21 z (h64 z hz) hne2 (by simp [h]) (hIH z hz)) id
          · exact Or.inr (Or.inr (Or.inl h))
          · exact absurd (hbad42 z (h64 z hz) hne4 (by simp [h]) (hIH z hz)) id
          · exact absurd (hbad42 z (h64 z hz) hne4 (by simp [h]) (hIH z hz)) id
          · exact absurd (hbad21 z (h64 z hz) hne2 (by simp [h]) (hIH z hz)) id
          · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
          · exact absurd (hbad84 z (h64 z hz) hne8 (by simp [h]) (hIH z hz)) id
          · exact absurd (hbad84 z (h64 z hz) hne8 (by simp [h]) (hIH z hz)) id
          · exact absurd (hbad21 z (h64 z hz) hne2 (by simp [h]) (hIH z hz)) id
          · exact absurd (hbad84 z (h64 z hz) hne8 (by simp [h]) (hIH z hz)) id
          · exact absurd (hbad42 z (h64 z hz) hne4 (by simp [h]) (hIH z hz)) id
          · exact absurd (hbad42 z (h64 z hz) hne4 (by simp [h]) (hIH z hz)) id
          · exact absurd (hbad21 z (h64 z hz) hne2 (by simp [h]) (hIH z hz)) id
          · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
        -- Actual singleton count dispatch!
        let S := GL.filter (fun x => popCount6 x == 1)
        have hS_sub : ∀ x ∈ S, x = 1 ∨ x = 2 ∨ x = 4 ∨ x = 8 := fun x hx => by
          have hx' := List.mem_filter.mp hx; have hxb := hGL_b4 x hx'.1; have hpc := beq_iff_eq.mp hx'.2
          have hc : (List.range 15).all (fun t => if t == 0 then true else if popCount6 t == 1 then t == 1 || t == 2 || t == 4 || t == 8 else true) = true := by decide
          simp only [List.all_eq_true, List.mem_range] at hc
          have hres := hc x (by omega)
          simp only [show x ≠ 0 from by omega, hpc, ite_false, ite_true, Bool.or_eq_true, beq_iff_eq, or_assoc] at hres
          exact hres
        have hS_w : ∀ x ∈ S, w6 x = 10 := fun x hx => by
          rcases hS_sub x hx with rfl | rfl | rfl | rfl <;> rfl
        have hS_sum : sumW6 S = 10 * S.length := by
          have hgen : ∀ (xs : List Nat), (∀ x ∈ xs, w6 x = 10) → sumW6 xs = 10 * xs.length := by
            intro xs; induction xs with
            | nil => intro _; simp [sumW6]
            | cons x xs ih => intro h; simp [sumW6, h x List.mem_cons_self, ih (fun y hy => h y (List.mem_cons_of_mem x hy)), Nat.mul_add]; omega
          exact hgen S hS_w
        have hS_le4 : S.length ≤ 4 := by
          have := sumW6_sublist_le S [1, 2, 4, 8] (hGnd.filter _ |>.filter _) (fun x hx => by
            rcases hS_sub x hx with rfl | rfl | rfl | rfl <;> simp)
          have : sumW6 [1, 2, 4, 8] = 40 := rfl; omega
        have hcases_len : S.length = 0 ∨ S.length = 1 ∨ S.length = 2 ∨ S.length = 3 ∨ S.length = 4 := by omega
        -- Helper: map any pair (u, v) in G' (normalized 15,31) with fB<=30, fA<=36 and sumW6 GL' <= 34
        have h1s_pair_close : ∀ (G' : List Nat) (u v : Nat) (fA1 fA2 : Nat),
            let GL' := G'.filter (fun x => isLt x 15); let GR' := G'.filter (fun y => isLt 15 y); let GI' := G'.filter (fun z => !isComp z 15)
            G'.Nodup → isFishburnProp G' → isAntichainProp GI' →
            (∀ z ∈ GI', z = 32 ∨ z ∈ poolA15_f) → (47 ∈ G' → ∀ z ∈ GI', z ∈ poolB15_f) →
            sumW6 G' ≤ 4 + sumW6 GL' + sumW6 GR' + sumW6 GI' →
            (47 ∈ G' → sumW6 GR' ≤ 20) ∧ (47 ∉ G' → sumW6 GR' ≤ 10) →
            (32 ∈ GI' → sumW6 GI' ≤ 10) →
            sumW6 GL' ≤ 34 → u ∈ GL' → v ∈ GL' →
            maxACW (poolB15_f.filter (fun z => !(isSub u z && !isSub v z))) 15 0 ≤ 30 →
            maxACW (poolB15_f.filter (fun z => !(isSub v z && !isSub u z))) 15 0 ≤ 30 →
            (poolA15_f.filter (fun z => !(isSub u z && !isSub v z))).length ≤ fA1 →
            (poolA15_f.filter (fun z => !(isSub v z && !isSub u z))).length ≤ fA2 →
            maxACW (poolA15_f.filter (fun z => !(isSub u z && !isSub v z))) fA1 0 ≤ 36 →
            maxACW (poolA15_f.filter (fun z => !(isSub v z && !isSub u z))) fA2 0 ≤ 36 →
            sumW6 G' ≤ 88 := fun G' u v fA1 fA2 hnd' hfb' hac' hsubA' hsubB' hsp' hGR' h32' hGL34 hu hv hB1 hB2 hL1 hL2 hA1 hA2 => by
          let GL' := G'.filter (fun x => isLt x 15)
          let GR' := G'.filter (fun y => isLt 15 y)
          let GI' := G'.filter (fun z => !isComp z 15)
          have hpair := cutB_avoid_pair_f G' hfb' u v (List.mem_filter.mp hu).1 (List.mem_filter.mp hv).1 GI'
            (fun z hz => (List.mem_filter.mp hz).1)
            (fun h => by have := (List.mem_filter.mp h).2; have h2 := (Bool.and_eq_true _ _ |>.mp (List.mem_filter.mp hu).2).2; simp [isComp, h2] at this)
            (fun h => by have := (List.mem_filter.mp h).2; have h2 := (Bool.and_eq_true _ _ |>.mp (List.mem_filter.mp hv).2).2; simp [isComp, h2] at this)
          by_cases h47 : 47 ∈ G'
          · have := hGR'.1 h47
            rcases hpair with hn1 | hn2
            · have hGI_b := Nat.le_trans (maxACW_sound 15 _ GI' (List.length_filter_le _ _) (hnd'.filter _)
                (fun z hz => List.mem_filter.mpr ⟨hsubB' h47 z hz, by have hb := hn1 z hz; cases h1 : isSub u z <;> cases h2 : isSub v z <;> first | rfl | exact absurd ⟨h1, h2⟩ hb⟩) hac') hB1
              change sumW6 G' ≤ 4 + sumW6 GL' + sumW6 GR' + sumW6 GI' at hsp'; change sumW6 GR' ≤ 20 at this; change sumW6 GL' ≤ 34 at hGL34; omega
            · have hGI_b := Nat.le_trans (maxACW_sound 15 _ GI' (List.length_filter_le _ _) (hnd'.filter _)
                (fun z hz => List.mem_filter.mpr ⟨hsubB' h47 z hz, by have hb := hn2 z hz; cases h1 : isSub v z <;> cases h2 : isSub u z <;> first | rfl | exact absurd ⟨h1, h2⟩ hb⟩) hac') hB2
              change sumW6 G' ≤ 4 + sumW6 GL' + sumW6 GR' + sumW6 GI' at hsp'; change sumW6 GR' ≤ 20 at this; change sumW6 GL' ≤ 34 at hGL34; omega
          · have := hGR'.2 h47
            by_cases h32 : 32 ∈ GI'
            · have hGI_b := h32' h32
              change sumW6 G' ≤ 4 + sumW6 GL' + sumW6 GR' + sumW6 GI' at hsp'; change sumW6 GR' ≤ 10 at this; change sumW6 GL' ≤ 34 at hGL34; change sumW6 GI' ≤ 10 at hGI_b; omega
            · rcases hpair with hn1 | hn2
              · have hGI_b := Nat.le_trans (maxACW_sound fA1 _ GI' hL1 (hnd'.filter _)
                  (fun z hz => List.mem_filter.mpr ⟨(hsubA' z hz).resolve_left (fun e => h32 (e ▸ hz)), by have hb := hn1 z hz; cases h1 : isSub u z <;> cases h2 : isSub v z <;> first | rfl | exact absurd ⟨h1, h2⟩ hb⟩) hac') hA1
                change sumW6 G' ≤ 4 + sumW6 GL' + sumW6 GR' + sumW6 GI' at hsp'; change sumW6 GR' ≤ 10 at this; change sumW6 GL' ≤ 34 at hGL34; omega
              · have hGI_b := Nat.le_trans (maxACW_sound fA2 _ GI' hL2 (hnd'.filter _)
                  (fun z hz => List.mem_filter.mpr ⟨(hsubA' z hz).resolve_left (fun e => h32 (e ▸ hz)), by have hb := hn2 z hz; cases h1 : isSub v z <;> cases h2 : isSub u z <;> first | rfl | exact absurd ⟨h1, h2⟩ hb⟩) hac') hA2
                change sumW6 G' ≤ 4 + sumW6 GL' + sumW6 GR' + sumW6 GI' at hsp'; change sumW6 GR' ≤ 10 at this; change sumW6 GL' ≤ 34 at hGL34; omega
        -- Helper: exact `1 ≺ 2` on `S.length = 2` -> `hnorm_2s`
        have hclose_1s_norm : ∀ (G' : List Nat),
            let GL' := G'.filter (fun x => isLt x 15); let GR' := G'.filter (fun y => isLt 15 y); let GI' := G'.filter (fun z => !isComp z 15)
            G'.Nodup → (∀ x ∈ G', 1 ≤ x ∧ x ≤ 62) → isFishburnProp G' → isAntichainProp GI' →
            (∀ z ∈ GI', z = 32 ∨ z ∈ poolA15_f) → (47 ∈ G' → ∀ z ∈ GI', z ∈ poolB15_f) →
            sumW6 G' ≤ 4 + sumW6 GL' + sumW6 GR' + sumW6 GI' →
            (47 ∈ G' → sumW6 GR' ≤ 20) ∧ (47 ∉ G' → sumW6 GR' ≤ 10) →
            (32 ∈ GI' → sumW6 GI' ≤ 10) →
            1 ∈ GL' → 2 ∉ GL' → 4 ∉ GL' → 8 ∉ GL' →
            24 < sumW6 GL' → sumW6 GL' ≤ 34 →
            sumW6 G' ≤ 88 := fun G' hnd' hsub' hfb' hac' hsubA' hsubB' hsp' hGR' h32' h1L hn2 hn4 hn8 hgt24 hGL34 => by
          let GL' := G'.filter (fun x => isLt x 15)
          let GR' := G'.filter (fun y => isLt 15 y)
          let GI' := G'.filter (fun z => !isComp z 15)
          have hmem_pair : 6 ∈ GL' ∨ 10 ∈ GL' ∨ 12 ∈ GL' ∨ 14 ∈ GL' ∨ (3 ∈ GL' ∧ 5 ∈ GL') ∨ (3 ∈ GL' ∧ 9 ∈ GL') ∨ (5 ∈ GL' ∧ 9 ∈ GL') := by
            apply Classical.byContradiction; intro hno
            have hn6 : 6 ∉ GL' := fun h => hno (Or.inl h)
            have hn10 : 10 ∉ GL' := fun h => hno (Or.inr (Or.inl h))
            have hn12 : 12 ∉ GL' := fun h => hno (Or.inr (Or.inr (Or.inl h)))
            have hn14 : 14 ∉ GL' := fun h => hno (Or.inr (Or.inr (Or.inr (Or.inl h))))
            have hn35 : ¬(3 ∈ GL' ∧ 5 ∈ GL') := fun h => hno (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
            have hn39 : ¬(3 ∈ GL' ∧ 9 ∈ GL') := fun h => hno (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
            have hn59 : ¬(5 ∈ GL' ∧ 9 ∈ GL') := fun h => hno (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))
            have hGL'_b4 : ∀ x ∈ GL', 1 ≤ x ∧ x ≤ 14 := fun x hx => by
              have hx' := List.mem_filter.mp hx; have hxb := hsub' x hx'.1
              have hc : (List.range 63).all (fun t => if t == 0 then true else if isLt t 15 then decide (1 ≤ t ∧ t ≤ 14) else true) = true := by decide
              simp only [List.all_eq_true, List.mem_range] at hc
              simpa [show x ≠ 0 from by omega, hx'.2] using hc x (by omega)
            have hsub_base : ∀ x ∈ GL', x ∈ [1, 3, 5, 9, 7, 11, 13] := fun x hx => by
              have hb := hGL'_b4 x hx
              have : x ≠ 2 := fun e => hn2 (e ▸ hx); have : x ≠ 4 := fun e => hn4 (e ▸ hx)
              have : x ≠ 6 := fun e => hn6 (e ▸ hx); have : x ≠ 8 := fun e => hn8 (e ▸ hx)
              have : x ≠ 10 := fun e => hn10 (e ▸ hx); have : x ≠ 12 := fun e => hn12 (e ▸ hx)
              have : x ≠ 14 := fun e => hn14 (e ▸ hx)
              simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
            change 24 < sumW6 GL' at hgt24
            by_cases h3 : 3 ∈ GL'
            · have hn5 : 5 ∉ GL' := fun h => hn35 ⟨h3, h⟩
              have hn9 : 9 ∉ GL' := fun h => hn39 ⟨h3, h⟩
              have := sumW6_sublist_le GL' [1, 3, 7, 11, 13] (hnd'.filter _) (fun x hx => by
                have hm := hsub_base x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm ⊢
                rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | (simp; done) | exact absurd hx hn5 | exact absurd hx hn9)
              have : sumW6 [1, 3, 7, 11, 13] = 23 := rfl; omega
            · by_cases h5 : 5 ∈ GL'
              · have hn9 : 9 ∉ GL' := fun h => hn59 ⟨h5, h⟩
                have := sumW6_sublist_le GL' [1, 5, 7, 11, 13] (hnd'.filter _) (fun x hx => by
                  have hm := hsub_base x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm ⊢
                  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | (simp; done) | exact absurd hx h3 | exact absurd hx hn9)
                have : sumW6 [1, 5, 7, 11, 13] = 23 := rfl; omega
              · have := sumW6_sublist_le GL' [1, 9, 7, 11, 13] (hnd'.filter _) (fun x hx => by
                  have hm := hsub_base x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm ⊢
                  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | (simp; done) | exact absurd hx h3 | exact absurd hx h5)
                have : sumW6 [1, 9, 7, 11, 13] = 23 := rfl; omega
          rcases hmem_pair with h6 | h10 | h12 | h14 | ⟨h3, h5⟩ | ⟨h3, h9⟩ | ⟨h5, h9⟩
          · exact h1s_pair_close G' 1 6 17 25 hnd' hfb' hac' hsubA' hsubB' hsp' hGR' h32' hGL34 h1L h6
              (Nat.le_trans fB_1_6_1_20 (by decide)) fB_1_6_2_30 (by decide) (by decide) (Nat.le_trans fA_1_6_1_22 (by decide)) (Nat.le_trans fA_1_6_2_32 (by decide))
          · exact h1s_pair_close G' 1 10 17 25 hnd' hfb' hac' hsubA' hsubB' hsp' hGR' h32' hGL34 h1L h10
              (Nat.le_trans fB_1_10_1_20 (by decide)) fB_1_10_2_30 (by decide) (by decide) (Nat.le_trans fA_1_10_1_22 (by decide)) (Nat.le_trans fA_1_10_2_32 (by decide))
          · exact h1s_pair_close G' 1 12 17 25 hnd' hfb' hac' hsubA' hsubB' hsp' hGR' h32' hGL34 h1L h12
              (Nat.le_trans fB_1_12_1_20 (by decide)) fB_1_12_2_30 (by decide) (by decide) (Nat.le_trans fA_1_12_1_22 (by decide)) (Nat.le_trans fA_1_12_2_32 (by decide))
          · exact h1s_pair_close G' 1 14 15 27 hnd' hfb' hac' hsubA' hsubB' hsp' hGR' h32' hGL34 h1L h14
              (Nat.le_trans fB_1_14_1_12 (by decide)) fB_1_14_2_30 (by decide) (by decide) (Nat.le_trans fA_1_14_1_18 (by decide)) fA_1_14_2_36
          · exact h1s_pair_close G' 3 5 25 25 hnd' hfb' hac' hsubA' hsubB' hsp' hGR' h32' hGL34 h3 h5
              fB_3_5_1_30 fB_3_5_2_30 (by decide) (by decide) (Nat.le_trans fA_3_5_1_32 (by decide)) (Nat.le_trans fA_3_5_2_32 (by decide))
          · exact h1s_pair_close G' 3 9 25 25 hnd' hfb' hac' hsubA' hsubB' hsp' hGR' h32' hGL34 h3 h9
              fB_3_9_1_30 fB_3_9_2_30 (by decide) (by decide) (Nat.le_trans fA_3_9_1_32 (by decide)) (Nat.le_trans fA_3_9_2_32 (by decide))
          · exact h1s_pair_close G' 5 9 25 25 hnd' hfb' hac' hsubA' hsubB' hsp' hGR' h32' hGL34 h5 h9
              fB_5_9_1_30 fB_5_9_2_30 (by decide) (by decide) (Nat.le_trans fA_5_9_1_32 (by decide)) (Nat.le_trans fA_5_9_2_32 (by decide))
        -- Actual singleton count dispatch!
        let S := GL.filter (fun x => popCount6 x == 1)
        have hS_sub : ∀ x ∈ S, x = 1 ∨ x = 2 ∨ x = 4 ∨ x = 8 := fun x hx => by
          have hx' := List.mem_filter.mp hx; have hxb := hGL_b4 x hx'.1; have hpc := beq_iff_eq.mp hx'.2
          have hc : (List.range 15).all (fun t => if t == 0 then true else if popCount6 t == 1 then t == 1 || t == 2 || t == 4 || t == 8 else true) = true := by decide
          simp only [List.all_eq_true, List.mem_range] at hc
          have hres := hc x (by omega)
          simp only [show x ≠ 0 from by omega, hpc, ite_false, ite_true, Bool.or_eq_true, beq_iff_eq, or_assoc] at hres
          exact hres
        have hS_w : ∀ x ∈ S, w6 x = 10 := fun x hx => by
          rcases hS_sub x hx with rfl | rfl | rfl | rfl <;> rfl
        have hS_sum : sumW6 S = 10 * S.length := by
          have hgen : ∀ (xs : List Nat), (∀ x ∈ xs, w6 x = 10) → sumW6 xs = 10 * xs.length := by
            intro xs; induction xs with
            | nil => intro _; simp [sumW6]
            | cons x xs ih => intro h; simp [sumW6, h x List.mem_cons_self, ih (fun y hy => h y (List.mem_cons_of_mem x hy)), Nat.mul_add]; omega
          exact hgen S hS_w
        have hS_le4 : S.length ≤ 4 := by
          have := sumW6_sublist_le S [1, 2, 4, 8] (hGnd.filter _ |>.filter _) (fun x hx => by
            rcases hS_sub x hx with rfl | rfl | rfl | rfl <;> simp)
          have : sumW6 [1, 2, 4, 8] = 40 := rfl; omega
        have hcases_len : S.length = 0 ∨ S.length = 1 ∨ S.length = 2 ∨ S.length = 3 ∨ S.length = 4 := by omega
        rcases hcases_len with h0 | h1 | h2 | h3 | h4
        · -- ns = 0: sumW6 GL ≤ 0 + 12 + 12 = 24, contradicts hGL24!
          change sumW6 GL = sumW6 S + sumW6 (GL.filter (fun x => popCount6 x == 2)) + sumW6 (GL.filter (fun x => popCount6 x == 3)) at hsp_GL
          omega
        · -- ns = 1: map the single singleton to 1, apply hclose_1s_norm
          have hGL34 : sumW6 GL ≤ 34 := by
            change sumW6 GL = sumW6 S + sumW6 (GL.filter (fun x => popCount6 x == 2)) + sumW6 (GL.filter (fun x => popCount6 x == 3)) at hsp_GL
            omega
          have h1_dispatch : ∀ (a b c d : Nat), a < 4 → b < 4 → c < 4 → d < 4 →
              a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
              (1 <<< a) ∈ GL → (1 <<< b) ∉ GL → (1 <<< c) ∉ GL → (1 <<< d) ∉ GL → sumW6 G ≤ 88 :=
            fun a b c d ha hb hc hd hab hac had hbc hbd hcd haL hbN hcN hdN => by
            obtain ⟨p, hp, h15p, h31p, hpa, hpb, hpc, hpd⟩ := hmkPerm4 a b c d ha hb hc hd hab hac had hbc hbd hcd
            have hP := h31_G' p hp h15p h31p
            let G' := G.map (permMask6 p); let GL' := G'.filter (fun x => isLt x 15)
            have h1' : 1 ∈ GL' := List.mem_filter.mpr ⟨List.mem_map.mpr ⟨1 <<< a, (List.mem_filter.mp haL).1, hpa⟩, by decide⟩
            have hnot_pre : ∀ (k target : Nat), k < 4 → permMask6 p (1 <<< k) = target → (1 <<< k) ∉ GL → target ∉ GL' :=
              fun k target hk hpk hkn ht => by
                obtain ⟨u, hu, he⟩ := List.mem_map.mp (List.mem_filter.mp ht).1
                have huL : u ∈ GL := List.mem_filter.mpr ⟨hu, by
                  have hlt : isLt (permMask6 p u) (permMask6 p 15) = true := by rw [h15p, he]; exact (List.mem_filter.mp ht).2
                  rw [permMask6_isLt p hp u 15 (hG64 u hu) (by decide)] at hlt; exact hlt⟩
                have hbit64' : (1 <<< k) < 64 := by
                  have hk4 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
                  rcases hk4 with rfl|rfl|rfl|rfl <;> decide
                have : u = 1 <<< k := permMask6_inj p hp u (1 <<< k) (hG64 u hu) hbit64' (he.trans hpk.symm)
                exact hkn (this ▸ huL)
            have hn2' := hnot_pre b 2 hb hpb hbN
            have hn4' := hnot_pre c 4 hc hpc hcN
            have hn8' := hnot_pre d 8 hd hpd hdN
            have hGL'_eq : sumW6 GL' = sumW6 GL := by
              rw [← sumW6_map_permMask6 p hp GL (fun x hx => by have := (hGL_b4 x hx).2; omega)]
              have hfeq : GL' = GL.map (permMask6 p) := by
                simp only [GL', G', GL, List.filter_map]
                congr 1; apply List.filter_congr; intro x hx
                show isLt (permMask6 p x) 15 = isLt x 15
                rw [show isLt (permMask6 p x) 15 = isLt (permMask6 p x) (permMask6 p 15) from by rw [h15p]]
                rw [permMask6_isLt p hp x 15 (hG64 x hx) (by decide)]
              rw [hfeq]
            rw [← sumW6_map_permMask6 p hp G hG64]
            change sumW6 G' ≤ 88
            exact hclose_1s_norm G' hP.1 hP.2.1 hP.2.2.1 hP.2.2.2.2.2.2.2.1 hP.2.2.2.2.2.2.2.2.2.1 hP.2.2.2.2.2.2.2.2.2.2.1
              hP.2.2.2.2.2.2.2.2.2.2.2.1 hP.2.2.2.2.2.2.2.2.2.2.2.2.1 hP.2.2.2.2.2.2.2.2.2.2.2.2.2
              h1' hn2' hn4' hn8' (by change 24 < sumW6 GL'; omega) (by change sumW6 GL' ≤ 34; omega)
          by_cases hs1 : 1 ∈ GL
          · have hn2 : 2 ∉ GL := fun h2 => by
              have := sumW6_sublist_le [1, 2] S (by decide) (fun x hx => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl|rfl <;> exact List.mem_filter.mpr ⟨by assumption, rfl⟩)
              have : sumW6 [1, 2] = 20 := rfl; omega
            have hn4 : 4 ∉ GL := fun h4 => by
              have := sumW6_sublist_le [1, 4] S (by decide) (fun x hx => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl|rfl <;> exact List.mem_filter.mpr ⟨by assumption, rfl⟩)
              have : sumW6 [1, 4] = 20 := rfl; omega
            have hn8 : 8 ∉ GL := fun h8 => by
              have := sumW6_sublist_le [1, 8] S (by decide) (fun x hx => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl|rfl <;> exact List.mem_filter.mpr ⟨by assumption, rfl⟩)
              have : sumW6 [1, 8] = 20 := rfl; omega
            exact h1_dispatch 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs1 hn2 hn4 hn8
          · by_cases hs2 : 2 ∈ GL
            · have hn4 : 4 ∉ GL := fun h4 => by
                have := sumW6_sublist_le [2, 4] S (by decide) (fun x hx => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl|rfl <;> exact List.mem_filter.mpr ⟨by assumption, rfl⟩)
                have : sumW6 [2, 4] = 20 := rfl; omega
              have hn8 : 8 ∉ GL := fun h8 => by
                have := sumW6_sublist_le [2, 8] S (by decide) (fun x hx => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl|rfl <;> exact List.mem_filter.mpr ⟨by assumption, rfl⟩)
                have : sumW6 [2, 8] = 20 := rfl; omega
              exact h1_dispatch 1 0 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs2 hs1 hn4 hn8
            · by_cases hs4 : 4 ∈ GL
              · have hn8 : 8 ∉ GL := fun h8 => by
                  have := sumW6_sublist_le [4, 8] S (by decide) (fun x hx => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl|rfl <;> exact List.mem_filter.mpr ⟨by assumption, rfl⟩)
                  have : sumW6 [4, 8] = 20 := rfl; omega
                exact h1_dispatch 2 0 1 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs4 hs1 hs2 hn8
              · have hs8 : 8 ∈ GL := by
                  cases hS : S with
                  | nil => simp [hS] at h1
                  | cons x xs =>
                    have hxS : x ∈ S := by rw [hS]; exact List.mem_cons_self
                    rcases hS_sub x hxS with rfl|rfl|rfl|rfl
                    · exact absurd (List.mem_filter.mp hxS).1 hs1
                    · exact absurd (List.mem_filter.mp hxS).1 hs2
                    · exact absurd (List.mem_filter.mp hxS).1 hs4
                    · exact (List.mem_filter.mp hxS).1
                exact h1_dispatch 3 0 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs8 hs1 hs2 hs4
        · -- ns = 2: map the 2 singletons to (1, 2), apply normalized 2-singleton close
          have h2_close_G' : ∀ (G' : List Nat),
              let GL' := G'.filter (fun x => isLt x 15); let GR' := G'.filter (fun y => isLt 15 y); let GI' := G'.filter (fun z => !isComp z 15)
              G'.Nodup → (∀ x ∈ G', 1 ≤ x ∧ x ≤ 62) → isFishburnProp G' →
              (∀ x ∈ GL', 1 ≤ x ∧ x ≤ 14) → isFishburnProp GL' → isAntichainProp GI' →
              (∀ z ∈ GI', z = 32 ∨ z ∈ poolA15_f) → (47 ∈ G' → ∀ z ∈ GI', z ∈ poolB15_f) →
              sumW6 G' ≤ 4 + sumW6 GL' + sumW6 GR' + sumW6 GI' →
              (47 ∈ G' → sumW6 GR' ≤ 20) ∧ (47 ∉ G' → sumW6 GR' ≤ 10) →
              (32 ∈ GI' → sumW6 GI' ≤ 10) →
              1 ∈ GL' → 2 ∈ GL' → 4 ∉ GL' → 8 ∉ GL' →
              (¬(3 ∈ GL' ∧ 12 ∈ GL') ∧ ¬(5 ∈ GL' ∧ 10 ∈ GL') ∧ ¬(6 ∈ GL' ∧ 9 ∈ GL')) →
              sumW6 G' ≤ 88 := fun G' hnd' hsub' hfb' hGL'_b4 hGL'_fb hac' hsubA' hsubB' hsp' hGR' h32' h1L h2L hn4 hn8 hno_dp' => by
            let GL' := G'.filter (fun x => isLt x 15)
            let GR' := G'.filter (fun y => isLt 15 y)
            let GI' := G'.filter (fun z => !isComp z 15)
            have hGL39 := b4_two_sing_le_39 GL' (hnd'.filter _) hGL'_b4 hGL'_fb h1L h2L hn4 hn8 hno_dp'
            have hpair := cutB_avoid_pair_f G' hfb' 1 2 (List.mem_filter.mp h1L).1 (List.mem_filter.mp h2L).1 GI'
              (fun z hz => (List.mem_filter.mp hz).1)
              (fun h => by have := (List.mem_filter.mp h).2; simp [isComp, isSub] at this)
              (fun h => by have := (List.mem_filter.mp h).2; simp [isComp, isSub] at this)
            change sumW6 G' ≤ 4 + sumW6 GL' + sumW6 GR' + sumW6 GI' at hsp'
            change sumW6 GL' ≤ 39 at hGL39
            by_cases h47 : 47 ∈ G'
            · have hGR20 := hGR'.1 h47; change sumW6 GR' ≤ 20 at hGR20
              rcases hpair with hno1 | hno2
              · have hIsub : ∀ z ∈ GI', z ∈ poolB15_f.filter (fun z => (z &&& 3) != 1) := fun z hz =>
                  List.mem_filter.mpr ⟨hsubB' h47 z hz, by
                    have hb := hno1 z hz
                    have hc : (List.range 64).all (fun m => if (m &&& 3) == 1 then isSub 1 m && !isSub 2 m else true) = true := by decide
                    simp only [List.all_eq_true, List.mem_range] at hc
                    cases he : (z &&& 3 == 1)
                    · exact bne_iff_ne.mpr (beq_eq_false_iff_ne.mp he)
                    · exfalso; exact hb (by simpa [he] using hc z (by have := (hsub' z (List.mem_filter.mp hz).1).2; omega))⟩
                by_cases hall : 55 ∈ GI' ∧ 59 ∈ GI' ∧ 62 ∈ GI'
                · have hGL30 : sumW6 GL' ≤ 30 := by
                    have hsub30 : ∀ x ∈ GL', x ∈ [1, 2, 3, 7, 11] := fun x hx => by
                      have hxb := hGL'_b4 x hx
                      have h1F := (List.mem_filter.mp h1L).1; have h2F := (List.mem_filter.mp h2L).1
                      have h55F := (List.mem_filter.mp hall.1).1; have h59F := (List.mem_filter.mp hall.2.1).1; have h62F := (List.mem_filter.mp hall.2.2).1
                      have hfb12 : ∀ y ∈ G', isLt 1 y = true → isLt 2 y = true := by
                        rcases hfb' 1 h1F 2 h2F with hl | hr
                        · exact hl
                        · exfalso; have := hr 62 h62F (by decide); simp [isLt, isSub] at this
                      have h2c2 : ∀ (u0 a0 b0 c0 : Nat), u0 ∈ G' → a0 ∈ G' → b0 ∈ G' → c0 ∈ G' →
                          isLt u0 b0 = true → isLt a0 c0 = true → isLt u0 c0 = false → isLt a0 b0 = false → False :=
                        fun u0 a0 b0 c0 hu0 ha0 hb0 hc0 h1' h2' h3' h4' => by
                          rcases hfb' u0 hu0 a0 ha0 with hl | hr
                          · have := hl b0 hb0 h1'; rw [h4'] at this; cases this
                          · have := hr c0 hc0 h2'; rw [h3'] at this; cases this
                      have hok : ∀ u ∈ ([4, 5, 6, 8, 9, 10, 12, 13, 14] : List Nat), u ∉ GL' := fun u hu huL => by
                        have huF := (List.mem_filter.mp huL).1
                        simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
                        rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
                        · exact h2c2 4 1 62 59 huF h1F h62F h59F (by decide) (by decide) (by decide) (by decide)
                        · have := hfb12 5 huF (by decide); simp [isLt, isSub] at this
                        · exact h2c2 6 1 62 59 huF h1F h62F h59F (by decide) (by decide) (by decide) (by decide)
                        · exact h2c2 8 1 62 55 huF h1F h62F h55F (by decide) (by decide) (by decide) (by decide)
                        · have := hfb12 9 huF (by decide); simp [isLt, isSub] at this
                        · exact h2c2 10 1 62 55 huF h1F h62F h55F (by decide) (by decide) (by decide) (by decide)
                        · exact h2c2 12 1 62 55 huF h1F h62F h55F (by decide) (by decide) (by decide) (by decide)
                        · have := hfb12 13 huF (by decide); simp [isLt, isSub] at this
                        · exact h2c2 14 1 62 55 huF h1F h62F h55F (by decide) (by decide) (by decide) (by decide)
                      simp only [List.mem_cons, List.not_mem_nil, or_false]
                      have : x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 ∨ x = 8 ∨ x = 9 ∨ x = 10 ∨ x = 11 ∨ x = 12 ∨ x = 13 ∨ x = 14 := by omega
                      rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
                        first | (simp; done) | exact absurd hx (hok _ (by simp))
                    have := sumW6_sublist_le GL' [1, 2, 3, 7, 11] (hnd'.filter _) hsub30
                    have : sumW6 [1, 2, 3, 7, 11] = 30 := rfl; omega
                  have hGI30 : sumW6 GI' ≤ 30 := Nat.le_trans (maxACW_sound 11 _ GI' (by decide) (hnd'.filter _) hIsub hac') (by decide)
                  omega
                · have hmiss : 55 ∉ GI' ∨ 59 ∉ GI' ∨ 62 ∉ GI' := Classical.byContradiction fun h =>
                    hall ⟨Classical.byContradiction fun h55 => h (Or.inl h55),
                          Classical.byContradiction fun h59 => h (Or.inr (Or.inl h59)),
                          Classical.byContradiction fun h62 => h (Or.inr (Or.inr h62))⟩
                  have hGI24 : sumW6 GI' ≤ 24 := by
                    have hok := List.all_eq_true.mp fB_no1_erase_24
                    rcases hmiss with h55 | h59 | h62
                    · exact Nat.le_trans (maxACW_sound 11 _ GI' (by decide) (hnd'.filter _)
                        (fun z hz => (List.Nodup.mem_erase_iff (by decide)).mpr ⟨fun e => h55 (by rw [← e]; exact hz), hIsub z hz⟩) hac') (decide_eq_true_eq.mp (hok 55 (by simp)))
                    · exact Nat.le_trans (maxACW_sound 11 _ GI' (by decide) (hnd'.filter _)
                        (fun z hz => (List.Nodup.mem_erase_iff (by decide)).mpr ⟨fun e => h59 (by rw [← e]; exact hz), hIsub z hz⟩) hac') (decide_eq_true_eq.mp (hok 59 (by simp)))
                    · exact Nat.le_trans (maxACW_sound 11 _ GI' (by decide) (hnd'.filter _)
                        (fun z hz => (List.Nodup.mem_erase_iff (by decide)).mpr ⟨fun e => h62 (by rw [← e]; exact hz), hIsub z hz⟩) hac') (decide_eq_true_eq.mp (hok 62 (by simp)))
                  omega
              · have hIsub : ∀ z ∈ GI', z ∈ poolB15_f.filter (fun z => (z &&& 3) != 2) := fun z hz =>
                  List.mem_filter.mpr ⟨hsubB' h47 z hz, by
                    have hb := hno2 z hz
                    have hc : (List.range 64).all (fun m => if (m &&& 3) == 2 then isSub 2 m && !isSub 1 m else true) = true := by decide
                    simp only [List.all_eq_true, List.mem_range] at hc
                    cases he : (z &&& 3 == 2)
                    · exact bne_iff_ne.mpr (beq_eq_false_iff_ne.mp he)
                    · exfalso; exact hb (by simpa [he] using hc z (by have := (hsub' z (List.mem_filter.mp hz).1).2; omega))⟩
                by_cases hall : 55 ∈ GI' ∧ 59 ∈ GI' ∧ 61 ∈ GI'
                · have hGL30 : sumW6 GL' ≤ 30 := by
                    have hsub30 : ∀ x ∈ GL', x ∈ [1, 2, 3, 7, 11] := fun x hx => by
                      have hxb := hGL'_b4 x hx
                      have h1F := (List.mem_filter.mp h1L).1; have h2F := (List.mem_filter.mp h2L).1
                      have h55F := (List.mem_filter.mp hall.1).1; have h59F := (List.mem_filter.mp hall.2.1).1; have h61F := (List.mem_filter.mp hall.2.2).1
                      have hfb21 : ∀ y ∈ G', isLt 2 y = true → isLt 1 y = true := by
                        rcases hfb' 1 h1F 2 h2F with hl | hr
                        · exfalso; have := hl 61 h61F (by decide); simp [isLt, isSub] at this
                        · exact hr
                      have h2c2 : ∀ (u0 a0 b0 c0 : Nat), u0 ∈ G' → a0 ∈ G' → b0 ∈ G' → c0 ∈ G' →
                          isLt u0 b0 = true → isLt a0 c0 = true → isLt u0 c0 = false → isLt a0 b0 = false → False :=
                        fun u0 a0 b0 c0 hu0 ha0 hb0 hc0 h1' h2' h3' h4' => by
                          rcases hfb' u0 hu0 a0 ha0 with hl | hr
                          · have := hl b0 hb0 h1'; rw [h4'] at this; cases this
                          · have := hr c0 hc0 h2'; rw [h3'] at this; cases this
                      have hok : ∀ u ∈ ([4, 5, 6, 8, 9, 10, 12, 13, 14] : List Nat), u ∉ GL' := fun u hu huL => by
                        have huF := (List.mem_filter.mp huL).1
                        simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
                        rcases hu with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
                        · exact h2c2 4 2 61 59 huF h2F h61F h59F (by decide) (by decide) (by decide) (by decide)
                        · exact h2c2 5 2 61 59 huF h2F h61F h59F (by decide) (by decide) (by decide) (by decide)
                        · have := hfb21 6 huF (by decide); simp [isLt, isSub] at this
                        · exact h2c2 8 2 61 55 huF h2F h61F h55F (by decide) (by decide) (by decide) (by decide)
                        · exact h2c2 9 2 61 55 huF h2F h61F h55F (by decide) (by decide) (by decide) (by decide)
                        · have := hfb21 10 huF (by decide); simp [isLt, isSub] at this
                        · exact h2c2 12 2 61 55 huF h2F h61F h55F (by decide) (by decide) (by decide) (by decide)
                        · exact h2c2 13 2 61 55 huF h2F h61F h55F (by decide) (by decide) (by decide) (by decide)
                        · have := hfb21 14 huF (by decide); simp [isLt, isSub] at this
                      simp only [List.mem_cons, List.not_mem_nil, or_false]
                      have : x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 ∨ x = 8 ∨ x = 9 ∨ x = 10 ∨ x = 11 ∨ x = 12 ∨ x = 13 ∨ x = 14 := by omega
                      rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
                        first | (simp; done) | exact absurd hx (hok _ (by simp))
                    have := sumW6_sublist_le GL' [1, 2, 3, 7, 11] (hnd'.filter _) hsub30
                    have : sumW6 [1, 2, 3, 7, 11] = 30 := rfl; omega
                  have hGI30 : sumW6 GI' ≤ 30 := Nat.le_trans (maxACW_sound 11 _ GI' (by decide) (hnd'.filter _) hIsub hac') (by decide)
                  omega
                · have hmiss : 55 ∉ GI' ∨ 59 ∉ GI' ∨ 61 ∉ GI' := Classical.byContradiction fun h =>
                    hall ⟨Classical.byContradiction fun h55 => h (Or.inl h55),
                          Classical.byContradiction fun h59 => h (Or.inr (Or.inl h59)),
                          Classical.byContradiction fun h61 => h (Or.inr (Or.inr h61))⟩
                  have hGI24 : sumW6 GI' ≤ 24 := by
                    have hok := List.all_eq_true.mp fB_no2_erase_24
                    rcases hmiss with h55 | h59 | h61
                    · exact Nat.le_trans (maxACW_sound 11 _ GI' (by decide) (hnd'.filter _)
                        (fun z hz => (List.Nodup.mem_erase_iff (by decide)).mpr ⟨fun e => h55 (by rw [← e]; exact hz), hIsub z hz⟩) hac') (decide_eq_true_eq.mp (hok 55 (by simp)))
                    · exact Nat.le_trans (maxACW_sound 11 _ GI' (by decide) (hnd'.filter _)
                        (fun z hz => (List.Nodup.mem_erase_iff (by decide)).mpr ⟨fun e => h59 (by rw [← e]; exact hz), hIsub z hz⟩) hac') (decide_eq_true_eq.mp (hok 59 (by simp)))
                    · exact Nat.le_trans (maxACW_sound 11 _ GI' (by decide) (hnd'.filter _)
                        (fun z hz => (List.Nodup.mem_erase_iff (by decide)).mpr ⟨fun e => h61 (by rw [← e]; exact hz), hIsub z hz⟩) hac') (decide_eq_true_eq.mp (hok 61 (by simp)))
                  omega
            · have hGR10 := hGR'.2 h47; change sumW6 GR' ≤ 10 at hGR10
              by_cases h32 : 32 ∈ GI'
              · have hGI10 := h32' h32; change sumW6 GI' ≤ 10 at hGI10; omega
              · rcases hpair with hno1 | hno2
                · have hIsub : ∀ z ∈ GI', z ∈ poolA15_f.filter (fun z => (z &&& 3) != 1) := fun z hz =>
                    List.mem_filter.mpr ⟨(hsubA' z hz).resolve_left (fun e => h32 (e ▸ hz)), by
                      have hb := hno1 z hz
                      have hc : (List.range 64).all (fun m => if (m &&& 3) == 1 then isSub 1 m && !isSub 2 m else true) = true := by decide
                      simp only [List.all_eq_true, List.mem_range] at hc
                      cases he : (z &&& 3 == 1)
                      · exact bne_iff_ne.mpr (beq_eq_false_iff_ne.mp he)
                      · exfalso; exact hb (by simpa [he] using hc z (by have := (hsub' z (List.mem_filter.mp hz).1).2; omega))⟩
                  have := Nat.le_trans (maxACW_sound 21 _ GI' (by decide) (hnd'.filter _) hIsub hac') fA_no1_30; omega
                · have hIsub : ∀ z ∈ GI', z ∈ poolA15_f.filter (fun z => (z &&& 3) != 2) := fun z hz =>
                    List.mem_filter.mpr ⟨(hsubA' z hz).resolve_left (fun e => h32 (e ▸ hz)), by
                      have hb := hno2 z hz
                      have hc : (List.range 64).all (fun m => if (m &&& 3) == 2 then isSub 2 m && !isSub 1 m else true) = true := by decide
                      simp only [List.all_eq_true, List.mem_range] at hc
                      cases he : (z &&& 3 == 2)
                      · exact bne_iff_ne.mpr (beq_eq_false_iff_ne.mp he)
                      · exfalso; exact hb (by simpa [he] using hc z (by have := (hsub' z (List.mem_filter.mp hz).1).2; omega))⟩
                  have := Nat.le_trans (maxACW_sound 21 _ GI' (by decide) (hnd'.filter _) hIsub hac') fA_no2_30; omega
          have h2_dispatch : ∀ (a b c d : Nat), a < 4 → b < 4 → c < 4 → d < 4 →
              a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
              (1 <<< a) ∈ GL → (1 <<< b) ∈ GL → (1 <<< c) ∉ GL → (1 <<< d) ∉ GL → sumW6 G ≤ 88 :=
            fun a b c d ha hb hc hd hab hac had hbc hbd hcd haL hbL hcN hdN => by
            obtain ⟨p, hp, h15p, h31p, hpa, hpb, hpc, hpd⟩ := hmkPerm4 a b c d ha hb hc hd hab hac had hbc hbd hcd
            have hP := h31_G' p hp h15p h31p
            let G' := G.map (permMask6 p); let GL' := G'.filter (fun x => isLt x 15)
            have h1' : 1 ∈ GL' := List.mem_filter.mpr ⟨List.mem_map.mpr ⟨1 <<< a, (List.mem_filter.mp haL).1, hpa⟩, by decide⟩
            have h2' : 2 ∈ GL' := List.mem_filter.mpr ⟨List.mem_map.mpr ⟨1 <<< b, (List.mem_filter.mp hbL).1, hpb⟩, by decide⟩
            have hnot_pre : ∀ (k target : Nat), k < 4 → permMask6 p (1 <<< k) = target → (1 <<< k) ∉ GL → target ∉ GL' :=
              fun k target hk hpk hkn ht => by
                obtain ⟨u, hu, he⟩ := List.mem_map.mp (List.mem_filter.mp ht).1
                have huL : u ∈ GL := List.mem_filter.mpr ⟨hu, by
                  have hlt : isLt (permMask6 p u) (permMask6 p 15) = true := by rw [h15p, he]; exact (List.mem_filter.mp ht).2
                  rw [permMask6_isLt p hp u 15 (hG64 u hu) (by decide)] at hlt; exact hlt⟩
                have hbit64' : (1 <<< k) < 64 := by
                  have hk4 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
                  rcases hk4 with rfl|rfl|rfl|rfl <;> decide
                have : u = 1 <<< k := permMask6_inj p hp u (1 <<< k) (hG64 u hu) hbit64' (he.trans hpk.symm)
                exact hkn (this ▸ huL)
            have hn4' := hnot_pre c 4 hc hpc hcN
            have hn8' := hnot_pre d 8 hd hpd hdN
            have hno_dp' : ¬(3 ∈ GL' ∧ 12 ∈ GL') ∧ ¬(5 ∈ GL' ∧ 10 ∈ GL') ∧ ¬(6 ∈ GL' ∧ 9 ∈ GL') := by
              have hinv_dp : ∀ (x y : Nat), (x = 3 ∧ y = 12) ∨ (x = 5 ∧ y = 10) ∨ (x = 6 ∧ y = 9) →
                  x ∈ GL' → y ∈ GL' → False := fun x y hxy hx hy => by
                obtain ⟨u, hu, hue⟩ := List.mem_map.mp (List.mem_filter.mp hx).1
                obtain ⟨v, hv, hve⟩ := List.mem_map.mp (List.mem_filter.mp hy).1
                have huL : u ∈ GL := List.mem_filter.mpr ⟨hu, by
                  have hlt : isLt (permMask6 p u) (permMask6 p 15) = true := by rw [h15p, hue]; exact (List.mem_filter.mp hx).2
                  rw [permMask6_isLt p hp u 15 (hG64 u hu) (by decide)] at hlt; exact hlt⟩
                have hvL : v ∈ GL := List.mem_filter.mpr ⟨hv, by
                  have hlt : isLt (permMask6 p v) (permMask6 p 15) = true := by rw [h15p, hve]; exact (List.mem_filter.mp hy).2
                  rw [permMask6_isLt p hp v 15 (hG64 v hv) (by decide)] at hlt; exact hlt⟩
                have hu14 := hGL_b4 u huL; have hv14 := hGL_b4 v hvL
                -- Use permMask6_testBit_at & permMask6_testBit_ge to pull back OR=15 and AND=0!
                have hdp_bij : ∀ (u0 v0 : Nat), u0 ∈ ([1,2,3,4,5,6,7,8,9,10,11,12,13,14] : List Nat) →
                    v0 ∈ ([1,2,3,4,5,6,7,8,9,10,11,12,13,14] : List Nat) →
                    ((permMask6 p u0 = 3 ∧ permMask6 p v0 = 12) ∨ (permMask6 p u0 = 5 ∧ permMask6 p v0 = 10) ∨ (permMask6 p u0 = 6 ∧ permMask6 p v0 = 9)) →
                    ((u0 = 3 ∧ v0 = 12) ∨ (u0 = 12 ∧ v0 = 3) ∨ (u0 = 5 ∧ v0 = 10) ∨ (u0 = 10 ∧ v0 = 5) ∨ (u0 = 6 ∧ v0 = 9) ∨ (u0 = 9 ∧ v0 = 6)) := by
                  intro u0 v0 hu0 hv0 hpm
                  have hu14' : 1 ≤ u0 ∧ u0 ≤ 14 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hu0; omega
                  have hv14' : 1 ≤ v0 ∧ v0 ≤ 14 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv0; omega
                  have hpu_or : permMask6 p u0 ||| permMask6 p v0 = 15 := by rcases hpm with ⟨h1, h2⟩|⟨h1, h2⟩|⟨h1, h2⟩ <;> rw [h1, h2] <;> decide
                  have hpu_and : permMask6 p u0 &&& permMask6 p v0 = 0 := by rcases hpm with ⟨h1, h2⟩|⟨h1, h2⟩|⟨h1, h2⟩ <;> rw [h1, h2] <;> decide
                  have hu_or : u0 ||| v0 = 15 := by
                    apply Nat.eq_of_testBit_eq; intro k
                    by_cases hk : k < 6
                    · rw [Nat.testBit_or, ← permMask6_testBit_at p hp u0 k hk, ← permMask6_testBit_at p hp v0 k hk, ← Nat.testBit_or, hpu_or]
                      rw [show (15 : Nat).testBit (p k) = (permMask6 p 15).testBit (p k) from by rw [h15p]]
                      exact permMask6_testBit_at p hp 15 k hk
                    · have hlt : ∀ m, m < 16 → m.testBit k = false := fun m hm =>
                        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hm (by have := Nat.pow_le_pow_right (n := 2) (by decide) (by omega : 6 ≤ k); omega))
                      rw [Nat.testBit_or, hlt u0 (by omega), hlt v0 (by omega), hlt 15 (by decide)]; rfl
                  have hu_and : u0 &&& v0 = 0 := by
                    apply Nat.eq_of_testBit_eq; intro k
                    by_cases hk : k < 6
                    · rw [Nat.testBit_and, ← permMask6_testBit_at p hp u0 k hk, ← permMask6_testBit_at p hp v0 k hk, ← Nat.testBit_and, hpu_and]; simp
                    · have hlt : ∀ m, m < 16 → m.testBit k = false := fun m hm =>
                        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hm (by have := Nat.pow_le_pow_right (n := 2) (by decide) (by omega : 6 ≤ k); omega))
                      rw [Nat.testBit_and, hlt u0 (by omega), hlt v0 (by omega)]; simp
                  have hpc2 : popCount6 u0 = 2 := by
                    have hweq : w6 (permMask6 p u0) = w6 u0 := by
                      have := sumW6_map_permMask6 p hp [u0] (by simp; omega)
                      simpa [sumW6] using this
                    have hw6_val : w6 (permMask6 p u0) = 4 := by
                      rcases hpm with ⟨h1, _⟩|⟨h1, _⟩|⟨h1, _⟩ <;> rw [h1] <;> decide
                    have hc : (List.range 15).all (fun t => if t == 0 then true else if w6 t == 4 then popCount6 t == 2 else true) = true := by decide
                    simp only [List.all_eq_true, List.mem_range] at hc
                    have := hc u0 (by omega)
                    simpa [show u0 ≠ 0 from by omega, hweq.symm.trans hw6_val] using this
                  have hc : (List.range 15).all (fun a0 => (List.range 15).all (fun b0 =>
                    if (a0 ||| b0 == 15) && (a0 &&& b0 == 0) && popCount6 a0 == 2 then
                      (a0 == 3 && b0 == 12) || (a0 == 12 && b0 == 3) || (a0 == 5 && b0 == 10) || (a0 == 10 && b0 == 5) || (a0 == 6 && b0 == 9) || (a0 == 9 && b0 == 6)
                    else true)) = true := by decide
                  simp only [List.all_eq_true, List.mem_range] at hc
                  have := hc u0 (by omega) v0 (by omega)
                  simp only [hu_or, hu_and, hpc2, beq_self_eq_true, Bool.and_self, ite_true, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, or_assoc] at this
                  exact this
                have hmem14 : ∀ t, 1 ≤ t ∧ t ≤ 14 → t ∈ ([1,2,3,4,5,6,7,8,9,10,11,12,13,14] : List Nat) := fun t ht => by
                  simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
                have hback := hdp_bij u v (hmem14 u hu14) (hmem14 v hv14) (by
                  rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                  · exact Or.inl ⟨hue, hve⟩
                  · exact Or.inr (Or.inl ⟨hue, hve⟩)
                  · exact Or.inr (Or.inr ⟨hue, hve⟩))
                rcases hback with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact hno_dp.1 ⟨huL, hvL⟩
                · exact hno_dp.1 ⟨hvL, huL⟩
                · exact hno_dp.2.1 ⟨huL, hvL⟩
                · exact hno_dp.2.1 ⟨hvL, huL⟩
                · exact hno_dp.2.2 ⟨huL, hvL⟩
                · exact hno_dp.2.2 ⟨hvL, huL⟩
              exact ⟨fun ⟨h3, h12⟩ => hinv_dp 3 12 (Or.inl ⟨rfl, rfl⟩) h3 h12,
                     fun ⟨h5, h10⟩ => hinv_dp 5 10 (Or.inr (Or.inl ⟨rfl, rfl⟩)) h5 h10,
                     fun ⟨h6, h9⟩ => hinv_dp 6 9 (Or.inr (Or.inr ⟨rfl, rfl⟩)) h6 h9⟩
            rw [← sumW6_map_permMask6 p hp G hG64]
            exact h2_close_G' G' hP.1 hP.2.1 hP.2.2.1 hP.2.2.2.2.2.1 hP.2.2.2.2.2.2.1 hP.2.2.2.2.2.2.2.1
              hP.2.2.2.2.2.2.2.2.2.1 hP.2.2.2.2.2.2.2.2.2.2.1 hP.2.2.2.2.2.2.2.2.2.2.2.1
              hP.2.2.2.2.2.2.2.2.2.2.2.2.1 hP.2.2.2.2.2.2.2.2.2.2.2.2.2 h1' h2' hn4' hn8' hno_dp'
          by_cases hs1 : 1 ∈ GL
          · by_cases hs2 : 2 ∈ GL
            · have hn4 : 4 ∉ GL := fun h4 => by
                have := sumW6_sublist_le [1, 2, 4] S (by decide) (fun x hx => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl|rfl|rfl <;> exact List.mem_filter.mpr ⟨by assumption, rfl⟩)
                have : sumW6 [1, 2, 4] = 30 := rfl; omega
              have hn8 : 8 ∉ GL := fun h8 => by
                have := sumW6_sublist_le [1, 2, 8] S (by decide) (fun x hx => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl|rfl|rfl <;> exact List.mem_filter.mpr ⟨by assumption, rfl⟩)
                have : sumW6 [1, 2, 8] = 30 := rfl; omega
              exact h2_dispatch 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs1 hs2 hn4 hn8
            · by_cases hs4 : 4 ∈ GL
              · have hn8 : 8 ∉ GL := fun h8 => by
                  have := sumW6_sublist_le [1, 4, 8] S (by decide) (fun x hx => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl|rfl|rfl <;> exact List.mem_filter.mpr ⟨by assumption, rfl⟩)
                  have : sumW6 [1, 4, 8] = 30 := rfl; omega
                exact h2_dispatch 0 2 1 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs1 hs4 hs2 hn8
              · have hs8 : 8 ∈ GL := Classical.byContradiction fun hn8 => by
                  have := sumW6_sublist_le S [1] (hGnd.filter _ |>.filter _) (fun x hx => by
                    rcases hS_sub x hx with rfl|rfl|rfl|rfl
                    · simp
                    · exact absurd (List.mem_filter.mp hx).1 hs2
                    · exact absurd (List.mem_filter.mp hx).1 hs4
                    · exact absurd (List.mem_filter.mp hx).1 hn8)
                  have : sumW6 [1] = 10 := rfl; omega
                exact h2_dispatch 0 3 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs1 hs8 hs2 hs4
          · by_cases hs2 : 2 ∈ GL
            · by_cases hs4 : 4 ∈ GL
              · have hs8 : 8 ∉ GL := fun h8 => by
                  have := sumW6_sublist_le [2, 4, 8] S (by decide) (fun x hx => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl|rfl|rfl <;> exact List.mem_filter.mpr ⟨by assumption, rfl⟩)
                  have : sumW6 [2, 4, 8] = 30 := rfl; omega
                exact h2_dispatch 1 2 0 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs2 hs4 hs1 hs8
              · have hs8 : 8 ∈ GL := Classical.byContradiction fun hn8 => by
                  have := sumW6_sublist_le S [2] (hGnd.filter _ |>.filter _) (fun x hx => by
                    rcases hS_sub x hx with rfl|rfl|rfl|rfl
                    · exact absurd (List.mem_filter.mp hx).1 hs1
                    · simp
                    · exact absurd (List.mem_filter.mp hx).1 hs4
                    · exact absurd (List.mem_filter.mp hx).1 hn8)
                  have : sumW6 [2] = 10 := rfl; omega
                exact h2_dispatch 1 3 0 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs2 hs8 hs1 hs4
            · have hs4 : 4 ∈ GL := Classical.byContradiction fun hn4 => by
                have := sumW6_sublist_le S [8] (hGnd.filter _ |>.filter _) (fun x hx => by
                  rcases hS_sub x hx with rfl|rfl|rfl|rfl
                  · exact absurd (List.mem_filter.mp hx).1 hs1
                  · exact absurd (List.mem_filter.mp hx).1 hs2
                  · exact absurd (List.mem_filter.mp hx).1 hn4
                  · simp)
                have : sumW6 [8] = 10 := rfl; omega
              have hs8 : 8 ∈ GL := Classical.byContradiction fun hn8 => by
                have := sumW6_sublist_le S [4] (hGnd.filter _ |>.filter _) (fun x hx => by
                  rcases hS_sub x hx with rfl|rfl|rfl|rfl
                  · exact absurd (List.mem_filter.mp hx).1 hs1
                  · exact absurd (List.mem_filter.mp hx).1 hs2
                  · simp
                  · exact absurd (List.mem_filter.mp hx).1 hn8)
                have : sumW6 [4] = 10 := rfl; omega
              exact h2_dispatch 2 3 0 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs4 hs8 hs1 hs2
        · -- ns = 3: sort the 3 singletons by ple G, map to (1, 2, 4), apply hch3_bits + hchain3_close
          have h3_dispatch : ∀ (a b c d : Nat), a < 4 → b < 4 → c < 4 → d < 4 →
              a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
              (1 <<< a) ∈ GL → (1 <<< b) ∈ GL → (1 <<< c) ∈ GL → (1 <<< d) ∉ GL → sumW6 G ≤ 88 :=
            fun a b c d ha hb hc hd hab hac had hbc hbd hcd haL hbL hcL hdN => by
            have hbit64 : ∀ k, k < 4 → (1 <<< k) < 64 := fun k hk => by
              have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
              rcases this with rfl|rfl|rfl|rfl <;> decide
            have htot : ∀ i j : Nat, (1 <<< i) ∈ GL → (1 <<< j) ∈ GL → ple G (1 <<< i) (1 <<< j) ∨ ple G (1 <<< j) (1 <<< i) :=
              fun i j hi hj => hGfb (1 <<< i) (List.mem_filter.mp hi).1 (1 <<< j) (List.mem_filter.mp hj).1
            have hsort3 : ∃ x y z : Nat, x < 4 ∧ y < 4 ∧ z < 4 ∧
                x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ x ≠ d ∧ y ≠ d ∧ z ≠ d ∧
                (1 <<< x) ∈ GL ∧ (1 <<< y) ∈ GL ∧ (1 <<< z) ∈ GL ∧
                ple G (1 <<< x) (1 <<< y) ∧ ple G (1 <<< y) (1 <<< z) := by
              rcases htot a b haL hbL with h1 | h1
              · rcases htot b c hbL hcL with h2 | h2
                · exact ⟨a, b, c, ha, hb, hc, hab, hac, hbc, had, hbd, hcd, haL, hbL, hcL, h1, h2⟩
                · rcases htot a c haL hcL with h3 | h3
                  · exact ⟨a, c, b, ha, hc, hb, hac, hab, hbc.symm, had, hcd, hbd, haL, hcL, hbL, h3, h2⟩
                  · exact ⟨c, a, b, hc, ha, hb, hac.symm, hbc.symm, hab, hcd, had, hbd, hcL, haL, hbL, h3, h1⟩
              · rcases htot a c haL hcL with h2 | h2
                · exact ⟨b, a, c, hb, ha, hc, hab.symm, hbc, hac, hbd, had, hcd, hbL, haL, hcL, h1, h2⟩
                · rcases htot b c hbL hcL with h3 | h3
                  · exact ⟨b, c, a, hb, hc, ha, hbc, hab.symm, hac.symm, hbd, hcd, had, hbL, hcL, haL, h3, h2⟩
                  · exact ⟨c, b, a, hc, hb, ha, hbc.symm, hac.symm, hab.symm, hcd, hbd, had, hcL, hbL, haL, h3, h1⟩
            obtain ⟨x, y, z, hx, hy, hz, hxy, hxz, hyz, hxd, hyd, hzd, hxL, hyL, hzL, hpxy, hpyz⟩ := hsort3
            -- Map z -> 1, y -> 2, x -> 4 so `ple G' 4 2` and `ple G' 2 1`!
            obtain ⟨p, hp, h15p, h31p, hpz, hpy, hpx, hpd⟩ := hmkPerm4 z y x d hz hy hx hd hyz.symm hxz.symm hzd hxy.symm hyd hxd
            have hP := h31_G' p hp h15p h31p
            let G' := G.map (permMask6 p); let GL' := G'.filter (fun t => isLt t 15); let GI' := G'.filter (fun t => !isComp t 15)
            have h1' : 1 ∈ GL' := List.mem_filter.mpr ⟨List.mem_map.mpr ⟨1 <<< z, (List.mem_filter.mp hzL).1, hpz⟩, by decide⟩
            have h2' : 2 ∈ GL' := List.mem_filter.mpr ⟨List.mem_map.mpr ⟨1 <<< y, (List.mem_filter.mp hyL).1, hpy⟩, by decide⟩
            have h4' : 4 ∈ GL' := List.mem_filter.mpr ⟨List.mem_map.mpr ⟨1 <<< x, (List.mem_filter.mp hxL).1, hpx⟩, by decide⟩
            have hn8' : 8 ∉ GL' := fun h8 => by
              obtain ⟨u, hu, he⟩ := List.mem_map.mp (List.mem_filter.mp h8).1
              have huL : u ∈ GL := List.mem_filter.mpr ⟨hu, by
                have hlt : isLt (permMask6 p u) (permMask6 p 15) = true := by rw [h15p, he]; exact (List.mem_filter.mp h8).2
                rw [permMask6_isLt p hp u 15 (hG64 u hu) (by decide)] at hlt; exact hlt⟩
              have : u = 1 <<< d := permMask6_inj p hp u (1 <<< d) (hG64 u hu) (hbit64 d hd) (he.trans hpd.symm)
              exact hdN (this ▸ huL)
            have hple_lift : ∀ u v, u < 64 → v < 64 → ple G u v → ple G' (permMask6 p u) (permMask6 p v) := fun u v hu64 hv64 hpl w hw hlt => by
              obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hw
              rw [permMask6_isLt p hp u t hu64 (hG64 t ht)] at hlt
              rw [permMask6_isLt p hp v t hv64 (hG64 t ht)]
              exact hpl t ht hlt
            have h42' : ple G' 4 2 := by
              have h := hple_lift _ _ (hbit64 x hx) (hbit64 y hy) hpxy; rwa [hpx, hpy] at h
            have h21' : ple G' 2 1 := by
              have h := hple_lift _ _ (hbit64 y hy) (hbit64 z hz) hpyz; rwa [hpy, hpz] at h
            have hGL'44 : sumW6 GL' ≤ 44 := b4_three_sing_le_44 GL' (hP.1.filter _) hP.2.2.2.2.2.1 hP.2.2.2.2.2.2.1 h1' h2' h4' hn8'
            have hGI_ne : ∀ t ∈ GI', t ≠ 1 ∧ t ≠ 2 ∧ t ≠ 4 := fun t ht => by
              have hnc : isComp t 15 = false := by simpa using (List.mem_filter.mp ht).2
              refine ⟨fun e => by subst e; simp [isComp, isSub] at hnc,
                      fun e => by subst e; simp [isComp, isSub] at hnc,
                      fun e => by subst e; simp [isComp, isSub] at hnc⟩
            have hch := hch3_bits G' GI' (fun t ht => (List.mem_filter.mp ht).1) (fun t ht => by have := (hP.2.1 t (List.mem_filter.mp ht).1).2; omega) hGI_ne h42' h21'
            rw [← sumW6_map_permMask6 p hp G hG64]
            exact hchain3_close G' hP.1 hP.2.1 hP.2.2.1 hP.2.2.2.2.2.2.2.1 hP.2.2.2.2.2.2.2.2.2.1 hP.2.2.2.2.2.2.2.2.2.2.1
              hP.2.2.2.2.2.2.2.2.2.2.2.1 hP.2.2.2.2.2.2.2.2.2.2.2.2.1 hP.2.2.2.2.2.2.2.2.2.2.2.2.2 hGL'44 hch
          by_cases hs1 : 1 ∈ GL
          · by_cases hs2 : 2 ∈ GL
            · by_cases hs4 : 4 ∈ GL
              · have hn8 : 8 ∉ GL := fun h8 => by
                  have := sumW6_sublist_le [1, 2, 4, 8] S (by decide) (fun x hx => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl|rfl|rfl|rfl <;> exact List.mem_filter.mpr ⟨by assumption, rfl⟩)
                  have : sumW6 [1, 2, 4, 8] = 40 := rfl; omega
                exact h3_dispatch 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs1 hs2 hs4 hn8
              · have hs8 : 8 ∈ GL := Classical.byContradiction fun hn8 => by
                  have := sumW6_sublist_le S [1, 2] (hGnd.filter _ |>.filter _) (fun x hx => by
                    rcases hS_sub x hx with rfl|rfl|rfl|rfl
                    · simp
                    · simp
                    · exact absurd (List.mem_filter.mp hx).1 hs4
                    · exact absurd (List.mem_filter.mp hx).1 hn8)
                  have : sumW6 [1, 2] = 20 := rfl; omega
                exact h3_dispatch 0 1 3 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs1 hs2 hs8 hs4
            · have hs4 : 4 ∈ GL := Classical.byContradiction fun hn4 => by
                have := sumW6_sublist_le S [1, 8] (hGnd.filter _ |>.filter _) (fun x hx => by
                  rcases hS_sub x hx with rfl|rfl|rfl|rfl
                  · simp
                  · exact absurd (List.mem_filter.mp hx).1 hs2
                  · exact absurd (List.mem_filter.mp hx).1 hn4
                  · simp)
                have : sumW6 [1, 8] = 20 := rfl; omega
              have hs8 : 8 ∈ GL := Classical.byContradiction fun hn8 => by
                have := sumW6_sublist_le S [1, 4] (hGnd.filter _ |>.filter _) (fun x hx => by
                  rcases hS_sub x hx with rfl|rfl|rfl|rfl
                  · simp
                  · exact absurd (List.mem_filter.mp hx).1 hs2
                  · simp
                  · exact absurd (List.mem_filter.mp hx).1 hn8)
                have : sumW6 [1, 4] = 20 := rfl; omega
              exact h3_dispatch 0 2 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs1 hs4 hs8 hs2
          · have hs2 : 2 ∈ GL := Classical.byContradiction fun hn2 => by
              have := sumW6_sublist_le S [4, 8] (hGnd.filter _ |>.filter _) (fun x hx => by
                rcases hS_sub x hx with rfl|rfl|rfl|rfl
                · exact absurd (List.mem_filter.mp hx).1 hs1
                · exact absurd (List.mem_filter.mp hx).1 hn2
                · simp
                · simp)
              have : sumW6 [4, 8] = 20 := rfl; omega
            have hs4 : 4 ∈ GL := Classical.byContradiction fun hn4 => by
              have := sumW6_sublist_le S [2, 8] (hGnd.filter _ |>.filter _) (fun x hx => by
                rcases hS_sub x hx with rfl|rfl|rfl|rfl
                · exact absurd (List.mem_filter.mp hx).1 hs1
                · simp
                · exact absurd (List.mem_filter.mp hx).1 hn4
                · simp)
              have : sumW6 [2, 8] = 20 := rfl; omega
            have hs8 : 8 ∈ GL := Classical.byContradiction fun hn8 => by
              have := sumW6_sublist_le S [2, 4] (hGnd.filter _ |>.filter _) (fun x hx => by
                rcases hS_sub x hx with rfl|rfl|rfl|rfl
                · exact absurd (List.mem_filter.mp hx).1 hs1
                · simp
                · simp
                · exact absurd (List.mem_filter.mp hx).1 hn8)
              have : sumW6 [2, 4] = 20 := rfl; omega
            exact h3_dispatch 1 2 3 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs2 hs4 hs8 hs1
        · -- ns = 4: sort all 4 singletons [1,2,4,8] by ple G, map to (1,2,4,8), apply hch4_bits + hchain4_close
          have h1L : 1 ∈ GL := by
            apply Classical.byContradiction; intro hn
            have := sumW6_sublist_le S [2, 4, 8] (hGnd.filter _ |>.filter _) (fun x hx => by
              rcases hS_sub x hx with rfl | rfl | rfl | rfl
              · exact absurd (List.mem_filter.mp hx).1 hn
              · simp
              · simp
              · simp)
            have : sumW6 [2, 4, 8] = 30 := rfl; omega
          have h2L : 2 ∈ GL := by
            apply Classical.byContradiction; intro hn
            have := sumW6_sublist_le S [1, 4, 8] (hGnd.filter _ |>.filter _) (fun x hx => by
              rcases hS_sub x hx with rfl | rfl | rfl | rfl
              · simp
              · exact absurd (List.mem_filter.mp hx).1 hn
              · simp
              · simp)
            have : sumW6 [1, 4, 8] = 30 := rfl; omega
          have h4L : 4 ∈ GL := by
            apply Classical.byContradiction; intro hn
            have := sumW6_sublist_le S [1, 2, 8] (hGnd.filter _ |>.filter _) (fun x hx => by
              rcases hS_sub x hx with rfl | rfl | rfl | rfl
              · simp
              · simp
              · exact absurd (List.mem_filter.mp hx).1 hn
              · simp)
            have : sumW6 [1, 2, 8] = 30 := rfl; omega
          have h8L : 8 ∈ GL := by
            apply Classical.byContradiction; intro hn
            have := sumW6_sublist_le S [1, 2, 4] (hGnd.filter _ |>.filter _) (fun x hx => by
              rcases hS_sub x hx with rfl | rfl | rfl | rfl
              · simp
              · simp
              · simp
              · exact absurd (List.mem_filter.mp hx).1 hn)
            have : sumW6 [1, 2, 4] = 30 := rfl; omega
          -- Sort {0, 1, 2, 3} under `ple G (1<<<a) (1<<<b)` (total preorder -> always sorted!)
          have hsort4 : ∃ a b c d : Nat, a < 4 ∧ b < 4 ∧ c < 4 ∧ d < 4 ∧
              a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
              ple G (1 <<< a) (1 <<< b) ∧ ple G (1 <<< b) (1 <<< c) ∧ ple G (1 <<< c) (1 <<< d) := by
            have htot : ∀ i j : Nat, i < 4 → j < 4 → ple G (1 <<< i) (1 <<< j) ∨ ple G (1 <<< j) (1 <<< i) := fun i j hi hj => by
              have hmem : ∀ k, k < 4 → (1 <<< k) ∈ G := fun k hk => by
                have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
                rcases this with rfl|rfl|rfl|rfl
                · exact (List.mem_filter.mp h1L).1
                · exact (List.mem_filter.mp h2L).1
                · exact (List.mem_filter.mp h4L).1
                · exact (List.mem_filter.mp h8L).1
              exact hGfb (1 <<< i) (hmem i hi) (1 <<< j) (hmem j hj)
            have htr : ∀ x y z, ple G x y → ple G y z → ple G x z := fun _ _ _ h1 h2 w hw hlt => h2 w hw (h1 w hw hlt)
            -- Insertion sort of [0, 1, 2, 3]!
            rcases htot 0 1 (by decide) (by decide) with h01 | h10
            · rcases htot 1 2 (by decide) (by decide) with h12 | h21
              · rcases htot 2 3 (by decide) (by decide) with h23 | h32
                · exact ⟨0, 1, 2, 3, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, h01, h12, h23⟩
                · rcases htot 1 3 (by decide) (by decide) with h13 | h31
                  · exact ⟨0, 1, 3, 2, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, h01, h13, h32⟩
                  · rcases htot 0 3 (by decide) (by decide) with h03 | h30
                    · exact ⟨0, 3, 1, 2, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, h03, h31, h12⟩
                    · exact ⟨3, 0, 1, 2, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, h30, h01, h12⟩
              · rcases htot 0 2 (by decide) (by decide) with h02 | h20
                · rcases htot 1 3 (by decide) (by decide) with h13 | h31
                  · exact ⟨0, 2, 1, 3, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, h02, h21, h13⟩
                  · rcases htot 2 3 (by decide) (by decide) with h23 | h32
                    · exact ⟨0, 2, 3, 1, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, h02, h23, h31⟩
                    · rcases htot 0 3 (by decide) (by decide) with h03 | h30
                      · exact ⟨0, 3, 2, 1, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, h03, h32, h21⟩
                      · exact ⟨3, 0, 2, 1, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, h30, h02, h21⟩
                · rcases htot 1 3 (by decide) (by decide) with h13 | h31
                  · exact ⟨2, 0, 1, 3, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, h20, h01, h13⟩
                  · rcases htot 0 3 (by decide) (by decide) with h03 | h30
                    · exact ⟨2, 0, 3, 1, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, h20, h03, h31⟩
                    · rcases htot 2 3 (by decide) (by decide) with h23 | h32
                      · exact ⟨2, 3, 0, 1, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, h23, h30, h01⟩
                      · exact ⟨3, 2, 0, 1, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, h32, h20, h01⟩
            · rcases htot 0 2 (by decide) (by decide) with h02 | h20
              · rcases htot 2 3 (by decide) (by decide) with h23 | h32
                · exact ⟨1, 0, 2, 3, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, h10, h02, h23⟩
                · rcases htot 0 3 (by decide) (by decide) with h03 | h30
                  · exact ⟨1, 0, 3, 2, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, h10, h03, h32⟩
                  · rcases htot 1 3 (by decide) (by decide) with h13 | h31
                    · exact ⟨1, 3, 0, 2, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, h13, h30, h02⟩
                    · exact ⟨3, 1, 0, 2, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, h31, h10, h02⟩
              · rcases htot 1 2 (by decide) (by decide) with h12 | h21
                · rcases htot 0 3 (by decide) (by decide) with h03 | h30
                  · exact ⟨1, 2, 0, 3, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, h12, h20, h03⟩
                  · rcases htot 2 3 (by decide) (by decide) with h23 | h32
                    · exact ⟨1, 2, 3, 0, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, h12, h23, h30⟩
                    · rcases htot 1 3 (by decide) (by decide) with h13 | h31
                      · exact ⟨1, 3, 2, 0, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, h13, h32, h20⟩
                      · exact ⟨3, 1, 2, 0, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, h31, h12, h20⟩
                · rcases htot 0 3 (by decide) (by decide) with h03 | h30
                  · exact ⟨2, 1, 0, 3, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, h21, h10, h03⟩
                  · rcases htot 1 3 (by decide) (by decide) with h13 | h31
                    · exact ⟨2, 1, 3, 0, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, h21, h13, h30⟩
                    · rcases htot 2 3 (by decide) (by decide) with h23 | h32
                      · exact ⟨2, 3, 1, 0, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, h23, h31, h10⟩
                      · exact ⟨3, 2, 1, 0, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, h32, h21, h10⟩
          -- Map d -> 1, c -> 2, b -> 4, a -> 8 so `ple G' 8 4`, `ple G' 4 2`, `ple G' 2 1`!
          obtain ⟨a, b, c, d, ha, hb, hc, hd, hab, hac, had, hbc, hbd, hcd, hp1, hp2, hp3⟩ := hsort4
          obtain ⟨p, hp, h15p, h31p, hpd, hpc, hpb, hpa⟩ := hmkPerm4 d c b a hd hc hb ha hcd.symm hbd.symm had.symm hbc.symm hac.symm hab.symm
          have hP := h31_G' p hp h15p h31p
          let G' := G.map (permMask6 p); let GL' := G'.filter (fun x => isLt x 15); let GI' := G'.filter (fun z => !isComp z 15)
          have hple_lift : ∀ x y, x < 64 → y < 64 → ple G x y → ple G' (permMask6 p x) (permMask6 p y) := fun x y hx64 hy64 hpl w hw hlt => by
            obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hw
            rw [permMask6_isLt p hp x t hx64 (hG64 t ht)] at hlt
            rw [permMask6_isLt p hp y t hy64 (hG64 t ht)]
            exact hpl t ht hlt
          have hbit64 : ∀ k, k < 4 → (1 <<< k) < 64 := fun k hk => by
            have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
            rcases this with rfl|rfl|rfl|rfl <;> decide
          have h84' : ple G' 8 4 := by
            have h := hple_lift _ _ (hbit64 a ha) (hbit64 b hb) hp1; rwa [hpa, hpb] at h
          have h42' : ple G' 4 2 := by
            have h := hple_lift _ _ (hbit64 b hb) (hbit64 c hc) hp2; rwa [hpb, hpc] at h
          have h21' : ple G' 2 1 := by
            have h := hple_lift _ _ (hbit64 c hc) (hbit64 d hd) hp3; rwa [hpc, hpd] at h
          have hGL'52 : sumW6 GL' ≤ 52 := by
            have hmem4 : ∀ k, k < 4 → (1 <<< k) ∈ G := fun k hk => by
              have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
              rcases this with rfl|rfl|rfl|rfl
              · exact (List.mem_filter.mp h1L).1
              · exact (List.mem_filter.mp h2L).1
              · exact (List.mem_filter.mp h4L).1
              · exact (List.mem_filter.mp h8L).1
            have h1' : 1 ∈ GL' := List.mem_filter.mpr ⟨List.mem_map.mpr ⟨1 <<< d, hmem4 d hd, hpd⟩, by decide⟩
            have h2' : 2 ∈ GL' := List.mem_filter.mpr ⟨List.mem_map.mpr ⟨1 <<< c, hmem4 c hc, hpc⟩, by decide⟩
            have h4' : 4 ∈ GL' := List.mem_filter.mpr ⟨List.mem_map.mpr ⟨1 <<< b, hmem4 b hb, hpb⟩, by decide⟩
            have h8' : 8 ∈ GL' := List.mem_filter.mpr ⟨List.mem_map.mpr ⟨1 <<< a, hmem4 a ha, hpa⟩, by decide⟩
            exact b4_four_sing_le_52 GL' (hP.1.filter _) hP.2.2.2.2.2.1 hP.2.2.2.2.2.2.1 h1' h2' h4' h8'
          have hGI_ne4 : ∀ z ∈ GI', z ≠ 2 ∧ z ≠ 4 ∧ z ≠ 8 := fun z hz => by
            have hnc : isComp z 15 = false := by simpa using (List.mem_filter.mp hz).2
            refine ⟨fun e => by subst e; simp [isComp, isSub] at hnc,
                    fun e => by subst e; simp [isComp, isSub] at hnc,
                    fun e => by subst e; simp [isComp, isSub] at hnc⟩
          have hch := hch4_bits G' GI' (fun z hz => (List.mem_filter.mp hz).1) (fun z hz => by have := (hP.2.1 z (List.mem_filter.mp hz).1).2; omega) hGI_ne4 h84' h42' h21'
          rw [← sumW6_map_permMask6 p hp G hG64]
          exact hchain4_close G' hP.1 hP.2.1 hP.2.2.2.2.2.2.2.1 hP.2.2.2.2.2.2.2.2.2.1 hP.2.2.2.2.2.2.2.2.2.2.1 hP.2.2.2.2.2.2.2.2.2.2.2.1 hP.2.2.2.2.2.2.2.2.2.2.2.2.1 hP.2.2.2.2.2.2.2.2.2.2.2.2.2 hGL'52 hch
  by_cases h31 : 31 ∈ F
  · exact h31_case F hnd hsub hfb hnonmax_sub h31
  · obtain ⟨y, hyF, hygt⟩ := hB1_up
    have h47 : 47 ∈ F := by
      have hm := hR_sub y (List.mem_filter.mpr ⟨hyF, hygt⟩)
      rcases hm with rfl | rfl
      · exact absurd hyF h31
      · exact hyF
    let p := swapPerm6_f 4 5
    have hp := swapPerm6_f_isPerm6 4 5 (by decide) (by decide)
    rw [← sumW6_map_permMask6 p hp F hF64]
    exact h31_case (F.map (permMask6 p))
      (map_nodup_of_inj hnd (fun a ha b hb he => permMask6_inj p hp a b (hF64 a ha) (hF64 b hb) he))
      (fun z hz => by obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hz; exact permMask6_mem_b6 p hp (hsub u hu).1 (hsub u hu).2)
      (fun a ha b hb => by
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ha; obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hb
        rcases hfb u hu v hv with hl | hr
        · left; intro w hw hlt; obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hw
          rw [permMask6_isLt p hp u t (hF64 u hu) (hF64 t ht)] at hlt
          rw [permMask6_isLt p hp v t (hF64 v hv) (hF64 t ht)]; exact hl t ht hlt
        · right; intro w hw hlt; obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hw
          rw [permMask6_isLt p hp v t (hF64 v hv) (hF64 t ht)] at hlt
          rw [permMask6_isLt p hp u t (hF64 u hu) (hF64 t ht)]; exact hr t ht hlt)
      (fun x hx ⟨w, hw, hlt⟩ => by
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx; obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hw
        rw [permMask6_isLt p hp u t (hF64 u hu) (hF64 t ht)] at hlt
        have h15 : permMask6 p 15 = 15 := by decide
        rw [← h15, permMask6_isSub p hp u 15 (hF64 u hu) (by decide)]
        exact hnonmax_sub u hu ⟨t, ht, hlt⟩)
      (List.mem_map.mpr ⟨47, h47, by decide⟩)

-- ============================================================
-- UNCONDITIONAL cut-vertex theorem for ALL B1 ∈ B_6
-- ============================================================

theorem lambda6_cutB_le_88 (F : List Nat) (hnd : F.Nodup)
    (hsub : ∀ x ∈ F, 1 ≤ x ∧ x ≤ 62) (hfb : isFishburnProp F)
    (B1 : Nat) (hB1_b6 : 1 ≤ B1 ∧ B1 ≤ 62)
    (hB1_up : ∃ y ∈ F, isLt B1 y = true)
    (hnonmax_sub : ∀ x ∈ F, (∃ y ∈ F, isLt x y = true) → isSub x B1 = true) :
    sumW6 F ≤ 88 := by
  have hF64 : ∀ x ∈ F, x < 64 := fun x hx => by have := (hsub x hx).2; omega
  have hpc_le5 : popCount6 B1 ≤ 5 := by
    have hc : (List.range 63).all (fun t => if t == 0 then true else decide (1 ≤ popCount6 t ∧ popCount6 t ≤ 5)) = true := by decide
    simp only [List.all_eq_true, List.mem_range] at hc
    have : 1 ≤ popCount6 B1 ∧ popCount6 B1 ≤ 5 := by simpa [show B1 ≠ 0 from by omega] using hc B1 (by omega)
    omega
  have hpc_ge1 : 1 ≤ popCount6 B1 := by
    have hc : (List.range 63).all (fun t => if t == 0 then true else decide (1 ≤ popCount6 t ∧ popCount6 t ≤ 5)) = true := by decide
    simp only [List.all_eq_true, List.mem_range] at hc
    have : 1 ≤ popCount6 B1 ∧ popCount6 B1 ≤ 5 := by simpa [show B1 ≠ 0 from by omega] using hc B1 (by omega)
    omega
  -- Map B1 -> 2^k - 1 using canonPerm B1 B1 (wait: use canonPerm 1 B1? No, find a perm mapping B1 to 2^k - 1!)
  have hmap_exists : ∃ p : Nat → Nat, isPerm6 p ∧ permMask6 p B1 = 2 ^ popCount6 B1 - 1 := by
    obtain ⟨y, hyF, hlt⟩ := hB1_up
    have hy62 := (hsub y hyF).2
    have hB1_lt_y : B1 < 63 := by omega
    by_cases h5 : popCount6 B1 = 5
    · exfalso
      have hc : (List.range 63).all (fun b => (List.range 63).all (fun y =>
        if popCount6 b == 5 then !isLt b y else true)) = true := by decide
      simp only [List.all_eq_true, List.mem_range] at hc
      have := hc B1 (by omega) y (by omega)
      simp [h5, hlt] at this
    · -- Since popCount6 B1 ≤ 4, pick any A0 with A0 < B1 (if |B1|>=2) or map B1 directly via canonPerm B1 y!
      obtain ⟨hp, hmapB, _⟩ := canonPerm_isPerm6_and_maps B1 y hB1_b6.1 hB1_b6.2 (hsub y hyF).1 hy62 hlt
      exact ⟨canonPerm B1 y, hp, hmapB⟩
  obtain ⟨p, hp, hmapB⟩ := hmap_exists
  let G := F.map (permMask6 p)
  let Bk := 2 ^ popCount6 B1 - 1
  have hGnd : G.Nodup := map_nodup_of_inj hnd (fun a ha b hb he => permMask6_inj p hp a b (hF64 a ha) (hF64 b hb) he)
  have hGsub : ∀ x ∈ G, 1 ≤ x ∧ x ≤ 62 := fun x hx => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx; exact permMask6_mem_b6 p hp (hsub u hu).1 (hsub u hu).2
  have hGfb : isFishburnProp G := fun a ha b hb => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ha; obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hb
    rcases hfb u hu v hv with hl | hr
    · left; intro w hw hlt; obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hw
      rw [permMask6_isLt p hp u t (hF64 u hu) (hF64 t ht)] at hlt
      rw [permMask6_isLt p hp v t (hF64 v hv) (hF64 t ht)]; exact hl t ht hlt
    · right; intro w hw hlt; obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hw
      rw [permMask6_isLt p hp v t (hF64 v hv) (hF64 t ht)] at hlt
      rw [permMask6_isLt p hp u t (hF64 u hu) (hF64 t ht)]; exact hr t ht hlt
  have hGnm : ∀ x ∈ G, (∃ y ∈ G, isLt x y = true) → isSub x Bk = true := fun x hx ⟨w, hw, hlt⟩ => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx; obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hw
    rw [permMask6_isLt p hp u t (hF64 u hu) (hF64 t ht)] at hlt
    rw [show Bk = permMask6 p B1 from hmapB.symm, permMask6_isSub p hp u B1 (hF64 u hu) (by omega)]
    exact hnonmax_sub u hu ⟨t, ht, hlt⟩
  have hGup : ∃ y ∈ G, isLt Bk y = true := by
    obtain ⟨y, hyF, hlt⟩ := hB1_up
    exact ⟨permMask6 p y, List.mem_map.mpr ⟨y, hyF, rfl⟩,
      by rw [show Bk = permMask6 p B1 from hmapB.symm, permMask6_isLt p hp B1 y (by omega) (hF64 y hyF)]; exact hlt⟩
  rw [← sumW6_map_permMask6 p hp F hF64]
  have hcases : popCount6 B1 = 1 ∨ popCount6 B1 = 2 ∨ popCount6 B1 = 3 ∨ popCount6 B1 = 4 ∨ popCount6 B1 = 5 := by omega
  rcases hcases with hk1 | hk2 | hk3 | hk4 | hk5
  · exact cutB1_le_88 G hGnd hGsub (by simpa [Bk, hk1] using hGnm)
  · exact cutB3_le_88 G hGnd hGsub (by simpa [Bk, hk2] using hGnm)
  · exact cutB7_le_88 G hGnd hGsub hGfb (by simpa [Bk, hk3] using hGnm)
  · exact cutB15_canon_le_88 G hGnd hGsub hGfb (by simpa [Bk, hk4] using hGup) (by simpa [Bk, hk4] using hGnm)
  · exfalso
    obtain ⟨y, hyG, hlt⟩ := hGup
    simp only [Bk, hk5] at hlt
    have hy62 := (hGsub y hyG).2
    have hc : (List.range 63).all (fun t => !isLt 31 t) = true := by decide
    simp only [List.all_eq_true, List.mem_range] at hc
    have := hc y (by omega); simp [hlt] at this

end R3Exact

#print axioms R3Exact.b4_dp2_3_12_le_44
#print axioms R3Exact.lambda6_cutB_le_88
