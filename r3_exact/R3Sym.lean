/-
  R3Sym.lean - Full S_6 permutation invariance, complement duality, canonical
  (A, B) pair normalization, and structural Fishburn decomposition theorems
  inside namespace R3Exact.
  Zero Mathlib, zero `sorry`, zero `native_decide`, standard axioms only.
  Author: Jarett Dunn (@staccoverflow).
-/
import R3Core
import R3OrbitCover

namespace R3Exact

def isPerm6 (p : Nat → Nat) : Prop :=
  (∀ i, i < 6 → p i < 6) ∧
  (∀ i j, i < 6 → j < 6 → p i = p j → i = j)

-- ============================================================
-- Generic list / map preservation lemmas
-- ============================================================

theorem map_nodup_of_inj {f : Nat → Nat} {L : List Nat} (hnd : L.Nodup)
    (hinj : ∀ a ∈ L, ∀ b ∈ L, f a = f b → a = b) : (L.map f).Nodup := by
  induction L with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    have hnd' := List.nodup_cons.mp hnd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hnd'.2 (fun a ha b hb => hinj a (List.mem_cons_of_mem x ha) b (List.mem_cons_of_mem x hb))⟩
    intro hm
    obtain ⟨y, hy, hfy⟩ := List.mem_map.mp hm
    have heq := hinj y (List.mem_cons_of_mem x hy) x List.mem_cons_self hfy
    subst heq; exact hnd'.1 hy

theorem sumW6_map_eq {f : Nat → Nat} (L : List Nat) (hw : ∀ x ∈ L, w6 (f x) = w6 x) :
    sumW6 (L.map f) = sumW6 L := by
  induction L with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, sumW6]
    rw [hw x List.mem_cons_self, ih (fun y hy => hw y (List.mem_cons_of_mem x hy))]

theorem map_isAntichainProp {f : Nat → Nat} {L : List Nat}
    (hcomp : ∀ a ∈ L, ∀ b ∈ L, isComp (f a) (f b) = isComp a b)
    (hac : isAntichainProp L) : isAntichainProp (L.map f) := by
  intro a ha b hb hne
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hb
  have hxy : x ≠ y := fun e => hne (e ▸ rfl)
  rw [hcomp x hx y hy]
  exact hac x hx y hy hxy

theorem map_isFishburnProp_iso {f : Nat → Nat} {L : List Nat}
    (hlt : ∀ a ∈ L, ∀ b ∈ L, isLt (f a) (f b) = isLt a b)
    (hfb : isFishburnProp L) : isFishburnProp (L.map f) := by
  intro a ha c hc
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
  obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hc
  rcases hfb x hx z hz with h | h
  · left
    intro b hb hxb
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hb
    rw [hlt x hx y hy] at hxb
    rw [hlt z hz y hy]
    exact h y hy hxb
  · right
    intro d hd hzd
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hd
    rw [hlt z hz y hy] at hzd
    rw [hlt x hx y hy]
    exact h y hy hzd

-- ============================================================
-- Bit-level properties of permMask6 for ANY isPerm6 p
-- ============================================================

private theorem testBit_ite_two_pow (b : Bool) (j k : Nat) :
    (if b then 2 ^ j else 0).testBit k = (b && (j == k)) := by
  cases b
  · simp [Nat.zero_testBit]
  · simp only [↓reduceIte, Bool.true_and]
    by_cases h : j = k
    · subst h; simp [Nat.testBit_two_pow_self]
    · simp [h, Nat.testBit_two_pow_of_ne h]

theorem permMask6_testBit_at (p : Nat → Nat) (hp : isPerm6 p) (x i : Nat) (hi : i < 6) :
    (permMask6 p x).testBit (p i) = x.testBit i := by
  have hne : ∀ a b, a < 6 → b < 6 → a ≠ b → (p a == p b) = false := by
    intro a b ha hb h; simp only [beq_eq_false_iff_ne]; intro e; exact h (hp.2 a b ha hb e)
  simp only [permMask6, Nat.testBit_or, testBit_ite_two_pow]
  have hcases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [hne 0 _ (by omega) (by omega), hne 1 _ (by omega) (by omega),
          hne 2 _ (by omega) (by omega), hne 3 _ (by omega) (by omega),
          hne 4 _ (by omega) (by omega), hne 5 _ (by omega) (by omega)]

theorem permMask6_testBit_ge (p : Nat → Nat) (hp : isPerm6 p) (x k : Nat) (hk : 6 ≤ k) :
    (permMask6 p x).testBit k = false := by
  have hne : ∀ a, a < 6 → (p a == k) = false := by
    intro a ha; simp only [beq_eq_false_iff_ne]; have := hp.1 a ha; omega
  simp only [permMask6, Nat.testBit_or, testBit_ite_two_pow,
             hne 0 (by omega), hne 1 (by omega), hne 2 (by omega),
             hne 3 (by omega), hne 4 (by omega), hne 5 (by omega),
             Bool.and_false, Bool.or_false]

theorem permMask6_lt64 (p : Nat → Nat) (hp : isPerm6 p) (x : Nat) :
    permMask6 p x < 64 := by
  have h1 : ∀ j, j < 6 → (if x.testBit j then 2 ^ p j else 0) < 64 := by
    intro j hj; cases x.testBit j
    · simp
    · simp only [↓reduceIte]
      have hlt : p j ≤ 5 := by have := hp.1 j hj; omega
      have : 2 ^ p j ≤ 2 ^ 5 := Nat.pow_le_pow_right (by decide) hlt
      omega
  have hor : ∀ a b, a < 64 → b < 64 → (a ||| b) < 64 := by
    intro a b ha hb
    have := Nat.or_lt_two_pow (n := 6) (by omega : a < 2 ^ 6) (by omega : b < 2 ^ 6)
    omega
  unfold permMask6
  apply hor _ _ _ (h1 5 (by omega))
  apply hor _ _ _ (h1 4 (by omega))
  apply hor _ _ _ (h1 3 (by omega))
  apply hor _ _ _ (h1 2 (by omega))
  exact hor _ _ (h1 0 (by omega)) (h1 1 (by omega))

theorem permMask6_inj (p : Nat → Nat) (hp : isPerm6 p) (a b : Nat)
    (ha : a < 64) (hb : b < 64) (heq : permMask6 p a = permMask6 p b) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 6
  · have := congrArg (fun z => z.testBit (p i)) heq
    simp only [permMask6_testBit_at p hp _ i hi] at this
    exact this
  · have h6i : 64 ≤ 2 ^ i := by
      have := Nat.pow_le_pow_right (n := 2) (by decide) (by omega : 6 ≤ i)
      omega
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha h6i),
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hb h6i)]

theorem permMask6_zero (p : Nat → Nat) : permMask6 p 0 = 0 := by
  simp [permMask6, Nat.zero_testBit]

theorem permMask6_surj (p : Nat → Nat) (hp : isPerm6 p) :
    ∀ k < 6, ∃ i < 6, p i = k := by
  intro k hk
  have hlist : ((List.range 6).map p).Nodup := by
    apply map_nodup_of_inj (by decide : (List.range 6).Nodup)
    intro a ha b hb he
    simp only [List.mem_range] at ha hb
    exact hp.2 a b ha hb he
  have hsub : ∀ y ∈ (List.range 6).map p, y ∈ List.range 6 := by
    intro y hy
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hy
    simp only [List.mem_range] at ha ⊢
    exact hp.1 a ha
  apply Classical.byContradiction
  intro hnot
  have hnotmem : k ∉ (List.range 6).map p := by
    intro hm
    obtain ⟨a, ha, hpa⟩ := List.mem_map.mp hm
    exact hnot ⟨a, List.mem_range.mp ha, hpa⟩
  have hlen : ∀ (A B : List Nat), A.Nodup → (∀ y ∈ A, y ∈ B) → A.length ≤ B.length := by
    intro A
    induction A with
    | nil => intro _ _ _; exact Nat.zero_le _
    | cons x xs ih =>
      intro B hndA hAB
      have hnd' := List.nodup_cons.mp hndA
      have hxB := hAB x List.mem_cons_self
      have hxsB : ∀ y ∈ xs, y ∈ B.erase x := fun y hy =>
        (List.mem_erase_of_ne (fun e => by subst e; exact hnd'.1 hy)).mpr
          (hAB y (List.mem_cons_of_mem x hy))
      have hih := ih (B.erase x) hnd'.2 hxsB
      have her := List.length_erase_of_mem hxB
      have hpos : 0 < B.length := List.length_pos_of_mem hxB
      simp only [List.length_cons]; omega
  have hle := hlen ((List.range 6).map p) ((List.range 6).erase k) hlist
    (fun y hy => (List.mem_erase_of_ne (fun e => by subst e; exact hnotmem hy)).mpr (hsub y hy))
  have hker := List.length_erase_of_mem (List.mem_range.mpr hk)
  simp only [List.length_map, List.length_range] at hle hker
  omega

theorem permMask6_63 (p : Nat → Nat) (hp : isPerm6 p) : permMask6 p 63 = 63 := by
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < 6
  · obtain ⟨i, hi, hpi⟩ := permMask6_surj p hp k hk
    rw [← hpi, permMask6_testBit_at p hp 63 i hi]
    have : (List.range 6).all (fun j => (63 : Nat).testBit j) = true := by decide
    simp only [List.all_eq_true, List.mem_range] at this
    exact (this i hi).trans (this (p i) (hp.1 i hi)).symm
  · have hge : 6 ≤ k := by omega
    rw [permMask6_testBit_ge p hp 63 k hge]
    have h6k : 64 ≤ 2 ^ k := by
      have := Nat.pow_le_pow_right (n := 2) (by decide) hge
      omega
    exact (Nat.testBit_lt_two_pow (by omega : 63 < 2 ^ k)).symm

theorem permMask6_mem_b6 (p : Nat → Nat) (hp : isPerm6 p) {x : Nat}
    (hx1 : 1 ≤ x) (hx2 : x ≤ 62) :
    1 ≤ permMask6 p x ∧ permMask6 p x ≤ 62 := by
  have hlt := permMask6_lt64 p hp x
  have hne0 : permMask6 p x ≠ 0 := by
    intro h0
    have := permMask6_inj p hp x 0 (by omega) (by omega) (h0.trans (permMask6_zero p).symm)
    omega
  have hne63 : permMask6 p x ≠ 63 := by
    intro h63
    have := permMask6_inj p hp x 63 (by omega) (by omega) (h63.trans (permMask6_63 p hp).symm)
    omega
  omega

theorem permMask6_isSub (p : Nat → Nat) (hp : isPerm6 p) (a b : Nat)
    (ha : a < 64) (hb : b < 64) :
    isSub (permMask6 p a) (permMask6 p b) = isSub a b := by
  have hiff : permMask6 p a &&& permMask6 p b = permMask6 p a ↔ a &&& b = a := by
    constructor
    · intro h
      apply Nat.eq_of_testBit_eq; intro i
      by_cases hi : i < 6
      · have := congrArg (fun z => z.testBit (p i)) h
        simp only [Nat.testBit_and, permMask6_testBit_at p hp _ i hi] at this
        simpa [Nat.testBit_and] using this
      · have h6i : 64 ≤ 2 ^ i := by
          have := Nat.pow_le_pow_right (n := 2) (by decide) (by omega : 6 ≤ i); omega
        simp only [Nat.testBit_and, Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha h6i),
                   Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hb h6i), Bool.and_false]
    · intro h
      apply Nat.eq_of_testBit_eq; intro k
      by_cases hk : k < 6
      · obtain ⟨i, hi, rfl⟩ := permMask6_surj p hp k hk
        simp only [Nat.testBit_and, permMask6_testBit_at p hp _ i hi]
        have := congrArg (fun z => z.testBit i) h
        simpa [Nat.testBit_and] using this
      · simp only [Nat.testBit_and, permMask6_testBit_ge p hp _ k (by omega), Bool.and_false]
  simp only [isSub]
  by_cases h : a &&& b = a
  · rw [show (permMask6 p a &&& permMask6 p b == permMask6 p a) = true from beq_iff_eq.mpr (hiff.mpr h),
        show (a &&& b == a) = true from beq_iff_eq.mpr h]
  · have h' : permMask6 p a &&& permMask6 p b ≠ permMask6 p a := fun e => h (hiff.mp e)
    rw [show (permMask6 p a &&& permMask6 p b == permMask6 p a) = false from beq_eq_false_iff_ne.mpr h',
        show (a &&& b == a) = false from beq_eq_false_iff_ne.mpr h]

theorem permMask6_isLt (p : Nat → Nat) (hp : isPerm6 p) (a b : Nat)
    (ha : a < 64) (hb : b < 64) :
    isLt (permMask6 p a) (permMask6 p b) = isLt a b := by
  have hbne : (permMask6 p a != permMask6 p b) = (a != b) := by
    by_cases h : a = b
    · subst h; simp
    · have h' : permMask6 p a ≠ permMask6 p b := fun e => h (permMask6_inj p hp a b ha hb e)
      rw [show (permMask6 p a != permMask6 p b) = true from bne_iff_ne.mpr h',
          show (a != b) = true from bne_iff_ne.mpr h]
  simp only [isLt, hbne, permMask6_isSub p hp a b ha hb]

theorem permMask6_isComp (p : Nat → Nat) (hp : isPerm6 p) (a b : Nat)
    (ha : a < 64) (hb : b < 64) :
    isComp (permMask6 p a) (permMask6 p b) = isComp a b := by
  simp only [isComp, permMask6_isSub p hp a b ha hb, permMask6_isSub p hp b a hb ha]

private def bitSum6 (x : Nat) : Nat :=
  (if x.testBit 0 then 1 else 0) + (if x.testBit 1 then 1 else 0) +
  (if x.testBit 2 then 1 else 0) + (if x.testBit 3 then 1 else 0) +
  (if x.testBit 4 then 1 else 0) + (if x.testBit 5 then 1 else 0)

private theorem popCount6_eq_bitSum6 (x : Nat) (hx : x < 64) :
    popCount6 x = bitSum6 x := by
  have h : (List.range 64).all (fun z => popCount6 z == bitSum6 z) = true := by decide
  simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at h
  exact h x hx

private theorem sum_perm6 (p : Nat → Nat) (hp : isPerm6 p) (f : Nat → Nat) :
    f (p 0) + f (p 1) + f (p 2) + f (p 3) + f (p 4) + f (p 5) =
    f 0 + f 1 + f 2 + f 3 + f 4 + f 5 := by
  -- Use foldr sum over List.range 6 and permutation equality via erase induction
  have hsum_nodup_eq : ∀ (A B : List Nat), A.Nodup → B.Nodup →
      (∀ y, y ∈ A ↔ y ∈ B) → (A.map f).sum = (B.map f).sum := by
    intro A
    induction A with
    | nil =>
      intro B _ _ heq
      cases B with
      | nil => rfl
      | cons b bs => exfalso; exact absurd ((heq b).mpr List.mem_cons_self) (by simp)
    | cons a as ih =>
      intro B hndA hndB heq
      have hndA' := List.nodup_cons.mp hndA
      have haB : a ∈ B := (heq a).mp List.mem_cons_self
      have hsplit : (B.map f).sum = f a + ((B.erase a).map f).sum := by
        clear hndA hndA' heq ih hndB
        induction B with
        | nil => cases haB
        | cons x xs ihB =>
          simp only [List.mem_cons] at haB
          rcases haB with rfl | ht
          · simp [List.erase_cons_head]
          · by_cases he : x = a
            · subst he; simp [List.erase_cons_head]
            · have hbeq : (x == a) = false := by simp [he]
              simp only [List.erase_cons, hbeq, Bool.false_eq_true, ↓reduceIte, List.map_cons, List.sum_cons]
              have := ihB ht; omega
      have hih := ih (B.erase a) hndA'.2 (hndB.erase a) (by
        intro y
        constructor
        · intro hy
          have hne : y ≠ a := fun e => hndA'.1 (e ▸ hy)
          exact (List.mem_erase_of_ne hne).mpr ((heq y).mp (List.mem_cons_of_mem a hy))
        · intro hy
          by_cases hya : y = a
          · subst hya; exfalso
            have := (List.Nodup.mem_erase_iff hndB).mp hy
            exact this.1 rfl
          · have hmemB : y ∈ B := (List.mem_of_mem_erase hy)
            have := (heq y).mpr hmemB
            simp only [List.mem_cons] at this
            exact this.resolve_left hya)
      rw [hsplit, List.map_cons, List.sum_cons, hih]
  have hndP : ((List.range 6).map p).Nodup := by
    apply map_nodup_of_inj (by decide : (List.range 6).Nodup)
    intro a ha b hb he
    simp only [List.mem_range] at ha hb
    exact hp.2 a b ha hb he
  have hiff : ∀ y, y ∈ (List.range 6).map p ↔ y ∈ List.range 6 := by
    intro y; constructor
    · intro hy
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hy
      exact List.mem_range.mpr (hp.1 a (List.mem_range.mp ha))
    · intro hy
      obtain ⟨a, ha, hpa⟩ := permMask6_surj p hp y (List.mem_range.mp hy)
      exact List.mem_map.mpr ⟨a, List.mem_range.mpr ha, hpa⟩
  have h := hsum_nodup_eq ((List.range 6).map p) (List.range 6) hndP (by decide) hiff
  simp [List.range, List.range.loop] at h
  omega

theorem permMask6_popCount6 (p : Nat → Nat) (hp : isPerm6 p) (x : Nat) (hx : x < 64) :
    popCount6 (permMask6 p x) = popCount6 x := by
  rw [popCount6_eq_bitSum6 _ (permMask6_lt64 p hp x), popCount6_eq_bitSum6 x hx]
  let f := fun k => if (permMask6 p x).testBit k then 1 else 0
  have h := sum_perm6 p hp f
  have hf : ∀ i, i < 6 → f (p i) = if x.testBit i then 1 else 0 := by
    intro i hi; simp [f, permMask6_testBit_at p hp x i hi]
  unfold bitSum6
  change f 0 + f 1 + f 2 + f 3 + f 4 + f 5 = _
  rw [← h, hf 0 (by omega), hf 1 (by omega), hf 2 (by omega),
      hf 3 (by omega), hf 4 (by omega), hf 5 (by omega)]

theorem permMask6_w6 (p : Nat → Nat) (hp : isPerm6 p) (x : Nat) (hx : x < 64) :
    w6 (permMask6 p x) = w6 x := by
  simp only [w6, permMask6_popCount6 p hp x hx]

theorem sumW6_map_permMask6 (p : Nat → Nat) (hp : isPerm6 p) (L : List Nat)
    (hbnd : ∀ x ∈ L, x < 64) :
    sumW6 (L.map (permMask6 p)) = sumW6 L :=
  sumW6_map_eq L (fun x hx => permMask6_w6 p hp x (hbnd x hx))

-- ============================================================
-- Complement invariance: compMask x = 63 ^^^ x
-- ============================================================

theorem compMask_invol (x : Nat) (hx : x ≤ 63) : compMask (compMask x) = x := by
  have h : (List.range 64).all (fun z => compMask (compMask z) == z) = true := by decide
  simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at h
  exact h x (by omega)

theorem compMask_w6 (x : Nat) (hx : x ≤ 63) : w6 (compMask x) = w6 x := by
  have h : (List.range 64).all (fun z => w6 (compMask z) == w6 z) = true := by decide
  simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at h
  exact h x (by omega)

theorem compMask_popCount6 (x : Nat) (hx : x ≤ 63) : popCount6 (compMask x) = 6 - popCount6 x := by
  have h : (List.range 64).all (fun z => popCount6 (compMask z) == 6 - popCount6 z) = true := by decide
  simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at h
  exact h x (by omega)

theorem compMask_mem_b6 {x : Nat} (hx1 : 1 ≤ x) (hx2 : x ≤ 62) :
    1 ≤ compMask x ∧ compMask x ≤ 62 := by
  have h : (List.range' 1 62).all (fun z => (1 ≤ compMask z) && (compMask z ≤ 62)) = true := by decide
  simp only [List.all_eq_true, List.mem_range', Bool.and_eq_true, decide_eq_true_eq] at h
  have := h x ⟨x - 1, by omega, by omega⟩
  exact this

theorem isSub_comp_rev (a b : Nat) (ha : a ≤ 63) (hb : b ≤ 63) :
    isSub (compMask a) (compMask b) = isSub b a := by
  have h : (List.range 64).all (fun x => (List.range 64).all (fun y =>
      isSub (compMask x) (compMask y) == isSub y x)) = true := by decide
  simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at h
  exact h a (by omega) b (by omega)

theorem isLt_comp_rev (a b : Nat) (ha : a ≤ 63) (hb : b ≤ 63) :
    isLt (compMask a) (compMask b) = isLt b a := by
  have h : (List.range 64).all (fun x => (List.range 64).all (fun y =>
      isLt (compMask x) (compMask y) == isLt y x)) = true := by decide
  simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at h
  exact h a (by omega) b (by omega)

theorem isComp_comp (a b : Nat) (ha : a ≤ 63) (hb : b ≤ 63) :
    isComp (compMask a) (compMask b) = isComp a b := by
  simp only [isComp, isSub_comp_rev a b ha hb, isSub_comp_rev b a hb ha, Bool.or_comm]

theorem sumW6_map_compMask (L : List Nat) (hbnd : ∀ x ∈ L, x ≤ 63) :
    sumW6 (L.map compMask) = sumW6 L :=
  sumW6_map_eq L (fun x hx => compMask_w6 x (hbnd x hx))

theorem isFishburnProp_comp {L : List Nat} (hbnd : ∀ x ∈ L, x ≤ 63)
    (hfb : isFishburnProp L) : isFishburnProp (L.map compMask) := by
  intro fa hfa fc hfc
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hfa
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hfc
  by_cases hleft : ∀ b ∈ L, isLt b a = true → isLt b c = true
  · left
    intro fb hfbm hab
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hfbm
    rw [isLt_comp_rev a b (hbnd a ha) (hbnd b hb)] at hab
    rw [isLt_comp_rev c b (hbnd c hc) (hbnd b hb)]
    exact hleft b hb hab
  · by_cases hright : ∀ d ∈ L, isLt d c = true → isLt d a = true
    · right
      intro fd hfdm hcd
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hfdm
      rw [isLt_comp_rev c d (hbnd c hc) (hbnd d hd)] at hcd
      rw [isLt_comp_rev a d (hbnd a ha) (hbnd d hd)]
      exact hright d hd hcd
    · exfalso
      have h1 : ∃ b ∈ L, isLt b a = true ∧ isLt b c = false :=
        Classical.byContradiction fun hne => hleft fun b hb hab => by
          cases hcb : isLt b c
          · exact False.elim (hne ⟨b, hb, hab, hcb⟩)
          · rfl
      have h2 : ∃ d ∈ L, isLt d c = true ∧ isLt d a = false :=
        Classical.byContradiction fun hne => hright fun d hd hcd => by
          cases had : isLt d a
          · exact False.elim (hne ⟨d, hd, hcd, had⟩)
          · rfl
      obtain ⟨b, hb, hba, hnbc⟩ := h1
      obtain ⟨d, hd, hdc, hnda⟩ := h2
      rcases hfb b hb d hd with hbd | hdb
      · have := hbd a ha hba; rw [hnda] at this; exact Bool.false_ne_true this
      · have := hdb c hc hdc; rw [hnbc] at this; exact Bool.false_ne_true this

-- ============================================================
-- Canonicalizing S_6 permutation for any chain pair a < b in B_6
-- ============================================================

def canonOrder (a b : Nat) : List Nat :=
  let r := List.range 6
  r.filter (fun i => a.testBit i) ++
  r.filter (fun i => !a.testBit i && b.testBit i) ++
  r.filter (fun i => !b.testBit i)

def canonPerm (a b : Nat) : Nat → Nat :=
  let ord := canonOrder a b
  fun i => if i < 6 then ord.idxOf i else i

theorem canonPerm_isPerm6_and_maps (a b : Nat)
    (ha1 : 1 ≤ a) (ha2 : a ≤ 62) (hb1 : 1 ≤ b) (hb2 : b ≤ 62) (hlt : isLt a b = true) :
    isPerm6 (canonPerm a b) ∧
    permMask6 (canonPerm a b) a = (2 ^ popCount6 a - 1) ∧
    permMask6 (canonPerm a b) b = (2 ^ popCount6 b - 1) := by
  have hcheck : b6Domain.all (fun x => b6Domain.all (fun y =>
      !isLt x y ||
      let p := canonPerm x y
      ((List.range 6).all (fun i => p i < 6)) &&
      ((List.range 6).all (fun i => (List.range 6).all (fun j => !(p i == p j) || (i == j)))) &&
      (permMask6 p x == 2 ^ popCount6 x - 1) &&
      (permMask6 p y == 2 ^ popCount6 y - 1))) = true := by decide
  simp only [List.all_eq_true, List.mem_range, b6Domain, List.mem_range', Bool.or_eq_true,
             Bool.not_eq_true', Bool.and_eq_true, beq_iff_eq] at hcheck
  have hxy := hcheck a ⟨a - 1, by omega, by omega⟩ b ⟨b - 1, by omega, by omega⟩
  rcases hxy with hfalse | hok
  · rw [hlt] at hfalse; cases hfalse
  · obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hok
    refine ⟨⟨?_, ?_⟩, h3, h4⟩
    · intro i hi
      exact decide_eq_true_eq.mp (h1 i hi)
    · intro i j hi hj he
      rcases h2 i hi j hj with hne | heq
      · simp [he] at hne
      · exact heq

-- ============================================================
-- Structural Fishburn decomposition theorems in R3Exact
-- ============================================================

def hasStrictUpper (F : List Nat) (x : Nat) : Prop :=
  ∃ y, y ∈ F ∧ isLt x y = true

theorem exists_min_upset_aux (F : List Nat) (hfb : isFishburnProp F) :
    ∀ (cand : List Nat),
      (∀ x ∈ cand, x ∈ F ∧ hasStrictUpper F x) →
      cand ≠ [] →
      ∃ x1 ∈ cand, ∀ c ∈ cand, ∀ y ∈ F, isLt x1 y = true → isLt c y = true
  | [], _, hne => absurd rfl hne
  | [x], _, _ => ⟨x, List.mem_cons_self, fun c hc y _ hy => by
      simp only [List.mem_singleton] at hc; subst hc; exact hy⟩
  | x :: rest, hcand, _ => by
    cases rest with
    | nil => exact ⟨x, List.mem_cons_self, fun c hc y _ hy => by
        simp only [List.mem_singleton] at hc; subst hc; exact hy⟩
    | cons x' rest' =>
      have hsub : ∀ z ∈ x' :: rest', z ∈ F ∧ hasStrictUpper F z :=
        fun z hz => hcand z (List.mem_cons_of_mem x hz)
      obtain ⟨x1, hx1_mem, hx1_min⟩ := exists_min_upset_aux F hfb (x' :: rest') hsub (List.cons_ne_nil _ _)
      have hx_in : x ∈ F := (hcand x List.mem_cons_self).1
      have hx1_in : x1 ∈ F := (hsub x1 hx1_mem).1
      rcases hfb x hx_in x1 hx1_in with hx_le | hx1_le
      · refine ⟨x, List.mem_cons_self, fun c hc y hyF hxy => ?_⟩
        simp only [List.mem_cons] at hc
        rcases hc with rfl | hc'
        · exact hxy
        · exact hx1_min c (List.mem_cons.mpr hc') y hyF (hx_le y hyF hxy)
      · refine ⟨x1, List.mem_cons_of_mem x hx1_mem, fun c hc y hyF hx1y => ?_⟩
        simp only [List.mem_cons] at hc
        rcases hc with rfl | hc'
        · exact hx1_le y hyF hx1y
        · exact hx1_min c (List.mem_cons.mpr hc') y hyF hx1y

theorem exists_min_nonempty_upset (F : List Nat) (hfb : isFishburnProp F)
    (hnon : ∃ x ∈ F, hasStrictUpper F x) :
    ∃ x1 ∈ F, hasStrictUpper F x1 ∧
      ∀ c ∈ F, hasStrictUpper F c → ∀ y ∈ F, isLt x1 y = true → isLt c y = true := by
  let nonMax := F.filter (fun x => F.any (fun y => isLt x y))
  have hcand : ∀ x ∈ nonMax, x ∈ F ∧ hasStrictUpper F x := by
    intro x hx
    simp only [nonMax, List.mem_filter, List.any_eq_true] at hx
    exact ⟨hx.1, hx.2⟩
  have hne : nonMax ≠ [] := by
    intro he
    rcases hnon with ⟨x, hxF, y, hyF, hxy⟩
    have hxNM : x ∈ nonMax := by
      simp only [nonMax, List.mem_filter, List.any_eq_true]
      exact ⟨hxF, y, hyF, hxy⟩
    rw [he] at hxNM; cases hxNM
  obtain ⟨x1, hx1NM, hx1min⟩ := exists_min_upset_aux F hfb nonMax hcand hne
  have hx1 := hcand x1 hx1NM
  refine ⟨x1, hx1.1, hx1.2, fun c hcF hcU y hyF hx1y => ?_⟩
  have hcNM : c ∈ nonMax := by
    simp only [nonMax, List.mem_filter, List.any_eq_true]
    exact ⟨hcF, hcU⟩
  exact hx1min c hcNM y hyF hx1y

theorem exists_min_nonempty_downset (F : List Nat) (hbnd : ∀ x ∈ F, x ≤ 63)
    (hfb : isFishburnProp F) (hnon : ∃ y ∈ F, ∃ x ∈ F, isLt x y = true) :
    ∃ y1 ∈ F, (∃ x ∈ F, isLt x y1 = true) ∧
      ∀ d ∈ F, (∃ x ∈ F, isLt x d = true) → ∀ x ∈ F, isLt x y1 = true → isLt x d = true := by
  have hfbC := isFishburnProp_comp hbnd hfb
  have hnonC : ∃ cx ∈ F.map compMask, hasStrictUpper (F.map compMask) cx := by
    obtain ⟨y, hyF, x, hxF, hxy⟩ := hnon
    refine ⟨compMask y, List.mem_map.mpr ⟨y, hyF, rfl⟩,
            compMask x, List.mem_map.mpr ⟨x, hxF, rfl⟩, ?_⟩
    rwa [isLt_comp_rev y x (hbnd y hyF) (hbnd x hxF)]
  obtain ⟨cy1, hcy1M, ⟨cx, hcxM, hltcx⟩, hminC⟩ := exists_min_nonempty_upset (F.map compMask) hfbC hnonC
  obtain ⟨y1, hy1F, rfl⟩ := List.mem_map.mp hcy1M
  obtain ⟨x0, hx0F, rfl⟩ := List.mem_map.mp hcxM
  rw [isLt_comp_rev y1 x0 (hbnd y1 hy1F) (hbnd x0 hx0F)] at hltcx
  refine ⟨y1, hy1F, ⟨x0, hx0F, hltcx⟩, fun d hdF ⟨xd, hxdF, hxdlt⟩ x hxF hxlt => ?_⟩
  have h1 := hminC (compMask d) (List.mem_map.mpr ⟨d, hdF, rfl⟩)
    ⟨compMask xd, List.mem_map.mpr ⟨xd, hxdF, rfl⟩,
      by rwa [isLt_comp_rev d xd (hbnd d hdF) (hbnd xd hxdF)]⟩
    (compMask x) (List.mem_map.mpr ⟨x, hxF, rfl⟩)
    (by rwa [isLt_comp_rev y1 x (hbnd y1 hy1F) (hbnd x hxF)])
  rwa [isLt_comp_rev d x (hbnd d hdF) (hbnd x hxF)] at h1

theorem isolated_of_outside_interval (F : List Nat) (A1 B1 : Nat)
    (hnonmax_lt : ∀ x ∈ F, (∃ y ∈ F, isLt x y = true) → isLt x B1 = true)
    (hnonmin_gt : ∀ y ∈ F, (∃ x ∈ F, isLt x y = true) → isLt A1 y = true)
    {z : Nat} (hz : z ∈ F) (hnb : isSub z B1 = false) (hna : isSub A1 z = false) :
    ∀ w ∈ F, w ≠ z → isComp z w = false := by
  intro w hw hne
  cases hc : isComp z w
  · rfl
  · exfalso
    simp only [isComp, Bool.or_eq_true] at hc
    rcases hc with hzw | hwz
    · have hlt : isLt z w = true := by simp [isLt, hne.symm, hzw]
      have := hnonmax_lt z hz ⟨w, hw, hlt⟩
      simp only [isLt, Bool.and_eq_true] at this
      rw [hnb] at this; exact Bool.false_ne_true this.2
    · have hlt : isLt w z = true := by simp [isLt, hne, hwz]
      have := hnonmin_gt z hz ⟨w, hw, hlt⟩
      simp only [isLt, Bool.and_eq_true] at this
      rw [hna] at this; exact Bool.false_ne_true this.2

theorem min_set_is_antichain (F : List Nat) (A1 : Nat)
    (hnonmin_gt : ∀ y ∈ F, (∃ x ∈ F, isLt x y = true) → isLt A1 y = true) :
    isAntichainProp (F.filter (fun x => !isLt A1 x)) := by
  intro a ha b hb hne
  simp only [List.mem_filter, Bool.not_eq_true'] at ha hb
  cases hc : isComp a b
  · rfl
  · exfalso
    simp only [isComp, Bool.or_eq_true] at hc
    rcases hc with hab | hba
    · have hlt : isLt a b = true := by simp [isLt, hne, hab]
      have := hnonmin_gt b hb.1 ⟨a, ha.1, hlt⟩
      rw [hb.2] at this; exact Bool.false_ne_true this
    · have hlt : isLt b a = true := by simp [isLt, hne.symm, hba]
      have := hnonmin_gt a ha.1 ⟨b, hb.1, hlt⟩
      rw [ha.2] at this; exact Bool.false_ne_true this

theorem max_set_is_antichain (F : List Nat) (B1 : Nat)
    (hnonmax_lt : ∀ x ∈ F, (∃ y ∈ F, isLt x y = true) → isLt x B1 = true) :
    isAntichainProp (F.filter (fun y => !isLt y B1)) := by
  intro a ha b hb hne
  simp only [List.mem_filter, Bool.not_eq_true'] at ha hb
  cases hc : isComp a b
  · rfl
  · exfalso
    simp only [isComp, Bool.or_eq_true] at hc
    rcases hc with hab | hba
    · have hlt : isLt a b = true := by simp [isLt, hne, hab]
      have := hnonmax_lt a ha.1 ⟨b, hb.1, hlt⟩
      rw [ha.2] at this; exact Bool.false_ne_true this
    · have hlt : isLt b a = true := by simp [isLt, hne.symm, hba]
      have := hnonmax_lt b hb.1 ⟨a, ha.1, hlt⟩
      rw [hb.2] at this; exact Bool.false_ne_true this

-- ============================================================
-- Exact inner-box weight bounds for ab(1,3), ab(2,4), ab(1,4)
-- ============================================================

theorem maxM_13_proof (S : List Nat) (hnd : S.Nodup) (hsub : ∀ y ∈ S, y ∈ [3, 5]) :
    sumW6 S ≤ 8 := by
  have := sumW6_sublist_le S [3, 5] hnd hsub
  have hw : sumW6 [3, 5] = 8 := by decide
  omega

theorem maxM_24_proof (S : List Nat) (hnd : S.Nodup) (hsub : ∀ y ∈ S, y ∈ [7, 11]) :
    sumW6 S ≤ 6 := by
  have := sumW6_sublist_le S [7, 11] hnd hsub
  have hw : sumW6 [7, 11] = 6 := by decide
  omega

def checkAllSubsetsM14 (mask : Nat) : Bool :=
  let M := [3, 5, 9, 7, 11, 13]
  let S := ((List.range 6).filter (fun i => (mask >>> i) &&& 1 == 1)).map (fun i => M.getD i 0)
  let fb := S.all (fun a => S.all (fun c =>
    S.all (fun b => !isLt a b || isLt c b) ||
    S.all (fun d => !isLt c d || isLt a d)))
  !fb || (sumW6 S ≤ 15)

theorem maxM_14_all64 : (List.range 64).all checkAllSubsetsM14 = true := by decide

end R3Exact

#print axioms R3Exact.permMask6_isSub
#print axioms R3Exact.permMask6_isLt
#print axioms R3Exact.permMask6_isComp
#print axioms R3Exact.permMask6_popCount6
#print axioms R3Exact.canonPerm_isPerm6_and_maps
#print axioms R3Exact.exists_min_nonempty_upset
#print axioms R3Exact.exists_min_nonempty_downset
#print axioms R3Exact.isFishburnProp_comp
#print axioms R3Exact.maxM_14_all64
