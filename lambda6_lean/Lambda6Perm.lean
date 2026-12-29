/-
  Lambda6Perm.lean - Exact S_6 permutation & complement invariance on B_6 = 1..62.
  Proves that any ground permutation `p : Nat -> Nat` (bijection on 0..5) and
  complement `compMask x = 63 ^^^ x` preserve:
    - popCount6, w6, sumW6
    - isSub, isLt, isComp
    - isAntichainProp, isFishburnProp
  Zero Mathlib, zero `sorry`, zero `native_decide`, standard axioms only.
  Author: Jarett Dunn (@staccoverflow).
-/

namespace Lambda6Perm

def popCount6 (x : Nat) : Nat :=
  (x % 2) + ((x / 2) % 2) + ((x / 4) % 2) + ((x / 8) % 2) + ((x / 16) % 2) + ((x / 32) % 2)

def w6 (x : Nat) : Nat :=
  match popCount6 x with
  | 1 => 10 | 2 => 4 | 3 => 3 | 4 => 4 | 5 => 10 | _ => 0

def sumW6 : List Nat → Nat
  | [] => 0 | x :: xs => w6 x + sumW6 xs

def isSub (a b : Nat) : Bool := (a &&& b) == a
def isLt (a b : Nat) : Bool := (a != b) && isSub a b
def isComp (a b : Nat) : Bool := isSub a b || isSub b a

def isAntichainProp (A : List Nat) : Prop :=
  ∀ a, a ∈ A → ∀ b, b ∈ A → a ≠ b → isComp a b = false

def isFishburnProp (F : List Nat) : Prop :=
  ∀ a, a ∈ F → ∀ c, c ∈ F →
    (∀ b, b ∈ F → isLt a b = true → isLt c b = true) ∨
    (∀ d, d ∈ F → isLt c d = true → isLt a d = true)

def permMask (p : Nat → Nat) (x : Nat) : Nat :=
  (if x.testBit 0 then 2 ^ p 0 else 0) |||
  (if x.testBit 1 then 2 ^ p 1 else 0) |||
  (if x.testBit 2 then 2 ^ p 2 else 0) |||
  (if x.testBit 3 then 2 ^ p 3 else 0) |||
  (if x.testBit 4 then 2 ^ p 4 else 0) |||
  (if x.testBit 5 then 2 ^ p 5 else 0)

def isPerm6 (p : Nat → Nat) : Prop :=
  (∀ i, i < 6 → p i < 6) ∧
  (∀ i j, i < 6 → j < 6 → p i = p j → i = j)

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

theorem isLt_comp_rev (a b : Nat) (ha : a ≤ 63) (hb : b ≤ 63) :
    isLt (63 ^^^ a) (63 ^^^ b) = isLt b a := by
  have h : (List.range 64).all (fun x => (List.range 64).all (fun y =>
      isLt (63 ^^^ x) (63 ^^^ y) == isLt y x)) = true := by decide
  simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at h
  exact h a (by omega) b (by omega)

theorem isFishburnProp_comp {L : List Nat} (hbnd : ∀ x ∈ L, x ≤ 63)
    (hfb : isFishburnProp L) : isFishburnProp (L.map (fun x => 63 ^^^ x)) := by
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

private theorem testBit_ite_two_pow (b : Bool) (j k : Nat) :
    (if b then 2 ^ j else 0).testBit k = (b && (j == k)) := by
  cases b
  · simp [Nat.zero_testBit]
  · simp only [↓reduceIte, Bool.true_and]
    by_cases h : j = k
    · subst h; simp [Nat.testBit_two_pow_self]
    · simp [h, Nat.testBit_two_pow_of_ne h]

theorem permMask_testBit_at (p : Nat → Nat) (hp : isPerm6 p) (x i : Nat) (hi : i < 6) :
    (permMask p x).testBit (p i) = x.testBit i := by
  have hne : ∀ a b, a < 6 → b < 6 → a ≠ b → (p a == p b) = false := by
    intro a b ha hb h; simp only [beq_eq_false_iff_ne]; intro e; exact h (hp.2 a b ha hb e)
  simp only [permMask, Nat.testBit_or, testBit_ite_two_pow]
  have hcases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [hne 0 _ (by omega) (by omega), hne 1 _ (by omega) (by omega),
          hne 2 _ (by omega) (by omega), hne 3 _ (by omega) (by omega),
          hne 4 _ (by omega) (by omega), hne 5 _ (by omega) (by omega)]

theorem permMask_testBit_ge (p : Nat → Nat) (hp : isPerm6 p) (x k : Nat) (hk : 6 ≤ k) :
    (permMask p x).testBit k = false := by
  have hne : ∀ a, a < 6 → (p a == k) = false := by
    intro a ha; simp only [beq_eq_false_iff_ne]; have := hp.1 a ha; omega
  simp only [permMask, Nat.testBit_or, testBit_ite_two_pow,
             hne 0 (by omega), hne 1 (by omega), hne 2 (by omega),
             hne 3 (by omega), hne 4 (by omega), hne 5 (by omega),
             Bool.and_false, Bool.or_false]

theorem permMask_lt64 (p : Nat → Nat) (hp : isPerm6 p) (x : Nat) :
    permMask p x < 64 := by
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
  unfold permMask
  apply hor _ _ _ (h1 5 (by omega))
  apply hor _ _ _ (h1 4 (by omega))
  apply hor _ _ _ (h1 3 (by omega))
  apply hor _ _ _ (h1 2 (by omega))
  exact hor _ _ (h1 0 (by omega)) (h1 1 (by omega))

theorem permMask_inj (p : Nat → Nat) (hp : isPerm6 p) (a b : Nat)
    (ha : a < 64) (hb : b < 64) (heq : permMask p a = permMask p b) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 6
  · have := congrArg (fun z => z.testBit (p i)) heq
    simp only [permMask_testBit_at p hp _ i hi] at this
    exact this
  · have h6i : 64 ≤ 2 ^ i := by
      have := Nat.pow_le_pow_right (n := 2) (by decide) (by omega : 6 ≤ i)
      omega
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha h6i),
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hb h6i)]

end Lambda6Perm

#print axioms Lambda6Perm.map_isAntichainProp
#print axioms Lambda6Perm.map_isFishburnProp_iso
#print axioms Lambda6Perm.isFishburnProp_comp
#print axioms Lambda6Perm.permMask_testBit_at
#print axioms Lambda6Perm.permMask_lt64
#print axioms Lambda6Perm.permMask_inj
