/-
  R4Sym.lean - Standalone zero-Mathlib Lean 4.37.1 proof of full S_7 permutation
  and complement invariance on B_7 = {1..126}:
    - `permMask7_testBit_at`, `permMask7_testBit_ge`
    - `permMask7_inj`, `permMask7_mem_b7`, `permMask7_isSub`, `permMask7_isLt`, `permMask7_isComp`
    - `permMask7_popCount7`, `permMask7_w7`, `sumW7_map_permMask7`
    - `isAntichainProp_perm7`, `isFishburnProp_perm7`
    - `canonPerm7`: maps any 1 <= A < B <= 126 with isLt A B to ([|A|], [|B|])
    - `compMask7` invariance lemmas (`compMask7_invol`, `compMask7_mem_b7`,
      `compMask7_popCount7`, `compMask7_w7`, `sumW7_map_compMask7`,
      `isSub_comp7_rev`, `isLt_comp7_rev`, `isFishburnProp_comp7`)
  Zero Mathlib, zero `sorry`, zero `native_decide`, standard axioms only.
  Author: Jarett Dunn (@staccoverflow).
-/
import R4Core

namespace R4Exact

-- ============================================================
-- Bit-level characterization of permMask7
-- ============================================================

private theorem or_two_pow_testBit_ne {a i j : Nat} (hne : i ≠ j) :
    (a ||| (1 <<< i)).testBit j = a.testBit j := by
  rw [Nat.testBit_or, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_of_ne hne, Bool.or_false]

private theorem foldl_perm_testBit_other (p : Nat → Nat) (m k : Nat) (ks : List Nat) (acc : Nat)
    (hall : ∀ j ∈ ks, p j ≠ k) :
    (ks.foldl (fun a j => if m &&& (1 <<< j) != 0 then a ||| (1 <<< p j) else a) acc).testBit k =
    acc.testBit k := by
  induction ks generalizing acc with
  | nil => rfl
  | cons j rest ih =>
    simp only [List.foldl_cons]
    have hjne : p j ≠ k := hall j List.mem_cons_self
    have hrest : ∀ r ∈ rest, p r ≠ k := fun r hr => hall r (List.mem_cons_of_mem j hr)
    rw [ih _ hrest]
    split
    · exact or_two_pow_testBit_ne hjne
    · rfl

private theorem foldl_perm_testBit_mem (p : Nat → Nat) (m i : Nat) (ks : List Nat) (acc : Nat)
    (hnd : ks.Nodup) (hinj : ∀ j ∈ ks, j ≠ i → p j ≠ p i) (hmem : i ∈ ks) :
    (ks.foldl (fun a j => if m &&& (1 <<< j) != 0 then a ||| (1 <<< p j) else a) acc).testBit (p i) =
    (acc.testBit (p i) || m.testBit i) := by
  induction ks generalizing acc with
  | nil => cases hmem
  | cons j rest ih =>
    simp only [List.foldl_cons]
    have hnot : j ∉ rest := (List.nodup_cons.mp hnd).1
    have hnd' : rest.Nodup := (List.nodup_cons.mp hnd).2
    have hinj' : ∀ r ∈ rest, r ≠ i → p r ≠ p i := fun r hr hne => hinj r (List.mem_cons_of_mem j hr) hne
    by_cases hji : j = i
    · subst hji
      have hrest_ne : ∀ r ∈ rest, p r ≠ p j := fun r hr => hinj' r hr (fun e => hnot (e ▸ hr))
      rw [foldl_perm_testBit_other p m (p j) rest _ hrest_ne]
      have hcond : (m &&& (1 <<< j) != 0) = m.testBit j := by
        rw [Nat.shiftLeft_eq, Nat.one_mul]
        cases htb : m.testBit j
        · have hzero : m &&& 2 ^ j = 0 := by
            apply Nat.eq_of_testBit_eq; intro r
            rw [Nat.testBit_and, Nat.zero_testBit]
            by_cases hr : r = j
            · subst hr; simp [htb]
            · rw [Nat.testBit_two_pow_of_ne (Ne.symm hr), Bool.and_false]
          simp [hzero]
        · have hne0 : m &&& 2 ^ j ≠ 0 := fun hz => by
            have := congrArg (fun t => t.testBit j) hz
            rw [Nat.testBit_and, htb, Nat.testBit_two_pow_self] at this
            simp at this
          simp [bne_iff_ne.mpr hne0]
      rw [hcond]
      cases htb : m.testBit j
      · simp
      · simp [Nat.testBit_or, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_self]
    · have hmem' : i ∈ rest := (List.mem_cons.mp hmem).resolve_left (Ne.symm hji)
      rw [ih _ hnd' hinj' hmem']
      have hjne : p j ≠ p i := hinj j List.mem_cons_self hji
      split
      · rw [or_two_pow_testBit_ne hjne]
      · rfl

theorem permMask7_testBit_at (p : Nat → Nat) (hp : isPerm7 p) (m k : Nat) (hk : k < 7) :
    (permMask7 p m).testBit (p k) = m.testBit k := by
  unfold permMask7
  have hmem : k ∈ ([0, 1, 2, 3, 4, 5, 6] : List Nat) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
  have hinj : ∀ j ∈ ([0, 1, 2, 3, 4, 5, 6] : List Nat), j ≠ k → p j ≠ p k := fun j hj hne he => by
    have hj7 : j < 7 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hj; omega
    exact hne (hp.2 j k hj7 hk he)
  rw [foldl_perm_testBit_mem p m k [0, 1, 2, 3, 4, 5, 6] 0 (by decide) hinj hmem]
  simp [Nat.zero_testBit]

theorem permMask7_testBit_ge (p : Nat → Nat) (hp : isPerm7 p) (m k : Nat) (hk : 7 ≤ k) :
    (permMask7 p m).testBit k = false := by
  unfold permMask7
  have hall : ∀ j ∈ ([0, 1, 2, 3, 4, 5, 6] : List Nat), p j ≠ k := fun j hj he => by
    have hj7 : j < 7 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hj; omega
    have := hp.1 j hj7; omega
  rw [foldl_perm_testBit_other p m k [0, 1, 2, 3, 4, 5, 6] 0 hall]
  exact Nat.zero_testBit k

private theorem isPerm7_surj (p : Nat → Nat) (hp : isPerm7 p) :
    ∀ k < 7, ∃ j < 7, p j = k := by
  -- Pigeonhole on a 7-element list of distinct values in 0..6
  let img := ([0, 1, 2, 3, 4, 5, 6] : List Nat).map p
  have hnd : img.Nodup := by
    have haux : ∀ (xs : List Nat), xs.Nodup → (∀ j ∈ xs, j < 7) → (xs.map p).Nodup := by
      intro xs; induction xs with
      | nil => intro _ _; simp
      | cons x rest ih =>
        intro hnd' hlt
        simp only [List.map_cons, List.nodup_cons]
        have hnot := (List.nodup_cons.mp hnd').1
        refine ⟨fun hm => ?_, ih (List.nodup_cons.mp hnd').2 (fun r hr => hlt r (List.mem_cons_of_mem x hr))⟩
        obtain ⟨y, hy, he⟩ := List.mem_map.mp hm
        have := hp.2 y x (hlt y (List.mem_cons_of_mem x hy)) (hlt x List.mem_cons_self) he
        exact hnot (this ▸ hy)
    exact haux [0, 1, 2, 3, 4, 5, 6] (by decide) (by decide)
  have hsub : ∀ x ∈ img, x ∈ ([0, 1, 2, 3, 4, 5, 6] : List Nat) := fun x hx => by
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
    have hj7 : j < 7 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hj; omega
    have := hp.1 j hj7
    simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
  intro k hk
  have hk_mem : k ∈ ([0, 1, 2, 3, 4, 5, 6] : List Nat) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
  have hlen : img.length = ([0, 1, 2, 3, 4, 5, 6] : List Nat).length := by simp [img]
  have hk_img : k ∈ img := by
    apply Classical.byContradiction; intro hnk
    have hsub' : ∀ x ∈ img, x ∈ ([0, 1, 2, 3, 4, 5, 6] : List Nat).erase k := fun x hx =>
      (List.mem_erase_of_ne (fun (e : x = k) => hnk (e ▸ hx))).mpr (hsub x hx)
    have hlen_le : ∀ (xs ys : List Nat), xs.Nodup → (∀ x ∈ xs, x ∈ ys) → xs.length ≤ ys.length := by
      intro xs; induction xs with
      | nil => intro _ _ _; simp
      | cons x rest ih =>
        intro ys hnd' hs
        have h1 : x ∈ ys := hs x List.mem_cons_self
        have hr := ih (ys.erase x) (List.nodup_cons.mp hnd').2 (fun z hz =>
          (List.mem_erase_of_ne (fun (e : z = x) => (List.nodup_cons.mp hnd').1 (e ▸ hz))).mpr (hs z (List.mem_cons_of_mem x hz)))
        have he := List.length_erase_of_mem h1
        have hpos : 0 < ys.length := List.length_pos_of_mem h1
        simp only [List.length_cons] at *; omega
    have := hlen_le img (([0, 1, 2, 3, 4, 5, 6] : List Nat).erase k) hnd hsub'
    have he := List.length_erase_of_mem hk_mem
    have h7 : ([0, 1, 2, 3, 4, 5, 6] : List Nat).length = 7 := rfl
    omega
  obtain ⟨j, hj, hjp⟩ := List.mem_map.mp hk_img
  exact ⟨j, by simp only [List.mem_cons, List.not_mem_nil, or_false] at hj; omega, hjp⟩

-- ============================================================
-- Structural invariance under permMask7
-- ============================================================

theorem permMask7_lt_128 (p : Nat → Nat) (hp : isPerm7 p) (m : Nat) :
    permMask7 p m < 128 := by
  have haux : ∀ (xs : List Nat) (acc : Nat), acc < 128 → (∀ j ∈ xs, j < 7) →
      xs.foldl (fun a j => if m &&& (1 <<< j) != 0 then a ||| (1 <<< p j) else a) acc < 128 := by
    intro xs; induction xs with
    | nil => intro acc hacc _; exact hacc
    | cons j rest ih =>
      intro acc hacc hlt
      simp only [List.foldl_cons]
      refine ih _ ?_ (fun r hr => hlt r (List.mem_cons_of_mem j hr))
      split
      · have hpj := hp.1 j (hlt j List.mem_cons_self)
        have hpow : 1 <<< p j < 2 ^ 7 := by
          rw [Nat.shiftLeft_eq, Nat.one_mul]
          exact Nat.pow_lt_pow_right (by decide) hpj
        exact Nat.or_lt_two_pow hacc hpow
      · exact hacc
  exact haux [0, 1, 2, 3, 4, 5, 6] 0 (by decide) (by decide)

theorem permMask7_inj (p : Nat → Nat) (hp : isPerm7 p) (a b : Nat)
    (ha : a < 128) (hb : b < 128) (he : permMask7 p a = permMask7 p b) : a = b := by
  apply Nat.eq_of_testBit_eq; intro k
  by_cases hk : k < 7
  · rw [← permMask7_testBit_at p hp a k hk, ← permMask7_testBit_at p hp b k hk, he]
  · have hge : ∀ m, m < 128 → m.testBit k = false := fun m hm =>
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hm (by have := Nat.pow_le_pow_right (n := 2) (by decide) (by omega : 7 ≤ k); omega))
    rw [hge a ha, hge b hb]

theorem permMask7_zero (p : Nat → Nat) : permMask7 p 0 = 0 := by
  unfold permMask7; simp

theorem permMask7_127 (p : Nat → Nat) (hp : isPerm7 p) : permMask7 p 127 = 127 := by
  apply Nat.eq_of_testBit_eq; intro k
  by_cases hk : k < 7
  · obtain ⟨j, hj, hjp⟩ := isPerm7_surj p hp k hk
    rw [← hjp, permMask7_testBit_at p hp 127 j hj]
    have hc : (List.range 7).all (fun r => (127 : Nat).testBit r) = true := by decide
    simp only [List.all_eq_true, List.mem_range] at hc
    rw [hc j hj, hc (p j) (hp.1 j hj)]
  · rw [permMask7_testBit_ge p hp 127 k (by omega)]
    exact (Nat.testBit_lt_two_pow (by have := Nat.pow_le_pow_right (n := 2) (by decide) (by omega : 7 ≤ k); omega)).symm

theorem permMask7_mem_b7 (p : Nat → Nat) (hp : isPerm7 p) {x : Nat} (hx1 : 1 ≤ x) (hx2 : x ≤ 126) :
    1 ≤ permMask7 p x ∧ permMask7 p x ≤ 126 := by
  have hlt := permMask7_lt_128 p hp x
  have hne0 : permMask7 p x ≠ 0 := fun e => by
    have := permMask7_inj p hp x 0 (by omega) (by decide) (e.trans (permMask7_zero p).symm)
    omega
  have hne127 : permMask7 p x ≠ 127 := fun e => by
    have := permMask7_inj p hp x 127 (by omega) (by decide) (e.trans (permMask7_127 p hp).symm)
    omega
  omega

theorem permMask7_isSub (p : Nat → Nat) (hp : isPerm7 p) (a b : Nat) (ha : a < 128) (_hb : b < 128) :
    isSub (permMask7 p a) (permMask7 p b) = isSub a b := by
  have hiff : ∀ u v, isSub u v = true ↔ ∀ k, u.testBit k = true → v.testBit k = true := fun u v => by
    rw [isSub_iff_and]; constructor
    · intro h k hu; have := congrArg (fun t => t.testBit k) h; rw [Nat.testBit_and, hu, Bool.true_and] at this; exact this
    · intro h; apply Nat.eq_of_testBit_eq; intro k; rw [Nat.testBit_and]; cases hu : u.testBit k; rfl; simp [h k hu]
  cases h1 : isSub (permMask7 p a) (permMask7 p b) <;> cases h2 : isSub a b
  · rfl
  · exfalso
    have : isSub (permMask7 p a) (permMask7 p b) = true := (hiff _ _).mpr fun k hpa => by
      by_cases hk : k < 7
      · obtain ⟨j, hj, hjp⟩ := isPerm7_surj p hp k hk
        rw [← hjp, permMask7_testBit_at p hp a j hj] at hpa
        rw [← hjp, permMask7_testBit_at p hp b j hj]
        exact (hiff a b).mp h2 j hpa
      · rw [permMask7_testBit_ge p hp a k (by omega)] at hpa; cases hpa
    rw [h1] at this; cases this
  · exfalso
    have : isSub a b = true := (hiff _ _).mpr fun k hak => by
      by_cases hk : k < 7
      · rw [← permMask7_testBit_at p hp a k hk] at hak
        rw [← permMask7_testBit_at p hp b k hk]
        exact (hiff _ _).mp h1 (p k) hak
      · have := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha (by have := Nat.pow_le_pow_right (n := 2) (by decide) (by omega : 7 ≤ k); omega))
        rw [this] at hak; cases hak
    rw [h2] at this; cases this
  · rfl

theorem permMask7_isLt (p : Nat → Nat) (hp : isPerm7 p) (a b : Nat) (ha : a < 128) (hb : b < 128) :
    isLt (permMask7 p a) (permMask7 p b) = isLt a b := by
  simp only [isLt, permMask7_isSub p hp a b ha hb]
  by_cases he : a = b
  · subst he; simp
  · have hne : permMask7 p a ≠ permMask7 p b := fun h => he (permMask7_inj p hp a b ha hb h)
    simp [bne_iff_ne.mpr he, bne_iff_ne.mpr hne]

theorem permMask7_isComp (p : Nat → Nat) (hp : isPerm7 p) (a b : Nat) (ha : a < 128) (hb : b < 128) :
    isComp (permMask7 p a) (permMask7 p b) = isComp a b := by
  simp only [isComp, permMask7_isSub p hp a b ha hb, permMask7_isSub p hp b a hb ha]

private theorem sum_perm_eq (f : Nat → Nat) (p : Nat → Nat) (hp : isPerm7 p) :
    (([0, 1, 2, 3, 4, 5, 6] : List Nat).map (fun j => f (p j))).sum =
    (([0, 1, 2, 3, 4, 5, 6] : List Nat).map f).sum := by
  have hrm : ∀ (xs : List Nat) (a : Nat), a ∈ xs →
      (xs.map f).sum = f a + ((xs.erase a).map f).sum := by
    intro xs; induction xs with
    | nil => intro _ h; cases h
    | cons x rest ih =>
      intro a ha
      by_cases hxa : x = a
      · subst hxa; simp [List.erase_cons_head]
      · have hne : (x == a) = false := beq_false_of_ne hxa
        have ha' : a ∈ rest := (List.mem_cons.mp ha).resolve_left (Ne.symm hxa)
        simp only [List.map_cons, List.sum_cons, List.erase_cons, hne, Bool.false_eq_true, ite_false, ih a ha']; omega
  have hle : ∀ (xs ys : List Nat), xs.Nodup → (∀ x ∈ xs, x ∈ ys) →
      (xs.map f).sum ≤ (ys.map f).sum := by
    intro xs; induction xs with
    | nil => intro _ _ _; simp
    | cons x rest ih =>
      intro ys hnd hs
      have hx : x ∈ ys := hs x List.mem_cons_self
      have hr := ih (ys.erase x) (List.nodup_cons.mp hnd).2 (fun z hz =>
        (List.mem_erase_of_ne (fun (e : z = x) => (List.nodup_cons.mp hnd).1 (e ▸ hz))).mpr (hs z (List.mem_cons_of_mem x hz)))
      rw [hrm ys x hx]; simp only [List.map_cons, List.sum_cons]; omega
  let img := ([0, 1, 2, 3, 4, 5, 6] : List Nat).map p
  have hnd_img : img.Nodup := by
    have haux : ∀ (xs : List Nat), xs.Nodup → (∀ j ∈ xs, j < 7) → (xs.map p).Nodup := by
      intro xs; induction xs with
      | nil => intro _ _; simp
      | cons x rest ih =>
        intro hnd' hlt
        simp only [List.map_cons, List.nodup_cons]
        refine ⟨fun hm => ?_, ih (List.nodup_cons.mp hnd').2 (fun r hr => hlt r (List.mem_cons_of_mem x hr))⟩
        obtain ⟨y, hy, he⟩ := List.mem_map.mp hm
        exact (List.nodup_cons.mp hnd').1 ((hp.2 y x (hlt y (List.mem_cons_of_mem x hy)) (hlt x List.mem_cons_self) he) ▸ hy)
    exact haux [0, 1, 2, 3, 4, 5, 6] (by decide) (by decide)
  have h1 : (img.map f).sum ≤ (([0, 1, 2, 3, 4, 5, 6] : List Nat).map f).sum :=
    hle img [0, 1, 2, 3, 4, 5, 6] hnd_img (fun x hx => by
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
      have hj7 : j < 7 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hj; omega
      have := hp.1 j hj7; simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
  have h2 : (([0, 1, 2, 3, 4, 5, 6] : List Nat).map f).sum ≤ (img.map f).sum :=
    hle [0, 1, 2, 3, 4, 5, 6] img (by decide) (fun k hk => by
      have hk7 : k < 7 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hk; omega
      obtain ⟨j, hj, hjp⟩ := isPerm7_surj p hp k hk7
      exact List.mem_map.mpr ⟨j, by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega, hjp⟩)
  have hmapeq : img.map f = ([0, 1, 2, 3, 4, 5, 6] : List Nat).map (fun j => f (p j)) := by
    simp [img]
  rw [← hmapeq]; omega

theorem permMask7_popCount7 (p : Nat → Nat) (hp : isPerm7 p) (m : Nat) :
    popCount7 (permMask7 p m) = popCount7 m := by
  have hpc : ∀ x, popCount7 x = ([0, 1, 2, 3, 4, 5, 6].map (fun k => if x.testBit k then 1 else 0)).sum := fun x => by
    have hbit : ∀ k, x.testBit k = (x &&& (1 <<< k) != 0) := fun k => by
      rw [Nat.shiftLeft_eq, Nat.one_mul]
      cases htb : x.testBit k
      · have hz : x &&& 2 ^ k = 0 := by
          apply Nat.eq_of_testBit_eq; intro r
          rw [Nat.testBit_and, Nat.zero_testBit]
          by_cases hr : r = k; subst hr; simp [htb]; rw [Nat.testBit_two_pow_of_ne (Ne.symm hr), Bool.and_false]
        simp [hz]
      · have hne : x &&& 2 ^ k ≠ 0 := fun hz => by
          have := congrArg (fun t => t.testBit k) hz
          rw [Nat.testBit_and, htb, Nat.testBit_two_pow_self] at this; simp at this
        simp [bne_iff_ne.mpr hne]
    simp only [popCount7, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hbit, Nat.add_zero]
    simp only [show (1 <<< 0) = 1 from rfl, show (1 <<< 1) = 2 from rfl, show (1 <<< 2) = 4 from rfl,
               show (1 <<< 3) = 8 from rfl, show (1 <<< 4) = 16 from rfl, show (1 <<< 5) = 32 from rfl,
               show (1 <<< 6) = 64 from rfl, bne_iff_ne, ne_eq, ite_not]
    cases (x &&& 1 == 0) <;> cases (x &&& 2 == 0) <;> cases (x &&& 4 == 0) <;> cases (x &&& 8 == 0) <;>
      cases (x &&& 16 == 0) <;> cases (x &&& 32 == 0) <;> cases (x &&& 64 == 0) <;> simp_all [Nat.add_assoc]
  rw [hpc (permMask7 p m), hpc m, ← sum_perm_eq (fun k => if (permMask7 p m).testBit k then 1 else 0) p hp]
  congr 1; apply List.map_congr_left; intro j hj
  have hj7 : j < 7 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hj; omega
  rw [permMask7_testBit_at p hp m j hj7]

theorem permMask7_w7 (p : Nat → Nat) (hp : isPerm7 p) (m : Nat) :
    w7 (permMask7 p m) = w7 m := by
  simp only [w7, permMask7_popCount7 p hp m]

theorem sumW7_map_permMask7 (p : Nat → Nat) (hp : isPerm7 p) (xs : List Nat) :
    sumW7 (xs.map (permMask7 p)) = sumW7 xs := by
  induction xs with
  | nil => simp [sumW7]
  | cons x rest ih => simp [sumW7, permMask7_w7 p hp x, ih]

theorem map_nodup_of_inj {α β : Type} {xs : List α} {f : α → β} (hnd : xs.Nodup)
    (hinj : ∀ a ∈ xs, ∀ b ∈ xs, f a = f b → a = b) : (xs.map f).Nodup := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
    simp only [List.map_cons, List.nodup_cons]
    refine ⟨fun hm => ?_, ih (List.nodup_cons.mp hnd).2 (fun a ha b hb => hinj a (List.mem_cons_of_mem x ha) b (List.mem_cons_of_mem x hb))⟩
    obtain ⟨y, hy, he⟩ := List.mem_map.mp hm
    exact (List.nodup_cons.mp hnd).1 ((hinj y (List.mem_cons_of_mem x hy) x List.mem_cons_self he) ▸ hy)

theorem isFishburnProp_perm7 (p : Nat → Nat) (hp : isPerm7 p) (F : List Nat)
    (hbnd : ∀ x ∈ F, x < 128) (hfb : isFishburnProp F) : isFishburnProp (F.map (permMask7 p)) := by
  intro a ha b hb
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ha
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hb
  rcases hfb u hu v hv with hl | hr
  · left; intro w hw hlt
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hw
    rw [permMask7_isLt p hp u t (hbnd u hu) (hbnd t ht)] at hlt
    rw [permMask7_isLt p hp v t (hbnd v hv) (hbnd t ht)]
    exact hl t ht hlt
  · right; intro w hw hlt
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hw
    rw [permMask7_isLt p hp v t (hbnd v hv) (hbnd t ht)] at hlt
    rw [permMask7_isLt p hp u t (hbnd u hu) (hbnd t ht)]
    exact hr t ht hlt

theorem isAntichainProp_perm7 (p : Nat → Nat) (hp : isPerm7 p) (A : List Nat)
    (hbnd : ∀ x ∈ A, x < 128) (hac : isAntichainProp A) : isAntichainProp (A.map (permMask7 p)) := by
  intro a ha b hb hne
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ha
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hb
  rw [permMask7_isComp p hp u v (hbnd u hu) (hbnd v hv)]
  exact hac u hu v hv (fun e => hne (e ▸ rfl))

-- ============================================================
-- Canonicalization: map ANY A < B in B_7 to ([|A|], [|B|])
-- ============================================================

def canonPerm7 (A B : Nat) : Nat → Nat :=
  let gA := ([0, 1, 2, 3, 4, 5, 6] : List Nat).filter (fun k => A.testBit k)
  let gBA := ([0, 1, 2, 3, 4, 5, 6] : List Nat).filter (fun k => !A.testBit k && B.testBit k)
  let gOut := ([0, 1, 2, 3, 4, 5, 6] : List Nat).filter (fun k => !B.testBit k)
  let ord := gA ++ gBA ++ gOut
  fun k => ord.idxOf k

theorem canonPerm7_isPerm7_and_maps (A B : Nat) (hA : 1 ≤ A ∧ A ≤ 126) (hB : 1 ≤ B ∧ B ≤ 126)
    (hlt : isLt A B = true) :
    let p := canonPerm7 A B
    isPerm7 p ∧
    permMask7 p A = (1 <<< popCount7 A) - 1 ∧
    permMask7 p B = (1 <<< popCount7 B) - 1 := by
  have _ := hA
  have _ := hB
  let gA := ([0, 1, 2, 3, 4, 5, 6] : List Nat).filter (fun k => A.testBit k)
  let gBA := ([0, 1, 2, 3, 4, 5, 6] : List Nat).filter (fun k => !A.testBit k && B.testBit k)
  let gOut := ([0, 1, 2, 3, 4, 5, 6] : List Nat).filter (fun k => !B.testBit k)
  let ord := gA ++ gBA ++ gOut
  have hsubAB : ∀ k, A.testBit k = true → B.testBit k = true := fun k hka => by
    have hand := (isSub_iff_and A B).mp (Bool.and_eq_true _ _ |>.mp hlt).2
    have := congrArg (fun t => t.testBit k) hand
    rw [Nat.testBit_and, hka, Bool.true_and] at this; exact this
  have hord_mem : ∀ k < 7, k ∈ ord := fun k hk => by
    have hk' : k ∈ ([0, 1, 2, 3, 4, 5, 6] : List Nat) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
    cases hka : A.testBit k
    · cases hkb : B.testBit k
      · exact List.mem_append_right _ (List.mem_filter.mpr ⟨hk', by simp [hkb]⟩)
      · exact List.mem_append_left _ (List.mem_append_right _ (List.mem_filter.mpr ⟨hk', by simp [hka, hkb]⟩))
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_filter.mpr ⟨hk', hka⟩))
  have hnd_7 : ([0, 1, 2, 3, 4, 5, 6] : List Nat).Nodup := by decide
  have hord_nd : ord.Nodup := by
    have hd1 : ∀ x ∈ gA, ∀ y ∈ gBA, x ≠ y := fun x hx y hy e => by
      subst e; have h1 := (List.mem_filter.mp hx).2; have h2 := (List.mem_filter.mp hy).2; simp [h1] at h2
    have hd2 : ∀ x ∈ gA ++ gBA, ∀ y ∈ gOut, x ≠ y := fun x hx y hy e => by
      subst e; have h2 := (List.mem_filter.mp hy).2
      rcases List.mem_append.mp hx with hA' | hBA'
      · have h1 := hsubAB x (List.mem_filter.mp hA').2; simp [h1] at h2
      · have h1 := (Bool.and_eq_true _ _ |>.mp (List.mem_filter.mp hBA').2).2; simp [h1] at h2
    exact List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨hnd_7.filter _, hnd_7.filter _, hd1⟩, hnd_7.filter _, hd2⟩
  have hlen_le_gen : ∀ (xs ys : List Nat), xs.Nodup → (∀ x ∈ xs, x ∈ ys) → xs.length ≤ ys.length := by
    intro xs; induction xs with
    | nil => intro _ _ _; simp
    | cons x rest ih =>
      intro ys hnd' hs
      have h1 : x ∈ ys := hs x List.mem_cons_self
      have hr := ih (ys.erase x) (List.nodup_cons.mp hnd').2 (fun z hz =>
        (List.mem_erase_of_ne (fun (e : z = x) => (List.nodup_cons.mp hnd').1 (e ▸ hz))).mpr (hs z (List.mem_cons_of_mem x hz)))
      have he := List.length_erase_of_mem h1
      have hpos : 0 < ys.length := List.length_pos_of_mem h1
      simp only [List.length_cons] at *; omega
  have hord_len : ord.length = 7 := by
    have hle1 : ord.length ≤ 7 := by
      have hsub7 : ∀ x ∈ ord, x ∈ ([0, 1, 2, 3, 4, 5, 6] : List Nat) := fun x hx => by
        rcases List.mem_append.mp hx with h1 | h2
        · rcases List.mem_append.mp h1 with hA' | hBA'
          · exact (List.mem_filter.mp hA').1
          · exact (List.mem_filter.mp hBA').1
        · exact (List.mem_filter.mp h2).1
      exact hlen_le_gen ord [0, 1, 2, 3, 4, 5, 6] hord_nd hsub7
    have hle2 : 7 ≤ ord.length :=
      hlen_le_gen [0, 1, 2, 3, 4, 5, 6] ord hnd_7 (fun k hk => hord_mem k (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hk; omega))
    omega
  have hp_lt : ∀ k, k < 7 → ord.idxOf k < 7 := fun k hk => by
    rw [← hord_len]; exact List.idxOf_lt_length_of_mem (hord_mem k hk)
  have hp_inj : ∀ x y, x < 7 → y < 7 → ord.idxOf x = ord.idxOf y → x = y := fun x y hx hy he => by
    have hx' := List.idxOf_lt_length_of_mem (hord_mem x hx)
    have hy' := List.idxOf_lt_length_of_mem (hord_mem y hy)
    have h1 : ord[ord.idxOf x]'hx' = x := List.getElem_idxOf hx'
    have h2 : ord[ord.idxOf y]'hy' = y := List.getElem_idxOf hy'
    rw [← h1, ← h2]; congr 1
  have hp : isPerm7 (canonPerm7 A B) := ⟨hp_lt, hp_inj⟩
  have hpc_eq : ∀ m, popCount7 m = (([0, 1, 2, 3, 4, 5, 6] : List Nat).filter (fun k => m.testBit k)).length := fun m => by
    have hbit : ∀ k, m.testBit k = (m &&& (1 <<< k) != 0) := fun k => by
      rw [Nat.shiftLeft_eq, Nat.one_mul]
      cases htb : m.testBit k
      · have hz : m &&& 2 ^ k = 0 := by
          apply Nat.eq_of_testBit_eq; intro r
          rw [Nat.testBit_and, Nat.zero_testBit]
          by_cases hr : r = k; subst hr; simp [htb]; rw [Nat.testBit_two_pow_of_ne (Ne.symm hr), Bool.and_false]
        simp [hz]
      · have hne : m &&& 2 ^ k ≠ 0 := fun hz => by
          have := congrArg (fun t => t.testBit k) hz
          rw [Nat.testBit_and, htb, Nat.testBit_two_pow_self] at this; simp at this
        simp [bne_iff_ne.mpr hne]
    simp only [popCount7, List.filter_cons, List.filter_nil, hbit]
    cases (m &&& (1 <<< 0) != 0) <;> cases (m &&& (1 <<< 1) != 0) <;> cases (m &&& (1 <<< 2) != 0) <;>
      cases (m &&& (1 <<< 3) != 0) <;> cases (m &&& (1 <<< 4) != 0) <;> cases (m &&& (1 <<< 5) != 0) <;>
      cases (m &&& (1 <<< 6) != 0) <;> decide
  have hidx_get : ∀ i (hi : i < ord.length), ord.idxOf (ord[i]'hi) = i := fun i hi =>
    List.Nodup.idxOf_getElem hord_nd i hi
  have hidx_append_left : ∀ (xs ys : List Nat) (x : Nat), x ∈ xs → (xs ++ ys).idxOf x = xs.idxOf x := by
    intro xs; induction xs with
    | nil => intro _ _ h; cases h
    | cons a rest ih =>
      intro ys x hx
      simp only [List.cons_append, List.idxOf_cons]
      by_cases hax : a = x
      · subst hax; simp
      · have hne : (a == x) = false := beq_false_of_ne hax
        simp only [hne, Bool.false_eq_true, ite_false]
        have hx' : x ∈ rest := (List.mem_cons.mp hx).resolve_left (Ne.symm hax)
        rw [ih ys x hx']
  have hmapA : permMask7 (canonPerm7 A B) A = (1 <<< popCount7 A) - 1 := by
    apply Nat.eq_of_testBit_eq; intro k
    have hlenA : gA.length = popCount7 A := (hpc_eq A).symm
    by_cases hk : k < 7
    · have hk_ord : k < ord.length := by omega
      have hidx := hidx_get k hk_ord
      have hval : (canonPerm7 A B) (ord[k]'hk_ord) = k := hidx
      have hlt7 : ord[k]'hk_ord < 7 := by
        have hm := List.getElem_mem hk_ord
        rcases List.mem_append.mp hm with h1 | h2
        · rcases List.mem_append.mp h1 with hA' | hBA'
          · have := (List.mem_filter.mp hA').1; simp only [List.mem_cons, List.not_mem_nil, or_false] at this; omega
          · have := (List.mem_filter.mp hBA').1; simp only [List.mem_cons, List.not_mem_nil, or_false] at this; omega
        · have := (List.mem_filter.mp h2).1; simp only [List.mem_cons, List.not_mem_nil, or_false] at this; omega
      rw [← hval, permMask7_testBit_at _ hp A _ hlt7, hval]
      have hpow_tb : ((1 <<< popCount7 A) - 1).testBit k = decide (k < popCount7 A) := by
        rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one]
      rw [hpow_tb]
      by_cases hka : k < popCount7 A
      · simp only [hka, decide_true]
        have hm : ord[k]'hk_ord ∈ gA := by
          have : ord[k]'hk_ord = gA[k]'(by omega) := by
            simp only [ord, List.getElem_append_left (show k < (gA ++ gBA).length by simp [List.length_append]; omega),
                       List.getElem_append_left (show k < gA.length by omega)]
          rw [this]; exact List.getElem_mem _
        exact (List.mem_filter.mp hm).2
      · simp only [hka, decide_false]
        cases htb : A.testBit (ord[k]'hk_ord)
        · rfl
        · exfalso
          have hm : ord[k]'hk_ord ∈ gA := List.mem_filter.mpr ⟨by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega, htb⟩
          have hiA := List.idxOf_lt_length_of_mem hm
          have hge : ord.idxOf (ord[k]'hk_ord) < gA.length := by
            have heq : ord.idxOf (ord[k]'hk_ord) = gA.idxOf (ord[k]'hk_ord) := by
              show (gA ++ gBA ++ gOut).idxOf _ = gA.idxOf _
              rw [hidx_append_left (gA ++ gBA) gOut _ (List.mem_append_left _ hm), hidx_append_left gA gBA _ hm]
            omega
          omega
    · rw [permMask7_testBit_ge _ hp A k (by omega)]
      have hpow_tb : ((1 <<< popCount7 A) - 1).testBit k = decide (k < popCount7 A) := by
        rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one]
      have hpc7 : popCount7 A ≤ 7 := by
        have := hpc_eq A; have hsub := List.length_filter_le (fun j => A.testBit j) [0,1,2,3,4,5,6]
        have h7 : ([0, 1, 2, 3, 4, 5, 6] : List Nat).length = 7 := rfl; omega
      rw [hpow_tb]; simp [show ¬(k < popCount7 A) from by omega]
  have hmapB : permMask7 (canonPerm7 A B) B = (1 <<< popCount7 B) - 1 := by
    apply Nat.eq_of_testBit_eq; intro k
    have hlenAB : (gA ++ gBA).length = popCount7 B := by
      have heq_f : ∀ x, x ∈ ([0, 1, 2, 3, 4, 5, 6] : List Nat) → (x ∈ gA ++ gBA ↔ x ∈ ([0, 1, 2, 3, 4, 5, 6] : List Nat).filter (fun j => B.testBit j)) := by
        intro x hx; constructor
        · intro h; rcases List.mem_append.mp h with h1 | h2
          · exact List.mem_filter.mpr ⟨hx, hsubAB x (List.mem_filter.mp h1).2⟩
          · exact List.mem_filter.mpr ⟨hx, (Bool.and_eq_true _ _ |>.mp (List.mem_filter.mp h2).2).2⟩
        · intro h; have hxb := (List.mem_filter.mp h).2
          cases hxa : A.testBit x
          · exact List.mem_append_right _ (List.mem_filter.mpr ⟨hx, by simp [hxa, hxb]⟩)
          · exact List.mem_append_left _ (List.mem_filter.mpr ⟨hx, hxa⟩)
      have hnd1 : (gA ++ gBA).Nodup := List.nodup_append.mpr ⟨hnd_7.filter _, hnd_7.filter _,
        fun x hx y hy e => by subst e; have h1 := (List.mem_filter.mp hx).2; have h2 := (List.mem_filter.mp hy).2; simp [h1] at h2⟩
      have hnd2 : (([0, 1, 2, 3, 4, 5, 6] : List Nat).filter (fun j => B.testBit j)).Nodup := hnd_7.filter _
      have h1 := hlen_le_gen (gA ++ gBA) _ hnd1 (fun x hx => (heq_f x (by rcases List.mem_append.mp hx with hA'|hBA' <;> exact (List.mem_filter.mp ‹_›).1)).mp hx)
      have h2 := hlen_le_gen _ (gA ++ gBA) hnd2 (fun x hx => (heq_f x (List.mem_filter.mp hx).1).mpr hx)
      have h3 := hpc_eq B; omega
    by_cases hk : k < 7
    · have hk_ord : k < ord.length := by omega
      have hidx := hidx_get k hk_ord
      have hval : (canonPerm7 A B) (ord[k]'hk_ord) = k := hidx
      have hlt7 : ord[k]'hk_ord < 7 := by
        have hm := List.getElem_mem hk_ord
        rcases List.mem_append.mp hm with h1 | h2
        · rcases List.mem_append.mp h1 with hA' | hBA'
          · have := (List.mem_filter.mp hA').1; simp only [List.mem_cons, List.not_mem_nil, or_false] at this; omega
          · have := (List.mem_filter.mp hBA').1; simp only [List.mem_cons, List.not_mem_nil, or_false] at this; omega
        · have := (List.mem_filter.mp h2).1; simp only [List.mem_cons, List.not_mem_nil, or_false] at this; omega
      rw [← hval, permMask7_testBit_at _ hp B _ hlt7, hval]
      have hpow_tb : ((1 <<< popCount7 B) - 1).testBit k = decide (k < popCount7 B) := by
        rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one]
      rw [hpow_tb]
      by_cases hkb : k < popCount7 B
      · simp only [hkb, decide_true]
        have hm : ord[k]'hk_ord ∈ gA ++ gBA := by
          have : ord[k]'hk_ord = (gA ++ gBA)[k]'(by omega) := by
            simp only [ord, List.getElem_append_left (show k < (gA ++ gBA).length by omega)]
          rw [this]; exact List.getElem_mem _
        rcases List.mem_append.mp hm with hA' | hBA'
        · exact hsubAB _ (List.mem_filter.mp hA').2
        · exact (Bool.and_eq_true _ _ |>.mp (List.mem_filter.mp hBA').2).2
      · simp only [hkb, decide_false]
        cases htb : B.testBit (ord[k]'hk_ord)
        · rfl
        · exfalso
          have hm : ord[k]'hk_ord ∈ gA ++ gBA := by
            have hk7' : ord[k]'hk_ord ∈ ([0, 1, 2, 3, 4, 5, 6] : List Nat) := by
              simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
            cases hta : A.testBit (ord[k]'hk_ord)
            · exact List.mem_append_right _ (List.mem_filter.mpr ⟨hk7', by simp [hta, htb]⟩)
            · exact List.mem_append_left _ (List.mem_filter.mpr ⟨hk7', hta⟩)
          have hiAB := List.idxOf_lt_length_of_mem hm
          have hge : ord.idxOf (ord[k]'hk_ord) < (gA ++ gBA).length := by
            have heq : ord.idxOf (ord[k]'hk_ord) = (gA ++ gBA).idxOf (ord[k]'hk_ord) :=
              hidx_append_left (gA ++ gBA) gOut _ hm
            omega
          omega
    · rw [permMask7_testBit_ge _ hp B k (by omega)]
      have hpow_tb : ((1 <<< popCount7 B) - 1).testBit k = decide (k < popCount7 B) := by
        rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one]
      have hpc7 : popCount7 B ≤ 7 := by
        have := hpc_eq B; have hsub := List.length_filter_le (fun j => B.testBit j) [0,1,2,3,4,5,6]
        have h7 : ([0, 1, 2, 3, 4, 5, 6] : List Nat).length = 7 := rfl; omega
      rw [hpow_tb]; simp [show ¬(k < popCount7 B) from by omega]
  exact ⟨hp, hmapA, hmapB⟩

end R4Exact

#print axioms R4Exact.permMask7_isSub
#print axioms R4Exact.permMask7_isLt
#print axioms R4Exact.sumW7_map_permMask7
#print axioms R4Exact.isFishburnProp_perm7
#print axioms R4Exact.canonPerm7_isPerm7_and_maps
