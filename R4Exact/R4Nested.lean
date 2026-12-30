/-
  R4Nested.lean - Complete unconditional zero-Mathlib Lean 4.37.1 proof of
  the 2D-LYM nested-upset grid theorem on C_{s+1} x B_{7-s} (s = 0..5):

    `lym_nested_grid`: for any s in 0..5 and any antichain A in B_7 (1..126)
    whose restriction to the first s bits lies in the (s+1) suffix masks
      {0, 2^s - 2^{s-1}, ..., 2^s - 1}:
      sumW7 A <= (if s = 0 then 105 else 15 * (8 - s)).
    Hence for any set S of s singletons in {0..s-1}:
      15 * s + sumW7 A <= 120   (for ALL 0 <= s <= 5)!

  Proof (exact double-counting over `allPerms (List.range (7 - s))`):
    1. `gridVal_cert`: exact 2D DP bound <= gridCap s (`by decide`).
    2. `gridVal_sound`: any strictly (i inc, j dec) chain meets the DP bound.
    3. `countSubset_allPerms`: for any t subset of xs, the number of permutations
       in `allPerms xs` whose prefix masks contain t is exactly |t|! * (|xs| - |t|)!.
    4. Double-counting yields:
         m! * sumW7 A = sum_{σ in allPerms} chainSum(σ) <= m! * gridCap s,
       so sumW7 A <= gridCap s.

  Zero Mathlib, zero `sorry`, zero `native_decide`, standard axioms only.
  Author: Jarett Dunn (@staccoverflow).
-/
import R4Core

namespace R4Exact

private def wk7n (r : Nat) : Nat :=
  match r with | 1 => 15 | 2 => 5 | 3 => 3 | 4 => 3 | 5 => 5 | 6 => 15 | _ => 0

def gridCap (s : Nat) : Nat :=
  if s == 0 then 105 else 15 * (8 - s)

-- Exact 2D grid DP (structurally recursive on `fuel`)
-- Allows i in [s - (a - 1) .. s] and j in [0 .. b - 1], with a + b <= fuel.
private def gridVal (s m : Nat) : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | _, 0, _ => 0
  | _, _, 0 => 0
  | f + 1, a + 1, b + 1 =>
    Nat.max (wk7n (s - a + b) * M2ExactRamsey.choose m b + gridVal s m f a b)
            (Nat.max (gridVal s m f a (b + 1)) (gridVal s m f (a + 1) b))

private theorem gridVal_cert :
    (List.range 6).all (fun s =>
      decide (gridVal s (7 - s) 15 (s + 1) (7 - s + 1) ≤ gridCap s)) = true := by
  decide

private theorem gridVal_sound (s m : Nat) :
    ∀ (f : Nat) (pts : List (Nat × Nat)) (a b : Nat),
      a + b ≤ f →
      (∀ p ∈ pts, p.1 ≤ s ∧ p.2 ≤ m) →
      pts.Pairwise (fun x y => x.1 < y.1 ∧ y.2 < x.2) →
      (∀ p ∈ pts, s + 1 - a ≤ p.1 ∧ p.2 < b) →
      (pts.map (fun p => wk7n (p.1 + p.2) * M2ExactRamsey.choose m p.2)).sum ≤ gridVal s m f a b := by
  intro f; induction f with
  | zero =>
    intro pts a b hfl _ _ hall
    cases pts with
    | nil => simp
    | cons p _ =>
      have := hall p List.mem_cons_self
      omega
  | succ f' ih =>
    intro pts a b hfl hbnd hinc hall
    cases pts with
    | nil => simp
    | cons p rest =>
      cases a with
      | zero =>
        have hpa := hall p List.mem_cons_self
        have hp := hbnd p List.mem_cons_self
        omega
      | succ a' =>
        cases b with
        | zero =>
          have hpa := hall p List.mem_cons_self
          omega
        | succ b' =>
          have hpa := hall p List.mem_cons_self
          have hp := hbnd p List.mem_cons_self
          have hpw := List.pairwise_cons.mp hinc
          simp only [gridVal]
          by_cases hia : s - a' < p.1
          · have hle := ih (p :: rest) a' (b' + 1) (by omega) hbnd hinc (fun q hq => by
              have hqa := hall q hq
              rcases List.mem_cons.mp hq with rfl | hq'
              · omega
              · have ⟨h1, h2⟩ := hpw.1 q hq'; omega)
            exact Nat.le_trans hle (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
          · by_cases hjb : p.2 < b'
            · have hle := ih (p :: rest) (a' + 1) b' (by omega) hbnd hinc (fun q hq => by
                have hqa := hall q hq
                rcases List.mem_cons.mp hq with rfl | hq'
                · omega
                · have ⟨h1, h2⟩ := hpw.1 q hq'; omega)
              exact Nat.le_trans hle (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
            · have hp1 : p.1 = s - a' := by omega
              have hp2 : p.2 = b' := by omega
              have hle := ih rest a' b' (by omega)
                (fun q hq => hbnd q (List.mem_cons_of_mem p hq)) hpw.2
                (fun q hq => by
                  have ⟨h1, h2⟩ := hpw.1 q hq
                  have := hbnd q (List.mem_cons_of_mem p hq)
                  omega)
              simp only [List.map_cons, List.sum_cons, hp1, hp2]
              exact Nat.le_trans (Nat.add_le_add_left hle _) (Nat.le_max_left _ _)

-- ============================================================
-- Prefix masks and exact double-counting over `allPerms`
-- ============================================================

private def maskOf (ks : List Nat) : Nat :=
  ks.foldl (fun acc b => acc ||| (1 <<< b)) 0

private theorem maskOf_testBit (ks : List Nat) (j : Nat) :
    (maskOf ks).testBit j = decide (j ∈ ks) := by
  have hgen : ∀ (zs : List Nat) (acc : Nat),
      (zs.foldl (fun a b => a ||| (1 <<< b)) acc).testBit j = (acc.testBit j || decide (j ∈ zs)) := by
    intro zs; induction zs with
    | nil => intro acc; simp
    | cons z rest ih =>
      intro acc
      simp only [List.foldl_cons, ih, Nat.testBit_or, M2ExactRamsey.testBit_one_shiftLeft,
        List.mem_cons]
      by_cases h1 : j = z
      · subst h1; simp
      · simp [h1, beq_false_of_ne h1]
  simpa [maskOf] using hgen ks 0

private theorem maskOf_length_popCount (ks : List Nat) (m : Nat)
    (hnd : ks.Nodup) (hlt : ∀ b ∈ ks, b < m) :
    M2ExactRamsey.popCount m (maskOf ks) = ks.length := by
  rw [M2ExactRamsey.popCount_eq_list_sum]
  have hgen : ∀ (ys zs : List Nat), ys.Nodup → zs.Nodup → (∀ b ∈ zs, b ∈ ys) →
      (ys.map (fun i => if decide (i ∈ zs) then 1 else 0)).sum = zs.length := by
    intro ys; induction ys with
    | nil =>
      intro zs _ _ hs
      cases zs with | nil => rfl | cons z _ => exact absurd (hs z List.mem_cons_self) (by simp)
    | cons y rest ih =>
      intro zs hndY hndZ hs
      have hnotY := (List.nodup_cons.mp hndY).1
      have hndY' := (List.nodup_cons.mp hndY).2
      simp only [List.map_cons, List.sum_cons]
      by_cases hy : y ∈ zs
      · have hih := ih (zs.erase y) hndY' (hndZ.erase y) (fun b hb => by
          have hb_ne := (List.Nodup.mem_erase_iff hndZ).mp hb |>.1
          have hb_z := (List.Nodup.mem_erase_iff hndZ).mp hb |>.2
          exact (List.mem_cons.mp (hs b hb_z)).resolve_left hb_ne)
        have hcongr : (rest.map (fun i => if decide (i ∈ zs) then 1 else 0)).sum =
            (rest.map (fun i => if decide (i ∈ zs.erase y) then 1 else 0)).sum := by
          congr 1; apply List.map_congr_left; intro i hi
          have hne : i ≠ y := fun e => hnotY (e ▸ hi)
          simp [List.mem_erase_of_ne hne]
        have hl := List.length_erase_of_mem hy
        have hpos := List.length_pos_of_mem hy
        simp only [hy, decide_true, ite_true, hcongr, hih]; omega
      · have hih := ih zs hndY' hndZ (fun b hb =>
          (List.mem_cons.mp (hs b hb)).resolve_left (fun e => hy (e ▸ hb)))
        simp only [hy, decide_false, Bool.false_eq_true, ite_false, Nat.zero_add, hih]
  have hcongr : ((List.range m).map (fun i => if (maskOf ks).testBit i then 1 else 0)).sum =
      ((List.range m).map (fun i => if decide (i ∈ ks) then 1 else 0)).sum := by
    congr 1; apply List.map_congr_left; intro i _
    simp [maskOf_testBit]
  rw [hcongr]
  exact hgen (List.range m) ks List.nodup_range hnd (fun b hb => List.mem_range.mpr (hlt b hb))

private def chainMasks (σ : List Nat) : List Nat :=
  (List.range (σ.length + 1)).map (fun k => maskOf (σ.take k))

private def allPerms : List Nat → List (List Nat)
  | [] => [[]]
  | x :: xs => (allPerms xs).flatMap (fun p => (List.range (p.length + 1)).map (fun k => p.take k ++ [x] ++ p.drop k))

private theorem allPerms_mem_length (xs p : List Nat) (hp : p ∈ allPerms xs) : p.length = xs.length := by
  induction xs generalizing p with
  | nil => simp [allPerms] at hp; subst hp; rfl
  | cons x rest ih =>
    simp only [allPerms, List.mem_flatMap, List.mem_map, List.mem_range] at hp
    obtain ⟨q, hq, k, hk, rfl⟩ := hp
    have hql := ih q hq
    simp only [List.length_append, List.length_take, List.length_drop, List.length_cons, List.length_nil]
    omega

private theorem allPerms_mem_iff (xs p : List Nat) (hp : p ∈ allPerms xs) : ∀ y, y ∈ p ↔ y ∈ xs := by
  induction xs generalizing p with
  | nil => simp [allPerms] at hp; subst hp; intro y; simp
  | cons a as ih =>
    simp only [allPerms, List.mem_flatMap, List.mem_map, List.mem_range] at hp
    obtain ⟨q, hq, j, _, rfl⟩ := hp
    have hq_iff := ih q hq
    intro y
    constructor
    · intro hy
      rcases List.mem_append.mp hy with h1 | h2
      · rcases List.mem_append.mp h1 with h1a | h1b
        · exact List.mem_cons_of_mem a ((hq_iff y).mp (List.mem_of_mem_take h1a))
        · simp at h1b; subst h1b; exact List.mem_cons_self
      · exact List.mem_cons_of_mem a ((hq_iff y).mp (List.mem_of_mem_drop h2))
    · intro hy
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact List.mem_append_left _ (List.mem_append_right _ (by simp))
      · have hsp : y ∈ q.take j ++ q.drop j := by rw [List.take_append_drop]; exact (hq_iff y).mpr hy'
        rcases List.mem_append.mp hsp with h1 | h2
        · exact List.mem_append_left _ (List.mem_append_left _ h1)
        · exact List.mem_append_right _ h2

private theorem list_nodup_length_eq (l1 l2 : List Nat) (h1 : l1.Nodup) (h2 : l2.Nodup)
    (he : ∀ b, b ∈ l1 ↔ b ∈ l2) : l1.length = l2.length := by
  induction l1 generalizing l2 with
  | nil =>
    cases l2 with | nil => rfl | cons a _ => exact absurd ((he a).mpr List.mem_cons_self) (by simp)
  | cons a rs ihr =>
    have ha2 : a ∈ l2 := (he a).mp List.mem_cons_self
    have hih' := ihr (l2.erase a) (List.nodup_cons.mp h1).2 (h2.erase a) (fun b => by
      constructor
      · intro hb; exact (List.mem_erase_of_ne (fun (e : b = a) => (List.nodup_cons.mp h1).1 (e ▸ hb))).mpr ((he b).mp (List.mem_cons_of_mem a hb))
      · intro hb; exact (List.mem_cons.mp ((he b).mpr (List.mem_of_mem_erase hb))).resolve_left ((List.Nodup.mem_erase_iff h2).mp hb).1)
    have her := List.length_erase_of_mem ha2; have hpos := List.length_pos_of_mem ha2
    simp only [List.length_cons]; omega

private theorem list_nodup_getElem_eq (xs : List Nat) (hnd : xs.Nodup) (i j : Nat)
    (hi : i < xs.length) (hj : j < xs.length) (he : xs[i]'hi = xs[j]'hj) : i = j := by
  induction xs generalizing i j with
  | nil => cases hi
  | cons a rest ih =>
    have hnot := (List.nodup_cons.mp hnd).1
    have hnd' := (List.nodup_cons.mp hnd).2
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j' =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at he
        exact absurd (he ▸ List.getElem_mem (show j' < rest.length by simp at hj; omega)) hnot
    | succ i' =>
      cases j with
      | zero =>
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at he
        exact absurd (he.symm ▸ List.getElem_mem (show i' < rest.length by simp at hi; omega)) hnot
      | succ j' =>
        simp only [List.getElem_cons_succ] at he
        exact congrArg (· + 1) (ih hnd' i' j' (by simp at hi; omega) (by simp at hj; omega) he)

private theorem allPerms_mem_nodup (xs p : List Nat) (hnd : xs.Nodup) (hp : p ∈ allPerms xs) : p.Nodup := by
  induction xs generalizing p with
  | nil => simp [allPerms] at hp; subst hp; exact List.nodup_nil
  | cons x rest ih =>
    have hx_not := (List.nodup_cons.mp hnd).1
    have hnd_r := (List.nodup_cons.mp hnd).2
    simp only [allPerms, List.mem_flatMap, List.mem_map, List.mem_range] at hp
    obtain ⟨q, hq, k, hk, rfl⟩ := hp
    have hq_nd := ih q hnd_r hq
    have hq_mem : ∀ y ∈ q, y ∈ rest := fun y hy => (allPerms_mem_iff rest q hq y).mp hy
    have hq_split : (q.take k ++ q.drop k).Nodup := by rwa [List.take_append_drop]
    have hsp := List.nodup_append.mp hq_split
    refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨hsp.1, (by simp : ([x] : List Nat).Nodup), fun a ha b hb e => by
      simp at hb; subst hb; subst e; exact hx_not (hq_mem a (List.mem_of_mem_take ha))⟩, hsp.2.1, fun a ha b hb e => ?_⟩
    subst e
    rcases List.mem_append.mp ha with h1 | h2
    · exact hsp.2.2 a h1 a hb rfl
    · simp at h2; subst h2; exact hx_not (hq_mem a (List.mem_of_mem_drop hb))

private theorem allPerms_length (xs : List Nat) : (allPerms xs).length = M2ExactRamsey.fact xs.length := by
  induction xs with
  | nil => simp [allPerms, M2ExactRamsey.fact]
  | cons x rest ih =>
    simp only [allPerms, List.length_cons, M2ExactRamsey.fact]
    have hlen : ∀ (ps : List (List Nat)), (∀ p ∈ ps, p.length = rest.length) →
        (ps.flatMap (fun p => (List.range (p.length + 1)).map (fun k => p.take k ++ [x] ++ p.drop k))).length =
        (rest.length + 1) * ps.length := by
      intro ps; induction ps with
      | nil => intro _; simp
      | cons p rs ihr =>
        intro hp
        simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_range,
          hp p List.mem_cons_self, ihr (fun q hq => hp q (List.mem_cons_of_mem p hq)), List.length_cons]
        rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
    rw [hlen _ (allPerms_mem_length rest), ih]

-- Exact double-counting count: number of perms σ in `allPerms xs` with `t ∈ chainMasks σ`
private def countMask (t : Nat) : List (List Nat) → Nat
  | [] => 0
  | σ :: rest => (if t ∈ chainMasks σ then 1 else 0) + countMask t rest

private theorem countMask_append (t : Nat) (a b : List (List Nat)) :
    countMask t (a ++ b) = countMask t a + countMask t b := by
  induction a with
  | nil => simp [countMask]
  | cons x rest ih => simp only [List.cons_append, countMask, ih]; omega

private theorem countMask_flatMap (t : Nat) (ps : List (List Nat)) (f : List Nat → List (List Nat)) :
    countMask t (ps.flatMap f) = (ps.map (fun p => countMask t (f p))).sum := by
  induction ps with
  | nil => simp [countMask]
  | cons p rest ih => simp [List.flatMap_cons, countMask_append, ih]

private theorem mem_chainMasks_iff_card (t : Nat) (p : List Nat) (hnd : p.Nodup)
    (ht_sub : ∀ b, t.testBit b = true → b ∈ p) :
    ∀ (j : Nat), j ≤ p.length →
      (t = maskOf (p.take j) ↔ (t ∈ chainMasks p ∧ (p.filter (fun b => t.testBit b)).length = j)) := by
  have _ := ht_sub
  have hlen_take : ∀ j, j ≤ p.length → (p.take j).length = j := fun j hj => by simp [List.length_take]; omega
  intro j hj
  constructor
  · intro he
    refine ⟨List.mem_map.mpr ⟨j, List.mem_range.mpr (by omega), he.symm⟩, ?_⟩
    have hfilt : p.filter (fun b => t.testBit b) = p.take j := by
      have hsp : p = p.take j ++ p.drop j := (List.take_append_drop j p).symm
      have hd := List.nodup_append.mp (hsp ▸ hnd)
      have hfsp : p.filter (fun b => t.testBit b) = (p.take j ++ p.drop j).filter (fun b => t.testBit b) := by rw [← hsp]
      rw [hfsp, List.filter_append]
      have h1 : (p.take j).filter (fun b => t.testBit b) = p.take j := by
        apply List.filter_eq_self.mpr; intro b hb
        rw [he, maskOf_testBit]; exact decide_eq_true hb
      have h2 : (p.drop j).filter (fun b => t.testBit b) = [] := by
        apply List.filter_eq_nil_iff.mpr; intro b hb
        rw [he, maskOf_testBit]
        have hnb : b ∉ p.take j := fun h => hd.2.2 b h b hb rfl
        rw [decide_eq_false hnb]; decide
      rw [h1, h2, List.append_nil]
    rw [hfilt, hlen_take j hj]
  · intro ⟨hmem, hcard⟩
    obtain ⟨j', hj', he'⟩ := List.mem_map.mp hmem
    have hj'_le : j' ≤ p.length := by have := List.mem_range.mp hj'; omega
    have hfilt : p.filter (fun b => t.testBit b) = p.take j' := by
      have hsp : p = p.take j' ++ p.drop j' := (List.take_append_drop j' p).symm
      have hd := List.nodup_append.mp (hsp ▸ hnd)
      have hfsp : p.filter (fun b => t.testBit b) = (p.take j' ++ p.drop j').filter (fun b => t.testBit b) := by rw [← hsp]
      rw [hfsp, List.filter_append]
      have h1 : (p.take j').filter (fun b => t.testBit b) = p.take j' := by
        apply List.filter_eq_self.mpr; intro b hb
        rw [← he', maskOf_testBit]; exact decide_eq_true hb
      have h2 : (p.drop j').filter (fun b => t.testBit b) = [] := by
        apply List.filter_eq_nil_iff.mpr; intro b hb
        rw [← he', maskOf_testBit]
        have hnb : b ∉ p.take j' := fun h => hd.2.2 b h b hb rfl
        rw [decide_eq_false hnb]; decide
      rw [h1, h2, List.append_nil]
    have hjj : j' = j := by rw [hfilt, hlen_take j' hj'_le] at hcard; exact hcard
    rw [← hjj]; exact he'.symm

private theorem insert_mem_chainMasks_absent (t x : Nat) (hx : t.testBit x = false)
    (p : List Nat) (k : Nat) (hk : k ≤ p.length) (hnd : p.Nodup) (hx_not : x ∉ p)
    (ht_sub : ∀ b, t.testBit b = true → b ∈ p) :
    (t ∈ chainMasks (p.take k ++ [x] ++ p.drop k)) ↔
      (t ∈ chainMasks p ∧ (p.filter (fun b => t.testBit b)).length ≤ k) := by
  have _ := hx_not
  let q := p.take k ++ [x] ++ p.drop k
  have hql : q.length = p.length + 1 := by dsimp only [q]; simp [List.length_append, List.length_take, List.length_drop]; omega
  constructor
  · intro hmem
    obtain ⟨j, hj, he⟩ := List.mem_map.mp hmem
    have hj_le : j ≤ q.length := by have hj' := List.mem_range.mp hj; change j < q.length + 1 at hj'; omega
    have hx_notin : x ∉ q.take j := fun h => by
      have : t.testBit x = true := by rw [← he, maskOf_testBit]; exact decide_eq_true h
      rw [hx] at this; cases this
    have hjk : j ≤ k := by
      apply Classical.byContradiction; intro hgt
      have hkt : (p.take k).length = k := by simp [List.length_take]; omega
      have hsub_tk : q.take j = p.take k ++ [x] ++ (p.drop k).take (j - (k + 1)) := by
        show (p.take k ++ [x] ++ p.drop k).take j = _
        rw [List.take_append, List.take_of_length_le (by simp [List.length_append, hkt]; omega),
            show j - (p.take k ++ [x]).length = j - (k + 1) from by simp [List.length_append, hkt]]
      apply hx_notin; rw [hsub_tk]
      exact List.mem_append_left _ (List.mem_append_right _ (by simp))
    have htk : q.take j = p.take j := by
      show (p.take k ++ [x] ++ p.drop k).take j = p.take j
      have hkt : (p.take k).length = k := by simp [List.length_take]; omega
      rw [List.take_append_of_le_length (by simp [List.length_append, hkt]; omega),
          List.take_append_of_le_length (by rw [hkt]; exact hjk), List.take_take, Nat.min_eq_left hjk]
    rw [htk] at he
    have ⟨hmp, hcard⟩ := (mem_chainMasks_iff_card t p hnd ht_sub j (by omega)).mp he.symm
    exact ⟨hmp, by omega⟩
  · intro ⟨hmem, hle⟩
    obtain ⟨j, hj, he⟩ := List.mem_map.mp hmem
    have hj_le : j ≤ p.length := by have := List.mem_range.mp hj; omega
    have hcard := ((mem_chainMasks_iff_card t p hnd ht_sub j hj_le).mp he.symm).2
    have hjk : j ≤ k := by omega
    have hkt : (p.take k).length = k := by simp [List.length_take]; omega
    have htk : q.take j = p.take j := by
      show (p.take k ++ [x] ++ p.drop k).take j = p.take j
      rw [List.take_append_of_le_length (by simp [List.length_append, hkt]; omega),
          List.take_append_of_le_length (by omega), List.take_take, Nat.min_eq_left hjk]
    exact List.mem_map.mpr ⟨j, List.mem_range.mpr (by show j < q.length + 1; omega), by rw [htk]; exact he⟩

private theorem insert_mem_chainMasks_present (t x : Nat) (hx : t.testBit x = true)
    (p : List Nat) (k : Nat) (hk : k ≤ p.length) (hnd : p.Nodup) (hx_not : x ∉ p)
    (ht_sub : ∀ b, (t ^^^ (1 <<< x)).testBit b = true → b ∈ p) :
    (t ∈ chainMasks (p.take k ++ [x] ++ p.drop k)) ↔
      ((t ^^^ (1 <<< x)) ∈ chainMasks p ∧ k < ((p.filter (fun b => (t ^^^ (1 <<< x)).testBit b)).length + 1)) := by
  let t' := t ^^^ (1 <<< x)
  let q := p.take k ++ [x] ++ p.drop k
  have hkt : (p.take k).length = k := by simp [List.length_take]; omega
  have hql : q.length = p.length + 1 := by dsimp only [q]; simp [List.length_append, hkt, List.length_drop]; omega
  have ht'_eq : ∀ b, t'.testBit b = if b = x then false else t.testBit b := fun b => by
    simp only [t', Nat.testBit_xor, M2ExactRamsey.testBit_one_shiftLeft]
    by_cases hb : b = x
    · subst hb; simp [hx]
    · simp [hb, beq_false_of_ne hb]
  constructor
  · intro hmem
    obtain ⟨j, hj, he⟩ := List.mem_map.mp hmem
    have hj_le : j ≤ q.length := by have hj' := List.mem_range.mp hj; change j < q.length + 1 at hj'; omega
    have hx_in : x ∈ q.take j := by
      have : decide (x ∈ q.take j) = true := by rw [← maskOf_testBit, he, hx]
      exact decide_eq_true_eq.mp this
    have hkj : k < j := by
      apply Classical.byContradiction; intro hle
      have htk : q.take j = p.take j := by
        show (p.take k ++ [x] ++ p.drop k).take j = p.take j
        rw [List.take_append_of_le_length (by simp [List.length_append, hkt]; omega),
            List.take_append_of_le_length (by rw [hkt]; omega), List.take_take, Nat.min_eq_left (by omega)]
      rw [htk] at hx_in; exact hx_not (List.mem_of_mem_take hx_in)
    have ht'_mask : t' = maskOf (p.take (j - 1)) := by
      have hsub_tk : q.take j = p.take k ++ [x] ++ (p.drop k).take (j - (k + 1)) := by
        show (p.take k ++ [x] ++ p.drop k).take j = _
        rw [List.take_append, List.take_of_length_le (by simp [List.length_append, hkt]; omega),
            show j - (p.take k ++ [x]).length = j - (k + 1) from by simp [List.length_append, hkt]]
      have hp_tk : p.take (j - 1) = p.take k ++ (p.drop k).take (j - (k + 1)) := by
        have hsp : p = p.take k ++ p.drop k := (List.take_append_drop k p).symm
        have htsp : p.take (j - 1) = (p.take k ++ p.drop k).take (j - 1) := by rw [← hsp]
        rw [htsp, List.take_append, List.take_of_length_le (by rw [hkt]; omega), hkt,
            show j - 1 - k = j - (k + 1) from by omega]
      apply Nat.eq_of_testBit_eq; intro b
      rw [ht'_eq b, maskOf_testBit]
      by_cases hbx : b = x
      · subst hbx; simp only [ite_true]
        exact (decide_eq_false (fun h => hx_not (List.mem_of_mem_take h))).symm
      · simp only [hbx, ite_false]
        rw [← he, maskOf_testBit, hsub_tk, hp_tk]
        simp [hbx]
    have ⟨hmp, hcard⟩ := (mem_chainMasks_iff_card t' p hnd ht_sub (j - 1) (by omega)).mp ht'_mask
    exact ⟨hmp, by dsimp only [t'] at hcard; omega⟩
  · intro ⟨hmem, hlt⟩
    obtain ⟨j, hj, he⟩ := List.mem_map.mp hmem
    have hj_le : j ≤ p.length := by have := List.mem_range.mp hj; omega
    have hcard := ((mem_chainMasks_iff_card t' p hnd ht_sub j hj_le).mp he.symm).2
    have hkj : k ≤ j := by dsimp only [t'] at hcard; omega
    have ht_mask : t = maskOf (q.take (j + 1)) := by
      have hsub_tk : q.take (j + 1) = p.take k ++ [x] ++ (p.drop k).take (j - k) := by
        show (p.take k ++ [x] ++ p.drop k).take (j + 1) = _
        rw [List.take_append, List.take_of_length_le (by simp [List.length_append, hkt]; omega),
            show j + 1 - (p.take k ++ [x]).length = j - k from by simp [List.length_append, hkt]]
      have hp_tk : p.take j = p.take k ++ (p.drop k).take (j - k) := by
        have hsp : p = p.take k ++ p.drop k := (List.take_append_drop k p).symm
        have htsp : p.take j = (p.take k ++ p.drop k).take j := by rw [← hsp]
        rw [htsp, List.take_append, List.take_of_length_le (by rw [hkt]; omega), hkt]
      apply Nat.eq_of_testBit_eq; intro b
      rw [maskOf_testBit, hsub_tk]
      by_cases hbx : b = x
      · subst hbx; simp [hx]
      · have := congrArg (fun u => u.testBit b) he
        rw [maskOf_testBit, hp_tk] at this
        have htb := ht'_eq b; simp only [hbx, ite_false] at htb
        rw [← htb, ← this]; simp [hbx]
    exact List.mem_map.mpr ⟨j + 1, List.mem_range.mpr (by show j + 1 < q.length + 1; omega), ht_mask.symm⟩

-- Helper: count of k in [0..n] with c <= k is (n + 1 - c)
private theorem count_ge_range (n c : Nat) (hc : c ≤ n) :
    ((List.range (n + 1)).map (fun k => if c ≤ k then 1 else 0)).sum = n + 1 - c := by
  have _ := hc
  have hgen : ∀ (m : Nat), ((List.range m).map (fun k => if c ≤ k then 1 else 0)).sum = m - c := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.map_append, List.sum_append, ih]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
      by_cases hcm : c ≤ m <;> simp [hcm] <;> omega
  exact hgen (n + 1)

private theorem count_lt_range (n c : Nat) (hc : c ≤ n + 1) :
    ((List.range (n + 1)).map (fun k => if k < c then 1 else 0)).sum = c := by
  have hgen : ∀ (m : Nat), ((List.range m).map (fun k => if k < c then 1 else 0)).sum = Nat.min m c := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.map_append, List.sum_append, ih]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
      by_cases hcm : m < c
      · simp only [hcm, ite_true, Nat.min_eq_left (by omega : m ≤ c), Nat.min_eq_left (by omega : m + 1 ≤ c)]
      · simp only [hcm, ite_false, Nat.min_eq_right (by omega : c ≤ m), Nat.min_eq_right (by omega : c ≤ m + 1), Nat.add_zero]
  rw [hgen (n + 1)]; exact Nat.min_eq_right hc

private theorem countMask_allPerms (xs : List Nat) (hnd : xs.Nodup) :
    ∀ (t : Nat), (∀ b, t.testBit b = true → b ∈ xs) →
      let c := (xs.filter (fun b => t.testBit b)).length
      countMask t (allPerms xs) = M2ExactRamsey.fact c * M2ExactRamsey.fact (xs.length - c) := by
  induction xs with
  | nil =>
    intro t ht
    have ht0 : t = 0 := Nat.eq_of_testBit_eq fun b => by
      cases h : t.testBit b; simp [Nat.zero_testBit]; exact absurd (ht b h) (by simp)
    subst ht0; decide
  | cons x rest ih =>
    intro t ht
    have hx_not := (List.nodup_cons.mp hnd).1
    have hnd_r := (List.nodup_cons.mp hnd).2
    let c := (rest.filter (fun b => t.testBit b)).length
    have hc_le : c ≤ rest.length := List.length_filter_le _ _
    simp only [allPerms, countMask_flatMap]
    by_cases hx : t.testBit x = true
    · -- x in t: count = (c + 1) * countMask(t ^^^ (1<<<x), allPerms rest) = (c+1)! * (r-c)!
      let t' := t ^^^ (1 <<< x)
      have ht'_sub : ∀ b, t'.testBit b = true → b ∈ rest := fun b hb => by
        simp only [t', Nat.testBit_xor, M2ExactRamsey.testBit_one_shiftLeft] at hb
        by_cases hbx : b = x
        · subst hbx; simp [hx] at hb
        · simp [beq_false_of_ne hbx] at hb
          exact (List.mem_cons.mp (ht b hb)).resolve_left hbx
      have hfilt_eq : rest.filter (fun b => t'.testBit b) = rest.filter (fun b => t.testBit b) := by
        apply List.filter_congr; intro b hb
        have hbx : b ≠ x := fun e => hx_not (e ▸ hb)
        simp only [t', Nat.testBit_xor, M2ExactRamsey.testBit_one_shiftLeft, beq_false_of_ne hbx, Bool.xor_false]
      have hmap_eq : ∀ p ∈ allPerms rest,
          countMask t ((List.range (p.length + 1)).map (fun k => p.take k ++ [x] ++ p.drop k)) =
          (if t' ∈ chainMasks p then 1 else 0) * (c + 1) := fun p hp => by
        have hpl := allPerms_mem_length rest p hp
        have hpnd := allPerms_mem_nodup rest p hnd_r hp
        have hpx_not : x ∉ p := fun hx' => hx_not ((allPerms_mem_iff rest p hp x).mp hx')
        have hp_sub : ∀ b, t'.testBit b = true → b ∈ p := fun b hb => by
          have hb_r := ht'_sub b hb
          have hgen : ∀ (ys : List Nat) (q : List Nat), q ∈ allPerms ys → ∀ y ∈ ys, y ∈ q := by
            intro ys; induction ys with
            | nil => intro _ _ _ h; cases h
            | cons a as iha =>
              intro q hq y hy; simp only [allPerms, List.mem_flatMap, List.mem_map, List.mem_range] at hq
              obtain ⟨q', hq', j, _, rfl⟩ := hq
              rcases List.mem_cons.mp hy with rfl | hy'
              · exact List.mem_append_left _ (List.mem_append_right _ (by simp))
              · have := iha q' hq' y hy'
                have hsp : y ∈ q'.take j ++ q'.drop j := by rwa [List.take_append_drop]
                rcases List.mem_append.mp hsp with h1 | h2
                · exact List.mem_append_left _ (List.mem_append_left _ h1)
                · exact List.mem_append_right _ h2
          exact hgen rest p hp b hb_r
        have hpc : (p.filter (fun b => t'.testBit b)).length = c := by
          have hmem_eq : ∀ b, b ∈ p ↔ b ∈ rest := fun b => by
            constructor
            · intro h
              clear hpnd hpl
              exact (by
                have hgen : ∀ (ys : List Nat) (q : List Nat), q ∈ allPerms ys → ∀ y ∈ q, y ∈ ys := by
                  intro ys; induction ys with
                  | nil => intro q hq; simp [allPerms] at hq; subst hq; intro _ h; cases h
                  | cons a as iha =>
                    intro q hq; simp only [allPerms, List.mem_flatMap, List.mem_map, List.mem_range] at hq
                    obtain ⟨q', hq', j, _, rfl⟩ := hq
                    intro y hy; rcases List.mem_append.mp hy with h1 | h2
                    · rcases List.mem_append.mp h1 with h1a | h1b
                      · exact List.mem_cons_of_mem a (iha q' hq' y (List.mem_of_mem_take h1a))
                      · simp at h1b; subst h1b; exact List.mem_cons_self
                    · exact List.mem_cons_of_mem a (iha q' hq' y (List.mem_of_mem_drop h2))
                exact hgen rest p hp b h)
            · intro h
              have hgen : ∀ (ys : List Nat) (q : List Nat), q ∈ allPerms ys → ∀ y ∈ ys, y ∈ q := by
                intro ys; induction ys with
                | nil => intro _ _ _ h; cases h
                | cons a as iha =>
                  intro q hq y hy; simp only [allPerms, List.mem_flatMap, List.mem_map, List.mem_range] at hq
                  obtain ⟨q', hq', j, _, rfl⟩ := hq
                  rcases List.mem_cons.mp hy with rfl | hy'
                  · exact List.mem_append_left _ (List.mem_append_right _ (by simp))
                  · have hsp : y ∈ q'.take j ++ q'.drop j := by rw [List.take_append_drop]; exact iha q' hq' y hy'
                    rcases List.mem_append.mp hsp with h1 | h2
                    · exact List.mem_append_left _ (List.mem_append_left _ h1)
                    · exact List.mem_append_right _ h2
              exact hgen rest p hp b h
                    
          show (p.filter (fun b => t'.testBit b)).length = (rest.filter (fun b => t.testBit b)).length
          rw [← hfilt_eq]
          exact list_nodup_length_eq _ _ (hpnd.filter _) (hnd_r.filter _) (fun b => by simp [hmem_eq b])
        have hcm_eq : ∀ (ks : List Nat), (∀ k ∈ ks, k ≤ p.length) →
            countMask t (ks.map (fun k => p.take k ++ [x] ++ p.drop k)) =
            (ks.map (fun k => if t' ∈ chainMasks p ∧ k < c + 1 then 1 else 0)).sum := by
          intro ks; induction ks with
          | nil => intro _; simp [countMask]
          | cons k rs ihk =>
            intro hks
            have hiff := insert_mem_chainMasks_present t x hx p k (hks k List.mem_cons_self) hpnd hpx_not hp_sub
            rw [hpc] at hiff
            simp only [List.map_cons, countMask, List.sum_cons, hiff, ihk (fun k' hk' => hks k' (List.mem_cons_of_mem k hk'))]; rfl
        rw [hcm_eq _ (fun k hk => by have hk' := List.mem_range.mp hk; omega)]
        by_cases hmp : t' ∈ chainMasks p
        · simp only [hmp, true_and, ite_true, Nat.one_mul, hpl]
          exact count_lt_range rest.length (c + 1) (by omega)
        · simp only [hmp, false_and, ite_false, Nat.zero_mul]; exact (by
            have h0 : ∀ l : List Nat, (l.map (fun _ => 0)).sum = 0 := fun l => by
              induction l with | nil => rfl | cons _ _ ihl => simp only [List.map_cons, List.sum_cons, Nat.zero_add]; exact ihl
            exact h0 _)
      have hsum_mul : ∀ (ps : List (List Nat)), (∀ p ∈ ps, countMask t ((List.range (p.length + 1)).map (fun k => p.take k ++ [x] ++ p.drop k)) = (if t' ∈ chainMasks p then 1 else 0) * (c + 1)) →
          (ps.map (fun p => countMask t ((List.range (p.length + 1)).map (fun k => p.take k ++ [x] ++ p.drop k)))).sum = countMask t' ps * (c + 1) := by
        intro ps; induction ps with
        | nil => intro _; simp [countMask]
        | cons p rs ihs =>
          intro hp; simp only [List.map_cons, List.sum_cons, hp p List.mem_cons_self,
            ihs (fun q hq => hp q (List.mem_cons_of_mem p hq)), countMask, Nat.add_mul]
      rw [hsum_mul _ hmap_eq, ih hnd_r t' ht'_sub, hfilt_eq]
      simp only [List.filter_cons, hx, ite_true, List.length_cons, M2ExactRamsey.fact]
      dsimp only [c]; rw [Nat.succ_sub_succ_eq_sub]; ac_rfl
    · -- x not in t: count = (r + 1 - c) * countMask(t, allPerms rest) = c! * (r + 1 - c)!
      have hxf : t.testBit x = false := by cases h : t.testBit x; rfl; exact absurd h hx
      have ht_sub : ∀ b, t.testBit b = true → b ∈ rest := fun b hb =>
        (List.mem_cons.mp (ht b hb)).resolve_left (fun e => by subst e; rw [hxf] at hb; cases hb)
      have hmap_eq : ∀ p ∈ allPerms rest,
          countMask t ((List.range (p.length + 1)).map (fun k => p.take k ++ [x] ++ p.drop k)) =
          (if t ∈ chainMasks p then 1 else 0) * (rest.length + 1 - c) := fun p hp => by
        have hpl := allPerms_mem_length rest p hp
        have hpnd := allPerms_mem_nodup rest p hnd_r hp
        have hpx_not : x ∉ p := by
          intro hx'
          have hgen : ∀ (ys : List Nat) (q : List Nat), q ∈ allPerms ys → ∀ y ∈ q, y ∈ ys := by
            intro ys; induction ys with
            | nil => intro q hq; simp [allPerms] at hq; subst hq; intro _ h; cases h
            | cons a as iha =>
              intro q hq; simp only [allPerms, List.mem_flatMap, List.mem_map, List.mem_range] at hq
              obtain ⟨q', hq', j, _, rfl⟩ := hq
              intro y hy; rcases List.mem_append.mp hy with h1 | h2
              · rcases List.mem_append.mp h1 with h1a | h1b
                · exact List.mem_cons_of_mem a (iha q' hq' y (List.mem_of_mem_take h1a))
                · simp at h1b; subst h1b; exact List.mem_cons_self
              · exact List.mem_cons_of_mem a (iha q' hq' y (List.mem_of_mem_drop h2))
          exact hx_not (hgen rest p hp x hx')
        have hmem_eq : ∀ b, b ∈ p ↔ b ∈ rest := fun b => by
          constructor
          · intro h
            have hgen : ∀ (ys : List Nat) (q : List Nat), q ∈ allPerms ys → ∀ y ∈ q, y ∈ ys := by
              intro ys; induction ys with
              | nil => intro q hq; simp [allPerms] at hq; subst hq; intro _ h; cases h
              | cons a as iha =>
                intro q hq; simp only [allPerms, List.mem_flatMap, List.mem_map, List.mem_range] at hq
                obtain ⟨q', hq', j, _, rfl⟩ := hq
                intro y hy; rcases List.mem_append.mp hy with h1 | h2
                · rcases List.mem_append.mp h1 with h1a | h1b
                  · exact List.mem_cons_of_mem a (iha q' hq' y (List.mem_of_mem_take h1a))
                  · simp at h1b; subst h1b; exact List.mem_cons_self
                · exact List.mem_cons_of_mem a (iha q' hq' y (List.mem_of_mem_drop h2))
            exact hgen rest p hp b h
          · intro h
            have hgen : ∀ (ys : List Nat) (q : List Nat), q ∈ allPerms ys → ∀ y ∈ ys, y ∈ q := by
              intro ys; induction ys with
              | nil => intro _ _ _ h; cases h
              | cons a as iha =>
                intro q hq y hy; simp only [allPerms, List.mem_flatMap, List.mem_map, List.mem_range] at hq
                obtain ⟨q', hq', j, _, rfl⟩ := hq
                rcases List.mem_cons.mp hy with rfl | hy'
                · exact List.mem_append_left _ (List.mem_append_right _ (by simp))
                · have hsp : y ∈ q'.take j ++ q'.drop j := by rw [List.take_append_drop]; exact iha q' hq' y hy'
                  rcases List.mem_append.mp hsp with h1 | h2
                  · exact List.mem_append_left _ (List.mem_append_left _ h1)
                  · exact List.mem_append_right _ h2
            exact hgen rest p hp b h
        have hp_sub : ∀ b, t.testBit b = true → b ∈ p := fun b hb => (hmem_eq b).mpr (ht_sub b hb)
        have hpc : (p.filter (fun b => t.testBit b)).length = c := by
                    exact list_nodup_length_eq _ _ (hpnd.filter _) (hnd_r.filter _) (fun b => by simp [hmem_eq b])
        have hcm_eq : ∀ (ks : List Nat), (∀ k ∈ ks, k ≤ p.length) →
            countMask t (ks.map (fun k => p.take k ++ [x] ++ p.drop k)) =
            (ks.map (fun k => if t ∈ chainMasks p ∧ c ≤ k then 1 else 0)).sum := by
          intro ks; induction ks with
          | nil => intro _; simp [countMask]
          | cons k rs ihk =>
            intro hks
            have hiff := insert_mem_chainMasks_absent t x hxf p k (hks k List.mem_cons_self) hpnd hpx_not hp_sub
            rw [hpc] at hiff
            simp only [List.map_cons, countMask, List.sum_cons, hiff, ihk (fun k' hk' => hks k' (List.mem_cons_of_mem k hk'))]
        rw [hcm_eq _ (fun k hk => by have hk' := List.mem_range.mp hk; omega)]
        by_cases hmp : t ∈ chainMasks p
        · simp only [hmp, true_and, ite_true, Nat.one_mul, hpl]
          exact count_ge_range rest.length c hc_le
        · simp only [hmp, false_and, ite_false, Nat.zero_mul]; exact (by
            have h0 : ∀ l : List Nat, (l.map (fun _ => 0)).sum = 0 := fun l => by
              induction l with | nil => rfl | cons _ _ ihl => simp only [List.map_cons, List.sum_cons, Nat.zero_add]; exact ihl
            exact h0 _)
      have hsum_mul : ∀ (ps : List (List Nat)), (∀ p ∈ ps, countMask t ((List.range (p.length + 1)).map (fun k => p.take k ++ [x] ++ p.drop k)) = (if t ∈ chainMasks p then 1 else 0) * (rest.length + 1 - c)) →
          (ps.map (fun p => countMask t ((List.range (p.length + 1)).map (fun k => p.take k ++ [x] ++ p.drop k)))).sum = countMask t ps * (rest.length + 1 - c) := by
        intro ps; induction ps with
        | nil => intro _; simp [countMask]
        | cons p rs ihs =>
          intro hp; simp only [List.map_cons, List.sum_cons, hp p List.mem_cons_self,
            ihs (fun q hq => hp q (List.mem_cons_of_mem p hq)), countMask, Nat.add_mul]
      rw [hsum_mul _ hmap_eq, ih hnd_r t ht_sub]
      simp only [List.filter_cons, hxf, Bool.false_eq_true, ite_false, List.length_cons]
      dsimp only [c]
      have hsub : rest.length + 1 - (rest.filter (fun b => t.testBit b)).length = (rest.length - (rest.filter (fun b => t.testBit b)).length) + 1 := by omega
      rw [hsub, M2ExactRamsey.fact]; ac_rfl

-- ============================================================
-- Main Theorem: `lym_nested_grid`
-- ============================================================

private theorem suffixMasks_sub_iff (s i1 i2 : Nat) (hs : s ≤ 5) (h1 : i1 ≤ s) (h2 : i2 ≤ s) :
    isSub (((1 <<< s) - 1) - ((1 <<< (s - i1)) - 1)) (((1 <<< s) - 1) - ((1 <<< (s - i2)) - 1)) = decide (i1 ≤ i2) := by
  have hchk : (List.range 6).all (fun s0 => (List.range (s0 + 1)).all (fun a => (List.range (s0 + 1)).all (fun b =>
    isSub (((1 <<< s0) - 1) - ((1 <<< (s0 - a)) - 1)) (((1 <<< s0) - 1) - ((1 <<< (s0 - b)) - 1)) == decide (a ≤ b)))) = true := by
    decide
  exact beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hchk s (List.mem_range.mpr (by omega))) i1 (List.mem_range.mpr (by omega))) i2 (List.mem_range.mpr (by omega)))

private theorem suffixMasks_popCount (s i : Nat) (hs : s ≤ 5) (hi : i ≤ s) :
    popCount7 (((1 <<< s) - 1) - ((1 <<< (s - i)) - 1)) = i := by
  have hchk : (List.range 6).all (fun s0 => (List.range (s0 + 1)).all (fun a =>
    popCount7 (((1 <<< s0) - 1) - ((1 <<< (s0 - a)) - 1)) == a)) = true := by
    decide
  exact beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp hchk s (List.mem_range.mpr (by omega))) i (List.mem_range.mpr (by omega)))

-- Helper: sum of f over A filtered by (z >>> s) ∈ chainMasks σ, summed over all σ in ps
private theorem double_count_sum (s : Nat) (A : List Nat) (ps : List (List Nat)) (wt : Nat → Nat) :
    (ps.map (fun σ => ((A.filter (fun z => (z >>> s) ∈ chainMasks σ)).map wt).sum)).sum =
    (A.map (fun z => wt z * countMask (z >>> s) ps)).sum := by
  induction ps with
  | nil =>
    simp only [List.map_nil, List.sum_nil, countMask]
    have : ∀ (xs : List Nat), (xs.map (fun z => wt z * 0)).sum = 0 := by
      intro xs; induction xs with | nil => rfl | cons a rs ih => simp only [List.map_cons, List.sum_cons, Nat.mul_zero, Nat.zero_add]; exact ih
    exact (this A).symm
  | cons σ rest ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    have hsplit : ∀ (xs : List Nat),
        ((xs.filter (fun z => (z >>> s) ∈ chainMasks σ)).map wt).sum +
        (xs.map (fun z => wt z * countMask (z >>> s) rest)).sum =
        (xs.map (fun z => wt z * countMask (z >>> s) (σ :: rest))).sum := by
      intro xs; induction xs with
      | nil => simp
      | cons z zs ihz =>
        simp only [List.filter_cons, countMask, List.map_cons, List.sum_cons]
        dsimp only [countMask] at ihz ⊢
        by_cases h : (z >>> s) ∈ chainMasks σ
        · simp only [h, decide_true, ite_true, List.map_cons, List.sum_cons]
          rw [Nat.add_comm 1, Nat.mul_add, Nat.mul_one]; omega
        · simp only [h, decide_false, Bool.false_eq_true, ite_false]
          rw [Nat.zero_add]; omega
    exact hsplit A

-- Insert a pair (i, j) maintaining strictly decreasing j (Wait: in gridVal_sound we want strictly increasing i AND strictly decreasing j!)
-- Since any two distinct elements of the antichain A along a chain σ have strictly comparable j = popCount(z >>> s)
-- AND opposite order on i, sorting by j DESCENDING automatically sorts by i ASCENDING!
private def insertByJ (p : Nat × Nat) : List (Nat × Nat) → List (Nat × Nat)
  | [] => [p]
  | q :: rest => if q.2 ≤ p.2 then p :: q :: rest else q :: insertByJ p rest

private def sortByJ (pts : List (Nat × Nat)) : List (Nat × Nat) :=
  pts.foldr insertByJ []

private theorem insertByJ_sum (f : Nat × Nat → Nat) (p : Nat × Nat) (pts : List (Nat × Nat)) :
    ((insertByJ p pts).map f).sum = f p + (pts.map f).sum := by
  induction pts with
  | nil => simp [insertByJ]
  | cons q rest ih =>
    simp only [insertByJ]
    split
    · simp
    · simp only [List.map_cons, List.sum_cons, ih]; omega

private theorem sortByJ_sum (f : Nat × Nat → Nat) (pts : List (Nat × Nat)) :
    ((sortByJ pts).map f).sum = (pts.map f).sum := by
  induction pts with
  | nil => simp [sortByJ]
  | cons p rest ih =>
    show ((insertByJ p (sortByJ rest)).map f).sum = f p + (rest.map f).sum
    rw [insertByJ_sum, ih]

private theorem sortByJ_mem (p : Nat × Nat) (pts : List (Nat × Nat)) :
    p ∈ sortByJ pts ↔ p ∈ pts := by
  have hins : ∀ (q : Nat × Nat) (xs : List (Nat × Nat)), p ∈ insertByJ q xs ↔ p = q ∨ p ∈ xs := by
    intro q xs; induction xs with
    | nil => simp [insertByJ]
    | cons a rs iha =>
      simp only [insertByJ]; split
      · simp
      · simp only [List.mem_cons, iha]; constructor
        · rintro (rfl | rfl | h) <;> simp_all
        · rintro (rfl | rfl | h) <;> simp_all
  induction pts with
  | nil => simp [sortByJ]
  | cons q rest ih =>
    show p ∈ insertByJ q (sortByJ rest) ↔ p ∈ q :: rest
    rw [hins, List.mem_cons]; exact ⟨fun h => h.elim Or.inl (fun h' => Or.inr (ih.mp h')), fun h => h.elim Or.inl (fun h' => Or.inr (ih.mpr h'))⟩

private theorem sortByJ_pairwise (pts : List (Nat × Nat))
    (hanti : pts.Pairwise (fun a b => (a.2 < b.2 ∧ b.1 < a.1) ∨ (b.2 < a.2 ∧ a.1 < b.1))) :
    (sortByJ pts).Pairwise (fun a b => a.1 < b.1 ∧ b.2 < a.2) := by
  have hins_pw : ∀ (p : Nat × Nat) (xs : List (Nat × Nat)),
      xs.Pairwise (fun a b => a.1 < b.1 ∧ b.2 < a.2) →
      (∀ q ∈ xs, (p.2 < q.2 ∧ q.1 < p.1) ∨ (q.2 < p.2 ∧ p.1 < q.1)) →
      (insertByJ p xs).Pairwise (fun a b => a.1 < b.1 ∧ b.2 < a.2) := by
    intro p xs; induction xs with
    | nil => intro _ _; simp [insertByJ]
    | cons q rest ih =>
      intro hpw hall
      have hpq := hall q List.mem_cons_self
      have hpw' := List.pairwise_cons.mp hpw
      simp only [insertByJ]
      by_cases hle : q.2 ≤ p.2
      · simp only [hle, ite_true]
        refine List.pairwise_cons.mpr ⟨fun r hr => ?_, hpw⟩
        have hpr := hall r (by rcases List.mem_cons.mp hr with rfl|h; exact List.mem_cons_self; exact List.mem_cons_of_mem q h)
        rcases hpq with ⟨h1, _⟩ | ⟨h1, h2⟩
        · omega
        · rcases List.mem_cons.mp hr with rfl | hr'
          · exact ⟨h2, h1⟩
          · have ⟨hi, hj⟩ := hpw'.1 r hr'
            exact ⟨Nat.lt_trans h2 hi, Nat.lt_trans hj h1⟩
      · simp only [hle, ite_false]
        refine List.pairwise_cons.mpr ⟨fun r hr => ?_, ih hpw'.2 (fun r hr => hall r (List.mem_cons_of_mem q hr))⟩
        have hmem_ins : r = p ∨ r ∈ rest := by
          have hmem_gen : ∀ (ys : List (Nat × Nat)), r ∈ insertByJ p ys → r = p ∨ r ∈ ys := by
            intro ys; induction ys with
            | nil => intro h; simp [insertByJ] at h; exact Or.inl h
            | cons a as iha =>
              intro h; simp only [insertByJ] at h; split at h
              · rcases List.mem_cons.mp h with rfl|h'; exact Or.inl rfl; exact Or.inr h'
              · rcases List.mem_cons.mp h with rfl|h'
                · exact Or.inr List.mem_cons_self
                · rcases iha h' with rfl|h''; exact Or.inl rfl; exact Or.inr (List.mem_cons_of_mem a h'')
          exact hmem_gen rest hr
        rcases hmem_ins with rfl | hr'
        · rcases hpq with ⟨h1, h2⟩ | ⟨h1, _⟩; exact ⟨h2, h1⟩; omega
        · exact hpw'.1 r hr'
  induction pts with
  | nil => simp [sortByJ]
  | cons p rest ih =>
    have hpw := List.pairwise_cons.mp hanti
    show (insertByJ p (sortByJ rest)).Pairwise _
    exact hins_pw p (sortByJ rest) (ih hpw.2) (fun q hq => hpw.1 q ((sortByJ_mem q rest).mp hq))

-- EXPORTED THEOREM: 2D-LYM nested-upset grid bound!
theorem lym_nested_grid (s : Nat) (hs : s ≤ 5)
    (A : List Nat) (hnd : A.Nodup)
    (hsub : ∀ x ∈ A, 1 ≤ x ∧ x ≤ 126)
    (hns : ∀ z ∈ A, ∃ i ≤ s, (z &&& ((1 <<< s) - 1)) = ((1 <<< s) - 1) - ((1 <<< (s - i)) - 1))
    (hac : isAntichainProp A) :
    sumW7 A ≤ gridCap s := by
  let m := 7 - s
  let bits := List.range m
  let ps := allPerms bits
  have hbits_nd : bits.Nodup := List.nodup_range
  have hbits_len : bits.length = m := List.length_range
  have hm_pos : 0 < M2ExactRamsey.fact m := M2ExactRamsey.fact_pos m
  have hps_len : ps.length = M2ExactRamsey.fact m := by rw [allPerms_length, hbits_len]
  -- Helper: popCount7 decomposition z = (z & mask_s) + ((z >>> s) << s)
  have hpc_split : ∀ z, z ≤ 126 →
      popCount7 z = popCount7 (z &&& ((1 <<< s) - 1)) + M2ExactRamsey.popCount m (z >>> s) := fun z hz => by
    have hchk : (List.range 6).all (fun s0 => (List.range 127).all (fun z0 =>
      popCount7 z0 == popCount7 (z0 &&& ((1 <<< s0) - 1)) + M2ExactRamsey.popCount (7 - s0) (z0 >>> s0))) = true := by
      decide
    exact beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp hchk s (List.mem_range.mpr (by omega))) z (List.mem_range.mpr (by omega)))
  have hw7_eq : ∀ z, 1 ≤ z ∧ z ≤ 126 → w7 z = wk7n (popCount7 z) := fun z hz => by
    have hchk : (List.range' 1 126).all (fun z0 => w7 z0 == wk7n (popCount7 z0)) = true := by decide
    exact beq_iff_eq.mp (List.all_eq_true.mp hchk z (List.mem_range'.mpr ⟨z - 1, by omega, by omega⟩))
  -- For each z ∈ A, all bits of (z >>> s) lie in [0..m-1]
  have hshr_bits : ∀ z, z ≤ 126 → ∀ b, (z >>> s).testBit b = true → b ∈ bits := fun z hz b hb => by
    apply List.mem_range.mpr
    apply Classical.byContradiction; intro hge
    have hpow : 2 ^ m ≤ 2 ^ b := Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
    have hlt_m : z >>> s < 2 ^ m := by
      have hchk : (List.range 6).all (fun s0 => (List.range 127).all (fun z0 => decide (z0 >>> s0 < 2 ^ (7 - s0)))) = true := by
        decide
      exact decide_eq_true_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp hchk s (List.mem_range.mpr (by omega))) z (List.mem_range.mpr (by omega)))
    have := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt_m hpow)
    rw [this] at hb; cases hb
  have hpc_eq_card : ∀ z, z ≤ 126 → (bits.filter (fun b => (z >>> s).testBit b)).length = M2ExactRamsey.popCount m (z >>> s) := fun z hz => by
    have hlt_m : z >>> s < 2 ^ m := by
      have hchk : (List.range 6).all (fun s0 => (List.range 127).all (fun z0 => decide (z0 >>> s0 < 2 ^ (7 - s0)))) = true := by
        decide
      exact decide_eq_true_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp hchk s (List.mem_range.mpr (by omega))) z (List.mem_range.mpr (by omega)))
    rw [M2ExactRamsey.popCount_eq_list_sum]
    have hgen : ∀ (ys : List Nat), (ys.filter (fun b => (z >>> s).testBit b)).length =
        (ys.map (fun b => if (z >>> s).testBit b then 1 else 0)).sum := by
      intro ys; induction ys with
      | nil => rfl
      | cons y rest ih =>
        simp only [List.filter_cons, List.map_cons, List.sum_cons]
        cases h : (z >>> s).testBit y
        · simp only [Bool.false_eq_true, ite_false, Nat.zero_add]; exact ih
        · simp only [ite_true, List.length_cons, ih]; omega
    exact hgen bits
  -- Step 1: exact double-counting identity: fact m * sumW7 A = sum_{σ ∈ ps} chainSum(σ)
  let wt : Nat → Nat := fun z => w7 z * M2ExactRamsey.choose m (M2ExactRamsey.popCount m (z >>> s))
  have hdc : (ps.map (fun σ => ((A.filter (fun z => (z >>> s) ∈ chainMasks σ)).map wt).sum)).sum =
      M2ExactRamsey.fact m * sumW7 A := by
    rw [double_count_sum]
    have haux : ∀ (xs : List Nat), (∀ z ∈ xs, 1 ≤ z ∧ z ≤ 126) →
        (xs.map (fun z => wt z * countMask (z >>> s) ps)).sum = M2ExactRamsey.fact m * sumW7 xs := by
      intro xs; induction xs with
      | nil => intro _; simp [sumW7]
      | cons z zs ih =>
        intro hxs
        have hzb := hxs z List.mem_cons_self
        have hcm := countMask_allPerms bits hbits_nd (z >>> s) (hshr_bits z hzb.2)
        have hcard := hpc_eq_card z hzb.2
        have hj_le : M2ExactRamsey.popCount m (z >>> s) ≤ m := by
          rw [← hcard, ← hbits_len]; exact List.length_filter_le _ _
        have hch := M2ExactRamsey.choose_mul_fact hj_le
        have hterm : wt z * countMask (z >>> s) ps = M2ExactRamsey.fact m * w7 z := by
          dsimp only [wt]; rw [hcm, hcard, hbits_len]
          calc w7 z * M2ExactRamsey.choose m (M2ExactRamsey.popCount m (z >>> s)) *
                (M2ExactRamsey.fact (M2ExactRamsey.popCount m (z >>> s)) *
                 M2ExactRamsey.fact (m - M2ExactRamsey.popCount m (z >>> s)))
              = w7 z * (M2ExactRamsey.choose m (M2ExactRamsey.popCount m (z >>> s)) *
                (M2ExactRamsey.fact (M2ExactRamsey.popCount m (z >>> s)) *
                 M2ExactRamsey.fact (m - M2ExactRamsey.popCount m (z >>> s)))) := by rw [Nat.mul_assoc]
            _ = w7 z * M2ExactRamsey.fact m := by rw [hch]
            _ = M2ExactRamsey.fact m * w7 z := Nat.mul_comm _ _
        simp only [List.map_cons, List.sum_cons, sumW7, hterm, ih (fun y hy => hxs y (List.mem_cons_of_mem z hy)), Nat.mul_add]
    exact haux A hsub
  -- Step 2: every single chain sum is <= gridCap s!
  have hchain_le : ∀ σ ∈ ps, ((A.filter (fun z => (z >>> s) ∈ chainMasks σ)).map wt).sum ≤ gridCap s := by
    intro σ hσ
    let Fσ := A.filter (fun z => (z >>> s) ∈ chainMasks σ)
    let toP : Nat → Nat × Nat := fun z => (popCount7 (z &&& ((1 <<< s) - 1)), M2ExactRamsey.popCount m (z >>> s))
    let pts := Fσ.map toP
    have hpt_bnd : ∀ p ∈ pts, p.1 ≤ s ∧ p.2 ≤ m := fun p hp => by
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hp
      have hzA := (List.mem_filter.mp hz).1
      obtain ⟨i, hi, hzi⟩ := hns z hzA
      have hpc1 : popCount7 (z &&& ((1 <<< s) - 1)) = i := by rw [hzi]; exact suffixMasks_popCount s i hs hi
      have hpc2 : M2ExactRamsey.popCount m (z >>> s) ≤ m := by
        rw [← hpc_eq_card z (hsub z hzA).2, ← hbits_len]; exact List.length_filter_le _ _
      exact ⟨by show popCount7 (z &&& ((1 <<< s) - 1)) ≤ s; omega, hpc2⟩
    have hpts_anti : pts.Pairwise (fun a b => (a.2 < b.2 ∧ b.1 < a.1) ∨ (b.2 < a.2 ∧ a.1 < b.1)) := by
      have hFσ_nd : Fσ.Nodup := hnd.filter _
      apply List.pairwise_map.mpr
      exact List.pairwise_iff_getElem.mpr fun idx1 idx2 h1 h2 hlt => by
        let z1 := Fσ[idx1]'h1; let z2 := Fσ[idx2]'h2
        have hz1F : z1 ∈ Fσ := List.getElem_mem h1
        have hz2F : z2 ∈ Fσ := List.getElem_mem h2
        have hz1A : z1 ∈ A := (List.mem_filter.mp hz1F).1
        have hz2A : z2 ∈ A := (List.mem_filter.mp hz2F).1
        have hne : z1 ≠ z2 := fun e => by
          have heq : idx1 = idx2 := list_nodup_getElem_eq Fσ hFσ_nd idx1 idx2 h1 h2 e; omega
        obtain ⟨i1, hi1, hzi1⟩ := hns z1 hz1A
        obtain ⟨i2, hi2, hzi2⟩ := hns z2 hz2A
        have hpc_i1 : (toP z1).1 = i1 := by show popCount7 (z1 &&& ((1 <<< s) - 1)) = i1; rw [hzi1]; exact suffixMasks_popCount s i1 hs hi1
        have hpc_i2 : (toP z2).1 = i2 := by show popCount7 (z2 &&& ((1 <<< s) - 1)) = i2; rw [hzi2]; exact suffixMasks_popCount s i2 hs hi2
        have hsub_chain : isSub (z1 >>> s) (z2 >>> s) = true ∨ isSub (z2 >>> s) (z1 >>> s) = true := by
          obtain ⟨k1, hk1, he1⟩ := List.mem_map.mp (decide_eq_true_eq.mp (List.mem_filter.mp hz1F).2)
          obtain ⟨k2, hk2, he2⟩ := List.mem_map.mp (decide_eq_true_eq.mp (List.mem_filter.mp hz2F).2)
          have hsub_tk : ∀ a b, a ≤ b → isSub (maskOf (σ.take a)) (maskOf (σ.take b)) = true := fun a b hab => by
            apply (isSub_iff_and _ _).mpr; apply Nat.eq_of_testBit_eq; intro k
            rw [Nat.testBit_and, maskOf_testBit, maskOf_testBit]
            by_cases hmem : k ∈ σ.take a
            · have hmem' : k ∈ σ.take b := by
                have := List.take_append_drop a (σ.take b)
                rw [List.take_take, Nat.min_eq_left hab] at this
                rw [← this]; exact List.mem_append_left _ hmem
              simp [hmem, hmem']
            · simp [hmem]
          rcases Nat.le_total k1 k2 with hle | hle
          · left; rw [← he1, ← he2]; exact hsub_tk k1 k2 hle
          · right; rw [← he1, ← he2]; exact hsub_tk k2 k1 hle
        have hsub_lift : ∀ a b, isSub (a &&& ((1 <<< s) - 1)) (b &&& ((1 <<< s) - 1)) = true →
            isSub (a >>> s) (b >>> s) = true → isSub a b = true := fun a b hlo hhi => by
          apply (isSub_iff_and _ _).mpr; apply Nat.eq_of_testBit_eq; intro k
          rw [Nat.testBit_and]
          by_cases hks : k < s
          · have h1' := congrArg (fun t => t.testBit k) ((isSub_iff_and _ _).mp hlo)
            rw [Nat.testBit_and, Nat.testBit_and, Nat.testBit_and] at h1'
            have hmk : ((1 <<< s) - 1).testBit k = true := by rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one]; exact decide_eq_true hks
            simpa [hmk] using h1'
          · have h2' := congrArg (fun t => t.testBit (k - s)) ((isSub_iff_and _ _).mp hhi)
            rw [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_shiftRight,
                Nat.add_sub_of_le (by omega : s ≤ k)] at h2'
            exact h2'
        have hnc := hac z1 hz1A z2 hz2A hne
        have hlo_iff : ∀ a b, a ≤ s → b ≤ s →
            isSub (((1 <<< s) - 1) - ((1 <<< (s - a)) - 1)) (((1 <<< s) - 1) - ((1 <<< (s - b)) - 1)) = decide (a ≤ b) :=
          fun a b ha hb => suffixMasks_sub_iff s a b hs ha hb
        have hpc_lt : ∀ u v, (∀ b, u.testBit b = true → b < m) → (∀ b, v.testBit b = true → b < m) → isSub u v = true → u ≠ v → M2ExactRamsey.popCount m u < M2ExactRamsey.popCount m v := fun u v hu hv hsu hnu => by
          have h1' := hpc_eq_card z1 (hsub z1 hz1A).2
          have h2' := hpc_eq_card z2 (hsub z2 hz2A).2
          have hchk : ∀ u0 v0, (∀ b, u0.testBit b = true → b < m) → (∀ b, v0.testBit b = true → b < m) →
              isSub u0 v0 = true → u0 ≠ v0 →
              (bits.filter (fun b => u0.testBit b)).length < (bits.filter (fun b => v0.testBit b)).length := by
            intro u0 v0 hu hv hsu' hnu'
            have hsub_l : ∀ b ∈ bits.filter (fun b => u0.testBit b), b ∈ bits.filter (fun b => v0.testBit b) := fun b hb => by
              have hb' := List.mem_filter.mp hb
              refine List.mem_filter.mpr ⟨hb'.1, ?_⟩
              have ht := congrArg (fun t => t.testBit b) ((isSub_iff_and _ _).mp hsu')
              rw [Nat.testBit_and, hb'.2, Bool.true_and] at ht; exact ht
            have hex : ∃ b, u0.testBit b = false ∧ v0.testBit b = true := by
              apply Classical.byContradiction; intro hn
              apply hnu'; apply Nat.eq_of_testBit_eq; intro b
              cases hbu : u0.testBit b <;> cases hbv : v0.testBit b
              · rfl
              · exact absurd ⟨b, hbu, hbv⟩ hn
              · have ht := congrArg (fun t => t.testBit b) ((isSub_iff_and _ _).mp hsu')
                rw [Nat.testBit_and, hbu, hbv] at ht; cases ht
              · rfl
            obtain ⟨b0, hb0u, hb0v⟩ := hex
            have hb0m : b0 ∈ bits.filter (fun b => v0.testBit b) := List.mem_filter.mpr ⟨List.mem_range.mpr (hv b0 hb0v), hb0v⟩
            have hb0n : b0 ∉ bits.filter (fun b => u0.testBit b) := fun h => by have := (List.mem_filter.mp h).2; rw [hb0u] at this; cases this
            have hlen_le : ∀ (xs ys : List Nat), xs.Nodup → (∀ x ∈ xs, x ∈ ys) → xs.length ≤ ys.length := by
              intro xs; induction xs with
              | nil => intro _ _ _; simp
              | cons a rs ih =>
                intro ys hnd' hs'
                have h1 := hs' a List.mem_cons_self
                have hr := ih (ys.erase a) (List.nodup_cons.mp hnd').2 (fun z hz =>
                  (List.mem_erase_of_ne (fun (e : z = a) => (List.nodup_cons.mp hnd').1 (e ▸ hz))).mpr (hs' z (List.mem_cons_of_mem a hz)))
                have he := List.length_erase_of_mem h1; have hpos := List.length_pos_of_mem h1
                simp only [List.length_cons] at *; omega
            have hl := hlen_le _ ((bits.filter (fun b => v0.testBit b)).erase b0) (hbits_nd.filter _) (fun b hb =>
              (List.mem_erase_of_ne (fun (e : b = b0) => hb0n (e ▸ hb))).mpr (hsub_l b hb))
            have her := List.length_erase_of_mem hb0m; have hpos := List.length_pos_of_mem hb0m
            omega
          have hlu : (bits.filter (fun b => u.testBit b)).length = M2ExactRamsey.popCount m u := by
            rw [M2ExactRamsey.popCount_eq_list_sum]
            have : ∀ ys : List Nat, (ys.filter (fun b => u.testBit b)).length = (ys.map (fun b => if u.testBit b then 1 else 0)).sum := by
              intro ys; induction ys with | nil => rfl | cons y rs ih => simp only [List.filter_cons, List.map_cons, List.sum_cons]; cases hb : u.testBit y <;> simp only [Bool.false_eq_true, ite_true, ite_false, List.length_cons, Nat.zero_add, ih] <;> omega
            exact this bits
          have hlv : (bits.filter (fun b => v.testBit b)).length = M2ExactRamsey.popCount m v := by
            rw [M2ExactRamsey.popCount_eq_list_sum]
            have : ∀ ys : List Nat, (ys.filter (fun b => v.testBit b)).length = (ys.map (fun b => if v.testBit b then 1 else 0)).sum := by
              intro ys; induction ys with | nil => rfl | cons y rs ih => simp only [List.filter_cons, List.map_cons, List.sum_cons]; cases hb : v.testBit y <;> simp only [Bool.false_eq_true, ite_true, ite_false, List.length_cons, Nat.zero_add, ih] <;> omega
            exact this bits
          rw [← hlu, ← hlv]; exact hchk u v hu hv hsu hnu
        rcases hsub_chain with h12 | h21
        · -- z1 >>> s <= z2 >>> s => MUST have i2 < i1 (else z1 <= z2!)
          have hi_gt : i2 < i1 := by
            apply Classical.byContradiction; intro hge
            have hlo : isSub (z1 &&& ((1 <<< s) - 1)) (z2 &&& ((1 <<< s) - 1)) = true := by
              rw [hzi1, hzi2, hlo_iff i1 i2 hi1 hi2]; exact decide_eq_true (by omega)
            have := hsub_lift z1 z2 hlo h12
            simp [isComp, this] at hnc
          have hj_lt : (toP z1).2 < (toP z2).2 := by

            have hne_sh' : z1 >>> s ≠ z2 >>> s := fun e => by
              have hlo : isSub (z2 &&& ((1 <<< s) - 1)) (z1 &&& ((1 <<< s) - 1)) = true := by
                rw [hzi1, hzi2, hlo_iff i2 i1 hi2 hi1]; exact decide_eq_true (by omega)
              have := hsub_lift z2 z1 hlo (by rw [e]; exact isSub_refl _)
              simp [isComp, this] at hnc
            exact hpc_lt (z1 >>> s) (z2 >>> s) (fun b hb => List.mem_range.mp (hshr_bits z1 (hsub z1 hz1A).2 b hb)) (fun b hb => List.mem_range.mp (hshr_bits z2 (hsub z2 hz2A).2 b hb)) h12 hne_sh'
          left; exact ⟨hj_lt, by rw [hpc_i1, hpc_i2]; exact hi_gt⟩
        · -- z2 >>> s <= z1 >>> s => MUST have i1 < i2
          have hi_lt : i1 < i2 := by
            apply Classical.byContradiction; intro hge
            have hlo : isSub (z2 &&& ((1 <<< s) - 1)) (z1 &&& ((1 <<< s) - 1)) = true := by
              rw [hzi1, hzi2, hlo_iff i2 i1 hi2 hi1]; exact decide_eq_true (by omega)
            have := hsub_lift z2 z1 hlo h21
            simp [isComp, this] at hnc
          have hj_gt : (toP z2).2 < (toP z1).2 := by
            have hne_sh : z2 >>> s ≠ z1 >>> s := fun e => by
              have hlo : isSub (z1 &&& ((1 <<< s) - 1)) (z2 &&& ((1 <<< s) - 1)) = true := by
                rw [hzi1, hzi2, hlo_iff i1 i2 hi1 hi2]; exact decide_eq_true (by omega)
              have := hsub_lift z1 z2 hlo (by rw [e]; exact isSub_refl _)
              simp [isComp, this] at hnc
            have hswap_lt : ∀ (u v : Nat), (∀ b, u.testBit b = true → b < m) → (∀ b, v.testBit b = true → b < m) →
                isSub u v = true → u ≠ v → M2ExactRamsey.popCount m u < M2ExactRamsey.popCount m v := fun u v hu hv hsu hnu => by
              have hlen_u : (bits.filter (fun b => u.testBit b)).length = M2ExactRamsey.popCount m u := by
                rw [M2ExactRamsey.popCount_eq_list_sum]
                have : ∀ ys : List Nat, (ys.filter (fun b => u.testBit b)).length = (ys.map (fun b => if u.testBit b then 1 else 0)).sum := by
                  intro ys; induction ys with | nil => rfl | cons y rs ih => simp only [List.filter_cons, List.map_cons, List.sum_cons]; cases u.testBit y <;> simp [ih] <;> omega
                exact this bits
              have hlen_v : (bits.filter (fun b => v.testBit b)).length = M2ExactRamsey.popCount m v := by
                rw [M2ExactRamsey.popCount_eq_list_sum]
                clear hsu hnu
                have : ∀ ys : List Nat, (ys.filter (fun b => v.testBit b)).length = (ys.map (fun b => if v.testBit b then 1 else 0)).sum := by
                  intro ys; induction ys with | nil => rfl | cons y rs ih => simp only [List.filter_cons, List.map_cons, List.sum_cons]; cases v.testBit y <;> simp [ih] <;> omega
                exact this bits
              rw [← hlen_u, ← hlen_v]
              have hsub_l : ∀ b ∈ bits.filter (fun b => u.testBit b), b ∈ bits.filter (fun b => v.testBit b) := fun b hb => by
                have hb' := List.mem_filter.mp hb
                refine List.mem_filter.mpr ⟨hb'.1, ?_⟩
                have ht := congrArg (fun t => t.testBit b) ((isSub_iff_and _ _).mp hsu)
                rw [Nat.testBit_and, hb'.2, Bool.true_and] at ht; exact ht
              have hex : ∃ b, u.testBit b = false ∧ v.testBit b = true := by
                apply Classical.byContradiction; intro hn
                apply hnu; apply Nat.eq_of_testBit_eq; intro b
                cases hbu : u.testBit b <;> cases hbv : v.testBit b
                · rfl
                · exact absurd ⟨b, hbu, hbv⟩ hn
                · have ht := congrArg (fun t => t.testBit b) ((isSub_iff_and _ _).mp hsu)
                  rw [Nat.testBit_and, hbu, hbv] at ht; cases ht
                · rfl
              obtain ⟨b0, hb0u, hb0v⟩ := hex
              have hb0m : b0 ∈ bits.filter (fun b => v.testBit b) := List.mem_filter.mpr ⟨List.mem_range.mpr (hv b0 hb0v), hb0v⟩
              have hb0n : b0 ∉ bits.filter (fun b => u.testBit b) := fun h => by have := (List.mem_filter.mp h).2; rw [hb0u] at this; cases this
              have hlen_le : ∀ (xs ys : List Nat), xs.Nodup → (∀ x ∈ xs, x ∈ ys) → xs.length ≤ ys.length := by
                intro xs; induction xs with
                | nil => intro _ _ _; simp
                | cons a rs ih =>
                  intro ys hnd' hs'
                  have h1 := hs' a List.mem_cons_self
                  have hr := ih (ys.erase a) (List.nodup_cons.mp hnd').2 (fun z hz =>
                    (List.mem_erase_of_ne (fun (e : z = a) => (List.nodup_cons.mp hnd').1 (e ▸ hz))).mpr (hs' z (List.mem_cons_of_mem a hz)))
                  have he := List.length_erase_of_mem h1; have hpos := List.length_pos_of_mem h1
                  simp only [List.length_cons] at *; omega
              have hl := hlen_le _ ((bits.filter (fun b => v.testBit b)).erase b0) (hbits_nd.filter _) (fun b hb =>
                (List.mem_erase_of_ne (fun (e : b = b0) => hb0n (e ▸ hb))).mpr (hsub_l b hb))
              have her := List.length_erase_of_mem hb0m; have hpos := List.length_pos_of_mem hb0m
              omega
            exact hswap_lt (z2 >>> s) (z1 >>> s)
              (fun b hb => List.mem_range.mp (hshr_bits z2 (hsub z2 hz2A).2 b hb))
              (fun b hb => List.mem_range.mp (hshr_bits z1 (hsub z1 hz1A).2 b hb)) h21 hne_sh
          right; exact ⟨hj_gt, by rw [hpc_i1, hpc_i2]; exact hi_lt⟩
    let pf : Nat × Nat → Nat := fun p => wk7n (p.1 + p.2) * M2ExactRamsey.choose m p.2
    have hsum_eq : (Fσ.map wt).sum = (pts.map pf).sum := by
      simp only [pts, List.map_map]; congr 1; apply List.map_congr_left; intro z hz
      have hzA := (List.mem_filter.mp hz).1
      simp only [Function.comp, wt, pf, toP, hw7_eq z (hsub z hzA), hpc_split z (hsub z hzA).2]
    rw [hsum_eq, ← sortByJ_sum pf pts]
    have hgs := gridVal_sound s m 15 (sortByJ pts) (s + 1) (m + 1) (by omega)
      (fun p hp => hpt_bnd p ((sortByJ_mem p pts).mp hp))
      (sortByJ_pairwise pts hpts_anti)
      (fun p hp => by have ⟨h1, h2⟩ := hpt_bnd p ((sortByJ_mem p pts).mp hp); omega)
    have hcert := decide_eq_true_eq.mp (List.all_eq_true.mp gridVal_cert s (List.mem_range.mpr (by omega)))
    exact Nat.le_trans hgs hcert
  -- Step 3: average over all m! permutations
  have hsum_le : ∀ (qs : List (List Nat)), (∀ σ ∈ qs, ((A.filter (fun z => (z >>> s) ∈ chainMasks σ)).map wt).sum ≤ gridCap s) →
      (qs.map (fun σ => ((A.filter (fun z => (z >>> s) ∈ chainMasks σ)).map wt).sum)).sum ≤ qs.length * gridCap s := by
    intro qs; induction qs with
    | nil => intro _; simp
    | cons σ rs ih =>
      intro hqs; simp only [List.map_cons, List.sum_cons, List.length_cons]
      have h1 := hqs σ List.mem_cons_self
      have h2 := ih (fun σ' hσ' => hqs σ' (List.mem_cons_of_mem σ hσ'))
      rw [Nat.add_mul, Nat.one_mul]; omega
  have hbound : M2ExactRamsey.fact m * sumW7 A ≤ M2ExactRamsey.fact m * gridCap s := by
    rw [← hdc, ← hps_len]; exact hsum_le ps hchain_le
  exact Nat.le_of_mul_le_mul_left hbound hm_pos

end R4Exact

#print axioms R4Exact.lym_nested_grid
