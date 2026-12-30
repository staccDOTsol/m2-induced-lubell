/-
  R4Cut5Main.lean - Final assembly of `cutB_b5_le_157`:
  For any Fishburn family F in B_7 (1..126) and any B1 in F with popCount7 B1 = 5
  and a strict upper y in F such that every non-maximal x in F satisfies isSub x B1 = true:
    sumW7 F <= 157.

  Zero Mathlib, zero `sorry`, zero `native_decide`, standard axioms only.
  Author: Jarett Dunn (@staccoverflow).
-/
import R4Core
import R4H2
import R4Sym
import R4MaxM
import R4Nested
import R4Cut
import R4Cut5
import R4Cut5Grid
import R4Cut5Lr1

namespace R4Exact

-- Helper: dual of sort_singletons_nested for level-6 co-singletons {127 ^^^ (1 <<< i) : i in H}
-- (works for any subset H of {0..4}, even when 126 = 127 ^^^ 1 is used with bit 0 = 0!)
private theorem sort_cosingletons_nested (F Lr : List Nat) (H : List Nat)
    (hfb : isFishburnProp F)
    (hLr_F : ∀ x ∈ Lr, x ∈ F)
    (hLr_b5 : ∀ x ∈ Lr, 1 ≤ x ∧ x ≤ 30)
    (hH_nd : H.Nodup)
    (hH_sub : ∀ i ∈ H, i < 5 ∧ (127 ^^^ (1 <<< i)) ∈ F) :
    ∃ p : Nat → Nat, isPerm7 p ∧ p 5 = 5 ∧ p 6 = 6 ∧
      (∀ x ∈ Lr, ∃ r ≤ H.length,
        (permMask7 p x &&& ((1 <<< H.length) - 1)) = ((1 <<< H.length) - 1) - ((1 <<< (H.length - r)) - 1)) := by
  let ple : Nat → Nat → Prop := fun a b =>
    ∀ x ∈ Lr, isLt x (127 ^^^ (1 <<< a)) = true → isSub x (127 ^^^ (1 <<< b)) = true
  have htot : ∀ a ∈ H, ∀ b ∈ H, ple a b ∨ ple b a := fun a ha b hb => by
    by_cases heq : a = b
    · subst heq; left; intro x _ h; exact (Bool.and_eq_true _ _ |>.mp h).2
    · have ha' := hH_sub a ha; have hb' := hH_sub b hb
      have hpc_eq : popCount7 (127 ^^^ (1 <<< a)) = popCount7 (127 ^^^ (1 <<< b)) := by
        have ha5 : a=0∨a=1∨a=2∨a=3∨a=4 := by omega
        have hb5 : b=0∨b=1∨b=2∨b=3∨b=4 := by omega
        rcases ha5 with rfl|rfl|rfl|rfl|rfl <;> rcases hb5 with rfl|rfl|rfl|rfl|rfl <;> decide
      have hne_m : 127 ^^^ (1 <<< a) ≠ 127 ^^^ (1 <<< b) := fun e => by
        have htb := congrArg (fun z => z.testBit a) e
        have ha5 : a=0∨a=1∨a=2∨a=3∨a=4 := by omega
        have hb5 : b=0∨b=1∨b=2∨b=3∨b=4 := by omega
        rcases ha5 with rfl|rfl|rfl|rfl|rfl <;> rcases hb5 with rfl|rfl|rfl|rfl|rfl <;>
          first | (exact absurd rfl heq) | (exfalso; revert htb; decide)
      have hlt_a : 127 ^^^ (1 <<< a) < 128 := by
        have ha5 : a=0∨a=1∨a=2∨a=3∨a=4 := by omega
        rcases ha5 with h|h|h|h|h <;> (rw [h]; decide)
      have hlt_b : 127 ^^^ (1 <<< b) < 128 := by
        have hb5 : b=0∨b=1∨b=2∨b=3∨b=4 := by omega
        rcases hb5 with h|h|h|h|h <;> (rw [h]; decide)
      have hinc := incomp_of_popCount7_eq _ _ hlt_a hlt_b hne_m hpc_eq
      rcases downset_total_of_fishburn F hfb _ _ ha'.2 hb'.2 hinc with hl | hr
      · left; intro x hx hlt; exact hl x (hLr_F x hx) hlt
      · right; intro x hx hlt; exact hr x (hLr_F x hx) hlt
  -- Sort H by ple (increasing downset? Wait: we want D(a_0) >= D(a_1) >= ..., so ple a_j a_i for i < j)
  have hsort : ∀ xs : List Nat, xs.Nodup → (∀ w ∈ xs, w < 5) →
      (∀ a ∈ xs, ∀ b ∈ xs, ple a b ∨ ple b a) →
      ∃ ys : List Nat, ys.Nodup ∧ ys.length = xs.length ∧ (∀ a, a ∈ ys ↔ a ∈ xs) ∧
        ys.Pairwise (fun a b => ple b a) := by
    intro xs; induction xs with
    | nil => intro _ _ _; exact ⟨[], by simp, rfl, by simp, List.Pairwise.nil⟩
    | cons x rs ih =>
      intro hnd hlt5 ht
      obtain ⟨ys, hynd, hylen, hyeq, hypw⟩ := ih (List.nodup_cons.mp hnd).2
        (fun w hw => hlt5 w (List.mem_cons_of_mem x hw))
        (fun a ha b hb => ht a (List.mem_cons_of_mem x ha) b (List.mem_cons_of_mem x hb))
      -- Insert x into ys preserving Pairwise (fun a b => ple b a)
      have hins : ∀ (zs : List Nat), zs.Nodup → x ∉ zs → (∀ w ∈ zs, w < 5) → zs.Pairwise (fun a b => ple b a) →
          (∀ z ∈ zs, ple x z ∨ ple z x) →
          ∃ ws : List Nat, ws.Nodup ∧ ws.length = zs.length + 1 ∧ (∀ a, a ∈ ws ↔ a = x ∨ a ∈ zs) ∧
            ws.Pairwise (fun a b => ple b a) := by
        intro zs; induction zs with
        | nil => intro _ _ _ _ _; exact ⟨[x], by simp, rfl, by simp, List.pairwise_singleton _ _⟩
        | cons z zs ihz =>
          intro hznd hxz hz5 hzpw hzx
          rcases hzx z List.mem_cons_self with hple_xz | hple_zx
          · -- ple x z => z goes before x!
            obtain ⟨ws, hwnd, hwlen, hweq, hwpw⟩ := ihz (List.nodup_cons.mp hznd).2
              (fun hm => hxz (List.mem_cons_of_mem z hm)) (fun w hw => hz5 w (List.mem_cons_of_mem z hw))
              (List.pairwise_cons.mp hzpw).2
              (fun w hw => hzx w (List.mem_cons_of_mem z hw))
            refine ⟨z :: ws, List.nodup_cons.mpr ⟨fun hm => by
                rcases (hweq z).mp hm with e | hm'
                · exact hxz (e ▸ List.mem_cons_self)
                · exact (List.nodup_cons.mp hznd).1 hm', hwnd⟩,
              by simp [hwlen], fun a => by
                rw [List.mem_cons, hweq]; constructor
                · rintro (rfl | rfl | ha); exact Or.inr List.mem_cons_self; exact Or.inl rfl; exact Or.inr (List.mem_cons_of_mem z ha)
                · rintro (rfl | ha); exact Or.inr (Or.inl rfl)
                  rcases List.mem_cons.mp ha with rfl | ha'; exact Or.inl rfl; exact Or.inr (Or.inr ha'),
              List.pairwise_cons.mpr ⟨fun w hw => by
                rcases (hweq w).mp hw with rfl | hw'
                · exact hple_xz
                · exact (List.pairwise_cons.mp hzpw).1 w hw', hwpw⟩⟩
          · -- ple z x => x goes before z!
            refine ⟨x :: z :: zs, List.nodup_cons.mpr ⟨hxz, hznd⟩, rfl, by simp,
              List.pairwise_cons.mpr ⟨fun w hw => by
                rcases List.mem_cons.mp hw with rfl | hw'
                · exact hple_zx
                · have hzw := (List.pairwise_cons.mp hzpw).1 w hw'
                  intro y hy hlt; exact hple_zx y hy (by
                    have hsub := hzw y hy hlt
                    have hlt_y : isLt y (127 ^^^ (1 <<< z)) = true := by
                      have hne : y ≠ 127 ^^^ (1 <<< z) := fun e => by
                        have hLr_u := (hLr_b5 y hy).2
                        have hz_lt : z < 5 := hz5 z List.mem_cons_self
                        have hz5' : z=0∨z=1∨z=2∨z=3∨z=4 := by omega
                        have hge64 : 64 ≤ 127 ^^^ (1 <<< z) := by
                          rcases hz5' with h|h|h|h|h <;> (rw [h]; decide)
                        omega
                      simp [isLt, hsub, hne]
                    exact hlt_y), hzpw⟩⟩
      have hxny : x ∉ ys := fun hm => (List.nodup_cons.mp hnd).1 ((hyeq x).mp hm)
      obtain ⟨ws, hwnd, hwlen, hweq, hwpw⟩ := hins ys hynd hxny
        (fun w hw => hlt5 w (List.mem_cons_of_mem x ((hyeq w).mp hw))) hypw
        (fun z hz => ht x List.mem_cons_self z (List.mem_cons_of_mem x ((hyeq z).mp hz)))
      exact ⟨ws, hwnd, by rw [hwlen, hylen]; simp, fun a => by simp [hweq, hyeq], hwpw⟩
  obtain ⟨ys, hynd, hylen, hyeq, hypw⟩ := hsort H hH_nd (fun w hw => (hH_sub w hw).1) htot
  -- Build perm sending ys[i] -> i (fixing 5 and 6)
  let rest := [0,1,2,3,4].filter (fun k => !ys.contains k)
  let ord := ys ++ rest
  have hord_nd : ord.Nodup := by
    rw [List.nodup_append]
    refine ⟨hynd, (by decide : ([0,1,2,3,4] : List Nat).Nodup).filter _, fun a ha b hb he => ?_⟩
    subst he; have hf := (List.mem_filter.mp hb).2; have hc := List.contains_iff_mem.mpr ha; rw [hc] at hf; cases hf
  have hord_lt : ∀ k ∈ ord, k < 5 := fun k hk => by
    rcases List.mem_append.mp hk with h | h
    · exact (hH_sub k ((hyeq k).mp h)).1
    · have hm := (List.mem_filter.mp h).1; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl|rfl|rfl|rfl|rfl <;> decide
  have hord_len : ord.length = 5 := by
    have hf := list_len_filter_add [0,1,2,3,4] (fun k => ys.contains k)
    have h1 : ([0,1,2,3,4].filter (fun k => ys.contains k)).length = ys.length := by
      have ha : ∀ k ∈ [0,1,2,3,4].filter (fun k => ys.contains k), k ∈ ys := fun k hk =>
        List.contains_iff_mem.mp (List.mem_filter.mp hk).2
      have hb : ∀ k ∈ ys, k ∈ [0,1,2,3,4].filter (fun k => ys.contains k) := fun k hk =>
        List.mem_filter.mpr ⟨by
          have := (hH_sub k ((hyeq k).mp hk)).1; have hk5 : k=0∨k=1∨k=2∨k=3∨k=4 := by omega
          rcases hk5 with rfl|rfl|rfl|rfl|rfl <;> decide, List.contains_iff_mem.mpr hk⟩
      have hl1 := list_len_le_of_nodup_subset _ _ ((by decide : ([0,1,2,3,4] : List Nat).Nodup).filter _) ha
      have hl2 := list_len_le_of_nodup_subset _ _ hynd hb; omega
    simp only [ord, List.length_append, rest, List.length_cons, List.length_nil] at hf ⊢; omega
  have hmem_all : ∀ k < 5, k ∈ ord := fun k hk => by
    by_cases hy : k ∈ ys
    · exact List.mem_append_left _ hy
    · exact List.mem_append_right _ (List.mem_filter.mpr ⟨by
        have hk5 : k=0∨k=1∨k=2∨k=3∨k=4 := by omega
        rcases hk5 with rfl|rfl|rfl|rfl|rfl <;> decide, by simp [hy]⟩)
  have hidx_get : ∀ (xs : List Nat) (x : Nat) (hx : x ∈ xs),
      xs[xs.idxOf x]'(List.idxOf_lt_length_of_mem hx) = x := by
    intro xs x hx; induction xs with
    | nil => cases hx
    | cons z zs ih =>
      by_cases hzx : z = x
      · subst hzx; simp [List.idxOf_cons_self]
      · have hb := beq_false_of_ne hzx
        have hx' := (List.mem_cons.mp hx).resolve_left (Ne.symm hzx)
        have hih := ih hx'
        simp only [List.idxOf_cons, hb]; exact hih
  let p : Nat → Nat := fun k => if k < 5 then ord.idxOf k else k
  have hp : isPerm7 p := ⟨fun k hk => by
      by_cases h5 : k < 5
      · simp only [p, h5, ↓reduceIte]; have := List.idxOf_lt_length_of_mem (hmem_all k h5); omega
      · simp only [p, h5, ↓reduceIte]; exact hk,
    fun a b ha hb he => by
      by_cases h5a : a < 5 <;> by_cases h5b : b < 5
      · simp only [p, h5a, h5b, ↓reduceIte] at he
        have h1 := hidx_get ord a (hmem_all a h5a)
        have h2 := hidx_get ord b (hmem_all b h5b)
        rw [← h1, ← h2]; congr 1
      · simp only [p, h5a, h5b, ↓reduceIte] at he; have := List.idxOf_lt_length_of_mem (hmem_all a h5a); omega
      · simp only [p, h5a, h5b, ↓reduceIte] at he; have := List.idxOf_lt_length_of_mem (hmem_all b h5b); omega
      · simp only [p, h5a, h5b, ↓reduceIte] at he; exact he⟩
  have h5 : p 5 = 5 := by simp [p]
  have h6 : p 6 = 6 := by simp [p]
  have hys_le : ys.length ≤ 5 := by
    simp only [ord, List.length_append] at hord_len; omega
  have hpmap : ∀ i (hi : i < ys.length), p ys[i] = i := fun i hi => by
    have hlt5 : ys[i] < 5 := (hH_sub _ ((hyeq _).mp (List.getElem_mem hi))).1
    simp only [p, hlt5, ↓reduceIte]
    have hget : ord[i]'(by simp [ord]; omega) = ys[i] := by simp [ord, List.getElem_append_left hi]
    rw [← hget]
    exact by
      have : ∀ (xs : List Nat), xs.Nodup → ∀ k, (hk : k < xs.length) → xs.idxOf xs[k] = k := by
        intro xs; induction xs with
        | nil => intro _ k hk; simp at hk
        | cons z zs ih =>
          intro hn k hk; cases k with
          | zero => simp [List.idxOf_cons_self]
          | succ k' =>
            have hne : z ≠ zs[k']'(by simp at hk; omega) := fun e => (List.nodup_cons.mp hn).1 (e ▸ List.getElem_mem _)
            have hb := beq_false_of_ne hne
            have hih := ih (List.nodup_cons.mp hn).2 k' (by simp at hk; omega)
            simp only [List.getElem_cons_succ, List.idxOf_cons, hb, hih]; rfl
      exact this ord hord_nd i (by simp [ord]; omega)
  refine ⟨p, hp, h5, h6, fun x hx => ?_⟩
  -- For x in Lr: bits i in 0..h-1 satisfy: if bit j is false then all bits i < j are false!
  have hmono : ∀ i j, i < j → j < ys.length →
      (permMask7 p x).testBit j = false → (permMask7 p x).testBit i = false := fun i j hij hj hfj => by
    have hi : i < ys.length := by omega
    have hbi : ys[i] < 5 := (hH_sub _ ((hyeq _).mp (List.getElem_mem hi))).1
    have hbj : ys[j] < 5 := (hH_sub _ ((hyeq _).mp (List.getElem_mem hj))).1
    have hple_ji : ple ys[j] ys[i] := List.pairwise_iff_getElem.mp hypw i j hi hj hij
    have hx_j : x.testBit ys[j] = false := by
      have := permMask7_testBit_of_eq p hp x ys[j] j (by omega) (hpmap j hj)
      rw [← this]; exact hfj
    have hlt_j : isLt x (127 ^^^ (1 <<< ys[j])) = true := by
      have hne : x ≠ 127 ^^^ (1 <<< ys[j]) := fun e => by
        have := (hLr_b5 x hx).2
        have hge64 : 64 ≤ 127 ^^^ (1 <<< ys[j]) := by
          have : ys[j]=0∨ys[j]=1∨ys[j]=2∨ys[j]=3∨ys[j]=4 := by omega
          rcases this with e'|e'|e'|e'|e' <;> (rw [e']; decide)
        omega
      have hsub_j : isSub x (127 ^^^ (1 <<< ys[j])) = true := by
        simp only [isSub, beq_iff_eq]; apply Nat.eq_of_testBit_eq; intro k
        rw [Nat.testBit_and]
        by_cases hk : k = ys[j]
        · subst hk; rw [hx_j]; simp
        · by_cases hk5 : k < 5
          · have hb1 : (127 ^^^ (1 <<< ys[j])).testBit k = true := by
              have hbase_k : (127 : Nat).testBit k = true := by
                have : k=0∨k=1∨k=2∨k=3∨k=4 := by omega
                rcases this with rfl|rfl|rfl|rfl|rfl <;> rfl
              rw [Nat.testBit_xor, hbase_k, M2ExactRamsey.testBit_one_shiftLeft]
              simp [hk]
            rw [hb1]; simp
          · have hxlt : x < 2 ^ k := by
              have := (hLr_b5 x hx).2; have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 5 ≤ k); omega
            rw [Nat.testBit_lt_two_pow hxlt]; simp
      simp [isLt, hsub_j, hne]
    have hsub_i := hple_ji x hx hlt_j
    have htb_i := congrArg (fun (z : Nat) => z.testBit ys[i]) (by simpa [isSub] using hsub_i)
    have hci_f : (127 ^^^ (1 <<< ys[i])).testBit ys[i] = false := by
      have : ys[i]=0∨ys[i]=1∨ys[i]=2∨ys[i]=3∨ys[i]=4 := by omega
      rcases this with e'|e'|e'|e'|e' <;> (rw [e']; decide)
    rw [Nat.testBit_and, hci_f] at htb_i
    have hxi_f : x.testBit ys[i] = false := by simpa using htb_i
    have := permMask7_testBit_of_eq p hp x ys[i] i (by omega) (hpmap i hi)
    rw [this]; exact hxi_f
  -- Any monotone boolean vector of length h <= 5 gives a suffix mask!
  have hsuff_bit : ∀ h r k : Nat, h ≤ 5 → r ≤ h → k < h →
      (((1 <<< h) - 1) - ((1 <<< (h - r)) - 1)).testBit k =
      (((1 <<< (h + 1)) - 1) - ((1 <<< (h - r)) - 1)).testBit k := by
    have hall : (List.range 6).all (fun h => (List.range (h + 1)).all (fun r => (List.range h).all (fun k =>
      (((1 <<< h) - 1) - ((1 <<< (h - r)) - 1)).testBit k ==
      (((1 <<< (h + 1)) - 1) - ((1 <<< (h - r)) - 1)).testBit k))) = true := by decide
    intro h r k hh hr hk
    have h1 := List.all_eq_true.mp hall h (List.mem_range.mpr (by omega))
    have h2 := List.all_eq_true.mp h1 r (List.mem_range.mpr (by omega))
    exact beq_iff_eq.mp (List.all_eq_true.mp h2 k (List.mem_range.mpr hk))
  have hsuff_top : ∀ h r : Nat, h < 5 → r ≤ h →
      (((1 <<< (h + 1)) - 1) - ((1 <<< (h - r)) - 1)).testBit h = true := by
    have hall : (List.range 5).all (fun h => (List.range (h + 1)).all (fun r =>
      (((1 <<< (h + 1)) - 1) - ((1 <<< (h - r)) - 1)).testBit h)) = true := by decide
    intro h r hh hr
    have h1 := List.all_eq_true.mp hall h (List.mem_range.mpr hh)
    exact List.all_eq_true.mp h1 r (List.mem_range.mpr (by omega))
  have hsuff : ∀ (h z : Nat), h ≤ 5 →
      (∀ i j, i < j → j < h → z.testBit j = false → z.testBit i = false) →
      ∃ r ≤ h, (z &&& ((1 <<< h) - 1)) = ((1 <<< h) - 1) - ((1 <<< (h - r)) - 1) := by
    intro h z hh hm
    induction h with
    | zero => exact ⟨0, by omega, by simp⟩
    | succ h ih =>
      have hm' : ∀ i j, i < j → j < h → z.testBit j = false → z.testBit i = false :=
        fun i j hij hj => hm i j hij (by omega)
      cases hbit : z.testBit h
      · refine ⟨0, by omega, ?_⟩
        apply Nat.eq_of_testBit_eq; intro k
        rw [Nat.testBit_and, Nat.sub_zero, Nat.sub_self, Nat.zero_testBit]
        by_cases hk : k < h + 1
        · have hz_k : z.testBit k = false := by
            by_cases hkh : k = h
            · rw [hkh]; exact hbit
            · exact hm k h (by omega) (by omega) hbit
          rw [hz_k]; simp
        · have hlt_m : ((1 <<< (h + 1)) - 1) < 2 ^ k := by
            simp only [Nat.shiftLeft_eq, Nat.one_mul]
            have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : h + 1 ≤ k)
            have := Nat.two_pow_pos (h + 1); omega
          rw [Nat.testBit_lt_two_pow hlt_m]; simp
      · obtain ⟨r, hr, heq⟩ := ih (by omega) hm'
        refine ⟨r + 1, by omega, ?_⟩
        rw [show h + 1 - (r + 1) = h - r from by omega]
        apply Nat.eq_of_testBit_eq; intro k
        by_cases hkh : k = h
        · subst hkh
          rw [Nat.testBit_and, hbit, Bool.true_and]
          have h1 : ((1 <<< (k + 1)) - 1).testBit k = true := by
            simp only [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one]; exact decide_eq_true (by omega)
          rw [h1, hsuff_top k r (by omega) hr]
        · by_cases hklt : k < h
          · have hck := congrArg (fun (w : Nat) => w.testBit k) heq
            rw [Nat.testBit_and] at hck ⊢
            have hm1 : ((1 <<< h) - 1).testBit k = true := by
              simp only [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one]; exact decide_eq_true hklt
            have hm2 : ((1 <<< (h + 1)) - 1).testBit k = true := by
              simp only [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one]; exact decide_eq_true (by omega)
            rw [hm1, Bool.and_true] at hck
            rw [hm2, Bool.and_true, hck, hsuff_bit h r k (by omega) hr hklt]
          · have hkgt : h + 1 ≤ k := by omega
            rw [Nat.testBit_and]
            have hm_lhs : ((1 <<< (h + 1)) - 1) < 2 ^ k := by
              simp only [Nat.shiftLeft_eq, Nat.one_mul]
              have := Nat.pow_le_pow_right (by decide : 0 < 2) hkgt
              have := Nat.two_pow_pos (h + 1); omega
            have hm_rhs : ((1 <<< (h + 1)) - 1) - ((1 <<< (h - r)) - 1) < 2 ^ k := by omega
            rw [Nat.testBit_lt_two_pow hm_lhs, Nat.testBit_lt_two_pow hm_rhs]; simp
  rw [← hylen]
  exact hsuff ys.length (permMask7 p x) (by omega) hmono

-- Helper: b5 perm preserves Lr subset {1..30, popCount7 >= 2}
private theorem map_b5_ge2_props (Lr : List Nat) (p : Nat → Nat) (hp : isPerm7 p) (h5 : p 5 = 5) (h6 : p 6 = 6)
    (hnd : Lr.Nodup) (hsub : ∀ x ∈ Lr, 1 ≤ x ∧ x ≤ 30 ∧ 2 ≤ popCount7 x) (hfb : isFishburnProp Lr) :
    let Lp := Lr.map (permMask7 p)
    Lp.Nodup ∧ (∀ x ∈ Lp, 1 ≤ x ∧ x ≤ 30 ∧ 2 ≤ popCount7 x) ∧ isFishburnProp Lp ∧ sumW7 Lp = sumW7 Lr := by
  refine ⟨map_nodup_of_inj hnd (fun u hu v hv he =>
      permMask7_inj p hp u v (by have := (hsub u hu).2.1; omega) (by have := (hsub v hv).2.1; omega) he),
    fun y hy => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
      have ⟨hx1, hx2, hx3⟩ := hsub x hx
      have hge := permMask7_mem_b7 p hp hx1 (by omega)
      have hb5 : (permMask7 p x).testBit 5 = false := by
        rw [permMask7_testBit_of_eq p hp x 5 5 (by omega) h5]; exact Nat.testBit_lt_two_pow (by omega : x < 32)
      have hb6 : (permMask7 p x).testBit 6 = false := by
        rw [permMask7_testBit_of_eq p hp x 6 6 (by omega) h6]; exact Nat.testBit_lt_two_pow (by omega : x < 64)
      have hlt32 : permMask7 p x < 32 :=
        if h : permMask7 p x < 32 then h else by
          exfalso; have hhi : permMask7 p x < 128 := by have := hge.2; omega
          by_cases h64 : 64 ≤ permMask7 p x
          · have : (permMask7 p x).testBit 6 = true := by rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
            rw [hb6] at this; cases this
          · have : (permMask7 p x).testBit 5 = true := by rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
            rw [hb5] at this; cases this
      have hpc' := permMask7_popCount7 p hp x
      have hne31 : permMask7 p x ≠ 31 := fun e => by
        rw [e] at hpc'; have : popCount7 31 = 5 := by decide
        have hle4 : popCount7 x ≤ 4 := by
          have : x=1∨x=2∨x=3∨x=4∨x=5∨x=6∨x=7∨x=8∨x=9∨x=10∨x=11∨x=12∨x=13∨x=14∨x=15∨
                 x=16∨x=17∨x=18∨x=19∨x=20∨x=21∨x=22∨x=23∨x=24∨x=25∨x=26∨x=27∨x=28∨x=29∨x=30 := by omega
          rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
        omega
      exact ⟨hge.1, by omega, by omega⟩,
    isFishburnProp_perm7 p hp Lr (fun x hx => by have := (hsub x hx).2.1; omega) hfb,
    sumW7_map_permMask7 p hp Lr⟩

-- =========================================================================
-- Main Theorem: cutB_b5_le_157
-- =========================================================================
theorem cutB_b5_le_157 (F : List Nat) (hnd : F.Nodup)
    (hsub : ∀ x ∈ F, 1 ≤ x ∧ x ≤ 126)
    (hfb : isFishburnProp F)
    (B1 y : Nat) (hB1 : B1 ∈ F) (hpop : popCount7 B1 = 5)
    (hy : y ∈ F) (hlt : isLt B1 y = true)
    (hcut : ∀ x ∈ F, (∃ z ∈ F, isLt x z = true) → isSub x B1 = true) :
    sumW7 F ≤ 157 := by
  -- Step 1: Canonicalize B1 = 31 and y = 63 via canonPerm7_isPerm7_and_maps!
  have hB1_b := hsub B1 hB1
  have hy_b := hsub y hy
  have hpop_y : popCount7 y = 6 := by
    have hpc_gt : popCount7 B1 < popCount7 y := by
      have hne : B1 ≠ y := by have := (Bool.and_eq_true _ _ |>.mp hlt).1; simpa using this
      have hsub : isSub B1 y = true := (Bool.and_eq_true _ _ |>.mp hlt).2
      have hbit : ∀ i, i < 7 → B1.testBit i = true → y.testBit i = true := fun i _ h => by
        have := congrArg (fun (z : Nat) => z.testBit i) (by simpa [isSub] using hsub)
        simp [Nat.testBit_and, h] at this; exact this
      have hdiff : ∃ i < 7, B1.testBit i = false ∧ y.testBit i = true := by
        cases h : (List.range 7).any (fun i => !B1.testBit i && y.testBit i)
        · exfalso; apply hne; apply Nat.eq_of_testBit_eq; intro k
          by_cases hk : k < 7
          · cases hb : B1.testBit k
            · have hf := List.any_eq_false.mp h k (List.mem_range.mpr hk)
              cases hyk : y.testBit k; rfl; simp [hb, hyk] at hf
            · rw [hbit k hk hb]
          · have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 7 ≤ k)
            rw [Nat.testBit_lt_two_pow (by omega : B1 < 2 ^ k), Nat.testBit_lt_two_pow (by omega : y < 2 ^ k)]
        · obtain ⟨i, hi, hxt⟩ := List.any_eq_true.mp h
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hxt
          exact ⟨i, List.mem_range.mp hi, hxt.1, hxt.2⟩
      obtain ⟨i0, hi0, hBf, hyt⟩ := hdiff
      have hpc_eq : ∀ z, popCount7 z = ((List.range 7).filter (fun i => z.testBit i)).length := fun z => by
        have hb : ∀ i k : Nat, k = 1 <<< i → (if (z &&& k != 0) = true then 1 else 0) = (if z.testBit i then 1 else 0) := by
          intro i k hk; subst hk
          have heq : (z &&& (1 <<< i) != 0) = z.testBit i := by
            apply Bool.eq_iff_iff.mpr; simp only [bne_iff_ne, ne_eq]
            exact ⟨fun hn => by
                cases ht : z.testBit i
                · exfalso; apply hn; apply Nat.eq_of_testBit_eq; intro j
                  rw [Nat.testBit_and, Nat.zero_testBit, M2ExactRamsey.testBit_one_shiftLeft]
                  by_cases hji : j = i
                  · subst hji; simp [ht]
                  · simp [hji]
                · rfl,
              fun ht hz => by have := congrArg (fun x => x.testBit i) hz; simp [Nat.testBit_and, ht] at this⟩
          rw [heq]
        simp only [popCount7, List.range_succ, List.range_zero, List.nil_append, List.filter_append,
          List.filter_cons, List.filter_nil, List.length_append, hb 0 1 rfl, hb 1 2 rfl, hb 2 4 rfl,
          hb 3 8 rfl, hb 4 16 rfl, hb 5 32 rfl, hb 6 64 rfl]
        cases z.testBit 0 <;> cases z.testBit 1 <;> cases z.testBit 2 <;> cases z.testBit 3 <;>
          cases z.testBit 4 <;> cases z.testBit 5 <;> cases z.testBit 6 <;> rfl
      rw [hpc_eq B1, hpc_eq y]
      have hnd1 := (List.nodup_range (n := 7)).filter (fun i => B1.testBit i)
      have hsub1 : ∀ i ∈ (List.range 7).filter (fun i => B1.testBit i), i ∈ ((List.range 7).filter (fun i => y.testBit i)).erase i0 := fun i hi => by
        have ⟨hri, hbi⟩ := List.mem_filter.mp hi
        exact (List.mem_erase_of_ne (fun (e : i = i0) => by rw [e, hBf] at hbi; cases hbi)).mpr
          (List.mem_filter.mpr ⟨hri, hbit i (List.mem_range.mp hri) hbi⟩)
      have hle := list_len_le_of_nodup_subset _ _ hnd1 hsub1
      have hi0m : i0 ∈ (List.range 7).filter (fun i => y.testBit i) := List.mem_filter.mpr ⟨List.mem_range.mpr hi0, hyt⟩
      have her := List.length_erase_of_mem hi0m
      have hpos := List.length_pos_of_mem hi0m; omega
    have hle6 : popCount7 y ≤ 6 := by
      have hall3 : (List.range' 1 126).all (fun t => decide (popCount7 t ≤ 6)) = true := by decide
      exact decide_eq_true_eq.mp (List.all_eq_true.mp hall3 y (List.mem_range'.mpr ⟨y - 1, by omega, by omega⟩))
    omega
  let p0 := canonPerm7 B1 y
  have ⟨hp0, hp0B, hp0y⟩ := canonPerm7_isPerm7_and_maps B1 y hB1_b hy_b hlt
  have hp0_31 : permMask7 p0 B1 = 31 := by
    simpa [hpop] using hp0B
  have hp0_63 : permMask7 p0 y = 63 := by
    simpa [hpop_y] using hp0y
  let F0 := F.map (permMask7 p0)
  have hF0_nd : F0.Nodup := map_nodup_of_inj hnd (fun u hu v hv he =>
    permMask7_inj p0 hp0 u v (by have := (hsub u hu).2; omega) (by have := (hsub v hv).2; omega) he)
  have hF0_sub : ∀ x ∈ F0, 1 ≤ x ∧ x ≤ 126 := fun x hx => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
    exact permMask7_mem_b7 p0 hp0 (hsub u hu).1 (hsub u hu).2
  have hF0_fb : isFishburnProp F0 := isFishburnProp_perm7 p0 hp0 F (fun u hu => by have := (hsub u hu).2; omega) hfb
  have h31_F0 : 31 ∈ F0 := hp0_31 ▸ List.mem_map_of_mem hB1
  have h63_F0 : 63 ∈ F0 := hp0_63 ▸ List.mem_map_of_mem hy
  have hF0_cut : ∀ x ∈ F0, (∃ z ∈ F0, isLt x z = true) → isSub x 31 = true := fun x hx ⟨z, hz, hxz⟩ => by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hz
    rw [permMask7_isLt p0 hp0 u v (by have := (hsub u hu).2; omega) (by have := (hsub v hv).2; omega)] at hxz
    have hsu := hcut u hu ⟨v, hv, hxz⟩
    rw [← hp0_31, permMask7_isSub p0 hp0 u B1 (by have := (hsub u hu).2; omega) (by omega)]; exact hsu
  have hF0_sum : sumW7 F0 = sumW7 F := sumW7_map_permMask7 p0 hp0 F
  rw [← hF0_sum]
  -- Step 2: Partition F0 into L (isLt x 31), {31}, RI (!isSub z 31)
  let L := F0.filter (fun x => isLt x 31)
  let RI := F0.filter (fun z => !isSub z 31)
  let S := L.filter (fun x => popCount7 x == 1)
  let Lr := L.filter (fun x => popCount7 x != 1)
  have hsum_F0 : sumW7 F0 = sumW7 S + sumW7 Lr + 5 + sumW7 RI := by
    have h1 := sumW7_filter_split F0 (fun z => isSub z 31)
    have h2 : sumW7 (F0.filter (fun z => isSub z 31)) = sumW7 L + 5 := by
      have h31_m : 31 ∈ F0.filter (fun z => isSub z 31) := List.mem_filter.mpr ⟨h31_F0, by decide⟩
      have he := sumW7_erase_of_mem _ 31 h31_m
      have heq : (F0.filter (fun z => isSub z 31)).erase 31 = L := by
        have haux : ∀ xs : List Nat, xs.Nodup →
            (xs.filter (fun z => isSub z 31)).erase 31 = xs.filter (fun z => isLt z 31) := by
          intro xs; induction xs with
          | nil => intro _; rfl
          | cons x rs ih =>
            intro hxn
            have ⟨hnot, hrn⟩ := List.nodup_cons.mp hxn
            by_cases hx31 : x = 31
            · subst hx31
              have : ∀ zs : List Nat, 31 ∉ zs → zs.filter (fun z => isSub z 31) = zs.filter (fun z => isLt z 31) := by
                intro zs; induction zs with
                | nil => intro _; rfl
                | cons z zs ihz =>
                  intro hn; have hne : z ≠ 31 := fun e => hn (e ▸ List.mem_cons_self)
                  have hlt_eq : isLt z 31 = isSub z 31 := by simp [isLt, hne]
                  rw [List.filter_cons, List.filter_cons, hlt_eq, ihz (fun hm => hn (List.mem_cons_of_mem z hm))]
              have hsub_31 : isSub 31 31 = true := isSub_refl 31
              have hlt_31 : isLt 31 31 = false := by decide
              simp only [List.filter_cons, hsub_31, hlt_31, Bool.false_eq_true, ite_false, ite_true,
                List.erase_cons_head]
              exact this rs hnot
            · have hlt_eq : isLt x 31 = isSub x 31 := by simp [isLt, hx31]
              cases hs : isSub x 31
              · simp [hs, hlt_eq, ih hrn]
              · simp [hs, hlt_eq, beq_false_of_ne hx31, ih hrn]
        exact haux F0 hF0_nd
      rw [heq] at he
      have hw31 : w7 31 = 5 := by decide
      omega
    have h3 := sumW7_filter_split L (fun x => popCount7 x == 1)
    have h3' : sumW7 S + sumW7 Lr = sumW7 L := by
      have hfr : L.filter (fun x => !(popCount7 x == 1)) = Lr := by
        apply List.filter_congr; intro x _; simp [bne]
      rw [hfr] at h3; exact h3
    change sumW7 (F0.filter (fun z => isSub z 31)) + sumW7 RI = sumW7 F0 at h1
    omega
  have hRI_nd : RI.Nodup := hF0_nd.filter _
  have hRI_sub : ∀ z ∈ RI, 1 ≤ z ∧ z ≤ 126 := fun z hz => hF0_sub z (List.mem_filter.mp hz).1
  have hRI_ac : isAntichainProp RI := fun a ha b hb hab => by
    have hna : isSub a 31 = false := by simpa using (List.mem_filter.mp ha).2
    have hnb : isSub b 31 = false := by simpa using (List.mem_filter.mp hb).2
    have h1 : isLt a b = false := by
      cases h : isLt a b
      · rfl
      · exfalso; have := hF0_cut a (List.mem_filter.mp ha).1 ⟨b, (List.mem_filter.mp hb).1, h⟩; rw [hna] at this; cases this
    have h2 : isLt b a = false := by
      cases h : isLt b a
      · rfl
      · exfalso; have := hF0_cut b (List.mem_filter.mp hb).1 ⟨a, (List.mem_filter.mp ha).1, h⟩; rw [hnb] at this; cases this
    have hs1 : isSub a b = false := by simpa [isLt, hab] using h1
    have hs2 : isSub b a = false := by simpa [isLt, Ne.symm hab] using h2
    simp [isComp, hs1, hs2]
  have hLr_nd : Lr.Nodup := (hF0_nd.filter _).filter _
  have hLr_sub : ∀ x ∈ Lr, 1 ≤ x ∧ x ≤ 30 ∧ 2 ≤ popCount7 x := fun x hx => by
    have hx' := List.mem_filter.mp hx
    have hxL := List.mem_filter.mp hx'.1
    have ⟨h1, h2⟩ := hF0_sub x hxL.1
    have hne1 : popCount7 x ≠ 1 := by simpa [bne] using hx'.2
    have hlt31 : isLt x 31 = true := hxL.2
    have hne31 : x ≠ 31 := (Bool.and_eq_true _ _ |>.mp hlt31).1 |> fun h => by simpa using h
    have hle31 : x ≤ 31 := by
      have := (isSub_iff_and x 31).mp (Bool.and_eq_true _ _ |>.mp hlt31).2
      have := Nat.and_le_right (n := x) (m := 31); omega
    have hpos : 1 ≤ popCount7 x := by
      have : x ≠ 0 := by omega
      have hlt : x=1∨x=2∨x=3∨x=4∨x=5∨x=6∨x=7∨x=8∨x=9∨x=10∨x=11∨x=12∨x=13∨x=14∨x=15∨
                 x=16∨x=17∨x=18∨x=19∨x=20∨x=21∨x=22∨x=23∨x=24∨x=25∨x=26∨x=27∨x=28∨x=29∨x=30 := by omega
      rcases hlt with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
    exact ⟨h1, by omega, by omega⟩
  have hLr_fb : isFishburnProp Lr := fun a ha b hb => by
    have haF := (List.mem_filter.mp (List.mem_filter.mp ha).1).1
    have hbF := (List.mem_filter.mp (List.mem_filter.mp hb).1).1
    rcases hF0_fb a haF b hbF with hl | hr
    · left; intro z hz; exact hl z (List.mem_filter.mp (List.mem_filter.mp hz).1).1
    · right; intro z hz; exact hr z (List.mem_filter.mp (List.mem_filter.mp hz).1).1
  have hS_nd : S.Nodup := (hF0_nd.filter _).filter _
  have hS_mem : ∀ x ∈ S, ∃ k < 5, x = 1 <<< k ∧ x ∈ F0 := fun x hx => by
    have hx' := List.mem_filter.mp hx
    have hxL := List.mem_filter.mp hx'.1
    have hpc1 : popCount7 x = 1 := eq_of_beq hx'.2
    have ⟨h1, _⟩ := hF0_sub x hxL.1
    have hle31 : x ≤ 31 := by
      have := (isSub_iff_and x 31).mp (Bool.and_eq_true _ _ |>.mp hxL.2).2
      have := Nat.and_le_right (n := x) (m := 31); omega
    have hlt : x=1∨x=2∨x=4∨x=8∨x=16 := by
      have : x=1∨x=2∨x=3∨x=4∨x=5∨x=6∨x=7∨x=8∨x=9∨x=10∨x=11∨x=12∨x=13∨x=14∨x=15∨
             x=16∨x=17∨x=18∨x=19∨x=20∨x=21∨x=22∨x=23∨x=24∨x=25∨x=26∨x=27∨x=28∨x=29∨x=30∨x=31 := by omega
      rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
        first | decide | (exfalso; revert hpc1; decide)
    rcases hlt with rfl|rfl|rfl|rfl|rfl
    · exact ⟨0, by omega, rfl, hxL.1⟩
    · exact ⟨1, by omega, rfl, hxL.1⟩
    · exact ⟨2, by omega, rfl, hxL.1⟩
    · exact ⟨3, by omega, rfl, hxL.1⟩
    · exact ⟨4, by omega, rfl, hxL.1⟩
  have hS_le : S.length ≤ 5 := by
    have hm : ∀ x ∈ S, x ∈ ([1, 2, 4, 8, 16] : List Nat) := fun x hx => by
      obtain ⟨k, hk, rfl, _⟩ := hS_mem x hx
      have : k=0∨k=1∨k=2∨k=3∨k=4 := by omega
      rcases this with rfl|rfl|rfl|rfl|rfl <;> simp
    exact list_len_le_of_nodup_subset S [1,2,4,8,16] hS_nd hm
  have hS_w : sumW7 S = 15 * S.length := by
    have haux : ∀ xs : List Nat, (∀ x ∈ xs, ∃ k < 5, x = 1 <<< k ∧ x ∈ F0) → sumW7 xs = 15 * xs.length := by
      intro xs; induction xs with
      | nil => intro _; simp [sumW7]
      | cons x rs ih =>
        intro hxs; obtain ⟨k, hk, rfl, _⟩ := hxs x List.mem_cons_self
        have hw : w7 (1 <<< k) = 15 := by
          have : k=0∨k=1∨k=2∨k=3∨k=4 := by omega
          rcases this with rfl|rfl|rfl|rfl|rfl <;> decide
        simp only [sumW7, hw, ih (fun w hw' => hxs w (List.mem_cons_of_mem _ hw')), List.length_cons, Nat.mul_add, Nat.mul_one]
        omega
    exact haux S hS_mem
  -- Helper: R4Nested gives sumW7 S + sumW7 RI <= 120 for ALL s in 0..5!
  have hSR_120 : sumW7 S + sumW7 RI ≤ 120 := by
    obtain ⟨p, hp, hns⟩ := sort_singletons_nested F0 RI 5 (by decide) hF0_fb
      (fun z hz => (List.mem_filter.mp hz).1) S hS_nd hS_le hS_mem
      (fun z hz x hx e => by
        subst e
        have h1 := (List.mem_filter.mp hz).2
        have h2 := (Bool.and_eq_true _ _ |>.mp (List.mem_filter.mp (List.mem_filter.mp hx).1).2).2
        rw [h2] at h1; simp at h1)
    have hRI_nd' := map_nodup_of_inj hRI_nd (fun u hu v hv he =>
      permMask7_inj p hp u v (by have := (hRI_sub u hu).2; omega) (by have := (hRI_sub v hv).2; omega) he)
    have hRI_sub' : ∀ z ∈ RI.map (permMask7 p), 1 ≤ z ∧ z ≤ 126 := fun z hz => by
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hz; exact permMask7_mem_b7 p hp (hRI_sub u hu).1 (hRI_sub u hu).2
    have hRI_ac' := isAntichainProp_perm7 p hp RI (fun z hz => by have := (hRI_sub z hz).2; omega) hRI_ac
    have hgrid := lym_nested_grid S.length hS_le (RI.map (permMask7 p)) hRI_nd' hRI_sub'
      (fun z hz => by obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hz; exact hns u hu) hRI_ac'
    rw [sumW7_map_permMask7 p hp RI] at hgrid
    rw [hS_w]; simp only [gridCap] at hgrid
    by_cases hs0 : S.length = 0 <;> simp [hs0] at hgrid <;> omega
  -- Helper: every z in RI with z != 63 and z != 95 has bit 6 ON!
  have h63_RI : 63 ∈ RI := List.mem_filter.mpr ⟨h63_F0, by decide⟩
  have hRI_bit6 : ∀ z ∈ RI, z ≠ 63 → z.testBit 6 = true := fun z hz hne => by
    by_cases hb6 : z.testBit 6 = true
    · exact hb6
    · exfalso
      have hlt64 : z < 64 := by
        have hlt128 : z < 128 := by have := (hRI_sub z hz).2; omega
        if hge : 64 ≤ z then
          exfalso
          have : z.testBit 6 = true := by rw [Nat.testBit_eq_decide_div_mod_eq]; simp; omega
          exact hb6 this
        else omega
      have hsub63 : isSub z 63 = true := by
        simp only [isSub, beq_iff_eq]; apply Nat.eq_of_testBit_eq; intro k
        rw [Nat.testBit_and]
        by_cases hk : k < 6
        · have : k=0∨k=1∨k=2∨k=3∨k=4∨k=5 := by omega
          have h63b : (63 : Nat).testBit k = true := by rcases this with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
          rw [h63b]; simp
        · have hzlt : z < 2 ^ k := by have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 6 ≤ k); omega
          rw [Nat.testBit_lt_two_pow hzlt]; simp
      have hnc := hRI_ac z hz 63 h63_RI hne; simp [isComp, hsub63] at hnc
  -- Helper: for any subset S' of {0..4}, b5_ge2_nested2/3/4/5 caps sumW7 Lr!
  have hLr_le_56 : sumW7 Lr ≤ 56 := b5_ge2_fishburn_le_56 Lr hLr_nd hLr_sub hLr_fb
  -- Dispatch on s = S.length in {0..5}!
  by_cases hs3 : 3 ≤ S.length
  · -- s in {3, 4, 5}: S + RI <= 120, Lr <= 29 => 154 <= 157!
    -- Sort S and nest Lr using sort_cosingletons? No, sort_singletons_nested directly on Lr (with b=5)!
    -- Note: sort_singletons_nested returns p with permMask7 p x &&& (2^s-1) a suffix for all x in Lr!
    have hLr_b5_s : sumW7 Lr ≤ 29 := by
      -- Build perm on {0..4} sending S to {0..s-1} with Lr nested (via sort_singletons_nested, wait we need p 5 = 5, p 6 = 6)
      -- Use a direct 5-element sort of S by upset in Lr (same as sort_cosingletons_nested!)
      let Sbits := [0,1,2,3,4].filter (fun k => S.contains (1 <<< k))
      have hSb_len : Sbits.length = S.length := by
        have hm1 : ∀ k ∈ Sbits, 1 <<< k ∈ S := fun k hk => List.contains_iff_mem.mp (List.mem_filter.mp hk).2
        have hnd1 : (Sbits.map (1 <<< ·)).Nodup := map_nodup_of_inj ((by decide : ([0,1,2,3,4] : List Nat).Nodup).filter _)
          (fun a ha b hb he => by
            have ha5 := (List.mem_filter.mp ha).1; have hb5 := (List.mem_filter.mp hb).1
            simp only [List.mem_cons, List.not_mem_nil, or_false] at ha5 hb5
            rcases ha5 with rfl|rfl|rfl|rfl|rfl <;> rcases hb5 with rfl|rfl|rfl|rfl|rfl <;> first | rfl | (exfalso; revert he; decide))
        have hl1 := list_len_le_of_nodup_subset (Sbits.map (1 <<< ·)) S hnd1 (fun x hx => by obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx; exact hm1 k hk)
        have hl2 := list_len_le_of_nodup_subset S (Sbits.map (1 <<< ·)) hS_nd (fun x hx => by
          obtain ⟨k, hk, rfl, _⟩ := hS_mem x hx
          exact List.mem_map_of_mem (List.mem_filter.mpr ⟨by
            have : k=0∨k=1∨k=2∨k=3∨k=4 := by omega
            rcases this with rfl|rfl|rfl|rfl|rfl <;> simp, List.contains_iff_mem.mpr hx⟩))
        rw [List.length_map] at hl1 hl2; omega
      have hSb_nd : Sbits.Nodup := (by decide : ([0,1,2,3,4] : List Nat).Nodup).filter _
      have hSb_lt : ∀ k ∈ Sbits, k < 5 := fun k hk => by
        have := (List.mem_filter.mp hk).1; simp only [List.mem_cons, List.not_mem_nil, or_false] at this
        rcases this with rfl|rfl|rfl|rfl|rfl <;> decide
      -- Sort Sbits by decreasing upset in Lr (for x in Lr, if bit j is true then all bits i < j are true!)
      let pleS : Nat → Nat → Prop := fun a b => ∀ x ∈ Lr, isLt (1 <<< a) x = true → isLt (1 <<< b) x = true
      have htotS : ∀ a ∈ Sbits, ∀ b ∈ Sbits, pleS a b ∨ pleS b a := fun a ha b hb => by
        have haF : (1 <<< a) ∈ F0 := (List.mem_filter.mp (List.mem_filter.mp (List.contains_iff_mem.mp (List.mem_filter.mp ha).2)).1).1
        have hbF : (1 <<< b) ∈ F0 := (List.mem_filter.mp (List.mem_filter.mp (List.contains_iff_mem.mp (List.mem_filter.mp hb).2)).1).1
        rcases hF0_fb _ haF _ hbF with hl | hr
        · left; intro x hx; exact hl x (List.mem_filter.mp (List.mem_filter.mp hx).1).1
        · right; intro x hx; exact hr x (List.mem_filter.mp (List.mem_filter.mp hx).1).1
      -- Use sort_singletons_nested-like b5 perm: send ordered Sbits to {0..s-1} with p 5 = 5, p 6 = 6
      -- Specifically: in `ys` with `Pairwise pleS`, if `i < j` and `ys[i]` is ON in `x`, then `ys[j]` is ON in `x`!
      have hsortS : ∀ xs : List Nat, xs.Nodup → (∀ a ∈ xs, ∀ b ∈ xs, pleS a b ∨ pleS b a) →
          ∃ ys : List Nat, ys.Nodup ∧ ys.length = xs.length ∧ (∀ a, a ∈ ys ↔ a ∈ xs) ∧
            ys.Pairwise pleS := by
        intro xs; induction xs with
        | nil => intro _ _; exact ⟨[], by simp, rfl, by simp, List.Pairwise.nil⟩
        | cons x rs ih =>
          intro hnd ht
          obtain ⟨ys, hynd, hylen, hyeq, hypw⟩ := ih (List.nodup_cons.mp hnd).2
            (fun a ha b hb => ht a (List.mem_cons_of_mem x ha) b (List.mem_cons_of_mem x hb))
          have hins : ∀ zs : List Nat, zs.Nodup → x ∉ zs → zs.Pairwise pleS →
              (∀ z ∈ zs, pleS x z ∨ pleS z x) →
              ∃ ws : List Nat, ws.Nodup ∧ ws.length = zs.length + 1 ∧ (∀ a, a ∈ ws ↔ a = x ∨ a ∈ zs) ∧
                ws.Pairwise pleS := by
            intro zs; induction zs with
            | nil => intro _ _ _ _; exact ⟨[x], by simp, rfl, by simp, List.pairwise_singleton _ _⟩
            | cons z zs ihz =>
              intro hznd hxz hzpw hzx
              rcases hzx z List.mem_cons_self with hxz' | hzx'
              · exact ⟨x :: z :: zs, List.nodup_cons.mpr ⟨hxz, hznd⟩, rfl, by simp,
                  List.pairwise_cons.mpr ⟨fun w hw => by
                    rcases List.mem_cons.mp hw with rfl | hw'
                    · exact hxz'
                    · exact fun y hy hlt => (List.pairwise_cons.mp hzpw).1 w hw' y hy (hxz' y hy hlt), hzpw⟩⟩
              · obtain ⟨ws, hwnd, hwlen, hweq, hwpw⟩ := ihz (List.nodup_cons.mp hznd).2
                  (fun hm => hxz (List.mem_cons_of_mem z hm)) (List.pairwise_cons.mp hzpw).2
                  (fun w hw => hzx w (List.mem_cons_of_mem z hw))
                exact ⟨z :: ws, List.nodup_cons.mpr ⟨fun hm => by
                    rcases (hweq z).mp hm with e | hm'
                    · exact hxz (e ▸ List.mem_cons_self)
                    · exact (List.nodup_cons.mp hznd).1 hm', hwnd⟩,
                  by simp [hwlen], fun a => by
                rw [List.mem_cons, hweq]; constructor
                · rintro (rfl | rfl | ha); exact Or.inr List.mem_cons_self; exact Or.inl rfl; exact Or.inr (List.mem_cons_of_mem z ha)
                · rintro (rfl | ha); exact Or.inr (Or.inl rfl)
                  rcases List.mem_cons.mp ha with rfl | ha'; exact Or.inl rfl; exact Or.inr (Or.inr ha'),
                  List.pairwise_cons.mpr ⟨fun w hw => by
                    rcases (hweq w).mp hw with rfl | hw'
                    · exact hzx'
                    · exact (List.pairwise_cons.mp hzpw).1 w hw', hwpw⟩⟩
          obtain ⟨ws, hwnd, hwlen, hweq, hwpw⟩ := hins ys hynd
            (fun hm => (List.nodup_cons.mp hnd).1 ((hyeq x).mp hm)) hypw
            (fun z hz => ht x List.mem_cons_self z (List.mem_cons_of_mem x ((hyeq z).mp hz)))
          exact ⟨ws, hwnd, by rw [hwlen, hylen]; simp, fun a => by simp [hweq, hyeq], hwpw⟩
      obtain ⟨ys, hynd, hylen, hyeq, hypw⟩ := hsortS Sbits hSb_nd htotS
      let rest := [0,1,2,3,4].filter (fun k => !ys.contains k)
      let ord := ys ++ rest
      have hord_nd : ord.Nodup := by
        rw [List.nodup_append]
        refine ⟨hynd, (by decide : ([0,1,2,3,4] : List Nat).Nodup).filter _, fun a ha b hb he => ?_⟩
        subst he; have hf := (List.mem_filter.mp hb).2; have hc := List.contains_iff_mem.mpr ha; rw [hc] at hf; cases hf
      have hord_lt : ∀ k ∈ ord, k < 5 := fun k hk => by
        rcases List.mem_append.mp hk with h | h
        · exact hSb_lt k ((hyeq k).mp h)
        · have hm := (List.mem_filter.mp h).1; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with rfl|rfl|rfl|rfl|rfl <;> decide
      have hord_len : ord.length = 5 := by
        have hf := list_len_filter_add [0,1,2,3,4] (fun k => ys.contains k)
        have h1 : ([0,1,2,3,4].filter (fun k => ys.contains k)).length = ys.length := by
          have ha : ∀ k ∈ [0,1,2,3,4].filter (fun k => ys.contains k), k ∈ ys := fun k hk => List.contains_iff_mem.mp (List.mem_filter.mp hk).2
          have hb : ∀ k ∈ ys, k ∈ [0,1,2,3,4].filter (fun k => ys.contains k) := fun k hk =>
            List.mem_filter.mpr ⟨by
              have := hSb_lt k ((hyeq k).mp hk)
              have : k=0∨k=1∨k=2∨k=3∨k=4 := by omega
              rcases this with rfl|rfl|rfl|rfl|rfl <;> simp, List.contains_iff_mem.mpr hk⟩
          have hl1 := list_len_le_of_nodup_subset _ _ ((by decide : ([0,1,2,3,4] : List Nat).Nodup).filter _) ha
          have hl2 := list_len_le_of_nodup_subset _ _ hynd hb; omega
        simp only [ord, List.length_append, rest, List.length_cons, List.length_nil] at hf ⊢; omega
      have hmem_all : ∀ k < 5, k ∈ ord := fun k hk => by
        by_cases hy : k ∈ ys
        · exact List.mem_append_left _ hy
        · exact List.mem_append_right _ (List.mem_filter.mpr ⟨by
            have : k=0∨k=1∨k=2∨k=3∨k=4 := by omega
            rcases this with rfl|rfl|rfl|rfl|rfl <;> simp, by simp [hy]⟩)
      let p : Nat → Nat := fun k => if k < 5 then ord.idxOf k else k
      have hp : isPerm7 p := ⟨fun k hk => by
          by_cases h5 : k < 5
          · simp only [p, h5, ↓reduceIte]; have := List.idxOf_lt_length_of_mem (hmem_all k h5); omega
          · simp only [p, h5, ↓reduceIte]; exact hk,
        fun a b ha hb he => by
          by_cases h5a : a < 5 <;> by_cases h5b : b < 5
          · simp only [p, h5a, h5b, ↓reduceIte] at he
            have hidx_get : ∀ (xs : List Nat) (c : Nat) (hmc : c ∈ xs),
                xs[xs.idxOf c]'(List.idxOf_lt_length_of_mem hmc) = c := by
              intro xs c hmc; induction xs with
              | nil => cases hmc
              | cons z zs ih =>
                by_cases hzc : z = c
                · subst hzc; simp [List.idxOf_cons_self]
                · have hb := beq_false_of_ne hzc
                  have hmc' := (List.mem_cons.mp hmc).resolve_left (Ne.symm hzc)
                  simp only [List.idxOf_cons, hb]; exact ih hmc'
            have h1 := hidx_get ord a (hmem_all a h5a)
            have h2 := hidx_get ord b (hmem_all b h5b)
            rw [← h1, ← h2]; congr 1
          · simp only [p, h5a, h5b, ↓reduceIte] at he; have := List.idxOf_lt_length_of_mem (hmem_all a h5a); omega
          · simp only [p, h5a, h5b, ↓reduceIte] at he; have := List.idxOf_lt_length_of_mem (hmem_all b h5b); omega
          · simp only [p, h5a, h5b, ↓reduceIte] at he; exact he⟩
      have h5 : p 5 = 5 := by simp [p]
      have h6 : p 6 = 6 := by simp [p]
      have hys_le : ys.length ≤ 5 := by simp only [ord, List.length_append] at hord_len; omega
      have hpmap : ∀ i (hi : i < ys.length), p ys[i] = i := fun i hi => by
        have hlt5 : ys[i] < 5 := hSb_lt _ ((hyeq _).mp (List.getElem_mem hi))
        simp only [p, hlt5, ↓reduceIte]
        have hget : ord[i]'(by simp [ord]; omega) = ys[i] := by simp [ord, List.getElem_append_left hi]
        rw [← hget]
        have : ∀ (xs : List Nat), xs.Nodup → ∀ k, (hk : k < xs.length) → xs.idxOf xs[k] = k := by
          intro xs; induction xs with
          | nil => intro _ k hk; simp at hk
          | cons z zs ih =>
            intro hn k hk; cases k with
            | zero => simp [List.idxOf_cons_self]
            | succ k' =>
              have hne : z ≠ zs[k']'(by simp at hk; omega) := fun e => (List.nodup_cons.mp hn).1 (e ▸ List.getElem_mem _)
              have hb := beq_false_of_ne hne
              have hih := ih (List.nodup_cons.mp hn).2 k' (by simp at hk; omega)
              simp only [List.getElem_cons_succ, List.idxOf_cons, hb, hih]; rfl
        exact this ord hord_nd i (by simp [ord]; omega)
      have hmono : ∀ x ∈ Lr, ∀ i j, i < j → j < ys.length →
          (permMask7 p x).testBit i = true → (permMask7 p x).testBit j = true := fun x hx i j hij hj hti => by
        have hi : i < ys.length := by omega
        have hbi : ys[i] < 5 := hSb_lt _ ((hyeq _).mp (List.getElem_mem hi))
        have hbj : ys[j] < 5 := hSb_lt _ ((hyeq _).mp (List.getElem_mem hj))
        have hxi : x.testBit ys[i] = true := by
          rw [← permMask7_testBit_of_eq p hp x ys[i] i (by omega) (hpmap i hi)]; exact hti
        have hlt_i : isLt (1 <<< ys[i]) x = true := by
          have hne : 1 <<< ys[i] ≠ x := fun e => by
            have := (hLr_sub x hx).2.2; rw [← e] at this
            have : ys[i]=0∨ys[i]=1∨ys[i]=2∨ys[i]=3∨ys[i]=4 := by omega
            rcases this with e'|e'|e'|e'|e' <;> (rw [e'] at this; revert this; decide)
          have hs : isSub (1 <<< ys[i]) x = true := by
            simp only [isSub, beq_iff_eq]; apply Nat.eq_of_testBit_eq; intro k
            rw [Nat.testBit_and, M2ExactRamsey.testBit_one_shiftLeft]
            by_cases hk : k = ys[i]; subst hk; simp [hxi]; simp [hk]
          simp [isLt, hs, hne]
        have hlt_j := List.pairwise_iff_getElem.mp hypw i j hi hj hij x hx hlt_i
        have hsub_j := (Bool.and_eq_true _ _ |>.mp hlt_j).2
        have htb := congrArg (fun (z : Nat) => z.testBit ys[j]) (by simpa [isSub] using hsub_j)
        rw [Nat.testBit_and, M2ExactRamsey.testBit_one_shiftLeft] at htb
        simp at htb
        rw [permMask7_testBit_of_eq p hp x ys[j] j (by omega) (hpmap j hj)]; exact htb
      obtain ⟨hLnd', hLsub', hLfb', hLsum'⟩ := map_b5_ge2_props Lr p hp h5 h6 hLr_nd hLr_sub hLr_fb
      rw [← hLsum']
      have hsc : S.length = 3 ∨ S.length = 4 ∨ S.length = 5 := by omega
      rcases hsc with hs3' | hs4' | hs5'
      · apply b5_ge2_nested3_le_29 (Lr.map (permMask7 p)) hLnd' hLsub' _ hLfb'
        intro z hz; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hz
        have hm := hmono x hx; have hyl3 : ys.length = 3 := by omega
        have hall3 : (List.range 8).all (fun t =>
          if (!t.testBit 0 || t.testBit 1) && (!t.testBit 1 || t.testBit 2) then
            decide (t = 0 ∨ t = 4 ∨ t = 6 ∨ t = 7) else true) = true := by decide
        have htb : ∀ i < 3, (permMask7 p x &&& 7).testBit i = (permMask7 p x).testBit i := fun i hi => by
          rw [Nat.testBit_and]; have : i=0∨i=1∨i=2 := by omega
          rcases this with rfl|rfl|rfl
          · show ((permMask7 p x).testBit 0 && true) = (permMask7 p x).testBit 0; simp
          · show ((permMask7 p x).testBit 1 && true) = (permMask7 p x).testBit 1; simp
          · show ((permMask7 p x).testBit 2 && true) = (permMask7 p x).testBit 2; simp
        have hlt8 : permMask7 p x &&& 7 < 8 := by have := Nat.and_le_right (n := permMask7 p x) (m := 7); omega
        have hok := List.all_eq_true.mp hall3 (permMask7 p x &&& 7) (List.mem_range.mpr hlt8)
        have hc01 : (!(permMask7 p x &&& 7).testBit 0 || (permMask7 p x &&& 7).testBit 1) = true := by
          rw [htb 0 (by omega), htb 1 (by omega)]
          cases h0 : (permMask7 p x).testBit 0; simp; exact hm 0 1 (by omega) (by omega) h0
        have hc12 : (!(permMask7 p x &&& 7).testBit 1 || (permMask7 p x &&& 7).testBit 2) = true := by
          rw [htb 1 (by omega), htb 2 (by omega)]
          cases h1 : (permMask7 p x).testBit 1; simp; exact hm 1 2 (by omega) (by omega) h1
        rw [hc01, hc12] at hok; exact decide_eq_true_eq.mp (by simpa using hok)
      · have hle22 := b5_ge2_nested4_le_22 (Lr.map (permMask7 p)) hLnd' hLsub' (by
          intro z hz; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hz
          have hm := hmono x hx; have hyl4 : ys.length = 4 := by omega
          have hall4 : (List.range 16).all (fun t =>
            if (!t.testBit 0 || t.testBit 1) && (!t.testBit 1 || t.testBit 2) && (!t.testBit 2 || t.testBit 3) then
              decide (t = 0 ∨ t = 8 ∨ t = 12 ∨ t = 14 ∨ t = 15) else true) = true := by decide
          have htb : ∀ i < 4, (permMask7 p x &&& 15).testBit i = (permMask7 p x).testBit i := fun i hi => by
            rw [Nat.testBit_and]; have : i=0∨i=1∨i=2∨i=3 := by omega
            rcases this with rfl|rfl|rfl|rfl
            · show ((permMask7 p x).testBit 0 && true) = (permMask7 p x).testBit 0; simp
            · show ((permMask7 p x).testBit 1 && true) = (permMask7 p x).testBit 1; simp
            · show ((permMask7 p x).testBit 2 && true) = (permMask7 p x).testBit 2; simp
            · show ((permMask7 p x).testBit 3 && true) = (permMask7 p x).testBit 3; simp
          have hlt16 : permMask7 p x &&& 15 < 16 := by have := Nat.and_le_right (n := permMask7 p x) (m := 15); omega
          have hok := List.all_eq_true.mp hall4 (permMask7 p x &&& 15) (List.mem_range.mpr hlt16)
          have hc01 : (!(permMask7 p x &&& 15).testBit 0 || (permMask7 p x &&& 15).testBit 1) = true := by
            rw [htb 0 (by omega), htb 1 (by omega)]
            cases h0 : (permMask7 p x).testBit 0; simp; exact hm 0 1 (by omega) (by omega) h0
          have hc12 : (!(permMask7 p x &&& 15).testBit 1 || (permMask7 p x &&& 15).testBit 2) = true := by
            rw [htb 1 (by omega), htb 2 (by omega)]
            cases h1 : (permMask7 p x).testBit 1; simp; exact hm 1 2 (by omega) (by omega) h1
          have hc23 : (!(permMask7 p x &&& 15).testBit 2 || (permMask7 p x &&& 15).testBit 3) = true := by
            rw [htb 2 (by omega), htb 3 (by omega)]
            cases h2 : (permMask7 p x).testBit 2; simp; exact hm 2 3 (by omega) (by omega) h2
          rw [hc01, hc12, hc23] at hok; exact decide_eq_true_eq.mp (by simpa using hok))
        omega
      · have hle11 := b5_ge2_nested5_le_11 (Lr.map (permMask7 p)) hLnd' hLsub' (by
          intro z hz; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hz
          have hm := hmono x hx; have hyl5 : ys.length = 5 := by omega
          have hall5 : (List.range 32).all (fun t =>
            if (!t.testBit 0 || t.testBit 1) && (!t.testBit 1 || t.testBit 2) &&
               (!t.testBit 2 || t.testBit 3) && (!t.testBit 3 || t.testBit 4) then
              decide (t = 0 ∨ t = 16 ∨ t = 24 ∨ t = 28 ∨ t = 30 ∨ t = 31) else true) = true := by decide
          have htb : ∀ i < 5, (permMask7 p x &&& 31).testBit i = (permMask7 p x).testBit i := fun i hi => by
            rw [Nat.testBit_and]; have : i=0∨i=1∨i=2∨i=3∨i=4 := by omega
            rcases this with rfl|rfl|rfl|rfl|rfl
            · show ((permMask7 p x).testBit 0 && true) = (permMask7 p x).testBit 0; simp
            · show ((permMask7 p x).testBit 1 && true) = (permMask7 p x).testBit 1; simp
            · show ((permMask7 p x).testBit 2 && true) = (permMask7 p x).testBit 2; simp
            · show ((permMask7 p x).testBit 3 && true) = (permMask7 p x).testBit 3; simp
            · show ((permMask7 p x).testBit 4 && true) = (permMask7 p x).testBit 4; simp
          have hlt32 : permMask7 p x &&& 31 < 32 := by have := Nat.and_le_right (n := permMask7 p x) (m := 31); omega
          have hok := List.all_eq_true.mp hall5 (permMask7 p x &&& 31) (List.mem_range.mpr hlt32)
          have hc01 : (!(permMask7 p x &&& 31).testBit 0 || (permMask7 p x &&& 31).testBit 1) = true := by
            rw [htb 0 (by omega), htb 1 (by omega)]
            cases h0 : (permMask7 p x).testBit 0; simp; exact hm 0 1 (by omega) (by omega) h0
          have hc12 : (!(permMask7 p x &&& 31).testBit 1 || (permMask7 p x &&& 31).testBit 2) = true := by
            rw [htb 1 (by omega), htb 2 (by omega)]
            cases h1 : (permMask7 p x).testBit 1; simp; exact hm 1 2 (by omega) (by omega) h1
          have hc23 : (!(permMask7 p x &&& 31).testBit 2 || (permMask7 p x &&& 31).testBit 3) = true := by
            rw [htb 2 (by omega), htb 3 (by omega)]
            cases h2 : (permMask7 p x).testBit 2; simp; exact hm 2 3 (by omega) (by omega) h2
          have hc34 : (!(permMask7 p x &&& 31).testBit 3 || (permMask7 p x &&& 31).testBit 4) = true := by
            rw [htb 3 (by omega), htb 4 (by omega)]
            cases h3 : (permMask7 p x).testBit 3; simp; exact hm 3 4 (by omega) (by omega) h3
          rw [hc01, hc12, hc23, hc34] at hok; exact decide_eq_true_eq.mp (by simpa using hok))
        omega
    omega
  · -- s in {0, 1, 2}!
    let I := RI.filter (fun z => z != 63)
    let H := [0,1,2,3,4].filter (fun i => I.contains (127 ^^^ (1 <<< i)))
    by_cases hh3 : 3 ≤ H.length
    · -- h in {3, 4, 5}: S + RI <= 120, Lr <= 29 => 154 <= 157!
      have hH_nd : H.Nodup := ((by decide : ([0,1,2,3,4] : List Nat).Nodup).filter _)
      have hH_sub : ∀ i ∈ H, i < 5 ∧ (127 ^^^ (1 <<< i)) ∈ F0 := fun i hi => by
        have h1 := (List.mem_filter.mp hi).1; have h2 := List.contains_iff_mem.mp (List.mem_filter.mp hi).2
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
        exact ⟨by rcases h1 with rfl|rfl|rfl|rfl|rfl <;> decide, (List.mem_filter.mp (List.mem_filter.mp h2).1).1⟩
      obtain ⟨p, hp, h5, h6, hns⟩ := sort_cosingletons_nested F0 Lr H hF0_fb
        (fun x hx => (List.mem_filter.mp (List.mem_filter.mp hx).1).1)
        (fun x hx => ⟨(hLr_sub x hx).1, (hLr_sub x hx).2.1⟩) hH_nd hH_sub
      obtain ⟨hLnd', hLsub', hLfb', hLsum'⟩ := map_b5_ge2_props Lr p hp h5 h6 hLr_nd hLr_sub hLr_fb
      have hH_le : H.length ≤ 5 := list_len_le_of_nodup_subset H [0,1,2,3,4] hH_nd (fun i hi => (List.mem_filter.mp hi).1)
      have hLr_29 : sumW7 Lr ≤ 29 := by
        rw [← hLsum']
        have hc : H.length = 3 ∨ H.length = 4 ∨ H.length = 5 := by omega
        rcases hc with h3 | h4 | h5'
        · apply b5_ge2_nested3_le_29 _ hLnd' hLsub' _ hLfb'
          intro z hz; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hz
          obtain ⟨r, hr, he⟩ := hns x hx; rw [h3] at hr he
          have : r=0∨r=1∨r=2∨r=3 := by omega
          rcases this with rfl|rfl|rfl|rfl
          · left; simpa using he
          · right; left; simpa using he
          · right; right; left; simpa using he
          · right; right; right; simpa using he
        · have h := b5_ge2_nested4_le_22 _ hLnd' hLsub' (by
            intro z hz; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hz
            obtain ⟨r, hr, he⟩ := hns x hx; rw [h4] at hr he
            have : r=0∨r=1∨r=2∨r=3∨r=4 := by omega
            rcases this with rfl|rfl|rfl|rfl|rfl
            · left; simpa using he
            · right; left; simpa using he
            · right; right; left; simpa using he
            · right; right; right; left; simpa using he
            · right; right; right; right; simpa using he); omega
        · have h := b5_ge2_nested5_le_11 _ hLnd' hLsub' (by
            intro z hz; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hz
            obtain ⟨r, hr, he⟩ := hns x hx; rw [h5'] at hr he
            have : r=0∨r=1∨r=2∨r=3∨r=4∨r=5 := by omega
            rcases this with rfl|rfl|rfl|rfl|rfl|rfl
            · left; simpa using he
            · right; left; simpa using he
            · right; right; left; simpa using he
            · right; right; right; left; simpa using he
            · right; right; right; right; left; simpa using he
            · right; right; right; right; right; simpa using he); omega
      omega
    · -- s <= 2 AND h <= 2!
      let RI6 := RI.filter (fun z => popCount7 z == 6)
      let RIlo := RI.filter (fun z => popCount7 z != 6)
      have hRI_sp : sumW7 RI = 15 * RI6.length + sumW7 RIlo := by
        have h1 := sumW7_filter_split RI (fun z => popCount7 z == 6)
        have h2 : RI.filter (fun z => !(popCount7 z == 6)) = RIlo := by apply List.filter_congr; intro z _; simp [bne]
        have h3 : sumW7 RI6 = 15 * RI6.length := by
          have haux : ∀ xs : List Nat, (∀ z ∈ xs, popCount7 z = 6) → sumW7 xs = 15 * xs.length := by
            intro xs; induction xs with
            | nil => intro _; simp [sumW7]
            | cons z rs ih =>
              intro hz; have h6 := hz z List.mem_cons_self
              have hw : w7 z = 15 := by simp [w7, h6]
              simp only [sumW7, hw, ih (fun w hw' => hz w (List.mem_cons_of_mem z hw')), List.length_cons, Nat.mul_add, Nat.mul_one]
              omega
          exact haux RI6 (fun z hz => eq_of_beq (List.mem_filter.mp hz).2)
        change sumW7 RI6 + sumW7 (RI.filter (fun z => !(popCount7 z == 6))) = sumW7 RI at h1
        rw [h2, h3] at h1; exact h1.symm
      have hRI6_nd : RI6.Nodup := hRI_nd.filter _
      have hRI6_sub : ∀ z ∈ RI6, ∃ i < 7, z = 127 ^^^ (1 <<< i) := fun z hz => by
        have hz' := List.mem_filter.mp hz; have ⟨h1, h2⟩ := hRI_sub z hz'.1; have h6 : popCount7 z = 6 := eq_of_beq hz'.2
        have hall : (List.range' 1 126).all (fun t => !(popCount7 t == 6) ||
            ([0,1,2,3,4,5,6] : List Nat).any (fun i => t == 127 ^^^ (1 <<< i))) = true := by decide
        have hr := List.all_eq_true.mp hall z (List.mem_range'.mpr ⟨z - 1, by omega, by omega⟩)
        simp only [Bool.or_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, List.any_eq_true, beq_iff_eq] at hr
        rcases hr with h | ⟨i, hi, he⟩
        · exact absurd h6 h
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
          refine ⟨i, ?_, he⟩
          rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      -- Missing bits of RI6: every z in RIlo has ALL missing bits of RI6 ON!
      let M6 := [0,1,2,3,4,5,6].filter (fun i => RI6.contains (127 ^^^ (1 <<< i)))
      have hM6_nd : M6.Nodup := (by decide : ([0,1,2,3,4,5,6] : List Nat).Nodup).filter _
      have hM6_lt : ∀ i ∈ M6, i < 7 := fun i hi => by
        have hm := (List.mem_filter.mp hi).1; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
      have hM6_len : M6.length = RI6.length := by
        have hnd_m : (M6.map (fun i => 127 ^^^ (1 <<< i))).Nodup := map_nodup_of_inj hM6_nd (fun a ha b hb he => by
          have ha' := hM6_lt a ha; have hb' := hM6_lt b hb
          have ha7 : a=0∨a=1∨a=2∨a=3∨a=4∨a=5∨a=6 := by omega
          have hb7 : b=0∨b=1∨b=2∨b=3∨b=4∨b=5∨b=6 := by omega
          rcases ha7 with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rcases hb7 with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | rfl | (exfalso; revert he; decide))
        have hl1 := list_len_le_of_nodup_subset (M6.map (fun i => 127 ^^^ (1 <<< i))) RI6 hnd_m (fun z hz => by
          obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hz; exact List.contains_iff_mem.mp (List.mem_filter.mp hi).2)
        have hl2 := list_len_le_of_nodup_subset RI6 (M6.map (fun i => 127 ^^^ (1 <<< i))) hRI6_nd (fun z hz => by
          obtain ⟨i, hi, rfl⟩ := hRI6_sub z hz
          exact List.mem_map_of_mem (List.mem_filter.mpr ⟨by
            have : i=0∨i=1∨i=2∨i=3∨i=4∨i=5∨i=6 := by omega
            rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ List.mem_cons_self
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))), List.contains_iff_mem.mpr hz⟩))
        rw [List.length_map] at hl1 hl2; omega
      have hM6_on : ∀ z ∈ RIlo, ∀ i ∈ M6, z.testBit i = true := fun z hz i hi => by
        by_cases ht : z.testBit i = true
        · exact ht
        · exfalso
          have hci : (127 ^^^ (1 <<< i)) ∈ RI := (List.mem_filter.mp (List.contains_iff_mem.mp (List.mem_filter.mp hi).2)).1
          have hne : z ≠ 127 ^^^ (1 <<< i) := fun e => by
            have hne6 := (List.mem_filter.mp hz).2; rw [e] at hne6
            have hi' := hM6_lt i hi; have : i=0∨i=1∨i=2∨i=3∨i=4∨i=5∨i=6 := by omega
            rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> (revert hne6; decide)
          have hsub_c : isSub z (127 ^^^ (1 <<< i)) = true := by
            simp only [isSub, beq_iff_eq]; apply Nat.eq_of_testBit_eq; intro k
            rw [Nat.testBit_and]
            by_cases hk : k = i
            · subst hk; cases hzk : z.testBit k <;> simp_all
            · by_cases hk7 : k < 7
              · have hb : (127 ^^^ (1 <<< i)).testBit k = true := by
                  have hi' := hM6_lt i hi
                  have hi7 : i=0∨i=1∨i=2∨i=3∨i=4∨i=5∨i=6 := by omega
                  have hk7' : k=0∨k=1∨k=2∨k=3∨k=4∨k=5∨k=6 := by omega
                  rcases hi7 with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rcases hk7' with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
                    first | (exact absurd rfl hk) | rfl
                rw [hb]; simp
              · have : z < 2 ^ k := by have := (hRI_sub z (List.mem_filter.mp hz).1).2; have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 7 ≤ k); omega
                rw [Nat.testBit_lt_two_pow this]; simp
          have hnc := hRI_ac z (List.mem_filter.mp hz).1 _ hci hne; simp [isComp, hsub_c] at hnc
      have hRI6_ge1 : 1 ≤ RI6.length := by
        have h63_6 : 63 ∈ RI6 := List.mem_filter.mpr ⟨h63_RI, by decide⟩
        exact List.length_pos_of_mem h63_6
      have hRI6_le4 : RI6.length ≤ 4 := by
        have hm : ∀ i ∈ M6, i ∈ H ++ [5, 6] := fun i hi => by
          have hi7 := hM6_lt i hi
          have hci := (List.mem_filter.mp (List.contains_iff_mem.mp (List.mem_filter.mp hi).2)).1
          by_cases h5 : i = 5 ∨ i = 6
          · exact List.mem_append_right _ (by rcases h5 with rfl|rfl <;> simp)
          · apply List.mem_append_left
            have hne63 : 127 ^^^ (1 <<< i) ≠ 63 := fun e => by
              have : i=0∨i=1∨i=2∨i=3∨i=4 := by omega
              rcases this with rfl|rfl|rfl|rfl|rfl <;> (revert e; decide)
            have hmI : (127 ^^^ (1 <<< i)) ∈ I := List.mem_filter.mpr ⟨hci, bne_iff_ne.mpr hne63⟩
            exact List.mem_filter.mpr ⟨by
              have : i=0∨i=1∨i=2∨i=3∨i=4 := by omega
              rcases this with rfl|rfl|rfl|rfl|rfl
              · exact List.mem_cons_self
              · exact List.mem_cons_of_mem _ List.mem_cons_self
              · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
              · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
              · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))), List.contains_iff_mem.mpr hmI⟩
        have hle := list_len_le_of_nodup_subset M6 (H ++ [5, 6]) hM6_nd hm
        simp at hle; omega
      have hRIlo_pop : ∀ z ∈ RIlo, popCount7 z ≤ 5 := fun z hz => by
        have hz' := List.mem_filter.mp hz
        have ⟨_, h2⟩ := hRI_sub z hz'.1
        have hne6 : popCount7 z ≠ 6 := by simpa [bne] using hz'.2
        have hle6 : popCount7 z ≤ 6 := by
          have hall : (List.range' 1 126).all (fun t => popCount7 t ≤ 6) = true := by decide
          exact decide_eq_true_eq.mp (List.all_eq_true.mp hall z (List.mem_range'.mpr ⟨z - 1, by omega, by omega⟩))
        omega
      -- Helper: LYM bound on RIlo via exists_perm_to_high!
      have hRIlo_bd : sumW7 RIlo ≤ (if RI6.length == 1 then 75 else if RI6.length == 2 then 50 else if RI6.length == 3 then 30 else 15) := by
        obtain ⟨ph, hph, hhi_map⟩ := exists_perm_to_high M6 hM6_nd hM6_lt
        have hnd_p : (RIlo.map (permMask7 ph)).Nodup := map_nodup_of_inj (hRI_nd.filter _) (fun u hu v hv he =>
          permMask7_inj ph hph u v (by have := (hRI_sub u (List.mem_filter.mp hu).1).2; omega) (by have := (hRI_sub v (List.mem_filter.mp hv).1).2; omega) he)
        have hsub_p : ∀ z ∈ RIlo.map (permMask7 ph), 1 ≤ z ∧ z ≤ 126 := fun z hz => by
          obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hz; exact permMask7_mem_b7 ph hph (hRI_sub u (List.mem_filter.mp hu).1).1 (hRI_sub u (List.mem_filter.mp hu).1).2
        have hpop_p : ∀ z ∈ RIlo.map (permMask7 ph), popCount7 z ≤ 5 := fun z hz => by
          obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hz; rw [permMask7_popCount7 ph hph u]; exact hRIlo_pop u hu
        have hac_p := isAntichainProp_perm7 ph hph RIlo (fun z hz => by have := (hRI_sub z (List.mem_filter.mp hz).1).2; omega)
          (fun a ha b hb => hRI_ac a (List.mem_filter.mp ha).1 b (List.mem_filter.mp hb).1)
        have hhi_p : ∀ z ∈ RIlo.map (permMask7 ph), ∀ j, 7 - RI6.length ≤ j → j < 7 → z.testBit j = true := fun z hz j hlo hj7 => by
          obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hz
          obtain ⟨k, hk, hpk⟩ := isPerm7_surj' ph hph j hj7
          have hk_M6 : k ∈ M6 := by
            by_cases hkm : k ∈ M6
            · exact hkm
            · exfalso
              -- image of M6 sits in [7 - M6.length .. 6], has size M6.length, so it fills [7 - M6.length .. 6]!
              let hi_rng := List.range' (7 - M6.length) M6.length
              have hsub_rng : ∀ x ∈ M6.map ph, x ∈ hi_rng := fun x hx => by
                obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
                exact List.mem_range'.mpr ⟨ph i - (7 - M6.length), by have := hhi_map i hi; have := hph.1 i (hM6_lt i hi); omega, by have := hhi_map i hi; omega⟩
              have hnd_rng : (M6.map ph).Nodup := map_nodup_of_inj hM6_nd (fun a ha b hb he => hph.2 a b (hM6_lt a ha) (hM6_lt b hb) he)
              have hj_not : j ∉ M6.map ph := fun hm => by
                obtain ⟨i, hi, hpi⟩ := List.mem_map.mp hm
                exact hkm ((hph.2 i k (hM6_lt i hi) hk (hpi.trans hpk.symm)) ▸ hi)
              have hsub_er : ∀ x ∈ M6.map ph, x ∈ hi_rng.erase j := fun x hx =>
                (List.mem_erase_of_ne (fun (e : x = j) => hj_not (e ▸ hx))).mpr (hsub_rng x hx)
              have hl := list_len_le_of_nodup_subset _ _ hnd_rng hsub_er
              have hj_in : j ∈ hi_rng := List.mem_range'.mpr ⟨j - (7 - M6.length), by omega, by omega⟩
              have her := List.length_erase_of_mem hj_in
              simp only [List.length_map, hi_rng, List.length_range'] at hl her; omega
          rw [permMask7_testBit_of_eq ph hph u k j hk hpk]; exact hM6_on u hu k hk_M6
        have hbd := lym_ri_lo_bound RI6.length ⟨hRI6_ge1, hRI6_le4⟩ (RIlo.map (permMask7 ph)) hnd_p hsub_p hpop_p hac_p hhi_p
        rwa [sumW7_map_permMask7 ph hph RIlo] at hbd
      by_cases hr6_ge2 : 2 ≤ RI6.length
      · -- r6 in {2, 3, 4} => sumW7 RI <= 80!
        have hRI_80 : sumW7 RI ≤ 80 := by
          have : RI6.length = 2 ∨ RI6.length = 3 ∨ RI6.length = 4 := by omega
          rcases this with h2 | h3 | h4
          · simp [h2] at hRIlo_bd; omega
          · simp [h3] at hRIlo_bd; omega
          · simp [h4] at hRIlo_bd; omega
        have hs_c : S.length = 0 ∨ S.length = 1 ∨ S.length = 2 := by omega
        rcases hs_c with hs0 | hs1 | hs2
        · omega
        · omega
        · -- s = 2: Lr <= 41 => 30 + 5 + 80 + 41 = 156 <= 157!
          let Sbits := [0,1,2,3,4].filter (fun k => S.contains (1 <<< k))
          have hSb_len : Sbits.length = 2 := by
            have hnd1 : (Sbits.map (1 <<< ·)).Nodup := map_nodup_of_inj ((by decide : ([0,1,2,3,4] : List Nat).Nodup).filter _)
              (fun a ha b hb he => by
                have ha5 := (List.mem_filter.mp ha).1; have hb5 := (List.mem_filter.mp hb).1
                simp only [List.mem_cons, List.not_mem_nil, or_false] at ha5 hb5
                rcases ha5 with rfl|rfl|rfl|rfl|rfl <;> rcases hb5 with rfl|rfl|rfl|rfl|rfl <;> first | rfl | (exfalso; revert he; decide))
            have hl1 := list_len_le_of_nodup_subset (Sbits.map (1 <<< ·)) S hnd1 (fun x hx => by obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx; exact List.contains_iff_mem.mp (List.mem_filter.mp hk).2)
            have hl2 := list_len_le_of_nodup_subset S (Sbits.map (1 <<< ·)) hS_nd (fun x hx => by
              obtain ⟨k, hk, rfl, _⟩ := hS_mem x hx
              exact List.mem_map_of_mem (List.mem_filter.mpr ⟨by
                have : k=0∨k=1∨k=2∨k=3∨k=4 := by omega
                rcases this with rfl|rfl|rfl|rfl|rfl <;> simp, List.contains_iff_mem.mpr hx⟩))
            rw [List.length_map] at hl1 hl2; omega
          have hSb_nd : Sbits.Nodup := (by decide : ([0,1,2,3,4] : List Nat).Nodup).filter _
          have hSb_lt : ∀ k ∈ Sbits, k < 5 := fun k hk => by
            have := (List.mem_filter.mp hk).1; simp only [List.mem_cons, List.not_mem_nil, or_false] at this
            rcases this with rfl|rfl|rfl|rfl|rfl <;> decide
          cases hf : Sbits with
          | nil => simp [hf] at hSb_len
          | cons a rs => cases rs with
            | nil => simp [hf] at hSb_len
            | cons b rs2 =>
              have : rs2 = [] := by rw [hf] at hSb_len; cases rs2 <;> simp_all
              subst this
              have ha_m : a ∈ Sbits := by rw [hf]; exact List.mem_cons_self
              have hb_m : b ∈ Sbits := by rw [hf]; exact List.mem_cons_of_mem a List.mem_cons_self
              have hne_ab : a ≠ b := fun e => by rw [hf] at hSb_nd; exact (List.nodup_cons.mp hSb_nd).1 (e ▸ List.mem_cons_self)
              have haF : (1 <<< a) ∈ F0 := (List.mem_filter.mp (List.mem_filter.mp (List.contains_iff_mem.mp (List.mem_filter.mp ha_m).2)).1).1
              have hbF : (1 <<< b) ∈ F0 := (List.mem_filter.mp (List.mem_filter.mp (List.contains_iff_mem.mp (List.mem_filter.mp hb_m).2)).1).1
              have hpair : ∃ u v, u < 5 ∧ v < 5 ∧ u ≠ v ∧
                  (∀ x ∈ Lr, x.testBit u = true → x.testBit v = true) := by
                rcases hF0_fb _ haF _ hbF with hl | hr
                · refine ⟨a, b, hSb_lt a ha_m, hSb_lt b hb_m, hne_ab, fun x hx hta => ?_⟩
                  have hlt_a : isLt (1 <<< a) x = true := by
                    have hne : 1 <<< a ≠ x := fun e => by
                      have hpc := (hLr_sub x hx).2.2; rw [← e] at hpc
                      have := hSb_lt a ha_m; have : a=0∨a=1∨a=2∨a=3∨a=4 := by omega
                      rcases this with rfl|rfl|rfl|rfl|rfl <;> (revert hpc; decide)
                    have hs : isSub (1 <<< a) x = true := by
                      simp only [isSub, beq_iff_eq]; apply Nat.eq_of_testBit_eq; intro k
                      rw [Nat.testBit_and, M2ExactRamsey.testBit_one_shiftLeft]
                      by_cases hk : k = a
                      · subst hk; simp [hta]
                      · simp [hk]
                    simp [isLt, hs, hne]
                  have hsub_b := (Bool.and_eq_true _ _ |>.mp (hl x (List.mem_filter.mp (List.mem_filter.mp hx).1).1 hlt_a)).2
                  have := congrArg (fun (z : Nat) => z.testBit b) (by simpa [isSub] using hsub_b)
                  rw [Nat.testBit_and, M2ExactRamsey.testBit_one_shiftLeft] at this; simpa using this
                · refine ⟨b, a, hSb_lt b hb_m, hSb_lt a ha_m, Ne.symm hne_ab, fun x hx htb => ?_⟩
                  have hlt_b : isLt (1 <<< b) x = true := by
                    have hne : 1 <<< b ≠ x := fun e => by
                      have hpc := (hLr_sub x hx).2.2; rw [← e] at hpc
                      have := hSb_lt b hb_m; have : b=0∨b=1∨b=2∨b=3∨b=4 := by omega
                      rcases this with rfl|rfl|rfl|rfl|rfl <;> (revert hpc; decide)
                    have hs : isSub (1 <<< b) x = true := by
                      simp only [isSub, beq_iff_eq]; apply Nat.eq_of_testBit_eq; intro k
                      rw [Nat.testBit_and, M2ExactRamsey.testBit_one_shiftLeft]
                      by_cases hk : k = b
                      · subst hk; simp [htb]
                      · simp [hk]
                    simp [isLt, hs, hne]
                  have hsub_a := (Bool.and_eq_true _ _ |>.mp (hr x (List.mem_filter.mp (List.mem_filter.mp hx).1).1 hlt_b)).2
                  have := congrArg (fun (z : Nat) => z.testBit a) (by simpa [isSub] using hsub_a)
                  rw [Nat.testBit_and, M2ExactRamsey.testBit_one_shiftLeft] at this; simpa using this
              obtain ⟨u, v, hu5, hv5, huv, hmono2⟩ := hpair
              let rest := [0,1,2,3,4].filter (fun k => k != u && k != v)
              let ord := [u, v] ++ rest
              have hord_nd : ord.Nodup := by
                rw [List.nodup_append]; refine ⟨by simp [huv], (by decide : ([0,1,2,3,4] : List Nat).Nodup).filter _, fun c hc d hd he => ?_⟩
                subst he; have hf := (List.mem_filter.mp hd).2
                rcases List.mem_cons.mp hc with rfl | hc'
                · simp at hf
                · simp at hc'; subst hc'; simp at hf
              have hord_lt : ∀ k ∈ ord, k < 5 := fun k hk => by
                rcases List.mem_append.mp hk with h | h
                · rcases List.mem_cons.mp h with rfl | h'
                  · exact hu5
                  · simp at h'; subst h'; exact hv5
                · have hm := (List.mem_filter.mp h).1; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm; rcases hm with rfl|rfl|rfl|rfl|rfl <;> decide
              have hord_len : ord.length = 5 := by
                have hu5' : u=0∨u=1∨u=2∨u=3∨u=4 := by omega
                have hv5' : v=0∨v=1∨v=2∨v=3∨v=4 := by omega
                rcases hu5' with rfl|rfl|rfl|rfl|rfl <;> rcases hv5' with rfl|rfl|rfl|rfl|rfl <;> first | (exact absurd rfl huv) | rfl
              have hmem_all : ∀ k < 5, k ∈ ord := fun k hk => by
                by_cases hku : k = u
                · exact List.mem_append_left _ (by simp [hku])
                · by_cases hkv : k = v
                  · exact List.mem_append_left _ (by simp [hkv])
                  · exact List.mem_append_right _ (List.mem_filter.mpr ⟨by
                      have : k=0∨k=1∨k=2∨k=3∨k=4 := by omega
                      rcases this with rfl|rfl|rfl|rfl|rfl
                      · exact List.mem_cons_self
                      · exact List.mem_cons_of_mem _ List.mem_cons_self
                      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
                      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
                      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))),
                      Bool.and_eq_true _ _ |>.mpr ⟨bne_iff_ne.mpr hku, bne_iff_ne.mpr hkv⟩⟩)
              have hidx_g : ∀ (xs : List Nat) (e : Nat) (hm : e ∈ xs), xs[xs.idxOf e]'(List.idxOf_lt_length_of_mem hm) = e := by
                intro xs e hm; induction xs with
                | nil => cases hm
                | cons z zs ih =>
                  by_cases hze : z = e
                  · subst hze; simp [List.idxOf_cons_self]
                  · have hb := beq_false_of_ne hze
                    have hm' := (List.mem_cons.mp hm).resolve_left (Ne.symm hze)
                    simp only [List.idxOf_cons, hb]; exact ih hm'
              let p : Nat → Nat := fun k => if k < 5 then ord.idxOf k else k
              have hp : isPerm7 p := ⟨fun k hk => by
                  by_cases h5 : k < 5
                  · simp only [p, h5, ↓reduceIte]; have := List.idxOf_lt_length_of_mem (hmem_all k h5); omega
                  · simp only [p, h5, ↓reduceIte]; exact hk,
                fun c d hc hd he => by
                  by_cases h5c : c < 5 <;> by_cases h5d : d < 5
                  · simp only [p, h5c, h5d, ↓reduceIte] at he
                    have h1 := hidx_g ord c (hmem_all c h5c); have h2 := hidx_g ord d (hmem_all d h5d); rw [← h1, ← h2]; congr 1
                  · simp only [p, h5c, h5d, ↓reduceIte] at he; have := List.idxOf_lt_length_of_mem (hmem_all c h5c); omega
                  · simp only [p, h5c, h5d, ↓reduceIte] at he; have := List.idxOf_lt_length_of_mem (hmem_all d h5d); omega
                  · simp only [p, h5c, h5d, ↓reduceIte] at he; exact he⟩
              have h5 : p 5 = 5 := by simp [p]
              have h6 : p 6 = 6 := by simp [p]
              have hpu : p u = 0 := by simp [p, hu5, ord, List.idxOf_cons_self]
              have hpv : p v = 1 := by
                have hne : (u == v) = false := beq_false_of_ne huv
                simp only [p, hv5, ↓reduceIte, ord, List.cons_append, List.idxOf_cons, hne,
                  beq_self_eq_true, ↓reduceIte]
                rfl
              obtain ⟨hLnd', hLsub', hLfb', hLsum'⟩ := map_b5_ge2_props Lr p hp h5 h6 hLr_nd hLr_sub hLr_fb
              have hLr_41 : sumW7 Lr ≤ 41 := by
                rw [← hLsum']
                apply b5_ge2_nested2_le_41 _ hLnd' hLsub' _ hLfb'
                intro z hz; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hz
                have hall2 : (List.range 4).all (fun t =>
                  if !t.testBit 0 || t.testBit 1 then decide (t = 0 ∨ t = 2 ∨ t = 3) else true) = true := by decide
                have htb : ∀ i < 2, (permMask7 p x &&& 3).testBit i = (permMask7 p x).testBit i := fun i hi => by
                  rw [Nat.testBit_and]; have : i=0∨i=1 := by omega
                  rcases this with rfl|rfl
                  · show ((permMask7 p x).testBit 0 && true) = (permMask7 p x).testBit 0; simp
                  · show ((permMask7 p x).testBit 1 && true) = (permMask7 p x).testBit 1; simp
                have hlt4 : permMask7 p x &&& 3 < 4 := by have := Nat.and_le_right (n := permMask7 p x) (m := 3); omega
                have hok := List.all_eq_true.mp hall2 (permMask7 p x &&& 3) (List.mem_range.mpr hlt4)
                have hc01 : (!(permMask7 p x &&& 3).testBit 0 || (permMask7 p x &&& 3).testBit 1) = true := by
                  rw [htb 0 (by omega), htb 1 (by omega)]
                  cases h0 : (permMask7 p x).testBit 0
                  · simp
                  · rw [permMask7_testBit_of_eq p hp x u 0 (by omega) hpu] at h0
                    rw [permMask7_testBit_of_eq p hp x v 1 (by omega) hpv]
                    simp [hmono2 x hx h0]
                rw [hc01] at hok; exact decide_eq_true_eq.mp (by simpa using hok)
              omega
      · -- r6 = 1: RI6 = [63], every z in RIlo has z.testBit 6 = true and popCount7 z <= 5!
        have hr6_1 : RI6.length = 1 := by omega
        have hRI_90 : sumW7 RI ≤ 90 := by simp [hr6_1] at hRIlo_bd; omega
        have hRIlo_b6 : ∀ z ∈ RIlo, z.testBit 6 = true := fun z hz =>
          hRI_bit6 z (List.mem_filter.mp hz).1 (fun e => by subst e; have := (List.mem_filter.mp hz).2; simp [popCount7] at this)
        have hRIlo_ac : isAntichainProp RIlo := fun a ha b hb =>
          hRI_ac a (List.mem_filter.mp ha).1 b (List.mem_filter.mp hb).1
        have hRIlo_sub : ∀ z ∈ RIlo, 1 ≤ z ∧ z ≤ 126 := fun z hz => hRI_sub z (List.mem_filter.mp hz).1
        have hs_c : S.length = 0 ∨ S.length = 1 ∨ S.length = 2 := by omega
        rcases hs_c with hs0 | hs1 | hs2
        · -- s = 0: 0 + 5 + 90 + 56 = 151 <= 157!
          omega
        · -- s = 1: permute S to [1], split on J5 = {j in {1..4} : 126 ^^^ (1 <<< j) in RIlo}
          cases hSf : S with
          | nil => simp [hSf] at hs1
          | cons sx rs =>
            have : rs = [] := by rw [hSf] at hs1; cases rs <;> simp_all
            subst this
            obtain ⟨ks, hks, rfl, hksF⟩ := hS_mem sx (by rw [hSf]; exact List.mem_cons_self)
            obtain ⟨p1, hp1, hmap1, hp5, hp6⟩ := exists_perm_b5_front [ks] (by simp) (fun i hi => by simp at hi; subst hi; exact hks)
            have hp1_ks : p1 ks = 0 := by have := hmap1 ks List.mem_cons_self; simp at this; omega
            obtain ⟨hLnd1, hLsub1, hLfb1, hLsum1⟩ := map_b5_ge2_props Lr p1 hp1 hp5 hp6 hLr_nd hLr_sub hLr_fb
            let L1 := Lr.map (permMask7 p1)
            let I1 := RIlo.map (permMask7 p1)
            have hI1_nd : I1.Nodup := map_nodup_of_inj (hRI_nd.filter _) (fun u hu v hv he =>
              permMask7_inj p1 hp1 u v (by have := (hRIlo_sub u hu).2; omega) (by have := (hRIlo_sub v hv).2; omega) he)
            have hI1_sub : ∀ z ∈ I1, 1 ≤ z ∧ z ≤ 126 := fun z hz => by
              obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hz; exact permMask7_mem_b7 p1 hp1 (hRIlo_sub u hu).1 (hRIlo_sub u hu).2
            have hI1_b6 : ∀ z ∈ I1, z.testBit 6 = true := fun z hz => by
              obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hz
              rw [permMask7_testBit_of_eq p1 hp1 u 6 6 (by omega) hp6]; exact hRIlo_b6 u hu
            have hI1_pop : ∀ z ∈ I1, popCount7 z ≤ 5 := fun z hz => by
              obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hz; rw [permMask7_popCount7 p1 hp1 u]; exact hRIlo_pop u hu
            have hI1_ac := isAntichainProp_perm7 p1 hp1 RIlo (fun z hz => by have := (hRIlo_sub z hz).2; omega) hRIlo_ac
            have hI1_sum : sumW7 I1 = sumW7 RIlo := sumW7_map_permMask7 p1 hp1 RIlo
            let F1 := F0.map (permMask7 p1)
            have hF1_fb : isFishburnProp F1 := isFishburnProp_perm7 p1 hp1 F0 (fun z hz => by have := (hF0_sub z hz).2; omega) hF0_fb
            let J5 := [1,2,3,4].filter (fun j => I1.contains (126 ^^^ (1 <<< j)))
            by_cases hj2 : 2 ≤ J5.length
            · -- |J5| >= 2 => pick 2 distinct j1, j2 in J5, map {j1,j2}->{1,2} fixing 0,5,6!
              -- Split L2 = Lr0 (bit 0 OFF) u Lr1 (bit 0 ON):
              --   * If some x2 in Lr0 has x2 < 124: Lr0 <= 32, every x1 in Lr1 contains x2 => Lr1 <= 9 => Lr <= 41 => 151 <= 157!
              --   * Else every x in Lr0 has bits 1,2 ON => Lr0 <= 14, Lr1 <= 26 (R4Cut5Lr1) => Lr <= 40 => 150 <= 157!
              cases hJ : J5 with
              | nil => simp [hJ] at hj2
              | cons j1 jrs => cases jrs with
                | nil => simp [hJ] at hj2
                | cons j2 _ =>
                  have hj1_m := List.mem_filter.mp (by change j1 ∈ J5; rw [hJ]; exact List.mem_cons_self)
                  have hj2_m := List.mem_filter.mp (by change j2 ∈ J5; rw [hJ]; exact List.mem_cons_of_mem j1 List.mem_cons_self)
                  have hJ_nd : J5.Nodup := ((by decide : ([1,2,3,4] : List Nat).Nodup).filter _)
                  rw [hJ] at hJ_nd
                  have hne_j : j1 ≠ j2 := fun e => (List.nodup_cons.mp hJ_nd).1 (e ▸ List.mem_cons_self)
                  have hj1_b : 1 ≤ j1 ∧ j1 < 5 := by have hm := hj1_m.1; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm; omega
                  have hj2_b : 1 ≤ j2 ∧ j2 < 5 := by have hm := hj2_m.1; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm; omega
                  have hz1_I1 : (126 ^^^ (1 <<< j1)) ∈ I1 := List.contains_iff_mem.mp hj1_m.2
                  have hz2_I1 : (126 ^^^ (1 <<< j2)) ∈ I1 := List.contains_iff_mem.mp hj2_m.2
                  have hz1_F1 : (126 ^^^ (1 <<< j1)) ∈ F1 := by
                    obtain ⟨u, hu, he⟩ := List.mem_map.mp hz1_I1
                    have h1 : permMask7 p1 u ∈ F1 := List.mem_map_of_mem (f := permMask7 p1) (List.mem_filter.mp (List.mem_filter.mp hu).1).1
                    exact he ▸ h1
                  have hz2_F1 : (126 ^^^ (1 <<< j2)) ∈ F1 := by
                    obtain ⟨u, hu, he⟩ := List.mem_map.mp hz2_I1
                    have h1 : permMask7 p1 u ∈ F1 := List.mem_map_of_mem (f := permMask7 p1) (List.mem_filter.mp (List.mem_filter.mp hu).1).1
                    exact he ▸ h1
                  have h1_F1 : 1 ∈ F1 := by
                    have hpm : permMask7 p1 (1 <<< ks) = 1 := by
                      apply Nat.eq_of_testBit_eq; intro k
                      by_cases hk : k < 7
                      · obtain ⟨c, hc, hpc⟩ := isPerm7_surj' p1 hp1 k hk
                        rw [permMask7_testBit_of_eq p1 hp1 (1 <<< ks) c k hc hpc, M2ExactRamsey.testBit_one_shiftLeft]
                        by_cases hck : c = ks
                        · subst hck; rw [hp1_ks] at hpc; subst hpc; simp
                        · have hkn0 : k ≠ 0 := fun e => hck (hp1.2 c ks hc (by omega) (by rw [hpc, e, hp1_ks]))
                          have hcf : (c == ks) = false := beq_false_of_ne hck
                          simp only [hcf]
                          cases k
                          · exact absurd rfl hkn0
                          · simp [Nat.testBit_succ]
                      · rw [Nat.testBit_lt_two_pow (by have := permMask7_lt_128 p1 hp1 (1 <<< ks); have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 7 ≤ k); omega),
                            Nat.testBit_lt_two_pow (by have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 7 ≤ k); omega)]
                    exact hpm ▸ List.mem_map_of_mem (f := permMask7 p1) hksF
                  -- Order {j1, j2} to {1, 2} fixing 0, 5, 6!
                  have hinc_z : isComp (126 ^^^ (1 <<< j1)) (126 ^^^ (1 <<< j2)) = false := by
                    have hj1_4 : j1=1∨j1=2∨j1=3∨j1=4 := by omega
                    have hj2_4 : j2=1∨j2=2∨j2=3∨j2=4 := by omega
                    rcases hj1_4 with rfl|rfl|rfl|rfl <;> rcases hj2_4 with rfl|rfl|rfl|rfl <;>
                      first | (exact absurd rfl hne_j) | decide
                  have hdir_j : ∃ a b, 1 ≤ a ∧ a < 5 ∧ 1 ≤ b ∧ b < 5 ∧ a ≠ b ∧
                      (126 ^^^ (1 <<< a)) ∈ F1 ∧ (126 ^^^ (1 <<< b)) ∈ F1 ∧
                      (∀ x ∈ L1, isLt x (126 ^^^ (1 <<< b)) = true → isSub x (126 ^^^ (1 <<< a)) = true) := by
                    rcases downset_total_of_fishburn F1 hF1_fb _ _ hz1_F1 hz2_F1 hinc_z with hl | hr
                    · exact ⟨j2, j1, hj2_b.1, hj2_b.2, hj1_b.1, hj1_b.2, Ne.symm hne_j, hz2_F1, hz1_F1,
                        fun x hx hlt => hl x (by obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx; exact List.mem_map_of_mem (List.mem_filter.mp (List.mem_filter.mp hu).1).1) hlt⟩
                    · exact ⟨j1, j2, hj1_b.1, hj1_b.2, hj2_b.1, hj2_b.2, hne_j, hz1_F1, hz2_F1,
                        fun x hx hlt => hr x (by obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx; exact List.mem_map_of_mem (List.mem_filter.mp (List.mem_filter.mp hu).1).1) hlt⟩
                  obtain ⟨a, b, ha1, ha5, hb1, hb5, hab, hzaF, hzbF, hkill_ab⟩ := hdir_j
                  let rest := [1,2,3,4].filter (fun k => k != a && k != b)
                  let ord := [0, a, b] ++ rest
                  have hord_nd : ord.Nodup := by
                    rw [List.nodup_append]
                    refine ⟨by simp [hab]; omega, (by decide : ([1,2,3,4] : List Nat).Nodup).filter _, fun c hc d hd he => ?_⟩
                    have hde : d = c := he.symm
                    subst hde
                    have hf := (List.mem_filter.mp hd).2
                    have h1' := (List.mem_filter.mp hd).1
                    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc h1'
                    rcases hc with rfl|rfl|rfl
                    · rcases h1' with h|h|h|h <;> omega
                    · simp at hf
                    · simp at hf
                  have hord_len : ord.length = 5 := by
                    have ha4 : a=1∨a=2∨a=3∨a=4 := by omega
                    have hb4 : b=1∨b=2∨b=3∨b=4 := by omega
                    rcases ha4 with rfl|rfl|rfl|rfl <;> rcases hb4 with rfl|rfl|rfl|rfl <;> first | (exact absurd rfl hab) | rfl
                  have hmem_all : ∀ k < 5, k ∈ ord := fun k hk => by
                    by_cases h0 : k = 0
                    · exact List.mem_append_left _ (by simp [h0])
                    · by_cases ha' : k = a
                      · exact List.mem_append_left _ (by simp [ha'])
                      · by_cases hb' : k = b
                        · exact List.mem_append_left _ (by simp [hb'])
                        · exact List.mem_append_right _ (List.mem_filter.mpr ⟨by
                            have hk4 : k=1∨k=2∨k=3∨k=4 := by omega
                            rcases hk4 with rfl|rfl|rfl|rfl
                            · exact List.mem_cons_self
                            · exact List.mem_cons_of_mem _ List.mem_cons_self
                            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
                            · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)),
                            Bool.and_eq_true _ _ |>.mpr ⟨bne_iff_ne.mpr ha', bne_iff_ne.mpr hb'⟩⟩)
                  let p2 : Nat → Nat := fun k => if k < 5 then ord.idxOf k else k
                  have hidx_g : ∀ (xs : List Nat) (x : Nat) (hx : x ∈ xs), xs[xs.idxOf x]'(List.idxOf_lt_length_of_mem hx) = x := by
                    intro xs x hx; induction xs with
                    | nil => cases hx
                    | cons z zs ih =>
                      by_cases hzx : z = x
                      · subst hzx; simp [List.idxOf_cons_self]
                      · have hb := beq_false_of_ne hzx
                        have hx' := (List.mem_cons.mp hx).resolve_left (Ne.symm hzx)
                        simp only [List.idxOf_cons, hb]; exact ih hx'
                  have hp2 : isPerm7 p2 := ⟨fun k hk => by
                      by_cases h5 : k < 5
                      · simp only [p2, h5, ↓reduceIte]; have := List.idxOf_lt_length_of_mem (hmem_all k h5); omega
                      · simp only [p2, h5, ↓reduceIte]; exact hk,
                    fun c d hc hd he => by
                      by_cases h5c : c < 5 <;> by_cases h5d : d < 5
                      · simp only [p2, h5c, h5d, ↓reduceIte] at he
                        have h1 := hidx_g ord c (hmem_all c h5c); have h2 := hidx_g ord d (hmem_all d h5d); rw [← h1, ← h2]; congr 1
                      · simp only [p2, h5c, h5d, ↓reduceIte] at he; have := List.idxOf_lt_length_of_mem (hmem_all c h5c); omega
                      · simp only [p2, h5c, h5d, ↓reduceIte] at he; have := List.idxOf_lt_length_of_mem (hmem_all d h5d); omega
                      · simp only [p2, h5c, h5d, ↓reduceIte] at he; exact he⟩
                  have hp2_0 : p2 0 = 0 := by simp [p2, ord, List.idxOf_cons_self]
                  have hp2_a : p2 a = 1 := by
                    have h0a : (0 == a) = false := beq_false_of_ne (by omega)
                    simp only [p2, ha5, ↓reduceIte, ord, List.cons_append, List.idxOf_cons, h0a,
                      beq_self_eq_true, ↓reduceIte]
                    rfl
                  have hp2_b : p2 b = 2 := by
                    have h0b : (0 == b) = false := beq_false_of_ne (by omega)
                    have hab' : (a == b) = false := beq_false_of_ne hab
                    simp only [p2, hb5, ↓reduceIte, ord, List.cons_append, List.idxOf_cons, h0b, hab',
                      beq_self_eq_true, ↓reduceIte]
                    rfl
                  have hp2_5 : p2 5 = 5 := by simp [p2]
                  have hp2_6 : p2 6 = 6 := by simp [p2]
                  obtain ⟨hLnd2, hLsub2, hLfb2, hLsum2⟩ := map_b5_ge2_props L1 p2 hp2 hp2_5 hp2_6 hLnd1 hLsub1 hLfb1
                  let L2 := L1.map (permMask7 p2)
                  let Lr0 := L2.filter (fun x => !x.testBit 0)
                  let Lr1 := L2.filter (fun x => x.testBit 0)
                  have hsp01 : sumW7 L2 = sumW7 Lr0 + sumW7 Lr1 := by
                    have h := sumW7_filter_split L2 (fun x => x.testBit 0)
                    change sumW7 Lr1 + sumW7 Lr0 = sumW7 L2 at h; omega
                  have hF2_fb : isFishburnProp (F1.map (permMask7 p2)) := isFishburnProp_perm7 p2 hp2 F1 (fun z hz => by
                    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hz; have := (permMask7_mem_b7 p1 hp1 (hF0_sub u hu).1 (hF0_sub u hu).2).2; omega) hF1_fb
                  have ht1_ne : ∀ k, k ≠ 0 → (1 : Nat).testBit k = false := fun k hk => by
                    cases k
                    · exact absurd rfl hk
                    · simp [Nat.testBit_succ]
                  have h1_F2 : 1 ∈ F1.map (permMask7 p2) := by
                    have hpm : permMask7 p2 1 = 1 := by
                      apply Nat.eq_of_testBit_eq; intro k
                      by_cases hk : k < 7
                      · obtain ⟨c, hc, hpc⟩ := isPerm7_surj' p2 hp2 k hk
                        rw [permMask7_testBit_of_eq p2 hp2 1 c k hc hpc]
                        by_cases hc0 : c = 0
                        · subst hc0; rw [hp2_0] at hpc; subst hpc; rfl
                        · have hkn0 : k ≠ 0 := fun e => hc0 (hp2.2 c 0 hc (by omega) (by rw [hpc, e, hp2_0]))
                          rw [ht1_ne c hc0, ht1_ne k hkn0]
                      · rw [Nat.testBit_lt_two_pow (by have := permMask7_lt_128 p2 hp2 1; have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 7 ≤ k); omega),
                            Nat.testBit_lt_two_pow (by have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 7 ≤ k); omega)]
                    exact hpm ▸ List.mem_map_of_mem (f := permMask7 p2) h1_F1
                  have hpm_za : permMask7 p2 (126 ^^^ (1 <<< a)) = 124 := by
                    apply Nat.eq_of_testBit_eq; intro k
                    by_cases hk : k < 7
                    · obtain ⟨c, hc, hpc⟩ := isPerm7_surj' p2 hp2 k hk
                      rw [permMask7_testBit_of_eq p2 hp2 _ c k hc hpc]
                      by_cases hc0 : c = 0
                      · subst hc0; rw [hp2_0] at hpc; subst hpc
                        have ha4 : a=1∨a=2∨a=3∨a=4 := by omega
                        rcases ha4 with rfl|rfl|rfl|rfl <;> decide
                      · by_cases hca : c = a
                        · rw [hca] at hpc ⊢; rw [hp2_a] at hpc; subst hpc
                          have ha4 : a=1∨a=2∨a=3∨a=4 := by omega
                          rcases ha4 with rfl|rfl|rfl|rfl <;> decide
                        · have hkn0 : k ≠ 0 := fun e => hc0 (hp2.2 c 0 hc (by omega) (by rw [hpc, e, hp2_0]))
                          have hkn1 : k ≠ 1 := fun e => hca (hp2.2 c a hc (by omega) (by rw [hpc, e, hp2_a]))
                          have h124 : (124 : Nat).testBit k = true := by
                            have : k=2∨k=3∨k=4∨k=5∨k=6 := by omega
                            rcases this with rfl|rfl|rfl|rfl|rfl <;> rfl
                          rw [h124]
                          have ha4 : a=1∨a=2∨a=3∨a=4 := by omega
                          have hc6 : c=1∨c=2∨c=3∨c=4∨c=5∨c=6 := by omega
                          rcases ha4 with rfl|rfl|rfl|rfl <;> rcases hc6 with rfl|rfl|rfl|rfl|rfl|rfl <;> first | (exact absurd rfl hca) | decide
                    · rw [Nat.testBit_lt_two_pow (by have := permMask7_lt_128 p2 hp2 (126 ^^^ (1 <<< a)); have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 7 ≤ k); omega),
                          Nat.testBit_lt_two_pow (by have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 7 ≤ k); omega)]
                  have h124_F2 : 124 ∈ F1.map (permMask7 p2) := hpm_za ▸ List.mem_map_of_mem (f := permMask7 p2) hzaF
                  -- Every x in Lr0 has bits (1, 2) NOT equal to (true, false)!
                  have hLr0_pool : ∀ x ∈ Lr0, x ∈ ([6, 12, 14, 20, 22, 24, 28, 30] : List Nat) := fun x hx => by
                    have hx' := List.mem_filter.mp hx; have ⟨h1, h2, h3⟩ := hLsub2 x hx'.1
                    have hb0 : x.testBit 0 = false := by simpa using hx'.2
                    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx'.1
                    have hnk : ¬((permMask7 p2 y).testBit 1 = true ∧ (permMask7 p2 y).testBit 2 = false) := by
                      rintro ⟨ht1, hf2⟩
                      have hltb : isLt y (126 ^^^ (1 <<< b)) = true := by
                        have hsub_b : isSub y (126 ^^^ (1 <<< b)) = true := by
                          simp only [isSub, beq_iff_eq]; apply Nat.eq_of_testBit_eq; intro k
                          rw [Nat.testBit_and]
                          by_cases hk0 : k = 0
                          · subst hk0; rw [permMask7_testBit_of_eq p2 hp2 y 0 0 (by omega) hp2_0] at hb0; rw [hb0]; simp
                          · by_cases hkb : k = b
                            · rw [hkb]; rw [permMask7_testBit_of_eq p2 hp2 y b 2 (by omega) hp2_b] at hf2; rw [hf2]; simp
                            · by_cases hk5 : k < 5
                              · have hb4 : b=1∨b=2∨b=3∨b=4 := by omega
                                have hk4 : k=1∨k=2∨k=3∨k=4 := by omega
                                have htb1 : (126 ^^^ (1 <<< b)).testBit k = true := by
                                  rcases hb4 with rfl|rfl|rfl|rfl <;> rcases hk4 with rfl|rfl|rfl|rfl <;> first | (exact absurd rfl hkb) | rfl
                                rw [htb1]; simp
                              · rw [Nat.testBit_lt_two_pow (by have := (hLsub1 y hy).2.1; have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 5 ≤ k); omega)]; simp
                        have hne : y ≠ 126 ^^^ (1 <<< b) := fun e => by
                          have hyu := (hLsub1 y hy).2.1
                          have hb4 : b=1∨b=2∨b=3∨b=4 := by omega
                          rcases hb4 with rfl|rfl|rfl|rfl <;> (rw [e] at hyu; exact absurd hyu (by decide))
                        simp [isLt, hsub_b, hne]
                      have hsua := hkill_ab y hy hltb
                      have htb_a := congrArg (fun (z : Nat) => z.testBit a) (by simpa [isSub] using hsua)
                      have hya : y.testBit a = true := by rw [← permMask7_testBit_of_eq p2 hp2 y a 1 (by omega) hp2_a]; exact ht1
                      have hfa : (126 ^^^ (1 <<< a)).testBit a = false := by
                        have ha4 : a=1∨a=2∨a=3∨a=4 := by omega
                        rcases ha4 with rfl|rfl|rfl|rfl <;> rfl
                      rw [Nat.testBit_and, hya, hfa] at htb_a; cases htb_a
                    have hall30 : (List.range' 1 30).all (fun t =>
                      t.testBit 0 || decide (popCount7 t < 2) || (t.testBit 1 && !t.testBit 2) ||
                      ([6, 12, 14, 20, 22, 24, 28, 30] : List Nat).contains t) = true := by decide
                    have hr := List.all_eq_true.mp hall30 (permMask7 p2 y) (List.mem_range'.mpr ⟨permMask7 p2 y - 1, by omega, by omega⟩)
                    simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, List.contains_iff_mem] at hr
                    rcases hr with ((h | h) | ⟨h1', h2'⟩) | h
                    · rw [hb0] at h; cases h
                    · omega
                    · exact absurd ⟨h1', h2'⟩ hnk
                    · exact h
                  have hLr_41 : sumW7 Lr ≤ 41 := by
                    rw [← hLsum1, ← hLsum2, hsp01]
                    cases hany : Lr0.any (fun x2 => isLt x2 124)
                    · -- NO x2 in Lr0 below 124 => every x in Lr0 has bit 1 ON, hence in [6,14,22,30] (<= 14)! Lr1 <= 26!
                      have h0_14 : sumW7 Lr0 ≤ 14 := by
                        have hm : ∀ x ∈ Lr0, x ∈ ([6, 14, 22, 30] : List Nat) := fun x hx => by
                          have hp0 := hLr0_pool x hx
                          have hnf := List.any_eq_false.mp hany x hx
                          have : x = 6 ∨ x = 12 ∨ x = 14 ∨ x = 20 ∨ x = 22 ∨ x = 24 ∨ x = 28 ∨ x = 30 := by simpa using hp0
                          rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | decide | (exfalso; revert hnf; decide)
                        exact Nat.le_trans (sumW7_le_of_subset_nodup Lr0 _ (hLnd2.filter _) hm) (by decide)
                      have h1_26 : sumW7 Lr1 ≤ 26 := b5_b0_ge2_fishburn_le_26 Lr1 (hLnd2.filter _) (fun x hx => by
                        have hx' := List.mem_filter.mp hx; have ⟨h1, h2, h3⟩ := hLsub2 x hx'.1; have hb0 := hx'.2
                        have : x=1∨x=2∨x=3∨x=4∨x=5∨x=6∨x=7∨x=8∨x=9∨x=10∨x=11∨x=12∨x=13∨x=14∨x=15∨
                               x=16∨x=17∨x=18∨x=19∨x=20∨x=21∨x=22∨x=23∨x=24∨x=25∨x=26∨x=27∨x=28∨x=29∨x=30 := by omega
                        rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
                          first | decide | (exfalso; revert hb0 h3; decide)) (fun c hc d hd => by
                        have hcF : c ∈ L2 := (List.mem_filter.mp hc).1; have hdF : d ∈ L2 := (List.mem_filter.mp hd).1
                        rcases hLfb2 c hcF d hdF with hl | hr
                        · left; intro z hz; exact hl z (List.mem_filter.mp hz).1
                        · right; intro z hz; exact hr z (List.mem_filter.mp hz).1)
                      omega
                    · -- EXISTS x2 in Lr0 below 124 => every x1 in Lr1 contains x2 (else {1<x1, x2<124} is 2C_2) => Lr1 <= 9! Lr0 <= 32!
                      obtain ⟨x2, hx2, hx2_lt⟩ := List.any_eq_true.mp hany
                      have h0_32 : sumW7 Lr0 ≤ 32 := Nat.le_trans (sumW7_le_of_subset_nodup Lr0 _ (hLnd2.filter _) hLr0_pool) (by decide)
                      have h1_9 : sumW7 Lr1 ≤ 9 := by
                        have hx2_p := hLr0_pool x2 hx2
                        have hsub_x2 : ∀ x1 ∈ Lr1, isSub x2 x1 = true := fun x1 hx1 => by
                          have h1_lt : isLt 1 x1 = true := by
                            have hx1' := List.mem_filter.mp hx1; have ⟨h1, h2, h3⟩ := hLsub2 x1 hx1'.1; have hb0 := hx1'.2
                            have : x1=1∨x1=2∨x1=3∨x1=4∨x1=5∨x1=6∨x1=7∨x1=8∨x1=9∨x1=10∨x1=11∨x1=12∨x1=13∨x1=14∨x1=15∨
                                   x1=16∨x1=17∨x1=18∨x1=19∨x1=20∨x1=21∨x1=22∨x1=23∨x1=24∨x1=25∨x1=26∨x1=27∨x1=28∨x1=29∨x1=30 := by omega
                            rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
                              first | decide | (exfalso; revert hb0 h3; decide)
                          have hL2_F2 : ∀ w ∈ L2, w ∈ F1.map (permMask7 p2) := fun w hw => by
                            obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw; obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
                            exact List.mem_map_of_mem (List.mem_map_of_mem (List.mem_filter.mp (List.mem_filter.mp hu).1).1)
                          have hinc_12 : isComp 1 x2 = false := by
                            have : x2=6∨x2=12∨x2=14∨x2=20∨x2=22∨x2=24∨x2=28∨x2=30 := by simpa using hx2_p
                            rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
                          cases h : isSub x2 x1
                          · exfalso
                            have hns_1 : isSub 1 124 = false := by decide
                            have hnx1 : isSub x1 124 = false := by
                              have hb0 := (List.mem_filter.mp hx1).2; have h124b : (124 : Nat).testBit 0 = false := by decide
                              cases hs : isSub x1 124; rfl
                              have := congrArg (fun (z : Nat) => z.testBit 0) (by simpa [isSub] using hs)
                              rw [Nat.testBit_and, hb0, h124b] at this; cases this
                            have hnx2 : isSub 124 x1 = false := by
                              have hx1u := (hLsub2 x1 (List.mem_filter.mp hx1).1).2.1
                              cases hs : isSub 124 x1; rfl
                              have := (isSub_iff_and 124 x1).mp hs; have := Nat.and_le_right (n := 124) (m := x1); omega
                            have h12_f : isSub x1 x2 = false := by
                              have hb0 := (List.mem_filter.mp hx1).2; have hx2b : x2.testBit 0 = false := by simpa using (List.mem_filter.mp hx2).2
                              cases hs : isSub x1 x2; rfl
                              have := congrArg (fun (z : Nat) => z.testBit 0) (by simpa [isSub] using hs)
                              rw [Nat.testBit_and, hb0, hx2b] at this; cases this
                            have hno := isFishburnProp_no_induced2C2 _ hF2_fb 1 h1_F2 x1 (hL2_F2 x1 (List.mem_filter.mp hx1).1) x2 (hL2_F2 x2 (List.mem_filter.mp hx2).1) 124 h124_F2
                            simp [isInduced2C2, h1_lt, hx2_lt, isComp, h, h12_f, hns_1, hnx1, hnx2] at hno
                            have hns_124 : isSub 124 1 = false := by decide
                            simp [isComp] at hinc_12
                            exact absurd (hno hinc_12.1 hinc_12.2) (by rw [hns_124]; decide)
                          · rfl
                        have hup_9 : sumW7 (([3,5,7,9,11,13,15,17,19,21,23,25,27,29] : List Nat).filter (fun x1 => isSub x2 x1)) ≤ 9 := by
                          have hx2_12 : x2 = 12 ∨ x2 = 20 ∨ x2 = 24 ∨ x2 = 28 := by
                            have : x2=6∨x2=12∨x2=14∨x2=20∨x2=22∨x2=24∨x2=28∨x2=30 := by simpa using hx2_p
                            rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | decide | (exfalso; revert hx2_lt; decide)
                          rcases hx2_12 with rfl|rfl|rfl|rfl <;> decide
                        exact Nat.le_trans (sumW7_le_of_subset_nodup Lr1 _ (hLnd2.filter _) (fun x1 hx1 => by
                          have hx1' := List.mem_filter.mp hx1; have ⟨h1, h2, h3⟩ := hLsub2 x1 hx1'.1; have hb0 := hx1'.2
                          have hmem_p : x1 ∈ ([3,5,7,9,11,13,15,17,19,21,23,25,27,29] : List Nat) := by
                            have : x1=1∨x1=2∨x1=3∨x1=4∨x1=5∨x1=6∨x1=7∨x1=8∨x1=9∨x1=10∨x1=11∨x1=12∨x1=13∨x1=14∨x1=15∨
                                   x1=16∨x1=17∨x1=18∨x1=19∨x1=20∨x1=21∨x1=22∨x1=23∨x1=24∨x1=25∨x1=26∨x1=27∨x1=28∨x1=29∨x1=30 := by omega
                            rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
                              first | decide | (exfalso; revert hb0 h3; decide)
                          exact List.mem_filter.mpr ⟨hmem_p, hsub_x2 x1 hx1⟩)) hup_9
                      omega
                  omega
            · -- |J5| <= 1 => |I1.filter (!b0 && popCount7 == 5)| <= 2 => sumW7 I1 <= 66 => 15+5+15+66+56 = 157 <= 157!
              have hA05_le : (I1.filter (fun z => !z.testBit 0 && popCount7 z == 5)).length ≤ 2 := by
                let A05 := I1.filter (fun z => !z.testBit 0 && popCount7 z == 5)
                have hm : ∀ z ∈ A05, z ∈ 94 :: J5.map (fun j => 126 ^^^ (1 <<< j)) := fun z hz => by
                  have hz' := List.mem_filter.mp hz; have hzI := hz'.1
                  have hpc5 : popCount7 z = 5 := by simpa using (Bool.and_eq_true _ _ |>.mp hz'.2).2
                  have hb0 : z.testBit 0 = false := by have := (Bool.and_eq_true _ _ |>.mp hz'.2).1; simpa using this
                  have hb6 := hI1_b6 z hzI; have ⟨h1, h2⟩ := hI1_sub z hzI
                  have hall : (List.range' 1 126).all (fun t =>
                      !(popCount7 t == 5) || t.testBit 0 || !t.testBit 6 ||
                      ([94, 124, 122, 118, 110] : List Nat).contains t) = true := by decide
                  have hr := List.all_eq_true.mp hall z (List.mem_range'.mpr ⟨z - 1, by omega, by omega⟩)
                  simp only [Bool.or_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, List.contains_iff_mem] at hr
                  rcases hr with ((h | h) | h) | h
                  · exact absurd hpc5 h
                  · rw [hb0] at h; cases h
                  · rw [hb6] at h; cases h
                  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
                    rcases h with rfl|rfl|rfl|rfl|rfl
                    · exact List.mem_cons_self
                    · exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨1, List.mem_filter.mpr ⟨by decide, List.contains_iff_mem.mpr (by simpa using hzI)⟩, by decide⟩)
                    · exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨2, List.mem_filter.mpr ⟨by decide, List.contains_iff_mem.mpr (by simpa using hzI)⟩, by decide⟩)
                    · exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨3, List.mem_filter.mpr ⟨by decide, List.contains_iff_mem.mpr (by simpa using hzI)⟩, by decide⟩)
                    · exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨4, List.mem_filter.mpr ⟨by decide, List.contains_iff_mem.mpr (by simpa using hzI)⟩, by decide⟩)
                have hle := list_len_le_of_nodup_subset A05 _ (hI1_nd.filter _) hm
                simp only [List.length_cons, List.length_map] at hle
                exact Nat.le_trans hle (by omega)
              have hI1_66 := nested_i_lo_s1_J5_le_1_le_66 I1 hI1_nd hI1_sub hI1_b6 hI1_pop hA05_le hI1_ac
              omega
        · -- s = 2: sort S by upset in (Lr ++ RIlo) => Lr <= 41 AND RIlo <= 55 => 30+5+15+55+41 = 146 <= 157!
          let Sbits := [0,1,2,3,4].filter (fun k => S.contains (1 <<< k))
          have hSb_len : Sbits.length = 2 := by
            have hnd1 : (Sbits.map (1 <<< ·)).Nodup := map_nodup_of_inj ((by decide : ([0,1,2,3,4] : List Nat).Nodup).filter _)
              (fun a ha b hb he => by
                have ha5 := (List.mem_filter.mp ha).1; have hb5 := (List.mem_filter.mp hb).1
                simp only [List.mem_cons, List.not_mem_nil, or_false] at ha5 hb5
                rcases ha5 with rfl|rfl|rfl|rfl|rfl <;> rcases hb5 with rfl|rfl|rfl|rfl|rfl <;> first | rfl | (exfalso; revert he; decide))
            have hl1 := list_len_le_of_nodup_subset (Sbits.map (1 <<< ·)) S hnd1 (fun x hx => by obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx; exact List.contains_iff_mem.mp (List.mem_filter.mp hk).2)
            have hl2 := list_len_le_of_nodup_subset S (Sbits.map (1 <<< ·)) hS_nd (fun x hx => by
              obtain ⟨k, hk, rfl, _⟩ := hS_mem x hx
              exact List.mem_map_of_mem (List.mem_filter.mpr ⟨by
                have : k=0∨k=1∨k=2∨k=3∨k=4 := by omega
                rcases this with rfl|rfl|rfl|rfl|rfl <;> simp, List.contains_iff_mem.mpr hx⟩))
            rw [List.length_map] at hl1 hl2; omega
          have hSb_nd : Sbits.Nodup := (by decide : ([0,1,2,3,4] : List Nat).Nodup).filter _
          have hSb_lt : ∀ k ∈ Sbits, k < 5 := fun k hk => by
            have := (List.mem_filter.mp hk).1; simp only [List.mem_cons, List.not_mem_nil, or_false] at this
            rcases this with rfl|rfl|rfl|rfl|rfl <;> decide
          cases hf : Sbits with
          | nil => simp [hf] at hSb_len
          | cons a rs => cases rs with
            | nil => simp [hf] at hSb_len
            | cons b rs2 =>
              have : rs2 = [] := by rw [hf] at hSb_len; cases rs2 <;> simp_all
              subst this
              have ha_m : a ∈ Sbits := by rw [hf]; exact List.mem_cons_self
              have hb_m : b ∈ Sbits := by rw [hf]; exact List.mem_cons_of_mem a List.mem_cons_self
              have hne_ab : a ≠ b := fun e => by rw [hf] at hSb_nd; exact (List.nodup_cons.mp hSb_nd).1 (e ▸ List.mem_cons_self)
              have haF : (1 <<< a) ∈ F0 := (List.mem_filter.mp (List.mem_filter.mp (List.contains_iff_mem.mp (List.mem_filter.mp ha_m).2)).1).1
              have hbF : (1 <<< b) ∈ F0 := (List.mem_filter.mp (List.mem_filter.mp (List.contains_iff_mem.mp (List.mem_filter.mp hb_m).2)).1).1
              have hpair : ∃ u v, u < 5 ∧ v < 5 ∧ u ≠ v ∧
                  (∀ x ∈ Lr, x.testBit u = true → x.testBit v = true) ∧
                  (∀ z ∈ RIlo, z.testBit u = true → z.testBit v = true) := by
                rcases hF0_fb _ haF _ hbF with hl | hr
                · refine ⟨a, b, hSb_lt a ha_m, hSb_lt b hb_m, hne_ab, fun x hx hta => ?_, fun z hz hta => ?_⟩
                  · have hlt_a : isLt (1 <<< a) x = true := by
                      have hne : 1 <<< a ≠ x := fun e => by
                        have hpc := (hLr_sub x hx).2.2; rw [← e] at hpc
                        have := hSb_lt a ha_m; have : a=0∨a=1∨a=2∨a=3∨a=4 := by omega
                        rcases this with rfl|rfl|rfl|rfl|rfl <;> (revert hpc; decide)
                      have hs : isSub (1 <<< a) x = true := by
                        simp only [isSub, beq_iff_eq]; apply Nat.eq_of_testBit_eq; intro k
                        rw [Nat.testBit_and, M2ExactRamsey.testBit_one_shiftLeft]
                        by_cases hk : k = a
                        · subst hk; simp [hta]
                        · simp [hk]
                      simp [isLt, hs, hne]
                    have hsub_b := (Bool.and_eq_true _ _ |>.mp (hl x (List.mem_filter.mp (List.mem_filter.mp hx).1).1 hlt_a)).2
                    have := congrArg (fun (z : Nat) => z.testBit b) (by simpa [isSub] using hsub_b)
                    rw [Nat.testBit_and, M2ExactRamsey.testBit_one_shiftLeft] at this; simpa using this
                  · have hlt_a : isLt (1 <<< a) z = true := by
                      have hne : 1 <<< a ≠ z := fun e => by
                        have hb6 := hRIlo_b6 z hz; rw [← e] at hb6
                        have := hSb_lt a ha_m; have : a=0∨a=1∨a=2∨a=3∨a=4 := by omega
                        rcases this with rfl|rfl|rfl|rfl|rfl <;> (revert hb6; decide)
                      have hs : isSub (1 <<< a) z = true := by
                        simp only [isSub, beq_iff_eq]; apply Nat.eq_of_testBit_eq; intro k
                        rw [Nat.testBit_and, M2ExactRamsey.testBit_one_shiftLeft]
                        by_cases hk : k = a
                        · subst hk; simp [hta]
                        · simp [hk]
                      simp [isLt, hs, hne]
                    have hsub_b := (Bool.and_eq_true _ _ |>.mp (hl z (List.mem_filter.mp (List.mem_filter.mp hz).1).1 hlt_a)).2
                    have := congrArg (fun (w : Nat) => w.testBit b) (by simpa [isSub] using hsub_b)
                    rw [Nat.testBit_and, M2ExactRamsey.testBit_one_shiftLeft] at this; simpa using this
                · refine ⟨b, a, hSb_lt b hb_m, hSb_lt a ha_m, Ne.symm hne_ab, fun x hx htb => ?_, fun z hz htb => ?_⟩
                  · have hlt_b : isLt (1 <<< b) x = true := by
                      have hne : 1 <<< b ≠ x := fun e => by
                        have hpc := (hLr_sub x hx).2.2; rw [← e] at hpc
                        have := hSb_lt b hb_m; have : b=0∨b=1∨b=2∨b=3∨b=4 := by omega
                        rcases this with rfl|rfl|rfl|rfl|rfl <;> (revert hpc; decide)
                      have hs : isSub (1 <<< b) x = true := by
                        simp only [isSub, beq_iff_eq]; apply Nat.eq_of_testBit_eq; intro k
                        rw [Nat.testBit_and, M2ExactRamsey.testBit_one_shiftLeft]
                        by_cases hk : k = b
                        · subst hk; simp [htb]
                        · simp [hk]
                      simp [isLt, hs, hne]
                    have hsub_a := (Bool.and_eq_true _ _ |>.mp (hr x (List.mem_filter.mp (List.mem_filter.mp hx).1).1 hlt_b)).2
                    have := congrArg (fun (z : Nat) => z.testBit a) (by simpa [isSub] using hsub_a)
                    rw [Nat.testBit_and, M2ExactRamsey.testBit_one_shiftLeft] at this; simpa using this
                  · have hlt_b : isLt (1 <<< b) z = true := by
                      have hne : 1 <<< b ≠ z := fun e => by
                        have hb6 := hRIlo_b6 z hz; rw [← e] at hb6
                        have := hSb_lt b hb_m; have : b=0∨b=1∨b=2∨b=3∨b=4 := by omega
                        rcases this with rfl|rfl|rfl|rfl|rfl <;> (revert hb6; decide)
                      have hs : isSub (1 <<< b) z = true := by
                        simp only [isSub, beq_iff_eq]; apply Nat.eq_of_testBit_eq; intro k
                        rw [Nat.testBit_and, M2ExactRamsey.testBit_one_shiftLeft]
                        by_cases hk : k = b
                        · subst hk; simp [htb]
                        · simp [hk]
                      simp [isLt, hs, hne]
                    have hsub_a := (Bool.and_eq_true _ _ |>.mp (hr z (List.mem_filter.mp (List.mem_filter.mp hz).1).1 hlt_b)).2
                    have := congrArg (fun (w : Nat) => w.testBit a) (by simpa [isSub] using hsub_a)
                    rw [Nat.testBit_and, M2ExactRamsey.testBit_one_shiftLeft] at this; simpa using this
              obtain ⟨u, v, hu5, hv5, huv, hmonoL, hmonoI⟩ := hpair
              let rest := [0,1,2,3,4].filter (fun k => k != u && k != v)
              let ord := [u, v] ++ rest
              have hord_nd : ord.Nodup := by
                rw [List.nodup_append]; refine ⟨by simp [huv], (by decide : ([0,1,2,3,4] : List Nat).Nodup).filter _, fun c hc d hd he => ?_⟩
                subst he; have hf := (List.mem_filter.mp hd).2
                rcases List.mem_cons.mp hc with rfl | hc'
                · simp at hf
                · simp at hc'; subst hc'; simp at hf
              have hord_lt : ∀ k ∈ ord, k < 5 := fun k hk => by
                rcases List.mem_append.mp hk with h | h
                · rcases List.mem_cons.mp h with rfl | h'
                  · exact hu5
                  · simp at h'; subst h'; exact hv5
                · have hm := (List.mem_filter.mp h).1; simp only [List.mem_cons, List.not_mem_nil, or_false] at hm; rcases hm with rfl|rfl|rfl|rfl|rfl <;> decide
              have hord_len : ord.length = 5 := by
                have hu5' : u=0∨u=1∨u=2∨u=3∨u=4 := by omega
                have hv5' : v=0∨v=1∨v=2∨v=3∨v=4 := by omega
                rcases hu5' with rfl|rfl|rfl|rfl|rfl <;> rcases hv5' with rfl|rfl|rfl|rfl|rfl <;> first | (exact absurd rfl huv) | rfl
              have hmem_all : ∀ k < 5, k ∈ ord := fun k hk => by
                by_cases hku : k = u
                · exact List.mem_append_left _ (by simp [hku])
                · by_cases hkv : k = v
                  · exact List.mem_append_left _ (by simp [hkv])
                  · exact List.mem_append_right _ (List.mem_filter.mpr ⟨by
                      have : k=0∨k=1∨k=2∨k=3∨k=4 := by omega
                      rcases this with rfl|rfl|rfl|rfl|rfl
                      · exact List.mem_cons_self
                      · exact List.mem_cons_of_mem _ List.mem_cons_self
                      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
                      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
                      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))),
                      Bool.and_eq_true _ _ |>.mpr ⟨bne_iff_ne.mpr hku, bne_iff_ne.mpr hkv⟩⟩)
              have hidx_g : ∀ (xs : List Nat) (e : Nat) (hm : e ∈ xs), xs[xs.idxOf e]'(List.idxOf_lt_length_of_mem hm) = e := by
                intro xs e hm; induction xs with
                | nil => cases hm
                | cons z zs ih =>
                  by_cases hze : z = e
                  · subst hze; simp [List.idxOf_cons_self]
                  · have hb := beq_false_of_ne hze
                    have hm' := (List.mem_cons.mp hm).resolve_left (Ne.symm hze)
                    simp only [List.idxOf_cons, hb]; exact ih hm'
              let p : Nat → Nat := fun k => if k < 5 then ord.idxOf k else k
              have hp : isPerm7 p := ⟨fun k hk => by
                  by_cases h5 : k < 5
                  · simp only [p, h5, ↓reduceIte]; have := List.idxOf_lt_length_of_mem (hmem_all k h5); omega
                  · simp only [p, h5, ↓reduceIte]; exact hk,
                fun c d hc hd he => by
                  by_cases h5c : c < 5 <;> by_cases h5d : d < 5
                  · simp only [p, h5c, h5d, ↓reduceIte] at he
                    have h1 := hidx_g ord c (hmem_all c h5c); have h2 := hidx_g ord d (hmem_all d h5d); rw [← h1, ← h2]; congr 1
                  · simp only [p, h5c, h5d, ↓reduceIte] at he; have := List.idxOf_lt_length_of_mem (hmem_all c h5c); omega
                  · simp only [p, h5c, h5d, ↓reduceIte] at he; have := List.idxOf_lt_length_of_mem (hmem_all d h5d); omega
                  · simp only [p, h5c, h5d, ↓reduceIte] at he; exact he⟩
              have h5 : p 5 = 5 := by simp [p]
              have h6 : p 6 = 6 := by simp [p]
              have hpu : p u = 0 := by simp [p, hu5, ord, List.idxOf_cons_self]
              have hpv : p v = 1 := by
                have hne : (u == v) = false := beq_false_of_ne huv
                simp only [p, hv5, ↓reduceIte, ord, List.cons_append, List.idxOf_cons, hne,
                  beq_self_eq_true, ↓reduceIte]
                rfl
              have hsuff2 : ∀ w : Nat, (w.testBit 0 = true → w.testBit 1 = true) →
                  (w &&& 3) = 0 ∨ (w &&& 3) = 2 ∨ (w &&& 3) = 3 := fun w hm => by
                have hall2 : (List.range 4).all (fun t =>
                  if !t.testBit 0 || t.testBit 1 then decide (t = 0 ∨ t = 2 ∨ t = 3) else true) = true := by decide
                have htb : ∀ i < 2, (w &&& 3).testBit i = w.testBit i := fun i hi => by
                  rw [Nat.testBit_and]; have : i=0∨i=1 := by omega
                  rcases this with rfl|rfl
                  · show (w.testBit 0 && true) = w.testBit 0; simp
                  · show (w.testBit 1 && true) = w.testBit 1; simp
                have hlt4 : w &&& 3 < 4 := by have := Nat.and_le_right (n := w) (m := 3); omega
                have hok := List.all_eq_true.mp hall2 (w &&& 3) (List.mem_range.mpr hlt4)
                have hc01 : (!(w &&& 3).testBit 0 || (w &&& 3).testBit 1) = true := by
                  rw [htb 0 (by omega), htb 1 (by omega)]
                  cases h0 : w.testBit 0; simp; simp [hm h0]
                rw [hc01] at hok; exact decide_eq_true_eq.mp (by simpa using hok)
              obtain ⟨hLnd', hLsub', hLfb', hLsum'⟩ := map_b5_ge2_props Lr p hp h5 h6 hLr_nd hLr_sub hLr_fb
              have hLr_41 : sumW7 Lr ≤ 41 := by
                rw [← hLsum']
                exact b5_ge2_nested2_le_41 _ hLnd' hLsub' (fun z hz => by
                  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hz
                  exact hsuff2 _ (fun h0 => by
                    rw [permMask7_testBit_of_eq p hp x u 0 (by omega) hpu] at h0
                    rw [permMask7_testBit_of_eq p hp x v 1 (by omega) hpv]
                    exact hmonoL x hx h0)) hLfb'
              have hI_nd' := map_nodup_of_inj (hRI_nd.filter _) (fun c hc d hd he =>
                permMask7_inj p hp c d (by have := (hRIlo_sub c hc).2; omega) (by have := (hRIlo_sub d hd).2; omega) he)
              have hI_sub' : ∀ z ∈ RIlo.map (permMask7 p), 1 ≤ z ∧ z ≤ 126 := fun z hz => by
                obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hz; exact permMask7_mem_b7 p hp (hRIlo_sub c hc).1 (hRIlo_sub c hc).2
              have hI_b6' : ∀ z ∈ RIlo.map (permMask7 p), z.testBit 6 = true := fun z hz => by
                obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hz
                rw [permMask7_testBit_of_eq p hp c 6 6 (by omega) h6]; exact hRIlo_b6 c hc
              have hI_pop' : ∀ z ∈ RIlo.map (permMask7 p), popCount7 z ≤ 5 := fun z hz => by
                obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hz; rw [permMask7_popCount7 p hp c]; exact hRIlo_pop c hc
              have hI_ac' := isAntichainProp_perm7 p hp RIlo (fun z hz => by have := (hRIlo_sub z hz).2; omega) hRIlo_ac
              have hI_55 := nested_i_lo_s2_le_55 (RIlo.map (permMask7 p)) hI_nd' hI_sub' hI_b6' hI_pop'
                (fun z hz => by
                  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hz
                  exact hsuff2 _ (fun h0 => by
                    rw [permMask7_testBit_of_eq p hp c u 0 (by omega) hpu] at h0
                    rw [permMask7_testBit_of_eq p hp c v 1 (by omega) hpv]
                    exact hmonoI c hc h0)) hI_ac'
              rw [sumW7_map_permMask7 p hp RIlo] at hI_55
              omega

end R4Exact
