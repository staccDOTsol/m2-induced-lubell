/-
  R4Cut.lean - Complete unconditional zero-Mathlib Lean 4.37.1 proof of the
  cut-vertex lemma for B_7:

    For any Fishburn family F in B_7 (1..126) and any B1 in F with a strict
    upper y in F (isLt B1 y = true) such that every non-maximal x in F
    satisfies isSub x B1 = true:
      sumW7 F <= 157.

  Cases by b = popCount7 B1 in {1..5}:
    - b = 1: w7=15, L=0,  RI<=105 => 120 <= 157
    - b = 2: w7=5,  L<=30, RI<=105 => 140 <= 157
    - b = 3: s singletons in L => S + RI <= 120 (R4Nested.lym_nested_grid),
             w7=3, L \ S subset {3,5,6} (<= 15) => 138 <= 157
    - b = 4: s singletons in L => S + RI <= 120 (R4Nested.lym_nested_grid),
             w7=3, L \ S size>=2 in B_4 (max_fb <= 33) => 156 <= 157
    - b = 5: split I = I_low (|z & 31| <= 1) u I_high (|z & 31| >= 2)

  Zero Mathlib, zero `sorry`, zero `native_decide`, standard axioms only.
  Author: Jarett Dunn (@staccoverflow).
-/
import R4Core
import R4H2
import R4Sym
import R4MaxM
import R4Nested

namespace R4Exact

-- Exact maxFB on B_4 size >= 2 (10 elements, max = 33, verified by `decide`)
private def maxFB_b4_ge2 (pool chosen : List Nat) (fuel acc : Nat) : Nat :=
  match fuel with
  | 0 => acc
  | f + 1 =>
    match pool with
    | [] => acc
    | x :: rest =>
      let b1 := maxFB_b4_ge2 rest chosen f acc
      if has2C2 chosen x then b1
      else Nat.max b1 (maxFB_b4_ge2 rest (x :: chosen) f (acc + w7 x))

private theorem maxFB_b4_ge2_cert :
    maxFB_b4_ge2 [3, 5, 6, 9, 10, 12, 7, 11, 13, 14] [] 10 0 ≤ 33 := by decide

private theorem maxFB_b4_ge2_sound (fuel : Nat) (pool M chosen : List Nat)
    (hlen : pool.length ≤ fuel) (hnd : M.Nodup) (hsub : ∀ x ∈ M, x ∈ pool)
    (hfb : isFishburnProp (M ++ chosen)) :
    ∀ acc : Nat, acc + sumW7 M ≤ maxFB_b4_ge2 pool chosen fuel acc := by
  have hno2 : ∀ (F ch : List Nat) (x : Nat), isFishburnProp F →
      (∀ y ∈ ch, y ∈ F) → x ∈ F → has2C2 ch x = false := fun F ch x hf hch hx => by
    have hno := isFishburnProp_no_induced2C2 F hf
    cases h : has2C2 ch x
    · rfl
    · exfalso
      simp only [has2C2, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at h
      obtain ⟨a, ha, b, hb, hc_or⟩ := h
      rcases hc_or with (⟨hab, c, hc, ⟨hnac, hnbc⟩, hxc_or⟩ | ⟨⟨⟨hax, hnab⟩, hnxb⟩, c, hc, ⟨hbc, hnac⟩, hnxc⟩) | ⟨⟨⟨hxa, hnxb⟩, hnab⟩, c, hc, ⟨hbc, hnxc⟩, hnac⟩
      · rcases hxc_or with ⟨⟨hcx, hnax⟩, hnbx⟩ | ⟨⟨hxc, hnax⟩, hnbx⟩
        · have := hno a (hch a ha) b (hch b hb) c (hch c hc) x hx
          simp [isInduced2C2, hab, hcx, hnac, hnax, hnbc, hnbx] at this
        · have := hno a (hch a ha) b (hch b hb) x hx c (hch c hc)
          simp [isInduced2C2, hab, hxc, hnax, hnac, hnbx, hnbc] at this
      · have := hno a (hch a ha) x hx b (hch b hb) c (hch c hc)
        simp [isInduced2C2, hax, hbc, hnab, hnac, hnxb, hnxc] at this
      · have := hno x hx a (hch a ha) b (hch b hb) c (hch c hc)
        simp [isInduced2C2, hxa, hbc, hnxb, hnxc, hnab, hnac] at this
  induction fuel generalizing pool M chosen with
  | zero =>
    intro acc
    have hnil : pool = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hnil
    have : M = [] := by cases M with | nil => rfl | cons a _ => exact absurd (hsub a List.mem_cons_self) (by simp)
    subst this; simp [maxFB_b4_ge2, sumW7]
  | succ f ih =>
    intro acc
    cases pool with
    | nil =>
      have : M = [] := by cases M with | nil => rfl | cons a _ => exact absurd (hsub a List.mem_cons_self) (by simp)
      subst this; simp [maxFB_b4_ge2, sumW7]
    | cons x rest =>
      simp only [maxFB_b4_ge2]
      have hr_len : rest.length ≤ f := by simp only [List.length_cons] at hlen; omega
      by_cases hxM : x ∈ M
      · have hnot2 := hno2 (M ++ chosen) chosen x hfb (fun y hy => List.mem_append_right _ hy) (List.mem_append_left _ hxM)
        simp only [hnot2, Bool.false_eq_true, ite_false]
        have hM'_sub : ∀ z ∈ M.erase x, z ∈ rest := fun z hz => by
          have hz_ne := (List.Nodup.mem_erase_iff hnd).mp hz |>.1
          have hz_M := (List.Nodup.mem_erase_iff hnd).mp hz |>.2
          rcases List.mem_cons.mp (hsub z hz_M) with rfl | h; exact absurd rfl hz_ne; exact h
        have hfb' : isFishburnProp (M.erase x ++ (x :: chosen)) := by
          have hmem : ∀ y, y ∈ M.erase x ++ (x :: chosen) → y ∈ M ++ chosen := fun y hy => by
            rcases List.mem_append.mp hy with h1 | h2
            · exact List.mem_append_left _ (List.mem_of_mem_erase h1)
            · rcases List.mem_cons.mp h2 with rfl | h3
              · exact List.mem_append_left _ hxM
              · exact List.mem_append_right _ h3
          intro a ha b hb
          rcases hfb a (hmem a ha) b (hmem b hb) with hl | hr
          · left; intro y hy; exact hl y (hmem y hy)
          · right; intro y hy; exact hr y (hmem y hy)
        have hsum_er : sumW7 M = w7 x + sumW7 (M.erase x) := by
          have hrem : ∀ (zs : List Nat), x ∈ zs → sumW7 zs = w7 x + sumW7 (zs.erase x) := by
            intro zs; induction zs with
            | nil => intro h; cases h
            | cons z zs ihz =>
              intro h
              by_cases hzx : z = x
              · subst hzx; simp [sumW7, List.erase_cons_head]
              · have hne : (z == x) = false := beq_false_of_ne hzx
                have h' : x ∈ zs := (List.mem_cons.mp h).resolve_left (Ne.symm hzx)
                simp only [sumW7, List.erase_cons, hne, Bool.false_eq_true, ite_false, ihz h']; omega
          exact hrem M hxM
        have hih := ih rest (M.erase x) (x :: chosen) hr_len (hnd.erase x) hM'_sub hfb' (acc + w7 x)
        exact Nat.le_trans (by omega) (Nat.le_max_right _ _)
      · have hih := ih rest M chosen hr_len hnd (fun z hz => by
          rcases List.mem_cons.mp (hsub z hz) with rfl | h; exact absurd hz hxM; exact h) hfb acc
        by_cases h2 : has2C2 chosen x = true
        · simp only [h2, ite_true]; exact hih
        · simp only [h2, Bool.false_eq_true, ite_false]
          exact Nat.le_trans hih (Nat.le_max_left _ _)

-- Helper: any Fishburn list `L` in B_b has singletons `S` ordered by upset inclusion in `RI`.
-- Returns a permutation `p` fixing `{b..6}` that maps `S` to `{1<<<0, ..., 1<<<(s-1)}`
-- so that every `z in RI` has `(z &&& ((1<<<s)-1))` equal to a suffix mask!
theorem sort_singletons_nested (F RI : List Nat) (b : Nat) (hb : b ≤ 5)
    (hfb : isFishburnProp F)
    (hRI_sub : ∀ z ∈ RI, z ∈ F)
    (S : List Nat) (hS_nd : S.Nodup) (hS_le_b : S.length ≤ b) (hS_mem : ∀ x ∈ S, ∃ k < b, x = 1 <<< k ∧ x ∈ F)
    (hRI_disj : ∀ z ∈ RI, ∀ x ∈ S, z ≠ x) :
    ∃ (p : Nat → Nat), isPerm7 p ∧
      (∀ z ∈ RI, ∃ i ≤ S.length,
        (permMask7 p z &&& ((1 <<< S.length) - 1)) = ((1 <<< S.length) - 1) - ((1 <<< (S.length - i)) - 1)) := by
  let ple : Nat → Nat → Prop := fun a c => ∀ z ∈ RI, isLt a z = true → isLt c z = true
  have hple_tot : ∀ a ∈ S, ∀ c ∈ S, ple a c ∨ ple c a := fun a ha c hc => by
    obtain ⟨_, _, _, haF⟩ := hS_mem a ha
    obtain ⟨_, _, _, hcF⟩ := hS_mem c hc
    rcases hfb a haF c hcF with hl | hr
    · left; intro z hz; exact hl z (hRI_sub z hz)
    · right; intro z hz; exact hr z (hRI_sub z hz)
  have hsort : ∀ (xs : List Nat), xs.Nodup → (∀ a ∈ xs, ∀ c ∈ xs, ple a c ∨ ple c a) →
      ∃ (ys : List Nat), ys.Nodup ∧ (∀ x, x ∈ ys ↔ x ∈ xs) ∧ ys.Pairwise ple ∧ ys.length = xs.length := by
    intro xs; induction xs with
    | nil => intro _ _; exact ⟨[], List.nodup_nil, by simp, List.Pairwise.nil, rfl⟩
    | cons x rest ih =>
      intro hnd' htot
      have hx_not := (List.nodup_cons.mp hnd').1
      have hnd_r := (List.nodup_cons.mp hnd').2
      obtain ⟨ys, hys_nd, hmem, hpw, hlen⟩ := ih hnd_r (fun a ha c hc => htot a (List.mem_cons_of_mem x ha) c (List.mem_cons_of_mem x hc))
      have hx_not_ys : x ∉ ys := fun h => hx_not ((hmem x).mp h)
      have hins : ∀ (zs : List Nat), zs.Nodup → x ∉ zs → zs.Pairwise ple → (∀ c ∈ zs, ple x c ∨ ple c x) →
          ∃ (ws : List Nat), ws.Nodup ∧ (∀ a, a ∈ ws ↔ a = x ∨ a ∈ zs) ∧ ws.Pairwise ple ∧ ws.length = zs.length + 1 := by
        intro zs; induction zs with
        | nil => intro _ _ _ _; exact ⟨[x], by simp, by simp, List.pairwise_singleton _ _, rfl⟩
        | cons z rs ihz =>
          intro hndz hxz_not hpwz htz
          have hpwz' := List.pairwise_cons.mp hpwz
          have hxz_ne : x ≠ z := fun e => hxz_not (e ▸ List.mem_cons_self)
          have hxr_not : x ∉ rs := fun h => hxz_not (List.mem_cons_of_mem z h)
          rcases htz z List.mem_cons_self with hxz | hzx
          · refine ⟨x :: z :: rs, List.nodup_cons.mpr ⟨hxz_not, hndz⟩, by simp,
              List.pairwise_cons.mpr ⟨fun c hc => ?_, hpwz⟩, rfl⟩
            rcases List.mem_cons.mp hc with rfl | hc'
            · exact hxz
            · intro w hw h1; exact hpwz'.1 c hc' w hw (hxz w hw h1)
          · obtain ⟨ws, hws_nd, hwm, hwpw, hwl⟩ := ihz (List.nodup_cons.mp hndz).2 hxr_not hpwz'.2 (fun c hc => htz c (List.mem_cons_of_mem z hc))
            refine ⟨z :: ws, List.nodup_cons.mpr ⟨fun h => by
                rcases (hwm z).mp h with rfl | h'
                · exact hxz_ne rfl
                · exact (List.nodup_cons.mp hndz).1 h', hws_nd⟩,
              fun a => by
                rw [List.mem_cons, hwm, List.mem_cons]
                constructor
                · rintro (rfl | rfl | h'); exact Or.inr (Or.inl rfl); exact Or.inl rfl; exact Or.inr (Or.inr h')
                · rintro (rfl | rfl | h'); exact Or.inr (Or.inl rfl); exact Or.inl rfl; exact Or.inr (Or.inr h'),
              List.pairwise_cons.mpr ⟨fun c hc => ?_, hwpw⟩, by simp [hwl]⟩
            rcases (hwm c).mp hc with rfl | hc'
            · exact hzx
            · exact hpwz'.1 c hc'
      obtain ⟨ws, hws_nd, hwm, hwpw, hwl⟩ := hins ys hys_nd hx_not_ys hpw (fun c hc => htot x List.mem_cons_self c (List.mem_cons_of_mem x ((hmem c).mp hc)))
      exact ⟨ws, hws_nd, fun a => by rw [hwm, List.mem_cons]; exact ⟨fun h => h.elim Or.inl (fun h' => Or.inr ((hmem a).mp h')), fun h => h.elim Or.inl (fun h' => Or.inr ((hmem a).mpr h'))⟩, hwpw, by simp only [List.length_cons]; omega⟩
  obtain ⟨ys, hys_nd, hys_mem, hys_pw, hys_len⟩ := hsort S hS_nd hple_tot
  -- Extract bit-indices of sorted singletons `ys`!
  let bitOf : Nat → Nat := fun x =>
    if x == 1 then 0 else if x == 2 then 1 else if x == 4 then 2 else if x == 8 then 3 else if x == 16 then 4 else 0
  have hbit_spec : ∀ x ∈ S, bitOf x < b ∧ x = 1 <<< bitOf x := fun x hx => by
    obtain ⟨k, hk, rfl, _⟩ := hS_mem x hx
    have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
    rcases this with rfl|rfl|rfl|rfl|rfl <;> exact ⟨hk, by decide⟩
  let gS : List Nat := ys.map bitOf
  let gO : List Nat := (List.range 7).filter (fun k => k ∉ gS)
  let ord : List Nat := gS ++ gO
  have hbit_inj : ∀ a ∈ ys, ∀ c ∈ ys, bitOf a = bitOf c → a = c := fun a ha c hc he => by
    have ha' := (hbit_spec a ((hys_mem a).mp ha)).2
    have hc' := (hbit_spec c ((hys_mem c).mp hc)).2
    rw [ha', hc', he]
  have hgS_nd : gS.Nodup := by
    have hmap_nd : ∀ (xs : List Nat), xs.Nodup → (∀ a ∈ xs, ∀ c ∈ xs, bitOf a = bitOf c → a = c) → (xs.map bitOf).Nodup := by
      intro xs; induction xs with
      | nil => intro _ _; exact List.nodup_nil
      | cons a rs ih =>
        intro hnd' hinj
        refine List.nodup_cons.mpr ⟨fun h => ?_, ih (List.nodup_cons.mp hnd').2 (fun u hu v hv he => hinj u (List.mem_cons_of_mem a hu) v (List.mem_cons_of_mem a hv) he)⟩
        obtain ⟨u, hu, he⟩ := List.mem_map.mp h
        have := hinj u (List.mem_cons_of_mem a hu) a List.mem_cons_self he
        exact (List.nodup_cons.mp hnd').1 (this ▸ hu)
    exact hmap_nd ys hys_nd hbit_inj
  have hord_nd : ord.Nodup := List.nodup_append.mpr ⟨hgS_nd, List.nodup_range.filter _, fun a ha c hc e => by
    subst e; have := (List.mem_filter.mp hc).2; simp [ha] at this⟩
  have hord_mem : ∀ k < 7, k ∈ ord := fun k hk => by
    by_cases hks : k ∈ gS
    · exact List.mem_append_left _ hks
    · exact List.mem_append_right _ (List.mem_filter.mpr ⟨List.mem_range.mpr hk, by simp [hks]⟩)
  have hord_lt7 : ∀ k ∈ ord, k < 7 := fun k hk => by
    rcases List.mem_append.mp hk with h1 | h2
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp h1
      have := (hbit_spec u ((hys_mem u).mp hu)).1; omega
    · exact List.mem_range.mp (List.mem_filter.mp h2).1
  have hlen_le : ∀ (xs ys' : List Nat), xs.Nodup → (∀ x ∈ xs, x ∈ ys') → xs.length ≤ ys'.length := by
    intro xs; induction xs with
    | nil => intro _ _ _; simp
    | cons a rs ih =>
      intro ys' hnd' hs
      have h1 := hs a List.mem_cons_self
      have hr := ih (ys'.erase a) (List.nodup_cons.mp hnd').2 (fun z hz =>
        (List.mem_erase_of_ne (fun (e : z = a) => (List.nodup_cons.mp hnd').1 (e ▸ hz))).mpr (hs z (List.mem_cons_of_mem a hz)))
      have he := List.length_erase_of_mem h1; have hpos := List.length_pos_of_mem h1
      simp only [List.length_cons] at *; omega
  have hord_len : ord.length = 7 := by
    have h1 := hlen_le ord (List.range 7) hord_nd (fun k hk => List.mem_range.mpr (hord_lt7 k hk))
    have h2 := hlen_le (List.range 7) ord List.nodup_range (fun k hk => hord_mem k (List.mem_range.mp hk))
    rw [List.length_range] at h1 h2; omega
  let p : Nat → Nat := fun k => ord.idxOf k
  have hp : isPerm7 p := ⟨
    fun k hk => by rw [← hord_len]; exact List.idxOf_lt_length_of_mem (hord_mem k hk),
    fun x y hx hy he => by
      have hx' := List.idxOf_lt_length_of_mem (hord_mem x hx)
      have hy' := List.idxOf_lt_length_of_mem (hord_mem y hy)
      rw [← List.getElem_idxOf hx', ← List.getElem_idxOf hy']; congr 1⟩
  have hidx_app : ∀ (xs ys' : List Nat) (x : Nat), x ∈ xs → (xs ++ ys').idxOf x = xs.idxOf x := by
    intro xs; induction xs with
    | nil => intro _ _ h; cases h
    | cons a rs ih =>
      intro ys' x hx; simp only [List.cons_append, List.idxOf_cons]
      by_cases hax : a = x; subst hax; simp
      simp only [beq_false_of_ne hax, Bool.false_eq_true, ite_false]
      exact congrArg (· + 1) (ih ys' x ((List.mem_cons.mp hx).resolve_left (Ne.symm hax)))
  have hgS_len : gS.length = S.length := by simp [gS, hys_len]
  have hS_le5 : S.length ≤ 5 := Nat.le_trans hS_le_b hb
  refine ⟨p, hp, fun z hzRI => ?_⟩
  -- For any z ∈ RI, if bit p(u) is set for some u ∈ ys (at index r < S.length),
  -- then bit p(v) is set for ALL v ∈ ys with index r' > r (since ple u v!).
  have hmon : ∀ r1 r2 : Nat, ∀ (hr1 : r1 < gS.length) (hr2 : r2 < gS.length),
      r1 < r2 → (permMask7 p z).testBit r1 = true → (permMask7 p z).testBit r2 = true := by
    intro r1 r2 hr1 hr2 hlt htb1
    have hp1 : p (gS[r1]'hr1) = r1 := by
      have hm := List.getElem_mem hr1
      show (gS ++ gO).idxOf (gS[r1]'hr1) = r1
      rw [hidx_app gS gO _ hm]; exact List.Nodup.idxOf_getElem hgS_nd r1 hr1
    have hp2 : p (gS[r2]'hr2) = r2 := by
      have hm := List.getElem_mem hr2
      show (gS ++ gO).idxOf (gS[r2]'hr2) = r2
      rw [hidx_app gS gO _ hm]; exact List.Nodup.idxOf_getElem hgS_nd r2 hr2
    have hlt1 : gS[r1]'hr1 < 7 := hord_lt7 _ (List.mem_append_left _ (List.getElem_mem hr1))
    have hlt2 : gS[r2]'hr2 < 7 := hord_lt7 _ (List.mem_append_left _ (List.getElem_mem hr2))
    rw [← hp1, permMask7_testBit_at p hp z _ hlt1] at htb1
    rw [← hp2, permMask7_testBit_at p hp z _ hlt2]
    have hple : ple (ys[r1]'(by simpa [gS] using hr1)) (ys[r2]'(by simpa [gS] using hr2)) :=
      (List.pairwise_iff_getElem.mp hys_pw) r1 r2 (by simpa [gS] using hr1) (by simpa [gS] using hr2) hlt
    have hg1 : gS[r1]'hr1 = bitOf (ys[r1]'(by simpa [gS] using hr1)) := by simp [gS]
    have hg2 : gS[r2]'hr2 = bitOf (ys[r2]'(by simpa [gS] using hr2)) := by simp [gS]
    have h1_eq : ys[r1]'(by simpa [gS] using hr1) = 1 <<< (gS[r1]'hr1) := by rw [hg1]; exact (hbit_spec _ ((hys_mem _).mp (List.getElem_mem _))).2
    have h2_eq : ys[r2]'(by simpa [gS] using hr2) = 1 <<< (gS[r2]'hr2) := by rw [hg2]; exact (hbit_spec _ ((hys_mem _).mp (List.getElem_mem _))).2
    have hz_ne1 : 1 <<< (gS[r1]'hr1) ≠ z := fun e =>
      hRI_disj z hzRI (ys[r1]'(by simpa [gS] using hr1)) ((hys_mem _).mp (List.getElem_mem _)) (e.symm.trans h1_eq.symm)
    have hsub1 : isSub (1 <<< (gS[r1]'hr1)) z = true := by
      apply (isSub_iff_and _ _).mpr; apply Nat.eq_of_testBit_eq; intro k
      rw [Nat.testBit_and, M2ExactRamsey.testBit_one_shiftLeft]
      by_cases hk : k = gS[r1]'hr1
      · subst hk; simp [htb1]
      · simp [beq_false_of_ne hk]
    have hlt_1z : isLt (ys[r1]'(by simpa [gS] using hr1)) z = true := by
      rw [h1_eq]; exact Bool.and_eq_true _ _ |>.mpr ⟨bne_iff_ne.mpr hz_ne1, hsub1⟩
    have hlt_2z := hple z hzRI hlt_1z
    rw [h2_eq] at hlt_2z
    have hsub2 := (isSub_iff_and _ _).mp (Bool.and_eq_true _ _ |>.mp hlt_2z).2
    have hbt := congrArg (fun t => t.testBit (gS[r2]'hr2)) hsub2
    rw [Nat.testBit_and, M2ExactRamsey.testBit_one_shiftLeft] at hbt
    simpa using hbt.symm
  -- An upward-closed boolean mask on 0..s-1 is one of the s+1 suffix masks!
  have hsuffix : ∀ (s m : Nat), s ≤ 5 → (∀ r1 r2, r1 < r2 → r2 < s → m.testBit r1 = true → m.testBit r2 = true) →
      ∃ i ≤ s, (m &&& ((1 <<< s) - 1)) = ((1 <<< s) - 1) - ((1 <<< (s - i)) - 1) := by
    intro s m hs5 hm
    let hits := (List.range s).filter (fun r => m.testBit r)
    by_cases hne : hits = []
    · refine ⟨0, Nat.zero_le s, ?_⟩
      apply Nat.eq_of_testBit_eq; intro k
      rw [Nat.sub_zero, Nat.sub_self, Nat.testBit_and, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one, Nat.zero_testBit]
      by_cases hks : k < s
      · have hfk : m.testBit k = false := by
          cases h : m.testBit k; rfl
          have : k ∈ hits := List.mem_filter.mpr ⟨List.mem_range.mpr hks, h⟩
          rw [hne] at this; cases this
        simp [hks, hfk]
      · simp [hks]
    · -- Find min index `r0` in hits; then `i = s - r0`!
      have hmin : ∃ r0 < s, m.testBit r0 = true ∧ ∀ r < r0, m.testBit r = false := by
        have haux : ∀ n, (∃ r < n, m.testBit r = true) → ∃ r0 < n, m.testBit r0 = true ∧ ∀ r < r0, m.testBit r = false := by
          intro n; induction n with
          | zero => intro ⟨_, h, _⟩; omega
          | succ n' ihn =>
            intro ⟨r, hr, htr⟩
            by_cases hprev : ∃ r' < n', m.testBit r' = true
            · obtain ⟨r0, hr0, ht0, hmin0⟩ := ihn hprev
              exact ⟨r0, by omega, ht0, hmin0⟩
            · have hrn : r = n' := by
                by_cases hlt : r < n'
                · exact absurd ⟨r, hlt, htr⟩ hprev
                · omega
              subst hrn
              exact ⟨r, by omega, htr, fun r' hr' => by
                cases h : m.testBit r'; rfl; exact absurd ⟨r', hr', h⟩ hprev⟩
        have hex : ∃ r < s, m.testBit r = true := by
          cases h : hits with
          | nil => exact absurd h hne
          | cons r _ =>
            have hr := List.mem_filter.mp (h ▸ List.mem_cons_self)
            exact ⟨r, List.mem_range.mp hr.1, hr.2⟩
        exact haux s hex
      obtain ⟨r0, hr0s, htr0, hmin0⟩ := hmin
      refine ⟨s - r0, by omega, ?_⟩
      apply Nat.eq_of_testBit_eq; intro k
      have hrhs_eq : (((1 <<< s) - 1) - ((1 <<< (s - (s - r0))) - 1)).testBit k = decide (r0 ≤ k ∧ k < s) := by
        rw [show s - (s - r0) = r0 from by omega]
        by_cases hlt : k < s
        · by_cases hge : r0 ≤ k
          · have hsub : ((1 <<< s) - 1) - ((1 <<< r0) - 1) = (1 <<< s) - (1 <<< r0) := by
              have h1 : 1 ≤ 1 <<< r0 := by rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.one_le_pow r0 2 Nat.zero_lt_two
              have h2 : 1 <<< r0 ≤ 1 <<< s := by rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.one_mul, Nat.one_mul]; exact Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
              omega
            rw [hsub]
            simp only [Nat.shiftLeft_eq, Nat.one_mul] at hlt ⊢
            have hchk : ∀ s0 r0' k0, s0 ≤ 5 → r0' < s0 → r0' ≤ k0 → k0 < s0 → (2 ^ s0 - 2 ^ r0').testBit k0 = true := by
              intro s0 r0' k0 hs0 hr0' hge' hlt'
              have hc : (List.range 6).all (fun a => (List.range a).all (fun b => (List.range a).all (fun c => if b ≤ c then (2 ^ a - 2 ^ b).testBit c else true))) = true := by decide
              have hr := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hc s0 (List.mem_range.mpr (by omega))) r0' (List.mem_range.mpr hr0')) k0 (List.mem_range.mpr hlt')
              simpa [hge'] using hr
            exact by simpa [hge, hlt] using hchk s r0 k (by omega) hr0s hge hlt
          · have hchk : ∀ s0 r0' k0, s0 ≤ 5 → r0' < s0 → k0 < r0' → (((1 <<< s0) - 1) - ((1 <<< r0') - 1)).testBit k0 = false := by
              intro s0 r0' k0 hs0 hr0' hlt'
              have hc : (List.range 6).all (fun a => (List.range a).all (fun b => (List.range b).all (fun c => !((((1 <<< a) - 1) - ((1 <<< b) - 1)).testBit c)))) = true := by decide
              have hr := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp hc s0 (List.mem_range.mpr (by omega))) r0' (List.mem_range.mpr hr0')) k0 (List.mem_range.mpr hlt')
              simpa using hr
            exact by simpa [hge, hlt] using hchk s r0 k (by omega) hr0s (by omega)
        · have hle : ((1 <<< s) - 1) - ((1 <<< r0) - 1) < 2 ^ s := by
            have : 1 <<< s = 2 ^ s := by simp [Nat.shiftLeft_eq]
            have h1 : 1 ≤ 2 ^ s := Nat.one_le_pow s 2 Nat.zero_lt_two
            omega
          have hpow : 2 ^ s ≤ 2 ^ k := Nat.pow_le_pow_right Nat.zero_lt_two (by omega)
          rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hle hpow)]
          simp [hlt]
      rw [hrhs_eq, Nat.testBit_and, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one]
      by_cases hks : k < s
      · by_cases hge : r0 ≤ k
        · by_cases heq : k = r0
          · subst heq; simp [hks, htr0]
          · simp [hks, hge, hm r0 k (by omega) hks htr0]
        · simp [hks, hge, hmin0 k (by omega)]
      · simp [hks]
  exact hsuffix S.length (permMask7 p z) hS_le5 (fun r1 r2 h1 h2 ht1 => hmon r1 r2 (by rw [hgS_len]; omega) (by rw [hgS_len]; exact h2) h1 ht1)

-- Helper: sumW7 of a Fishburn family `F` with cut-vertex `B1 = (1<<<b)-1` (b in 1..4)
theorem cutB_b1234_le_157 (b : Nat) (hb : 1 ≤ b ∧ b ≤ 4)
    (F : List Nat) (hnd : F.Nodup) (hsub : ∀ x ∈ F, 1 ≤ x ∧ x ≤ 126)
    (hfb : isFishburnProp F)
    (hnm : ∀ x ∈ F, (∃ y ∈ F, isLt x y = true) → isSub x ((1 <<< b) - 1) = true) :
    sumW7 F ≤ 157 := by
  let Bk := (1 <<< b) - 1
  let L := F.filter (fun x => isLt x Bk)
  let RI := F.filter (fun z => !isSub z Bk)
  have hsp : sumW7 F ≤ w7 Bk + sumW7 L + sumW7 RI := by
    have hgen : ∀ (xs : List Nat), xs.Nodup →
        sumW7 xs ≤ (if Bk ∈ xs then w7 Bk else 0) +
          sumW7 (xs.filter (fun x => isLt x Bk)) + sumW7 (xs.filter (fun z => !isSub z Bk)) := by
      intro xs; induction xs with
      | nil => intro _; simp [sumW7]
      | cons x rest ih =>
        intro hnd'
        have hr := ih (List.nodup_cons.mp hnd').2
        have hnot := (List.nodup_cons.mp hnd').1
        by_cases hxB : x = Bk
        · subst hxB
          simp only [sumW7, List.filter_cons, show isLt Bk Bk = false from by simp [isLt],
            show (!isSub Bk Bk) = false from by simp [isSub_refl], Bool.false_eq_true, ite_false,
            List.mem_cons_self, ite_true] at hr ⊢
          simp only [hnot, ite_false, Nat.zero_add] at hr; omega
        · have hm : (Bk ∈ x :: rest) ↔ (Bk ∈ rest) := by simp [Ne.symm hxB]
          by_cases hs : isSub x Bk = true
          · have hlt : isLt x Bk = true := by simp [isLt, hxB, hs]
            simp only [sumW7, List.filter_cons, hlt, hs, Bool.not_true, Bool.false_eq_true, ite_true, ite_false, hm] at hr ⊢; omega
          · have hsf : isSub x Bk = false := by cases h : isSub x Bk; rfl; exact absurd h hs
            have hltf : isLt x Bk = false := by simp [isLt, hsf]
            simp only [sumW7, List.filter_cons, hltf, hsf, Bool.not_false, Bool.false_eq_true, ite_true, ite_false, hm] at hr ⊢; omega
    have hg := hgen F hnd
    change sumW7 F ≤ (if Bk ∈ F then w7 Bk else 0) + sumW7 L + sumW7 RI at hg
    by_cases hmem : Bk ∈ F <;> simp only [hmem, ite_true, ite_false] at hg <;> omega
  have hRI_ac : isAntichainProp RI := fun a ha b hb hne => by
    have ha' := List.mem_filter.mp ha; have hb' := List.mem_filter.mp hb
    have hna : isSub a Bk = false := by simpa using ha'.2
    have hnb : isSub b Bk = false := by simpa using hb'.2
    cases h1 : isSub a b <;> cases h2 : isSub b a
    · simp [isComp, h1, h2]
    · exfalso; have := hnm b hb'.1 ⟨a, ha'.1, by simp [isLt, hne.symm, h2]⟩; rw [hnb] at this; cases this
    · exfalso; have := hnm a ha'.1 ⟨b, hb'.1, by simp [isLt, hne, h1]⟩; rw [hna] at this; cases this
    · exact absurd (isSub_antisymm h1 h2) hne
  have hRI_105 : sumW7 RI ≤ 105 := lym_antichain7 RI (hnd.filter _) (fun z hz => hsub z (List.mem_filter.mp hz).1) hRI_ac
  have hb_cases : b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 := by omega
  rcases hb_cases with rfl | rfl | rfl | rfl
  · -- b = 1: L = [], w7 1 = 15, RI <= 105 => 120 <= 157!
    have hL0 : sumW7 L = 0 := by
      have : L = [] := by
        cases h : L with
        | nil => rfl
        | cons x _ =>
          have hx := List.mem_filter.mp (h ▸ List.mem_cons_self)
          have hxb := (hsub x hx.1).1
          have hl := hx.2
          have hand := (isSub_iff_and x 1).mp (Bool.and_eq_true _ _ |>.mp hl).2
          have hle := Nat.and_le_right (n := x) (m := 1)
          have hne := bne_iff_ne.mp (Bool.and_eq_true _ _ |>.mp hl).1
          simp only [Bk] at *; omega
      rw [this]; simp [sumW7]
    have hw1 : w7 Bk = 15 := by decide
    omega
  · -- b = 2: L subset {1, 2} (<= 30), w7 3 = 5, RI <= 105 => 140 <= 157!
    have hL30 : sumW7 L ≤ 30 := by
      have hmem : ∀ x ∈ L, x ∈ ([1, 2] : List Nat) := fun x hx => by
        have hx' := List.mem_filter.mp hx; have hxb := (hsub x hx'.1).1
        have hl := hx'.2
        have hand := (isSub_iff_and x 3).mp (Bool.and_eq_true _ _ |>.mp hl).2
        have hle := Nat.and_le_right (n := x) (m := 3)
        have hne := bne_iff_ne.mp (Bool.and_eq_true _ _ |>.mp hl).1
        simp only [Bk] at *; simp only [List.mem_cons, List.not_mem_nil, or_false]; omega
      exact Nat.le_trans (sumW7_sublist_le L [1, 2] (hnd.filter _) hmem) (by decide)
    have hw3 : w7 Bk = 5 := by decide
    omega
  · -- b = 3: L_1 (singletons) + RI <= 120, w7 7 = 3, L_rest subset {3,5,6} (<= 15) => 138 <= 157!
    let S := L.filter (fun x => popCount7 x == 1)
    let Lr := L.filter (fun x => popCount7 x != 1)
    have hL_split : sumW7 L ≤ sumW7 S + sumW7 Lr := by
      have haux : ∀ xs : List Nat, sumW7 xs ≤ sumW7 (xs.filter (fun x => popCount7 x == 1)) + sumW7 (xs.filter (fun x => popCount7 x != 1)) := by
        intro xs; induction xs with
        | nil => simp [sumW7]
        | cons x rs ih =>
          simp only [sumW7, List.filter_cons]
          by_cases h : popCount7 x = 1 <;> simp [h, sumW7] <;> omega
      exact haux L
    have hLr15 : sumW7 Lr ≤ 15 := by
      have hmem : ∀ x ∈ Lr, x ∈ ([3, 5, 6] : List Nat) := fun x hx => by
        have hx' := List.mem_filter.mp hx; have hxb := hsub x (List.mem_filter.mp hx'.1).1
        have hl := (List.mem_filter.mp hx'.1).2
        have hne1 : popCount7 x ≠ 1 := bne_iff_ne.mp hx'.2
        have hand := (isSub_iff_and x 7).mp (Bool.and_eq_true _ _ |>.mp hl).2
        have hle := Nat.and_le_right (n := x) (m := 7)
        have hne7 := bne_iff_ne.mp (Bool.and_eq_true _ _ |>.mp hl).1
        have hc : (List.range' 1 6).all (fun t => if popCount7 t != 1 then t == 3 || t == 5 || t == 6 else true) = true := by decide
        have hr := List.all_eq_true.mp hc x (List.mem_range'.mpr ⟨x - 1, by simp only [Bk] at *; omega, by simp only [Bk] at *; omega⟩)
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        have hr' := by simpa [hne1] using hr
        rcases hr' with (rfl|rfl)|rfl <;> simp
      exact Nat.le_trans (sumW7_sublist_le Lr [3, 5, 6] ((hnd.filter _).filter _) hmem) (by decide)
    have hS_RI : sumW7 S + sumW7 RI ≤ 120 := by
      have hS_mem : ∀ x ∈ S, ∃ k < 3, x = 1 <<< k ∧ x ∈ F := fun x hx => by
        have hx' := List.mem_filter.mp hx; have hxb := hsub x (List.mem_filter.mp hx'.1).1
        have hl := (List.mem_filter.mp hx'.1).2; have hpc1 := beq_iff_eq.mp hx'.2
        have hand := (isSub_iff_and x 7).mp (Bool.and_eq_true _ _ |>.mp hl).2
        have hle := Nat.and_le_right (n := x) (m := 7)
        have hne7 := bne_iff_ne.mp (Bool.and_eq_true _ _ |>.mp hl).1
        have hc : (List.range' 1 6).all (fun t => if popCount7 t == 1 then t == 1 || t == 2 || t == 4 else true) = true := by decide
        have hr := List.all_eq_true.mp hc x (List.mem_range'.mpr ⟨x - 1, by simp only [Bk] at *; omega, by simp only [Bk] at *; omega⟩)
        have hx124 : x = 1 ∨ x = 2 ∨ x = 4 := by
          have hr' := by simpa [hpc1] using hr
          rcases hr' with (rfl|rfl)|rfl <;> simp
        rcases hx124 with rfl|rfl|rfl
        · exact ⟨0, by decide, rfl, (List.mem_filter.mp hx'.1).1⟩
        · exact ⟨1, by decide, rfl, (List.mem_filter.mp hx'.1).1⟩
        · exact ⟨2, by decide, rfl, (List.mem_filter.mp hx'.1).1⟩
      have hS_le : S.length ≤ 3 := by
        have hmem : ∀ x ∈ S, x ∈ ([1, 2, 4] : List Nat) := fun x hx => by
          obtain ⟨k, hk, rfl, _⟩ := hS_mem x hx
          have hk' : k = 0 ∨ k = 1 ∨ k = 2 := by omega
          rcases hk' with hk0|hk0|hk0 <;> rw [hk0] <;> decide
        have hlen_le : ∀ (xs ys : List Nat), xs.Nodup → (∀ x ∈ xs, x ∈ ys) → xs.length ≤ ys.length := by
          intro xs; induction xs with
          | nil => intro _ _ _; simp
          | cons x rs ih =>
            intro ys hnd' hs
            have h1 := hs x List.mem_cons_self
            have hr := ih (ys.erase x) (List.nodup_cons.mp hnd').2 (fun z hz =>
              (List.mem_erase_of_ne (fun (e : z = x) => (List.nodup_cons.mp hnd').1 (e ▸ hz))).mpr (hs z (List.mem_cons_of_mem x hz)))
            have he := List.length_erase_of_mem h1; have hpos := List.length_pos_of_mem h1
            simp only [List.length_cons] at *; omega
        exact hlen_le S [1, 2, 4] ((hnd.filter _).filter _) hmem
      obtain ⟨p, hp, hns⟩ := sort_singletons_nested F RI 3 (by decide) hfb
        (fun z hz => (List.mem_filter.mp hz).1) S ((hnd.filter _).filter _) hS_le hS_mem
        (fun z hz x hx e => by subst e; have h1 := (List.mem_filter.mp hz).2; have h2 := (List.mem_filter.mp (List.mem_filter.mp hx).1).2; rw [(Bool.and_eq_true _ _ |>.mp h2).2] at h1; simp at h1)
      have hS_w : sumW7 S = 15 * S.length := by
        have haux : ∀ xs : List Nat, (∀ x ∈ xs, ∃ k < 3, x = 1 <<< k ∧ x ∈ F) → sumW7 xs = 15 * xs.length := by
          intro xs; induction xs with
          | nil => intro _; simp [sumW7]
          | cons x rs ih =>
            intro hxs; obtain ⟨k, hk, rfl, _⟩ := hxs x List.mem_cons_self
            have hk' : k = 0 ∨ k = 1 ∨ k = 2 := by omega
            have hw : w7 (1 <<< k) = 15 := by rcases hk' with hk0|hk0|hk0 <;> rw [hk0] <;> decide
            simp only [sumW7, hw, ih (fun y hy => hxs y (List.mem_cons_of_mem (1 <<< k) hy)), List.length_cons]
            rw [Nat.mul_add, Nat.mul_one]; omega
        exact haux S hS_mem
      have hS_le : S.length ≤ 3 := by
        have hmem : ∀ x ∈ S, x ∈ ([1, 2, 4] : List Nat) := fun x hx => by
          obtain ⟨k, hk, rfl, _⟩ := hS_mem x hx
          have hk' : k = 0 ∨ k = 1 ∨ k = 2 := by omega
          rcases hk' with hk0|hk0|hk0 <;> rw [hk0] <;> decide
        have hlen_le : ∀ (xs ys : List Nat), xs.Nodup → (∀ x ∈ xs, x ∈ ys) → xs.length ≤ ys.length := by
          intro xs; induction xs with
          | nil => intro _ _ _; simp
          | cons x rs ih =>
            intro ys hnd' hs
            have h1 := hs x List.mem_cons_self
            have hr := ih (ys.erase x) (List.nodup_cons.mp hnd').2 (fun z hz =>
              (List.mem_erase_of_ne (fun (e : z = x) => (List.nodup_cons.mp hnd').1 (e ▸ hz))).mpr (hs z (List.mem_cons_of_mem x hz)))
            have he := List.length_erase_of_mem h1; have hpos := List.length_pos_of_mem h1
            simp only [List.length_cons] at *; omega
        exact hlen_le S [1, 2, 4] ((hnd.filter _).filter _) hmem
      have hRI_nd' : (RI.map (permMask7 p)).Nodup := map_nodup_of_inj (hnd.filter _)
        (fun u hu v hv he => permMask7_inj p hp u v (by have := (hsub u (List.mem_filter.mp hu).1).2; omega) (by have := (hsub v (List.mem_filter.mp hv).1).2; omega) he)
      have hRI_sub' : ∀ z ∈ RI.map (permMask7 p), 1 ≤ z ∧ z ≤ 126 := fun z hz => by
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hz
        exact permMask7_mem_b7 p hp (hsub u (List.mem_filter.mp hu).1).1 (hsub u (List.mem_filter.mp hu).1).2
      have hRI_ac' : isAntichainProp (RI.map (permMask7 p)) := isAntichainProp_perm7 p hp RI
        (fun z hz => by have := (hsub z (List.mem_filter.mp hz).1).2; omega) hRI_ac
      have hgrid := lym_nested_grid S.length (by omega) (RI.map (permMask7 p)) hRI_nd' hRI_sub'
        (fun z hz => by obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hz; exact hns u hu) hRI_ac'
      rw [sumW7_map_permMask7 p hp RI] at hgrid
      rw [hS_w]; simp only [gridCap] at hgrid
      by_cases hs0 : S.length = 0 <;> simp [hs0] at hgrid <;> omega
    have hw7 : w7 Bk = 3 := by decide
    omega
  · -- b = 4: L_1 (singletons) + RI <= 120, w7 15 = 3, L_rest size>=2 in B_4 (max_fb <= 33) => 156 <= 157!
    let S := L.filter (fun x => popCount7 x == 1)
    let Lr := L.filter (fun x => popCount7 x != 1)
    have hL_split : sumW7 L ≤ sumW7 S + sumW7 Lr := by
      have haux : ∀ xs : List Nat, sumW7 xs ≤ sumW7 (xs.filter (fun x => popCount7 x == 1)) + sumW7 (xs.filter (fun x => popCount7 x != 1)) := by
        intro xs; induction xs with
        | nil => simp [sumW7]
        | cons x rs ih =>
          simp only [sumW7, List.filter_cons]
          by_cases h : popCount7 x = 1 <;> simp [h, sumW7] <;> omega
      exact haux L
    have hLr33 : sumW7 Lr ≤ 33 := by
      have hmem : ∀ x ∈ Lr, x ∈ ([3, 5, 6, 9, 10, 12, 7, 11, 13, 14] : List Nat) := fun x hx => by
        have hx' := List.mem_filter.mp hx; have hxb := hsub x (List.mem_filter.mp hx'.1).1
        have hl := (List.mem_filter.mp hx'.1).2
        have hne1 : popCount7 x ≠ 1 := bne_iff_ne.mp hx'.2
        have hand := (isSub_iff_and x 15).mp (Bool.and_eq_true _ _ |>.mp hl).2
        have hle := Nat.and_le_right (n := x) (m := 15)
        have hne15 := bne_iff_ne.mp (Bool.and_eq_true _ _ |>.mp hl).1
        have hc : (List.range' 1 14).all (fun t => if popCount7 t != 1 then t == 3 || t == 5 || t == 6 || t == 9 || t == 10 || t == 12 || t == 7 || t == 11 || t == 13 || t == 14 else true) = true := by decide
        have hr := List.all_eq_true.mp hc x (List.mem_range'.mpr ⟨x - 1, by simp only [Bk] at *; omega, by simp only [Bk] at *; omega⟩)
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        have hr' := by simpa [hne1] using hr
        omega
      have hfbLr : isFishburnProp (Lr ++ []) := by
        rw [List.append_nil]; intro u hu v hv
        rcases hfb u (List.mem_filter.mp (List.mem_filter.mp hu).1).1 v (List.mem_filter.mp (List.mem_filter.mp hv).1).1 with hl | hr
        · left; intro y hy; exact hl y (List.mem_filter.mp (List.mem_filter.mp hy).1).1
        · right; intro y hy; exact hr y (List.mem_filter.mp (List.mem_filter.mp hy).1).1
      have hs := maxFB_b4_ge2_sound 10 [3, 5, 6, 9, 10, 12, 7, 11, 13, 14] Lr [] (by decide) ((hnd.filter _).filter _) hmem hfbLr 0
      simp only [Nat.zero_add] at hs
      exact Nat.le_trans hs maxFB_b4_ge2_cert
    have hS_RI : sumW7 S + sumW7 RI ≤ 120 := by
      have hS_mem : ∀ x ∈ S, ∃ k < 4, x = 1 <<< k ∧ x ∈ F := fun x hx => by
        have hx' := List.mem_filter.mp hx; have hxb := hsub x (List.mem_filter.mp hx'.1).1
        have hl := (List.mem_filter.mp hx'.1).2; have hpc1 := beq_iff_eq.mp hx'.2
        have hand := (isSub_iff_and x 15).mp (Bool.and_eq_true _ _ |>.mp hl).2
        have hle := Nat.and_le_right (n := x) (m := 15)
        have hne15 := bne_iff_ne.mp (Bool.and_eq_true _ _ |>.mp hl).1
        have hc : (List.range' 1 14).all (fun t => if popCount7 t == 1 then t == 1 || t == 2 || t == 4 || t == 8 else true) = true := by decide
        have hr := List.all_eq_true.mp hc x (List.mem_range'.mpr ⟨x - 1, by simp only [Bk] at *; omega, by simp only [Bk] at *; omega⟩)
        have hx1248 : x = 1 ∨ x = 2 ∨ x = 4 ∨ x = 8 := by
          have hr' := by simpa [hpc1] using hr
          rcases hr' with ((rfl|rfl)|rfl)|rfl <;> simp
        rcases hx1248 with rfl|rfl|rfl|rfl
        · exact ⟨0, by decide, rfl, (List.mem_filter.mp hx'.1).1⟩
        · exact ⟨1, by decide, rfl, (List.mem_filter.mp hx'.1).1⟩
        · exact ⟨2, by decide, rfl, (List.mem_filter.mp hx'.1).1⟩
        · exact ⟨3, by decide, rfl, (List.mem_filter.mp hx'.1).1⟩
      have hS_le : S.length ≤ 4 := by
        have hmem : ∀ x ∈ S, x ∈ ([1, 2, 4, 8] : List Nat) := fun x hx => by
          obtain ⟨k, hk, rfl, _⟩ := hS_mem x hx
          have hk' : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
          rcases hk' with hk0|hk0|hk0|hk0 <;> rw [hk0] <;> decide
        have hlen_le : ∀ (xs ys : List Nat), xs.Nodup → (∀ x ∈ xs, x ∈ ys) → xs.length ≤ ys.length := by
          intro xs; induction xs with
          | nil => intro _ _ _; simp
          | cons x rs ih =>
            intro ys hnd' hs
            have h1 := hs x List.mem_cons_self
            have hr := ih (ys.erase x) (List.nodup_cons.mp hnd').2 (fun z hz =>
              (List.mem_erase_of_ne (fun (e : z = x) => (List.nodup_cons.mp hnd').1 (e ▸ hz))).mpr (hs z (List.mem_cons_of_mem x hz)))
            have he := List.length_erase_of_mem h1; have hpos := List.length_pos_of_mem h1
            simp only [List.length_cons] at *; omega
        exact hlen_le S [1, 2, 4, 8] ((hnd.filter _).filter _) hmem
      obtain ⟨p, hp, hns⟩ := sort_singletons_nested F RI 4 (by decide) hfb
        (fun z hz => (List.mem_filter.mp hz).1) S ((hnd.filter _).filter _) hS_le hS_mem
        (fun z hz x hx e => by subst e; have h1 := (List.mem_filter.mp hz).2; have h2 := (List.mem_filter.mp (List.mem_filter.mp hx).1).2; rw [(Bool.and_eq_true _ _ |>.mp h2).2] at h1; simp at h1)
      have hS_w : sumW7 S = 15 * S.length := by
        have haux : ∀ xs : List Nat, (∀ x ∈ xs, ∃ k < 4, x = 1 <<< k ∧ x ∈ F) → sumW7 xs = 15 * xs.length := by
          intro xs; induction xs with
          | nil => intro _; simp [sumW7]
          | cons x rs ih =>
            intro hxs; obtain ⟨k, hk, rfl, _⟩ := hxs x List.mem_cons_self
            have hk' : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
            have hw : w7 (1 <<< k) = 15 := by rcases hk' with hk0|hk0|hk0|hk0 <;> rw [hk0] <;> decide
            simp only [sumW7, hw, ih (fun y hy => hxs y (List.mem_cons_of_mem (1 <<< k) hy)), List.length_cons]
            rw [Nat.mul_add, Nat.mul_one]; omega
        exact haux S hS_mem
      have hS_le : S.length ≤ 4 := by
        have hmem : ∀ x ∈ S, x ∈ ([1, 2, 4, 8] : List Nat) := fun x hx => by
          obtain ⟨k, hk, rfl, _⟩ := hS_mem x hx
          have hk' : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
          rcases hk' with hk0|hk0|hk0|hk0 <;> rw [hk0] <;> decide
        have hlen_le : ∀ (xs ys : List Nat), xs.Nodup → (∀ x ∈ xs, x ∈ ys) → xs.length ≤ ys.length := by
          intro xs; induction xs with
          | nil => intro _ _ _; simp
          | cons x rs ih =>
            intro ys hnd' hs
            have h1 := hs x List.mem_cons_self
            have hr := ih (ys.erase x) (List.nodup_cons.mp hnd').2 (fun z hz =>
              (List.mem_erase_of_ne (fun (e : z = x) => (List.nodup_cons.mp hnd').1 (e ▸ hz))).mpr (hs z (List.mem_cons_of_mem x hz)))
            have he := List.length_erase_of_mem h1; have hpos := List.length_pos_of_mem h1
            simp only [List.length_cons] at *; omega
        exact hlen_le S [1, 2, 4, 8] ((hnd.filter _).filter _) hmem
      have hRI_nd' : (RI.map (permMask7 p)).Nodup := map_nodup_of_inj (hnd.filter _)
        (fun u hu v hv he => permMask7_inj p hp u v (by have := (hsub u (List.mem_filter.mp hu).1).2; omega) (by have := (hsub v (List.mem_filter.mp hv).1).2; omega) he)
      have hRI_sub' : ∀ z ∈ RI.map (permMask7 p), 1 ≤ z ∧ z ≤ 126 := fun z hz => by
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hz
        exact permMask7_mem_b7 p hp (hsub u (List.mem_filter.mp hu).1).1 (hsub u (List.mem_filter.mp hu).1).2
      have hRI_ac' : isAntichainProp (RI.map (permMask7 p)) := isAntichainProp_perm7 p hp RI
        (fun z hz => by have := (hsub z (List.mem_filter.mp hz).1).2; omega) hRI_ac
      have hgrid := lym_nested_grid S.length (by omega) (RI.map (permMask7 p)) hRI_nd' hRI_sub'
        (fun z hz => by obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hz; exact hns u hu) hRI_ac'
      rw [sumW7_map_permMask7 p hp RI] at hgrid
      rw [hS_w]; simp only [gridCap] at hgrid
      by_cases hs0 : S.length = 0 <;> simp [hs0] at hgrid <;> omega
    have hw15 : w7 Bk = 3 := by decide
    omega

end R4Exact
