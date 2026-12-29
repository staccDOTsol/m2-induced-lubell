/-
Hilton1977.lean - Standalone Lean 4 (v4.37.1, zero Mathlib, zero sorry,
zero native_decide) proof of Hilton's (1977) cross-intersecting inequality:

  For all r >= 1, n >= 2 * r, and nonempty cross-intersecting families
  A, B subseteq ([n] choose r):
    |A| + |B| <= C(n, r) - C(n - r, r) + 1.

Proof: simultaneous (i, j)-shifting (strong induction on coordinate-sum
potential) followed by induction on (n, r) splitting on the last element n - 1
(zero Kruskal-Katona needed!).

Strictly standard axioms only: propext, Classical.choice, Quot.sound.
-/

namespace Hilton1977

/-! ### Section 0: Core Binomial and Bitmask Helpers -/

def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

theorem choose_zero_right (n : Nat) : choose n 0 = 1 := by cases n <;> rfl

theorem choose_eq_zero_of_lt {n k : Nat} (h : n < k) : choose n k = 0 := by
  induction n generalizing k with
  | zero => cases k with | zero => omega | succ _ => rfl
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k => simp only [choose]; rw [ih (by omega), ih (by omega)]

theorem choose_self (n : Nat) : choose n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [choose, ih, choose_eq_zero_of_lt (Nat.lt_succ_self n)]

theorem choose_one_right (n : Nat) : choose n 1 = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [choose, choose_zero_right, ih]; omega

theorem choose_pos {n k : Nat} (h : k ≤ n) : 0 < choose n k := by
  induction n generalizing k with
  | zero => have hk : k = 0 := by omega
            rw [hk]; decide
  | succ n ih =>
    cases k with
    | zero => rw [choose_zero_right]; decide
    | succ k => simp only [choose]; have := ih (by omega : k ≤ n); omega

def popCount : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, x => (x &&& 1) + popCount n (x >>> 1)

theorem popCount_eq_list_sum (n x : Nat) :
    popCount n x = ((List.range n).map (fun i => if x.testBit i then 1 else 0)).sum := by
  induction n generalizing x with
  | zero => simp [popCount]
  | succ n ih =>
    rw [popCount, ih (x >>> 1), List.range_succ_eq_map]
    simp only [List.map_cons, List.sum_cons, List.map_map]
    have h0 : x &&& 1 = if x.testBit 0 then 1 else 0 := by
      rw [Nat.testBit, Nat.shiftRight_zero, Nat.and_one_is_mod]
      have : x % 2 = 0 ∨ x % 2 = 1 := by omega
      cases this with | inl h => simp [h] | inr h => simp [h]
    rw [h0]; congr 1
    apply congrArg List.sum
    apply List.map_congr_left
    intro i _
    change (if (x >>> 1).testBit i then 1 else 0) = (if x.testBit (i + 1) then 1 else 0)
    rw [Nat.testBit_shiftRight, show 1 + i = i + 1 by omega]

theorem popCount_succ_split (n x : Nat) :
    popCount (n + 1) x = popCount n x + (if x.testBit n then 1 else 0) := by
  rw [popCount_eq_list_sum, popCount_eq_list_sum, List.range_succ, List.map_append, List.sum_append]
  simp

theorem testBit_eq_zero_of_lt {n x i : Nat} (hx : x < 1 <<< n) (hi : n ≤ i) :
    x.testBit i = false := by
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
  have h1 : x < 2 ^ n := by rwa [Nat.shiftLeft_eq, Nat.one_mul] at hx
  have h2 : 2 ^ n ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) hi
  have : x / 2 ^ i = 0 := Nat.div_eq_of_lt (Nat.lt_of_lt_of_le h1 h2)
  simp [this]

theorem lt_pow_two_of_testBit (n x : Nat) (h : ∀ j, n ≤ j → x.testBit j = false) :
    x < 2 ^ n := by
  induction n generalizing x with
  | zero =>
    have : x = 0 := Nat.eq_of_testBit_eq (fun j => by simp [h j (Nat.zero_le j)])
    rw [this]; decide
  | succ n ih =>
    have hdiv : x / 2 < 2 ^ n := ih (x / 2) (fun j hj => by
      have := h (j + 1) (by omega)
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.pow_succ, Nat.mul_comm, ← Nat.div_div_eq_div_mul] at this
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
      exact this)
    have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [Nat.pow_succ, Nat.mul_comm]
    omega

theorem eq_of_testBit_lt {n x y : Nat} (hx : x < 1 <<< n) (hy : y < 1 <<< n)
    (h : ∀ i, i < n → x.testBit i = y.testBit i) : x = y := by
  apply Nat.eq_of_testBit_eq; intro i
  by_cases hi : i < n
  · exact h i hi
  · rw [testBit_eq_zero_of_lt hx (by omega), testBit_eq_zero_of_lt hy (by omega)]

theorem testBit_one_shiftLeft (i j : Nat) : (1 <<< i).testBit j = (j == i) := by
  simp only [Nat.testBit_shiftLeft]
  by_cases hj : j = i
  · subst hj; simp
  · by_cases hji : i ≤ j
    · have h0 : (1 : Nat).testBit (j - i) = false := by
        rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
        have hge : 2 ≤ 2 ^ (j - i) := by
          have := Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ j - i by omega)
          simpa using this
        have : 1 / 2 ^ (j - i) = 0 := Nat.div_eq_of_lt (by omega)
        simp [this]
      simp [hji, h0, beq_false_of_ne hj]
    · simp [hji, beq_false_of_ne hj]

theorem list_nodup_length_le {α : Type} [BEq α] [LawfulBEq α] (L U : List α) (hL : L.Nodup) (hU : U.Nodup)
    (hsub : ∀ x ∈ L, x ∈ U) : L.length ≤ U.length := by
  induction L generalizing U with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    have hx := List.nodup_cons.mp hL
    have hxU : x ∈ U := hsub x List.mem_cons_self
    have hsub' : ∀ y ∈ xs, y ∈ U.erase x := fun y hy =>
      (List.mem_erase_of_ne (by intro h; subst h; exact hx.1 hy)).mpr
        (hsub y (List.mem_cons_of_mem x hy))
    have h1 := ih (U.erase x) hx.2 (hU.erase x) hsub'
    have h2 := List.length_erase_of_mem hxU
    have hpos : 0 < U.length := List.length_pos_of_mem hxU
    simp only [List.length_cons]; omega

theorem list_map_nodup {α β : Type} (l : List α) (f : α → β) (hnd : l.Nodup)
    (hinj : ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) : (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons a as ih =>
    have ha := List.nodup_cons.mp hnd
    simp only [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih ha.2 (fun x hx y hy he =>
      hinj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy) he)⟩
    intro hmem
    obtain ⟨b, hb, hbeq⟩ := List.mem_map.mp hmem
    exact ha.1 (hinj a List.mem_cons_self b (List.mem_cons_of_mem a hb) hbeq.symm ▸ hb)

theorem length_filter_add_not {α : Type} (l : List α) (p : α → Bool) :
    (l.filter p).length + (l.filter (fun x => !p x)).length = l.length := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.filter_cons, List.length_cons]
    cases p x <;> simp <;> omega

/-! ### Section 1: Layer Cardinality and Disjointness Bounds -/

def layer (n r : Nat) : List Nat :=
  (List.range (1 <<< n)).filter (fun x => popCount n x == r)

theorem layer_nodup (n r : Nat) : (layer n r).Nodup :=
  List.nodup_range.filter _

theorem layer_mem_iff (n r x : Nat) :
    x ∈ layer n r ↔ x < (1 <<< n) ∧ popCount n x = r := by
  simp only [layer, List.mem_filter, List.mem_range, beq_iff_eq]

theorem layer_length (n r : Nat) : (layer n r).length = choose n r := by
  induction n generalizing r with
  | zero =>
    cases r with
    | zero => decide
    | succ r =>
      have : layer 0 (r + 1) = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro x hx
        obtain ⟨hlt, hpop⟩ := (layer_mem_iff 0 (r + 1) x).mp hx
        simp [popCount] at hpop
      rw [this, List.length_nil]; rfl
  | succ n ih =>
    let L0 := (layer (n + 1) r).filter (fun x => !x.testBit n)
    let L1 := (layer (n + 1) r).filter (fun x => x.testBit n)
    have hpart : L0.length + L1.length = (layer (n + 1) r).length := by
      have := length_filter_add_not (layer (n + 1) r) (fun x => x.testBit n)
      change L1.length + L0.length = _ at this; omega
    have hL0_eq : L0.length = choose n r := by
      rw [← ih r]
      have h1 : ∀ x ∈ L0, x ∈ layer n r := fun x hx => by
        obtain ⟨hxl, hbit⟩ := List.mem_filter.mp hx
        obtain ⟨hlt, hpop⟩ := (layer_mem_iff (n + 1) r x).mp hxl
        have hbf : x.testBit n = false := by cases h : x.testBit n <;> simp [h] at hbit; rfl
        have hlt_n : x < 1 <<< n := by
          rw [Nat.shiftLeft_eq, Nat.one_mul]
          exact lt_pow_two_of_testBit n x (fun j hj => by
            by_cases hjn : j = n
            · subst hjn; exact hbf
            · exact testBit_eq_zero_of_lt hlt (by omega))
        have hpop_n : popCount n x = r := by
          rw [popCount_succ_split, hbf] at hpop; simpa using hpop
        exact (layer_mem_iff n r x).mpr ⟨hlt_n, hpop_n⟩
      have h2 : ∀ x ∈ layer n r, x ∈ L0 := fun x hx => by
        obtain ⟨hlt, hpop⟩ := (layer_mem_iff n r x).mp hx
        have hbf : x.testBit n = false := testBit_eq_zero_of_lt hlt (Nat.le_refl n)
        have hlt_s : x < 1 <<< (n + 1) := by
          rw [Nat.shiftLeft_eq, Nat.one_mul] at hlt ⊢
          have : 2 ^ n ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by decide) (by omega)
          omega
        have hpop_s : popCount (n + 1) x = r := by rw [popCount_succ_split, hbf]; simpa using hpop
        exact List.mem_filter.mpr ⟨(layer_mem_iff (n + 1) r x).mpr ⟨hlt_s, hpop_s⟩, by simp [hbf]⟩
      exact Nat.le_antisymm
        (list_nodup_length_le L0 (layer n r) ((layer_nodup (n + 1) r).filter _) (layer_nodup n r) h1)
        (list_nodup_length_le (layer n r) L0 (layer_nodup n r) ((layer_nodup (n + 1) r).filter _) h2)
    cases r with
    | zero =>
      have hL1_nil : L1 = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro x hx
        obtain ⟨hxl, hbt⟩ := List.mem_filter.mp hx
        have hpop := ((layer_mem_iff (n + 1) 0 x).mp hxl).2
        rw [popCount_succ_split, hbt] at hpop; simp only [ite_true] at hpop; omega
      rw [hL1_nil, List.length_nil] at hpart
      rw [choose_zero_right] at hL0_eq ⊢
      change (layer (n + 1) 0).length = 1
      omega
    | succ r =>
      have hL1_eq : L1.length = choose n r := by
        rw [← ih r]
        let strip (x : Nat) := x ^^^ (1 <<< n)
        let add (y : Nat) := y ||| (1 <<< n)
        have hbit_strip : ∀ x j, x.testBit n = true →
            (strip x).testBit j = if j = n then false else x.testBit j := by
          intro x j hb; simp only [strip, Nat.testBit_xor, testBit_one_shiftLeft]
          by_cases h : j = n
          · subst h; simp [hb]
          · simp [h, beq_false_of_ne h]
        have hbit_add : ∀ y j, (add y).testBit j = if j = n then true else y.testBit j := by
          intro y j; simp only [add, Nat.testBit_or, testBit_one_shiftLeft]
          by_cases h : j = n
          · subst h; simp
          · simp [h, beq_false_of_ne h]
        have h1_nd : (L1.map strip).Nodup :=
          list_map_nodup L1 strip ((layer_nodup (n + 1) (r + 1)).filter _) (fun x hx y hy heq => by
            have hxl := (layer_mem_iff (n + 1) (r + 1) x).mp (List.mem_filter.mp hx).1
            have hyl := (layer_mem_iff (n + 1) (r + 1) y).mp (List.mem_filter.mp hy).1
            have hbx := (List.mem_filter.mp hx).2
            have hby := (List.mem_filter.mp hy).2
            apply eq_of_testBit_lt hxl.1 hyl.1; intro j _
            by_cases hjn : j = n
            · subst hjn; rw [hbx, hby]
            · have := congrArg (fun z => z.testBit j) heq
              rw [hbit_strip x j hbx, hbit_strip y j hby, ite_eq_right hjn, ite_eq_right hjn] at this
              exact this)
        have h2_nd : ((layer n r).map add).Nodup :=
          list_map_nodup (layer n r) add (layer_nodup n r) (fun x hx y hy heq => by
            have hxl := (layer_mem_iff n r x).mp hx
            have hyl := (layer_mem_iff n r y).mp hy
            apply eq_of_testBit_lt hxl.1 hyl.1; intro j hj
            have hjn : j ≠ n := by omega
            have := congrArg (fun z => z.testBit j) heq
            rw [hbit_add x j, hbit_add y j, ite_eq_right hjn, ite_eq_right hjn] at this
            exact this)
        have hle1 : (L1.map strip).length ≤ (layer n r).length :=
          list_nodup_length_le _ _ h1_nd (layer_nodup n r) (fun y hy => by
            obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
            have hxl := (layer_mem_iff (n + 1) (r + 1) x).mp (List.mem_filter.mp hx).1
            have hbx := (List.mem_filter.mp hx).2
            have hylt : strip x < 1 <<< n := by
              rw [Nat.shiftLeft_eq, Nat.one_mul]
              exact lt_pow_two_of_testBit n (strip x) (fun j hj => by
                rw [hbit_strip x j hbx]
                by_cases hjn : j = n
                · rw [ite_eq_left hjn]
                · rw [ite_eq_right hjn]; exact testBit_eq_zero_of_lt hxl.1 (by omega))
            have hpop_eq : popCount n (strip x) = popCount n x := by
              rw [popCount_eq_list_sum, popCount_eq_list_sum]
              apply congrArg List.sum; apply List.map_congr_left; intro j hj
              have hjn : j ≠ n := by have := List.mem_range.mp hj; omega
              rw [hbit_strip x j hbx, ite_eq_right hjn]
            have hpop_y : popCount n (strip x) = r := by
              have hp := hxl.2; rw [popCount_succ_split, hbx] at hp
              simp only [ite_true] at hp; omega
            exact (layer_mem_iff n r _).mpr ⟨hylt, hpop_y⟩)
        have hle2 : ((layer n r).map add).length ≤ L1.length :=
          list_nodup_length_le _ _ h2_nd ((layer_nodup (n + 1) (r + 1)).filter _) (fun x hx => by
            obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
            have hyl := (layer_mem_iff n r y).mp hy
            have hxlt : add y < 1 <<< (n + 1) := by
              rw [Nat.shiftLeft_eq, Nat.one_mul]
              exact lt_pow_two_of_testBit (n + 1) (add y) (fun j hj => by
                rw [hbit_add y j, ite_eq_right (by omega : j ≠ n)]
                exact testBit_eq_zero_of_lt hyl.1 (by omega))
            have hpop_eq : popCount n (add y) = popCount n y := by
              rw [popCount_eq_list_sum, popCount_eq_list_sum]
              apply congrArg List.sum; apply List.map_congr_left; intro j hj
              have hjn : j ≠ n := by have := List.mem_range.mp hj; omega
              rw [hbit_add y j, ite_eq_right hjn]
            have hbx : (add y).testBit n = true := by rw [hbit_add y n, ite_eq_left rfl]
            have hpop_x : popCount (n + 1) (add y) = r + 1 := by
              rw [popCount_succ_split, hpop_eq, hbx, hyl.2]; simp
            exact List.mem_filter.mpr ⟨(layer_mem_iff (n + 1) (r + 1) _).mpr ⟨hxlt, hpop_x⟩, hbx⟩)
        rw [List.length_map] at hle1 hle2; omega
      simp only [choose]; omega

theorem exact_disj_count (m s q a : Nat) (halt : a < 1 <<< m) (hapop : popCount m a = s) :
    ((layer m q).filter (fun w => (a &&& w == 0))).length = choose (m - s) q := by
  induction m generalizing s q a with
  | zero =>
    cases q with
    | zero =>
      have : (layer 0 0).filter (fun w => (a &&& w == 0)) = [0] := by
        simp [layer, popCount]
      rw [this, List.length_singleton, choose_zero_right]
    | succ q =>
      have : layer 0 (q + 1) = [] := List.eq_nil_iff_forall_not_mem.mpr (fun x hx => by
        have := ((layer_mem_iff 0 (q + 1) x).mp hx).2; simp [popCount] at this)
      rw [this]; simp only [List.filter_nil, List.length_nil]
      exact (choose_eq_zero_of_lt (by omega : 0 - s < q + 1)).symm
  | succ m ihm =>
    have hsp := popCount_succ_split m a; rw [hapop] at hsp
    let a' := a &&& ((1 <<< m) - 1)
    have hba' : ∀ t, a'.testBit t = if t < m then a.testBit t else false := by
      intro t; simp only [a', Nat.testBit_and, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one]
      by_cases ht : t < m <;> simp [ht]
    have ha'lt : a' < 1 <<< m := by
      rw [Nat.shiftLeft_eq, Nat.one_mul]
      exact lt_pow_two_of_testBit m _ (fun t ht => by rw [hba', ite_eq_right (by omega)])
    have ha'pop : popCount m a' = popCount m a := by
      rw [popCount_eq_list_sum, popCount_eq_list_sum]
      apply congrArg List.sum; apply List.map_congr_left; intro t ht
      rw [hba', ite_eq_left (List.mem_range.mp ht)]
    let D := (layer (m + 1) q).filter (fun w => (a &&& w == 0))
    let D0 := D.filter (fun w => !w.testBit m)
    let D1 := D.filter (fun w => w.testBit m)
    have hdp : D0.length + D1.length = D.length := by
      have := length_filter_add_not D (fun w => w.testBit m)
      change D1.length + D0.length = _ at this; omega
    have hD0_eq : D0.length = choose (m - popCount m a) q := by
      rw [← ihm (popCount m a) q a' ha'lt ha'pop]
      have h1 : ∀ w ∈ D0, w ∈ (layer m q).filter (fun w => (a' &&& w == 0)) := fun w hw => by
        obtain ⟨hwD, hbf'⟩ := List.mem_filter.mp hw
        have hbf : w.testBit m = false := by cases h : w.testBit m; rfl; simp [h] at hbf'
        obtain ⟨hwL, hwd⟩ := List.mem_filter.mp hwD
        obtain ⟨hwlt, hwp⟩ := (layer_mem_iff (m + 1) q w).mp hwL
        have hwlt_m : w < 1 <<< m := by
          rw [Nat.shiftLeft_eq, Nat.one_mul]
          exact lt_pow_two_of_testBit m w (fun t ht => by
            by_cases htm : t = m
            · rw [htm]; exact hbf
            · exact testBit_eq_zero_of_lt hwlt (by omega))
        have hd' : (a' &&& w == 0) = true := by
          apply beq_iff_eq.mpr; apply Nat.eq_of_testBit_eq; intro t
          have ht0 := congrArg (fun z => z.testBit t) (beq_iff_eq.mp hwd)
          simp only [Nat.testBit_and, Nat.zero_testBit] at ht0 ⊢
          rw [hba']; by_cases ht : t < m
          · rw [ite_eq_left ht]; exact ht0
          · simp [ht]
        exact List.mem_filter.mpr ⟨(layer_mem_iff m q w).mpr ⟨hwlt_m, by rw [popCount_succ_split, hbf] at hwp; simpa using hwp⟩, hd'⟩
      have h2 : ∀ w ∈ (layer m q).filter (fun w => (a' &&& w == 0)), w ∈ D0 := fun w hw => by
        obtain ⟨hwL, hwd⟩ := List.mem_filter.mp hw
        obtain ⟨hwlt, hwp⟩ := (layer_mem_iff m q w).mp hwL
        have hbf : w.testBit m = false := testBit_eq_zero_of_lt hwlt (Nat.le_refl m)
        have hwlt_s : w < 1 <<< (m + 1) := by
          rw [Nat.shiftLeft_eq, Nat.one_mul] at hwlt ⊢
          have := Nat.pow_le_pow_right (by decide : 0 < 2) (show m ≤ m + 1 by omega); omega
        have hd' : (a &&& w == 0) = true := by
          apply beq_iff_eq.mpr; apply Nat.eq_of_testBit_eq; intro t
          have ht0 := congrArg (fun z => z.testBit t) (beq_iff_eq.mp hwd)
          simp only [Nat.testBit_and, Nat.zero_testBit] at ht0 ⊢
          by_cases ht : t < m
          · rw [hba', ite_eq_left ht] at ht0; exact ht0
          · rw [testBit_eq_zero_of_lt hwlt (by omega)]; simp
        exact List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨(layer_mem_iff (m + 1) q w).mpr
          ⟨hwlt_s, by rw [popCount_succ_split, hbf]; simpa using hwp⟩, hd'⟩, by simp [hbf]⟩
      exact Nat.le_antisymm
        (list_nodup_length_le _ _ (((layer_nodup (m + 1) q).filter _).filter _) ((layer_nodup m q).filter _) h1)
        (list_nodup_length_le _ _ ((layer_nodup m q).filter _) (((layer_nodup (m + 1) q).filter _).filter _) h2)
    cases ham : a.testBit m with
    | true =>
      have hD1_nil : D1 = [] := List.eq_nil_iff_forall_not_mem.mpr (fun w hw => by
        obtain ⟨hwD, hbt⟩ := List.mem_filter.mp hw
        have hd0 := congrArg (fun z => z.testBit m) (beq_iff_eq.mp (List.mem_filter.mp hwD).2)
        simp [Nat.testBit_and, ham, hbt] at hd0)
      rw [hD1_nil, List.length_nil, Nat.add_zero] at hdp
      rw [← hdp, hD0_eq]; congr 1; simp only [ham, ite_true] at hsp; omega
    | false =>
      cases q with
      | zero =>
        have hD1_nil : D1 = [] := List.eq_nil_iff_forall_not_mem.mpr (fun w hw => by
          obtain ⟨hwD, hbt⟩ := List.mem_filter.mp hw
          have hwp := ((layer_mem_iff (m + 1) 0 w).mp (List.mem_filter.mp hwD).1).2
          rw [popCount_succ_split, hbt] at hwp; simp only [ite_true] at hwp; omega)
        rw [hD1_nil, List.length_nil, Nat.add_zero] at hdp
        rw [← hdp, hD0_eq, choose_zero_right, choose_zero_right]
      | succ q =>
        have hD1_eq : D1.length = choose (m - popCount m a) q := by
          rw [← ihm (popCount m a) q a' ha'lt ha'pop]
          let st (w : Nat) := w &&& ((1 <<< m) - 1)
          let ad (w : Nat) := w ||| (1 <<< m)
          have hst_b : ∀ w t, (st w).testBit t = if t < m then w.testBit t else false := by
            intro w t; simp only [st, Nat.testBit_and, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one]
            by_cases ht : t < m <;> simp [ht]
          have had_b : ∀ w t, (ad w).testBit t = if t = m then true else w.testBit t := by
            intro w t; simp only [ad, Nat.testBit_or, testBit_one_shiftLeft]
            by_cases ht : t = m
            · rw [ht]; simp
            · simp [ht, beq_false_of_ne ht]
          have h1_nd : (D1.map st).Nodup := list_map_nodup D1 st (((layer_nodup (m + 1) (q + 1)).filter _).filter _) (fun x hx y hy heq => by
            apply eq_of_testBit_lt ((layer_mem_iff _ _ _).mp (List.mem_filter.mp (List.mem_filter.mp hx).1).1).1
                                   ((layer_mem_iff _ _ _).mp (List.mem_filter.mp (List.mem_filter.mp hy).1).1).1
            intro t ht
            by_cases htm : t = m
            · rw [htm, (List.mem_filter.mp hx).2, (List.mem_filter.mp hy).2]
            · have := congrArg (fun z => z.testBit t) heq
              rw [hst_b, hst_b, ite_eq_left (by omega : t < m), ite_eq_left (by omega : t < m)] at this
              exact this)
          have h2_nd : (((layer m q).filter (fun w => (a' &&& w == 0))).map ad).Nodup :=
            list_map_nodup _ ad ((layer_nodup m q).filter _) (fun x hx y hy heq => by
              apply eq_of_testBit_lt ((layer_mem_iff _ _ _).mp (List.mem_filter.mp hx).1).1
                                     ((layer_mem_iff _ _ _).mp (List.mem_filter.mp hy).1).1
              intro t ht
              have := congrArg (fun z => z.testBit t) heq
              rw [had_b, had_b, ite_eq_right (by omega : t ≠ m), ite_eq_right (by omega : t ≠ m)] at this
              exact this)
          have hle1 : (D1.map st).length ≤ ((layer m q).filter (fun w => (a' &&& w == 0))).length :=
            list_nodup_length_le _ _ h1_nd ((layer_nodup m q).filter _) (fun z hz => by
              obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hz
              obtain ⟨hwD, hbt⟩ := List.mem_filter.mp hw
              obtain ⟨hwL, hwd⟩ := List.mem_filter.mp hwD
              have hwp := ((layer_mem_iff (m + 1) (q + 1) w).mp hwL).2
              have hst_lt : st w < 1 <<< m := by
                rw [Nat.shiftLeft_eq, Nat.one_mul]
                exact lt_pow_two_of_testBit m _ (fun t ht => by rw [hst_b, ite_eq_right (by omega)])
              have hst_pop : popCount m (st w) = q := by
                have hpe : popCount m (st w) = popCount m w := by
                  rw [popCount_eq_list_sum, popCount_eq_list_sum]
                  apply congrArg List.sum; apply List.map_congr_left; intro t ht
                  rw [hst_b, ite_eq_left (List.mem_range.mp ht)]
                rw [hpe]; rw [popCount_succ_split, hbt] at hwp; simp only [ite_true] at hwp; omega
              have hd' : (a' &&& st w == 0) = true := by
                apply beq_iff_eq.mpr; apply Nat.eq_of_testBit_eq; intro t
                have ht0 := congrArg (fun z => z.testBit t) (beq_iff_eq.mp hwd)
                simp only [Nat.testBit_and, Nat.zero_testBit] at ht0 ⊢
                rw [hba', hst_b]
                by_cases ht : t < m
                · rw [ite_eq_left ht, ite_eq_left ht]; exact ht0
                · simp [ht]
              exact List.mem_filter.mpr ⟨(layer_mem_iff m q _).mpr ⟨hst_lt, hst_pop⟩, hd'⟩)
          have hle2 : (((layer m q).filter (fun w => (a' &&& w == 0))).map ad).length ≤ D1.length :=
            list_nodup_length_le _ _ h2_nd (((layer_nodup (m + 1) (q + 1)).filter _).filter _) (fun z hz => by
              obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hz
              obtain ⟨hwL, hwd⟩ := List.mem_filter.mp hw
              obtain ⟨hwlt, hwp⟩ := (layer_mem_iff m q w).mp hwL
              have had_lt : ad w < 1 <<< (m + 1) := by
                rw [Nat.shiftLeft_eq, Nat.one_mul]
                exact lt_pow_two_of_testBit (m + 1) _ (fun t ht => by
                  rw [had_b, ite_eq_right (by omega : t ≠ m)]; exact testBit_eq_zero_of_lt hwlt (by omega))
              have had_pop : popCount (m + 1) (ad w) = q + 1 := by
                have hpe : popCount m (ad w) = popCount m w := by
                  rw [popCount_eq_list_sum, popCount_eq_list_sum]
                  apply congrArg List.sum; apply List.map_congr_left; intro t ht
                  have htm : t ≠ m := by have := List.mem_range.mp ht; omega
                  rw [had_b, ite_eq_right htm]
                rw [popCount_succ_split, hpe, had_b, ite_eq_left rfl, hwp]; simp
              have hd' : (a &&& ad w == 0) = true := by
                apply beq_iff_eq.mpr; apply Nat.eq_of_testBit_eq; intro t
                have ht0 := congrArg (fun z => z.testBit t) (beq_iff_eq.mp hwd)
                simp only [Nat.testBit_and, Nat.zero_testBit] at ht0 ⊢
                rw [had_b]
                by_cases htm : t = m
                · rw [htm]; simp [ham]
                · rw [ite_eq_right htm]
                  by_cases ht : t < m
                  · rw [hba', ite_eq_left ht] at ht0; exact ht0
                  · rw [testBit_eq_zero_of_lt hwlt (by omega)]; simp
              exact List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨(layer_mem_iff (m + 1) (q + 1) _).mpr ⟨had_lt, had_pop⟩, hd'⟩,
                by rw [had_b, ite_eq_left rfl]⟩)
          rw [List.length_map] at hle1 hle2; omega
        have hpop_le : popCount m a ≤ m := by
          rw [popCount_eq_list_sum]
          have aux : ∀ (l : List Nat), (l.map (fun t => if a.testBit t then 1 else 0)).sum ≤ l.length := by
            intro l; induction l with
            | nil => simp
            | cons _ _ ih => simp only [List.map_cons, List.sum_cons, List.length_cons]; split <;> omega
          have := aux (List.range m); rwa [List.length_range] at this
        have hs_eq : m + 1 - s = (m - popCount m a) + 1 := by
          simp only [ham, Bool.false_eq_true, ite_false, Nat.add_zero] at hsp; omega
        rw [hs_eq, ← hdp, hD0_eq, hD1_eq]; simp only [choose]; omega

/-! ### Section 2: Simultaneous (i, j)-Shifting -/

def shiftSet (i j x : Nat) : Nat :=
  if x.testBit j && !x.testBit i then (x ^^^ (1 <<< j)) ||| (1 <<< i) else x

def shiftFam (i j : Nat) (F : List Nat) : List Nat :=
  F.map (fun x => let sx := shiftSet i j x; if F.contains sx then x else sx)

theorem testBit_shiftSet_active {i j x : Nat} (hij : i < j) (hj : x.testBit j = true) (hi : x.testBit i = false) (t : Nat) :
    (shiftSet i j x).testBit t = if t = i then true else if t = j then false else x.testBit t := by
  have hne : i ≠ j := by omega
  simp only [shiftSet, hj, hi, Bool.not_false, Bool.and_true, ite_true,
    Nat.testBit_or, Nat.testBit_xor, testBit_one_shiftLeft]
  by_cases hti : t = i
  · subst hti; simp
  · by_cases htj : t = j
    · subst htj; simp [hti, hj, beq_false_of_ne hne.symm]
    · simp [hti, htj, beq_false_of_ne hti, beq_false_of_ne htj]

theorem shiftSet_lt {n i j x : Nat} (hi : i < n) (hij : i < j) (hx : x < 1 <<< n) :
    shiftSet i j x < 1 <<< n := by
  by_cases hact : x.testBit j && !x.testBit i
  · have hbj : x.testBit j = true := (Bool.and_eq_true _ _).mp hact |>.1
    have hbi : x.testBit i = false := by
      have := (Bool.and_eq_true _ _).mp hact |>.2; cases h : x.testBit i <;> simp [h] at this; rfl
    rw [Nat.shiftLeft_eq, Nat.one_mul]
    exact lt_pow_two_of_testBit n _ (fun t ht => by
      rw [testBit_shiftSet_active hij hbj hbi t]
      rw [ite_eq_right (by omega : t ≠ i)]
      by_cases htj : t = j
      · rw [ite_eq_left htj]
      · rw [ite_eq_right htj]; exact testBit_eq_zero_of_lt hx ht)
  · simp [shiftSet, hact]; exact hx

theorem shiftSet_popCount {n i j x : Nat} (hi : i < n) (hj : j < n) (hij : i < j) :
    popCount n (shiftSet i j x) = popCount n x := by
  by_cases hact : x.testBit j && !x.testBit i
  · have hbj : x.testBit j = true := (Bool.and_eq_true _ _).mp hact |>.1
    have hbi : x.testBit i = false := by
      have := (Bool.and_eq_true _ _).mp hact |>.2; cases h : x.testBit i <;> simp [h] at this; rfl
    rw [popCount_eq_list_sum, popCount_eq_list_sum]
    have aux : ∀ (l : List Nat), l.Nodup →
        (l.map (fun t => if (shiftSet i j x).testBit t then 1 else 0)).sum + (if j ∈ l then 1 else 0) =
        (l.map (fun t => if x.testBit t then 1 else 0)).sum + (if i ∈ l then 1 else 0) := by
      intro l hnd; induction l with
      | nil => simp
      | cons a as ih =>
        have ha := List.nodup_cons.mp hnd
        have ih' := ih ha.2
        simp only [List.map_cons, List.sum_cons, testBit_shiftSet_active hij hbj hbi a]
        by_cases hai : a = i
        · subst hai
          have hne_ji : j ≠ a := by omega
          simp only [ite_true, hbi, Bool.false_eq_true, ite_false, List.mem_cons, true_or,
            hne_ji, false_or, ha.1] at ih' ⊢
          omega
        · by_cases haj : a = j
          · subst haj
            have hne_ij : i ≠ a := by omega
            simp only [ite_eq_right hai, ite_true, hbj, Bool.false_eq_true, ite_false,
              List.mem_cons, true_or, hne_ij, false_or, ha.1] at ih' ⊢
            omega
          · simp only [ite_eq_right hai, ite_eq_right haj, List.mem_cons,
              show j ≠ a by omega, show i ≠ a by omega, false_or] at ih' ⊢
            omega
    have := aux (List.range n) List.nodup_range
    rw [ite_eq_left (List.mem_range.mpr hj), ite_eq_left (List.mem_range.mpr hi)] at this
    omega
  · simp [shiftSet, hact]

theorem shiftSet_involutive {i j x : Nat} (hij : i < j) (hact : x.testBit j = true ∧ x.testBit i = false) :
    shiftSet j i (shiftSet i j x) = x := by
  have h1 : (shiftSet i j x).testBit i = true := by rw [testBit_shiftSet_active hij hact.1 hact.2 i, ite_eq_left rfl]
  have h2 : (shiftSet i j x).testBit j = false := by
    rw [testBit_shiftSet_active hij hact.1 hact.2 j, ite_eq_right (by omega : j ≠ i), ite_eq_left rfl]
  have hne : i ≠ j := by omega
  have hact2 : ((shiftSet i j x).testBit i && !(shiftSet i j x).testBit j) = true := by simp [h1, h2]
  apply Nat.eq_of_testBit_eq; intro t
  have hs2 : shiftSet j i (shiftSet i j x) = ((shiftSet i j x) ^^^ (1 <<< i)) ||| (1 <<< j) := by
    unfold shiftSet; exact ite_eq_left hact2
  rw [hs2, Nat.testBit_or, Nat.testBit_xor, testBit_one_shiftLeft, testBit_one_shiftLeft,
      testBit_shiftSet_active hij hact.1 hact.2 t]
  by_cases hti : t = i
  · subst hti; simp [hact.2, beq_false_of_ne hne]
  · by_cases htj : t = j
    · subst htj; simp [hact.1]
    · simp [hti, htj, beq_false_of_ne hti, beq_false_of_ne htj]

theorem shiftFam_nodup (i j : Nat) (hij : i < j) (F : List Nat) (hF : F.Nodup) :
    (shiftFam i j F).Nodup := by
  let g (x : Nat) := let sx := shiftSet i j x; if F.contains sx then x else sx
  exact list_map_nodup F g hF (fun x hx y hy heq => by
    by_cases hcx : F.contains (shiftSet i j x) = true <;>
    by_cases hcy : F.contains (shiftSet i j y) = true
    · simp only [g, hcx, hcy, ite_true] at heq; exact heq
    · exfalso; simp only [g, hcx, hcy, Bool.false_eq_true, ite_true, ite_false] at heq
      have hmem : shiftSet i j y ∈ F := by rw [← heq]; exact hx
      exact hcy (List.contains_iff_mem.mpr hmem)
    · exfalso; simp only [g, hcx, hcy, Bool.false_eq_true, ite_true, ite_false] at heq
      have hmem : shiftSet i j x ∈ F := by rw [heq]; exact hy
      exact hcx (List.contains_iff_mem.mpr hmem)
    · simp only [g, hcx, hcy, Bool.false_eq_true, ite_false] at heq
      have hax : x.testBit j = true ∧ x.testBit i = false := by
        cases h : x.testBit j && !x.testBit i
        · exfalso; have hs : shiftSet i j x = x := by simp [shiftSet, h]
          exact hcx (List.contains_iff_mem.mpr (by rw [hs]; exact hx))
        · have hm := (Bool.and_eq_true _ _).mp h
          exact ⟨hm.1, by cases hi : x.testBit i; rfl; simp [hi] at hm⟩
      have hay : y.testBit j = true ∧ y.testBit i = false := by
        cases h : y.testBit j && !y.testBit i
        · exfalso; have hs : shiftSet i j y = y := by simp [shiftSet, h]
          exact hcy (List.contains_iff_mem.mpr (by rw [hs]; exact hy))
        · have hm := (Bool.and_eq_true _ _).mp h
          exact ⟨hm.1, by cases hi : y.testBit i; rfl; simp [hi] at hm⟩
      calc x = shiftSet j i (shiftSet i j x) := (shiftSet_involutive hij hax).symm
        _ = shiftSet j i (shiftSet i j y) := by rw [heq]
        _ = y := shiftSet_involutive hij hay)

theorem shiftFam_preserves_crossInt (i j : Nat) (hij : i < j) (A B : List Nat)
    (hcross : ∀ a ∈ A, ∀ b ∈ B, (a &&& b == 0) = false) :
    ∀ a' ∈ shiftFam i j A, ∀ b' ∈ shiftFam i j B, (a' &&& b' == 0) = false := by
  intro a' ha' b' hb'
  obtain ⟨a, ha, ha_eq⟩ := List.mem_map.mp ha'
  obtain ⟨b, hb, hb_eq⟩ := List.mem_map.mp hb'
  by_cases hca : A.contains (shiftSet i j a) = true <;>
  by_cases hcb : B.contains (shiftSet i j b) = true
  · simp only [hca, hcb, ite_true] at ha_eq hb_eq; rw [← ha_eq, ← hb_eq]; exact hcross a ha b hb
  · simp only [hca, hcb, Bool.false_eq_true, ite_true, ite_false] at ha_eq hb_eq
    rw [← ha_eq, ← hb_eq]
    have hact_b : b.testBit j = true ∧ b.testBit i = false := by
      cases h : b.testBit j && !b.testBit i
      · exfalso; have hs : shiftSet i j b = b := by simp [shiftSet, h]
        exact hcb (List.contains_iff_mem.mpr (by rw [hs]; exact hb))
      · have hm := (Bool.and_eq_true _ _).mp h
        exact ⟨hm.1, by cases hi : b.testBit i; rfl; simp [hi] at hm⟩
    cases hd : (a &&& shiftSet i j b == 0)
    · rfl
    · exfalso
      have hd0 := beq_iff_eq.mp hd
      by_cases haj : a.testBit j = true
      · by_cases hai : a.testBit i = true
        · have := congrArg (fun z => z.testBit i) hd0
          rw [Nat.testBit_and, hai, testBit_shiftSet_active hij hact_b.1 hact_b.2 i, ite_eq_left rfl] at this
          simp at this
        · have hai' : a.testBit i = false := Bool.eq_false_iff.mpr hai
          have hsa_mem : shiftSet i j a ∈ A := List.contains_iff_mem.mp hca
          have hdisj := hcross (shiftSet i j a) hsa_mem b hb
          have hz : (shiftSet i j a &&& b == 0) = true := by
            apply beq_iff_eq.mpr; apply Nat.eq_of_testBit_eq; intro t
            have ht0 := congrArg (fun z => z.testBit t) hd0
            simp only [Nat.testBit_and, Nat.zero_testBit] at ht0 ⊢
            rw [testBit_shiftSet_active hij haj hai' t]
            by_cases hti : t = i
            · subst hti; simp [hact_b.2]
            · by_cases htj : t = j
              · subst htj; simp [hti]
              · rw [ite_eq_right hti, ite_eq_right htj]
                rw [testBit_shiftSet_active hij hact_b.1 hact_b.2 t, ite_eq_right hti, ite_eq_right htj] at ht0
                exact ht0
          rw [hz] at hdisj; cases hdisj
      · have hdisj := hcross a ha b hb
        have hz : (a &&& b == 0) = true := by
          apply beq_iff_eq.mpr; apply Nat.eq_of_testBit_eq; intro t
          have ht0 := congrArg (fun z => z.testBit t) hd0
          simp only [Nat.testBit_and, Nat.zero_testBit] at ht0 ⊢
          by_cases hti : t = i
          · subst hti; simp [hact_b.2]
          · by_cases htj : t = j
            · subst htj; simp [Bool.eq_false_iff.mpr haj]
            · rw [testBit_shiftSet_active hij hact_b.1 hact_b.2 t, ite_eq_right hti, ite_eq_right htj] at ht0
              exact ht0
        rw [hz] at hdisj; cases hdisj
  · -- symmetric to previous case
    simp only [hca, hcb, Bool.false_eq_true, ite_true, ite_false] at ha_eq hb_eq
    rw [← ha_eq, ← hb_eq]
    have hact_a : a.testBit j = true ∧ a.testBit i = false := by
      cases h : a.testBit j && !a.testBit i
      · exfalso; have hs : shiftSet i j a = a := by simp [shiftSet, h]
        exact hca (List.contains_iff_mem.mpr (by rw [hs]; exact ha))
      · have hm := (Bool.and_eq_true _ _).mp h
        exact ⟨hm.1, by cases hi : a.testBit i; rfl; simp [hi] at hm⟩
    cases hd : (shiftSet i j a &&& b == 0)
    · rfl
    · exfalso
      have hd0 := beq_iff_eq.mp hd
      by_cases hbj : b.testBit j = true
      · by_cases hbi : b.testBit i = true
        · have := congrArg (fun z => z.testBit i) hd0
          rw [Nat.testBit_and, testBit_shiftSet_active hij hact_a.1 hact_a.2 i, ite_eq_left rfl, hbi] at this
          simp at this
        · have hbi' : b.testBit i = false := Bool.eq_false_iff.mpr hbi
          have hsb_mem : shiftSet i j b ∈ B := List.contains_iff_mem.mp hcb
          have hdisj := hcross a ha (shiftSet i j b) hsb_mem
          have hz : (a &&& shiftSet i j b == 0) = true := by
            apply beq_iff_eq.mpr; apply Nat.eq_of_testBit_eq; intro t
            have ht0 := congrArg (fun z => z.testBit t) hd0
            simp only [Nat.testBit_and, Nat.zero_testBit] at ht0 ⊢
            rw [testBit_shiftSet_active hij hbj hbi' t]
            by_cases hti : t = i
            · subst hti; simp [hact_a.2]
            · by_cases htj : t = j
              · subst htj; simp [hti]
              · rw [ite_eq_right hti, ite_eq_right htj]
                rw [testBit_shiftSet_active hij hact_a.1 hact_a.2 t, ite_eq_right hti, ite_eq_right htj] at ht0
                exact ht0
          rw [hz] at hdisj; cases hdisj
      · have hdisj := hcross a ha b hb
        have hz : (a &&& b == 0) = true := by
          apply beq_iff_eq.mpr; apply Nat.eq_of_testBit_eq; intro t
          have ht0 := congrArg (fun z => z.testBit t) hd0
          simp only [Nat.testBit_and, Nat.zero_testBit] at ht0 ⊢
          by_cases hti : t = i
          · subst hti; simp [hact_a.2]
          · by_cases htj : t = j
            · subst htj; simp [Bool.eq_false_iff.mpr hbj]
            · rw [testBit_shiftSet_active hij hact_a.1 hact_a.2 t, ite_eq_right hti, ite_eq_right htj] at ht0
              exact ht0
        rw [hz] at hdisj; cases hdisj
  · simp only [hca, hcb, Bool.false_eq_true, ite_false] at ha_eq hb_eq
    rw [← ha_eq, ← hb_eq]
    have hact_a : a.testBit j = true ∧ a.testBit i = false := by
      cases h : a.testBit j && !a.testBit i
      · exfalso; have hs : shiftSet i j a = a := by simp [shiftSet, h]
        exact hca (List.contains_iff_mem.mpr (by rw [hs]; exact ha))
      · have hm := (Bool.and_eq_true _ _).mp h
        exact ⟨hm.1, by cases hi : a.testBit i; rfl; simp [hi] at hm⟩
    have hact_b : b.testBit j = true ∧ b.testBit i = false := by
      cases h : b.testBit j && !b.testBit i
      · exfalso; have hs : shiftSet i j b = b := by simp [shiftSet, h]
        exact hcb (List.contains_iff_mem.mpr (by rw [hs]; exact hb))
      · have hm := (Bool.and_eq_true _ _).mp h
        exact ⟨hm.1, by cases hi : b.testBit i; rfl; simp [hi] at hm⟩
    cases hd : (shiftSet i j a &&& shiftSet i j b == 0)
    · rfl
    · exfalso
      have hd0 := congrArg (fun z => z.testBit i) (beq_iff_eq.mp hd)
      rw [Nat.testBit_and, testBit_shiftSet_active hij hact_a.1 hact_a.2 i,
          testBit_shiftSet_active hij hact_b.1 hact_b.2 i, ite_eq_left rfl] at hd0
      simp at hd0

def coordSum (n x : Nat) : Nat :=
  ((List.range n).map (fun t => if x.testBit t then t else 0)).sum

def famPot (n : Nat) (F : List Nat) : Nat :=
  (F.map (coordSum n)).sum

theorem coordSum_shiftSet_lt {n i j x : Nat} (hi : i < n) (hj : j < n) (hij : i < j)
    (hact : x.testBit j = true ∧ x.testBit i = false) :
    coordSum n (shiftSet i j x) + (j - i) = coordSum n x := by
  simp only [coordSum]
  have aux : ∀ (l : List Nat), l.Nodup →
      (l.map (fun t => if (shiftSet i j x).testBit t then t else 0)).sum + (if j ∈ l then j else 0) =
      (l.map (fun t => if x.testBit t then t else 0)).sum + (if i ∈ l then i else 0) := by
    intro l hnd; induction l with
    | nil => simp
    | cons a as ih =>
      have ha := List.nodup_cons.mp hnd
      have ih' := ih ha.2
      simp only [List.map_cons, List.sum_cons, testBit_shiftSet_active hij hact.1 hact.2 a]
      by_cases hai : a = i
      · subst hai
        simp only [ite_true, hact.2, Bool.false_eq_true, ite_false, List.mem_cons, true_or,
          show j ≠ a by omega, false_or, ha.1] at ih' ⊢
        omega
      · by_cases haj : a = j
        · subst haj
          simp only [ite_eq_right hai, ite_true, hact.1, Bool.false_eq_true, ite_false,
            List.mem_cons, true_or, show i ≠ a by omega, false_or, ha.1] at ih' ⊢
          omega
        · simp only [ite_eq_right hai, ite_eq_right haj, List.mem_cons,
            show j ≠ a by omega, show i ≠ a by omega, false_or] at ih' ⊢
          omega
  have := aux (List.range n) List.nodup_range
  rw [ite_eq_left (List.mem_range.mpr hj), ite_eq_left (List.mem_range.mpr hi)] at this
  omega

theorem famPot_shiftFam_le (n i j : Nat) (hi : i < n) (hj : j < n) (hij : i < j) (F : List Nat) :
    famPot n (shiftFam i j F) ≤ famPot n F ∧
    ((∃ x ∈ F, shiftSet i j x ∉ F) → famPot n (shiftFam i j F) < famPot n F) := by
  have aux2 : ∀ (G : List Nat), (∀ x ∈ G, x ∈ F) →
      (G.map (fun x => coordSum n (let sx := shiftSet i j x; if F.contains sx then x else sx))).sum ≤
      (G.map (coordSum n)).sum ∧
      ((∃ x ∈ G, shiftSet i j x ∉ F) →
       (G.map (fun x => coordSum n (let sx := shiftSet i j x; if F.contains sx then x else sx))).sum <
       (G.map (coordSum n)).sum) := by
    intro G hsub; induction G with
    | nil => exact ⟨Nat.le_refl 0, fun ⟨_, h, _⟩ => nomatch h⟩
    | cons a as ih =>
      have ih' := ih (fun x hx => hsub x (List.mem_cons_of_mem a hx))
      simp only [List.map_cons, List.sum_cons]
      by_cases hc : F.contains (shiftSet i j a) = true
      · simp only [hc, ite_true]
        refine ⟨Nat.add_le_add_left ih'.1 _, fun ⟨x, hx, hnot⟩ => ?_⟩
        cases hx with
        | head => exact absurd (List.contains_iff_mem.mp hc) hnot
        | tail _ ht => exact Nat.add_lt_add_left (ih'.2 ⟨x, ht, hnot⟩) _
      · have hact : a.testBit j = true ∧ a.testBit i = false := by
          cases h : a.testBit j && !a.testBit i
          · exfalso; have hs : shiftSet i j a = a := by simp [shiftSet, h]
            exact hc (List.contains_iff_mem.mpr (by rw [hs]; exact hsub a List.mem_cons_self))
          · have hm := (Bool.and_eq_true _ _).mp h
            exact ⟨hm.1, by cases hi' : a.testBit i; rfl; simp [hi'] at hm⟩
        have hlt := coordSum_shiftSet_lt hi hj hij hact
        have hstep : coordSum n (shiftSet i j a) < coordSum n a := by omega
        simp only [hc, Bool.false_eq_true, ite_false]
        exact ⟨Nat.add_le_add (Nat.le_of_lt hstep) ih'.1,
               fun _ => Nat.add_lt_add_of_lt_of_le hstep ih'.1⟩
  have := aux2 F (fun _ h => h)
  simp only [famPot, shiftFam, List.map_map]
  exact this

def isShifted (n : Nat) (F : List Nat) : Prop :=
  ∀ i j, i < j → j < n → ∀ x ∈ F, shiftSet i j x ∈ F

theorem exists_shifted_pair (n r : Nat) (A B : List Nat)
    (hA_nd : A.Nodup) (hB_nd : B.Nodup)
    (hA_ok : ∀ x ∈ A, x < (1 <<< n) ∧ popCount n x = r)
    (hB_ok : ∀ w ∈ B, w < (1 <<< n) ∧ popCount n w = r)
    (hA_ne : A ≠ []) (hB_ne : B ≠ [])
    (hcross : ∀ a ∈ A, ∀ b ∈ B, (a &&& b == 0) = false) :
    ∃ (A' B' : List Nat),
      A'.Nodup ∧ B'.Nodup ∧ A'.length = A.length ∧ B'.length = B.length ∧
      (∀ x ∈ A', x < (1 <<< n) ∧ popCount n x = r) ∧
      (∀ w ∈ B', w < (1 <<< n) ∧ popCount n w = r) ∧
      A' ≠ [] ∧ B' ≠ [] ∧
      (∀ a ∈ A', ∀ b ∈ B', (a &&& b == 0) = false) ∧
      isShifted n A' ∧ isShifted n B' := by
  have aux : ∀ (p : Nat) (A0 B0 : List Nat),
      famPot n A0 + famPot n B0 ≤ p →
      A0.Nodup → B0.Nodup →
      (∀ x ∈ A0, x < (1 <<< n) ∧ popCount n x = r) →
      (∀ w ∈ B0, w < (1 <<< n) ∧ popCount n w = r) →
      A0 ≠ [] → B0 ≠ [] →
      (∀ a ∈ A0, ∀ b ∈ B0, (a &&& b == 0) = false) →
      ∃ (A' B' : List Nat),
        A'.Nodup ∧ B'.Nodup ∧ A'.length = A0.length ∧ B'.length = B0.length ∧
        (∀ x ∈ A', x < (1 <<< n) ∧ popCount n x = r) ∧
        (∀ w ∈ B', w < (1 <<< n) ∧ popCount n w = r) ∧
        A' ≠ [] ∧ B' ≠ [] ∧
        (∀ a ∈ A', ∀ b ∈ B', (a &&& b == 0) = false) ∧
        isShifted n A' ∧ isShifted n B' := by
    intro p
    induction p with
    | zero =>
      intro A0 B0 hp hAnd hBnd hAok hBok hAne hBne hcr
      refine ⟨A0, B0, hAnd, hBnd, rfl, rfl, hAok, hBok, hAne, hBne, hcr, ?_, ?_⟩
      · intro i j hij hjn x hx
        by_cases hmem : shiftSet i j x ∈ A0
        · exact hmem
        · exfalso
          have hlt := (famPot_shiftFam_le n i j (by omega) hjn hij A0).2 ⟨x, hx, hmem⟩
          omega
      · intro i j hij hjn w hw
        by_cases hmem : shiftSet i j w ∈ B0
        · exact hmem
        · exfalso
          have hlt := (famPot_shiftFam_le n i j (by omega) hjn hij B0).2 ⟨w, hw, hmem⟩
          omega
    | succ p ih =>
      intro A0 B0 hp hAnd hBnd hAok hBok hAne hBne hcr
      by_cases hsh : isShifted n A0 ∧ isShifted n B0
      · exact ⟨A0, B0, hAnd, hBnd, rfl, rfl, hAok, hBok, hAne, hBne, hcr, hsh.1, hsh.2⟩
      · have hex : ∃ i j, i < j ∧ j < n ∧
            ((∃ x ∈ A0, shiftSet i j x ∉ A0) ∨ (∃ w ∈ B0, shiftSet i j w ∉ B0)) := by
          apply Classical.byContradiction; intro hno; apply hsh
          constructor
          · intro i j hij hjn x hx
            apply Classical.byContradiction; intro hn
            exact hno ⟨i, j, hij, hjn, Or.inl ⟨x, hx, hn⟩⟩
          · intro i j hij hjn w hw
            apply Classical.byContradiction; intro hn
            exact hno ⟨i, j, hij, hjn, Or.inr ⟨w, hw, hn⟩⟩
        obtain ⟨i, j, hij, hjn, hbad⟩ := hex
        let A1 := shiftFam i j A0
        let B1 := shiftFam i j B0
        have hpotA := famPot_shiftFam_le n i j (Nat.lt_trans hij hjn) hjn hij A0
        have hpotB := famPot_shiftFam_le n i j (Nat.lt_trans hij hjn) hjn hij B0
        have hdrop : famPot n A1 + famPot n B1 ≤ p := by
          cases hbad with
          | inl ha => have hlt : famPot n A1 < famPot n A0 := hpotA.2 ha; have hle : famPot n B1 ≤ famPot n B0 := hpotB.1; omega
          | inr hb => have hlt : famPot n B1 < famPot n B0 := hpotB.2 hb; have hle : famPot n A1 ≤ famPot n A0 := hpotA.1; omega
        have hA1_ok : ∀ x ∈ A1, x < (1 <<< n) ∧ popCount n x = r := fun y hy => by
          obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
          dsimp only
          split
          · exact hAok x hx
          · exact ⟨shiftSet_lt (Nat.lt_trans hij hjn) hij (hAok x hx).1, by rw [shiftSet_popCount (Nat.lt_trans hij hjn) hjn hij]; exact (hAok x hx).2⟩
        have hB1_ok : ∀ w ∈ B1, w < (1 <<< n) ∧ popCount n w = r := fun y hy => by
          obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hy
          dsimp only
          split
          · exact hBok w hw
          · exact ⟨shiftSet_lt (Nat.lt_trans hij hjn) hij (hBok w hw).1, by rw [shiftSet_popCount (Nat.lt_trans hij hjn) hjn hij]; exact (hBok w hw).2⟩
        have hA1_len : A1.length = A0.length := List.length_map _
        have hB1_len : B1.length = B0.length := List.length_map _
        have hA1_ne : A1 ≠ [] := fun h => hAne (by cases A0 with | nil => rfl | cons _ _ => simp [A1, shiftFam] at h)
        have hB1_ne : B1 ≠ [] := fun h => hBne (by cases B0 with | nil => rfl | cons _ _ => simp [B1, shiftFam] at h)
        obtain ⟨A', B', h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ :=
          ih A1 B1 hdrop (shiftFam_nodup i j hij A0 hAnd) (shiftFam_nodup i j hij B0 hBnd)
             hA1_ok hB1_ok hA1_ne hB1_ne (shiftFam_preserves_crossInt i j hij A0 B0 hcr)
        exact ⟨A', B', h1, h2, h3.trans hA1_len, h4.trans hB1_len, h5, h6, h7, h8, h9, h10, h11⟩
  exact aux (famPot n A + famPot n B) A B (Nat.le_refl _) hA_nd hB_nd hA_ok hB_ok hA_ne hB_ne hcross

/-! ### Section 3: Main Theorem: Hilton (1977) Cross-Intersecting Inequality -/

/-- Helper: if F is shifted, nonempty, inside ([n] choose r) with 1 <= r < n,
    then F contains at least one set NOT containing n - 1! -/
theorem shifted_has_non_last {n r : Nat} (_hr1 : 1 ≤ r) (hrn : r < n)
    (F : List Nat) (hF_ok : ∀ x ∈ F, x < (1 <<< n) ∧ popCount n x = r)
    (hF_ne : F ≠ []) (hF_sh : isShifted n F) :
    ∃ x ∈ F, x.testBit (n - 1) = false := by
  cases hF : F with
  | nil => exact absurd hF hF_ne
  | cons x0 xs =>
    have hx0 : x0 ∈ x0 :: xs := List.mem_cons_self
    cases hbn : x0.testBit (n - 1)
    · exact ⟨x0, hx0, hbn⟩
    · -- Since popCount n x0 = r < n, some i < n - 1 has x0.testBit i = false!
      have hex_i : ∃ i, i < n - 1 ∧ x0.testBit i = false := by
        apply Classical.byContradiction; intro hno
        have hall1 : ∀ i, i < n → x0.testBit i = true := fun i hi => by
          by_cases hlast : i = n - 1
          · subst hlast; exact hbn
          · cases hb : x0.testBit i
            · exact absurd ⟨i, by omega, hb⟩ hno
            · rfl
        have hpop_n : popCount n x0 = n := by
          rw [popCount_eq_list_sum]
          have aux : ∀ (l : List Nat), (∀ i ∈ l, x0.testBit i = true) →
              (l.map (fun i => if x0.testBit i then 1 else 0)).sum = l.length := by
            intro l hl; induction l with
            | nil => simp
            | cons a as ih =>
              simp only [List.map_cons, List.sum_cons, List.length_cons, hl a List.mem_cons_self,
                ite_true, ih (fun b hb => hl b (List.mem_cons_of_mem a hb))]; omega
          have := aux (List.range n) (fun i hi => hall1 i (List.mem_range.mp hi))
          rwa [List.length_range] at this
        have := (hF_ok x0 (by rw [hF]; exact hx0)).2; omega
      obtain ⟨i, hi, hbi⟩ := hex_i
      have hmem : shiftSet i (n - 1) x0 ∈ F := hF_sh i (n - 1) hi (by omega) x0 (by rw [hF]; exact hx0)
      refine ⟨shiftSet i (n - 1) x0, by rwa [← hF], ?_⟩
      rw [testBit_shiftSet_active hi hbn hbi (n - 1), ite_eq_right (by omega : n - 1 ≠ i), ite_eq_left rfl]

/-- Hilton (1977) Cross-Intersecting Theorem (completely self-contained, zero axioms!):
    For all r >= 1, n >= 2r, and nonempty cross-intersecting A, B subseteq ([n] choose r):
      |A| + |B| <= C(n, r) - C(n - r, r) + 1. -/
theorem hilton_cross_intersecting (n r : Nat) (hr : 1 ≤ r) (hn : 2 * r ≤ n)
    (A B : List Nat) (hA_nd : A.Nodup) (hB_nd : B.Nodup)
    (hA_ok : ∀ x ∈ A, x < (1 <<< n) ∧ popCount n x = r)
    (hB_ok : ∀ w ∈ B, w < (1 <<< n) ∧ popCount n w = r)
    (hA_ne : A ≠ []) (hB_ne : B ≠ [])
    (hcross : ∀ a ∈ A, ∀ b ∈ B, (a &&& b == 0) = false) :
    A.length + B.length ≤ choose n r - choose (n - r) r + 1 := by
  induction n generalizing r A B with
  | zero => omega
  | succ n ih =>
    -- Base case 1: r = 1
    by_cases hr1 : r = 1
    · subst hr1
      cases hB : B with
      | nil => exact absurd hB hB_ne
      | cons b0 bs =>
        have hb0 : b0 ∈ B := by rw [hB]; exact List.mem_cons_self
        have hb0_ok := hB_ok b0 hb0
        have eq_of_hit : ∀ x y, x < (1 <<< (n + 1)) → y < (1 <<< (n + 1)) →
            popCount (n + 1) x = 1 → popCount (n + 1) y = 1 →
            (x &&& y == 0) = false → x = y := by
          intro x y hx hy hpx hpy hhit
          have hex_t : ∃ t, t < n + 1 ∧ x.testBit t = true ∧ y.testBit t = true := by
            apply Classical.byContradiction; intro hno
            have hz : (x &&& y == 0) = true := by
              apply beq_iff_eq.mpr; apply Nat.eq_of_testBit_eq; intro t
              simp only [Nat.testBit_and, Nat.zero_testBit]
              by_cases ht : t < n + 1
              · cases h1 : x.testBit t <;> cases h2 : y.testBit t
                · rfl
                · rfl
                · rfl
                · exact absurd ⟨t, ht, h1, h2⟩ hno
              · rw [testBit_eq_zero_of_lt hx (by omega)]; rfl
            rw [hz] at hhit; cases hhit
          obtain ⟨t, ht, hxt, hyt⟩ := hex_t
          have uniq : ∀ z, z < (1 <<< (n + 1)) → popCount (n + 1) z = 1 → z.testBit t = true →
              ∀ s, s < n + 1 → z.testBit s = (s == t) := by
            intro z _ hpz hzt s hs
            by_cases hst : s = t
            · subst hst; simp [hzt]
            · simp only [beq_false_of_ne hst]
              cases hzs : z.testBit s
              · rfl
              · exfalso
                -- popCount >= 2 since both s and t are set!
                have hge2 : ∀ (l : List Nat), l.Nodup → s ∈ l → t ∈ l →
                    2 ≤ (l.map (fun q => if z.testBit q then 1 else 0)).sum := by
                  intro l hnd hs' ht'; induction l with
                  | nil => cases hs'
                  | cons c cs ihc =>
                    have hc := List.nodup_cons.mp hnd
                    simp only [List.map_cons, List.sum_cons]
                    have has1 : ∀ (m : List Nat) (q : Nat), q ∈ m → z.testBit q = true →
                        1 ≤ (m.map (fun u => if z.testBit u then 1 else 0)).sum := by
                      intro m q hq hzq; induction m with
                      | nil => cases hq
                      | cons d ds ihd =>
                        simp only [List.map_cons, List.sum_cons]
                        cases hq with
                        | head => simp [hzq]
                        | tail _ hdt => have := ihd hdt; omega
                    cases hs' with
                    | head =>
                      have htm : t ∈ cs := by cases ht' with | head => exact absurd rfl hst | tail _ h => exact h
                      have := has1 cs t htm hzt; simp [hzs]; omega
                    | tail _ hss =>
                      cases ht' with
                      | head =>
                        have := has1 cs s hss hzs; simp [hzt]; omega
                      | tail _ htt =>
                        have := ihc hc.2 hss htt; omega
                have h2 := hge2 (List.range (n + 1)) List.nodup_range (List.mem_range.mpr hs) (List.mem_range.mpr ht)
                rw [← popCount_eq_list_sum] at h2; omega
          apply eq_of_testBit_lt hx hy; intro s hs
          rw [uniq x hx hpx hxt s hs, uniq y hy hpy hyt s hs]
        have hA_sub : ∀ a ∈ A, a = b0 := fun a ha =>
          eq_of_hit a b0 (hA_ok a ha).1 hb0_ok.1 (hA_ok a ha).2 hb0_ok.2 (hcross a ha b0 hb0)
        cases hA : A with
        | nil => exact absurd hA hA_ne
        | cons a0 as =>
          have ha0 : a0 ∈ A := by rw [hA]; exact List.mem_cons_self
          have ha0_eq : a0 = b0 := hA_sub a0 ha0
          have hB_sub : ∀ b ∈ B, b = b0 := fun b hb =>
            (eq_of_hit a0 b (hA_ok a0 ha0).1 (hB_ok b hb).1 (hA_ok a0 ha0).2 (hB_ok b hb).2 (hcross a0 ha0 b hb)).symm.trans ha0_eq
          have hle1 : ∀ (F : List Nat), F.Nodup → (∀ z ∈ F, z = b0) → F.length ≤ 1 := fun F hnd hall => by
            cases hF : F with
            | nil => simp
            | cons u us =>
              cases us with
              | nil => simp
              | cons v vs =>
                exfalso; rw [hF] at hnd
                have hu := hall u (by rw [hF]; exact List.mem_cons_self)
                have hv := hall v (by rw [hF]; exact List.mem_cons_of_mem _ List.mem_cons_self)
                exact (List.nodup_cons.mp hnd).1 (hu.trans hv.symm ▸ List.mem_cons_self)
          have h1 := hle1 A hA_nd hA_sub
          have h2 := hle1 B hB_nd hB_sub
          rw [choose_one_right, show n + 1 - 1 = n by omega, choose_one_right, ← hA, ← hB]
          exact Nat.le_trans (Nat.add_le_add h1 h2) (show 1 + 1 ≤ n + 1 - n + 1 by omega)
    -- Base case 2: n + 1 = 2 * r (pairing with complement!)
    by_cases hmid : n + 1 = 2 * r
    · let comp (x : Nat) := ((1 <<< (n + 1)) - 1) ^^^ x
      have hcomp_bit : ∀ x t, t < n + 1 → (comp x).testBit t = !x.testBit t := by
        intro x t ht; simp only [comp, Nat.testBit_xor, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one]
        simp [ht]
      have hcomp_lt_ok : ∀ x, x < 1 <<< (n + 1) → comp x < 1 <<< (n + 1) := fun x hx => by
        rw [Nat.shiftLeft_eq, Nat.one_mul]
        exact lt_pow_two_of_testBit (n + 1) _ (fun t ht => by
          simp only [comp, Nat.testBit_xor, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one]
          simp [show ¬ (t < n + 1) by omega, testBit_eq_zero_of_lt hx ht])
      have hcomp_pop : ∀ x, x < 1 <<< (n + 1) → popCount (n + 1) (comp x) = (n + 1) - popCount (n + 1) x := by
        intro x _
        rw [popCount_eq_list_sum, popCount_eq_list_sum]
        have aux : ∀ (l : List Nat), (∀ t ∈ l, t < n + 1) →
            (l.map (fun t => if (comp x).testBit t then 1 else 0)).sum +
            (l.map (fun t => if x.testBit t then 1 else 0)).sum = l.length := by
          intro l hl; induction l with
          | nil => simp
          | cons a as iha =>
            have h1 := iha (fun t ht => hl t (List.mem_cons_of_mem a ht))
            simp only [List.map_cons, List.sum_cons, List.length_cons,
              hcomp_bit x a (hl a List.mem_cons_self)]
            cases x.testBit a <;> simp <;> omega
        have := aux (List.range (n + 1)) (fun t ht => List.mem_range.mp ht)
        rw [List.length_range] at this; omega
      let Bc := B.map comp
      have hBc_nd : Bc.Nodup := list_map_nodup B comp hB_nd (fun x hx y hy heq => by
        apply eq_of_testBit_lt (hB_ok x hx).1 (hB_ok y hy).1; intro t ht
        have := congrArg (fun z => z.testBit t) heq
        rw [hcomp_bit x t ht, hcomp_bit y t ht] at this
        cases hxt : x.testBit t <;> cases hyt : y.testBit t <;> simp_all)
      have hABc_nd : (A ++ Bc).Nodup := by
        rw [List.nodup_append]
        refine ⟨hA_nd, hBc_nd, ?_⟩
        intro a ha b hb heq; subst heq
        obtain ⟨w, hw, hweq⟩ := List.mem_map.mp hb
        have hdisj := hcross a ha w hw
        have hz : (a &&& w == 0) = true := by
          apply beq_iff_eq.mpr; apply Nat.eq_of_testBit_eq; intro t
          simp only [Nat.testBit_and, Nat.zero_testBit]
          by_cases ht : t < n + 1
          · have he := congrArg (fun z => z.testBit t) hweq
            rw [hcomp_bit w t ht] at he
            rw [← he]; cases w.testBit t <;> simp
          · rw [testBit_eq_zero_of_lt (hA_ok a ha).1 (by omega)]; rfl
        rw [hz] at hdisj; cases hdisj
      have hABc_sub : ∀ z ∈ A ++ Bc, z ∈ layer (n + 1) r := fun z hz => by
        cases List.mem_append.mp hz with
        | inl h => exact (layer_mem_iff (n + 1) r z).mpr (hA_ok z h)
        | inr h =>
          obtain ⟨w, hw, rfl⟩ := List.mem_map.mp h
          have hwok := hB_ok w hw
          exact (layer_mem_iff (n + 1) r _).mpr ⟨hcomp_lt_ok w hwok.1, by
            rw [hcomp_pop w hwok.1, hwok.2]; omega⟩
      have hle := list_nodup_length_le (A ++ Bc) (layer (n + 1) r) hABc_nd (layer_nodup (n + 1) r) hABc_sub
      rw [List.length_append, List.length_map, layer_length] at hle
      have hc_self : choose (n + 1 - r) r = 1 := by rw [show n + 1 - r = r by omega, choose_self]
      rw [hc_self]
      have hpos : 1 ≤ choose (n + 1) r := choose_pos (by omega)
      omega
    -- Inductive step: r >= 2 and n >= 2 * r!
    have hr2 : 2 ≤ r := by omega
    have hn_ge : 2 * r ≤ n := by omega
    obtain ⟨A', B', hA'_nd, hB'_nd, hA'_len, hB'_len, hA'_ok, hB'_ok, hA'_ne, hB'_ne, hcr', hA'_sh, hB'_sh⟩ :=
      exists_shifted_pair (n + 1) r A B hA_nd hB_nd hA_ok hB_ok hA_ne hB_ne hcross
    rw [← hA'_len, ← hB'_len]
    let A0 := A'.filter (fun x => !x.testBit n)
    let A1_raw := A'.filter (fun x => x.testBit n)
    let B0 := B'.filter (fun w => !w.testBit n)
    let B1_raw := B'.filter (fun w => w.testBit n)
    have hApart : A0.length + A1_raw.length = A'.length := by
      have := length_filter_add_not A' (fun x => x.testBit n)
      change A1_raw.length + A0.length = A'.length at this; omega
    have hBpart : B0.length + B1_raw.length = B'.length := by
      have := length_filter_add_not B' (fun w => w.testBit n)
      change B1_raw.length + B0.length = B'.length at this; omega
    let strip (x : Nat) := x &&& ((1 <<< n) - 1)
    let A1 := A1_raw.map strip
    let B1 := B1_raw.map strip
    have hstrip_bit : ∀ x t, (strip x).testBit t = if t < n then x.testBit t else false := by
      intro x t; simp only [strip, Nat.testBit_and, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one]
      by_cases ht : t < n <;> simp [ht]
    have hstrip_lt : ∀ x, strip x < 1 <<< n := fun x => by
      rw [Nat.shiftLeft_eq, Nat.one_mul]
      exact lt_pow_two_of_testBit n _ (fun t ht => by rw [hstrip_bit, ite_eq_right (by omega)])
    have hstrip_pop : ∀ x, popCount n (strip x) = popCount n x := fun x => by
      rw [popCount_eq_list_sum, popCount_eq_list_sum]
      apply congrArg List.sum; apply List.map_congr_left; intro t ht
      rw [hstrip_bit, ite_eq_left (List.mem_range.mp ht)]
    have hA0_ok : ∀ x ∈ A0, x < (1 <<< n) ∧ popCount n x = r := fun x hx => by
      have hx' := hA'_ok x (List.mem_filter.mp hx).1
      have hbf : x.testBit n = false := by
        have := (List.mem_filter.mp hx).2; cases h : x.testBit n <;> simp [h] at this; rfl
      refine ⟨by rw [Nat.shiftLeft_eq, Nat.one_mul]; exact lt_pow_two_of_testBit n x (fun t ht => by
        by_cases htn : t = n; · subst htn; exact hbf
        · exact testBit_eq_zero_of_lt hx'.1 (by omega)),
        by have hp := hx'.2; rw [popCount_succ_split, hbf] at hp; simpa using hp⟩
    have hB0_ok : ∀ w ∈ B0, w < (1 <<< n) ∧ popCount n w = r := fun w hw => by
      have hw' := hB'_ok w (List.mem_filter.mp hw).1
      have hbf : w.testBit n = false := by
        have := (List.mem_filter.mp hw).2; cases h : w.testBit n <;> simp [h] at this; rfl
      refine ⟨by rw [Nat.shiftLeft_eq, Nat.one_mul]; exact lt_pow_two_of_testBit n w (fun t ht => by
        by_cases htn : t = n; · subst htn; exact hbf
        · exact testBit_eq_zero_of_lt hw'.1 (by omega)),
        by have hp := hw'.2; rw [popCount_succ_split, hbf] at hp; simpa using hp⟩
    have hA1_nd : A1.Nodup := list_map_nodup A1_raw strip (hA'_nd.filter _) (fun x hx y hy heq => by
      apply eq_of_testBit_lt (hA'_ok x (List.mem_filter.mp hx).1).1 (hA'_ok y (List.mem_filter.mp hy).1).1
      intro t ht
      by_cases htn : t = n
      · subst htn; rw [(List.mem_filter.mp hx).2, (List.mem_filter.mp hy).2]
      · have := congrArg (fun z => z.testBit t) heq
        rw [hstrip_bit, hstrip_bit, ite_eq_left (by omega : t < n), ite_eq_left (by omega : t < n)] at this
        exact this)
    have hB1_nd : B1.Nodup := list_map_nodup B1_raw strip (hB'_nd.filter _) (fun x hx y hy heq => by
      apply eq_of_testBit_lt (hB'_ok x (List.mem_filter.mp hx).1).1 (hB'_ok y (List.mem_filter.mp hy).1).1
      intro t ht
      by_cases htn : t = n
      · subst htn; rw [(List.mem_filter.mp hx).2, (List.mem_filter.mp hy).2]
      · have := congrArg (fun z => z.testBit t) heq
        rw [hstrip_bit, hstrip_bit, ite_eq_left (by omega : t < n), ite_eq_left (by omega : t < n)] at this
        exact this)
    have hA1_ok : ∀ x ∈ A1, x < (1 <<< n) ∧ popCount n x = r - 1 := fun y hy => by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
      have hp := (hA'_ok x (List.mem_filter.mp hx).1).2
      rw [popCount_succ_split, (List.mem_filter.mp hx).2] at hp
      simp only [ite_true] at hp
      exact ⟨hstrip_lt x, by rw [hstrip_pop]; omega⟩
    have hB1_ok : ∀ w ∈ B1, w < (1 <<< n) ∧ popCount n w = r - 1 := fun y hy => by
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hy
      have hp := (hB'_ok w (List.mem_filter.mp hw).1).2
      rw [popCount_succ_split, (List.mem_filter.mp hw).2] at hp
      simp only [ite_true] at hp
      exact ⟨hstrip_lt w, by rw [hstrip_pop]; omega⟩
    have hA0_ne : A0 ≠ [] := by
      obtain ⟨x, hx, hbf⟩ := shifted_has_non_last hr (by omega : r < n + 1) A' hA'_ok hA'_ne hA'_sh
      intro h; have : x ∈ A0 := List.mem_filter.mpr ⟨hx, by rw [show n + 1 - 1 = n by omega] at hbf; simp [hbf]⟩; rw [h] at this; cases this
    have hB0_ne : B0 ≠ [] := by
      obtain ⟨w, hw, hbf⟩ := shifted_has_non_last hr (by omega : r < n + 1) B' hB'_ok hB'_ne hB'_sh
      intro h; have : w ∈ B0 := List.mem_filter.mpr ⟨hw, by rw [show n + 1 - 1 = n by omega] at hbf; simp [hbf]⟩; rw [h] at this; cases this
    have hcr0 : ∀ a ∈ A0, ∀ b ∈ B0, (a &&& b == 0) = false := fun a ha b hb =>
      hcr' a (List.mem_filter.mp ha).1 b (List.mem_filter.mp hb).1
    have hih0 := ih r hr hn_ge A0 B0 (hA'_nd.filter _) (hB'_nd.filter _) hA0_ok hB0_ok hA0_ne hB0_ne hcr0
    -- Helper: choose (n, r) - choose (n - r, r) + 1 + (choose (n, r-1) - choose (n - r, r-1)) = choose (n+1, r) - choose (n+1-r, r) + 1
    have hcb_le1 : choose (n - r) r ≤ choose n r := by
      have aux : ∀ a b, a ≤ b → choose a r ≤ choose b r := by
        intro a b hab; induction hab with
        | refl => exact Nat.le_refl _
        | @step m _ ihm =>
          rw [show r = (r - 1) + 1 by omega] at ihm ⊢
          simp only [choose]; omega
      exact aux (n - r) n (by omega)
    have hcb_le2 : choose (n - r) (r - 1) ≤ choose n (r - 1) := by
      have aux : ∀ a b, a ≤ b → choose a (r - 1) ≤ choose b (r - 1) := by
        intro a b hab; induction hab with
        | refl => exact Nat.le_refl _
        | @step m _ ihm =>
          cases h : r - 1 with
          | zero => simp [choose_zero_right]
          | succ q => rw [h] at ihm; simp only [choose]; omega
      exact aux (n - r) n (by omega)
    have hcr_eq : choose (n + 1) r = choose n (r - 1) + choose n r := by
      rw [show r = (r - 1) + 1 by omega]; rfl
    have hcnr_eq : choose (n + 1 - r) r = choose (n - r) (r - 1) + choose (n - r) r := by
      rw [show n + 1 - r = (n - r) + 1 by omega, show r = (r - 1) + 1 by omega]; rfl
    by_cases hA1_ne : A1 = []
    · have hA1r_nil : A1_raw = [] := by cases hraw : A1_raw with | nil => rfl | cons _ _ => simp [A1, hraw] at hA1_ne
      rw [hA1r_nil, List.length_nil, Nat.add_zero] at hApart
      -- Pick any a in A0; every w in B1 is disjoint? NO, intersects a!
      cases hA0_eq : A0 with
      | nil => exact absurd hA0_eq hA0_ne
      | cons a0 _ =>
        have ha0 : a0 ∈ A0 := by rw [hA0_eq]; exact List.mem_cons_self
        have ha0_ok := hA0_ok a0 ha0
        let B1_comp := (layer n (r - 1)).filter (fun w => (a0 &&& w == 0))
        let B1_hit := (layer n (r - 1)).filter (fun w => !(a0 &&& w == 0))
        have hpart_b := length_filter_add_not (layer n (r - 1)) (fun w => (a0 &&& w == 0))
        have hB1_sub : ∀ w ∈ B1, w ∈ B1_hit := fun w hw => by
          obtain ⟨wb, hwb, rfl⟩ := List.mem_map.mp hw
          have hdisj := hcr' a0 (List.mem_filter.mp ha0).1 wb (List.mem_filter.mp hwb).1
          have hhit_s : (a0 &&& strip wb == 0) = false := by
            cases h : (a0 &&& strip wb == 0)
            · rfl
            · exfalso
              have hz : (a0 &&& wb == 0) = true := by
                apply beq_iff_eq.mpr; apply Nat.eq_of_testBit_eq; intro t
                have ht0 := congrArg (fun z => z.testBit t) (beq_iff_eq.mp h)
                simp only [Nat.testBit_and, Nat.zero_testBit] at ht0 ⊢
                by_cases htn : t < n
                · rw [hstrip_bit, ite_eq_left htn] at ht0; exact ht0
                · rw [testBit_eq_zero_of_lt ha0_ok.1 (by omega)]; rfl
              rw [hz] at hdisj; cases hdisj
          exact List.mem_filter.mpr ⟨(layer_mem_iff n (r - 1) _).mpr (hB1_ok _ hw), by simp [hhit_s]⟩
        have hB1_le_hit : B1.length ≤ B1_hit.length :=
          list_nodup_length_le B1 B1_hit hB1_nd ((layer_nodup n (r - 1)).filter _) hB1_sub
        -- Lower bound |B1_comp| = C(n - r, r - 1) by surjection from layer (n - r) (r - 1) (wait,
        -- even easier: prove directly B1_comp.length >= choose (n - r) (r - 1) via exact count!
        have hcomp_ge : choose (n - r) (r - 1) ≤ B1_comp.length :=
          Nat.le_of_eq (exact_disj_count n r (r - 1) a0 ha0_ok.1 ha0_ok.2).symm
        change B1_comp.length + B1_hit.length = (layer n (r - 1)).length at hpart_b
        rw [layer_length] at hpart_b
        have hB1_len_eq : B1.length = B1_raw.length := List.length_map _
        omega
    by_cases hB1_ne : B1 = []
    · have hB1r_nil : B1_raw = [] := by cases hraw : B1_raw with | nil => rfl | cons _ _ => simp [B1, hraw] at hB1_ne
      rw [hB1r_nil, List.length_nil, Nat.add_zero] at hBpart
      cases hB0_eq : B0 with
      | nil => exact absurd hB0_eq hB0_ne
      | cons b0 _ =>
        have hb0 : b0 ∈ B0 := by rw [hB0_eq]; exact List.mem_cons_self
        have hb0_ok := hB0_ok b0 hb0
        let A1_comp := (layer n (r - 1)).filter (fun w => (b0 &&& w == 0))
        let A1_hit := (layer n (r - 1)).filter (fun w => !(b0 &&& w == 0))
        have hpart_a := length_filter_add_not (layer n (r - 1)) (fun w => (b0 &&& w == 0))
        have hA1_sub : ∀ x ∈ A1, x ∈ A1_hit := fun x hx => by
          obtain ⟨xa, hxa, rfl⟩ := List.mem_map.mp hx
          have hdisj := hcr' xa (List.mem_filter.mp hxa).1 b0 (List.mem_filter.mp hb0).1
          have hhit_s : (b0 &&& strip xa == 0) = false := by
            cases h : (b0 &&& strip xa == 0)
            · rfl
            · exfalso
              have hz : (xa &&& b0 == 0) = true := by
                apply beq_iff_eq.mpr; apply Nat.eq_of_testBit_eq; intro t
                have ht0 := congrArg (fun z => z.testBit t) (beq_iff_eq.mp h)
                simp only [Nat.testBit_and, Nat.zero_testBit] at ht0 ⊢
                by_cases htn : t < n
                · rw [hstrip_bit, ite_eq_left htn] at ht0
                  rw [Bool.and_comm]; exact ht0
                · rw [testBit_eq_zero_of_lt hb0_ok.1 (by omega)]; simp
              rw [hz] at hdisj; cases hdisj
          exact List.mem_filter.mpr ⟨(layer_mem_iff n (r - 1) _).mpr (hA1_ok _ hx), by simp [hhit_s]⟩
        have hA1_le_hit : A1.length ≤ A1_hit.length :=
          list_nodup_length_le A1 A1_hit hA1_nd ((layer_nodup n (r - 1)).filter _) hA1_sub
        have hA1_len_eq : A1.length = A1_raw.length := List.length_map _
        -- Direct lower bound via the same exact_disj!
        -- Wait: reuse disjoint_layer_count on the complement! Even simpler: take choose (n - r) (r - 1) <= A1_comp.length
        -- by constructing the injective map from layer (n - r) (r - 1) into A1_comp (zero extra proof if we extract exact_disj above!).
        have hcomp_ge : choose (n - r) (r - 1) ≤ A1_comp.length :=
          Nat.le_of_eq (exact_disj_count n r (r - 1) b0 hb0_ok.1 hb0_ok.2).symm
        change A1_comp.length + A1_hit.length = (layer n (r - 1)).length at hpart_a
        rw [layer_length] at hpart_a
        have hA1_len_eq : A1.length = A1_raw.length := List.length_map _
        omega
    -- Case 1: ALL FOUR A0, B0, A1, B1 are nonempty!
    have hcr1 : ∀ a ∈ A1, ∀ b ∈ B1, (a &&& b == 0) = false := fun a ha b hb => by
      obtain ⟨xa, hxa, rfl⟩ := List.mem_map.mp ha
      obtain ⟨wb, hwb, rfl⟩ := List.mem_map.mp hb
      cases hd : (strip xa &&& strip wb == 0)
      · rfl
      · exfalso
        have hd0 := beq_iff_eq.mp hd
        -- Pick i < n with xa.testBit i = false AND wb.testBit i = false!
        -- Exists because |strip xa| = r - 1, |strip wb| = r - 1, so |union| <= 2r - 2 < 2r <= n!
        have hex_i : ∃ i, i < n ∧ xa.testBit i = false ∧ wb.testBit i = false := by
          apply Classical.byContradiction; intro hno
          have hcov : ∀ t, t < n → (if xa.testBit t then 1 else 0) + (if wb.testBit t then 1 else 0) ≥ 1 := by
            intro t ht
            cases h1 : xa.testBit t <;> cases h2 : wb.testBit t
            · exact absurd ⟨t, ht, h1, h2⟩ hno
            · simp
            · simp
            · simp
          have hsum_ge : ∀ (l : List Nat), (∀ t ∈ l, t < n) →
              l.length ≤ (l.map (fun t => if xa.testBit t then 1 else 0)).sum +
                         (l.map (fun t => if wb.testBit t then 1 else 0)).sum := by
            intro l hl; induction l with
            | nil => simp
            | cons c cs ihc =>
              simp only [List.length_cons, List.map_cons, List.sum_cons]
              have hc := hcov c (hl c List.mem_cons_self)
              have hr' := ihc (fun t ht => hl t (List.mem_cons_of_mem c ht))
              omega
          have hle := hsum_ge (List.range n) (fun t ht => List.mem_range.mp ht)
          rw [List.length_range, ← popCount_eq_list_sum, ← popCount_eq_list_sum] at hle
          have hpa := (hA'_ok xa (List.mem_filter.mp hxa).1).2
          have hpb := (hB'_ok wb (List.mem_filter.mp hwb).1).2
          rw [popCount_succ_split, (List.mem_filter.mp hxa).2] at hpa
          rw [popCount_succ_split, (List.mem_filter.mp hwb).2] at hpb
          simp only [ite_true] at hpa hpb
          omega
        obtain ⟨i, hi, hxi, hwi⟩ := hex_i
        have hsx_mem : shiftSet i n xa ∈ A' := hA'_sh i n hi (by omega) xa (List.mem_filter.mp hxa).1
        have hdisj := hcr' (shiftSet i n xa) hsx_mem wb (List.mem_filter.mp hwb).1
        have hz : (shiftSet i n xa &&& wb == 0) = true := by
          apply beq_iff_eq.mpr; apply Nat.eq_of_testBit_eq; intro t
          simp only [Nat.testBit_and, Nat.zero_testBit]
          rw [testBit_shiftSet_active hi (List.mem_filter.mp hxa).2 hxi t]
          by_cases hti : t = i
          · subst hti; simp [hwi]
          · by_cases htn : t = n
            · subst htn; simp [hti]
            · rw [ite_eq_right hti, ite_eq_right htn]
              by_cases ht : t < n
              · have ht0 := congrArg (fun z => z.testBit t) hd0
                simp only [Nat.testBit_and, Nat.zero_testBit, hstrip_bit, ite_eq_left ht] at ht0
                exact ht0
              · rw [testBit_eq_zero_of_lt (hB'_ok wb (List.mem_filter.mp hwb).1).1 (by omega)]; simp
        rw [hz] at hdisj; cases hdisj
    have hih1 := ih (r - 1) (by omega) (by omega) A1 B1 hA1_nd hB1_nd hA1_ok hB1_ok hA1_ne hB1_ne hcr1
    have hA1_len_eq : A1.length = A1_raw.length := List.length_map _
    have hB1_len_eq : B1.length = B1_raw.length := List.length_map _
    have hsub_eq : n - (r - 1) = (n - r) + 1 := by omega
    rw [hsub_eq] at hih1
    have hcb_split : choose ((n - r) + 1) (r - 1) = choose (n - r) (r - 2) + choose (n - r) (r - 1) := by
      rw [show r - 1 = (r - 2) + 1 by omega]; rfl
    have hcb_pos : 1 ≤ choose (n - r) (r - 2) := choose_pos (by omega)
    have hcb_le3 : choose ((n - r) + 1) (r - 1) ≤ choose n (r - 1) := by
      have aux : ∀ a b, a ≤ b → choose a (r - 1) ≤ choose b (r - 1) := by
        intro a b hab; induction hab with
        | refl => exact Nat.le_refl _
        | @step m _ ihm =>
          cases h : r - 1 with
          | zero => simp [choose_zero_right]
          | succ q => rw [h] at ihm; simp only [choose]; omega
      exact aux ((n - r) + 1) n (by omega)
    rw [hcb_split] at hih1 hcb_le3
    omega

end Hilton1977
