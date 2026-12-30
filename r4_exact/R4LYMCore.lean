namespace M2ExactRamsey

/-! ### Section 0: Core Arithmetic, Bitmasks, and Bounded Quantifiers -/

def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

theorem fact_pos (n : Nat) : 0 < fact n := by
  induction n with
  | zero => decide
  | succ n ih => exact Nat.mul_pos (Nat.succ_pos n) ih

def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

theorem choose_zero_right (n : Nat) : choose n 0 = 1 := by
  cases n <;> rfl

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

theorem choose_pos {n k : Nat} (h : k ≤ n) : 0 < choose n k := by
  induction n generalizing k with
  | zero => have hk0 : k = 0 := by omega
            rw [hk0]; decide
  | succ n ih =>
    cases k with
    | zero => rw [choose_zero_right]; decide
    | succ k => simp only [choose]; have := ih (by omega : k ≤ n); omega

theorem choose_mul_fact {n k : Nat} (h : k ≤ n) :
    choose n k * (fact k * fact (n - k)) = fact n := by
  induction n generalizing k with
  | zero => have hk0 : k = 0 := by omega
            rw [hk0]; rfl
  | succ n ih =>
    cases k with
    | zero => simp [choose, fact]
    | succ k =>
      by_cases hk : k = n
      · subst hk; simp [choose_self, fact]
      · simp only [choose, Nat.add_mul]
        have h1 : choose n k * (fact (k + 1) * fact (n + 1 - (k + 1))) = (k + 1) * fact n := by
          rw [show n + 1 - (k + 1) = n - k by omega]
          have hf : fact (k + 1) = (k + 1) * fact k := rfl
          rw [hf]
          have hsub := ih (by omega : k ≤ n)
          calc choose n k * (((k + 1) * fact k) * fact (n - k))
              = (k + 1) * (choose n k * (fact k * fact (n - k))) := by ac_rfl
            _ = (k + 1) * fact n := by rw [hsub]
        have h2 : choose n (k + 1) * (fact (k + 1) * fact (n + 1 - (k + 1))) = (n - k) * fact n := by
          rw [show n + 1 - (k + 1) = (n - (k + 1)) + 1 by omega,
              show n - k = (n - (k + 1)) + 1 by omega]
          have hf : fact ((n - (k + 1)) + 1) = ((n - (k + 1)) + 1) * fact (n - (k + 1)) := rfl
          rw [hf]
          have hsub := ih (by omega : k + 1 ≤ n)
          calc choose n (k + 1) * (fact (k + 1) * (((n - (k + 1)) + 1) * fact (n - (k + 1))))
              = ((n - (k + 1)) + 1) * (choose n (k + 1) * (fact (k + 1) * fact (n - (k + 1)))) := by ac_rfl
            _ = ((n - (k + 1)) + 1) * fact n := by rw [hsub]
        rw [h1, h2, ← Nat.add_mul, show (k + 1) + (n - k) = n + 1 by omega]; rfl

theorem choose_mul_succ (n k : Nat) :
    choose n (k + 1) * (k + 1) = choose n k * (n - k) := by
  by_cases h : k + 1 ≤ n
  · have h1 := choose_mul_fact h
    have h2 := choose_mul_fact (by omega : k ≤ n)
    have hf1 : fact (k + 1) = (k + 1) * fact k := rfl
    have hf2 : fact (n - k) = (n - k) * fact (n - (k + 1)) := by
      rw [show n - k = (n - (k + 1)) + 1 by omega]; rfl
    rw [hf1] at h1; rw [hf2] at h2
    apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (fact_pos k) (fact_pos (n - (k + 1))))
    calc choose n (k + 1) * (k + 1) * (fact k * fact (n - (k + 1)))
        = choose n (k + 1) * (((k + 1) * fact k) * fact (n - (k + 1))) := by ac_rfl
      _ = fact n := h1
      _ = choose n k * (fact k * ((n - k) * fact (n - (k + 1)))) := h2.symm
      _ = choose n k * (n - k) * (fact k * fact (n - (k + 1))) := by ac_rfl
  · by_cases hkn : k = n
    · subst hkn; rw [choose_eq_zero_of_lt (Nat.lt_succ_self k)]; simp
    · rw [choose_eq_zero_of_lt (by omega : n < k + 1), choose_eq_zero_of_lt (by omega : n < k)]; simp

def isSub (x y : Nat) : Bool := (x &&& y) == x
def isProperSub (x y : Nat) : Bool := (x != y) && ((x &&& y) == x)

def popCount : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, x => (x &&& 1) + popCount n (x >>> 1)

theorem bit_test_iff (x i : Nat) : ((x >>> i) &&& 1 = 1) ↔ x.testBit i = true := by
  simp [Nat.testBit, Nat.and_one_is_mod, Nat.shiftRight_eq_div_pow]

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
    rw [h0]
    congr 1
    have hcongr : ∀ (l : List Nat) (f g : Nat → Nat), (∀ i ∈ l, f i = g i) →
        (l.map f).sum = (l.map g).sum := by
      intro l f g h
      induction l with
      | nil => rfl
      | cons a as iha =>
        simp only [List.map_cons, List.sum_cons, h a List.mem_cons_self,
          iha (fun b hb => h b (List.mem_cons_of_mem a hb))]
    apply hcongr; intro i _
    change (if (x >>> 1).testBit i then 1 else 0) = (if x.testBit (i + 1) then 1 else 0)
    rw [Nat.testBit_shiftRight, show 1 + i = i + 1 by omega]

theorem popCount_lt_le {n x : Nat} (_h : x < 1 <<< n) : popCount n x ≤ n := by
  rw [popCount_eq_list_sum]
  have aux : ∀ (l : List Nat), (l.map (fun i => if x.testBit i then 1 else 0)).sum ≤ l.length := by
    intro l
    induction l with
    | nil => simp
    | cons a as ih => simp only [List.map_cons, List.sum_cons, List.length_cons]; split <;> omega
  have := aux (List.range n)
  rw [List.length_range] at this; exact this

theorem testBit_eq_zero_of_lt {n x i : Nat} (hx : x < 1 <<< n) (hi : n ≤ i) :
    x.testBit i = false := by
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
  have h1 : x < 2 ^ n := by rwa [Nat.shiftLeft_eq, Nat.one_mul] at hx
  have h2 : 2 ^ n ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) hi
  have hdiv : x / 2 ^ i = 0 := Nat.div_eq_of_lt (Nat.lt_of_lt_of_le h1 h2)
  simp [hdiv]

theorem eq_of_testBit_lt {n x y : Nat} (hx : x < 1 <<< n) (hy : y < 1 <<< n)
    (h : ∀ i, i < n → x.testBit i = y.testBit i) : x = y := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < n
  · exact h i hi
  · rw [testBit_eq_zero_of_lt hx (by omega), testBit_eq_zero_of_lt hy (by omega)]

theorem isSub_iff_testBit (x y : Nat) :
    isSub x y = true ↔ ∀ i, x.testBit i = true → y.testBit i = true := by
  simp only [isSub, beq_iff_eq]
  constructor
  · intro heq i hxi
    have := congrArg (fun z => z.testBit i) heq
    simp only [Nat.testBit_and, hxi, Bool.true_and] at this
    exact this
  · intro hall
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_and]
    cases hx : x.testBit i
    · simp
    · simp [hall i hx]

theorem isSub_trans {x y z : Nat} (h1 : isSub x y = true) (h2 : isSub y z = true) :
    isSub x z = true :=
  (isSub_iff_testBit x z).mpr (fun i hi => (isSub_iff_testBit y z).mp h2 i ((isSub_iff_testBit x y).mp h1 i hi))

theorem isSub_antisymm {x y : Nat} (h1 : isSub x y = true) (h2 : isSub y x = true) : x = y := by
  simp only [isSub, beq_iff_eq] at h1 h2
  rw [← h1, Nat.and_comm, h2]

theorem isSub_refl (x : Nat) : isSub x x = true := by
  simp [isSub, Nat.and_self]

def allLt (m : Nat) (f : Nat → Bool) : Bool :=
  match m with
  | 0 => true
  | m + 1 => f m && allLt m f

theorem allLt_iff (m : Nat) (f : Nat → Bool) :
    allLt m f = true ↔ ∀ i, i < m → f i = true := by
  induction m with
  | zero => simp [allLt]
  | succ m ih =>
    simp only [allLt, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨hm, hrest⟩ i hi
      by_cases h : i = m
      · subst h; exact hm
      · exact hrest i (by omega)
    · intro h
      exact ⟨h m (Nat.lt_succ_self m), fun i hi => h i (Nat.lt_trans hi (Nat.lt_succ_self m))⟩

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

theorem nodup_filter_of_nodup {α : Type} (l : List α) (p : α → Bool) (h : l.Nodup) :
    (l.filter p).Nodup := h.filter p

theorem sum_le_sum_pointwise {α : Type} (l : List α) (f g : α → Nat)
    (h : ∀ x ∈ l, f x ≤ g x) : (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    have hx := h x List.mem_cons_self
    have hxs := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    omega

theorem sum_map_const {α : Type} (l : List α) (c : Nat) :
    (l.map (fun _ => c)).sum = l.length * c := by
  induction l with
  | nil => simp
  | cons _ xs ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih, Nat.add_mul, Nat.one_mul]; omega

/-! ### Section 1: General LYM Inequality via Lower Shadow -/

def isAntichain (A : List Nat) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, x ≠ y → isSub x y = false

def lowerShadow (n : Nat) (S : List Nat) : List Nat :=
  (List.range (1 <<< n)).filter (fun y => S.any (fun x => isProperSub y x && (popCount n y + 1 == popCount n x)))

theorem lowerShadow_nodup (n : Nat) (S : List Nat) : (lowerShadow n S).Nodup :=
  (List.nodup_range).filter _

theorem lowerShadow_mem_iff (n : Nat) (S : List Nat) (y : Nat) :
    y ∈ lowerShadow n S ↔
      y < (1 <<< n) ∧ ∃ x ∈ S, isProperSub y x = true ∧ popCount n y + 1 = popCount n x := by
  simp only [lowerShadow, List.mem_filter, List.mem_range, List.any_eq_true, Bool.and_eq_true, beq_iff_eq]

def clearBit (x i : Nat) : Nat := x ^^^ (1 <<< i)
def setBit (x i : Nat) : Nat := x ||| (1 <<< i)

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
      simp [hj, hji, h0]
    · simp [hj, hji]

theorem testBit_clearBit {x i : Nat} (hb : x.testBit i = true) (j : Nat) :
    (clearBit x i).testBit j = if j = i then false else x.testBit j := by
  simp only [clearBit, Nat.testBit_xor, testBit_one_shiftLeft]
  by_cases hj : j = i
  · subst hj; simp [hb]
  · simp [hj, beq_false_of_ne hj]

theorem testBit_setBit (x i j : Nat) :
    (setBit x i).testBit j = if j = i then true else x.testBit j := by
  simp only [setBit, Nat.testBit_or, testBit_one_shiftLeft]
  by_cases hj : j = i
  · subst hj; simp
  · simp [hj, beq_false_of_ne hj]

theorem clearBit_lt_bound {n x i : Nat} (hx : x < 1 <<< n) (hb : x.testBit i = true) :
    clearBit x i < 1 <<< n := by
  rw [Nat.shiftLeft_eq, Nat.one_mul] at hx ⊢
  exact lt_pow_two_of_testBit n (clearBit x i) (fun j hj => by
    rw [testBit_clearBit hb]; split
    · rfl
    · exact testBit_eq_zero_of_lt (by rwa [Nat.shiftLeft_eq, Nat.one_mul]) hj)

theorem setBit_lt_bound {n x i : Nat} (hx : x < 1 <<< n) (hi : i < n) : setBit x i < 1 <<< n := by
  rw [Nat.shiftLeft_eq, Nat.one_mul] at hx ⊢
  exact lt_pow_two_of_testBit n (setBit x i) (fun j hj => by
    rw [testBit_setBit]; split
    · omega
    · exact testBit_eq_zero_of_lt (by rwa [Nat.shiftLeft_eq, Nat.one_mul]) hj)

theorem popCount_clearBit {n x i : Nat} (hi : i < n) (hb : x.testBit i = true) :
    popCount n (clearBit x i) + 1 = popCount n x := by
  rw [popCount_eq_list_sum, popCount_eq_list_sum]
  have aux : ∀ (l : List Nat), l.Nodup →
      (l.map (fun j => if (clearBit x i).testBit j then 1 else 0)).sum + (if i ∈ l then 1 else 0) =
      (l.map (fun j => if x.testBit j then 1 else 0)).sum := by
    intro l hnd
    induction l with
    | nil => simp
    | cons a as ih =>
      have ha := List.nodup_cons.mp hnd
      have ih' := ih ha.2
      simp only [List.map_cons, List.sum_cons, testBit_clearBit hb] at ih' ⊢
      by_cases hai : a = i
      · subst hai
        have hcongr : as.map (fun j => if (if j = a then false else x.testBit j) then 1 else 0) =
                      as.map (fun j => if x.testBit j then 1 else 0) :=
          List.map_congr_left (fun j hj => by
            have hne : j ≠ a := fun he => ha.1 (he ▸ hj)
            simp [hne])
        rw [hcongr] at ih' ⊢
        simp only [List.mem_cons, true_or, ite_true, hb]
        simp only [ha.1, ite_false, Nat.add_zero] at ih'
        simp only [ite_false, Bool.false_eq_true]
        omega
      · have hmem : (i ∈ a :: as) ↔ (i ∈ as) := by simp [show i ≠ a by omega]
        have hne : (if a = i then false else x.testBit a) = x.testBit a := by simp [hai]
        rw [hne]
        by_cases hm : i ∈ as
        · simp only [hmem, hm, ite_true] at ih' ⊢; omega
        · simp only [hmem, hm, ite_false, Nat.add_zero] at ih' ⊢; omega
  have := aux (List.range n) List.nodup_range
  rw [ite_eq_left (List.mem_range.mpr hi)] at this; exact this

theorem popCount_setBit {n x i : Nat} (hi : i < n) (hb : x.testBit i = false) :
    popCount n (setBit x i) = popCount n x + 1 := by
  rw [popCount_eq_list_sum, popCount_eq_list_sum]
  have aux : ∀ (l : List Nat), l.Nodup →
      (l.map (fun j => if (setBit x i).testBit j then 1 else 0)).sum =
      (l.map (fun j => if x.testBit j then 1 else 0)).sum + (if i ∈ l then 1 else 0) := by
    intro l hnd
    induction l with
    | nil => simp
    | cons a as ih =>
      have ha := List.nodup_cons.mp hnd
      have ih' := ih ha.2
      simp only [List.map_cons, List.sum_cons, testBit_setBit] at ih' ⊢
      by_cases hai : a = i
      · subst hai
        have hcongr : as.map (fun j => if (if j = a then true else x.testBit j) then 1 else 0) =
                      as.map (fun j => if x.testBit j then 1 else 0) :=
          List.map_congr_left (fun j hj => by
            have hne : j ≠ a := fun he => ha.1 (he ▸ hj)
            simp [hne])
        rw [hcongr] at ih' ⊢
        simp only [List.mem_cons, true_or, ite_true, hb]
        simp only [ha.1, ite_false, Nat.add_zero] at ih'
        simp only [ite_false, Bool.false_eq_true]
        omega
      · have hmem : (i ∈ a :: as) ↔ (i ∈ as) := by simp [show i ≠ a by omega]
        have hne : (if a = i then true else x.testBit a) = x.testBit a := by simp [hai]
        rw [hne]
        by_cases hm : i ∈ as
        · simp only [hmem, hm, ite_true] at ih' ⊢; omega
        · simp only [hmem, hm, ite_false, Nat.add_zero] at ih' ⊢; omega
  have := aux (List.range n) List.nodup_range
  rw [ite_eq_left (List.mem_range.mpr hi)] at this; exact this

theorem count_clearBit_eq (n x : Nat) (_hx : x < 1 <<< n) :
    ((List.range n).filter (fun i => x.testBit i)).length = popCount n x := by
  rw [popCount_eq_list_sum]
  have aux : ∀ (l : List Nat), (l.filter (fun i => x.testBit i)).length =
      (l.map (fun i => if x.testBit i then 1 else 0)).sum := by
    intro l
    induction l with
    | nil => simp
    | cons a as ih =>
      simp only [List.filter_cons, List.map_cons, List.sum_cons]
      cases x.testBit a <;> simp [ih] <;> omega
  exact aux (List.range n)

theorem count_setBit_eq (n y : Nat) (hy : y < 1 <<< n) :
    ((List.range n).filter (fun i => !y.testBit i)).length = n - popCount n y := by
  have h1 := count_clearBit_eq n y hy
  have hpart : ∀ (l : List Nat) (p : Nat → Bool),
      (l.filter p).length + (l.filter (fun i => !p i)).length = l.length := by
    intro l p
    induction l with
    | nil => rfl
    | cons a as ih =>
      simp only [List.filter_cons, List.length_cons]
      cases p a <;> simp <;> omega
  have hp := hpart (List.range n) (fun i => y.testBit i)
  rw [List.length_range, h1] at hp; omega

/-- Double-counting inequality for lower shadow on layer r (1 <= r <= n):
    r * |S| <= (n - r + 1) * |partial(S)|. -/
theorem shadow_size_ineq (n r : Nat) (hr1 : 1 ≤ r) (hrn : r ≤ n)
    (S : List Nat) (hS_nd : S.Nodup)
    (hS_ok : ∀ x ∈ S, x < (1 <<< n) ∧ popCount n x = r) :
    r * S.length ≤ (n - r + 1) * (lowerShadow n S).length := by
  -- Build bipartite edge list E = {(x, y) : x in S, y in partial(S), y properSub x}
  let edges (S T : List Nat) : List (Nat × Nat) :=
    S.flatMap (fun x => (T.filter (fun y => isProperSub y x)).map (fun y => (x, y)))
  let edges' (S T : List Nat) : List (Nat × Nat) :=
    T.flatMap (fun y => (S.filter (fun x => isProperSub y x)).map (fun x => (x, y)))
  let T := lowerShadow n S
  -- Count LHS: sum_{x in S} |{y in T : y < x}| >= r * |S|
  have hdeg_x : ∀ x ∈ S, r ≤ (T.filter (fun y => isProperSub y x)).length := by
    intro x hx
    have hxok := hS_ok x hx
    let idxs := (List.range n).filter (fun i => x.testBit i)
    have hlen_i : idxs.length = r := by rw [count_clearBit_eq n x hxok.1, hxok.2]
    let ys := idxs.map (fun i => clearBit x i)
    have hys_nd : ys.Nodup := by
      have inj : ∀ i ∈ idxs, ∀ j ∈ idxs, clearBit x i = clearBit x j → i = j := by
        intro i hi j hj heq
        have hbi : x.testBit i = true := (List.mem_filter.mp hi).2
        have hbj : x.testBit j = true := (List.mem_filter.mp hj).2
        by_cases h : i = j
        · exact h
        · exfalso
          have := congrArg (fun z => z.testBit i) heq
          rw [testBit_clearBit hbi, ite_eq_left rfl, testBit_clearBit hbj, ite_eq_right h, hbi] at this
          cases this
      have aux : ∀ (l : List Nat), l.Nodup → (∀ i ∈ l, ∀ j ∈ l, clearBit x i = clearBit x j → i = j) →
          (l.map (clearBit x)).Nodup := by
        intro l hnd hi
        induction l with
        | nil => simp
        | cons a as ih =>
          have ha := List.nodup_cons.mp hnd
          simp only [List.map_cons, List.nodup_cons]
          refine ⟨?_, ih ha.2 (fun i hi' j hj' he => hi i (List.mem_cons_of_mem a hi') j (List.mem_cons_of_mem a hj') he)⟩
          intro hmem
          obtain ⟨b, hb, hbeq⟩ := List.mem_map.mp hmem
          exact ha.1 (hi a List.mem_cons_self b (List.mem_cons_of_mem a hb) hbeq.symm ▸ hb)
      exact aux idxs (List.nodup_range.filter _) inj
    have hys_sub : ∀ y ∈ ys, y ∈ T.filter (fun y => isProperSub y x) := by
      intro y hy
      obtain ⟨i, hi, hyeq⟩ := List.mem_map.mp hy
      subst hyeq
      have hi_lt : i < n := List.mem_range.mp (List.mem_filter.mp hi).1
      have hbi : x.testBit i = true := (List.mem_filter.mp hi).2
      have hylt : clearBit x i < (1 <<< n) := clearBit_lt_bound hxok.1 hbi
      have hps : isProperSub (clearBit x i) x = true := by
        simp only [isProperSub, Bool.and_eq_true, bne_iff_ne]
        refine ⟨?_, ?_⟩
        · intro heq
          have := congrArg (fun z => z.testBit i) heq
          rw [testBit_clearBit hbi] at this; simp [hbi] at this
        · have hs := (isSub_iff_testBit (clearBit x i) x).mpr (fun j hj => by
            rw [testBit_clearBit hbi] at hj
            by_cases hji : j = i
            · rw [ite_eq_left hji] at hj; cases hj
            · rwa [ite_eq_right hji] at hj)
          exact hs
      have hpop : popCount n (clearBit x i) + 1 = popCount n x := popCount_clearBit hi_lt hbi
      exact List.mem_filter.mpr ⟨(lowerShadow_mem_iff n S _).mpr ⟨hylt, x, hx, hps, hpop⟩, hps⟩
    have hle := list_nodup_length_le ys _ hys_nd ((lowerShadow_nodup n S).filter _) hys_sub
    rw [List.length_map, hlen_i] at hle; exact hle
  -- Count RHS: for every y in T, |{x in S : y properSub x}| <= n - r + 1
  have hdeg_y : ∀ y ∈ T, (S.filter (fun x => isProperSub y x)).length ≤ n - r + 1 := by
    intro y hy
    obtain ⟨hy_lt, x0, hx0, _, hpop_y⟩ := (lowerShadow_mem_iff n S y).mp hy
    have hy_r : popCount n y = r - 1 := by have := (hS_ok x0 hx0).2; omega
    let idxs := (List.range n).filter (fun i => !y.testBit i)
    have hlen_i : idxs.length = n - r + 1 := by rw [count_setBit_eq n y hy_lt, hy_r]; omega
    let xs := idxs.map (fun i => setBit y i)
    have hsub_x : ∀ x ∈ S.filter (fun x => isProperSub y x), x ∈ xs := by
      intro x hx
      have hxS : x ∈ S := (List.mem_filter.mp hx).1
      have hps : isProperSub y x = true := (List.mem_filter.mp hx).2
      have hxok := hS_ok x hxS
      have hsub_yx : isSub y x = true := ((Bool.and_eq_true _ _).mp hps).2
      have hne_yx : y ≠ x := bne_iff_ne.mp ((Bool.and_eq_true _ _).mp hps).1
      have hex_i : ∃ i, i < n ∧ y.testBit i = false ∧ x.testBit i = true := by
        apply Classical.byContradiction; intro hno; apply hne_yx
        apply eq_of_testBit_lt hy_lt hxok.1; intro i hi
        cases hbi : y.testBit i <;> cases hxi : x.testBit i
        · rfl
        · exact absurd ⟨i, hi, hbi, hxi⟩ hno
        · exfalso; have := (isSub_iff_testBit y x).mp hsub_yx i hbi; rw [hxi] at this; cases this
        · rfl
      obtain ⟨i, hi, hyi, hxi⟩ := hex_i
      have heq_set : setBit y i = x := by
        have hsy_sub : isSub (setBit y i) x = true :=
          (isSub_iff_testBit _ _).mpr (fun j hj => by
            rw [testBit_setBit] at hj; split at hj
            · rename_i he; subst he; exact hxi
            · exact (isSub_iff_testBit y x).mp hsub_yx j hj)
        have hpop_set : popCount n (setBit y i) = popCount n x := by
          rw [popCount_setBit hi hyi, hy_r, hxok.2]; omega
        -- Since setBit y i ⊆ x and equal popCount, they are equal!
        apply eq_of_testBit_lt (setBit_lt_bound hy_lt hi) hxok.1
        intro j hj
        cases h1 : (setBit y i).testBit j <;> cases h2 : x.testBit j
        · rfl
        · exfalso
          -- popCount(setBit y i) < popCount(x), contradiction!
          have hlt_pop : ∀ (l : List Nat),
              (∀ k ∈ l, (setBit y i).testBit k = true → x.testBit k = true) →
              (j ∈ l) →
              (l.map (fun k => if (setBit y i).testBit k then 1 else 0)).sum <
              (l.map (fun k => if x.testBit k then 1 else 0)).sum := by
            intro l hle_l hmem
            induction l with
            | nil => cases hmem
            | cons a as ih =>
              simp only [List.map_cons, List.sum_cons]
              have ha_le : (if (setBit y i).testBit a then 1 else 0) ≤ (if x.testBit a then 1 else 0) := by
                cases hta : (setBit y i).testBit a
                · simp
                · simp [hle_l a List.mem_cons_self hta]
              cases hmem with
              | head =>
                have hs_le : (as.map (fun k => if (setBit y i).testBit k then 1 else 0)).sum ≤
                             (as.map (fun k => if x.testBit k then 1 else 0)).sum :=
                  sum_le_sum_pointwise as _ _ (fun k hk => by
                    cases htk : (setBit y i).testBit k
                    · simp
                    · simp [hle_l k (List.mem_cons_of_mem _ hk) htk])
                simp [h1, h2]; omega
              | tail _ ht =>
                have := ih (fun k hk => hle_l k (List.mem_cons_of_mem a hk)) ht
                omega
          have hlt := hlt_pop (List.range n) (fun k _ hk => (isSub_iff_testBit _ _).mp hsy_sub k hk) (List.mem_range.mpr hj)
          rw [← popCount_eq_list_sum, ← popCount_eq_list_sum] at hlt; omega
        · exfalso; have := (isSub_iff_testBit _ _).mp hsy_sub j h1; rw [h2] at this; cases this
        · rfl
      exact List.mem_map.mpr ⟨i, List.mem_filter.mpr ⟨List.mem_range.mpr hi, by simp [hyi]⟩, heq_set⟩
    have hle := list_nodup_length_le _ xs (hS_nd.filter _) (by
      have aux : ∀ (l : List Nat), l.Nodup → True := fun _ _ => trivial
      -- we don't even need xs.Nodup! Just deduplicate or prove xs.Nodup cleanly:
      have inj : ∀ i ∈ idxs, ∀ j ∈ idxs, setBit y i = setBit y j → i = j := by
        intro i hi j hj heq
        have hbi : y.testBit i = false := by
          have := (List.mem_filter.mp hi).2; cases h : y.testBit i <;> simp [h] at this; rfl
        by_cases h : i = j
        · exact h
        · exfalso
          have := congrArg (fun z => z.testBit i) heq
          rw [testBit_setBit, ite_eq_left rfl, testBit_setBit, ite_eq_right h, hbi] at this; cases this
      have map_nd : ∀ (l : List Nat), l.Nodup → (∀ i ∈ l, ∀ j ∈ l, setBit y i = setBit y j → i = j) →
          (l.map (setBit y)).Nodup := by
        intro l hnd hinj
        induction l with
        | nil => simp
        | cons a as ih =>
          have ha := List.nodup_cons.mp hnd
          simp only [List.map_cons, List.nodup_cons]
          refine ⟨?_, ih ha.2 (fun i hi' j hj' he => hinj i (List.mem_cons_of_mem a hi') j (List.mem_cons_of_mem a hj') he)⟩
          intro hmem
          obtain ⟨b, hb, hbeq⟩ := List.mem_map.mp hmem
          exact ha.1 (hinj a List.mem_cons_self b (List.mem_cons_of_mem a hb) hbeq.symm ▸ hb)
      exact map_nd idxs (List.nodup_range.filter _) inj) hsub_x
    rw [List.length_map, hlen_i] at hle; exact hle
  -- Equate |edges S T| = |edges' S T| via Nodup mutual inclusion!
  have hE1_nd : (edges S T).Nodup := by
    have aux : ∀ (l : List Nat), l.Nodup →
        (l.flatMap (fun x => (T.filter (fun y => isProperSub y x)).map (fun y => (x, y)))).Nodup := by
      intro l hnd
      induction l with
      | nil => simp
      | cons a as ih =>
        have ha := List.nodup_cons.mp hnd
        simp only [List.flatMap_cons, List.nodup_append]
        refine ⟨?_, ih ha.2, ?_⟩
        · have map_nd : ∀ (m : List Nat), m.Nodup → (m.map (fun y => (a, y))).Nodup := by
            intro m hm; induction m with
            | nil => simp
            | cons b bs ihb =>
              have hb := List.nodup_cons.mp hm
              simp only [List.map_cons, List.nodup_cons]
              exact ⟨fun h => by
                obtain ⟨c, hc, hce⟩ := List.mem_map.mp h
                exact hb.1 (by injection hce with _ h2; subst h2; exact hc), ihb hb.2⟩
          exact map_nd _ ((lowerShadow_nodup n S).filter _)
        · intro p hp q hq heq
          subst heq
          obtain ⟨y, _, hy⟩ := List.mem_map.mp hp
          obtain ⟨x', hx', hq'⟩ := List.mem_flatMap.mp hq
          obtain ⟨y', _, hy'⟩ := List.mem_map.mp hq'
          have hax : a = x' := (Prod.mk.inj (hy.trans hy'.symm)).1
          exact ha.1 (hax ▸ hx')
    exact aux S hS_nd
  have hE2_nd : (edges' S T).Nodup := by
    have aux : ∀ (l : List Nat), l.Nodup →
        (l.flatMap (fun y => (S.filter (fun x => isProperSub y x)).map (fun x => (x, y)))).Nodup := by
      intro l hnd
      induction l with
      | nil => simp
      | cons b bs ih =>
        have hb := List.nodup_cons.mp hnd
        simp only [List.flatMap_cons, List.nodup_append]
        refine ⟨?_, ih hb.2, ?_⟩
        · have map_nd : ∀ (m : List Nat), m.Nodup → (m.map (fun x => (x, b))).Nodup := by
            intro m hm; induction m with
            | nil => simp
            | cons a as iha =>
              have ha := List.nodup_cons.mp hm
              simp only [List.map_cons, List.nodup_cons]
              exact ⟨fun h => by
                obtain ⟨c, hc, hce⟩ := List.mem_map.mp h
                exact ha.1 (by injection hce with h1 _; subst h1; exact hc), iha ha.2⟩
          exact map_nd _ (hS_nd.filter _)
        · intro p hp q hq heq
          subst heq
          obtain ⟨x, _, hx⟩ := List.mem_map.mp hp
          obtain ⟨y', hy', hq'⟩ := List.mem_flatMap.mp hq
          obtain ⟨x', _, hx'⟩ := List.mem_map.mp hq'
          have hby : b = y' := (Prod.mk.inj (hx.trans hx'.symm)).2
          exact hb.1 (hby ▸ hy')
    exact aux T (lowerShadow_nodup n S)
  have hE_eq : (edges S T).length = (edges' S T).length := by
    have h1 : ∀ p ∈ edges S T, p ∈ edges' S T := by
      intro p hp
      obtain ⟨x, hx, hpx⟩ := List.mem_flatMap.mp hp
      obtain ⟨y, hy, hpy⟩ := List.mem_map.mp hpx
      subst hpy
      have hyT := (List.mem_filter.mp hy).1
      have hps := (List.mem_filter.mp hy).2
      exact List.mem_flatMap.mpr ⟨y, hyT, List.mem_map.mpr ⟨x, List.mem_filter.mpr ⟨hx, hps⟩, rfl⟩⟩
    have h2 : ∀ p ∈ edges' S T, p ∈ edges S T := by
      intro p hp
      obtain ⟨y, hy, hpy⟩ := List.mem_flatMap.mp hp
      obtain ⟨x, hx, hpx⟩ := List.mem_map.mp hpy
      subst hpx
      have hxS := (List.mem_filter.mp hx).1
      have hps := (List.mem_filter.mp hx).2
      exact List.mem_flatMap.mpr ⟨x, hxS, List.mem_map.mpr ⟨y, List.mem_filter.mpr ⟨hy, hps⟩, rfl⟩⟩
    exact Nat.le_antisymm (list_nodup_length_le _ _ hE1_nd hE2_nd h1)
                          (list_nodup_length_le _ _ hE2_nd hE1_nd h2)
  have hlen1 : ∀ (l : List Nat), (l.flatMap (fun x => (T.filter (fun y => isProperSub y x)).map (fun y => (x, y)))).length =
      (l.map (fun x => (T.filter (fun y => isProperSub y x)).length)).sum := by
    intro l; induction l with
    | nil => simp
    | cons a as ih => simp only [List.flatMap_cons, List.length_append, List.length_map, List.map_cons, List.sum_cons, ih]
  have hlen2 : ∀ (l : List Nat), (l.flatMap (fun y => (S.filter (fun x => isProperSub y x)).map (fun x => (x, y)))).length =
      (l.map (fun y => (S.filter (fun x => isProperSub y x)).length)).sum := by
    intro l; induction l with
    | nil => simp
    | cons b bs ih => simp only [List.flatMap_cons, List.length_append, List.length_map, List.map_cons, List.sum_cons, ih]
  have hL : r * S.length ≤ (edges S T).length := by
    rw [hlen1]
    calc r * S.length = S.length * r := Nat.mul_comm _ _
      _ = (S.map (fun _ => r)).sum := (sum_map_const S r).symm
      _ ≤ (S.map (fun x => (T.filter (fun y => isProperSub y x)).length)).sum :=
          sum_le_sum_pointwise S _ _ hdeg_x
  have hR : (edges' S T).length ≤ (n - r + 1) * T.length := by
    rw [hlen2]
    calc (T.map (fun y => (S.filter (fun x => isProperSub y x)).length)).sum
        ≤ (T.map (fun _ => n - r + 1)).sum := sum_le_sum_pointwise T _ _ hdeg_y
      _ = T.length * (n - r + 1) := sum_map_const T _
      _ = (n - r + 1) * T.length := Nat.mul_comm _ _
  exact Nat.le_trans hL (hE_eq ▸ hR)

/-- Theorem 1.1 (LYM inequality for all n >= 1, cleared by n!):
    sum_{x in A} |x|! * (n - |x|)! <= n! for every antichain A in 2^[n]. -/
theorem lym_ineq (n : Nat) (A : List Nat) (hA_nd : A.Nodup)
    (hA_bnd : ∀ x ∈ A, x < (1 <<< n)) (hA_ac : isAntichain A) :
    (A.map (fun x => fact (popCount n x) * fact (n - popCount n x))).sum ≤ fact n := by
  have aux : ∀ (m : Nat) (B : List Nat), B.Nodup →
      (∀ x ∈ B, x < (1 <<< n)) → isAntichain B →
      (∀ x ∈ B, popCount n x ≤ m) →
      (B.map (fun x => fact (popCount n x) * fact (n - popCount n x))).sum ≤ fact n := by
    intro m
    induction m with
    | zero =>
      intro B hB_nd hB_bnd _ hB_le
      have hall0 : ∀ x ∈ B, x = 0 := by
        intro x hx
        have hpop0 : popCount n x = 0 := by have := hB_le x hx; omega
        apply eq_of_testBit_lt (hB_bnd x hx) (by rw [Nat.shiftLeft_eq, Nat.one_mul]; exact Nat.pow_pos (by decide))
        intro i hi
        cases hb : x.testBit i
        · simp
        · exfalso
          have hmem : i ∈ (List.range n).filter (fun j => x.testBit j) :=
            List.mem_filter.mpr ⟨List.mem_range.mpr hi, hb⟩
          have hpos := List.length_pos_of_mem hmem
          rw [count_clearBit_eq n x (hB_bnd x hx), hpop0] at hpos; omega
      have hlen1 : B.length ≤ 1 := by
        cases hB : B with
        | nil => simp
        | cons x xs =>
          cases xs with
          | nil => simp
          | cons y ys =>
            exfalso
            have hx := hall0 x (by rw [hB]; exact List.mem_cons_self)
            have hy := hall0 y (by rw [hB]; exact List.mem_cons_of_mem _ List.mem_cons_self)
            rw [hB] at hB_nd
            exact (List.nodup_cons.mp hB_nd).1 (hx.trans hy.symm ▸ List.mem_cons_self)
      have hsum : (B.map (fun x => fact (popCount n x) * fact (n - popCount n x))).sum =
                  B.length * fact n := by
        have : ∀ x ∈ B, fact (popCount n x) * fact (n - popCount n x) = fact n := by
          intro x hx; have : popCount n x = 0 := by have := hB_le x hx; omega
          simp [this, fact]
        have hcongr : ∀ (l : List Nat), (∀ x ∈ l, fact (popCount n x) * fact (n - popCount n x) = fact n) →
            (l.map (fun x => fact (popCount n x) * fact (n - popCount n x))).sum = l.length * fact n := by
          intro l hl; induction l with
          | nil => simp
          | cons a as ih =>
            simp only [List.map_cons, List.sum_cons, List.length_cons, hl a List.mem_cons_self,
              ih (fun b hb => hl b (List.mem_cons_of_mem a hb)), Nat.add_mul, Nat.one_mul]; omega
        exact hcongr B this
      rw [hsum]
      calc B.length * fact n ≤ 1 * fact n := Nat.mul_le_mul_right _ hlen1
        _ = fact n := Nat.one_mul _
    | succ m ih =>
      intro B hB_nd hB_bnd hB_ac hB_le
      by_cases hmn : m + 1 ≤ n
      · let Top := B.filter (fun x => popCount n x == m + 1)
        let Bot := B.filter (fun x => !(popCount n x == m + 1))
        let Sh := lowerShadow n Top
        let B' := Bot ++ Sh
        have hTop_ok : ∀ x ∈ Top, x < (1 <<< n) ∧ popCount n x = m + 1 := fun x hx =>
          ⟨hB_bnd x (List.mem_filter.mp hx).1, beq_iff_eq.mp (List.mem_filter.mp hx).2⟩
        have hdisj : ∀ y ∈ Sh, y ∉ Bot := by
          intro y hy hbot
          obtain ⟨_, x, hxT, hps, _⟩ := (lowerShadow_mem_iff n Top y).mp hy
          have hsub : isSub y x = true := ((Bool.and_eq_true _ _).mp hps).2
          have hne : y ≠ x := bne_iff_ne.mp ((Bool.and_eq_true _ _).mp hps).1
          have := hB_ac y (List.mem_filter.mp hbot).1 x (List.mem_filter.mp hxT).1 hne
          rw [hsub] at this; cases this
        have hB'_nd : B'.Nodup := by
          rw [List.nodup_append]
          exact ⟨hB_nd.filter _, lowerShadow_nodup n Top, fun a ha b hb he => hdisj b hb (he ▸ ha)⟩
        have hB'_bnd : ∀ x ∈ B', x < (1 <<< n) := by
          intro x hx
          cases List.mem_append.mp hx with
          | inl h => exact hB_bnd x (List.mem_filter.mp h).1
          | inr h => exact ((lowerShadow_mem_iff n Top x).mp h).1
        have hB'_le : ∀ x ∈ B', popCount n x ≤ m := by
          intro x hx
          cases List.mem_append.mp hx with
          | inl h =>
            have h1 := hB_le x (List.mem_filter.mp h).1
            have h2 := (List.mem_filter.mp h).2
            have : popCount n x ≠ m + 1 := by intro he; simp [he] at h2
            omega
          | inr h =>
            obtain ⟨_, z, hzT, _, hpop⟩ := (lowerShadow_mem_iff n Top x).mp h
            have := (hTop_ok z hzT).2; omega
        have hB'_ac : isAntichain B' := by
          intro u hu v hv huv
          cases List.mem_append.mp hu <;> cases List.mem_append.mp hv
          · exact hB_ac u (List.mem_filter.mp (by assumption)).1 v (List.mem_filter.mp (by assumption)).1 huv
          · rename_i huB hvS
            cases hsub : isSub u v
            · rfl
            · exfalso
              obtain ⟨_, x, hxT, hps, _⟩ := (lowerShadow_mem_iff n Top v).mp hvS
              have hux := isSub_trans hsub ((Bool.and_eq_true _ _).mp hps).2
              have hne : u ≠ x := by
                intro he; subst he
                have h1 := hB'_le u hu; have h2 := (hTop_ok u hxT).2; omega
              have := hB_ac u (List.mem_filter.mp huB).1 x (List.mem_filter.mp hxT).1 hne
              rw [hux] at this; cases this
          · rename_i huS hvB
            cases hsub : isSub u v
            · rfl
            · exfalso
              -- impossible? Wait: u is in Sh (pop = m), v is in Bot (pop <= m)!
              -- If u ⊆ v and pop(v) <= m = pop(u), then u = v, contradicting huv!
              have hpopu : popCount n u = m := by
                obtain ⟨_, z, hzT, _, hp⟩ := (lowerShadow_mem_iff n Top u).mp huS
                have := (hTop_ok z hzT).2; omega
              have hpopv : popCount n v ≤ m := hB'_le v hv
              have heq_uv : u = v := by
                apply eq_of_testBit_lt (hB'_bnd u hu) (hB'_bnd v hv)
                intro j hj
                cases h1 : u.testBit j <;> cases h2 : v.testBit j
                · rfl
                · exfalso
                  have hlt_pop : ∀ (l : List Nat),
                      (∀ k ∈ l, u.testBit k = true → v.testBit k = true) → j ∈ l →
                      (l.map (fun k => if u.testBit k then 1 else 0)).sum <
                      (l.map (fun k => if v.testBit k then 1 else 0)).sum := by
                    intro l hle_l hmem; induction l with
                    | nil => cases hmem
                    | cons a as iha =>
                      simp only [List.map_cons, List.sum_cons]
                      have ha_le : (if u.testBit a then 1 else 0) ≤ (if v.testBit a then 1 else 0) := by
                        cases hta : u.testBit a
                        · simp
                        · simp [hle_l a List.mem_cons_self hta]
                      cases hmem with
                      | head =>
                        have hs := sum_le_sum_pointwise as
                          (fun k => if u.testBit k then 1 else 0)
                          (fun k => if v.testBit k then 1 else 0) (fun k hk => by
                            cases htk : u.testBit k
                            · simp only [Bool.false_eq_true, ite_false]; exact Nat.zero_le _
                            · rw [hle_l k (List.mem_cons_of_mem _ hk) htk]; exact Nat.le_refl _)
                        simp only [h1, h2, Bool.false_eq_true, ite_false, ite_true]
                        omega
                      | tail _ ht =>
                        have := iha (fun k hk => hle_l k (List.mem_cons_of_mem a hk)) ht; omega
                  have hlt := hlt_pop (List.range n) (fun k _ hk => (isSub_iff_testBit u v).mp hsub k hk) (List.mem_range.mpr hj)
                  rw [← popCount_eq_list_sum, ← popCount_eq_list_sum] at hlt; omega
                · exfalso; have := (isSub_iff_testBit u v).mp hsub j h1; rw [h2] at this; cases this
                · rfl
              exact huv heq_uv
          · rename_i huS hvS
            cases hsub : isSub u v
            · rfl
            · exfalso
              have hpopu : popCount n u = m := by
                obtain ⟨_, z, hzT, _, hp⟩ := (lowerShadow_mem_iff n Top u).mp huS
                have := (hTop_ok z hzT).2; omega
              have hpopv : popCount n v = m := by
                obtain ⟨_, z, hzT, _, hp⟩ := (lowerShadow_mem_iff n Top v).mp hvS
                have := (hTop_ok z hzT).2; omega
              have heq_uv : u = v := by
                apply eq_of_testBit_lt (hB'_bnd u hu) (hB'_bnd v hv)
                intro j hj
                cases h1 : u.testBit j <;> cases h2 : v.testBit j
                · rfl
                · exfalso
                  have hlt_pop : ∀ (l : List Nat),
                      (∀ k ∈ l, u.testBit k = true → v.testBit k = true) → j ∈ l →
                      (l.map (fun k => if u.testBit k then 1 else 0)).sum <
                      (l.map (fun k => if v.testBit k then 1 else 0)).sum := by
                    intro l hle_l hmem; induction l with
                    | nil => cases hmem
                    | cons a as iha =>
                      simp only [List.map_cons, List.sum_cons]
                      have ha_le : (if u.testBit a then 1 else 0) ≤ (if v.testBit a then 1 else 0) := by
                        cases hta : u.testBit a
                        · simp
                        · simp [hle_l a List.mem_cons_self hta]
                      cases hmem with
                      | head =>
                        have hs := sum_le_sum_pointwise as
                          (fun k => if u.testBit k then 1 else 0)
                          (fun k => if v.testBit k then 1 else 0) (fun k hk => by
                            cases htk : u.testBit k
                            · simp only [Bool.false_eq_true, ite_false]; exact Nat.zero_le _
                            · rw [hle_l k (List.mem_cons_of_mem _ hk) htk]; exact Nat.le_refl _)
                        simp only [h1, h2, Bool.false_eq_true, ite_false, ite_true]
                        omega
                      | tail _ ht =>
                        have := iha (fun k hk => hle_l k (List.mem_cons_of_mem a hk)) ht; omega
                  have hlt := hlt_pop (List.range n) (fun k _ hk => (isSub_iff_testBit u v).mp hsub k hk) (List.mem_range.mpr hj)
                  rw [← popCount_eq_list_sum, ← popCount_eq_list_sum] at hlt; omega
                · exfalso; have := (isSub_iff_testBit u v).mp hsub j h1; rw [h2] at this; cases this
                · rfl
              exact huv heq_uv
        have hih := ih B' hB'_nd hB'_bnd hB'_ac hB'_le
        have hsh := shadow_size_ineq n (m + 1) (by omega) hmn Top (hB_nd.filter _) hTop_ok
        have hweight_top : (Top.map (fun x => fact (popCount n x) * fact (n - popCount n x))).sum =
            Top.length * (fact (m + 1) * fact (n - (m + 1))) := by
          have aux : ∀ (l : List Nat), (∀ x ∈ l, popCount n x = m + 1) →
              (l.map (fun x => fact (popCount n x) * fact (n - popCount n x))).sum =
              l.length * (fact (m + 1) * fact (n - (m + 1))) := by
            intro l hl; induction l with
            | nil => simp
            | cons a as iha =>
              simp only [List.map_cons, List.sum_cons, List.length_cons, hl a List.mem_cons_self,
                iha (fun b hb => hl b (List.mem_cons_of_mem a hb)), Nat.add_mul, Nat.one_mul]; omega
          exact aux Top (fun x hx => (hTop_ok x hx).2)
        have hweight_sh : (Sh.map (fun x => fact (popCount n x) * fact (n - popCount n x))).sum =
            Sh.length * (fact m * fact (n - m)) := by
          have aux : ∀ (l : List Nat), (∀ x ∈ l, popCount n x = m) →
              (l.map (fun x => fact (popCount n x) * fact (n - popCount n x))).sum =
              l.length * (fact m * fact (n - m)) := by
            intro l hl; induction l with
            | nil => simp
            | cons a as iha =>
              simp only [List.map_cons, List.sum_cons, List.length_cons, hl a List.mem_cons_self,
                iha (fun b hb => hl b (List.mem_cons_of_mem a hb)), Nat.add_mul, Nat.one_mul]; omega
          exact aux Sh (fun x hx => by
            obtain ⟨_, z, hzT, _, hp⟩ := (lowerShadow_mem_iff n Top x).mp hx
            have := (hTop_ok z hzT).2; omega)
        have htop_le_sh : Top.length * (fact (m + 1) * fact (n - (m + 1))) ≤
                          Sh.length * (fact m * fact (n - m)) := by
          have hf1 : fact (m + 1) = (m + 1) * fact m := rfl
          have hf2 : fact (n - m) = (n - (m + 1) + 1) * fact (n - (m + 1)) := by
            rw [show n - m = (n - (m + 1)) + 1 by omega]; rfl
          rw [hf1, hf2]
          calc Top.length * ((m + 1) * fact m * fact (n - (m + 1)))
              = ((m + 1) * Top.length) * (fact m * fact (n - (m + 1))) := by ac_rfl
            _ ≤ ((n - (m + 1) + 1) * Sh.length) * (fact m * fact (n - (m + 1))) :=
                Nat.mul_le_mul_right _ hsh
            _ = Sh.length * (fact m * ((n - (m + 1) + 1) * fact (n - (m + 1)))) := by ac_rfl
        have hsplit_B : (B.map (fun x => fact (popCount n x) * fact (n - popCount n x))).sum =
            (Bot.map (fun x => fact (popCount n x) * fact (n - popCount n x))).sum +
            (Top.map (fun x => fact (popCount n x) * fact (n - popCount n x))).sum := by
          have aux : ∀ (l : List Nat) (f : Nat → Nat) (p : Nat → Bool),
              (l.map f).sum = ((l.filter (fun x => !p x)).map f).sum + ((l.filter p).map f).sum := by
            intro l f p; induction l with
            | nil => simp
            | cons a as iha =>
              simp only [List.map_cons, List.sum_cons, List.filter_cons]
              cases p a <;> simp [iha] <;> omega
          exact aux B _ (fun x => popCount n x == m + 1)
        rw [hsplit_B, hweight_top]
        rw [List.map_append, List.sum_append, hweight_sh] at hih
        omega
      · exact ih B hB_nd hB_bnd hB_ac (fun x hx => by
          have := popCount_lt_le (hB_bnd x hx); omega)
  exact aux n A hA_nd hA_bnd hA_ac (fun x hx => popCount_lt_le (hA_bnd x hx))

end M2ExactRamsey
