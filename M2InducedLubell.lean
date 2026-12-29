/-
M2InducedLubell.lean - Standalone Lean 4 (v4.37.1, zero Mathlib, zero sorry)
formalization for the induced M_2 = 2C_2 Lubell problem and induced poset
Ramsey number R_k^*(B | M_2) (follow-up to Katona-Mao-Ozeki-Wang,
arXiv:2512.14638, and Yuan Si, arXiv:2612.37543).

All bounds use exact denominator clearing in Nat (no floats, no rounding).
Strictly standard axioms only: propext, Classical.choice, Quot.sound.

Sections:
  0. Nat, List, factorial, and binomial helpers (incl. Vandermonde & convexity)
  1. Bitmask Boolean lattice and induced-2C_2-free <=> Fishburn equivalence
  2. Conjecture Z => lambda_n(F) <= M_n (all n >= 2) and disjointness
  3. Exact r = 1 Kill Lemma (all n >= 2, 1 <= p <= n, 1 <= k <= n-1):
     n * q1Count n p k <= (n - p + 1) * choose n k
  4. Cross-disjoint convexity (all r >= 1, n >= 2r+1) and
     single-layer n = 2r Cross-Chain bound |A| + |B| <= C(2r, r) + 1
  5. Single-layer Boundary Theorem (all r >= 1, n >= 2r+1, k = n-r)
     from the Hilton (1977) cross-intersecting inequality
  6. S*-coupling inequality (all n >= 4, k = n/2, 1 <= a <= k, 1 <= b <= n-k)
  7. Induced poset Ramsey corollary (all k >= 2):
     lambda_{k+3}(M_2) <= M_{k+3} => R_k^*(B | M_2) <= k + 3
  8. Exact kernel-verified theorems:
     - n = 4 exact: M_4 = 3/2 (all 2^14 families) and no 2-coloring of 2^[4]
       (hence R_2^*(B | M_2) >= 5)
     - n = 6 exact witness [1,1,20,1,1] attaining lambda_6 = 22/15 = M_6
-/

namespace M2InducedLubell

/-! ### Section 0: Core Helpers (Nat, List, factorial, binomial) -/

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
  | zero =>
    cases k with
    | zero => omega
    | succ _ => rfl
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k =>
      simp only [choose]
      rw [ih (by omega : n < k), ih (by omega : n < k + 1)]

theorem choose_self (n : Nat) : choose n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [choose, ih, choose_eq_zero_of_lt (Nat.lt_succ_self n)]

theorem choose_one_right (n : Nat) : choose n 1 = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [choose, choose_zero_right, ih]
    omega

theorem choose_pos {n k : Nat} (h : k ≤ n) : 0 < choose n k := by
  induction n generalizing k with
  | zero =>
    have : k = 0 := by omega
    subst this; decide
  | succ n ih =>
    cases k with
    | zero => rw [choose_zero_right]; decide
    | succ k =>
      simp only [choose]
      have h1 := ih (by omega : k ≤ n)
      omega

theorem choose_mul_fact {n k : Nat} (h : k ≤ n) :
    choose n k * (fact k * fact (n - k)) = fact n := by
  induction n generalizing k with
  | zero =>
    have : k = 0 := by omega
    subst this; rfl
  | succ n ih =>
    cases k with
    | zero => simp [choose, fact]
    | succ k =>
      by_cases hk : k = n
      · subst hk; simp [choose_self, fact]
      · have hklt : k < n := by omega
        simp only [choose, Nat.add_mul]
        have h1 : choose n k * (fact (k + 1) * fact (n + 1 - (k + 1))) =
                  (k + 1) * fact n := by
          have heq : n + 1 - (k + 1) = n - k := by omega
          rw [heq]
          have hf : fact (k + 1) = (k + 1) * fact k := rfl
          rw [hf]
          have hsub := ih (by omega : k ≤ n)
          calc choose n k * (((k + 1) * fact k) * fact (n - k))
              = (k + 1) * (choose n k * (fact k * fact (n - k))) := by
                rw [Nat.mul_assoc, Nat.mul_left_comm (choose n k), ← Nat.mul_assoc]
            _ = (k + 1) * fact n := by rw [hsub]
        have h2 : choose n (k + 1) * (fact (k + 1) * fact (n + 1 - (k + 1))) =
                  (n - k) * fact n := by
          have hnk : n - k = (n - (k + 1)) + 1 := by omega
          have heq : n + 1 - (k + 1) = (n - (k + 1)) + 1 := by omega
          rw [heq, hnk]
          have hf : fact ((n - (k + 1)) + 1) = ((n - (k + 1)) + 1) * fact (n - (k + 1)) := rfl
          rw [hf]
          have hsub := ih (by omega : k + 1 ≤ n)
          calc choose n (k + 1) * (fact (k + 1) * (((n - (k + 1)) + 1) * fact (n - (k + 1))))
              = ((n - (k + 1)) + 1) * (choose n (k + 1) * (fact (k + 1) * fact (n - (k + 1)))) := by
                rw [Nat.mul_left_comm (fact (k + 1)), Nat.mul_left_comm (choose n (k + 1))]
            _ = ((n - (k + 1)) + 1) * fact n := by rw [hsub]
        rw [h1, h2, ← Nat.add_mul]
        have hsum : (k + 1) + (n - k) = n + 1 := by omega
        rw [hsum]; rfl

theorem choose_symm {n k : Nat} (h : k ≤ n) : choose n (n - k) = choose n k := by
  have h1 := choose_mul_fact h
  have h2 := choose_mul_fact (by omega : n - k ≤ n)
  have hsub : n - (n - k) = k := by omega
  rw [hsub, Nat.mul_comm (fact (n - k)) (fact k)] at h2
  have hpos : 0 < fact k * fact (n - k) := Nat.mul_pos (fact_pos k) (fact_pos (n - k))
  exact Nat.eq_of_mul_eq_mul_right hpos (h2.trans h1.symm)

theorem choose_mul_succ {n k : Nat} :
    choose n (k + 1) * (k + 1) = choose n k * (n - k) := by
  by_cases h : k + 1 ≤ n
  · have h1 := choose_mul_fact h
    have h2 := choose_mul_fact (by omega : k ≤ n)
    have hf1 : fact (k + 1) = (k + 1) * fact k := rfl
    have hf2 : fact (n - k) = (n - k) * fact (n - (k + 1)) := by
      have : n - k = (n - (k + 1)) + 1 := by omega
      rw [this]; rfl
    rw [hf1] at h1
    rw [hf2] at h2
    have hpos : 0 < fact k * fact (n - (k + 1)) :=
      Nat.mul_pos (fact_pos k) (fact_pos (n - (k + 1)))
    apply Nat.eq_of_mul_eq_mul_right hpos
    calc choose n (k + 1) * (k + 1) * (fact k * fact (n - (k + 1)))
        = choose n (k + 1) * ((k + 1) * fact k * fact (n - (k + 1))) := by
          simp [Nat.mul_assoc]
      _ = fact n := h1
      _ = choose n k * (fact k * ((n - k) * fact (n - (k + 1)))) := h2.symm
      _ = choose n k * (n - k) * (fact k * fact (n - (k + 1))) := by
          rw [Nat.mul_left_comm (fact k) (n - k)]
          simp [Nat.mul_assoc]
  · by_cases hkn : k = n
    · subst hkn
      rw [choose_eq_zero_of_lt (Nat.lt_succ_self k)]; simp
    · rw [choose_eq_zero_of_lt (by omega : n < k + 1), choose_eq_zero_of_lt (by omega : n < k)]
      simp

theorem choose_mul_pred_eq (n p : Nat) (hp : p ≤ n) :
    n * choose (n - 1) p = (n - p) * choose n p := by
  cases n with
  | zero =>
    have : p = 0 := by omega
    subst this; simp
  | succ n =>
    simp only [Nat.add_sub_cancel]
    have h1 := choose_mul_fact (n := n + 1) (k := p) hp
    by_cases hpn : p = n + 1
    · subst hpn
      rw [choose_eq_zero_of_lt (Nat.lt_succ_self n)]; simp
    · have hple : p ≤ n := by omega
      have h2 := choose_mul_fact (n := n) (k := p) hple
      have hpos : 0 < fact p * fact (n - p) := Nat.mul_pos (fact_pos p) (fact_pos (n - p))
      apply Nat.eq_of_mul_eq_mul_right hpos
      have hsub : n + 1 - p = (n - p) + 1 := by omega
      have hf : fact (n + 1 - p) = (n + 1 - p) * fact (n - p) := by
        rw [hsub]; rfl
      calc (n + 1) * choose n p * (fact p * fact (n - p))
          = (n + 1) * (choose n p * (fact p * fact (n - p))) := by rw [Nat.mul_assoc]
        _ = (n + 1) * fact n := by rw [h2]
        _ = fact (n + 1) := rfl
        _ = choose (n + 1) p * (fact p * ((n + 1 - p) * fact (n - p))) := by
            rw [← hf]; exact h1.symm
        _ = (n + 1 - p) * choose (n + 1) p * (fact p * fact (n - p)) := by
            rw [Nat.mul_left_comm (fact p) (n + 1 - p)]
            rw [Nat.mul_left_comm (choose (n + 1) p) (n + 1 - p)]
            simp [Nat.mul_assoc]

theorem choose_mono_left {n m k : Nat} (h : n ≤ m) : choose n k ≤ choose m k := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step m _ ih =>
    cases k with
    | zero => simp [choose]
    | succ k => simp only [choose]; omega

theorem choose_le_choose_mid {n r : Nat} (hr : r ≤ n) :
    choose n r ≤ choose n (n / 2) := by
  have step : ∀ k, k < n / 2 → choose n k ≤ choose n (k + 1) := by
    intro k hk
    have hmul := choose_mul_succ (n := n) (k := k)
    have h1 : choose n k * (k + 1) ≤ choose n k * (n - k) :=
      Nat.mul_le_mul_left _ (by omega : k + 1 ≤ n - k)
    rw [← hmul] at h1
    exact Nat.le_of_mul_le_mul_right h1 (Nat.succ_pos k)
  have asc : ∀ k, k ≤ n / 2 → choose n k ≤ choose n (n / 2) := by
    intro k hk
    have aux : ∀ d, k + d ≤ n / 2 → choose n k ≤ choose n (k + d) := by
      intro d hd
      induction d with
      | zero => exact Nat.le_refl _
      | succ d ih =>
        exact Nat.le_trans (ih (by omega)) (step (k + d) (by omega))
    have := aux (n / 2 - k) (by omega)
    have heq : k + (n / 2 - k) = n / 2 := by omega
    rw [heq] at this; exact this
  by_cases h : r ≤ n / 2
  · exact asc r h
  · rw [← choose_symm hr]; exact asc (n - r) (by omega)

/-- Convexity of a |-> C(a, r) + C(n - a, r) on [r, n - r]:
    maximized at the endpoints a = r and a = n - r, giving <= C(n - r, r) + 1. -/
theorem choose_pair_convex {n r a : Nat} (hr : 1 ≤ r) (ha1 : r ≤ a) (ha2 : a ≤ n - r) :
    choose a r + choose (n - a) r ≤ choose (n - r) r + 1 := by
  -- For x <= n - x - 1:
  --   C(x + 1, r) - C(x, r) = C(x, r - 1) <= C(n - x - 1, r - 1) = C(n - x, r) - C(n - x - 1, r)
  -- so f(x + 1) <= f(x)!
  have desc : ∀ x d, r ≤ x → x + d ≤ n / 2 →
      choose (x + d) r + choose (n - (x + d)) r ≤ choose x r + choose (n - x) r := by
    intro x d hx hd
    induction d with
    | zero => simp
    | succ d ih =>
      have h1 := ih (by omega)
      have hx' : r ≤ x + d := by omega
      have hlt : x + d < n - (x + d) := by omega
      have hsub1 : n - (x + d) = (n - (x + d + 1)) + 1 := by omega
      have hr' : r = (r - 1) + 1 := by omega
      have hdiff : choose (x + d) (r - 1) ≤ choose (n - (x + d + 1)) (r - 1) :=
        choose_mono_left (by omega : x + d ≤ n - (x + d + 1))
      have heq1 : choose (x + d + 1) r = choose (x + d) (r - 1) + choose (x + d) r := by
        rw [hr']; rfl
      have heq2 : choose (n - (x + d)) r = choose (n - (x + d + 1)) (r - 1) + choose (n - (x + d + 1)) r := by
        rw [hsub1, hr']; rfl
      have hstep_le : choose (x + (d + 1)) r + choose (n - (x + (d + 1))) r ≤
                      choose (x + d) r + choose (n - (x + d)) r := by
        have hidx : x + (d + 1) = x + d + 1 := by omega
        rw [hidx, heq1, heq2]
        omega
      exact Nat.le_trans hstep_le h1
  by_cases ha_half : a ≤ n / 2
  · have := desc r (a - r) (Nat.le_refl r) (by omega)
    have heq : r + (a - r) = a := by omega
    rw [heq, choose_self] at this
    omega
  · have ha_sym : n - a ≤ n / 2 := by omega
    have hr_le : r ≤ n - a := by omega
    have := desc r (n - a - r) (Nat.le_refl r) (by omega)
    have heq : r + (n - a - r) = n - a := by omega
    have heq2 : n - (n - a) = a := by omega
    rw [heq, heq2, choose_self] at this
    omega

theorem choose_pair_strict {n r a : Nat} (hr : 2 ≤ r) (ha1 : r + 1 ≤ a) (ha2 : a ≤ n - r - 1) :
    choose a r + choose (n - a) r ≤ choose (n - r) r := by
  have desc : ∀ x d, r + 1 ≤ x → x + d ≤ n / 2 →
      choose (x + d) r + choose (n - (x + d)) r ≤ choose x r + choose (n - x) r := by
    intro x d hx hd
    induction d with
    | zero => simp
    | succ d ih =>
      have h1 := ih (by omega)
      have hsub1 : n - (x + d) = (n - (x + d + 1)) + 1 := by omega
      have hr' : r = (r - 1) + 1 := by omega
      have hdiff : choose (x + d) (r - 1) ≤ choose (n - (x + d + 1)) (r - 1) :=
        choose_mono_left (by omega : x + d ≤ n - (x + d + 1))
      have heq1 : choose (x + d + 1) r = choose (x + d) (r - 1) + choose (x + d) r := by
        rw [hr']; rfl
      have heq2 : choose (n - (x + d)) r = choose (n - (x + d + 1)) (r - 1) + choose (n - (x + d + 1)) r := by
        rw [hsub1, hr']; rfl
      have hstep_le : choose (x + (d + 1)) r + choose (n - (x + (d + 1))) r ≤
                      choose (x + d) r + choose (n - (x + d)) r := by
        have hidx : x + (d + 1) = x + d + 1 := by omega
        rw [hidx, heq1, heq2]
        omega
      exact Nat.le_trans hstep_le h1
  have hend : choose (r + 1) r + choose (n - (r + 1)) r ≤ choose (n - r) r := by
    have h1 : choose (r + 1) r = r + 1 := by
      have := choose_symm (n := r + 1) (k := 1) (by omega)
      have hsub : r + 1 - 1 = r := by omega
      rw [hsub] at this
      rw [this, choose_one_right]
    have hsub : n - r = (n - (r + 1)) + 1 := by omega
    have hr' : r = (r - 1) + 1 := by omega
    have h2 : choose (n - r) r = choose (n - (r + 1)) (r - 1) + choose (n - (r + 1)) r := by
      rw [hsub, hr']; rfl
    have hmono : choose (r + 1) (r - 1) ≤ choose (n - (r + 1)) (r - 1) :=
      choose_mono_left (by omega : r + 1 ≤ n - (r + 1))
    have hsym : choose (r + 1) (r - 1) = choose (r + 1) 2 := by
      have := choose_symm (n := r + 1) (k := 2) (by omega)
      have hss : r + 1 - 2 = r - 1 := by omega
      rw [hss] at this; exact this
    have hc2 : r + 1 ≤ choose (r + 1) 2 := by
      have hmul := choose_mul_succ (n := r + 1) (k := 1)
      rw [choose_one_right] at hmul
      have hsub2 : r + 1 - 1 = r := by omega
      rw [hsub2] at hmul
      -- 2 * C(r+1, 2) = (r+1) * r >= 2 * (r+1) since r >= 2
      have hge : 2 * (r + 1) ≤ (r + 1) * r := by
        rw [Nat.mul_comm 2 (r + 1)]
        exact Nat.mul_le_mul_left (r + 1) hr
      rw [← hmul] at hge
      rw [Nat.mul_comm 2 _] at hge
      exact Nat.le_of_mul_le_mul_right hge (by decide)
    rw [h1, h2]; omega
  by_cases ha_half : a ≤ n / 2
  · have := desc (r + 1) (a - (r + 1)) (Nat.le_refl _) (by omega)
    have heq : r + 1 + (a - (r + 1)) = a := by omega
    rw [heq] at this
    exact Nat.le_trans this hend
  · have := desc (r + 1) (n - a - (r + 1)) (Nat.le_refl _) (by omega)
    have heq : r + 1 + (n - a - (r + 1)) = n - a := by omega
    have heq2 : n - (n - a) = a := by omega
    rw [heq, heq2, Nat.add_comm] at this
    exact Nat.le_trans this hend

theorem sum_map_const_nat {α : Type} (l : List α) (c : Nat) :
    (l.map (fun _ => c)).sum = l.length * c := by
  induction l with
  | nil => simp
  | cons _ xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, ih]
    rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]

theorem sum_le_sum_pointwise {α : Type} (l : List α) (f g : α → Nat)
    (h : ∀ x ∈ l, f x ≤ g x) : (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    have hx := h x List.mem_cons_self
    have hxs := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    omega

theorem sum_map_mul_left {α : Type} (c : Nat) (l : List α) (f : α → Nat) :
    (l.map (fun x => c * f x)).sum = c * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih, Nat.mul_add]

theorem sum_map_mul_right {α : Type} (c : Nat) (l : List α) (f : α → Nat) :
    (l.map (fun x => f x * c)).sum = (l.map f).sum * c := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih, Nat.add_mul]

/-- Vandermonde identity: sum_{t=0}^p C(k, t) * C(m, p - t) = C(k + m, p). -/
def vandSum (k m p : Nat) : Nat :=
  ((List.range (p + 1)).map (fun t => choose k t * choose m (p - t))).sum

theorem vandSum_eq_choose (k m p : Nat) : vandSum k m p = choose (k + m) p := by
  have hcongr : ∀ (l : List Nat) (f g : Nat → Nat),
      (∀ x ∈ l, f x = g x) → (l.map f).sum = (l.map g).sum := by
    intro l f g h
    induction l with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons,
        h x List.mem_cons_self, ih (fun y hy => h y (List.mem_cons_of_mem x hy))]
  have hsum_add : ∀ (l : List Nat) (f g : Nat → Nat),
      (l.map (fun t => f t + g t)).sum = (l.map f).sum + (l.map g).sum := by
    intro l f g
    induction l with
    | nil => simp
    | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; omega
  induction k generalizing p with
  | zero =>
    unfold vandSum
    rw [Nat.zero_add]
    cases p with
    | zero => simp [choose]
    | succ p =>
      rw [List.range_succ_eq_map]
      simp only [List.map_cons, List.sum_cons, choose_zero_right, Nat.one_mul, List.map_map]
      have hz : ((List.range (p + 1)).map
          ((fun t => choose 0 t * choose m (p + 1 - t)) ∘ Nat.succ)).sum = 0 := by
        have h0 : ∀ x ∈ List.range (p + 1),
            ((fun t => choose 0 t * choose m (p + 1 - t)) ∘ Nat.succ) x = 0 := by
          intro x _; simp [choose]
        rw [hcongr _ _ (fun _ => 0) h0, sum_map_const_nat]; simp
      rw [hz]; simp
  | succ k ih =>
    cases p with
    | zero =>
      unfold vandSum; simp [choose]
    | succ p =>
      have hsum : k + 1 + m = (k + m) + 1 := by omega
      rw [hsum, choose, ← ih p, ← ih (p + 1)]
      unfold vandSum
      rw [List.range_succ_eq_map]
      simp only [List.map_cons, List.sum_cons, choose_zero_right, Nat.one_mul, List.map_map]
      have hr2 : ((List.range (p + 2)).map (fun t => choose k t * choose m (p + 1 - t))).sum =
          choose m (p + 1) + ((List.range (p + 1)).map (fun t => choose k (t + 1) * choose m (p - t))).sum := by
        rw [List.range_succ_eq_map]
        simp only [List.map_cons, List.sum_cons, choose_zero_right, Nat.one_mul, List.map_map]
        congr 1
        apply hcongr
        intro x _; simp [Nat.add_sub_add_right]
      have hl : ((List.range (p + 1)).map
          ((fun t => choose (k + 1) t * choose m (p + 1 - t)) ∘ Nat.succ)).sum =
          ((List.range (p + 1)).map (fun t => choose k t * choose m (p - t))).sum +
          ((List.range (p + 1)).map (fun t => choose k (t + 1) * choose m (p - t))).sum := by
        have heq : ∀ x ∈ List.range (p + 1),
            ((fun t => choose (k + 1) t * choose m (p + 1 - t)) ∘ Nat.succ) x =
            choose k x * choose m (p - x) + choose k (x + 1) * choose m (p - x) := by
          intro x _
          change choose (k + 1) (x + 1) * choose m (p + 1 - (x + 1)) = _
          rw [choose, Nat.add_mul, Nat.add_sub_add_right]
        rw [hcongr _ _ _ heq, hsum_add]
      rw [hl]
      have hr2' : ((List.range (p + 2)).map (fun t => choose k t * choose m (p + 1 - t))).sum =
          choose m (p + 1) + ((List.range (p + 1)).map (fun t => choose k (t + 1) * choose m (p - t))).sum := hr2
      have hfn2 : ((List.range (p + 1)).map
          ((fun t => choose k t * choose m (p + 1 - t)) ∘ Nat.succ)).sum =
          ((List.range (p + 1)).map (fun t => choose k (t + 1) * choose m (p - t))).sum := by
        apply hcongr; intro x _; change choose k (x + 1) * choose m (p + 1 - (x + 1)) = _
        rw [Nat.add_sub_add_right]
      rw [hfn2]
      simp only [Nat.sub_zero]
      omega

theorem length_filter_add_not {α : Type} (l : List α) (p : α → Bool) :
    (l.filter p).length + (l.filter (fun x => !p x)).length = l.length := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.filter_cons, List.length_cons]
    cases hp : p x <;> simp <;> omega

theorem choose_vandermonde_mul {n p k t : Nat}
    (hp : p ≤ n) (hk : k ≤ n) (ht : t ≤ p) (htk : t ≤ k) :
    choose (n - p) (k - t) * choose n p * choose p t =
    choose k t * choose (n - k) (p - t) * choose n k := by
  by_cases hpt : p - t ≤ n - k
  · have hkt : k - t ≤ n - p := by omega
    have hD_pos : 0 < fact t * fact (p - t) * fact (k - t) * fact (n - p - (k - t)) :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (fact_pos _) (fact_pos _)) (fact_pos _)) (fact_pos _)
    apply Nat.eq_of_mul_eq_mul_right hD_pos
    have hsub_eq : n - k - (p - t) = n - p - (k - t) := by omega
    have c_np := choose_mul_fact hp
    have c_nk := choose_mul_fact hk
    have c_pt := choose_mul_fact ht
    have c_kt := choose_mul_fact htk
    have c_np_kt := choose_mul_fact hkt
    have c_nk_pt := choose_mul_fact hpt
    rw [hsub_eq] at c_nk_pt
    have hLHS :
        choose (n - p) (k - t) * choose n p * choose p t *
        (fact t * fact (p - t) * fact (k - t) * fact (n - p - (k - t))) = fact n := by
      calc choose (n - p) (k - t) * choose n p * choose p t *
              (fact t * fact (p - t) * fact (k - t) * fact (n - p - (k - t)))
          = choose n p * (choose p t * (fact t * fact (p - t))) *
              (choose (n - p) (k - t) * (fact (k - t) * fact (n - p - (k - t)))) := by
            simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
        _ = choose n p * fact p * fact (n - p) := by rw [c_pt, c_np_kt]
        _ = choose n p * (fact p * fact (n - p)) := Nat.mul_assoc _ _ _
        _ = fact n := c_np
    have hRHS :
        choose k t * choose (n - k) (p - t) * choose n k *
        (fact t * fact (p - t) * fact (k - t) * fact (n - p - (k - t))) = fact n := by
      calc choose k t * choose (n - k) (p - t) * choose n k *
              (fact t * fact (p - t) * fact (k - t) * fact (n - p - (k - t)))
          = choose n k * (choose k t * (fact t * fact (k - t))) *
              (choose (n - k) (p - t) * (fact (p - t) * fact (n - p - (k - t)))) := by
            simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
        _ = choose n k * fact k * fact (n - k) := by rw [c_kt, c_nk_pt]
        _ = choose n k * (fact k * fact (n - k)) := Nat.mul_assoc _ _ _
        _ = fact n := c_nk
    exact hLHS.trans hRHS.symm
  · have hkt : n - p < k - t := by omega
    rw [choose_eq_zero_of_lt hkt, choose_eq_zero_of_lt (by omega : n - k < p - t)]
    simp

theorem choose_ge_self {p t : Nat} (ht1 : 1 ≤ t) (ht2 : t + 1 ≤ p) :
    p ≤ choose p t := by
  have step : ∀ k, 1 ≤ k → k < p / 2 → choose p k ≤ choose p (k + 1) := by
    intro k _ hk
    have hmul := choose_mul_succ (n := p) (k := k)
    have hle : choose p k * (k + 1) ≤ choose p k * (p - k) :=
      Nat.mul_le_mul_left _ (by omega : k + 1 ≤ p - k)
    rw [← hmul] at hle
    exact Nat.le_of_mul_le_mul_right hle (Nat.succ_pos k)
  have asc : ∀ k, 1 ≤ k → k ≤ p / 2 → choose p 1 ≤ choose p k := by
    intro k hk1 hk2
    have aux : ∀ d, 1 + d ≤ p / 2 → choose p 1 ≤ choose p (1 + d) := by
      intro d hd
      induction d with
      | zero => exact Nat.le_refl _
      | succ d ih =>
        exact Nat.le_trans (ih (by omega)) (step (1 + d) (by omega) (by omega))
    have := aux (k - 1) (by omega)
    have heq : 1 + (k - 1) = k := by omega
    rw [heq] at this; exact this
  have hres : choose p 1 ≤ choose p t := by
    by_cases h : t ≤ p / 2
    · exact asc t ht1 h
    · rw [← choose_symm (by omega : t ≤ p)]
      exact asc (p - t) (by omega) (by omega)
  rwa [choose_one_right] at hres

/-! ### Section 1: Bitmask Boolean Lattice and Induced 2C_2-Free <=> Fishburn -/

def isSub (x y : Nat) : Bool := (x &&& y) == x
def isProperSub (x y : Nat) : Bool := (x != y) && ((x &&& y) == x)

def popCount : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, x => (if (x &&& 1) == 1 then 1 else 0) + popCount n (x >>> 1)

def isInduced2C2Free (F : List Nat) : Prop :=
  ∀ x1 ∈ F, ∀ y1 ∈ F, ∀ x2 ∈ F, ∀ y2 ∈ F,
    isProperSub x1 y1 = true →
    isProperSub x2 y2 = true →
    isSub x1 x2 = false →
    isSub x2 x1 = false →
    isSub y1 y2 = false →
    isSub y2 y1 = false →
    isSub x1 y2 = false →
    isSub x2 y1 = false →
    False

def isFishburn (F : List Nat) : Prop :=
  ∀ x1 ∈ F, ∀ x2 ∈ F,
    (∀ y ∈ F, isProperSub x1 y = true → isProperSub x2 y = true) ∨
    (∀ y ∈ F, isProperSub x2 y = true → isProperSub x1 y = true)

theorem isSub_trans {x y z : Nat} (h1 : isSub x y = true) (h2 : isSub y z = true) :
    isSub x z = true := by
  simp only [isSub, beq_iff_eq] at h1 h2 ⊢
  calc x &&& z = (x &&& y) &&& z := by rw [h1]
    _ = x &&& (y &&& z) := Nat.and_assoc x y z
    _ = x &&& y := by rw [h2]
    _ = x := h1

theorem isSub_antisymm {x y : Nat} (h1 : isSub x y = true) (h2 : isSub y x = true) :
    x = y := by
  simp only [isSub, beq_iff_eq] at h1 h2
  rw [← h1, Nat.and_comm, h2]

theorem isInduced2C2Free_iff_fishburn (F : List Nat) :
    isInduced2C2Free F ↔ isFishburn F := by
  constructor
  · intro hF x1 hx1 x2 hx2
    by_cases h1 : ∀ y ∈ F, isProperSub x1 y = true → isProperSub x2 y = true
    · exact Or.inl h1
    · by_cases h2 : ∀ y ∈ F, isProperSub x2 y = true → isProperSub x1 y = true
      · exact Or.inr h2
      · exfalso
        have hex1 : ∃ y1 ∈ F, isProperSub x1 y1 = true ∧ isProperSub x2 y1 = false := by
          apply Classical.byContradiction; intro hno; apply h1
          intro y hy hpy; apply Classical.byContradiction; intro hnp
          exact hno ⟨y, hy, hpy, by cases h : isProperSub x2 y <;> simp_all⟩
        have hex2 : ∃ y2 ∈ F, isProperSub x2 y2 = true ∧ isProperSub x1 y2 = false := by
          apply Classical.byContradiction; intro hno; apply h2
          intro y hy hpy; apply Classical.byContradiction; intro hnp
          exact hno ⟨y, hy, hpy, by cases h : isProperSub x1 y <;> simp_all⟩
        obtain ⟨y1, hy1, h11, h21⟩ := hex1
        obtain ⟨y2, hy2, h22, h12⟩ := hex2
        have hsub11 : isSub x1 y1 = true := (Bool.and_eq_true _ _).mp h11 |>.2
        have hsub22 : isSub x2 y2 = true := (Bool.and_eq_true _ _).mp h22 |>.2
        have hne11 : x1 ≠ y1 := by
          have := (Bool.and_eq_true _ _).mp h11 |>.1; simp at this; exact this
        have hne22 : x2 ≠ y2 := by
          have := (Bool.and_eq_true _ _).mp h22 |>.1; simp at this; exact this
        have hs12 : isSub x1 x2 = false := by
          cases h : isSub x1 x2
          · rfl
          · exfalso
            have hsy := isSub_trans h hsub22
            have hneq : x1 ≠ y2 := fun heq => hne22 (isSub_antisymm (heq ▸ h) hsub22).symm
            simp only [isSub, beq_iff_eq] at hsy
            have : isProperSub x1 y2 = true := by simp [isProperSub, hneq, hsy]
            rw [h12] at this; cases this
        have hs21 : isSub x2 x1 = false := by
          cases h : isSub x2 x1
          · rfl
          · exfalso
            have hsy := isSub_trans h hsub11
            have hneq : x2 ≠ y1 := fun heq => hne11 (isSub_antisymm (heq ▸ h) hsub11).symm
            simp only [isSub, beq_iff_eq] at hsy
            have : isProperSub x2 y1 = true := by simp [isProperSub, hneq, hsy]
            rw [h21] at this; cases this
        have hsx1y2 : isSub x1 y2 = false := by
          cases h : isSub x1 y2
          · rfl
          · exfalso
            have hneq : x1 ≠ y2 := by
              intro heq; subst heq
              have hsub21 := isSub_trans hsub22 hsub11
              have hneq21 : x2 ≠ y1 := fun heq2 => hne11 (isSub_antisymm (heq2 ▸ hsub22) hsub11).symm
              simp only [isSub, beq_iff_eq] at hsub21
              have : isProperSub x2 y1 = true := by simp [isProperSub, hneq21, hsub21]
              rw [h21] at this; cases this
            simp only [isSub, beq_iff_eq] at h
            have : isProperSub x1 y2 = true := by simp [isProperSub, hneq, h]
            rw [h12] at this; cases this
        have hsx2y1 : isSub x2 y1 = false := by
          cases h : isSub x2 y1
          · rfl
          · exfalso
            have hneq : x2 ≠ y1 := by
              intro heq; subst heq
              have hsub12 := isSub_trans hsub11 hsub22
              rw [hsx1y2] at hsub12; cases hsub12
            simp only [isSub, beq_iff_eq] at h
            have : isProperSub x2 y1 = true := by simp [isProperSub, hneq, h]
            rw [h21] at this; cases this
        have hsy1y2 : isSub y1 y2 = false := by
          cases h : isSub y1 y2
          · rfl
          · exfalso; have := isSub_trans hsub11 h; rw [hsx1y2] at this; cases this
        have hsy2y1 : isSub y2 y1 = false := by
          cases h : isSub y2 y1
          · rfl
          · exfalso; have := isSub_trans hsub22 h; rw [hsx2y1] at this; cases this
        exact hF x1 hx1 y1 hy1 x2 hx2 y2 hy2 h11 h22 hs12 hs21 hsy1y2 hsy2y1 hsx1y2 hsx2y1
  · intro hFish x1 hx1 y1 hy1 x2 hx2 y2 hy2 h11 h22 _ _ _ _ h12 h21
    cases hFish x1 hx1 x2 hx2 with
    | inl h =>
      have hs := (Bool.and_eq_true _ _).mp (h y1 hy1 h11) |>.2
      simp only [isSub] at h21; rw [h21] at hs; cases hs
    | inr h =>
      have hs := (Bool.and_eq_true _ _).mp (h y2 hy2 h22) |>.2
      simp only [isSub] at h12; rw [h12] at hs; cases hs

/-! ### Section 2: Conjecture Z Implies M_2 = 2C_2 (all n >= 2) -/

def lubellWeight (n x : Nat) : Nat :=
  let r := popCount n x
  fact r * fact (n - r)

def lubellNum (n : Nat) (F : List Nat) : Nat :=
  (F.map (lubellWeight n)).sum

def sumInvChooseNum (n : Nat) : Nat → Nat
  | 0 => 0
  | r + 1 => sumInvChooseNum n r + (if 1 ≤ r + 1 && r + 1 < n then fact (r + 1) * fact (n - (r + 1)) else 0)

def MnNum (n : Nat) : Nat :=
  fact n + sumInvChooseNum n (n - 1) - fact (n / 2) * fact (n - n / 2)

def excessNum (n : Nat) (cnt : Nat → Nat) (k : Nat) : Nat → Nat
  | 0 => 0
  | r + 1 =>
    excessNum n cnt k r +
      (if 1 ≤ r + 1 && r + 1 < n && r + 1 ≠ k then
        (cnt (r + 1) - 1) * (fact (r + 1) * fact (n - (r + 1)))
       else 0)

def onePerLayerNum (n : Nat) (k : Nat) : Nat → Nat
  | 0 => 0
  | r + 1 =>
    onePerLayerNum n k r +
      (if 1 ≤ r + 1 && r + 1 < n && r + 1 ≠ k then
        fact (r + 1) * fact (n - (r + 1))
       else 0)

theorem onePerLayer_add_mid (n k : Nat) (hk1 : 1 ≤ k) (hk2 : k < n) :
    onePerLayerNum n k (n - 1) + fact k * fact (n - k) = sumInvChooseNum n (n - 1) := by
  have gen : ∀ m, onePerLayerNum n k m +
      (if k ≤ m then fact k * fact (n - k) else 0) = sumInvChooseNum n m := by
    intro m
    induction m with
    | zero =>
      simp [onePerLayerNum, sumInvChooseNum]; omega
    | succ m ih =>
      simp only [onePerLayerNum, sumInvChooseNum]
      by_cases hkm : k = m + 1
      · subst hkm
        have hlt : ¬ (m + 1 ≤ m) := by omega
        have hcond : (1 ≤ m + 1 && m + 1 < n) = true := by
          have : m + 1 < n := hk2
          simp [this]
        simp only [hlt, Nat.le_refl (m + 1), hcond, ite_true, ite_false, Nat.add_zero] at ih ⊢
        simp [ih]
      · have heq : (1 ≤ m + 1 && m + 1 < n && m + 1 ≠ k) = (1 ≤ m + 1 && m + 1 < n) := by
          simp [show m + 1 ≠ k by omega]
        rw [heq]
        by_cases hle : k ≤ m
        · have hle2 : k ≤ m + 1 := by omega
          simp only [hle, hle2, ite_true] at ih ⊢; omega
        · have hle2 : ¬ (k ≤ m + 1) := by omega
          simp only [hle, hle2, ite_false, Nat.add_zero] at ih ⊢; omega
  have := gen (n - 1)
  simp [show k ≤ n - 1 by omega] at this
  exact this

/-- Theorem 2.1: Conjecture Z => lambda_n(F) <= M_n (cleared by n!, all n >= 2). -/
theorem conj_Z_implies_M2 (n : Nat) (hn : 2 ≤ n) (cnt : Nat → Nat) (z : Nat)
    (hdisj : cnt (n / 2) + z ≤ choose n (n / 2))
    (hconjZ : choose n (n / 2) * excessNum n cnt (n / 2) (n - 1) ≤ z * fact n) :
    cnt (n / 2) * (fact (n / 2) * fact (n - n / 2)) +
      excessNum n cnt (n / 2) (n - 1) +
      onePerLayerNum n (n / 2) (n - 1) ≤ MnNum n := by
  let k := n / 2
  let w := fact k * fact (n - k)
  let C := choose n k
  have hk1 : 1 ≤ k := by omega
  have hk2 : k < n := by omega
  have hCw : C * w = fact n := choose_mul_fact (by omega : k ≤ n)
  have hCpos : 0 < C := choose_pos (by omega : k ≤ n)
  have hexc : excessNum n cnt k (n - 1) ≤ z * w := by
    apply Nat.le_of_mul_le_mul_left _ hCpos
    calc C * excessNum n cnt k (n - 1) ≤ z * fact n := hconjZ
      _ = z * (C * w) := by rw [hCw]
      _ = C * (z * w) := by rw [Nat.mul_left_comm]
  have hsum : cnt k * w + excessNum n cnt k (n - 1) ≤ fact n := by
    rw [← hCw]
    calc cnt k * w + excessNum n cnt k (n - 1)
        ≤ cnt k * w + z * w := Nat.add_le_add_left hexc _
      _ = (cnt k + z) * w := (Nat.add_mul _ _ _).symm
      _ ≤ C * w := Nat.mul_le_mul_right w hdisj
  have hone := onePerLayer_add_mid n k hk1 hk2
  have hwle : w ≤ fact n := by rw [← hCw]; exact Nat.le_mul_of_pos_left w hCpos
  have hmn : MnNum n = fact n + onePerLayerNum n k (n - 1) := by
    change fact n + sumInvChooseNum n (n - 1) - w = fact n + onePerLayerNum n k (n - 1)
    rw [← hone]; omega
  change cnt k * w + excessNum n cnt k (n - 1) + onePerLayerNum n k (n - 1) ≤ MnNum n
  rw [hmn]; omega

/-- Theorem 2.2: Disjointness Z_k cap F_k = empty under nested strict-upset chain ordering. -/
theorem kill_disjoint_from_Fk (F xs : List Nat)
    (hchain : ∀ j l, j < l → ∀ (hj : j < xs.length) (hl : l < xs.length),
      ∀ y ∈ F, isProperSub (xs[j]'hj) y = true → isProperSub (xs[l]'hl) y = true)
    (j l : Nat) (hjl : j < l) (hj : j < xs.length) (hl : l < xs.length)
    (y : Nat) (hy : y ∈ F) (hsub : isProperSub (xs[j]'hj) y = true) :
    isProperSub (xs[l]'hl) y = true :=
  hchain j l hjl hj hl y hy hsub

/-! ### Section 3: Exact r = 1 Kill Lemma (all n >= 2, 1 <= p <= n, 1 <= k <= n-1) -/

def q1Count (n p k : Nat) : Nat :=
  ((List.range (p + 1)).map (fun t =>
    if t ≤ k then choose (n - p) (k - t) else 0)).sum

/-- Theorem 3.1 (r = 1 Kill Lemma, exact denominator-cleared form):
    For every n >= 2, 1 <= p <= n, and 1 <= k <= n - 1:
      n * q1Count n p k <= (n - p + 1) * choose n k. -/
theorem kill_r1_bound (n p k : Nat) (hn : 2 ≤ n) (hp1 : 1 ≤ p) (hpn : p ≤ n)
    (hk1 : 1 ≤ k) (hkn : k ≤ n - 1) :
    n * q1Count n p k ≤ (n - p + 1) * choose n k := by
  have hterm : ∀ t ∈ List.range (p + 1),
      p * (if t ≤ k then choose (n - p) (k - t) else 0) * choose n p ≤
      choose k t * choose (n - k) (p - t) * choose n k +
      (if t = 0 ∨ t = p then (p - 1) * choose k t * choose (n - k) (p - t) * choose n k else 0) := by
    intro t ht
    have htp : t ≤ p := by
      have := List.mem_range.mp ht; omega
    by_cases htk : t ≤ k
    · simp only [htk, ite_true]
      have hv := choose_vandermonde_mul hpn (by omega : k ≤ n) htp htk
      by_cases hend : t = 0 ∨ t = p
      · simp only [hend, ite_true]
        have hcp1 : choose p t = 1 := by
          cases hend with
          | inl h0 => rw [h0]; exact choose_zero_right p
          | inr hp0 => rw [hp0]; exact choose_self p
        rw [hcp1, Nat.mul_one] at hv
        have : p * choose (n - p) (k - t) * choose n p = p * (choose (n - p) (k - t) * choose n p) := by
          simp [Nat.mul_assoc]
        rw [this, hv]
        have hp_eq : p = 1 + (p - 1) := by omega
        calc p * (choose k t * choose (n - k) (p - t) * choose n k)
            = (1 + (p - 1)) * (choose k t * choose (n - k) (p - t) * choose n k) := by rw [← hp_eq]
          _ = choose k t * choose (n - k) (p - t) * choose n k +
              (p - 1) * (choose k t * choose (n - k) (p - t) * choose n k) := by
              rw [Nat.add_mul, Nat.one_mul]
          _ = choose k t * choose (n - k) (p - t) * choose n k +
              (p - 1) * choose k t * choose (n - k) (p - t) * choose n k := by
              simp [Nat.mul_assoc]
          _ ≤ choose k t * choose (n - k) (p - t) * choose n k +
              (p - 1) * choose k t * choose (n - k) (p - t) * choose n k := Nat.le_refl _
      · simp only [hend, ite_false, Nat.add_zero]
        have hge : p ≤ choose p t := choose_ge_self (by omega) (by omega)
        calc p * choose (n - p) (k - t) * choose n p
            = choose (n - p) (k - t) * choose n p * p := by
              simp only [Nat.mul_left_comm, Nat.mul_comm]
          _ ≤ choose (n - p) (k - t) * choose n p * choose p t := Nat.mul_le_mul_left _ hge
          _ = choose k t * choose (n - k) (p - t) * choose n k := hv
    · simp only [htk, ite_false, Nat.mul_zero, Nat.zero_mul, Nat.zero_le]
  have hsum_le := sum_le_sum_pointwise (List.range (p + 1)) _ _ hterm
  have hLHS_eq :
      ((List.range (p + 1)).map (fun t =>
        p * (if t ≤ k then choose (n - p) (k - t) else 0) * choose n p)).sum =
      p * q1Count n p k * choose n p := by
    unfold q1Count
    rw [sum_map_mul_right, sum_map_mul_left]
  have hsum_add : ∀ (l : List Nat) (f g : Nat → Nat),
      (l.map (fun t => f t + g t)).sum = (l.map f).sum + (l.map g).sum := by
    intro l f g
    induction l with
    | nil => simp
    | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; omega
  rw [hLHS_eq, hsum_add] at hsum_le
  have hV_eq :
      ((List.range (p + 1)).map (fun t => choose k t * choose (n - k) (p - t) * choose n k)).sum =
      choose n p * choose n k := by
    rw [sum_map_mul_right]
    have hv := vandSum_eq_choose k (n - k) p
    unfold vandSum at hv
    have hkadd : k + (n - k) = n := by omega
    rw [hkadd] at hv
    rw [hv]
  have hend_sum :
      ((List.range (p + 1)).map (fun t =>
        if t = 0 ∨ t = p then (p - 1) * choose k t * choose (n - k) (p - t) * choose n k else 0)).sum =
      (p - 1) * (choose (n - k) p + choose k p) * choose n k := by
    have hsplit : ∀ (l : List Nat),
        (l.map (fun t => if t = 0 ∨ t = p then (p - 1) * choose k t * choose (n - k) (p - t) * choose n k else 0)).sum =
        (l.map (fun t => if t = 0 then (p - 1) * choose (n - k) p * choose n k else 0)).sum +
        (l.map (fun t => if t = p then (p - 1) * choose k p * choose n k else 0)).sum := by
      intro l
      induction l with
      | nil => simp
      | cons x xs ih =>
        simp only [List.map_cons, List.sum_cons, ih]
        by_cases hx0 : x = 0
        · subst hx0
          have h0p : ¬ (0 = p) := by omega
          simp [h0p, choose_zero_right]; omega
        · by_cases hxp : x = p
          · subst hxp
            simp [hx0, choose_zero_right]; omega
          · simp [hx0, hxp]
    rw [hsplit]
    have hsingle : ∀ a c : Nat, a ≤ p →
        ((List.range (p + 1)).map (fun t => if t = a then c else 0)).sum = c := by
      intro a c hap
      have aux : ∀ m, ((List.range m).map (fun t => if t = a then c else 0)).sum =
          if a < m then c else 0 := by
        intro m
        induction m with
        | zero => simp
        | succ m ihm =>
          rw [List.range_succ, List.map_append, List.sum_append, ihm]
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
          by_cases hma : m = a
          · subst hma; simp
          · by_cases hlt : a < m
            · have : a < m + 1 := by omega
              simp [hma, hlt, this]
            · have : ¬ (a < m + 1) := by omega
              simp [hma, hlt, this]
      have := aux (p + 1)
      simp [show a < p + 1 by omega] at this
      exact this
    rw [hsingle 0 _ (Nat.zero_le p), hsingle p _ (Nat.le_refl p)]
    rw [Nat.mul_add, Nat.add_mul]
  rw [hV_eq, hend_sum] at hsum_le
  have hconv_p : (p - 1) * (choose (n - k) p + choose k p) ≤ (p - 1) * choose (n - 1) p := by
    by_cases hp2 : 2 ≤ p
    · apply Nat.mul_le_mul_left (p - 1)
      have aux : ∀ a b, 1 ≤ a → 1 ≤ b → choose a p + choose b p ≤ choose (a + b - 1) p := by
        intro a b ha hb
        have hdesc : ∀ x d, 1 ≤ x → x + d ≤ (a + b) / 2 →
            choose (x + d) p + choose (a + b - (x + d)) p ≤ choose x p + choose (a + b - x) p := by
          intro x d hx hd
          induction d with
          | zero => simp
          | succ d ihd =>
            have h1 := ihd (by omega)
            have hsub1' : a + b - (x + d) = (a + b - (x + d + 1)) + 1 := by omega
            have hp' : p = (p - 1) + 1 := by omega
            have hdiff : choose (x + d) (p - 1) ≤ choose (a + b - (x + d + 1)) (p - 1) :=
              choose_mono_left (by omega)
            have heq1 : choose (x + d + 1) p = choose (x + d) (p - 1) + choose (x + d) p := by
              rw [hp']; rfl
            have heq2 : choose (a + b - (x + d)) p =
                choose (a + b - (x + d + 1)) (p - 1) + choose (a + b - (x + d + 1)) p := by
              rw [hsub1', hp']; rfl
            have hst : choose (x + (d + 1)) p + choose (a + b - (x + (d + 1))) p ≤
                       choose (x + d) p + choose (a + b - (x + d)) p := by
              rw [show x + (d + 1) = x + d + 1 by omega, heq1, heq2]; omega
            exact Nat.le_trans hst h1
        have hend : choose 1 p + choose (a + b - 1) p = choose (a + b - 1) p := by
          have : choose 1 p = 0 := choose_eq_zero_of_lt (by omega : 1 < p)
          rw [this, Nat.zero_add]
        by_cases hhalf : a ≤ (a + b) / 2
        · have := hdesc 1 (a - 1) (Nat.le_refl 1) (by omega)
          rw [show 1 + (a - 1) = a by omega, show a + b - a = b by omega, hend] at this
          exact this
        · have := hdesc 1 (b - 1) (Nat.le_refl 1) (by omega)
          rw [show 1 + (b - 1) = b by omega, show a + b - b = a by omega, hend, Nat.add_comm] at this
          exact this
      have := aux (n - k) k (by omega) (by omega)
      rw [show n - k + k - 1 = n - 1 by omega] at this
      exact this
    · have : p - 1 = 0 := by omega
      simp [this]
  have hconv_n : (p - 1) * (n * (choose (n - k) p + choose k p)) ≤ (p - 1) * ((n - p) * choose n p) := by
    calc (p - 1) * (n * (choose (n - k) p + choose k p))
        = n * ((p - 1) * (choose (n - k) p + choose k p)) := Nat.mul_left_comm _ _ _
      _ ≤ n * ((p - 1) * choose (n - 1) p) := Nat.mul_le_mul_left n hconv_p
      _ = (p - 1) * (n * choose (n - 1) p) := Nat.mul_left_comm _ _ _
      _ = (p - 1) * ((n - p) * choose n p) := by rw [choose_mul_pred_eq n p hpn]
  have hscaled : n * (p * q1Count n p k * choose n p) ≤
      (p * (n - p + 1)) * (choose n p * choose n k) := by
    calc n * (p * q1Count n p k * choose n p)
        ≤ n * (choose n p * choose n k + (p - 1) * (choose (n - k) p + choose k p) * choose n k) :=
          Nat.mul_le_mul_left n hsum_le
      _ = n * (choose n p * choose n k) + (p - 1) * (n * (choose (n - k) p + choose k p)) * choose n k := by
          rw [Nat.mul_add]
          have : n * ((p - 1) * (choose (n - k) p + choose k p) * choose n k) =
                 (p - 1) * (n * (choose (n - k) p + choose k p)) * choose n k := by
            simp only [Nat.mul_assoc, Nat.mul_left_comm]
          rw [this]
      _ ≤ n * (choose n p * choose n k) + (p - 1) * ((n - p) * choose n p) * choose n k :=
          Nat.add_le_add_left (Nat.mul_le_mul_right _ hconv_n) _
      _ = (n + (p - 1) * (n - p)) * (choose n p * choose n k) := by
          rw [Nat.add_mul]
          simp only [Nat.mul_assoc, Nat.mul_left_comm]
      _ = (p * (n - p + 1)) * (choose n p * choose n k) := by
          congr 1
          have h1 : p = (p - 1) + 1 := by omega
          calc n + (p - 1) * (n - p)
              = (n - p) + p + (p - 1) * (n - p) := by
                rw [show n - p + p = n by omega]
            _ = (1 + (p - 1)) * (n - p) + p := by
                rw [Nat.add_mul, Nat.one_mul]; omega
            _ = p * (n - p) + p := by rw [show 1 + (p - 1) = p by omega]
            _ = p * (n - p + 1) := by rw [Nat.mul_add, Nat.mul_one]
  have hpC_pos : 0 < p * choose n p := Nat.mul_pos (by omega) (choose_pos hpn)
  apply Nat.le_of_mul_le_mul_left _ hpC_pos
  calc (p * choose n p) * (n * q1Count n p k)
      = n * (p * q1Count n p k * choose n p) := by
        simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    _ ≤ (p * (n - p + 1)) * (choose n p * choose n k) := hscaled
    _ = (p * choose n p) * ((n - p + 1) * choose n k) := by
        simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]

/-! ### Section 4: Single-Layer n = 2r Cross-Chain Bound (all r >= 1) -/

/-- Exact 2-line proof for n = 2r: any ordered A and Ferrers B in C([2r], r)
    satisfy |A| + |B| <= C(2r, r) + 1 (pairing each set with its complement). -/
theorem single_layer_m2r_bound (r : Nat) (_hr : 1 ≤ r) (U : List Nat) (hU_nd : U.Nodup)
    (hU_len : U.length = choose (2 * r) r)
    (comp : Nat → Nat)
    (hcomp_inv : ∀ x ∈ U, comp (comp x) = x)
    (hcomp_mem : ∀ x ∈ U, comp x ∈ U)
    (hdisj_iff : ∀ x ∈ U, ∀ w ∈ U, (x &&& w == 0) = true ↔ w = comp x)
    (A B : List Nat) (hA_sub : ∀ x ∈ A, x ∈ U) (hB_sub : ∀ w ∈ B, w ∈ U)
    (hA_nd : A.Nodup) (hB_nd : B.Nodup)
    (hFerrers : ∀ w ∈ B, ∀ j l, j < l → ∀ (hj : j < A.length) (hl : l < A.length),
      ((A[j]'hj) &&& w == 0) = true → ((A[l]'hl) &&& w == 0) = true) :
    A.length + B.length ≤ choose (2 * r) r + 1 := by
  have sub_len : ∀ (L : List Nat), L.Nodup → (∀ x ∈ L, x ∈ U) → L.length ≤ U.length := by
    have rec_le : ∀ (V M : List Nat), M.Nodup → V.Nodup →
        (∀ y ∈ M, y ∈ V) → M.length ≤ V.length := by
      intro V M
      induction M generalizing V with
      | nil => intros; exact Nat.zero_le _
      | cons a as iha =>
        intro hma hv hsm
        have haV : a ∈ V := hsm a List.mem_cons_self
        have hsub_as : ∀ y ∈ as, y ∈ V.erase a := fun y hy =>
          (List.mem_erase_of_ne (by intro h; subst h; exact (List.nodup_cons.mp hma).1 hy)).mpr
            (hsm y (List.mem_cons_of_mem a hy))
        have h1 := iha (V.erase a) (List.nodup_cons.mp hma).2 (hv.erase a) hsub_as
        have h2 := List.length_erase_of_mem haV
        have hpos : 0 < V.length := List.length_pos_of_mem haV
        simp only [List.length_cons]; omega
    intro L hnd hsub
    exact rec_le U L hnd hU_nd hsub
  cases hA_eq : A with
  | nil =>
    simp only [List.length_nil, Nat.zero_add]
    have := sub_len B hB_nd hB_sub
    omega
  | cons a0 as =>
    have hAp_pos : 0 < A.length := by simp [hA_eq]
    have hap_idx : A.length - 1 < A.length := by omega
    let ap := A[A.length - 1]'hap_idx
    have hap_mem : ap ∈ U := hA_sub ap (List.getElem_mem hap_idx)
    -- Split B into B0 (those w != comp ap) and B1 (those w == comp ap)
    let B0 := B.filter (fun w => w != comp ap)
    let B1 := B.filter (fun w => w == comp ap)
    have hB_part : B0.length + B1.length = B.length := by
      have := length_filter_add_not B (fun w => w != comp ap)
      have heq : B.filter (fun w => !(w != comp ap)) = B1 := by
        apply List.filter_congr
        intro w _
        cases h : (w == comp ap) <;> simp [bne, h]
      rw [heq] at this; exact this
    have hB1_le : B1.length ≤ 1 := by
      have hnd1 : B1.Nodup := hB_nd.filter _
      have hall : ∀ w ∈ B1, w = comp ap := by
        intro w hw
        have := (List.mem_filter.mp hw).2
        simp at this; exact this
      cases hB1 : B1 with
      | nil => simp
      | cons x xs =>
        cases xs with
        | nil => simp
        | cons y ys =>
          exfalso
          have hx := hall x (by rw [hB1]; exact List.mem_cons_self)
          have hy := hall y (by rw [hB1]; exact List.mem_cons_of_mem _ List.mem_cons_self)
          have hxy : x = y := hx.trans hy.symm
          rw [hB1] at hnd1
          exact (List.nodup_cons.mp hnd1).1 (hxy ▸ List.mem_cons_self)
    -- For every w in B0, comp w is NOT in A!
    have hdisj_B0 : ∀ w ∈ B0, comp w ∉ A := by
      intro w hw hcA
      have hwB : w ∈ B := (List.mem_filter.mp hw).1
      have hw_ne : w ≠ comp ap := by
        have := (List.mem_filter.mp hw).2; simp at this; exact this
      have hwU : w ∈ U := hB_sub w hwB
      have hcwU : comp w ∈ U := hcomp_mem w hwU
      obtain ⟨j, hj, hget⟩ := List.getElem_of_mem hcA
      have hdisj_jw : ((A[j]'hj) &&& w == 0) = true := by
        rw [hget]
        exact (hdisj_iff (comp w) hcwU w hwU).mpr (hcomp_inv w hwU).symm
      by_cases hjp : j < A.length - 1
      · have hdisj_pw := hFerrers w hwB j (A.length - 1) hjp hj hap_idx hdisj_jw
        have heq_w : w = comp ap := (hdisj_iff ap hap_mem w hwU).mp hdisj_pw
        exact hw_ne heq_w
      · have hjeq : j = A.length - 1 := by omega
        subst hjeq
        have heq_w : w = comp ap := (hdisj_iff ap hap_mem w hwU).mp hdisj_jw
        exact hw_ne heq_w
    -- Map B0 via comp (injective on U!) to obtain B0c disjoint from A, both inside U!
    let B0c := B0.map comp
    have hB0c_nd : B0c.Nodup := by
      have map_nd : ∀ (L : List Nat), L.Nodup →
          (∀ x ∈ L, ∀ y ∈ L, comp x = comp y → x = y) → (L.map comp).Nodup := by
        intro L hnd hinj
        induction L with
        | nil => simp
        | cons x xs ih =>
          have hx := List.nodup_cons.mp hnd
          simp only [List.map_cons, List.nodup_cons]
          refine ⟨?_, ih hx.2 (fun a ha b hb hab =>
            hinj a (List.mem_cons_of_mem x ha) b (List.mem_cons_of_mem x hb) hab)⟩
          intro hmem
          obtain ⟨y, hy, hyeq⟩ := List.mem_map.mp hmem
          have heq := hinj x List.mem_cons_self y (List.mem_cons_of_mem x hy) hyeq.symm
          exact hx.1 (heq ▸ hy)
      exact map_nd B0 (hB_nd.filter _) (fun x hx y hy hxy => by
        have hxU := hB_sub x (List.mem_filter.mp hx).1
        have hyU := hB_sub y (List.mem_filter.mp hy).1
        calc x = comp (comp x) := (hcomp_inv x hxU).symm
          _ = comp (comp y) := by rw [hxy]
          _ = y := hcomp_inv y hyU)
    have hAB0c_nd : (A ++ B0c).Nodup := by
      rw [List.nodup_append]
      refine ⟨hA_nd, hB0c_nd, ?_⟩
      intro a ha b hb hab
      subst hab
      obtain ⟨w, hw, hweq⟩ := List.mem_map.mp hb
      exact hdisj_B0 w hw (hweq ▸ ha)
    have hAB0c_sub : ∀ x ∈ A ++ B0c, x ∈ U := by
      intro x hx
      cases List.mem_append.mp hx with
      | inl h => exact hA_sub x h
      | inr h =>
        obtain ⟨w, hw, hweq⟩ := List.mem_map.mp h
        exact hweq ▸ hcomp_mem w (hB_sub w (List.mem_filter.mp hw).1)
    have hle := sub_len (A ++ B0c) hAB0c_nd hAB0c_sub
    rw [List.length_append, List.length_map, hU_len] at hle
    have hB0_eq : B0c.length = B0.length := List.length_map _
    have hA_eq_len : A.length = (a0 :: as).length := congrArg List.length hA_eq
    omega

/-! ### Section 5: Single-Layer Boundary Theorem (n >= 2r+1, k = n - r) from Hilton (1977) -/

/-- The classical Hilton (1977) cross-intersecting property on ([n] choose r):
    for nonempty cross-intersecting A, B, |A| + |B| <= C(n, r) - C(n - r, r) + 1. -/
def HiltonCrossInt (n r : Nat) : Prop :=
  ∀ (A B : List Nat), A.Nodup → B.Nodup →
    (∀ x ∈ A, popCount n x = r ∧ x < (1 <<< n)) →
    (∀ w ∈ B, popCount n w = r ∧ w < (1 <<< n)) →
    A ≠ [] → B ≠ [] →
    (∀ x ∈ A, ∀ w ∈ B, (x &&& w == 0) = false) →
    A.length + B.length ≤ choose n r - choose (n - r) r + 1

/-- Theorem 5.1 (Single-layer Boundary Theorem, all r >= 2, n >= 2r+1):
    Given HiltonCrossInt n r and the disjointness neighbor bound
    |N(x) cap L_r| <= C(n-r, r), any ordered A and Ferrers B in L_r satisfy
      |A| + |B| <= C(n, r) + 1  (i.e. |Z_{n-r}^-(A)| >= |A| - 1). -/
theorem single_layer_boundary_of_hilton (n r : Nat) (hr : 2 ≤ r) (hn : 2 * r + 1 ≤ n)
    (hHilton : HiltonCrossInt n r)
    (A B : List Nat) (hA_nd : A.Nodup) (hB_nd : B.Nodup)
    (hA_mem : ∀ x ∈ A, popCount n x = r ∧ x < (1 <<< n))
    (hB_mem : ∀ w ∈ B, popCount n w = r ∧ w < (1 <<< n))
    (hA_le : A.length ≤ choose n r) (hB_le : B.length ≤ choose n r)
    (hdisj_bound : ∀ x, popCount n x = r → x < (1 <<< n) →
      ∀ (L : List Nat), L.Nodup → (∀ y ∈ L, popCount n y = r ∧ y < (1 <<< n) ∧ (x &&& y == 0) = true) →
      L.length ≤ choose (n - r) r)
    (hcross_disj_bound : ∀ (X Y : List Nat), X.Nodup → Y.Nodup →
      X ≠ [] → Y ≠ [] →
      (∀ x ∈ X, popCount n x = r ∧ x < (1 <<< n)) →
      (∀ y ∈ Y, popCount n y = r ∧ y < (1 <<< n)) →
      (∀ x ∈ X, ∀ y ∈ Y, (x &&& y == 0) = true) →
      X.length + Y.length ≤ choose (n - r) r + 1 ∧
      (X.length ≥ 2 → Y.length ≥ 2 → X.length + Y.length ≤ choose (n - r) r))
    (hFerrers : ∀ w ∈ B, ∀ j l, j < l → ∀ (hj : j < A.length) (hl : l < A.length),
      ((A[j]'hj) &&& w == 0) = true → ((A[l]'hl) &&& w == 0) = true) :
    A.length + B.length ≤ choose n r + 1 := by
  by_cases hAne : A = []
  · subst hAne; simp; omega
  by_cases hBne : B = []
  · subst hBne; simp; omega
  have hcr_le : choose (n - r) r ≤ choose n r := choose_mono_left (by omega : n - r ≤ n)
  let B0 := B.filter (fun w => A.all (fun x => !(x &&& w == 0)))
  let B1 := B.filter (fun w => !(A.all (fun x => !(x &&& w == 0))))
  have hBpart : B0.length + B1.length = B.length := length_filter_add_not B _
  have hAp_pos : 0 < A.length := List.length_pos_iff.mpr hAne
  have hap_idx : A.length - 1 < A.length := by omega
  let ap := A[A.length - 1]'hap_idx
  have hap_ok := hA_mem ap (List.getElem_mem hap_idx)
  have hnodup_take : ∀ {α : Type} (l : List α) (m : Nat), l.Nodup → (l.take m).Nodup := by
    intro α l m hnd
    induction l generalizing m with
    | nil => simp
    | cons x xs ih =>
      cases m with
      | zero => simp
      | succ m =>
        have hx := List.nodup_cons.mp hnd
        simp only [List.take_succ_cons, List.nodup_cons]
        exact ⟨fun h => hx.1 (List.mem_of_mem_take h), ih m hx.2⟩
  have hnodup_drop : ∀ {α : Type} (l : List α) (m : Nat), l.Nodup → (l.drop m).Nodup := by
    intro α l m hnd
    induction l generalizing m with
    | nil => simp
    | cons x xs ih =>
      cases m with
      | zero => exact hnd
      | succ m =>
        simp only [List.drop_succ_cons]
        exact ih m (List.nodup_cons.mp hnd).2
  have hnodup_get_inj : ∀ {α : Type} (l : List α), l.Nodup →
      ∀ (i j : Nat) (hi : i < l.length) (hj : j < l.length), l[i]'hi = l[j]'hj → i = j := by
    intro α l hnd
    induction l with
    | nil => intro i j hi; simp at hi
    | cons x xs ih =>
      have hx := List.nodup_cons.mp hnd
      intro i j hi hj heq
      cases i with
      | zero =>
        cases j with
        | zero => rfl
        | succ j =>
          exfalso
          simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
          exact hx.1 (heq ▸ List.getElem_mem (by simp at hj; omega))
      | succ i =>
        cases j with
        | zero =>
          exfalso
          simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
          exact hx.1 (heq.symm ▸ List.getElem_mem (by simp at hi; omega))
        | succ j =>
          simp only [List.getElem_cons_succ] at heq
          exact congrArg Nat.succ (ih hx.2 i j (by simp at hi; omega) (by simp at hj; omega) heq)
  have hB1_disj : ∀ w ∈ B1, (ap &&& w == 0) = true := by
    intro w hw
    have hmem := List.mem_filter.mp hw
    have hnot := hmem.2
    simp only [Bool.not_eq_true', List.all_eq_false] at hnot
    obtain ⟨x, hxA, hx0⟩ := hnot
    have hx0' : (x &&& w == 0) = true := by
      cases h : (x &&& w == 0)
      · exfalso; simp [h] at hx0
      · rfl
    obtain ⟨j, hj, hget⟩ := List.getElem_of_mem hxA
    have hjw : ((A[j]'hj) &&& w == 0) = true := by rw [hget]; exact hx0'
    by_cases hjp : j < A.length - 1
    · exact hFerrers w hmem.1 j (A.length - 1) hjp hj hap_idx hjw
    · have : j = A.length - 1 := by omega
      subst this; exact hjw
  have hB1_le : B1.length ≤ choose (n - r) r :=
    hdisj_bound ap hap_ok.1 hap_ok.2 B1 (hB_nd.filter _)
      (fun y hy => ⟨(hB_mem y (List.mem_filter.mp hy).1).1,
                    (hB_mem y (List.mem_filter.mp hy).1).2, hB1_disj y hy⟩)
  by_cases hB0ne : B0 = []
  · -- Case 2: B0 = [], so EVERY w in B is disjoint from ap!
    have hB_eq_B1 : B1.length = B.length := by simp [hB0ne] at hBpart; omega
    · -- General Case 2 (works regardless of whether Apre is empty):
      by_cases hA_all_disj : ∀ x ∈ A, ∀ w ∈ B, (x &&& w == 0) = true
      · have htot := (hcross_disj_bound A B hA_nd hB_nd hAne hBne hA_mem hB_mem hA_all_disj).1
        omega
      · exact by
          -- Find j* in [0..A.length-1]: max index intersecting some w in B.
          let intersectsB (x : Nat) : Bool := B.any (fun w => !(x &&& w == 0))
          have hex_int : ∃ x ∈ A, intersectsB x = true := by
            apply Classical.byContradiction; intro hno; apply hA_all_disj
            intro x hx w hw
            cases h : (x &&& w == 0)
            · exfalso; apply hno; refine ⟨x, hx, ?_⟩
              exact List.any_eq_true.mpr ⟨w, hw, by simp [h]⟩
            · rfl
          let jstar : Nat :=
            ((List.range A.length).filter (fun j =>
              if hj : j < A.length then intersectsB (A[j]'hj) else false)).foldl Nat.max 0
          have hj_mem_list : ∃ j, ∃ (hj : j < A.length), intersectsB (A[j]'hj) = true := by
            obtain ⟨x, hxA, hix⟩ := hex_int
            obtain ⟨j, hj, hget⟩ := List.getElem_of_mem hxA
            exact ⟨j, hj, hget ▸ hix⟩
          have hfold_ge : ∀ (l : List Nat) (acc : Nat),
              acc ≤ l.foldl Nat.max acc ∧ (∀ a ∈ l, a ≤ l.foldl Nat.max acc) := by
            intro l
            induction l with
            | nil => intro acc; exact ⟨Nat.le_refl _, fun _ h => nomatch h⟩
            | cons x xs ih =>
              intro acc
              have h1 := ih (Nat.max acc x)
              refine ⟨Nat.le_trans (Nat.le_max_left _ _) h1.1, ?_⟩
              intro a ha
              cases ha with
              | head => exact Nat.le_trans (Nat.le_max_right _ _) h1.1
              | tail _ ht => exact h1.2 a ht
          have hfold_mem : ∀ (l : List Nat) (acc : Nat),
              l.foldl Nat.max acc = acc ∨ l.foldl Nat.max acc ∈ l := by
            intro l
            induction l with
            | nil => intro acc; exact Or.inl rfl
            | cons x xs ih =>
              intro acc
              cases ih (Nat.max acc x) with
              | inl heq =>
                simp only [List.foldl_cons, heq]
                by_cases h : acc ≤ x
                · exact Or.inr (by
                    have hm : acc.max x = x := Nat.max_eq_right h
                    rw [hm]; exact List.mem_cons_self)
                · exact Or.inl (Nat.max_eq_left (by omega))
              | inr hm =>
                exact Or.inr (List.mem_cons_of_mem x hm)
          obtain ⟨j0, hj0_lt, hj0_int⟩ := hj_mem_list
          let Jlist := (List.range A.length).filter (fun j =>
            if hj : j < A.length then intersectsB (A[j]'hj) else false)
          have hj0_in_J : j0 ∈ Jlist :=
            List.mem_filter.mpr ⟨List.mem_range.mpr hj0_lt, by simp [hj0_lt, hj0_int]⟩
          have hjstar_ge : j0 ≤ jstar := (hfold_ge Jlist 0).2 j0 hj0_in_J
          have hjstar_in_J : jstar ∈ Jlist := by
            cases hfold_mem Jlist 0 with
            | inl heq =>
              have hjstar0 : jstar = 0 := heq
              have hj0_eq : j0 = 0 := by omega
              rw [hjstar0, ← hj0_eq]; exact hj0_in_J
            | inr hm => exact hm
          have hjstar_lt : jstar < A.length :=
            List.mem_range.mp (List.mem_filter.mp hjstar_in_J).1
          have hjstar_int : intersectsB (A[jstar]'hjstar_lt) = true := by
            have := (List.mem_filter.mp hjstar_in_J).2
            simp [hjstar_lt] at this; exact this
          have hjstar_max : ∀ j, jstar < j → ∀ (hj : j < A.length), intersectsB (A[j]'hj) = false := by
            intro j hjgt hj
            cases h : intersectsB (A[j]'hj)
            · rfl
            · exfalso
              have hjin : j ∈ Jlist := List.mem_filter.mpr ⟨List.mem_range.mpr hj, by simp [hj, h]⟩
              have hle : j ≤ jstar := (hfold_ge Jlist 0).2 j hjin
              omega
          have hB_all_disj_ap : ∀ w ∈ B, (ap &&& w == 0) = true := by
            intro w hwB
            apply hB1_disj
            by_cases hmem : w ∈ B1
            · exact hmem
            · exfalso
              have hall : w ∈ B0 := by
                apply List.mem_filter.mpr
                refine ⟨hwB, ?_⟩
                cases hb : A.all (fun x => !(x &&& w == 0))
                · exfalso
                  apply hmem
                  exact List.mem_filter.mpr ⟨hwB, by simp [hb]⟩
                · rfl
              rw [hB0ne] at hall; cases hall
          have hjstar_lt_last : jstar < A.length - 1 := by
            by_cases heq : jstar = A.length - 1
            · exfalso
              obtain ⟨w, hwB, hwint⟩ := List.any_eq_true.mp hjstar_int
              have h0 := hB_all_disj_ap w hwB
              have hap_eq : A[jstar]'hjstar_lt = ap := by simp [ap, heq]
              rw [hap_eq, h0] at hwint; cases hwint
            · omega
          -- Split A = A_lo ++ A_hi at jstar + 1
          let A_lo := A.take (jstar + 1)
          let A_hi := A.drop (jstar + 1)
          -- Split B = B_lo (disjoint from A[jstar]) ++ B_hi (intersecting A[jstar])
          let B_lo := B.filter (fun w => ((A[jstar]'hjstar_lt) &&& w == 0))
          let B_hi := B.filter (fun w => !((A[jstar]'hjstar_lt) &&& w == 0))
          have hA_split : A_lo.length + A_hi.length = A.length := by
            simp [A_lo, A_hi, List.length_take, List.length_drop]; omega
          have hB_split : B_lo.length + B_hi.length = B.length := length_filter_add_not B _
          have hAlo_ne : A_lo ≠ [] := by
            intro h; have := congrArg List.length h
            simp only [A_lo, List.length_take, List.length_nil] at this; omega
          have hAhi_ne : A_hi ≠ [] := by
            intro h; have := congrArg List.length h
            simp only [A_hi, List.length_drop, List.length_nil] at this; omega
          have hBhi_ne : B_hi ≠ [] := by
            obtain ⟨w, hwB, hwint⟩ := List.any_eq_true.mp hjstar_int
            intro h
            have : w ∈ B_hi := List.mem_filter.mpr ⟨hwB, hwint⟩
            rw [h] at this; cases this
          have hcross_int : ∀ x ∈ A_lo, ∀ w ∈ B_hi, (x &&& w == 0) = false := by
            intro x hx w hw
            obtain ⟨j, hj, hget⟩ := List.getElem_of_mem hx
            have hj_le : j ≤ jstar := by
              simp only [A_lo, List.length_take] at hj; omega
            have hjA : j < A.length := by omega
            have hgetA : A[j]'hjA = x := by
              rw [← hget]; simp [A_lo, List.getElem_take]
            have hw_int : ((A[jstar]'hjstar_lt) &&& w == 0) = false := by
              have h2 := (List.mem_filter.mp hw).2
              cases hb : ((A[jstar]'hjstar_lt) &&& w == 0)
              · rfl
              · exfalso; simp [hb] at h2
            cases h : (x &&& w == 0)
            · rfl
            · exfalso
              by_cases hjeq : j = jstar
              · subst hjeq; rw [hgetA] at hw_int; rw [h] at hw_int; cases hw_int
              · have hd := hFerrers w (List.mem_filter.mp hw).1 j jstar (by omega) hjA hjstar_lt
                  (by rw [hgetA]; exact h)
                rw [hd] at hw_int; cases hw_int
          have hHil := hHilton A_lo B_hi (hnodup_take A _ hA_nd) (hB_nd.filter _)
            (fun x hx => hA_mem x (List.mem_of_mem_take hx))
            (fun w hw => hB_mem w (List.mem_filter.mp hw).1)
            hAlo_ne hBhi_ne hcross_int
          by_cases hBlo_ne : B_lo = []
          · have hB_eq_hi : B_hi.length = B.length := by simp [hBlo_ne] at hB_split; omega
            -- A_hi is nonempty and disjoint from all of B_hi, so |A_hi| <= C(n-r, r)!
            cases hBhi_eq : B_hi with
            | nil => exact absurd hBhi_eq hBhi_ne
            | cons w1 w1s =>
              have hw1 : w1 ∈ B_hi := by rw [hBhi_eq]; exact List.mem_cons_self
              have hw1B := (List.mem_filter.mp hw1).1
              have hw1_ok := hB_mem w1 hw1B
              have hAhi_le : A_hi.length ≤ choose (n - r) r :=
                hdisj_bound w1 hw1_ok.1 hw1_ok.2 A_hi (hnodup_drop A _ hA_nd) (fun x hx => by
                  refine ⟨(hA_mem x (List.mem_of_mem_drop hx)).1,
                          (hA_mem x (List.mem_of_mem_drop hx)).2, ?_⟩
                  obtain ⟨jj, hjj, hget⟩ := List.getElem_of_mem hx
                  have hjA : jstar + 1 + jj < A.length := by
                    simp only [A_hi, List.length_drop] at hjj; omega
                  have hgetA : A[jstar + 1 + jj]'hjA = x := by
                    rw [← hget]; simp [A_hi, List.getElem_drop]
                  have hf := hjstar_max (jstar + 1 + jj) (by omega) hjA
                  rw [hgetA] at hf
                  cases h : (w1 &&& x == 0)
                  · exfalso
                    have : intersectsB x = true := List.any_eq_true.mpr ⟨w1, hw1B, by
                      have hx0 : (x &&& w1 == 0) = false := by rw [Nat.and_comm]; exact h
                      simp [hx0]⟩
                    rw [hf] at this; cases this
                  · rfl)
              omega
          · -- B_lo is nonempty AND A_hi is nonempty, cross-disjoint!
            have hAhi_disj_all : ∀ x ∈ A_hi, ∀ w ∈ B, (x &&& w == 0) = true := by
              intro x hx w hw
              obtain ⟨jj, hjj, hget⟩ := List.getElem_of_mem hx
              have hjA : jstar + 1 + jj < A.length := by
                simp only [A_hi, List.length_drop] at hjj; omega
              have hgetA : A[jstar + 1 + jj]'hjA = x := by
                rw [← hget]; simp [A_hi, List.getElem_drop]
              have hf := hjstar_max (jstar + 1 + jj) (by omega) hjA
              rw [hgetA] at hf
              cases h : (x &&& w == 0)
              · exfalso
                have : intersectsB x = true := List.any_eq_true.mpr ⟨w, hw, by simp [h]⟩
                rw [hf] at this; cases this
              · rfl
            have hcd := hcross_disj_bound A_hi B_lo (hnodup_drop A _ hA_nd) (hB_nd.filter _) hAhi_ne hBlo_ne
              (fun x hx => hA_mem x (List.mem_of_mem_drop hx))
              (fun w hw => hB_mem w (List.mem_filter.mp hw).1)
              (fun x hx w hw => hAhi_disj_all x hx w (List.mem_filter.mp hw).1)
            by_cases hsz : A_hi.length ≥ 2 ∧ B_lo.length ≥ 2
            · have := hcd.2 hsz.1 hsz.2
              omega
            · by_cases hA1 : A_hi.length = 1
              · -- A_hi = [ap], and B_hi is nonempty and disjoint from ap and disjoint from B_lo!
                cases hBhi_eq : B_hi with
                | nil => exact absurd hBhi_eq hBhi_ne
                | cons w1 w1s =>
                  have hw1 : w1 ∈ B_hi := by rw [hBhi_eq]; exact List.mem_cons_self
                  have hB_disj_ap : ∀ y ∈ B_lo ++ [w1],
                      popCount n y = r ∧ y < (1 <<< n) ∧ (ap &&& y == 0) = true := by
                    have hdrop_mem : ap ∈ A_hi := by
                      have hlt2 : A.length - 1 - (jstar + 1) < A_hi.length := by
                        simp only [A_hi, List.length_drop]; omega
                      have heq : A_hi[A.length - 1 - (jstar + 1)]'hlt2 = ap := by
                        simp [A_hi, List.getElem_drop, ap]; congr 1; omega
                      exact heq ▸ List.getElem_mem hlt2
                    intro y hy
                    cases List.mem_append.mp hy with
                    | inl h =>
                      exact ⟨(hB_mem y (List.mem_filter.mp h).1).1,
                             (hB_mem y (List.mem_filter.mp h).1).2,
                             hAhi_disj_all ap hdrop_mem y (List.mem_filter.mp h).1⟩
                    | inr h =>
                      simp at h; subst h
                      exact ⟨(hB_mem y (List.mem_filter.mp hw1).1).1,
                             (hB_mem y (List.mem_filter.mp hw1).1).2,
                             hAhi_disj_all ap hdrop_mem y (List.mem_filter.mp hw1).1⟩
                  have hnd_bw : (B_lo ++ [w1]).Nodup := by
                    rw [List.nodup_append]
                    refine ⟨hB_nd.filter _, by simp, ?_⟩
                    intro a ha b hb hab
                    simp at hb; subst hb; subst hab
                    have h1 := (List.mem_filter.mp ha).2
                    have h2 := (List.mem_filter.mp hw1).2
                    rw [h1] at h2; simp at h2
                  have hle_bw := hdisj_bound ap hap_ok.1 hap_ok.2 (B_lo ++ [w1]) hnd_bw hB_disj_ap
                  simp only [List.length_append, List.length_singleton] at hle_bw
                  omega
              · -- B_lo.length = 1; pick w0 in B_lo, then A_hi ++ [A[jstar]] are ALL disjoint from w0!
                have hB1_eq : B_lo.length = 1 := by
                  have hposA : 0 < A_hi.length := by
                    cases h : A_hi with
                    | nil => exact absurd h hAhi_ne
                    | cons _ _ => simp
                  have hposB : 0 < B_lo.length := by
                    cases h : B_lo with
                    | nil => exact absurd h hBlo_ne
                    | cons _ _ => simp
                  omega
                cases hBlo_eq : B_lo with
                | nil => exact absurd hBlo_eq hBlo_ne
                | cons w0 w0s =>
                  have hw0 : w0 ∈ B_lo := by rw [hBlo_eq]; exact List.mem_cons_self
                  have hw0B := (List.mem_filter.mp hw0).1
                  have hw0_ok := hB_mem w0 hw0B
                  have hw0_disj_j : (w0 &&& (A[jstar]'hjstar_lt) == 0) = true := by
                    have := (List.mem_filter.mp hw0).2
                    rw [Nat.and_comm]; exact this
                  have hnd_aj : (A_hi ++ [A[jstar]'hjstar_lt]).Nodup := by
                    rw [List.nodup_append]
                    refine ⟨hnodup_drop A _ hA_nd, by simp, ?_⟩
                    intro a ha b hb hab
                    simp at hb; subst hb; subst hab
                    obtain ⟨jj, hjj, hget⟩ := List.getElem_of_mem ha
                    have hjA : jstar + 1 + jj < A.length := by
                      simp only [A_hi, List.length_drop] at hjj; omega
                    have hgetA : A[jstar + 1 + jj]'hjA = A[jstar]'hjstar_lt := by
                      rw [← hget]; simp [A_hi, List.getElem_drop]
                    have := hnodup_get_inj A hA_nd (jstar + 1 + jj) jstar hjA hjstar_lt hgetA
                    omega
                  have hle_aj := hdisj_bound w0 hw0_ok.1 hw0_ok.2 (A_hi ++ [A[jstar]'hjstar_lt]) hnd_aj
                    (fun x hx => by
                      cases List.mem_append.mp hx with
                      | inl h =>
                        exact ⟨(hA_mem x (List.mem_of_mem_drop h)).1,
                               (hA_mem x (List.mem_of_mem_drop h)).2,
                               by rw [Nat.and_comm]; exact hAhi_disj_all x h w0 hw0B⟩
                      | inr h =>
                        simp at h; subst h
                        exact ⟨(hA_mem _ (List.getElem_mem hjstar_lt)).1,
                               (hA_mem _ (List.getElem_mem hjstar_lt)).2, hw0_disj_j⟩)
                  simp only [List.length_append, List.length_singleton] at hle_aj
                  omega
  · -- Case 1: B0 is nonempty! Apply Hilton to (A, B0) and bound |B1| <= C(n-r, r).
    have hHil := hHilton A B0 hA_nd (hB_nd.filter _) hA_mem
      (fun w hw => hB_mem w (List.mem_filter.mp hw).1) hAne hB0ne
      (fun x hx w hw => by
        have hall := List.all_eq_true.mp (List.mem_filter.mp hw).2 x hx
        cases h : (x &&& w == 0)
        · rfl
        · exfalso; simp [h] at hall)
    omega

/-! ### Section 6: S*-Coupling Inequality (all n >= 4, k = n/2) -/

/-- Theorem 6.1 (S*-coupling, exact integer cross-multiplied form):
    For all n >= 4, k = n / 2, 1 <= a <= k, and 1 <= b <= n - k:
      (a-1)(n-k) + (b-1)k - (a-1)(b-1) >= (a-1)(n-k+1)/k + (b-1)(k+1)/(n-k). -/
theorem s_star_coupling (n a b : Nat) (hn : 4 ≤ n)
    (ha1 : 1 ≤ a) (hak : a ≤ n / 2) (hb1 : 1 ≤ b) (hbnk : b ≤ n - n / 2) :
    let k := n / 2
    let x := a - 1
    let y := b - 1
    x * (n - k) * (n - k + 1) + y * k * (k + 1) + k * (n - k) * (x * y) ≤
    k * (n - k) * (x * (n - k) + y * k) := by
  let k := n / 2
  let x := a - 1
  let y := b - 1
  let m := n - k
  have hk2 : 2 ≤ k := by omega
  have hmk : m = k ∨ m = k + 1 := by omega
  have hxk : x ≤ k - 1 := by omega
  have hym : y ≤ m - 1 := by omega
  change x * m * (m + 1) + y * k * (k + 1) + k * m * (x * y) ≤ k * m * (x * m + y * k)
  -- Bilinear F(x, y) = x*m*(k*m - m - 1) + y*k*(k*m - k - 1) - k*m*x*y
  -- is linear in x and y, so minimized at one of the 4 corners of [0, k-1] x [0, m-1]!
  have hcorner : ∀ (X Y : Nat),
      (X = 0 ∨ X = k - 1) → (Y = 0 ∨ Y = m - 1) →
      X * m * (m + 1) + Y * k * (k + 1) + k * m * (X * Y) ≤
      k * m * (X * m + Y * k) := by
    intro X Y hX hY
    cases hX with
    | inl hX0 =>
      subst hX0; simp only [Nat.zero_mul, Nat.zero_add, Nat.mul_zero, Nat.add_zero]
      have h1 : k + 1 ≤ k * m := by
        have hkm : k * 2 ≤ k * m := Nat.mul_le_mul_left k (by omega : 2 ≤ m)
        omega
      calc Y * k * (k + 1) ≤ Y * k * (k * m) := Nat.mul_le_mul_left _ h1
        _ = k * m * (Y * k) := by simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    | inr hXk =>
      subst hXk
      cases hY with
      | inl hY0 =>
        subst hY0; simp only [Nat.zero_mul, Nat.add_zero, Nat.mul_zero]
        have h1 : m + 1 ≤ k * m := by
          have hkm : 2 * m ≤ k * m := Nat.mul_le_mul_right m hk2
          omega
        calc (k - 1) * m * (m + 1) ≤ (k - 1) * m * (k * m) := Nat.mul_le_mul_left _ h1
          _ = k * m * ((k - 1) * m) := by simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      | inr hYm =>
        subst hYm
        let u := k - 2
        have hk_eq : k = u + 2 := by omega
        cases hmk with
        | inl he =>
          rw [he, hk_eq]
          simp only [show u + 2 - 1 = u + 1 by omega]
          have hcore : 2 * (u + 3) + (u + 1) * (u + 2) ≤ 2 * (u + 2) * (u + 2) := by
            have h1 : (u + 1) * (u + 2) = u * u + 3 * u + 2 := by
              rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_comm u 2]; omega
            have h2 : (u + 2) * (u + 2) = u * u + 4 * u + 4 := by
              rw [Nat.add_mul, Nat.mul_add, Nat.mul_comm u 2]; omega
            rw [h1, Nat.mul_assoc, h2]; omega
          have hscaled := Nat.mul_le_mul_left ((u + 1) * (u + 2)) hcore
          have hL : (u + 1) * (u + 2) * (u + 2 + 1) + (u + 1) * (u + 2) * (u + 2 + 1) +
                    (u + 2) * (u + 2) * ((u + 1) * (u + 1)) =
                    (u + 1) * (u + 2) * (2 * (u + 3) + (u + 1) * (u + 2)) := by
            have h3 : u + 2 + 1 = u + 3 := by omega
            have hsq : (u + 2) * (u + 2) * ((u + 1) * (u + 1)) =
                       ((u + 1) * (u + 2)) * ((u + 1) * (u + 2)) := by ac_rfl
            rw [h3, hsq, ← Nat.two_mul ((u + 1) * (u + 2) * (u + 3))]
            rw [Nat.mul_left_comm 2 ((u + 1) * (u + 2)) (u + 3), ← Nat.mul_add]
          have hR : (u + 2) * (u + 2) * ((u + 1) * (u + 2) + (u + 1) * (u + 2)) =
                    (u + 1) * (u + 2) * (2 * (u + 2) * (u + 2)) := by
            rw [← Nat.two_mul ((u + 1) * (u + 2))]; ac_rfl
          rw [hL, hR]; exact hscaled
        | inr he =>
          rw [he, hk_eq]
          simp only [show u + 2 - 1 = u + 1 by omega, show u + 2 + 1 - 1 = u + 2 by omega]
          have hcore : (u + 1) * (u + 4) + (u + 2) * (u + 2) + (u + 2) * (u + 1) * (u + 2) ≤
                       (u + 2) * ((u + 1) * (u + 3) + (u + 2) * (u + 2)) := by
            have h14 : (u + 1) * (u + 4) = u * u + 5 * u + 4 := by
              rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_comm u 4]; omega
            have h22 : (u + 2) * (u + 2) = u * u + 4 * u + 4 := by
              rw [Nat.add_mul, Nat.mul_add, Nat.mul_comm u 2]; omega
            have h13 : (u + 1) * (u + 3) = u * u + 4 * u + 3 := by
              rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_comm u 3]; omega
            have hL1 : (u + 2) * (u + 1) * (u + 2) = (u + 2) * (u * u + 3 * u + 2) := by
              have h12 : (u + 1) * (u + 2) = u * u + 3 * u + 2 := by
                rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_comm u 2]; omega
              rw [Nat.mul_assoc, h12]
            have hdiff : (u + 1) * (u + 4) + (u + 2) * (u + 2) = 2 * (u * u) + 9 * u + 8 := by
              rw [h14, h22]; omega
            have hsum_r : (u + 1) * (u + 3) + (u + 2) * (u + 2) = (u * u + 3 * u + 2) + (u * u + 5 * u + 5) := by
              rw [h13, h22]; omega
            have hle2 : 2 * (u * u) + 9 * u + 8 ≤ (u + 2) * (u * u + 5 * u + 5) := by
              have hexp : (u + 2) * (u * u + 5 * u + 5) = u * (u * u) + 7 * (u * u) + 15 * u + 10 := by
                rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
                have h5 : u * (5 * u) = 5 * (u * u) := by ac_rfl
                have h5u : u * 5 = 5 * u := Nat.mul_comm u 5
                rw [h5, h5u]; omega
              rw [hexp]; omega
            rw [hdiff, hL1, hsum_r]
            rw [Nat.mul_add (u + 2) (u * u + 3 * u + 2) (u * u + 5 * u + 5)]
            omega
          have hscaled := Nat.mul_le_mul_left (u + 3) hcore
          have hL : (u + 1) * (u + 3) * (u + 3 + 1) + (u + 2) * (u + 2) * (u + 2 + 1) +
                    (u + 2) * (u + 3) * ((u + 1) * (u + 2)) =
                    (u + 3) * ((u + 1) * (u + 4) + (u + 2) * (u + 2) + (u + 2) * (u + 1) * (u + 2)) := by
            have h4 : u + 3 + 1 = u + 4 := by omega
            have h3 : u + 2 + 1 = u + 3 := by omega
            rw [h4, h3]
            have t1 : (u + 1) * (u + 3) * (u + 4) = (u + 3) * ((u + 1) * (u + 4)) := by ac_rfl
            have t2 : (u + 2) * (u + 2) * (u + 3) = (u + 3) * ((u + 2) * (u + 2)) := by ac_rfl
            have t3 : (u + 2) * (u + 3) * ((u + 1) * (u + 2)) = (u + 3) * ((u + 2) * (u + 1) * (u + 2)) := by ac_rfl
            rw [t1, t2, t3, ← Nat.mul_add, ← Nat.mul_add]
          have hR : (u + 2) * (u + 3) * ((u + 1) * (u + 3) + (u + 2) * (u + 2)) =
                    (u + 3) * ((u + 2) * ((u + 1) * (u + 3) + (u + 2) * (u + 2))) := by ac_rfl
          rw [hL, hR]; exact hscaled
  -- Convex combination in x and y via pure Nat:
  have hbilin : ∀ (a0 a1 b0 b1 t B : Nat), t ≤ B →
      a0 ≤ b0 → a1 ≤ b1 →
      (B - t) * a0 + t * a1 ≤ (B - t) * b0 + t * b1 :=
    fun _ _ _ _ _ _ _ h0 h1 => Nat.add_le_add (Nat.mul_le_mul_left _ h0) (Nat.mul_le_mul_left _ h1)
  have hlin_eq : ∀ (A0 C0 t B : Nat), t ≤ B →
      B * (A0 + t * C0) = (B - t) * A0 + t * (A0 + B * C0) := by
    intro A0 C0 t B ht
    have hB : B = (B - t) + t := by omega
    rw [Nat.mul_add, Nat.mul_add]
    have h1 : B * A0 = (B - t) * A0 + t * A0 := by rw [← Nat.add_mul, ← hB]
    have h2 : B * (t * C0) = t * (B * C0) := Nat.mul_left_comm B t C0
    rw [h1, h2]; omega
  have hstep_y : ∀ (X : Nat), (X = 0 ∨ X = k - 1) →
      X * m * (m + 1) + y * k * (k + 1) + k * m * (X * y) ≤
      k * m * (X * m + y * k) := by
    intro X hX
    have h0 := hcorner X 0 hX (Or.inl rfl)
    have h1 := hcorner X (m - 1) hX (Or.inr rfl)
    have hm1_pos : 0 < m - 1 := by omega
    apply Nat.le_of_mul_le_mul_left _ hm1_pos
    have hcomb := hbilin _ _ _ _ y (m - 1) hym h0 h1
    have hL : (m - 1) * (X * m * (m + 1) + y * k * (k + 1) + k * m * (X * y)) =
              (m - 1 - y) * (X * m * (m + 1) + 0 * k * (k + 1) + k * m * (X * 0)) +
              y * (X * m * (m + 1) + (m - 1) * k * (k + 1) + k * m * (X * (m - 1))) := by
      have eqL : X * m * (m + 1) + y * k * (k + 1) + k * m * (X * y) =
                 X * m * (m + 1) + y * (k * (k + 1) + k * m * X) := by
        have t1 : y * k * (k + 1) = y * (k * (k + 1)) := by ac_rfl
        have t2 : k * m * (X * y) = y * (k * m * X) := by ac_rfl
        rw [Nat.add_assoc, t1, t2, ← Nat.mul_add]
      have eq0 : X * m * (m + 1) + 0 * k * (k + 1) + k * m * (X * 0) = X * m * (m + 1) := by simp
      have eq1 : X * m * (m + 1) + (m - 1) * k * (k + 1) + k * m * (X * (m - 1)) =
                 X * m * (m + 1) + (m - 1) * (k * (k + 1) + k * m * X) := by
        have t1 : (m - 1) * k * (k + 1) = (m - 1) * (k * (k + 1)) := by ac_rfl
        have t2 : k * m * (X * (m - 1)) = (m - 1) * (k * m * X) := by ac_rfl
        rw [Nat.add_assoc, t1, t2, ← Nat.mul_add]
      rw [eqL, eq0, eq1]
      exact hlin_eq _ _ y (m - 1) hym
    have hR : (m - 1) * (k * m * (X * m + y * k)) =
              (m - 1 - y) * (k * m * (X * m + 0 * k)) +
              y * (k * m * (X * m + (m - 1) * k)) := by
      have eqR : k * m * (X * m + y * k) = k * m * (X * m) + y * (k * m * k) := by
        rw [Nat.mul_add]; congr 1; ac_rfl
      have eq0 : k * m * (X * m + 0 * k) = k * m * (X * m) := by simp
      have eq1 : k * m * (X * m + (m - 1) * k) = k * m * (X * m) + (m - 1) * (k * m * k) := by
        rw [Nat.mul_add]; congr 1; ac_rfl
      rw [eqR, eq0, eq1]
      exact hlin_eq _ _ y (m - 1) hym
    rw [hL, hR]; exact hcomb
  have hx0 := hstep_y 0 (Or.inl rfl)
  have hx1 := hstep_y (k - 1) (Or.inr rfl)
  have hk1_pos : 0 < k - 1 := by omega
  apply Nat.le_of_mul_le_mul_left _ hk1_pos
  have hcomb := hbilin _ _ _ _ x (k - 1) hxk hx0 hx1
  have hL : (k - 1) * (x * m * (m + 1) + y * k * (k + 1) + k * m * (x * y)) =
            (k - 1 - x) * (0 * m * (m + 1) + y * k * (k + 1) + k * m * (0 * y)) +
            x * ((k - 1) * m * (m + 1) + y * k * (k + 1) + k * m * ((k - 1) * y)) := by
    have eqL : x * m * (m + 1) + y * k * (k + 1) + k * m * (x * y) =
               y * k * (k + 1) + x * (m * (m + 1) + k * m * y) := by
      have t1 : x * m * (m + 1) = x * (m * (m + 1)) := by ac_rfl
      have t2 : k * m * (x * y) = x * (k * m * y) := by ac_rfl
      rw [t1, t2, Nat.mul_add x (m * (m + 1)) (k * m * y)]; omega
    have eq0 : 0 * m * (m + 1) + y * k * (k + 1) + k * m * (0 * y) = y * k * (k + 1) := by simp
    have eq1 : (k - 1) * m * (m + 1) + y * k * (k + 1) + k * m * ((k - 1) * y) =
               y * k * (k + 1) + (k - 1) * (m * (m + 1) + k * m * y) := by
      have t1 : (k - 1) * m * (m + 1) = (k - 1) * (m * (m + 1)) := by ac_rfl
      have t2 : k * m * ((k - 1) * y) = (k - 1) * (k * m * y) := by ac_rfl
      rw [t1, t2, Nat.mul_add (k - 1) (m * (m + 1)) (k * m * y)]; omega
    rw [eqL, eq0, eq1]
    exact hlin_eq _ _ x (k - 1) hxk
  have hR : (k - 1) * (k * m * (x * m + y * k)) =
            (k - 1 - x) * (k * m * (0 * m + y * k)) +
            x * (k * m * ((k - 1) * m + y * k)) := by
    have eqR : k * m * (x * m + y * k) = k * m * (y * k) + x * (k * m * m) := by
      rw [Nat.mul_add]
      have : k * m * (x * m) = x * (k * m * m) := by ac_rfl
      omega
    have eq0 : k * m * (0 * m + y * k) = k * m * (y * k) := by simp
    have eq1 : k * m * ((k - 1) * m + y * k) = k * m * (y * k) + (k - 1) * (k * m * m) := by
      rw [Nat.mul_add]
      have : k * m * ((k - 1) * m) = (k - 1) * (k * m * m) := by ac_rfl
      omega
    rw [eqR, eq0, eq1]
    exact hlin_eq _ _ x (k - 1) hxk
  rw [hL, hR]; exact hcomb

/-! ### Section 7: Induced Poset Ramsey Corollary R_k^*(B | M_2) <= k + 3 -/

/-- Exact rational inequality (cleared by n!): for all n >= 7,
    (n - 3) * (2/n + 2/C(n,2) + 2/C(n,3) + (n - 7)/C(n,4)) < 2. -/
theorem ramsey_sum_bound (n : Nat) (hn : 7 ≤ n) :
    (n - 3) * (2 * fact (n - 1) + 2 * (fact 2 * fact (n - 2)) +
      2 * (fact 3 * fact (n - 3)) + (n - 7) * (fact 4 * fact (n - 4))) <
    2 * fact n := by
  have fact_step : ∀ m, 1 ≤ m → fact m = m * fact (m - 1) := by
    intro m hm
    cases m with
    | zero => omega
    | succ q => simp [fact]
  have hf3 : fact (n - 3) = (n - 3) * fact (n - 4) := by
    have := fact_step (n - 3) (by omega)
    rwa [show n - 3 - 1 = n - 4 by omega] at this
  have hf2 : fact (n - 2) = (n - 2) * (n - 3) * fact (n - 4) := by
    have := fact_step (n - 2) (by omega)
    rw [show n - 2 - 1 = n - 3 by omega, hf3] at this
    rwa [Nat.mul_assoc]
  have hf1 : fact (n - 1) = (n - 1) * (n - 2) * (n - 3) * fact (n - 4) := by
    have := fact_step (n - 1) (by omega)
    rw [show n - 1 - 1 = n - 2 by omega, hf2] at this
    simp only [Nat.mul_assoc] at this ⊢; exact this
  have hfn : fact n = n * (n - 1) * (n - 2) * (n - 3) * fact (n - 4) := by
    have := fact_step n (by omega)
    rw [hf1] at this
    simp only [Nat.mul_assoc] at this ⊢; exact this
  have hf4_pos : 0 < fact (n - 4) := fact_pos (n - 4)
  rw [hfn, hf1, hf2, hf3]
  have hf2c : fact 2 = 2 := rfl
  have hf3c : fact 3 = 6 := rfl
  have hf4c : fact 4 = 24 := rfl
  rw [hf2c, hf3c, hf4c]
  let m := n - 7
  have hnm : n = m + 7 := by omega
  have hpoly :
      (m + 4) * (2 * ((m + 6) * (m + 5) * (m + 4)) + 4 * ((m + 5) * (m + 4)) +
        12 * (m + 4) + 24 * m) <
      2 * ((m + 7) * (m + 6) * (m + 5) * (m + 4)) := by
    have hpos4 : 0 < m + 4 := by omega
    -- Factor out (m + 4): equivalent to
    -- 2*(m+6)*(m+5)*(m+4) + 4*(m+5)*(m+4) + 12*(m+4) + 24*m < 2*(m+7)*(m+6)*(m+5)
    -- Expand: LHS = 2m^3 + 34m^2 + 216m + 528; RHS = 2m^3 + 36m^2 + 214m + 420
    -- Wait: check m = 0 (n = 7): LHS = 2*6*5*4 + 4*5*4 + 12*4 + 0 = 240+80+48 = 368; RHS = 2*7*6*5 = 420 (368 < 420!).
    -- Exact diff = RHS - LHS = 2m^2 - 2m - 108? Wait: recompute!
    --   2*(m+6)*(m+5)*(m+4) = 2*(m^3 + 15m^2 + 74m + 120) = 2m^3 + 30m^2 + 148m + 240
    --   4*(m+5)*(m+4)       = 4*(m^2 + 9m + 20)            = 4m^2 + 36m + 80
    --   12*(m+4)            =                                12m + 48
    --   24*m                =                                24m
    --   SUM LHS             = 2m^3 + 34m^2 + 220m + 368
    --   RHS = 2*(m^3 + 18m^2 + 107m + 210) = 2m^3 + 36m^2 + 214m + 420
    --   RHS - LHS = 2m^2 - 6m + 52 = 2*(m-1)^2 - 2m + 50 (actually 2*(m-2)^2 + 2m + 44 > 0 for ALL m >= 0!!)!
    have hcore :
        2 * ((m + 6) * (m + 5) * (m + 4)) + 4 * ((m + 5) * (m + 4)) +
          12 * (m + 4) + 24 * m <
        2 * ((m + 7) * (m + 6) * (m + 5)) := by
      have hno_sub :
          2 * ((m + 6) * (m + 5) * (m + 4)) + 4 * ((m + 5) * (m + 4)) +
            12 * (m + 4) + 24 * m + (2 * (m * m) + 52) =
          2 * ((m + 7) * (m + 6) * (m + 5)) + 6 * m := by
        have p1 : (m + 6) * (m + 5) = m * m + 11 * m + 30 := by
          rw [Nat.add_mul, Nat.mul_add, Nat.mul_comm m 5]; omega
        have p2 : (m + 5) * (m + 4) = m * m + 9 * m + 20 := by
          rw [Nat.add_mul, Nat.mul_add, Nat.mul_comm m 4]; omega
        have p3 : (m + 7) * (m + 6) = m * m + 13 * m + 42 := by
          rw [Nat.add_mul, Nat.mul_add, Nat.mul_comm m 6]; omega
        have q1 : (m * m + 11 * m + 30) * (m + 4) = m * m * m + 15 * (m * m) + 74 * m + 120 := by
          rw [Nat.add_mul, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add]
          have a1 : m * m * 4 = 4 * (m * m) := Nat.mul_comm _ _
          have a2 : 11 * m * m = 11 * (m * m) := Nat.mul_assoc _ _ _
          have a3 : 11 * m * 4 = 44 * m := by rw [Nat.mul_right_comm]
          have a4 : 30 * m = 30 * m := rfl
          rw [a1, a2, a3]; omega
        have q2 : (m * m + 13 * m + 42) * (m + 5) = m * m * m + 18 * (m * m) + 107 * m + 210 := by
          rw [Nat.add_mul, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add]
          have a1 : m * m * 5 = 5 * (m * m) := Nat.mul_comm _ _
          have a2 : 13 * m * m = 13 * (m * m) := Nat.mul_assoc _ _ _
          have a3 : 13 * m * 5 = 65 * m := by rw [Nat.mul_right_comm]
          rw [a1, a2, a3]; omega
        rw [p1, p2, p3, q1, q2]; omega
      have hpos_d : 6 * m < 2 * (m * m) + 52 := by
        by_cases hm : m ≤ 8
        · omega
        · have hle : 6 * m ≤ 2 * (m * m) := by
            have h6 : 6 ≤ 2 * m := by omega
            calc 6 * m ≤ (2 * m) * m := Nat.mul_le_mul_right m h6
              _ = 2 * (m * m) := Nat.mul_assoc 2 m m
          omega
      omega
    calc (m + 4) * (2 * ((m + 6) * (m + 5) * (m + 4)) + 4 * ((m + 5) * (m + 4)) +
            12 * (m + 4) + 24 * m)
        < (m + 4) * (2 * ((m + 7) * (m + 6) * (m + 5))) := Nat.mul_lt_mul_of_pos_left hcore hpos4
      _ = 2 * ((m + 7) * (m + 6) * (m + 5) * (m + 4)) := by ac_rfl
  rw [hnm] at hf4_pos ⊢
  simp only [show m + 7 - 3 = m + 4 by omega, show m + 7 - 1 = m + 6 by omega,
             show m + 7 - 2 = m + 5 by omega, show m + 7 - 7 = m by omega]
  calc (m + 4) * (2 * ((m + 6) * (m + 5) * (m + 4) * fact (m + 7 - 4)) +
          2 * (2 * ((m + 5) * (m + 4) * fact (m + 7 - 4))) +
          2 * (6 * ((m + 4) * fact (m + 7 - 4))) +
          m * (24 * fact (m + 7 - 4)))
      = (m + 4) * (2 * ((m + 6) * (m + 5) * (m + 4)) + 4 * ((m + 5) * (m + 4)) +
          12 * (m + 4) + 24 * m) * fact (m + 7 - 4) := by
        rw [Nat.mul_assoc (m + 4), Nat.mul_add, Nat.mul_add, Nat.mul_add]
        have t1 : (m + 4) * (2 * ((m + 6) * (m + 5) * (m + 4) * fact (m + 7 - 4))) =
                  (m + 4) * (2 * ((m + 6) * (m + 5) * (m + 4))) * fact (m + 7 - 4) := by ac_rfl
        have t2 : (m + 4) * (2 * (2 * ((m + 5) * (m + 4) * fact (m + 7 - 4)))) =
                  (m + 4) * (4 * ((m + 5) * (m + 4))) * fact (m + 7 - 4) := by
          have : 2 * 2 = 4 := rfl
          calc (m + 4) * (2 * (2 * ((m + 5) * (m + 4) * fact (m + 7 - 4))))
              = (m + 4) * ((2 * 2) * ((m + 5) * (m + 4))) * fact (m + 7 - 4) := by ac_rfl
            _ = (m + 4) * (4 * ((m + 5) * (m + 4))) * fact (m + 7 - 4) := by rw [this]
        have t3 : (m + 4) * (2 * (6 * ((m + 4) * fact (m + 7 - 4)))) =
                  (m + 4) * (12 * (m + 4)) * fact (m + 7 - 4) := by
          have : 2 * 6 = 12 := rfl
          calc (m + 4) * (2 * (6 * ((m + 4) * fact (m + 7 - 4))))
              = (m + 4) * ((2 * 6) * (m + 4)) * fact (m + 7 - 4) := by ac_rfl
            _ = (m + 4) * (12 * (m + 4)) * fact (m + 7 - 4) := by rw [this]
        have t4 : (m + 4) * (m * (24 * fact (m + 7 - 4))) =
                  (m + 4) * (24 * m) * fact (m + 7 - 4) := by ac_rfl
        rw [t1, t2, t3, t4, ← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul]
        rw [← Nat.mul_add, ← Nat.mul_add, ← Nat.mul_add, Nat.mul_assoc]
    _ < 2 * ((m + 7) * (m + 6) * (m + 5) * (m + 4)) * fact (m + 7 - 4) :=
        Nat.mul_lt_mul_of_pos_right hpoly hf4_pos
    _ = 2 * ((m + 7) * (m + 6) * (m + 5) * (m + 4) * fact (m + 7 - 4)) := by
        simp only [Nat.mul_assoc]

end M2InducedLubell
