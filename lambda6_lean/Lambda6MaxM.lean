/-
  Standalone zero-Mathlib Lean 4 (v4.37.1) witness-carrying proof of:
    maxM_b4_le_26: every induced-2C_2-free (Fishburn) subset of M = ({1}, [5]) in B_6
    has integer-scaled Lubell weight sumW6 <= 26 (i.e. <= 26/60 = 13/30).
  Zero Mathlib, zero `sorry`, zero `native_decide`, standard axioms only.
  Author: Jarett Dunn (@staccoverflow).
-/

namespace Lambda6MaxM

def popCount6 (x : Nat) : Nat :=
  (x % 2) + ((x / 2) % 2) + ((x / 4) % 2) + ((x / 8) % 2) + ((x / 16) % 2) + ((x / 32) % 2)

def w6 (x : Nat) : Nat :=
  match popCount6 x with
  | 1 => 10
  | 2 => 4
  | 3 => 3
  | 4 => 4
  | 5 => 10
  | _ => 0

def sumW6 : List Nat → Nat
  | [] => 0
  | x :: xs => w6 x + sumW6 xs

def isSub (a b : Nat) : Bool := (a &&& b) == a
def isLt (a b : Nat) : Bool := (a != b) && isSub a b

def isFishburnProp (F : List Nat) : Prop :=
  ∀ a ∈ F, ∀ c ∈ F,
    (∀ b ∈ F, isLt a b = true → isLt c b = true) ∨
    (∀ d ∈ F, isLt c d = true → isLt a d = true)

def isBadWitness (S : List Nat) (a c b d : Nat) : Bool :=
  S.contains a && S.contains b && S.contains c && S.contains d &&
  isLt a b && isLt c d && !isLt c b && !isLt a d

theorem isBadWitness_not_fishburn (F S : List Nat) (hSF : ∀ y ∈ S, y ∈ F)
    (a c b d : Nat) (hbad : isBadWitness S a c b d = true)
    (hfb : isFishburnProp F) : False := by
  simp only [isBadWitness, Bool.and_eq_true, List.contains_iff_mem, Bool.not_eq_true'] at hbad
  rcases hbad with ⟨⟨⟨⟨⟨⟨⟨ha, hb⟩, hc⟩, hd⟩, hab⟩, hcd⟩, hncb⟩, hnad⟩
  rcases hfb a (hSF a ha) c (hSF c hc) with h | h
  · have := h b (hSF b hb) hab; rw [hncb] at this; exact Bool.false_ne_true this
  · have := h d (hSF d hd) hcd; rw [hnad] at this; exact Bool.false_ne_true this

inductive FBCert where
  | prune : FBCert
  | kill (x a c b d : Nat) (rest : FBCert) : FBCert
  | branch (x : Nat) (yes no : FBCert) : FBCert

def checkCert (cap : Nat) (base avail : List Nat) : FBCert → Bool
  | .prune => sumW6 base + sumW6 avail ≤ cap
  | .kill x a c b d rest =>
    avail.contains x &&
    isBadWitness (x :: base) a c b d &&
    checkCert cap base (avail.erase x) rest
  | .branch x yes no =>
    avail.contains x &&
    checkCert cap (x :: base) (avail.erase x) yes &&
    checkCert cap base (avail.erase x) no

theorem sumW6_erase : ∀ (L : List Nat) (x : Nat), x ∈ L → w6 x + sumW6 (L.erase x) = sumW6 L
  | [], _, hx => nomatch hx
  | h :: t, x, hx => by
    simp only [List.mem_cons] at hx
    rcases hx with rfl | ht
    · simp [List.erase_cons_head, sumW6]
    · by_cases he : h = x
      · subst he; simp [List.erase_cons_head, sumW6]
      · have hbeq : (h == x) = false := by simp [he]
        simp only [List.erase_cons, hbeq, Bool.false_eq_true, ↓reduceIte, sumW6]
        have := sumW6_erase t x ht
        omega

theorem sumW6_sublist_le : ∀ (S L : List Nat), S.Nodup → (∀ y ∈ S, y ∈ L) → sumW6 S ≤ sumW6 L
  | [], _, _, _ => Nat.zero_le _
  | x :: xs, L, hnd, hsub => by
    have hnd' := List.nodup_cons.mp hnd
    have hx : x ∈ L := hsub x List.mem_cons_self
    have hxs : ∀ y ∈ xs, y ∈ L.erase x := by
      intro y hy
      have hne : y ≠ x := fun e => hnd'.1 (e ▸ hy)
      exact (List.mem_erase_of_ne hne).mpr (hsub y (List.mem_cons_of_mem x hy))
    have ih := sumW6_sublist_le xs (L.erase x) hnd'.2 hxs
    have her := sumW6_erase L x hx
    simp only [sumW6]
    omega

theorem checkCert_sound (cap : Nat) :
    ∀ (cert : FBCert) (base avail S : List Nat),
      checkCert cap base avail cert = true →
      S.Nodup →
      (∀ y ∈ S, y ∈ avail) →
      isFishburnProp (base ++ S) →
      sumW6 base + sumW6 S ≤ cap
  | .prune, base, avail, S, hok, hnd, hsub, _ => by
    simp only [checkCert, decide_eq_true_eq] at hok
    have := sumW6_sublist_le S avail hnd hsub
    omega
  | .kill x a c b d rest, base, avail, S, hok, hnd, hsub, hfb => by
    simp only [checkCert, Bool.and_eq_true, List.contains_iff_mem] at hok
    rcases hok with ⟨⟨_, hbad⟩, hrest⟩
    by_cases hx : x ∈ S
    · exfalso
      apply isBadWitness_not_fishburn (base ++ S) (x :: base) _ a c b d hbad hfb
      intro y hy
      simp only [List.mem_cons, List.mem_append] at hy ⊢
      rcases hy with rfl | hb
      · exact Or.inr hx
      · exact Or.inl hb
    · apply checkCert_sound cap rest base (avail.erase x) S hrest hnd _ hfb
      intro y hy
      have hne : y ≠ x := fun e => hx (e ▸ hy)
      exact (List.mem_erase_of_ne hne).mpr (hsub y hy)
  | .branch x yes no, base, avail, S, hok, hnd, hsub, hfb => by
    simp only [checkCert, Bool.and_eq_true, List.contains_iff_mem] at hok
    rcases hok with ⟨⟨_, hyes⟩, hno⟩
    by_cases hx : x ∈ S
    · let S' := S.erase x
      have hndS' : S'.Nodup := hnd.erase x
      have hsubS' : ∀ y ∈ S', y ∈ avail.erase x := by
        intro y hy
        exact (List.mem_erase_of_ne (List.Nodup.mem_erase_iff hnd |>.mp hy).1).mpr
          (hsub y (List.mem_of_mem_erase hy))
      have hfb' : isFishburnProp ((x :: base) ++ S') := by
        intro a ha c hc
        have mem_iff : ∀ y, y ∈ (x :: base) ++ S' → y ∈ base ++ S := by
          intro y hy
          simp only [List.mem_append, List.mem_cons] at hy ⊢
          rcases hy with (rfl | hb) | hs
          · exact Or.inr hx
          · exact Or.inl hb
          · exact Or.inr (List.mem_of_mem_erase hs)
        have mem_iff_rev : ∀ y, y ∈ base ++ S → y ∈ (x :: base) ++ S' := by
          intro y hy
          simp only [List.mem_append, List.mem_cons] at hy ⊢
          rcases hy with hb | hs
          · exact Or.inl (Or.inr hb)
          · by_cases he : y = x
            · exact Or.inl (Or.inl he)
            · exact Or.inr ((List.mem_erase_of_ne he).mpr hs)
        rcases hfb a (mem_iff a ha) c (mem_iff c hc) with h | h
        · left; intro b hb hab; exact h b (mem_iff b hb) hab
        · right; intro d hd hcd; exact h d (mem_iff d hd) hcd
      have hres := checkCert_sound cap yes (x :: base) (avail.erase x) S' hyes hndS' hsubS' hfb'
      have hsumS : w6 x + sumW6 S' = sumW6 S := sumW6_erase S x hx
      simp only [sumW6] at hres
      omega
    · apply checkCert_sound cap no base (avail.erase x) S hno hnd _ hfb
      intro y hy
      have hne : y ≠ x := fun e => hx (e ▸ hy)
      exact (List.mem_erase_of_ne hne).mpr (hsub y hy)

def innerB4 : List Nat := [3, 5, 7, 9, 11, 13, 15, 17, 19, 21, 23, 25, 27, 29]

def maxM_cert : FBCert :=
  (.branch 3 (.branch 5 (.branch 9 (.branch 15 (.branch 17 (.kill 19 5 17 15 19 (.kill 21 3 17 15 21 (.kill 23 9 17 15 23 (.kill 25 3 17 15 25 (.kill 27 5 17 15 27 (.kill 29 3 17 15 29 (.branch 7 (.kill 11 5 9 7 11 .prune) .prune))))))) (.branch 23 (.kill 11 5 9 23 11 (.kill 13 3 9 23 13 (.kill 19 9 19 15 23 (.kill 21 9 21 15 23 (.kill 25 3 9 23 25 (.kill 27 5 9 23 27 (.kill 29 3 9 23 29 .prune))))))) (.branch 27 (.kill 7 5 9 7 27 (.kill 13 3 5 27 13 (.kill 19 5 19 15 27 (.kill 21 3 5 27 21 (.kill 25 5 25 15 27 (.kill 29 3 5 27 29 .prune)))))) (.branch 29 (.kill 7 3 9 7 29 (.kill 11 3 5 11 29 (.kill 19 3 5 19 29 (.kill 21 3 21 15 29 .prune)))) (.branch 7 (.kill 11 5 9 7 11 (.kill 13 3 9 7 13 (.kill 25 3 9 7 25 .prune))) (.branch 11 (.kill 13 3 5 11 13 (.kill 21 3 5 11 21 .prune)) (.branch 13 (.kill 19 3 5 19 13 .prune) .prune))))))) (.branch 17 (.branch 23 (.kill 11 5 9 23 11 (.kill 13 3 9 23 13 (.kill 25 3 9 23 25 (.kill 27 5 9 23 27 (.kill 29 3 9 23 29 (.branch 7 (.kill 19 5 17 7 19 .prune) .prune)))))) (.branch 27 (.kill 7 5 9 7 27 (.kill 13 3 5 27 13 (.kill 21 3 5 27 21 (.kill 29 3 5 27 29 (.branch 11 (.kill 19 9 17 11 19 .prune) .prune))))) (.branch 29 (.kill 7 3 9 7 29 (.kill 11 3 5 11 29 (.kill 19 3 5 19 29 (.branch 13 (.kill 21 9 17 13 21 .prune) .prune)))) (.branch 7 (.kill 11 5 9 7 11 (.kill 13 3 9 7 13 (.kill 19 5 17 7 19 .prune))) (.branch 11 (.kill 13 3 5 11 13 (.kill 19 9 17 11 19 .prune)) (.branch 13 (.kill 19 3 5 19 13 .prune) .prune)))))) (.branch 23 (.kill 11 5 9 23 11 (.kill 13 3 9 23 13 (.kill 25 3 9 23 25 (.kill 27 5 9 23 27 (.kill 29 3 9 23 29 .prune))))) (.branch 27 (.kill 7 5 9 7 27 (.kill 13 3 5 27 13 (.kill 21 3 5 27 21 (.kill 29 3 5 27 29 .prune)))) (.branch 29 (.kill 7 3 9 7 29 (.kill 11 3 5 11 29 (.kill 19 3 5 19 29 .prune))) (.branch 7 (.kill 11 5 9 7 11 (.kill 13 3 9 7 13 .prune)) (.branch 11 (.kill 13 3 5 11 13 .prune) .prune))))))) (.branch 15 (.branch 17 (.kill 19 5 17 15 19 (.kill 21 3 17 15 21 (.kill 25 3 17 15 25 (.kill 27 5 17 15 27 (.kill 29 3 17 15 29 (.branch 23 (.kill 11 11 17 15 23 .prune) .prune)))))) (.branch 23 (.branch 27 (.kill 11 5 11 23 27 (.kill 13 3 5 27 13 (.kill 19 5 19 15 27 (.kill 21 3 5 27 21 (.kill 25 5 25 15 27 (.kill 29 3 5 27 29 .prune)))))) (.branch 29 (.kill 11 3 5 11 29 (.kill 13 3 13 23 29 (.kill 19 3 5 19 29 (.kill 21 3 21 15 29 .prune)))) (.branch 7 (.branch 11 (.kill 13 3 5 11 13 (.kill 19 11 19 15 23 (.kill 21 3 5 11 21 .prune))) (.branch 13 (.kill 19 3 5 19 13 (.kill 21 13 21 15 23 .prune)) (.branch 19 (.kill 21 3 5 19 21 .prune) .prune))) (.branch 11 (.kill 13 3 5 11 13 (.kill 19 11 19 15 23 .prune)) (.branch 13 (.kill 19 3 5 19 13 .prune) .prune))))) (.branch 27 (.kill 13 3 5 27 13 (.kill 19 5 19 15 27 (.kill 21 3 5 27 21 (.kill 25 5 25 15 27 .prune)))) (.branch 29 (.kill 11 3 5 11 29 (.kill 19 3 5 19 29 (.kill 21 3 21 15 29 .prune))) (.branch 7 (.branch 11 (.kill 13 3 5 11 13 (.kill 21 3 5 11 21 .prune)) (.branch 13 (.kill 19 3 5 19 13 .prune) .prune)) (.branch 11 (.kill 13 3 5 11 13 .prune) .prune)))))) (.branch 17 (.branch 23 (.branch 27 (.kill 7 5 17 7 27 (.kill 11 5 11 23 27 (.kill 13 3 5 27 13 (.kill 21 3 5 27 21 (.kill 25 5 25 23 27 (.kill 29 3 5 27 29 .prune)))))) (.branch 29 (.kill 7 3 17 7 29 (.kill 11 3 5 11 29 (.kill 13 3 13 23 29 (.kill 19 3 5 19 29 .prune)))) (.branch 7 (.kill 19 5 17 7 19 (.kill 21 3 17 7 21 (.kill 25 3 17 7 25 .prune))) (.branch 11 (.kill 13 3 5 11 13 (.kill 21 3 5 11 21 .prune)) (.branch 13 (.kill 19 3 5 19 13 .prune) .prune))))) (.branch 27 (.kill 7 5 17 7 27 (.kill 13 3 5 27 13 (.kill 21 3 5 27 21 (.kill 29 3 5 27 29 .prune)))) (.branch 29 (.kill 7 3 17 7 29 (.kill 11 3 5 11 29 (.kill 19 3 5 19 29 .prune))) (.branch 7 (.kill 19 5 17 7 19 (.kill 21 3 17 7 21 .prune)) (.branch 11 (.kill 13 3 5 11 13 .prune) .prune))))) (.branch 23 (.branch 27 (.kill 11 5 11 23 27 (.kill 13 3 5 27 13 (.kill 21 3 5 27 21 (.kill 25 5 25 23 27 .prune)))) (.branch 29 (.kill 11 3 5 11 29 (.kill 13 3 13 23 29 (.kill 19 3 5 19 29 .prune))) (.branch 7 (.branch 11 (.kill 13 3 5 11 13 (.kill 21 3 5 11 21 .prune)) (.branch 13 (.kill 19 3 5 19 13 .prune) .prune)) (.branch 11 (.kill 13 3 5 11 13 .prune) .prune)))) (.branch 27 (.kill 13 3 5 27 13 (.kill 21 3 5 27 21 (.kill 29 3 5 27 29 .prune))) (.branch 29 (.kill 11 3 5 11 29 (.kill 19 3 5 19 29 .prune)) .prune)))))) (.branch 9 (.branch 15 (.branch 17 (.kill 19 9 17 15 19 (.kill 21 3 17 15 21 (.kill 23 9 17 15 23 (.kill 25 3 17 15 25 (.kill 29 3 17 15 29 (.branch 27 (.kill 7 7 17 15 27 .prune) .prune)))))) (.branch 23 (.kill 13 3 9 23 13 (.kill 19 9 19 15 23 (.kill 21 9 21 15 23 (.kill 25 3 9 23 25 (.kill 29 3 9 23 29 .prune))))) (.branch 27 (.branch 29 (.kill 7 3 9 7 29 (.kill 13 3 13 27 29 (.kill 19 3 9 19 29 (.kill 21 3 21 15 29 .prune)))) (.branch 7 (.kill 13 3 9 7 13 (.kill 19 7 19 15 27 (.kill 25 3 9 7 25 .prune))) (.branch 11 (.branch 13 (.kill 19 3 9 19 13 (.kill 25 13 25 15 27 .prune)) (.branch 19 (.kill 25 3 9 19 25 .prune) .prune)) (.branch 13 (.kill 19 3 9 19 13 .prune) .prune)))) (.branch 29 (.kill 7 3 9 7 29 (.kill 19 3 9 19 29 (.kill 21 3 21 15 29 .prune))) (.branch 7 (.kill 13 3 9 7 13 (.kill 25 3 9 7 25 .prune)) (.branch 11 (.branch 13 (.kill 19 3 9 19 13 .prune) .prune) .prune)))))) (.branch 17 (.branch 23 (.kill 11 9 17 11 23 (.kill 13 3 9 23 13 (.kill 25 3 9 23 25 (.kill 29 3 9 23 29 (.branch 27 (.kill 7 7 9 23 27 .prune) .prune))))) (.branch 27 (.branch 29 (.kill 7 3 9 7 29 (.kill 11 3 17 11 29 (.kill 13 3 13 27 29 (.kill 19 3 9 19 29 .prune)))) (.branch 7 (.kill 13 3 9 7 13 (.kill 21 3 17 7 21 (.kill 25 3 9 7 25 .prune))) (.branch 11 (.kill 19 9 17 11 19 (.kill 21 3 17 11 21 .prune)) (.branch 13 (.kill 19 3 9 19 13 .prune) .prune)))) (.branch 29 (.kill 7 3 9 7 29 (.kill 11 3 17 11 29 (.kill 19 3 9 19 29 .prune))) (.branch 7 (.kill 13 3 9 7 13 (.kill 21 3 17 7 21 .prune)) (.branch 11 (.kill 19 9 17 11 19 .prune) .prune))))) (.branch 23 (.kill 13 3 9 23 13 (.kill 25 3 9 23 25 (.kill 29 3 9 23 29 (.branch 27 (.kill 7 7 9 23 27 .prune) .prune)))) (.branch 27 (.branch 29 (.kill 7 3 9 7 29 (.kill 13 3 13 27 29 (.kill 19 3 9 19 29 .prune))) (.branch 7 (.kill 13 3 9 7 13 (.kill 25 3 9 7 25 .prune)) (.branch 11 (.branch 13 (.kill 19 3 9 19 13 .prune) .prune) .prune))) (.branch 29 (.kill 7 3 9 7 29 (.kill 19 3 9 19 29 .prune)) .prune))))) (.branch 15 (.branch 17 (.kill 21 3 17 15 21 (.kill 25 3 17 15 25 (.kill 29 3 17 15 29 (.branch 23 (.kill 11 11 17 15 23 (.kill 13 13 17 15 23 .prune)) (.branch 27 (.kill 7 7 17 15 27 .prune) .prune))))) (.branch 23 (.branch 27 (.branch 29 (.kill 13 3 13 23 29 (.kill 21 3 21 15 29 (.kill 25 3 25 15 29 (.branch 7 (.kill 11 7 11 23 27 .prune) .prune)))) (.branch 7 (.kill 11 7 11 23 27 (.kill 19 7 19 15 27 (.kill 25 7 25 15 27 .prune))) (.branch 11 (.kill 19 11 19 15 23 (.kill 21 11 21 15 23 .prune)) (.branch 13 (.kill 19 13 19 15 23 .prune) .prune)))) (.branch 29 (.kill 13 3 13 23 29 (.kill 21 3 21 15 29 (.kill 25 3 25 15 29 .prune))) (.branch 7 (.branch 11 (.kill 19 11 19 15 23 (.kill 21 11 21 15 23 .prune)) (.branch 13 (.kill 19 13 19 15 23 .prune) .prune)) (.branch 11 (.kill 19 11 19 15 23 .prune) .prune)))) (.branch 27 (.branch 29 (.kill 13 3 13 27 29 (.kill 21 3 21 15 29 (.kill 25 3 25 15 29 .prune))) (.branch 7 (.kill 19 7 19 15 27 (.kill 25 7 25 15 27 .prune)) (.branch 11 (.branch 13 (.kill 19 13 19 15 27 .prune) .prune) .prune))) (.branch 29 (.kill 21 3 21 15 29 (.kill 25 3 25 15 29 .prune)) .prune)))) (.branch 17 (.branch 23 (.branch 27 (.branch 29 (.kill 7 3 17 7 29 (.kill 11 3 17 11 29 (.kill 13 3 13 23 29 (.kill 21 3 21 27 29 .prune)))) (.branch 7 (.kill 11 7 11 23 27 (.kill 21 3 17 7 21 (.kill 25 3 17 7 25 .prune))) (.branch 11 (.kill 21 3 17 11 21 (.kill 25 3 17 11 25 .prune)) (.branch 13 (.branch 19 (.branch 21 (.kill 25 21 25 23 27 .prune) .prune) .prune) .prune)))) (.branch 29 (.kill 7 3 17 7 29 (.kill 11 3 17 11 29 (.kill 13 3 13 23 29 .prune))) (.branch 7 (.kill 21 3 17 7 21 (.kill 25 3 17 7 25 .prune)) (.branch 11 (.kill 21 3 17 11 21 .prune) .prune)))) (.branch 27 (.branch 29 (.kill 7 3 17 7 29 (.kill 11 3 17 11 29 (.kill 13 3 13 27 29 .prune))) (.branch 7 (.kill 21 3 17 7 21 (.kill 25 3 17 7 25 .prune)) (.branch 11 (.kill 21 3 17 11 21 .prune) .prune))) (.branch 29 (.kill 7 3 17 7 29 (.kill 11 3 17 11 29 .prune)) .prune))) (.branch 23 (.branch 27 (.branch 29 (.kill 13 3 13 23 29 (.kill 21 3 21 27 29 (.kill 25 3 25 23 29 .prune))) (.branch 7 (.kill 11 7 11 23 27 (.kill 25 7 25 23 27 .prune)) (.branch 11 (.kill 21 11 21 27 23 .prune) .prune))) (.branch 29 (.kill 13 3 13 23 29 (.kill 25 3 25 23 29 .prune)) .prune)) (.branch 27 (.branch 29 (.kill 13 3 13 27 29 (.kill 21 3 21 27 29 .prune)) .prune) .prune)))))) (.branch 5 (.branch 9 (.branch 15 (.branch 17 (.kill 19 5 17 15 19 (.kill 21 9 17 15 21 (.kill 23 9 17 15 23 (.kill 25 5 17 15 25 (.kill 27 5 17 15 27 (.branch 29 (.kill 7 7 17 15 29 .prune) .prune)))))) (.branch 23 (.kill 11 5 9 23 11 (.kill 19 9 19 15 23 (.kill 21 9 21 15 23 (.kill 25 5 9 23 25 (.kill 27 5 9 23 27 .prune))))) (.branch 27 (.kill 7 5 9 7 27 (.kill 19 5 19 15 27 (.kill 21 5 9 21 27 (.kill 25 5 25 15 27 .prune)))) (.branch 29 (.branch 7 (.kill 11 5 9 7 11 (.kill 21 7 21 15 29 (.kill 25 5 9 7 25 .prune))) (.branch 11 (.kill 21 5 9 21 11 (.kill 25 11 25 15 29 .prune)) (.branch 13 (.branch 19 (.branch 21 (.kill 25 5 9 21 25 .prune) .prune) .prune) .prune))) (.branch 7 (.kill 11 5 9 7 11 (.kill 25 5 9 7 25 .prune)) (.branch 11 (.kill 21 5 9 21 11 .prune) .prune)))))) (.branch 17 (.branch 23 (.kill 11 5 9 23 11 (.kill 13 9 17 13 23 (.kill 25 5 9 23 25 (.kill 27 5 9 23 27 (.branch 29 (.kill 7 7 9 23 29 .prune) .prune))))) (.branch 27 (.kill 7 5 9 7 27 (.kill 13 5 17 13 27 (.kill 21 5 9 21 27 (.branch 29 (.kill 11 5 11 29 27 .prune) .prune)))) (.branch 29 (.branch 7 (.kill 11 5 9 7 11 (.kill 19 5 17 7 19 (.kill 25 5 9 7 25 .prune))) (.branch 11 (.kill 19 9 17 11 19 (.kill 21 5 9 21 11 .prune)) (.branch 13 (.kill 19 5 17 13 19 .prune) .prune))) (.branch 7 (.kill 11 5 9 7 11 (.kill 19 5 17 7 19 .prune)) (.branch 11 (.kill 19 9 17 11 19 .prune) .prune))))) (.branch 23 (.kill 11 5 9 23 11 (.kill 25 5 9 23 25 (.kill 27 5 9 23 27 (.branch 29 (.kill 7 7 9 23 29 .prune) .prune)))) (.branch 27 (.kill 7 5 9 7 27 (.kill 21 5 9 21 27 (.branch 29 (.kill 11 5 11 29 27 .prune) .prune))) (.branch 29 (.branch 7 (.kill 11 5 9 7 11 (.kill 25 5 9 7 25 .prune)) (.branch 11 (.kill 21 5 9 21 11 .prune) .prune)) .prune))))) (.branch 15 (.branch 17 (.kill 19 5 17 15 19 (.kill 25 5 17 15 25 (.kill 27 5 17 15 27 (.branch 23 (.kill 11 11 17 15 23 (.kill 13 13 17 15 23 .prune)) (.branch 29 (.kill 7 7 17 15 29 .prune) .prune))))) (.branch 23 (.branch 27 (.kill 11 5 11 23 27 (.kill 19 5 19 15 27 (.kill 25 5 25 15 27 (.branch 29 (.branch 7 (.kill 13 7 13 23 29 .prune) .prune) .prune)))) (.branch 29 (.branch 7 (.kill 13 7 13 23 29 (.kill 21 7 21 15 29 (.kill 25 7 25 15 29 .prune))) (.branch 11 (.kill 19 11 19 15 23 (.kill 21 11 21 15 23 .prune)) (.branch 13 (.kill 19 13 19 15 23 .prune) .prune))) (.branch 7 (.branch 11 (.kill 19 11 19 15 23 (.kill 21 11 21 15 23 .prune)) (.branch 13 (.kill 19 13 19 15 23 .prune) .prune)) (.branch 11 (.kill 19 11 19 15 23 .prune) .prune)))) (.branch 27 (.kill 19 5 19 15 27 (.kill 25 5 25 15 27 (.branch 29 (.kill 11 5 11 29 27 .prune) .prune))) (.branch 29 (.branch 7 (.kill 21 7 21 15 29 (.kill 25 7 25 15 29 .prune)) (.branch 11 (.kill 21 11 21 15 29 .prune) .prune)) .prune)))) (.branch 17 (.branch 23 (.branch 27 (.kill 7 5 17 7 27 (.kill 11 5 11 23 27 (.kill 13 5 17 13 27 (.kill 25 5 25 23 27 .prune)))) (.branch 29 (.branch 7 (.kill 13 7 13 23 29 (.kill 19 5 17 7 19 (.kill 25 5 17 7 25 .prune))) (.branch 11 (.branch 13 (.kill 19 5 17 13 19 (.kill 25 5 17 13 25 .prune)) (.branch 19 (.kill 25 19 25 23 29 .prune) .prune)) (.branch 13 (.kill 19 5 17 13 19 .prune) .prune))) (.branch 7 (.kill 19 5 17 7 19 (.kill 25 5 17 7 25 .prune)) (.branch 11 (.branch 13 (.kill 19 5 17 13 19 .prune) .prune) .prune)))) (.branch 27 (.kill 7 5 17 7 27 (.kill 13 5 17 13 27 (.branch 29 (.kill 11 5 11 29 27 .prune) .prune))) (.branch 29 (.branch 7 (.kill 19 5 17 7 19 (.kill 25 5 17 7 25 .prune)) (.branch 11 (.branch 13 (.kill 19 5 17 13 19 .prune) .prune) .prune)) .prune))) (.branch 23 (.branch 27 (.kill 11 5 11 23 27 (.kill 25 5 25 23 27 (.branch 29 (.kill 19 5 19 29 27 .prune) .prune))) (.branch 29 (.branch 7 (.kill 13 7 13 23 29 (.kill 25 7 25 23 29 .prune)) (.branch 11 (.branch 13 (.kill 19 13 19 29 23 .prune) .prune) .prune)) .prune)) (.branch 27 (.branch 29 (.kill 11 5 11 29 27 (.kill 19 5 19 29 27 .prune)) .prune) .prune))))) (.branch 9 (.branch 15 (.branch 17 (.kill 19 9 17 15 19 (.kill 21 9 17 15 21 (.kill 23 9 17 15 23 (.branch 27 (.kill 7 7 17 15 27 (.kill 13 13 17 15 27 .prune)) (.branch 29 (.kill 7 7 17 15 29 .prune) .prune))))) (.branch 23 (.kill 19 9 19 15 23 (.kill 21 9 21 15 23 (.branch 27 (.kill 7 7 9 23 27 (.branch 29 (.branch 11 (.kill 13 11 13 27 29 .prune) .prune) .prune)) (.branch 29 (.kill 7 7 9 23 29 .prune) .prune)))) (.branch 27 (.branch 29 (.branch 7 (.kill 19 7 19 15 27 (.kill 21 7 21 15 29 (.kill 25 7 25 15 27 .prune))) (.branch 11 (.kill 13 11 13 27 29 (.kill 21 11 21 15 29 .prune)) (.branch 13 (.kill 19 13 19 15 27 .prune) .prune))) (.branch 7 (.kill 19 7 19 15 27 (.kill 25 7 25 15 27 .prune)) (.branch 11 (.branch 13 (.kill 19 13 19 15 27 .prune) .prune) .prune))) (.branch 29 (.branch 7 (.kill 21 7 21 15 29 (.kill 25 7 25 15 29 .prune)) (.branch 11 (.kill 21 11 21 15 29 .prune) .prune)) .prune)))) (.branch 17 (.branch 23 (.kill 11 9 17 11 23 (.kill 13 9 17 13 23 (.branch 27 (.kill 7 7 9 23 27 (.kill 21 9 21 27 23 .prune)) (.branch 29 (.kill 7 7 9 23 29 .prune) .prune)))) (.branch 27 (.branch 29 (.branch 7 (.branch 11 (.kill 13 11 13 27 29 (.kill 19 9 17 11 19 (.kill 21 9 17 11 21 .prune))) (.branch 13 (.kill 19 9 17 13 19 (.kill 21 9 17 13 21 .prune)) (.branch 19 (.kill 21 19 21 27 29 .prune) .prune))) (.branch 11 (.kill 13 11 13 27 29 (.kill 19 9 17 11 19 .prune)) (.branch 13 (.kill 19 9 17 13 19 .prune) .prune))) (.branch 7 (.branch 11 (.kill 19 9 17 11 19 (.kill 21 9 17 11 21 .prune)) (.branch 13 (.kill 19 9 17 13 19 .prune) .prune)) (.branch 11 (.kill 19 9 17 11 19 .prune) .prune))) (.branch 29 (.branch 7 (.branch 11 (.kill 19 9 17 11 19 (.kill 21 9 17 11 21 .prune)) (.branch 13 (.kill 19 9 17 13 19 .prune) .prune)) (.branch 11 (.kill 19 9 17 11 19 .prune) .prune)) .prune))) (.branch 23 (.branch 27 (.kill 7 7 9 23 27 (.kill 21 9 21 27 23 (.branch 29 (.kill 19 9 19 29 23 .prune) .prune))) (.branch 29 (.kill 7 7 9 23 29 (.kill 19 9 19 29 23 .prune)) .prune)) (.branch 27 (.branch 29 (.branch 7 (.branch 11 (.kill 13 11 13 27 29 (.kill 21 11 21 27 29 .prune)) (.branch 13 (.kill 19 13 19 29 27 .prune) .prune)) (.branch 11 (.kill 13 11 13 27 29 .prune) .prune)) .prune) .prune)))) (.branch 15 (.branch 17 (.branch 23 (.kill 11 11 17 15 23 (.kill 13 13 17 15 23 (.branch 27 (.kill 7 7 17 15 27 (.branch 29 (.branch 19 (.kill 21 19 21 27 29 .prune) .prune) .prune)) (.branch 29 (.kill 7 7 17 15 29 .prune) .prune)))) (.branch 27 (.kill 7 7 17 15 27 (.kill 13 13 17 15 27 (.branch 29 (.kill 11 11 17 15 29 .prune) .prune))) (.branch 29 (.kill 7 7 17 15 29 (.kill 11 11 17 15 29 .prune)) .prune))) (.branch 23 (.branch 27 (.branch 29 (.branch 7 (.kill 11 7 11 23 27 (.kill 13 7 13 23 29 (.kill 19 7 19 15 27 .prune))) (.branch 11 (.kill 13 11 13 27 29 (.kill 19 11 19 15 23 .prune)) (.branch 13 (.kill 19 13 19 15 23 .prune) .prune))) (.branch 7 (.kill 11 7 11 23 27 (.kill 19 7 19 15 27 .prune)) (.branch 11 (.kill 19 11 19 15 23 .prune) .prune))) (.branch 29 (.branch 7 (.kill 13 7 13 23 29 (.kill 21 7 21 15 29 .prune)) (.branch 11 (.kill 19 11 19 15 23 .prune) .prune)) .prune)) (.branch 27 (.branch 29 (.branch 7 (.kill 19 7 19 15 27 (.kill 21 7 21 15 29 .prune)) (.branch 11 (.kill 13 11 13 27 29 .prune) .prune)) .prune) .prune))) (.branch 17 (.branch 23 (.branch 27 (.branch 29 (.branch 7 (.kill 11 7 11 23 27 (.kill 13 7 13 23 29 (.kill 25 7 25 23 27 .prune))) (.branch 11 (.kill 13 11 13 27 29 (.kill 21 11 21 27 23 .prune)) (.branch 13 (.kill 19 13 19 29 23 .prune) .prune))) (.branch 7 (.kill 11 7 11 23 27 (.kill 25 7 25 23 27 .prune)) (.branch 11 (.kill 21 11 21 27 23 .prune) .prune))) (.branch 29 (.branch 7 (.kill 13 7 13 23 29 (.kill 25 7 25 23 29 .prune)) (.branch 11 (.branch 13 (.kill 19 13 19 29 23 .prune) .prune) .prune)) .prune)) (.branch 27 (.branch 29 (.branch 7 (.branch 11 (.kill 13 11 13 27 29 (.kill 21 11 21 27 29 .prune)) (.branch 13 (.kill 19 13 19 29 27 .prune) .prune)) (.branch 11 (.kill 13 11 13 27 29 .prune) .prune)) .prune) .prune)) (.branch 23 (.branch 27 (.branch 29 (.branch 7 (.kill 11 7 11 23 27 (.kill 13 7 13 23 29 .prune)) (.branch 11 (.kill 13 11 13 27 29 .prune) .prune)) .prune) .prune) .prune))))))

theorem maxM_cert_ok : checkCert 26 [] innerB4 maxM_cert = true := by decide

theorem maxM_b4_le_26 (S : List Nat) (hnd : S.Nodup)
    (hsub : ∀ y ∈ S, y ∈ innerB4) (hfb : isFishburnProp S) :
    sumW6 S ≤ 26 := by
  have := checkCert_sound 26 maxM_cert [] innerB4 S maxM_cert_ok hnd hsub hfb
  simpa [sumW6] using this

end Lambda6MaxM

#print axioms Lambda6MaxM.maxM_b4_le_26
