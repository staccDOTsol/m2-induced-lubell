/-
  R3Core.lean - Unified core definitions, soundness, LYM, Fishburn structure,
  and S_6/complement symmetry for the end-to-end Lean 4.37.1 proof of
  lambda_6(M_2) = 22/15 and R_3^*(B | M_2) = 6.
  Zero Mathlib, zero `sorry`, zero `native_decide`, standard axioms only.
  Author: Jarett Dunn (@staccoverflow).
-/
import R3LYMCore

namespace R3Exact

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

def isInduced2C2 (a b c d : Nat) : Bool :=
  isLt a b && isLt c d &&
  !isSub a c && !isSub c a && !isSub a d && !isSub d a &&
  !isSub b c && !isSub c b && !isSub b d && !isSub d b

def isAntichainProp (A : List Nat) : Prop :=
  ∀ a, a ∈ A → ∀ b, b ∈ A → a ≠ b → isComp a b = false

def isFishburnProp (F : List Nat) : Prop :=
  ∀ a, a ∈ F → ∀ c, c ∈ F →
    (∀ b, b ∈ F → isLt a b = true → isLt c b = true) ∨
    (∀ d, d ∈ F → isLt c d = true → isLt a d = true)

def isBadWitness (S : List Nat) (a c b d : Nat) : Bool :=
  S.contains a && S.contains b && S.contains c && S.contains d &&
  isLt a b && isLt c d && !isLt c b && !isLt a d

def i15Pool : List Nat :=
  [32, 34, 36, 38, 40, 42, 44, 46, 48, 50, 52, 54, 56, 58, 60, 62]

def b6Domain : List Nat := List.range' 1 62

def compMask (x : Nat) : Nat := 63 ^^^ x

-- ============================================================
-- Basic partial-order and list-sum lemmas
-- ============================================================

theorem isSub_iff_and (a b : Nat) : isSub a b = true ↔ a &&& b = a := by
  simp [isSub, beq_iff_eq]

theorem isSub_refl (a : Nat) : isSub a a = true := by
  simp [isSub, Nat.and_self]

theorem isSub_antisymm {a b : Nat} (h1 : isSub a b = true) (h2 : isSub b a = true) : a = b := by
  rw [isSub_iff_and] at h1 h2; rw [← h1, Nat.and_comm, h2]

theorem isSub_trans {a b c : Nat} (h1 : isSub a b = true) (h2 : isSub b c = true) : isSub a c = true := by
  rw [isSub_iff_and] at h1 h2 ⊢
  calc a &&& c = (a &&& b) &&& c := by rw [h1]
    _ = a &&& (b &&& c) := Nat.and_assoc a b c
    _ = a &&& b := by rw [h2]
    _ = a := h1

theorem isLt_irrefl (a : Nat) : isLt a a = false := by simp [isLt]

theorem isLt_trans {a b c : Nat} (h1 : isLt a b = true) (h2 : isLt b c = true) : isLt a c = true := by
  simp only [isLt, Bool.and_eq_true, bne_iff_ne] at h1 h2 ⊢
  refine ⟨fun heq => by subst heq; exact h1.1 (isSub_antisymm h1.2 h2.2), isSub_trans h1.2 h2.2⟩

theorem isComp_symm (a b : Nat) : isComp a b = isComp b a := by
  simp [isComp, Bool.or_comm]

theorem sumW6_append : ∀ (A B : List Nat), sumW6 (A ++ B) = sumW6 A + sumW6 B
  | [], B => by simp [sumW6]
  | x :: xs, B => by simp [sumW6, sumW6_append xs B]; omega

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
        have := sumW6_erase t x ht; omega

theorem sumW6_sublist_le : ∀ (S L : List Nat), S.Nodup → (∀ y ∈ S, y ∈ L) → sumW6 S ≤ sumW6 L
  | [], _, _, _ => Nat.zero_le _
  | x :: xs, L, hnd, hsub => by
    have hnd' := List.nodup_cons.mp hnd
    have hx : x ∈ L := hsub x List.mem_cons_self
    have hxs : ∀ y ∈ xs, y ∈ L.erase x := by
      intro y hy
      exact (List.mem_erase_of_ne (fun e => by subst e; exact hnd'.1 hy)).mpr
        (hsub y (List.mem_cons_of_mem x hy))
    have ih := sumW6_sublist_le xs (L.erase x) hnd'.2 hxs
    have her := sumW6_erase L x hx
    simp only [sumW6]; omega

theorem w6_le_sumW6 {S : List Nat} {x : Nat} (hx : x ∈ S) : w6 x ≤ sumW6 S := by
  have := sumW6_erase S x hx; omega

theorem sumW6_filter_split (F : List Nat) (p : Nat → Bool) :
    sumW6 (F.filter p) + sumW6 (F.filter (fun x => !p x)) = sumW6 F := by
  induction F with
  | nil => simp [sumW6]
  | cons x xs ih =>
    cases hp : p x <;> simp [hp, sumW6] <;> omega

theorem isFishburnProp_mono {F G : List Nat} (hsub : ∀ y ∈ G, y ∈ F)
    (hfb : isFishburnProp F) : isFishburnProp G := by
  intro a ha c hc
  rcases hfb a (hsub a ha) c (hsub c hc) with h | h
  · left; intro b hb hab; exact h b (hsub b hb) hab
  · right; intro d hd hcd; exact h d (hsub d hd) hcd

theorem isFishburnProp_no_induced2C2 {F : List Nat} (hfb : isFishburnProp F)
    {a b c d : Nat} (ha : a ∈ F) (hb : b ∈ F) (hc : c ∈ F) (hd : d ∈ F) :
    isInduced2C2 a b c d = false := by
  cases h : isInduced2C2 a b c d
  · rfl
  · exfalso
    simp only [isInduced2C2, Bool.and_eq_true, Bool.not_eq_true'] at h
    rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨hab, hcd⟩, _⟩, _⟩, had⟩, _⟩, _⟩, hcb⟩, _⟩, _⟩
    rcases hfb a ha c hc with hl | hr
    · have := hl b hb hab
      simp only [isLt, Bool.and_eq_true] at this
      rw [hcb] at this; exact Bool.false_ne_true this.2
    · have := hr d hd hcd
      simp only [isLt, Bool.and_eq_true] at this
      rw [had] at this; exact Bool.false_ne_true this.2

theorem isBadWitness_not_fishburn (F S : List Nat) (hSF : ∀ y ∈ S, y ∈ F)
    (a c b d : Nat) (hbad : isBadWitness S a c b d = true)
    (hfb : isFishburnProp F) : False := by
  simp only [isBadWitness, Bool.and_eq_true, List.contains_iff_mem, Bool.not_eq_true'] at hbad
  rcases hbad with ⟨⟨⟨⟨⟨⟨⟨ha, hb⟩, hc⟩, hd⟩, hab⟩, hcd⟩, hncb⟩, hnad⟩
  rcases hfb a (hSF a ha) c (hSF c hc) with h | h
  · have := h b (hSF b hb) hab; rw [hncb] at this; exact Bool.false_ne_true this
  · have := h d (hSF d hd) hcd; rw [hnad] at this; exact Bool.false_ne_true this

-- ============================================================
-- Certificate types and exact soundness
-- ============================================================

inductive FBCert where
  | prune : FBCert
  | kill (x a c b d : Nat) (rest : FBCert) : FBCert
  | branch (x : Nat) (yes no : FBCert) : FBCert

def checkFBCert (cap : Nat) (base avail : List Nat) : FBCert → Bool
  | .prune => sumW6 base + sumW6 avail ≤ cap
  | .kill x a c b d rest =>
    avail.contains x && isBadWitness (x :: base) a c b d &&
    checkFBCert cap base (avail.erase x) rest
  | .branch x yes no =>
    avail.contains x &&
    checkFBCert cap (x :: base) (avail.erase x) yes &&
    checkFBCert cap base (avail.erase x) no

theorem checkFBCert_sound (cap : Nat) :
    ∀ (cert : FBCert) (base avail S : List Nat),
      checkFBCert cap base avail cert = true →
      S.Nodup → (∀ y ∈ S, y ∈ avail) → isFishburnProp (base ++ S) →
      sumW6 base + sumW6 S ≤ cap
  | .prune, base, avail, S, hok, hnd, hsub, _ => by
    simp only [checkFBCert, decide_eq_true_eq] at hok
    have := sumW6_sublist_le S avail hnd hsub; omega
  | .kill x a c b d rest, base, avail, S, hok, hnd, hsub, hfb => by
    simp only [checkFBCert, Bool.and_eq_true, List.contains_iff_mem] at hok
    rcases hok with ⟨⟨_, hbad⟩, hrest⟩
    by_cases hx : x ∈ S
    · exfalso
      apply isBadWitness_not_fishburn (base ++ S) (x :: base) _ a c b d hbad hfb
      intro y hy; simp only [List.mem_cons, List.mem_append] at hy ⊢
      rcases hy with rfl | hb
      · exact Or.inr hx
      · exact Or.inl hb
    · apply checkFBCert_sound cap rest base (avail.erase x) S hrest hnd _ hfb
      intro y hy; exact (List.mem_erase_of_ne (fun e => by subst e; exact hx hy)).mpr (hsub y hy)
  | .branch x yes no, base, avail, S, hok, hnd, hsub, hfb => by
    simp only [checkFBCert, Bool.and_eq_true, List.contains_iff_mem] at hok
    rcases hok with ⟨⟨_, hyes⟩, hno⟩
    by_cases hx : x ∈ S
    · let S' := S.erase x
      have hfb' : isFishburnProp ((x :: base) ++ S') := isFishburnProp_mono (fun y hy => by
        simp only [List.mem_append, List.mem_cons] at hy ⊢
        rcases hy with (rfl | hb) | hs
        · exact Or.inr hx
        · exact Or.inl hb
        · exact Or.inr (List.mem_of_mem_erase hs)) hfb
      have hres := checkFBCert_sound cap yes (x :: base) (avail.erase x) S' hyes
        (hnd.erase x) (fun y hy => (List.mem_erase_of_ne (hnd.mem_erase_iff.mp hy).1).mpr
          (hsub y (List.mem_of_mem_erase hy))) hfb'
      have hs := sumW6_erase S x hx; change w6 x + sumW6 S' = sumW6 S at hs
      simp only [sumW6] at hres; omega
    · apply checkFBCert_sound cap no base (avail.erase x) S hno hnd _ hfb
      intro y hy; exact (List.mem_erase_of_ne (fun e => by subst e; exact hx hy)).mpr (hsub y hy)

inductive ACCert where
  | prune : ACCert
  | kill (x a : Nat) (rest : ACCert) : ACCert
  | branch (x : Nat) (yes no : ACCert) : ACCert

def checkAC (cap : Nat) (base avail : List Nat) : ACCert → Bool
  | .prune => sumW6 base + sumW6 avail ≤ cap
  | .kill x a rest => avail.contains x && base.contains a && isComp x a &&
      checkAC cap base (avail.erase x) rest
  | .branch x yes no => avail.contains x &&
      checkAC cap (x :: base) (avail.erase x) yes &&
      checkAC cap base (avail.erase x) no

theorem checkAC_sound (cap : Nat) :
    ∀ (cert : ACCert) (base avail S : List Nat),
      checkAC cap base avail cert = true →
      S.Nodup → (∀ y ∈ S, y ∈ avail) → (∀ y ∈ S, y ∉ base) →
      isAntichainProp (base ++ S) → sumW6 base + sumW6 S ≤ cap
  | .prune, base, avail, S, hok, hnd, hsub, _, _ => by
    simp only [checkAC, decide_eq_true_eq] at hok
    have := sumW6_sublist_le S avail hnd hsub; omega
  | .kill x a rest, base, avail, S, hok, hnd, hsub, hdisj, hac => by
    simp only [checkAC, Bool.and_eq_true, List.contains_iff_mem] at hok
    rcases hok with ⟨⟨⟨_, ha⟩, hcomp⟩, hrest⟩
    by_cases hx : x ∈ S
    · exfalso
      have hne : x ≠ a := fun e => hdisj x hx (e ▸ ha)
      have := hac x (List.mem_append_right base hx) a (List.mem_append_left S ha) hne
      rw [hcomp] at this; exact Bool.false_ne_true this.symm
    · apply checkAC_sound cap rest base (avail.erase x) S hrest hnd _ hdisj hac
      intro y hy; exact (List.mem_erase_of_ne (fun e => by subst e; exact hx hy)).mpr (hsub y hy)
  | .branch x yes no, base, avail, S, hok, hnd, hsub, hdisj, hac => by
    simp only [checkAC, Bool.and_eq_true, List.contains_iff_mem] at hok
    rcases hok with ⟨⟨_, hyes⟩, hno⟩
    by_cases hx : x ∈ S
    · let S' := S.erase x
      have hres := checkAC_sound cap yes (x :: base) (avail.erase x) S' hyes
        (hnd.erase x)
        (fun y hy => (List.mem_erase_of_ne (hnd.mem_erase_iff.mp hy).1).mpr
          (hsub y (List.mem_of_mem_erase hy)))
        (fun y hy hm => by
          rcases List.mem_cons.mp hm with rfl | hb
          · exact (hnd.mem_erase_iff.mp hy).1 rfl
          · exact hdisj y (List.mem_of_mem_erase hy) hb)
        (fun a ha b hb hne => by
          have mi : ∀ y, y ∈ (x :: base) ++ S' → y ∈ base ++ S := fun y hy => by
            simp only [List.mem_append, List.mem_cons] at hy ⊢
            rcases hy with (rfl | hb) | hs
            · exact Or.inr hx
            · exact Or.inl hb
            · exact Or.inr (List.mem_of_mem_erase hs)
          exact hac a (mi a ha) b (mi b hb) hne)
      have hs := sumW6_erase S x hx; change w6 x + sumW6 S' = sumW6 S at hs
      simp only [sumW6] at hres; omega
    · apply checkAC_sound cap no base (avail.erase x) S hno hnd _ hdisj hac
      intro y hy; exact (List.mem_erase_of_ne (fun e => by subst e; exact hx hy)).mpr (hsub y hy)

inductive ExtCert where
  | prune : ExtCert
  | killTCap (x : Nat) (rest : ExtCert) : ExtCert
  | killTAC (x a : Nat) (rest : ExtCert) : ExtCert
  | killTFB (x a c b d : Nat) (rest : ExtCert) : ExtCert
  | killMFB (x a c b d : Nat) (rest : ExtCert) : ExtCert
  | branchT (x : Nat) (yes no : ExtCert) : ExtCert
  | branchM (x : Nat) (yes no : ExtCert) : ExtCert
  | leafI (ac : ACCert) : ExtCert

def checkExt (maxWT maxWM maxICap : Nat) (Nm Tbase Mbase Tav Mav Iav : List Nat) : ExtCert → Bool
  | .prune =>
    let ubT := min (sumW6 Tbase + sumW6 Tav) maxWT
    let ubM := min (sumW6 Mbase + sumW6 Mav) maxWM
    let ubI := min (sumW6 Iav) maxICap
    let ubTI := min (ubT + ubI) 60
    sumW6 Nm + ubTI + ubM ≤ 88
  | .killTCap x rest => Tav.contains x && (sumW6 Tbase + w6 x > maxWT) &&
      checkExt maxWT maxWM maxICap Nm Tbase Mbase (Tav.erase x) Mav Iav rest
  | .killTAC x a rest => Tav.contains x && Tbase.contains a && isComp x a &&
      checkExt maxWT maxWM maxICap Nm Tbase Mbase (Tav.erase x) Mav Iav rest
  | .killTFB x a c b d rest => Tav.contains x &&
      isBadWitness (x :: (Nm ++ Tbase ++ Mbase)) a c b d &&
      checkExt maxWT maxWM maxICap Nm Tbase Mbase (Tav.erase x) Mav Iav rest
  | .killMFB x a c b d rest => Mav.contains x &&
      isBadWitness (x :: (Nm ++ Tbase ++ Mbase)) a c b d &&
      checkExt maxWT maxWM maxICap Nm Tbase Mbase Tav (Mav.erase x) Iav rest
  | .branchT x yes no => Tav.contains x &&
      checkExt maxWT maxWM maxICap Nm (x :: Tbase) Mbase (Tav.erase x) Mav
        (Iav.filter (fun z => !isComp x z)) yes &&
      checkExt maxWT maxWM maxICap Nm Tbase Mbase (Tav.erase x) Mav Iav no
  | .branchM x yes no => Mav.contains x &&
      checkExt maxWT maxWM maxICap Nm Tbase (x :: Mbase) Tav (Mav.erase x)
        (Iav.filter (fun z => !isComp x z)) yes &&
      checkExt maxWT maxWM maxICap Nm Tbase Mbase Tav (Mav.erase x) Iav no
  | .leafI ac => Tav.isEmpty && Mav.isEmpty &&
      sumW6 Nm + sumW6 Tbase + sumW6 Mbase ≤ 88 &&
      checkAC (88 - (sumW6 Nm + sumW6 Tbase + sumW6 Mbase)) [] Iav ac

theorem checkExt_sound (maxWT maxWM maxICap : Nat) :
    ∀ (cert : ExtCert) (Nm Tbase Mbase Tav Mav Iav TS MS IS : List Nat),
      checkExt maxWT maxWM maxICap Nm Tbase Mbase Tav Mav Iav cert = true →
      TS.Nodup → (∀ y ∈ TS, y ∈ Tav) → (∀ y ∈ TS, y ∉ Tbase) →
      MS.Nodup → (∀ y ∈ MS, y ∈ Mav) →
      IS.Nodup → (∀ y ∈ IS, y ∈ Iav) →
      isAntichainProp (Tbase ++ TS) → isAntichainProp IS →
      (∀ z ∈ IS, ∀ y ∈ (Tbase ++ TS), isComp y z = false) →
      (∀ z ∈ IS, ∀ y ∈ (Mbase ++ MS), isComp y z = false) →
      isFishburnProp (Nm ++ (Tbase ++ TS) ++ (Mbase ++ MS)) →
      sumW6 (Tbase ++ TS) ≤ maxWT → sumW6 (Mbase ++ MS) ≤ maxWM →
      sumW6 IS ≤ maxICap → sumW6 (Tbase ++ TS) + sumW6 IS ≤ 60 →
      sumW6 Nm + sumW6 (Tbase ++ TS) + sumW6 (Mbase ++ MS) + sumW6 IS ≤ 88
  | .prune, Nm, Tbase, Mbase, Tav, Mav, Iav, TS, MS, IS, hok,
      hndT, hsubT, _, hndM, hsubM, hndI, hsubI, _, _, _, _, _, hTcap, hMcap, hIcap, hTIcap => by
    simp only [checkExt, decide_eq_true_eq] at hok
    have hT := sumW6_sublist_le TS Tav hndT hsubT
    have hM := sumW6_sublist_le MS Mav hndM hsubM
    have hI := sumW6_sublist_le IS Iav hndI hsubI
    rw [sumW6_append] at hTcap hMcap hTIcap ⊢
    have hMsum := sumW6_append Mbase MS; omega
  | .killTCap x rest, Nm, Tbase, Mbase, Tav, Mav, Iav, TS, MS, IS, hok,
      hndT, hsubT, hdisjT, hndM, hsubM, hndI, hsubI, hT_ac, hI_ac, hIT, hIM, hfb,
      hTcap, hMcap, hIcap, hTIcap => by
    simp only [checkExt, Bool.and_eq_true, List.contains_iff_mem, decide_eq_true_eq] at hok
    rcases hok with ⟨⟨_, hgt⟩, hrest⟩
    by_cases hx : x ∈ TS
    · have := w6_le_sumW6 hx; rw [sumW6_append] at hTcap; omega
    · apply checkExt_sound maxWT maxWM maxICap rest Nm Tbase Mbase (Tav.erase x) Mav Iav TS MS IS
        hrest hndT _ hdisjT hndM hsubM hndI hsubI hT_ac hI_ac hIT hIM hfb hTcap hMcap hIcap hTIcap
      intro y hy; exact (List.mem_erase_of_ne (fun e => by subst e; exact hx hy)).mpr (hsubT y hy)
  | .killTAC x a rest, Nm, Tbase, Mbase, Tav, Mav, Iav, TS, MS, IS, hok,
      hndT, hsubT, hdisjT, hndM, hsubM, hndI, hsubI, hT_ac, hI_ac, hIT, hIM, hfb,
      hTcap, hMcap, hIcap, hTIcap => by
    simp only [checkExt, Bool.and_eq_true, List.contains_iff_mem] at hok
    rcases hok with ⟨⟨⟨_, ha⟩, hcomp⟩, hrest⟩
    by_cases hx : x ∈ TS
    · exfalso
      have hne : x ≠ a := fun e => hdisjT x hx (e ▸ ha)
      have := hT_ac x (List.mem_append_right Tbase hx) a (List.mem_append_left TS ha) hne
      rw [hcomp] at this; exact Bool.false_ne_true this.symm
    · apply checkExt_sound maxWT maxWM maxICap rest Nm Tbase Mbase (Tav.erase x) Mav Iav TS MS IS
        hrest hndT _ hdisjT hndM hsubM hndI hsubI hT_ac hI_ac hIT hIM hfb hTcap hMcap hIcap hTIcap
      intro y hy; exact (List.mem_erase_of_ne (fun e => by subst e; exact hx hy)).mpr (hsubT y hy)
  | .killTFB x a c b d rest, Nm, Tbase, Mbase, Tav, Mav, Iav, TS, MS, IS, hok,
      hndT, hsubT, hdisjT, hndM, hsubM, hndI, hsubI, hT_ac, hI_ac, hIT, hIM, hfb,
      hTcap, hMcap, hIcap, hTIcap => by
    simp only [checkExt, Bool.and_eq_true, List.contains_iff_mem] at hok
    rcases hok with ⟨⟨_, hbad⟩, hrest⟩
    by_cases hx : x ∈ TS
    · exfalso
      apply isBadWitness_not_fishburn (Nm ++ (Tbase ++ TS) ++ (Mbase ++ MS))
        (x :: (Nm ++ Tbase ++ Mbase)) _ a c b d hbad hfb
      intro y hy; simp only [List.mem_cons, List.mem_append] at hy ⊢
      rcases hy with rfl | ((hn | ht) | hm)
      · exact Or.inl (Or.inr (Or.inr hx))
      · exact Or.inl (Or.inl hn)
      · exact Or.inl (Or.inr (Or.inl ht))
      · exact Or.inr (Or.inl hm)
    · apply checkExt_sound maxWT maxWM maxICap rest Nm Tbase Mbase (Tav.erase x) Mav Iav TS MS IS
        hrest hndT _ hdisjT hndM hsubM hndI hsubI hT_ac hI_ac hIT hIM hfb hTcap hMcap hIcap hTIcap
      intro y hy; exact (List.mem_erase_of_ne (fun e => by subst e; exact hx hy)).mpr (hsubT y hy)
  | .killMFB x a c b d rest, Nm, Tbase, Mbase, Tav, Mav, Iav, TS, MS, IS, hok,
      hndT, hsubT, hdisjT, hndM, hsubM, hndI, hsubI, hT_ac, hI_ac, hIT, hIM, hfb,
      hTcap, hMcap, hIcap, hTIcap => by
    simp only [checkExt, Bool.and_eq_true, List.contains_iff_mem] at hok
    rcases hok with ⟨⟨_, hbad⟩, hrest⟩
    by_cases hx : x ∈ MS
    · exfalso
      apply isBadWitness_not_fishburn (Nm ++ (Tbase ++ TS) ++ (Mbase ++ MS))
        (x :: (Nm ++ Tbase ++ Mbase)) _ a c b d hbad hfb
      intro y hy; simp only [List.mem_cons, List.mem_append] at hy ⊢
      rcases hy with rfl | ((hn | ht) | hm)
      · exact Or.inr (Or.inr hx)
      · exact Or.inl (Or.inl hn)
      · exact Or.inl (Or.inr (Or.inl ht))
      · exact Or.inr (Or.inl hm)
    · apply checkExt_sound maxWT maxWM maxICap rest Nm Tbase Mbase Tav (Mav.erase x) Iav TS MS IS
        hrest hndT hsubT hdisjT hndM _ hndI hsubI hT_ac hI_ac hIT hIM hfb hTcap hMcap hIcap hTIcap
      intro y hy; exact (List.mem_erase_of_ne (fun e => by subst e; exact hx hy)).mpr (hsubM y hy)
  | .branchT x yes no, Nm, Tbase, Mbase, Tav, Mav, Iav, TS, MS, IS, hok,
      hndT, hsubT, hdisjT, hndM, hsubM, hndI, hsubI, hT_ac, hI_ac, hIT, hIM, hfb,
      hTcap, hMcap, hIcap, hTIcap => by
    simp only [checkExt, Bool.and_eq_true, List.contains_iff_mem] at hok
    rcases hok with ⟨⟨_, hyes⟩, hno⟩
    by_cases hx : x ∈ TS
    · let TS' := TS.erase x
      have hmem_eq : ∀ y, y ∈ (x :: Tbase) ++ TS' ↔ y ∈ Tbase ++ TS := fun y => by
        simp only [List.mem_append, List.mem_cons]; constructor
        · rintro ((rfl | hb) | hs); exact Or.inr hx; exact Or.inl hb; exact Or.inr (List.mem_of_mem_erase hs)
        · rintro (hb | hs); exact Or.inl (Or.inr hb)
          by_cases he : y = x
          · exact Or.inl (Or.inl he)
          · exact Or.inr ((List.mem_erase_of_ne he).mpr hs)
      have hsumT_eq : sumW6 ((x :: Tbase) ++ TS') = sumW6 (Tbase ++ TS) := by
        simp only [sumW6_append, sumW6]
        have := sumW6_erase TS x hx; change w6 x + sumW6 TS' = sumW6 TS at this; omega
      have hsubI' : ∀ z ∈ IS, z ∈ Iav.filter (fun z => !isComp x z) := fun z hz => by
        simp only [List.mem_filter, Bool.not_eq_true']
        exact ⟨hsubI z hz, hIT z hz x (List.mem_append_right Tbase hx)⟩
      have hres := checkExt_sound maxWT maxWM maxICap yes Nm (x :: Tbase) Mbase (Tav.erase x) Mav
        (Iav.filter (fun z => !isComp x z)) TS' MS IS hyes (hndT.erase x)
        (fun y hy => (List.mem_erase_of_ne (hndT.mem_erase_iff.mp hy).1).mpr
          (hsubT y (List.mem_of_mem_erase hy)))
        (fun y hy hm => by
          rcases List.mem_cons.mp hm with rfl | hb
          · exact (hndT.mem_erase_iff.mp hy).1 rfl
          · exact hdisjT y (List.mem_of_mem_erase hy) hb)
        hndM hsubM hndI hsubI'
        (fun a ha b hb hne => hT_ac a ((hmem_eq a).mp ha) b ((hmem_eq b).mp hb) hne)
        hI_ac (fun z hz y hy => hIT z hz y ((hmem_eq y).mp hy)) hIM
        (isFishburnProp_mono (fun y hy => by
          simp only [List.mem_append] at hy ⊢
          rcases hy with (hn | ht) | hm
          · exact Or.inl (Or.inl hn)
          · exact Or.inl (Or.inr (List.mem_append.mp ((hmem_eq y).mp (List.mem_append.mpr ht))))
          · exact Or.inr hm) hfb)
        (by omega) hMcap hIcap (by omega)
      omega
    · apply checkExt_sound maxWT maxWM maxICap no Nm Tbase Mbase (Tav.erase x) Mav Iav TS MS IS
        hno hndT _ hdisjT hndM hsubM hndI hsubI hT_ac hI_ac hIT hIM hfb hTcap hMcap hIcap hTIcap
      intro y hy; exact (List.mem_erase_of_ne (fun e => by subst e; exact hx hy)).mpr (hsubT y hy)
  | .branchM x yes no, Nm, Tbase, Mbase, Tav, Mav, Iav, TS, MS, IS, hok,
      hndT, hsubT, hdisjT, hndM, hsubM, hndI, hsubI, hT_ac, hI_ac, hIT, hIM, hfb,
      hTcap, hMcap, hIcap, hTIcap => by
    simp only [checkExt, Bool.and_eq_true, List.contains_iff_mem] at hok
    rcases hok with ⟨⟨_, hyes⟩, hno⟩
    by_cases hx : x ∈ MS
    · let MS' := MS.erase x
      have hmem_eq : ∀ y, y ∈ (x :: Mbase) ++ MS' ↔ y ∈ Mbase ++ MS := fun y => by
        simp only [List.mem_append, List.mem_cons]; constructor
        · rintro ((rfl | hb) | hs); exact Or.inr hx; exact Or.inl hb; exact Or.inr (List.mem_of_mem_erase hs)
        · rintro (hb | hs); exact Or.inl (Or.inr hb)
          by_cases he : y = x
          · exact Or.inl (Or.inl he)
          · exact Or.inr ((List.mem_erase_of_ne he).mpr hs)
      have hsumM_eq : sumW6 ((x :: Mbase) ++ MS') = sumW6 (Mbase ++ MS) := by
        simp only [sumW6_append, sumW6]
        have := sumW6_erase MS x hx; change w6 x + sumW6 MS' = sumW6 MS at this; omega
      have hsubI' : ∀ z ∈ IS, z ∈ Iav.filter (fun z => !isComp x z) := fun z hz => by
        simp only [List.mem_filter, Bool.not_eq_true']
        exact ⟨hsubI z hz, hIM z hz x (List.mem_append_right Mbase hx)⟩
      have hres := checkExt_sound maxWT maxWM maxICap yes Nm Tbase (x :: Mbase) Tav (Mav.erase x)
        (Iav.filter (fun z => !isComp x z)) TS MS' IS hyes hndT hsubT hdisjT (hndM.erase x)
        (fun y hy => (List.mem_erase_of_ne (hndM.mem_erase_iff.mp hy).1).mpr
          (hsubM y (List.mem_of_mem_erase hy)))
        hndI hsubI' hT_ac hI_ac hIT (fun z hz y hy => hIM z hz y ((hmem_eq y).mp hy))
        (isFishburnProp_mono (fun y hy => by
          simp only [List.mem_append] at hy ⊢
          rcases hy with (hn | ht) | hm
          · exact Or.inl (Or.inl hn)
          · exact Or.inl (Or.inr ht)
          · exact Or.inr (List.mem_append.mp ((hmem_eq y).mp (List.mem_append.mpr hm)))) hfb)
        hTcap (by omega) hIcap hTIcap
      omega
    · apply checkExt_sound maxWT maxWM maxICap no Nm Tbase Mbase Tav (Mav.erase x) Iav TS MS IS
        hno hndT hsubT hdisjT hndM _ hndI hsubI hT_ac hI_ac hIT hIM hfb hTcap hMcap hIcap hTIcap
      intro y hy; exact (List.mem_erase_of_ne (fun e => by subst e; exact hx hy)).mpr (hsubM y hy)
  | .leafI ac, Nm, Tbase, Mbase, Tav, Mav, Iav, TS, MS, IS, hok,
      _, hsubT, _, _, hsubM, hndI, hsubI, _, hI_ac, _, _, _, _, _, _, _ => by
    simp only [checkExt, Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff] at hok
    rcases hok with ⟨⟨⟨hTe, hMe⟩, hle⟩, hac_ok⟩
    subst hTe; subst hMe
    have hTS : TS = [] := List.eq_nil_iff_forall_not_mem.mpr (fun y hy => nomatch hsubT y hy)
    have hMS : MS = [] := List.eq_nil_iff_forall_not_mem.mpr (fun y hy => nomatch hsubM y hy)
    subst hTS; subst hMS
    have hI := checkAC_sound (88 - (sumW6 Nm + sumW6 Tbase + sumW6 Mbase)) ac [] Iav IS
      hac_ok hndI hsubI (fun _ _ h => nomatch h) (by simpa using hI_ac)
    simp only [List.append_nil, sumW6] at hI ⊢; omega

-- ============================================================
-- LYM bounds (via M2ExactRamsey.lym_ineq)
-- ============================================================

theorem w6_mul_12_eq_fact (x : Nat) (hx1 : 1 ≤ x) (hx2 : x ≤ 62) :
    12 * w6 x = M2ExactRamsey.fact (M2ExactRamsey.popCount 6 x) *
                M2ExactRamsey.fact (6 - M2ExactRamsey.popCount 6 x) := by
  have h : b6Domain.all (fun y =>
      (12 * w6 y) ==
      (M2ExactRamsey.fact (M2ExactRamsey.popCount 6 y) *
       M2ExactRamsey.fact (6 - M2ExactRamsey.popCount 6 y))) = true := by decide
  simp only [List.all_eq_true, b6Domain, List.mem_range', beq_iff_eq] at h
  exact h x ⟨x - 1, by omega, by omega⟩

theorem sumW6_mul_12_eq : ∀ (A : List Nat), (∀ x ∈ A, 1 ≤ x ∧ x ≤ 62) →
    12 * sumW6 A = (A.map (fun x =>
      M2ExactRamsey.fact (M2ExactRamsey.popCount 6 x) *
      M2ExactRamsey.fact (6 - M2ExactRamsey.popCount 6 x))).sum
  | [], _ => rfl
  | x :: xs, hbnd => by
    have hx := hbnd x List.mem_cons_self
    simp only [sumW6, List.map_cons, List.sum_cons, Nat.mul_add]
    rw [w6_mul_12_eq_fact x hx.1 hx.2, sumW6_mul_12_eq xs (fun y hy => hbnd y (List.mem_cons_of_mem x hy))]

theorem lym_antichain6 (A : List Nat) (hnd : A.Nodup)
    (hbnd : ∀ x ∈ A, 1 ≤ x ∧ x ≤ 62) (hac : isAntichainProp A) :
    sumW6 A ≤ 60 := by
  have hlym := M2ExactRamsey.lym_ineq 6 A hnd
    (fun x hx => by have := hbnd x hx; simp [Nat.shiftLeft_eq]; omega)
    (fun a ha b hb hne => by
      have := hac a ha b hb hne
      simp only [isComp, isSub, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at this
      simp only [M2ExactRamsey.isSub, beq_eq_false_iff_ne]; exact this.1)
  have hf6 : M2ExactRamsey.fact 6 = 720 := by decide
  rw [hf6, ← sumW6_mul_12_eq A hbnd] at hlym; omega

private theorem nodup_map_of_inj {f : Nat → Nat} : ∀ (L : List Nat), L.Nodup →
    (∀ a ∈ L, ∀ b ∈ L, f a = f b → a = b) → (L.map f).Nodup
  | [], _, _ => List.nodup_nil
  | x :: xs, hnd, hinj => by
    have hnd' := List.nodup_cons.mp hnd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨fun hm => by
      obtain ⟨y, hy, hfy⟩ := List.mem_map.mp hm
      have heq := hinj y (List.mem_cons_of_mem x hy) x List.mem_cons_self hfy
      subst heq; exact hnd'.1 hy,
      nodup_map_of_inj xs hnd'.2 (fun a ha b hb => hinj a (List.mem_cons_of_mem x ha) b (List.mem_cons_of_mem x hb))⟩

theorem w6_i15_pointwise (z : Nat) (hz : z ∈ i15Pool) :
    4 * w6 z ≤ 3 * (M2ExactRamsey.fact (M2ExactRamsey.popCount 4 ((z - 32) / 2)) *
                    M2ExactRamsey.fact (4 - M2ExactRamsey.popCount 4 ((z - 32) / 2))) := by
  have h : i15Pool.all (fun y =>
      (4 * w6 y) ≤ (3 * (M2ExactRamsey.fact (M2ExactRamsey.popCount 4 ((y - 32) / 2)) *
                         M2ExactRamsey.fact (4 - M2ExactRamsey.popCount 4 ((y - 32) / 2))))) = true := by
    decide
  simp only [List.all_eq_true, decide_eq_true_eq] at h; exact h z hz

theorem sumW6_i15_le : ∀ (I : List Nat), (∀ z ∈ I, z ∈ i15Pool) →
    4 * sumW6 I ≤ 3 * ((I.map (fun z => (z - 32) / 2)).map (fun s =>
      M2ExactRamsey.fact (M2ExactRamsey.popCount 4 s) *
      M2ExactRamsey.fact (4 - M2ExactRamsey.popCount 4 s))).sum
  | [], _ => by simp [sumW6]
  | z :: zs, hsub => by
    have hz := w6_i15_pointwise z (hsub z List.mem_cons_self)
    have hzs := sumW6_i15_le zs (fun y hy => hsub y (List.mem_cons_of_mem z hy))
    simp only [sumW6, List.map_cons, List.sum_cons, Nat.mul_add]; omega

theorem lym_I15 (I : List Nat) (hnd : I.Nodup)
    (hsub : ∀ z ∈ I, z ∈ i15Pool) (hac : isAntichainProp I) :
    sumW6 I ≤ 18 := by
  have hinj : ∀ a ∈ i15Pool, ∀ b ∈ i15Pool, (a - 32) / 2 = (b - 32) / 2 → a = b := by
    have h : i15Pool.all (fun x => i15Pool.all (fun y =>
        (!((x - 32) / 2 == (y - 32) / 2)) || (x == y))) = true := by decide
    simp only [List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, beq_iff_eq] at h
    intro a ha b hb heq
    rcases h a ha b hb with hne | hxy
    · exact absurd heq hne
    · exact hxy
  have hlt16 : ∀ z ∈ i15Pool, (z - 32) / 2 < 16 := by
    have h : i15Pool.all (fun y => (y - 32) / 2 < 16) = true := by decide
    simp only [List.all_eq_true, decide_eq_true_eq] at h; exact h
  have hsub_eq : ∀ a ∈ i15Pool, ∀ b ∈ i15Pool,
      ((a - 32) / 2 &&& (b - 32) / 2 == (a - 32) / 2) = ((a &&& b) == a) := by
    have h : i15Pool.all (fun x => i15Pool.all (fun y =>
        (((x - 32) / 2 &&& (y - 32) / 2 == (x - 32) / 2) == ((x &&& y) == x)))) = true := by decide
    simp only [List.all_eq_true, beq_iff_eq] at h; exact h
  have hlym := M2ExactRamsey.lym_ineq 4 (I.map (fun z => (z - 32) / 2))
    (nodup_map_of_inj I hnd (fun a ha b hb => hinj a (hsub a ha) b (hsub b hb)))
    (fun s hs => by obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hs; have := hlt16 z (hsub z hz); simp [Nat.shiftLeft_eq]; omega)
    (fun s1 hs1 s2 hs2 hne => by
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hs1
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hs2
      have hcomp := hac a ha b hb (fun e => hne (e ▸ rfl))
      simp only [isComp, isSub, Bool.or_eq_false_iff] at hcomp
      simp only [M2ExactRamsey.isSub]; rw [hsub_eq a (hsub a ha) b (hsub b hb)]; exact hcomp.1)
  have hf4 : M2ExactRamsey.fact 4 = 24 := by decide
  rw [hf4] at hlym
  have hmul := sumW6_i15_le I hsub; omega

theorem total_b6_weight : sumW6 b6Domain = 300 := by decide

theorem ramsey_b6_contradiction (w0 w1 w2 : Nat)
    (h0 : w0 ≤ 88) (h1 : w1 ≤ 88) (h2 : w2 ≤ 88)
    (htot : w0 + w1 + w2 = sumW6 b6Domain) : False := by
  have := total_b6_weight; omega

end R3Exact
