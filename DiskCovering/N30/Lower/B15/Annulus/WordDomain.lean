module

public import DiskCovering.N30.Lower.B15.Annulus.Catalog
public import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section

namespace DiskCovering.N30.Lower.B15.Annulus
open Geometry.Basic (length)

def firstResidual : List Nat := [1,1,1,2,1,1,2,1,2,1,2]
def secondResidual : List Nat := [1,1,2,1,1,2,1,1,2,1,2]

/-- Ternary ordered physical receiver words with prescribed total owner span. -/
def domain : Nat → Nat → List (List Nat)
  | 0, t => if t=0 then [[]] else []
  | k+1,t =>
    if 2*(k+1)<t then []
    else [0,1,2].flatMap fun d =>
      if d≤t then (domain k (t-d)).map (d::·) else []

theorem mem_domain (w : List Nat) (t : Nat) (hw : w.sum=t) (hd : ∀ d ∈ w, d≤2) :
    w ∈ domain w.length t := by
  have hs (l : List Nat) (hh : ∀ d ∈ l, d≤2) : l.sum≤2*l.length := by
    induction l with
    | nil => simp
    | cons a l ih =>
      have hb := ih (fun d h => hh d (List.mem_cons_of_mem _ h))
      have ha := hh a List.mem_cons_self
      simp only [List.sum_cons,List.length_cons]
      omega
  induction w generalizing t with
  | nil => simp only [List.sum_nil] at hw; subst t; simp [domain]
  | cons a l ih =>
    have ha := hd a List.mem_cons_self
    have hl : ∀ d ∈ l, d≤2 := fun d h => hd d (List.mem_cons_of_mem _ h)
    have hsum : a+l.sum=t := hw
    have ht : ¬ 2*(l.length+1)<t := by have h := hs l hl; omega
    rw [List.length_cons,domain,ite_eq_right ht]
    apply List.mem_flatMap.mpr
    refine ⟨a,?_,?_⟩
    · simp only [List.mem_cons,List.not_mem_nil,or_false]
      omega
    · rw [ite_eq_left (show a≤t by omega)]
      exact List.mem_map.mpr ⟨l,ih _ (by omega) hl,rfl⟩

/-- A physical source embeds in the same cyclic word after the indicated
orientation and start. Full rings and residual words use the entire cycle. -/
def Fits (w s : List Nat) (start : Nat) (reflected : Bool) : Prop :=
  let v := if reflected then w.reverse else w
  start < w.length ∧ (full s=true → s.length=w.length) ∧ (v.drop start ++ v.take start).take s.length = s

instance (w s : List Nat) (j : Nat) (b : Bool) : Decidable (Fits w s j b) := by
  unfold Fits
  infer_instance

def Resolved (w : List Nat) : Prop :=
  (∃ i : Fin 176, ∃ start reflected, Fits w (entry i).word start reflected) ∨
  (∃ start reflected, Fits w firstResidual start reflected) ∨
  (∃ start reflected, Fits w secondResidual start reflected)

def choiceOK (w : List Nat) (c : Nat) : Bool :=
  let i := c/32
  let j := c%16
  let b := decide (c%32≥16)
  if i<176 then
    match words[i]? with
    | none => false
    | some s => decide (Fits w s j b)
  else if i=176 then decide (Fits w firstResidual j b)
  else decide (i=177 ∧ Fits w secondResidual j b)

theorem choice_sound (w : List Nat) (c : Nat) (h : choiceOK w c=true) : Resolved w := by
  by_cases hi : c/32<176
  · let i : Fin 176 := ⟨c/32,hi⟩
    have he : words[c/32]? = some (entry i).word := entry_word i
    simp only [choiceOK,ite_eq_left hi,he] at h
    exact Or.inl ⟨i,_,_,of_decide_eq_true h⟩
  · by_cases eq : c/32=176
    · simp only [choiceOK,ite_eq_right hi,ite_eq_left eq] at h
      exact Or.inr (Or.inl ⟨_,_,of_decide_eq_true h⟩)
    · simp only [choiceOK,ite_eq_right hi,ite_eq_right eq] at h
      exact Or.inr (Or.inr ⟨_,_,(of_decide_eq_true h).2⟩)

def choicesOK (k : Nat) (p : Exact.Certificate.CompactStream.Payload) : Bool :=
  match Exact.Certificate.CompactStream.parse p (Exact.Certificate.CompactStream.readArray Exact.Certificate.CompactStream.readNat) with
  | none => false
  | some a => (domain k 15).zipIdx.all fun e => choiceOK e.1 (a.getD e.2 (178*32))

theorem choices_sound (k : Nat) (p : Exact.Certificate.CompactStream.Payload) (h : choicesOK k p=true)
    (w : List Nat) (hw : w.length=k) (ht : w.sum=15) (hd : ∀ d ∈ w, d≤2) : Resolved w := by
  have hm : w ∈ (domain k 15).zipIdx.map Prod.fst := by
    rw [List.zipIdx_map_fst,← hw]
    exact mem_domain w 15 ht hd
  obtain ⟨e,he,eq⟩ := List.mem_map.mp hm
  cases ha : Exact.Certificate.CompactStream.parse p (Exact.Certificate.CompactStream.readArray Exact.Certificate.CompactStream.readNat) with
  | none => simp [choicesOK,ha] at h
  | some a =>
    rw [choicesOK,ha] at h
    rw [← eq]
    exact choice_sound _ _ (List.all_eq_true.mp h e he)

end DiskCovering.N30.Lower.B15.Annulus
