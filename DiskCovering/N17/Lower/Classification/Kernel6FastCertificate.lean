module

public import DiskCovering.N17.Lower.Classification.Kernel6Certificate

@[expose] public section

/-! A compact enumeration of the six-site certificate states.  Two disjoint
boundary edges each have exactly one of four incident triangles.  Their
positions are encoded once and the other twelve triangle bits stay independent.
The completeness proof and the original checker bind this representation. -/

namespace DiskCovering.N17.Lower.Classification.Kernel6Certificate

open Geometry.FiniteComplex.FiniteTriangleFan

def frontPattern (front j : Fin 4) : Fin 2 :=
  if j = front then 1 else 0

private theorem front_exists (a b c d : Fin 2)
    (h : (if a = 0 then 0 else 1) + (if b = 0 then 0 else 1) +
      (if c = 0 then 0 else 1) + (if d = 0 then 0 else 1) = 1) :
    ∃ front : Fin 4, a = frontPattern front 0 ∧ b = frontPattern front 1 ∧
      c = frontPattern front 2 ∧ d = frontPattern front 3 := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    norm_num [frontPattern] at *

def tailSlot : Fin 12 → Fin 20 := ![4, 5, 6, 8, 9, 10, 11, 12, 14, 15, 17, 18]

def pack (front0 front3 : Fin 4) (tail : Fin 12 → Fin 2) (j : Fin 20) : Fin 2 :=
  match j.val with
  | 0 => frontPattern front0 0
  | 1 => frontPattern front0 1
  | 2 => frontPattern front0 2
  | 3 => frontPattern front0 3
  | 4 => tail 0
  | 5 => tail 1
  | 6 => tail 2
  | 7 => frontPattern front3 0
  | 8 => tail 3
  | 9 => tail 4
  | 10 => tail 5
  | 11 => tail 6
  | 12 => tail 7
  | 13 => frontPattern front3 1
  | 14 => tail 8
  | 15 => tail 9
  | 16 => frontPattern front3 2
  | 17 => tail 10
  | 18 => tail 11
  | 19 => frontPattern front3 3
  | _ => 0

theorem pack_complete (s : State) (hs : Admissible s) :
    ∃ (front0 front3 : Fin 4) (tail : Fin 12 → Fin 2), pack front0 front3 tail = s := by
  have hb := boundaryFast_of_admissible s hs
  simp only [boundaryFast, Bool.and_eq_true, decide_eq_true_eq] at hb
  have h0 : edgeCount4 s 0 1 2 3 = 1 := hb.1.1.1.1.1
  have h3 : edgeCount4 s 7 13 16 19 = 1 := hb.1.1.2
  have hsum0 : (if s 0 = 0 then 0 else 1) + (if s 1 = 0 then 0 else 1) +
      (if s 2 = 0 then 0 else 1) + (if s 3 = 0 then 0 else 1) = 1 := by
    simpa only [edgeCount4,bit] using h0
  have hsum3 : (if s 7 = 0 then 0 else 1) + (if s 13 = 0 then 0 else 1) +
      (if s 16 = 0 then 0 else 1) + (if s 19 = 0 then 0 else 1) = 1 := by
    simpa only [edgeCount4,bit] using h3
  obtain ⟨front0,h0a,h0b,h0c,h0d⟩ := front_exists (s 0) (s 1) (s 2) (s 3) hsum0
  obtain ⟨front3,h3a,h3b,h3c,h3d⟩ := front_exists (s 7) (s 13) (s 16) (s 19) hsum3
  let tail : Fin 12 → Fin 2 := fun j => s (tailSlot j)
  refine ⟨front0,front3,tail,?_⟩
  funext j
  fin_cases j <;> simp [pack,tail,tailSlot,h0a,h0b,h0c,h0d,h3a,h3b,h3c,h3d]

def fastGate (front0 front3 : Fin 4) (tailCode : Fin (2^12)) : Bool :=
  let state := pack front0 front3 (finFunctionFinEquiv.symm tailCode)
  if boundaryFast state then decide (Admissible state → IsTemplate state) else true

def fastCheck : Bool := (List.finRange 4).all fun front0 =>
  (List.finRange 4).all fun front3 =>
    (List.finRange (2^12)).all (fastGate front0 front3)

theorem fast_sound (hfast : fastCheck = true) : check = true := by
  apply check_iff.mpr
  intro s hs
  obtain ⟨front0,front3,tail,heq⟩ := pack_complete s hs
  subst s
  have h0 := (List.all_eq_true.mp hfast) front0 (by simp)
  have h3 := (List.all_eq_true.mp h0) front3 (by simp)
  have ht := (List.all_eq_true.mp h3) (finFunctionFinEquiv tail) (by simp)
  have ht' : (if boundaryFast (pack front0 front3 tail) then
      decide (Admissible (pack front0 front3 tail) → IsTemplate (pack front0 front3 tail)) else true) = true := by
    simpa only [fastGate,Equiv.symm_apply_apply] using ht
  have hb := boundaryFast_of_admissible _ hs
  simp only [hb, ↓reduceIte, decide_eq_true_eq] at ht'
  exact ht' hs

/-- The compact enumeration and the original complete-domain check have
exactly the same truth value. -/
theorem fast_check_iff : fastCheck = true ↔ check = true := by
  constructor
  · exact fast_sound
  · intro hc
    apply List.all_eq_true.mpr
    intro front0 _
    apply List.all_eq_true.mpr
    intro front3 _
    apply List.all_eq_true.mpr
    intro tail _
    simp only [fastGate]
    split
    · exact decide_eq_true ((check_iff.mp hc) _)
    · rfl

end DiskCovering.N17.Lower.Classification.Kernel6Certificate
