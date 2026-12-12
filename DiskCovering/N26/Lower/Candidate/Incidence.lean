module

public import DiskCovering.Geometry.Basic.Planar
public import Mathlib.LinearAlgebra.Matrix.Notation

@[expose] public section

namespace DiskCovering.N26.Lower.Candidate
open Geometry.Basic (length vsub)

abbrev Node := Fin 62
abbrev Rod := Fin 92
abbrev Anchor := Fin 16
abbrev Center := Fin 26
abbrev Interior := Fin 20

def anchorNode (i : Anchor) : Node := Fin.castAdd 46 i
def centerNode (i : Center) : Node := Fin.natAdd 16 (Fin.castAdd 20 i)
def innerNode (i : Interior) : Node := Fin.natAdd 16 (Fin.natAdd 26 i)

/-- Boundary contact rows follow the rotation-fixed root's order, including its wrap edge. -/
def anchorOfPairImpl : Fin 16 → Anchor := (fun k => match k.val with
  | 0 => 0
  | 1 => 15
  | 2 => 1
  | 3 => 2
  | 4 => 3
  | 5 => 4
  | 6 => 5
  | 7 => 6
  | 8 => 7
  | 9 => 8
  | 10 => 9
  | 11 => 10
  | 12 => 11
  | 13 => 12
  | 14 => 13
  | _ => 14)
@[simp] theorem anchorOfPairImpl_0 : anchorOfPairImpl 0 = 0 := rfl
@[simp] theorem anchorOfPairImpl_1 : anchorOfPairImpl 1 = 15 := rfl
@[simp] theorem anchorOfPairImpl_2 : anchorOfPairImpl 2 = 1 := rfl
@[simp] theorem anchorOfPairImpl_3 : anchorOfPairImpl 3 = 2 := rfl
@[simp] theorem anchorOfPairImpl_4 : anchorOfPairImpl 4 = 3 := rfl
@[simp] theorem anchorOfPairImpl_5 : anchorOfPairImpl 5 = 4 := rfl
@[simp] theorem anchorOfPairImpl_6 : anchorOfPairImpl 6 = 5 := rfl
@[simp] theorem anchorOfPairImpl_7 : anchorOfPairImpl 7 = 6 := rfl
@[simp] theorem anchorOfPairImpl_8 : anchorOfPairImpl 8 = 7 := rfl
@[simp] theorem anchorOfPairImpl_9 : anchorOfPairImpl 9 = 8 := rfl
@[simp] theorem anchorOfPairImpl_10 : anchorOfPairImpl 10 = 9 := rfl
@[simp] theorem anchorOfPairImpl_11 : anchorOfPairImpl 11 = 10 := rfl
@[simp] theorem anchorOfPairImpl_12 : anchorOfPairImpl 12 = 11 := rfl
@[simp] theorem anchorOfPairImpl_13 : anchorOfPairImpl 13 = 12 := rfl
@[simp] theorem anchorOfPairImpl_14 : anchorOfPairImpl 14 = 13 := rfl
@[simp] theorem anchorOfPairImpl_15 : anchorOfPairImpl 15 = 14 := rfl
def anchorOfPair : Fin 16 → Anchor := anchorOfPairImpl

def ownersOfPairImpl : Fin 16 → Fin 2 → Center := (fun k => match k.val with
  | 0 => ![0,1]
  | 1 => ![0,15]
  | 2 => ![1,2]
  | 3 => ![2,3]
  | 4 => ![3,4]
  | 5 => ![4,5]
  | 6 => ![5,6]
  | 7 => ![6,7]
  | 8 => ![7,8]
  | 9 => ![8,9]
  | 10 => ![9,10]
  | 11 => ![10,11]
  | 12 => ![11,12]
  | 13 => ![12,13]
  | 14 => ![13,14]
  | _ => ![14,15])
@[simp] theorem ownersOfPairImpl_0 : ownersOfPairImpl 0 = ![0,1] := rfl
@[simp] theorem ownersOfPairImpl_1 : ownersOfPairImpl 1 = ![0,15] := rfl
@[simp] theorem ownersOfPairImpl_2 : ownersOfPairImpl 2 = ![1,2] := rfl
@[simp] theorem ownersOfPairImpl_3 : ownersOfPairImpl 3 = ![2,3] := rfl
@[simp] theorem ownersOfPairImpl_4 : ownersOfPairImpl 4 = ![3,4] := rfl
@[simp] theorem ownersOfPairImpl_5 : ownersOfPairImpl 5 = ![4,5] := rfl
@[simp] theorem ownersOfPairImpl_6 : ownersOfPairImpl 6 = ![5,6] := rfl
@[simp] theorem ownersOfPairImpl_7 : ownersOfPairImpl 7 = ![6,7] := rfl
@[simp] theorem ownersOfPairImpl_8 : ownersOfPairImpl 8 = ![7,8] := rfl
@[simp] theorem ownersOfPairImpl_9 : ownersOfPairImpl 9 = ![8,9] := rfl
@[simp] theorem ownersOfPairImpl_10 : ownersOfPairImpl 10 = ![9,10] := rfl
@[simp] theorem ownersOfPairImpl_11 : ownersOfPairImpl 11 = ![10,11] := rfl
@[simp] theorem ownersOfPairImpl_12 : ownersOfPairImpl 12 = ![11,12] := rfl
@[simp] theorem ownersOfPairImpl_13 : ownersOfPairImpl 13 = ![12,13] := rfl
@[simp] theorem ownersOfPairImpl_14 : ownersOfPairImpl 14 = ![13,14] := rfl
@[simp] theorem ownersOfPairImpl_15 : ownersOfPairImpl 15 = ![14,15] := rfl
def ownersOfPair : Fin 16 → Fin 2 → Center := ownersOfPairImpl

/-- The twenty positive internal contacts, in rows 16 through 35 of the frozen root. -/
def ownersOfTripleImpl : Interior → Fin 3 → Center := (fun k => match k.val with
  | 0 => ![1,2,17]
  | 1 => ![1,16,17]
  | 2 => ![3,4,18]
  | 3 => ![3,17,18]
  | 4 => ![4,5,18]
  | 5 => ![5,18,19]
  | 6 => ![6,7,19]
  | 7 => ![7,19,20]
  | 8 => ![9,10,21]
  | 9 => ![9,20,21]
  | 10 => ![11,12,22]
  | 11 => ![11,21,22]
  | 12 => ![12,13,22]
  | 13 => ![13,22,23]
  | 14 => ![14,15,23]
  | 15 => ![15,16,23]
  | 16 => ![17,18,24]
  | 17 => ![18,19,25]
  | 18 => ![21,22,25]
  | _ => ![22,23,24])
@[simp] theorem ownersOfTripleImpl_0 : ownersOfTripleImpl 0 = ![1,2,17] := rfl
@[simp] theorem ownersOfTripleImpl_1 : ownersOfTripleImpl 1 = ![1,16,17] := rfl
@[simp] theorem ownersOfTripleImpl_2 : ownersOfTripleImpl 2 = ![3,4,18] := rfl
@[simp] theorem ownersOfTripleImpl_3 : ownersOfTripleImpl 3 = ![3,17,18] := rfl
@[simp] theorem ownersOfTripleImpl_4 : ownersOfTripleImpl 4 = ![4,5,18] := rfl
@[simp] theorem ownersOfTripleImpl_5 : ownersOfTripleImpl 5 = ![5,18,19] := rfl
@[simp] theorem ownersOfTripleImpl_6 : ownersOfTripleImpl 6 = ![6,7,19] := rfl
@[simp] theorem ownersOfTripleImpl_7 : ownersOfTripleImpl 7 = ![7,19,20] := rfl
@[simp] theorem ownersOfTripleImpl_8 : ownersOfTripleImpl 8 = ![9,10,21] := rfl
@[simp] theorem ownersOfTripleImpl_9 : ownersOfTripleImpl 9 = ![9,20,21] := rfl
@[simp] theorem ownersOfTripleImpl_10 : ownersOfTripleImpl 10 = ![11,12,22] := rfl
@[simp] theorem ownersOfTripleImpl_11 : ownersOfTripleImpl 11 = ![11,21,22] := rfl
@[simp] theorem ownersOfTripleImpl_12 : ownersOfTripleImpl 12 = ![12,13,22] := rfl
@[simp] theorem ownersOfTripleImpl_13 : ownersOfTripleImpl 13 = ![13,22,23] := rfl
@[simp] theorem ownersOfTripleImpl_14 : ownersOfTripleImpl 14 = ![14,15,23] := rfl
@[simp] theorem ownersOfTripleImpl_15 : ownersOfTripleImpl 15 = ![15,16,23] := rfl
@[simp] theorem ownersOfTripleImpl_16 : ownersOfTripleImpl 16 = ![17,18,24] := rfl
@[simp] theorem ownersOfTripleImpl_17 : ownersOfTripleImpl 17 = ![18,19,25] := rfl
@[simp] theorem ownersOfTripleImpl_18 : ownersOfTripleImpl 18 = ![21,22,25] := rfl
@[simp] theorem ownersOfTripleImpl_19 : ownersOfTripleImpl 19 = ![22,23,24] := rfl
def ownersOfTriple : Interior → Fin 3 → Center := ownersOfTripleImpl

def pairRow (e : Rod) (h : e.val < 32) : Fin 16 := ⟨e.val / 2, by omega⟩
def pairSlot (e : Rod) : Fin 2 := ⟨e.val % 2, Nat.mod_lt _ (by decide)⟩
def tripleRow (e : Rod) : Interior := ⟨(e.val-32)/3, by have := e.isLt; omega⟩
def tripleSlot (e : Rod) : Fin 3 := ⟨(e.val-32)%3, Nat.mod_lt _ (by decide)⟩

abbrev Slot := (Fin 16 × Fin 2) ⊕ (Interior × Fin 3)

def slot (e : Rod) : Slot :=
  if h : e.val < 32 then .inl (pairRow e h, pairSlot e)
  else .inr (tripleRow e, tripleSlot e)

def encodeSlot : Slot → Rod
  | .inl (j,k) => ⟨2*j.val+k.val, by have := j.isLt; have := k.isLt; omega⟩
  | .inr (j,k) => ⟨32+3*j.val+k.val, by have := j.isLt; have := k.isLt; omega⟩

def rodSlots : Rod ≃ Slot where
  toFun := slot
  invFun := encodeSlot
  left_inv := by decide +kernel
  right_inv := by decide +kernel

theorem sum_slots (p : Fin 16 → Fin 2 → ℝ) (t : Interior → Fin 3 → ℝ) :
    (∑ e, Sum.elim (fun i => p i.1 i.2) (fun i => t i.1 i.2) (slot e)) =
      (∑ j, ∑ k, p j k) + ∑ j, ∑ k, t j k := by
  let g : Slot → ℝ := Sum.elim (fun i => p i.1 i.2) (fun i => t i.1 i.2)
  have hh := Equiv.sum_comp rodSlots g
  change (∑ e, g (rodSlots e)) = _
  rw [hh]
  simp [g, Fintype.sum_sum_type, Fintype.sum_prod_type]

def edge (e : Rod) : Node × Node :=
  if h : e.val < 32 then
    let j := pairRow e h
    (centerNode (ownersOfPair j (pairSlot e)), anchorNode (anchorOfPair j))
  else
    let j := tripleRow e
    (centerNode (ownersOfTriple j (tripleSlot e)), innerNode j)

def anchors : Finset Node := Finset.univ.filter (fun v : Node => v.val < 16)

theorem anchor_iff (v : Node) : v ∈ anchors ↔ ∃ j : Anchor, v = anchorNode j := by
  constructor
  · intro hv
    have hl : v.val < 16 := (Finset.mem_filter.mp hv).2
    exact ⟨⟨v.val, hl⟩, Fin.ext rfl⟩
  · rintro ⟨j,rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,j.isLt⟩

def positions (q : Anchor → Point) (c : Center → Point) (y : Interior → Point) :
    Node → Point := fun i =>
  Fin.addCases (motive := fun _ => Point) q
    (fun j => Fin.addCases (motive := fun _ => Point) c y j) i

@[simp] theorem positions_anchor (q c y) (i : Anchor) :
    positions q c y (anchorNode i) = q i := by
  simp only [positions, anchorNode, Fin.addCases_left]

@[simp] theorem positions_center (q c y) (i : Center) :
    positions q c y (centerNode i) = c i := by
  simp only [positions, centerNode, Fin.addCases_right, Fin.addCases_left]

@[simp] theorem positions_inner (q c y) (i : Interior) :
    positions q c y (innerNode i) = y i := by
  simp only [positions, innerNode, Fin.addCases_right]

/-- Each included face supplies a *single* common point for all its spokes.
    The map of source centers is unrestricted and can identify two labels. -/
theorem mapped_rods (q : Anchor → Point) (c : Center → Point) (y : Interior → Point)
    (f : Center → Center) (ρ : ℝ)
    (hp : ∀ j k, length (vsub (c (f (ownersOfPair j k))) (q (anchorOfPair j))) ≤ ρ)
    (ht : ∀ j k, length (vsub (c (f (ownersOfTriple j k))) (y j)) ≤ ρ)
    (e : Rod) :
    length (vsub (positions q (c ∘ f) y (edge e).1)
      (positions q (c ∘ f) y (edge e).2)) ≤ ρ := by
  by_cases h : e.val < 32
  · simpa [edge, h, Function.comp_def] using hp (pairRow e h) (pairSlot e)
  · simpa [edge, h, Function.comp_def] using ht (tripleRow e) (tripleSlot e)

end DiskCovering.N26.Lower.Candidate
