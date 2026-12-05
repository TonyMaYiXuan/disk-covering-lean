module

public import DiskCovering.Geometry.Basic.Planar
public import Mathlib.LinearAlgebra.Matrix.Notation

@[expose] public section

namespace DiskCovering.N26.Candidate

abbrev Node := Fin 62
abbrev Rod := Fin 92
abbrev Anchor := Fin 16
abbrev Center := Fin 26
abbrev Interior := Fin 20

def anchorNode (i : Anchor) : Node := Fin.castAdd 46 i
def centerNode (i : Center) : Node := Fin.natAdd 16 (Fin.castAdd 20 i)
def innerNode (i : Interior) : Node := Fin.natAdd 16 (Fin.natAdd 26 i)

/-- Boundary contact rows follow the rotation-fixed root's order, including its wrap edge. -/
def anchorOfPair : Fin 16 → Anchor :=
  ![0,15,1,2,3,4,5,6,7,8,9,10,11,12,13,14]

def ownersOfPair : Fin 16 → Fin 2 → Center :=
  ![![0,1], ![0,15], ![1,2], ![2,3], ![3,4], ![4,5], ![5,6], ![6,7],
    ![7,8], ![8,9], ![9,10], ![10,11], ![11,12], ![12,13], ![13,14], ![14,15]]

/-- The twenty positive internal contacts, in rows 16 through 35 of the frozen root. -/
def ownersOfTriple : Interior → Fin 3 → Center :=
  ![![1,2,17], ![1,16,17], ![3,4,18], ![3,17,18], ![4,5,18],
    ![5,18,19], ![6,7,19], ![7,19,20], ![9,10,21], ![9,20,21],
    ![11,12,22], ![11,21,22], ![12,13,22], ![13,22,23], ![14,15,23],
    ![15,16,23], ![17,18,24], ![18,19,25], ![21,22,25], ![22,23,24]]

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

end DiskCovering.N26.Candidate
