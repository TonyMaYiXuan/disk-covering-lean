module

public import DiskCovering.N20.Root.Input

@[expose] public section

/-! The 198-coordinate equilibrium system for the ordered actual edge table.
The 102 free Cartesian coordinates are followed by t = r², 83 rod stresses,
and 12 anchor multipliers.  The fixed vertex is (1, 0). -/
namespace DiskCovering.N20.Root

open scoped BigOperators

def freeIndex (v : Vertex) (_hv : v.val ≠ 0) (axis : Fin 2) : Index :=
  ⟨2 * (v.val - 1) + axis.val, by omega⟩

def coordinateIndex (j : Coord) : Index := ⟨j.val, by omega⟩
def weightIndex (e : Rod) : Index := ⟨103 + e.val, by omega⟩
def anchorWeightIndex (a : Anchor) : Index := ⟨186 + a.val, by omega⟩
def anchor (a : Anchor) : Vertex := ⟨a.val + 1, by omega⟩
def centerVertex (i : Fin 20) : Vertex := ⟨13 + i.val, by omega⟩
def witnessVertex (i : Fin 19) : Vertex := ⟨33 + i.val, by omega⟩

def nodeCoordinate (z : Vector) (v : Vertex) (axis : Fin 2) : ℝ :=
  if hv : v.val = 0 then (if axis.val = 0 then 1 else 0)
  else z (freeIndex v hv axis)

def nodePos (z : Vector) (v : Vertex) : Point :=
  (nodeCoordinate z v 0, nodeCoordinate z v 1)

def weight (z : Vector) (e : Rod) : ℝ := z (weightIndex e)
def anchorWeight (z : Vector) (a : Anchor) : ℝ := z (anchorWeightIndex a)
def radiusSq (z : Vector) : ℝ := z 102

def basis (v : Vertex) (axis : Fin 2) (j : Coord) : ℚ :=
  if v.val = 0 then 0 else if j.val = 2 * (v.val - 1) + axis.val then 1 else 0

def rodRow (axis : Fin 2) (e : Rod) (j : Coord) : ℚ :=
  basis (edges e).1 axis j - basis (edges e).2 axis j

noncomputable def rodJacobian (z : Vector) (e : Rod) (j : Coord) : ℝ :=
  2 * (((nodePos z (edges e).1).1 - (nodePos z (edges e).2).1) *
      (rodRow 0 e j : ℝ) +
    ((nodePos z (edges e).1).2 - (nodePos z (edges e).2).2) *
      (rodRow 1 e j : ℝ))

noncomputable def anchorJacobian (z : Vector) (a : Anchor) (j : Coord) : ℝ :=
  2 * ((nodePos z (anchor a)).1 * (basis (anchor a) 0 j : ℝ) +
    (nodePos z (anchor a)).2 * (basis (anchor a) 1 j : ℝ))

noncomputable def contactEquation (z : Vector) (e : Rod) : ℝ :=
  sqDist (nodePos z (edges e).1) (nodePos z (edges e).2) - radiusSq z

noncomputable def unitEquation (z : Vector) (a : Anchor) : ℝ :=
  sqDist (nodePos z (anchor a)) (0, 0) - 1

noncomputable def stationarity (z : Vector) (j : Coord) : ℝ :=
  (∑ e, weight z e * rodJacobian z e j) +
  ∑ a, anchorWeight z a * anchorJacobian z a j

noncomputable def equations (z : Vector) (i : Index) : ℝ :=
  if h : i.val < 83 then contactEquation z ⟨i.val, h⟩
  else if h' : i.val < 95 then unitEquation z ⟨i.val - 83, by omega⟩
  else if h'' : i.val < 197 then stationarity z ⟨i.val - 95, by omega⟩
  else 1 - ∑ e, weight z e

@[simp] theorem nodePos_zero (z : Vector) : nodePos z 0 = (1, 0) := by
  simp [nodePos, nodeCoordinate]

@[simp] theorem equations_contact (z : Vector) (e : Rod) :
    equations z ⟨e.val, by omega⟩ = contactEquation z e := by
  simp [equations, e.isLt]

@[simp] theorem equations_unit (z : Vector) (a : Anchor) :
    equations z ⟨83 + a.val, by omega⟩ = unitEquation z a := by
  have h₁ : ¬83 + a.val < 83 := by omega
  have h₂ : 83 + a.val < 95 := by omega
  simp [equations, h₁, h₂]

@[simp] theorem equations_stationarity (z : Vector) (j : Coord) :
    equations z ⟨95 + j.val, by omega⟩ = stationarity z j := by
  have h₁ : ¬95 + j.val < 83 := by omega
  have h₂ : ¬95 + j.val < 95 := by omega
  have h₃ : 95 + j.val < 197 := by omega
  simp [equations, h₁, h₂, h₃]

@[simp] theorem equations_normalization (z : Vector) :
    equations z 197 = 1 - ∑ e, weight z e := by
  simp [equations]

theorem contact_of_root {z : Vector} (hz : equations z = 0) (e : Rod) :
    sqDist (nodePos z (edges e).1) (nodePos z (edges e).2) = radiusSq z := by
  have h := congrFun hz (⟨e.val, by omega⟩ : Index)
  simpa [contactEquation, sub_eq_zero] using h

theorem unit_of_root {z : Vector} (hz : equations z = 0) (a : Anchor) :
    sqDist (nodePos z (anchor a)) (0, 0) = 1 := by
  have h := congrFun hz (⟨83 + a.val, by omega⟩ : Index)
  simpa [unitEquation, sub_eq_zero] using h

theorem stationarity_of_root {z : Vector} (hz : equations z = 0) (j : Coord) :
    stationarity z j = 0 := by
  have h := congrFun hz (⟨95 + j.val, by omega⟩ : Index)
  simpa using h

theorem normalization_of_root {z : Vector} (hz : equations z = 0) :
    ∑ e, weight z e = 1 := by
  have h := congrFun hz 197
  have h' : 1 - ∑ e, weight z e = 0 := by simpa using h
  exact (sub_eq_zero.mp h').symm

end DiskCovering.N20.Root
