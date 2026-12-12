module

public import DiskCovering.N30.Lower.Candidate.TopologyData
public import Mathlib.Tactic.Abel
meta import DiskCovering.N30.Lower.Candidate.TopologyData

@[expose] public section

namespace DiskCovering.N30.Lower.Candidate

open scoped Matrix

def hasVertex (f : Face) (v : Nat) : Bool :=
  v == f.1 || v == f.2.1 || v == f.2.2

def inPatch (p : Patch) (v : Nat) : Bool :=
  v == p.1 || v == p.2.1 || v == p.2.2.1 || v == p.2.2.2

def allowed (a b : Nat) : Bool := allowedEdges.contains (min a b, max a b)

theorem cliques_exact : ∀ a b c : Fin 30, a < b → b < c →
    (allowedFaces.contains (a.val,b.val,c.val) = true ↔
     allowed a.val b.val && allowed a.val c.val && allowed b.val c.val) := by
  native_decide

abbrev F₂ := ZMod 2
abbrev FaceChain := Fin 60 → F₂
abbrev EdgeChain := Fin 80 → F₂
abbrev SwitchChain := Fin 9 → F₂

def boundaryMatrix : Matrix (Fin 80) (Fin 60) F₂ := fun i j =>
  let e := allowedEdges.getD i.val (30,30)
  let f := allowedFaces.getD j.val (30,30,30)
  if hasVertex f e.1 && hasVertex f e.2 then 1 else 0

def switchMatrix : Matrix (Fin 60) (Fin 9) F₂ := fun i k =>
  let f := allowedFaces.getD i.val (30,30,30)
  let p := switches.getD k.val (31,31,31,31)
  if inPatch p f.1 && inPatch p f.2.1 && inPatch p f.2.2 then 1 else 0

def recoveryMatrix : Matrix (Fin 60) (Fin 80) F₂ := fun i j =>
  if (recoveryRows.getD i.val 0).testBit j.val then 1 else 0

def selectorMatrix : Matrix (Fin 9) (Fin 60) F₂ := fun i j =>
  if switchCoordinates.getD i.val 60 = j.val then 1 else 0

def originalChain : FaceChain := fun j =>
  if baseFaces.contains (allowedFaces.getD j.val (30,30,30)) then 1 else 0

def ownerCycle : EdgeChain := fun i =>
  let e := allowedEdges.getD i.val (30,30)
  if e == (0,15) || (e.2 < 16 && e.1 + 1 == e.2) then 1 else 0

theorem original_boundary : boundaryMatrix *ᵥ originalChain = ownerCycle := by
  funext i
  exact (show ∀ i, (boundaryMatrix *ᵥ originalChain) i = ownerCycle i by native_decide) i

theorem switches_closed : boundaryMatrix * switchMatrix = 0 := by
  funext i j
  exact (show ∀ i j, (boundaryMatrix * switchMatrix) i j = 0 by native_decide) i j

theorem switches_independent : selectorMatrix * switchMatrix = 1 := by
  funext i j
  rw [Matrix.one_apply]
  exact (show ∀ i j, (selectorMatrix * switchMatrix) i j =
    (if i = j then (1 : F₂) else 0) by native_decide) i j

theorem decomposition_identity :
    recoveryMatrix * boundaryMatrix + switchMatrix * selectorMatrix = 1 := by
  funext i j
  rw [Matrix.one_apply, Matrix.add_apply]
  have accepted : ((List.finRange 60).all fun a => (List.finRange 60).all fun b =>
      decide ((recoveryMatrix * boundaryMatrix) a b + (switchMatrix * selectorMatrix) a b =
        (if a = b then (1 : F₂) else 0))) = true := by
    native_decide
  have row := List.all_eq_true.mp accepted i (List.mem_finRange i)
  exact of_decide_eq_true (List.all_eq_true.mp row j (List.mem_finRange j))

/-- Every filling of the labelled owner cycle is obtained by exactly one choice of the nine
tetrahedral switches. The coefficients are extracted from the given physical filling. -/
theorem relative_filling (x : FaceChain) :
    boundaryMatrix *ᵥ x = ownerCycle ↔ ∃! t : SwitchChain,
      x = originalChain + switchMatrix *ᵥ t := by
  constructor
  · intro hx
    let d := x - originalChain
    have hd : boundaryMatrix *ᵥ d = 0 := by
      simp only [d, Matrix.mulVec_sub, hx, original_boundary, sub_self]
    have split := congrArg (fun m : Matrix (Fin 60) (Fin 60) F₂ => m *ᵥ d)
      decomposition_identity
    simp only [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, hd, Matrix.mulVec_zero,
      zero_add, Matrix.one_mulVec] at split
    refine ⟨selectorMatrix *ᵥ d, ?_, ?_⟩
    · change x = originalChain + switchMatrix *ᵥ (selectorMatrix *ᵥ d)
      rw [split]
      dsimp [d]
      abel
    · intro y hy
      change x = originalChain + switchMatrix *ᵥ y at hy
      have hdy : d = switchMatrix *ᵥ y := by
        dsimp [d]
        rw [hy]
        abel
      rw [hdy, Matrix.mulVec_mulVec, switches_independent, Matrix.one_mulVec]
  · rintro ⟨t, rfl, _⟩
    rw [Matrix.mulVec_add, original_boundary, Matrix.mulVec_mulVec, switches_closed,
      Matrix.zero_mulVec, add_zero]

end DiskCovering.N30.Lower.Candidate
