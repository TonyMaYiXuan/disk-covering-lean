module

public import DiskCovering.N22.Lower.Residual.D3Shape
public import DiskCovering.N22.Lower.Residual.D3CandidateTransport
meta import DiskCovering.N22.Lower.Residual.D3Shape
meta import DiskCovering.N22.Lower.Residual.D3CandidateTransport

@[expose] public section

/-! The all-one, no-ear annulus contains the exact candidate incidence
graph, with no symmetry assumption on its actual centers. -/

namespace DiskCovering.N22.Lower.Residual.D3Shape

open DiskCovering.N22.Lower.Residual.Classification DiskCovering.N22.Lower.Classification DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles DiskCovering.Geometry.Rod.FiniteDirectedCycles
open scoped BigOperators

def candidateGap : Fin 7 → Fin 3 := fun _ => 1

def candidateSite (base : Fin 14) (i : Fin 22) : SiteLabel :=
  if hi : i.val=0 then .origin
  else if ha : i.val<8 then .inner ⟨i.val-1,by have h := i.isLt; omega⟩
  else if hb : i.val<15 then
    .outer (fanOwner base candidateGap none ⟨i.val-8,by omega⟩ 1)
  else .outer (owner base candidateGap none ⟨i.val-15,by have h := i.isLt; omega⟩)

def candidateCheck : Bool := decide (∀ base : Fin 14,
  (∀ f : Fin 28,∃ s,faceAvailable candidateGap none s ∧
    ∀ j,candidateSite base (N22.Root.faces f j)∈faceNodes base candidateGap none s) ∧
  (∀ e : Fin 14,candidateSite base (Candidate.Joint.owner e 0)=
    .outer ((finRotate 14).symm (advance14 (owner base candidateGap none 0) e.val))) ∧
  (∀ e : Fin 14,candidateSite base (Candidate.Joint.owner e 1)=
    .outer (advance14 (owner base candidateGap none 0) e.val)))

theorem candidateCheck_true : candidateCheck = true := by native_decide

private theorem cast_iterate {n m : ℕ} (h : n=m) (i : Fin n) (k : ℕ) :
    Fin.cast h ((finRotate n)^[k] i)=(finRotate m)^[k] (Fin.cast h i) := by
  subst m
  rfl

private theorem cast_previous {n m : ℕ} (h : n=m) (i : Fin n) :
    Fin.cast h ((finRotate n).symm i)=(finRotate m).symm (Fin.cast h i) := by
  subst m
  rfl

noncomputable section

namespace Physical

variable {D : StrictVoronoiCover} (E : Physical D)

theorem candidate_faces (hg : ∀ i,E.gap i=1) (he : E.ear=none) (f : Fin 28) :
    ∃ s,faceAvailable E.gap E.ear s ∧
      ∀ j,candidateSite E.base (N22.Root.faces f j)∈faceNodes E.base E.gap E.ear s := by
  have hgap : E.gap=candidateGap := funext hg
  rw [hgap,he]
  have checkResult := candidateCheck_true
  unfold candidateCheck at checkResult
  exact ((of_decide_eq_true checkResult) E.base).1 f

def candidateData (hg : ∀ i,E.gap i=1) (he : E.ear=none) :
    DiskCovering.N22.Lower.Residual.D3CandidateTransport.ActualData D where
  base := Fin.cast E.boundary_count.symm (owner E.base candidateGap none 0)
  site := fun i => E.eval (candidateSite E.base i)
  face := fun f => E.faceOf (Classical.choose (E.candidate_faces hg he f))
    (Classical.choose_spec (E.candidate_faces hg he f)).1
  face_mem := by
    intro f j
    rw [E.faceOf_nodes]
    exact Finset.mem_image.mpr ⟨candidateSite E.base (N22.Root.faces f j),
      (Classical.choose_spec (E.candidate_faces hg he f)).2 j,rfl⟩
  owner_before := by
    intro e
    have checkResult := candidateCheck_true
    unfold candidateCheck at checkResult
    rw [((of_decide_eq_true checkResult) E.base).2.1 e]
    change D.boundary.owner (Fin.cast E.boundary_count.symm
        ((finRotate 14).symm (advance14 (owner E.base candidateGap none 0) e.val)))=
      D.boundary.owner (D.ownerPrevious
        (D.ownerAdvance (Fin.cast E.boundary_count.symm
          (owner E.base candidateGap none 0)) e.val))
    rw [cast_previous]
    apply congrArg D.boundary.owner
    change (finRotate D.B).symm _=(finRotate D.B).symm _
    apply congrArg (finRotate D.B).symm
    exact cast_iterate E.boundary_count.symm _ _
  owner_after := by
    intro e
    have checkResult := candidateCheck_true
    unfold candidateCheck at checkResult
    rw [((of_decide_eq_true checkResult) E.base).2.2 e]
    change D.boundary.owner (Fin.cast E.boundary_count.symm
        (advance14 (owner E.base candidateGap none 0) e.val))=
      D.boundary.owner (D.ownerAdvance (Fin.cast E.boundary_count.symm
        (owner E.base candidateGap none 0)) e.val)
    apply congrArg D.boundary.owner
    exact cast_iterate E.boundary_count.symm _ _

/-- The sharp, true-radius contradiction for the candidate branch. -/
theorem candidate_excludes (hg : ∀ i,E.gap i=1) (he : E.ear=none) : False :=
  (E.candidateData hg he).excludes E.boundary_count

end Physical
end
end DiskCovering.N22.Lower.Residual.D3Shape
