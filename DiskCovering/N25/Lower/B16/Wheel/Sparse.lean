module

public import DiskCovering.N25.Lower.B16.Wheel.Frame

@[expose] public section

namespace DiskCovering.N25.Lower.B16.Wheel.Frame
open DiskCovering.Geometry.UnitDiskVoronoi (VoronoiCell)

open DiskCovering.N25.Lower.Classification Classification.B16CandidateSource DiskCovering.Geometry.Rod.BoundaryPhase DiskCovering.Geometry.Radial.BoundaryPhase
open B15.K9.Exterior.NineExterior DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open scoped Classical

def word (h : DiskCovering.N25.Lower.B16.Wheel.Energy.Header) : Word := fun i => h.word.getD i.val 0

def hubFace (i : Fin 8) : DiskCovering.N25.Lower.B16.Wheel.Energy.Triple := (shell i,shell (nextShell i),24)
def outsideFace (w : Word) (i : Fin 8) : DiskCovering.N25.Lower.B16.Wheel.Energy.Triple := (finish w i,shell i,shell (nextShell i))
def unitFace (w : Word) (i : Fin 8) : DiskCovering.N25.Lower.B16.Wheel.Energy.Triple := (start w i,finish w i,shell i)

def sparseFace (w : Word) (f : DiskCovering.N25.Lower.B16.Wheel.Energy.Triple) : Bool :=
  Finset.univ.checkAny (fun i : Fin 8 => decide (f=hubFace i ∨ f=outsideFace w i ∨ (w i=1 ∧ f=unitFace w i)))

def sparse (h : DiskCovering.N25.Lower.B16.Wheel.Energy.Header) : Bool := h.faces.all (sparseFace (word h))

variable {ρ : ℝ} (C : Prepared25 ρ) (hB : C.boundary.count=16) (A : Ordered C hB) (m : CyclicMap 8)
local notation "w" => step m A.steps
local notation "L" => label C hB A m

private theorem next_index (i : Fin 8) :
    sourceIndex C hB (nextShell i)=finRotate C.centralBoundary.size (sourceIndex C hB i) := by
  apply Fin.ext
  simp only [sourceIndex,nextShell,DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val,Fin.val_cast,
    Classification.B16CoreActual.boundary_size C C.centralBoundary hB]

theorem outside (i : Fin 8) : Common C ((DiskCovering.N25.Lower.B16.Wheel.Energy.members (outsideFace w i)).image L) := by
  let D := C.centralBoundary
  have c := B15.K9.Exterior.NineExterior.Common.outside C D (sourceIndex C hB (edge m i))
  simp only [DiskCovering.N25.Lower.B16.Wheel.Energy.members,outsideFace,Finset.image_insert,Finset.image_singleton,
    label_finish,label_shell]
  rw [←next_index] at c
  cases hr : m.reversed
  · simp only [edge,hr,Bool.false_eq_true,ite_false,forward m i hr] at c ⊢
    convert c using 1; ext v; simp only [Finset.mem_insert,Finset.mem_singleton]; tauto
  · simp only [edge,hr,ite_true,backward m i hr] at c ⊢
    convert c using 1; ext v; simp only [Finset.mem_insert,Finset.mem_singleton]; tauto

private theorem common_adjacent {ρ : ℝ} {Q : Prepared25 ρ} {s : Finset (Fin Q.m)} {i j : Fin Q.m}
    (face : Common Q s) (ne : i≠j) (hi : i∈s) (hj : j∈s) : VoronoiAdjacent Q.center i j := by
  obtain ⟨p,h⟩ := face
  exact ⟨ne,p,h i hi,h j hj⟩

private theorem rim_adjacent (i : Fin 8) : VoronoiAdjacent C.center (L (shell i)) (L (shell (nextShell i))) := by
  apply common_adjacent (outside C hB A m i)
  · apply (label C hB A m).injective.ne
    intro e
    have v := congrArg Fin.val e
    have := i.isLt
    change 16+i.val=16+(i.val+1)%8 at v
    omega
  · apply Finset.mem_image.mpr
    exact ⟨_,by simp [outsideFace,DiskCovering.N25.Lower.B16.Wheel.Energy.members],rfl⟩
  · apply Finset.mem_image.mpr
    exact ⟨_,by simp [outsideFace,DiskCovering.N25.Lower.B16.Wheel.Energy.members],rfl⟩

theorem hub (P : CatalogPlacement C hB) (r : P.row=21) (i : Fin 8) :
    Common C ((DiskCovering.N25.Lower.B16.Wheel.Energy.members (hubFace i)).image L) := by
  have spoke (j : Fin 8) : VoronoiAdjacent C.center (L (shell j)) (L 24) := by
    rw [label_shell,label_hub]
    rw [show C.centralBoundary.vertex (sourceIndex C hB (rim m j)) =
      Classification.B16CoreActual.label C C.centralBoundary hB (Classification.B16CoreModel.shellVertex (rim m j)) from
      (Classification.B16CoreActual.label_shell C C.centralBoundary hB (rim m j)).symm]
    rw [show C.originSite.val = Classification.B16CoreActual.label C C.centralBoundary hB 8 from
      (Classification.B16CoreActual.label_hub C C.centralBoundary hB).symm]
    change Classification.B16CoreActual.graph C C.centralBoundary hB (Classification.B16CoreModel.shellVertex (rim m j)) 8
    apply (Classification.B16CoreActual.actual_wheel_adjacency C C.centralBoundary hB (wheel_neighbors C hB P r) _ _).mpr
    exact Or.inr (Or.inr ⟨rfl,(rim m j).isLt⟩)
  simp only [hubFace,DiskCovering.N25.Lower.B16.Wheel.Energy.members,Finset.image_insert,Finset.image_singleton]
  exact B15.K9.Exterior.NineExterior.Common.triangle (rim_adjacent C hB A m i) (spoke _) (spoke i).symm

theorem shell_finish (i : Fin 8) : VoronoiAdjacent C.center (L (finish w i)) (L (shell i)) := by
  apply common_adjacent (outside C hB A m i)
  · apply (label C hB A m).injective.ne
    intro e
    have v := congrArg Fin.val e
    dsimp only [finish,DiskCovering.N25.Lower.B16.Wheel.Energy.first,shell] at v
    omega
  · exact Finset.mem_image.mpr ⟨_,by simp [DiskCovering.N25.Lower.B16.Wheel.Energy.members,outsideFace],rfl⟩
  · exact Finset.mem_image.mpr ⟨_,by simp [DiskCovering.N25.Lower.B16.Wheel.Energy.members,outsideFace],rfl⟩

theorem shell_start (i : Fin 8) : VoronoiAdjacent C.center (L (start w i)) (L (shell i)) := by
  have equal : L (start w i)=L (finish w (previousShell i)) := by rw [label_start,label_finish]
  rw [equal]
  apply common_adjacent (outside C hB A m (previousShell i))
  · apply (label C hB A m).injective.ne
    intro e
    have v := congrArg Fin.val e
    dsimp only [finish,DiskCovering.N25.Lower.B16.Wheel.Energy.first,shell] at v
    omega
  · exact Finset.mem_image.mpr ⟨_,by simp [DiskCovering.N25.Lower.B16.Wheel.Energy.members,outsideFace],rfl⟩
  · exact Finset.mem_image.mpr ⟨_,by simp [DiskCovering.N25.Lower.B16.Wheel.Energy.members,outsideFace,next_prev],rfl⟩

theorem unit (i : Fin 8) (one : w i=1) : Common C ((DiskCovering.N25.Lower.B16.Wheel.Energy.members (unitFace w i)).image L) := by
  let q := «prefix» w i.val
  let a : Fin 16 := ⟨q%16,by omega⟩
  let m₀ := phase C hB A m
  let b := index16 C hB ⟨m₀.index a.val,m₀.index_lt _⟩
  have prior : (start w i).val=a.val := rfl
  have later : (finish w i).val=(a.val+1)%16 := by
    change («prefix» w i.val+w ⟨i.val%8,by omega⟩)%16=(a.val+1)%16
    rw [show (⟨i.val%8,by omega⟩:Fin 8)=i from Fin.ext (Nat.mod_eq_of_lt i.isLt),one]
    change (q+1)%16=(q%16+1)%16
    omega
  have ends (j : Fin 25) (h : RawIncidence (.anchor a) (.center j)) :
      VoronoiCell C.center (L j) (C.boundary.switch b) := by
    rcases actualSwitchOwner C hB m₀ (core m) a j h with near|far
    · change VoronoiCell C.center (actualSites C hB m₀ (core m) j) _
      rw [near]
      exact (C.boundary.switch_cells b).1
    · change VoronoiCell C.center (actualSites C hB m₀ (core m) j) _
      rw [far]
      exact (C.boundary.switch_cells b).2
  have sep : L (start w i)≠L (finish w i) := by
    apply (label C hB A m).injective.ne
    intro e
    have h := congrArg Fin.val e
    rw [prior,later] at h
    have := a.isLt
    omega
  have adj : VoronoiAdjacent C.center (L (start w i)) (L (finish w i)) :=
    ⟨sep,C.boundary.switch b,ends _ (Or.inl prior),ends _ (Or.inr later)⟩
  simp only [unitFace,DiskCovering.N25.Lower.B16.Wheel.Energy.members,Finset.image_insert,Finset.image_singleton]
  exact B15.K9.Exterior.NineExterior.Common.triangle adj (shell_finish C hB A m i) (shell_start C hB A m i).symm

theorem single (P : CatalogPlacement C hB) (wheel : P.row=21) (f : DiskCovering.N25.Lower.B16.Wheel.Energy.Triple)
    (found : sparseFace w f=true) : Common C ((DiskCovering.N25.Lower.B16.Wheel.Energy.members f).image L) := by
  obtain ⟨j,_,rule⟩ := (Finset.checkAny_eq_true _ _).mp found
  have spec := (of_decide_eq_true rule : f=hubFace j ∨ f=outsideFace w j ∨
      (w j=1 ∧ f=unitFace w j))
  rcases spec with hz | hz | ⟨len,hz⟩
  · rw [hz]; exact hub C hB A m P wheel j
  · rw [hz]; exact outside C hB A m j
  · rw [hz]; exact unit C hB A m j len

theorem occurs (P : CatalogPlacement C hB) (wheel : P.row=21) (H : DiskCovering.N25.Lower.B16.Wheel.Energy.Header)
    (support : word H=w) (isSparse : sparse H=true) :
    DiskCovering.N25.Lower.B16.Wheel.Energy.FaceOccurs C hB H (phase C hB A m) (core m) := by
  intro f
  apply single C hB A m P wheel
  rw [←support]
  exact Array.all_eq_true.mp isSparse f.val f.isLt

end DiskCovering.N25.Lower.B16.Wheel.Frame
