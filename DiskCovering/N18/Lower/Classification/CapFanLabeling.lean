module

public import DiskCovering.N18.Lower.Classification.InnerDiskConnected
public import DiskCovering.N18.Lower.Classification.InnerDiskFinite
public import DiskCovering.N18.Lower.Classification.NormalForms
public import DiskCovering.N18.Lower.Classification.SupportLedgerCircle

@[expose] public section

/-!
Literal interfaces between the actual inner disk and its cap/fan extraction.

`RawInnerLabeling` retains all actual III faces before choosing any of the
fifteen representatives.  `RawCapFanLabeling` retains all actual faces and
the cyclic order of all original boundary owners after the caps are cut.
These are witness types, not additional hypotheses on `StrictInput` and not
claimed existence theorems.  Producing these witnesses remains the explicit
geometric extraction obligation; finite census consumers do not manufacture
them.
-/

namespace DiskCovering.N18.Lower.Classification.ActualDisk
open Geometry.Basic (length)

open scoped BigOperators Classical
open Geometry.UnitDiskVoronoi Geometry.FiniteComplex.FiniteDirectedCycles
noncomputable section

variable {R : ℝ} (P : StrictInput R)

abbrev InnerVertex := {v : Vertex P // v ∈ P.innerSites}

def innerGraph : SimpleGraph (InnerVertex P) :=
  (graph P).induce {v | v ∈ P.innerSites}

def innerLabelValue {n : Nat} (label : Fin n ≃ InnerVertex P) (v : Vertex P) : Nat :=
  if hv : v ∈ P.innerSites then (label.symm ⟨v,hv⟩).val else 0

def actualInnerFaceSets {n : Nat} (label : Fin n ≃ InnerVertex P) :
    Finset (Finset Nat) :=
  (Finset.univ.filter (III P)).image (fun f => f.val.image (innerLabelValue P label))

def actualFaceSets (label : Fin 18 ≃ Vertex P) : Finset (Finset Nat) :=
  Finset.univ.image (fun f : Face P => f.val.image (fun v => (label.symm v).val))

/-- The unnormalized actual inner disk.  In particular the core table is
computed from all actual III faces rather than supplied independently. -/
structure RawInnerLabeling where
  branch : DiskCovering.N18.Lower.Classification.Census.Branch
  branch_mem : branch ∈ DiskCovering.N18.Lower.Classification.Census.branches
  actual_count : P.diagram.m=18
  boundary_count : P.boundary.count=branch.B
  innerLabel : Fin (branch.k+branch.deep) ≃ InnerVertex P
  circle : SupportedCircle P branch.k
  circle_ray : circle.RayCover
  circle_next : circle.next=finRotate branch.k ∨ circle.next=(finRotate branch.k).symm
  circle_label : ∀ i : Fin branch.k,
    (innerLabel ⟨i.val,by omega⟩).val=circle.vertex i
  dissection : DiskCovering.N18.Lower.Classification.Census.DiskDissection branch.k branch.deep
    (DiskCovering.N18.Lower.Classification.Census.finiteFaceTable (actualInnerFaceSets P innerLabel))
  connected : (innerGraph P).Connected
  boundary_exact : ∀ e : Edge P,
    (Finset.univ.filter (fun f : Face P => III P f ∧ incident P f e.val)).card =
      if (∃ i : Fin branch.k,
        e.val=s(circle.vertex i,circle.vertex (finRotate branch.k i))) then 1
      else if (∀ v, v∈e.val → v∈P.innerSites) then 2 else 0

namespace RawInnerLabeling

def core (L : RawInnerLabeling P) : DiskCovering.N18.Lower.Classification.Census.Faces :=
  DiskCovering.N18.Lower.Classification.Census.finiteFaceTable (actualInnerFaceSets P L.innerLabel)

theorem core_dissection (L : RawInnerLabeling P) :
    DiskCovering.N18.Lower.Classification.Census.DiskDissection L.branch.k L.branch.deep (L.core P) := L.dissection

end RawInnerLabeling

def rawModelFaces (B k : Nat) (core : DiskCovering.N18.Lower.Classification.Census.Faces) (fans : DiskCovering.N18.Lower.Classification.Census.Fans) : DiskCovering.N18.Lower.Classification.Census.Faces :=
  DiskCovering.N18.Lower.Classification.Census.faceCode (core.map (fun f => f.map (fun v => B+v)) ++
    DiskCovering.N18.Lower.Classification.Census.attachFans B k 0 0 fans)

/-- The annulus output is parameterized by its already selected inner
labels.  The owner bijection is allowed either of the two actual cyclic
orientations, so a kernel reflection requires no later fan-word surgery.
-/
structure RawCapFanLabeling (L : RawInnerLabeling P) where
  fans : DiskCovering.N18.Lower.Classification.Census.Fans
  label : Fin 18 ≃ Vertex P
  ownerOrder : Fin L.branch.B ≃ Fin P.boundary.count
  reversed : Bool
  B_le : L.branch.B ≤ 18
  inner_le : L.branch.B+(L.branch.k+L.branch.deep) ≤ 18
  owner_labels : ∀ i : Fin L.branch.B,
    label ⟨i.val,lt_of_lt_of_le i.isLt B_le⟩ = P.boundary.owner (ownerOrder i)
  owner_next : ∀ i : Fin L.branch.B,
    ownerOrder (finRotate L.branch.B i) =
      if reversed then (finRotate P.boundary.count).symm (ownerOrder i)
      else finRotate P.boundary.count (ownerOrder i)
  inner_labels : ∀ i : Fin (L.branch.k+L.branch.deep),
    label ⟨L.branch.B+i.val,by omega⟩ = (L.innerLabel i).val
  caps : ∀ fan ∈ fans, ∀ c ∈ fan, DiskCovering.N18.Lower.Classification.Census.CapDissection (L.branch.B-11) c
  fan_bound : ∀ fan ∈ fans, DiskCovering.N18.Lower.Classification.Census.fanWeight fan ≤ L.branch.B-9
  positive : DiskCovering.N18.Lower.Classification.Census.positiveBranch L.branch=true → ∀ fan ∈ fans, fan≠[]
  length : fans.length=L.branch.k
  total : DiskCovering.N18.Lower.Classification.Census.totalWeight fans=L.branch.B
  guards : DiskCovering.N18.Lower.Classification.Census.minimumGuards L.branch ≤ DiskCovering.N18.Lower.Classification.Census.guardCount fans
  degree : DiskCovering.N18.Lower.Classification.Census.degreeCheck ⟨L.branch,L.core P⟩ fans=true
  full_faces : DiskCovering.N18.Lower.Classification.Census.finiteFaceTable (actualFaceSets P label) =
    rawModelFaces L.branch.B L.branch.k (L.core P) fans

end
end DiskCovering.N18.Lower.Classification.ActualDisk

namespace DiskCovering.N18.Lower.Classification

open DiskCovering.N18.Lower.Classification.ActualDisk

/-- The geometry and finite labels of the same prepared strict cover. -/
structure ActualClassification {R : ℝ} (P : StrictInput R) where
  inner : RawInnerLabeling P
  kernel_mem : (⟨inner.branch, inner.core P⟩ : Census.Kernel) ∈ Census.kernels
  annulus : RawCapFanLabeling P inner

end DiskCovering.N18.Lower.Classification
