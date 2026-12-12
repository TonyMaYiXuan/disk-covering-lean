module

public import DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineInterval

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineRun
open Root (radius_lt_upperRadius)

open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.ShortCaps Classification.ShortSeparator DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralPatchBoundary
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineWalk DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineInterval
open scoped Classical BigOperators
noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
local notation "D" => M.diagram
variable {p x : Fin M.diagram.m} (A : Leaf M p x) (i : Fin P.size)
local notation "T" => DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineWalk.star M P A i

abbrev support (i : Fin P.size) := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusCut.ownerIndex M.diagram.boundary P i

def length := ((DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineWalk.star M P A i).length)-3
def vertex (j : Fin (length M P A i+1)) := ((DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineWalk.star M P A i).vertex) ⟨j.val+1,by
  have h:=j.isLt;have h':=DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineTransit.three M P A i;unfold length at h;omega⟩

variable (away : P.vertex i≠p)
include away in
theorem received (j : Fin (length M P A i+1)) :
    ∃v : Fin M.diagram.B,M.diagram.boundary.owner v=vertex M P A i j := by
  have h:=j.isLt;have h':=DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineTransit.three M P A i;unfold length at h
  exact other_owner M P A i ⟨j.val+1,by omega⟩ (by dsimp; omega) (by dsimp; omega) (Or.inr away)

def owner (j : Fin (length M P A i+1)) := (received M P A i away j).choose

theorem label (j : Fin (length M P A i+1)) : M.diagram.boundary.owner (owner M P A i away j)=vertex M P A i j :=
  (received M P A i away j).choose_spec

theorem first : owner M P A i away 0=support M P (previous P i) := M.diagram.boundary.owner_injective
  ((label M P A i away 0).trans ((DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineTransit.inlet M P A i).trans
    (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusCut.ownerIndex_eq M.diagram.boundary P _).symm))

theorem last : owner M P A i away (Fin.last (length M P A i))=support M P i := by
  apply M.diagram.boundary.owner_injective
  rw [label,DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusCut.ownerIndex_eq,←DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineTransit.outlet M P A i]
  apply congrArg ((DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineWalk.star M P A i).vertex)
  apply Fin.ext
  have h:=DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineTransit.three M P A i
  change ((DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineWalk.star M P A i).length)-3+1=((DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineWalk.star M P A i).length)-2
  omega

theorem step (j : Fin (length M P A i)) :
    Classification.EighteenFan.OuterPairs.Step D
      (((DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineWalk.star M P A i).face) ⟨j.val+1,by have h:=j.isLt;unfold length at h;omega⟩)
      (owner M P A i away j.castSucc) (owner M P A i away j.succ) :=
  (DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineTransit.atom M P A i _ (label M P A i away j.castSucc) (label M P A i away j.succ)).2

theorem leg (j : Fin (length M P A i+1)) :
    VoronoiAdjacent M.diagram.center (P.vertex i) (M.diagram.boundary.owner (owner M P A i away j)) := by
  rw [label];exact DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineTransit.owner_leg M P A i _

def chart : Interval D (P.vertex i) := Classical.choice
  (of_site D (originalBlock_subset M.root (Finset.mem_inter.mp (P.vertex_mem i)).1) A.boundary A.budget
    (M.diagram.rho_lt.trans radius_lt_upperRadius) (leg M P A i away 0))

def slot (j : Fin (length M P A i+1)) := offset D (chart M P A i away) (leg M P A i away j)

theorem slots (j : Fin (length M P A i)) :
    (slot M P A i away j.succ=slot M P A i away j.castSucc+1 ∧
      Classification.BoundaryFacePrices.face D (owner M P A i away j.castSucc)=
        ((DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineWalk.star M P A i).face) ⟨j.val+1,by have h:=j.isLt;unfold length at h;omega⟩) ∨
    (slot M P A i away j.succ=slot M P A i away j.castSucc+2 ∧
      Classification.B17Profile.Outer.SeventeenProfile.Ear D (((DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineWalk.star M P A i).face) ⟨j.val+1,by have h:=j.isLt;unfold length at h;omega⟩)
        (owner M P A i away j.castSucc)) :=
  forward D (chart M P A i away) A.boundary _ _ (step M P A i away j)

theorem increasing : StrictMono (slot M P A i away) := by
  apply Fin.strictMono_iff_lt_succ.mpr
  intro j
  rcases slots M P A i away j with h|h <;> omega

def span := slot M P A i away (Fin.last (length M P A i))-slot M P A i away 0

theorem cap : span M P A i away≤4 := by
  have bound:=offset_le D (chart M P A i away) (leg M P A i away (Fin.last (length M P A i)))
  have limit:=(chart M P A i away).bound
  change slot M P A i away _≤_ at bound
  unfold span;omega

private theorem add_path (s : Fin M.diagram.B) (a b : ℕ) :
    path D (path D s a) b=path D s (a+b) := by
  unfold path;rw [add_comm a b,Function.iterate_add_apply]

theorem order (j : Fin (length M P A i+1)) :
    path D (support M P (previous P i)) (slot M P A i away j-slot M P A i away 0)=
      owner M P A i away j := by
  have le:= (increasing M P A i away).monotone (Fin.zero_le j)
  rw [←first M P A i away,←at_offset D (chart M P A i away) (leg M P A i away 0),add_path]
  change path D _ (slot M P A i away 0+(_-_))=_
  rw [Nat.add_sub_of_le le]
  exact at_offset D (chart M P A i away) (leg M P A i away j)

/-- Digit and terminal owner of the true receiver, allowing ordinary, marked and zero runs. -/
theorem original :
    span M P A i away≤4 ∧ path D (support M P (previous P i)) (span M P A i away)=support M P i :=
  ⟨cap M P A i away,(order M P A i away (Fin.last _)).trans (last M P A i away)⟩

end
end DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineRun
