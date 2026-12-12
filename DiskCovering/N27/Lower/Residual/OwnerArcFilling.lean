module

public import DiskCovering.N27.Lower.Residual.ActualFaceFilling
public import DiskCovering.N27.Lower.Residual.PhaseSupportDomain

@[expose] public section

/-!
# The actual short-side filling of an owner chord

The boundary is the literal owner-cycle path plus the literal closing
Voronoi edge.  Its unique F₂ filling is supported on the same short owner
arc as soon as the actual mixed collar is connected and one actual
support lies outside that arc.  No Jordan region or proposed ear is an
input.  In all four phase parents the certified support accounting gives
at least six distinct supporters, while these arcs have at most five
vertices, so the escape support is automatic.
-/
namespace DiskCovering.N27.Lower.Residual.OwnerArcFilling
open DiskCovering.Geometry.Basic (length)

open DiskCovering.N27.Lower.Classification DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi Classification.ActualFaceGeometry DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 0

variable {R : ℝ} (C : ActualCompetitor R)

def index (start : Fin C.ownerCycle.count) (j : ℕ) : Fin C.ownerCycle.count :=
  (finRotate C.ownerCycle.count)^[j] start

@[simp] theorem index_zero (start : Fin C.ownerCycle.count) : index C start 0=start := rfl

theorem index_succ (start : Fin C.ownerCycle.count) (j : ℕ) :
    index C start (j+1)=C.ownerCycle.next (index C start j) := by
  rw [C.ownerNext_eq_rotate]
  exact Function.iterate_succ_apply' _ _ _

def site (start : Fin C.ownerCycle.count) (j : ℕ) : Fin C.siteCount :=
  C.ownerCycle.owner (index C start j)

def vertices (start : Fin C.ownerCycle.count) (length : ℕ) : Finset (Fin C.siteCount) :=
  (Finset.range (length+1)).image (site C start)

theorem site_mem_vertices (start : Fin C.ownerCycle.count) {length j : ℕ}
    (hj : j≤length) : site C start j ∈ vertices C start length :=
  Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr (by omega),rfl⟩

theorem vertices_owners (start : Fin C.ownerCycle.count) (length : ℕ) :
    vertices C start length ⊆ C.owners := by
  intro v hv
  obtain ⟨j,_hj,rfl⟩ := Finset.mem_image.mp hv
  exact (C.ownerCycle_exact _).mpr ⟨index C start j,rfl⟩

theorem vertices_card_le (start : Fin C.ownerCycle.count) (length : ℕ) :
    (vertices C start length).card≤length+1 := by
  exact (Finset.card_image_le).trans (by rw [Finset.card_range])

theorem step_adjacent (start : Fin C.ownerCycle.count) (j : ℕ) :
    (actualLinkSkeleton C.centers).Adj (site C start j) (site C start (j+1)) := by
  simpa only [site,index_succ] using C.ownerCycle_step_adjacent (index C start j)

def stepEdge (start : Fin C.ownerCycle.count) (j : ℕ) : ActualEdge C.centers :=
  C.actualPairEdge (site C start j) (site C start (j+1)) (step_adjacent C start j)

def pathChain (start : Fin C.ownerCycle.count) : ℕ → ActualEdge C.centers → ZMod 2
  | 0 => 0
  | length+1 => pathChain start length + C.edgeIndicator (stepEdge C start length)

theorem path_boundary (start : Fin C.ownerCycle.count) (length : ℕ) :
    C.edgeBoundary (pathChain C start length)=
      C.vertexIndicator (site C start 0)+C.vertexIndicator (site C start length) := by
  induction length with
  | zero => simpa only [pathChain,map_zero] using
      (C.vertexIndicator_add_self (site C start 0)).symm
  | succ length ih =>
      rw [pathChain,map_add,ih]
      change _ + C.edgeBoundary (C.edgeIndicator
        (C.actualPairEdge (site C start length) (site C start (length+1))
          (step_adjacent C start length))) = _
      rw [C.edgeIndicator_boundary]
      calc
        (C.vertexIndicator (site C start 0)+C.vertexIndicator (site C start length))+
            (C.vertexIndicator (site C start length)+C.vertexIndicator (site C start (length+1))) =
          C.vertexIndicator (site C start 0)+
            (C.vertexIndicator (site C start length)+C.vertexIndicator (site C start length))+
              C.vertexIndicator (site C start (length+1)) := by abel
        _ = _ := by rw [C.vertexIndicator_add_self,add_zero]

theorem path_zero_of_avoids (start : Fin C.ownerCycle.count) (length : ℕ)
    (e : ActualEdge C.centers) (v : Fin C.siteCount)
    (havoid : ∀ j≤length,v≠site C start j) (hve : v∈e.val) :
    pathChain C start length e=0 := by
  induction length with
  | zero => rfl
  | succ length ih =>
      have hz := ih (fun j hj => havoid j (by omega))
      have hvout : v∉(stepEdge C start length).val := by
        change v∉s(site C start length,site C start (length+1))
        simp only [Sym2.mem_iff,not_or]
        exact ⟨havoid length (by omega),havoid (length+1) (by omega)⟩
      change pathChain C start length e+C.edgeIndicator (stepEdge C start length) e=0
      rw [hz,C.edgeIndicator_zero_of_avoids _ e hvout hve,add_zero]

def closedChain (start : Fin C.ownerCycle.count) (length : ℕ)
    (chord : (actualLinkSkeleton C.centers).Adj (site C start 0) (site C start length)) :
    ActualEdge C.centers → ZMod 2 :=
  pathChain C start length + C.edgeIndicator
    (C.actualPairEdge (site C start 0) (site C start length) chord)

theorem closedChain_closed (start : Fin C.ownerCycle.count) (length : ℕ)
    (chord : (actualLinkSkeleton C.centers).Adj (site C start 0) (site C start length)) :
    C.edgeBoundary (closedChain C start length chord)=0 := by
  rw [closedChain,map_add,path_boundary,C.edgeIndicator_boundary]
  calc
    (C.vertexIndicator (site C start 0)+C.vertexIndicator (site C start length))+
        (C.vertexIndicator (site C start 0)+C.vertexIndicator (site C start length)) =
      (C.vertexIndicator (site C start 0)+C.vertexIndicator (site C start 0))+
        (C.vertexIndicator (site C start length)+C.vertexIndicator (site C start length)) := by abel
    _ = 0 := by rw [C.vertexIndicator_add_self,C.vertexIndicator_add_self,add_zero]

theorem closedChain_zero_outside (start : Fin C.ownerCycle.count) (length : ℕ)
    (chord : (actualLinkSkeleton C.centers).Adj (site C start 0) (site C start length))
    (e : ActualEdge C.centers) (v : Fin C.siteCount)
    (hout : v∉vertices C start length) (hve : v∈e.val) :
    closedChain C start length chord e=0 := by
  have havoid : ∀ j≤length,v≠site C start j := by
    intro j hj he
    exact hout (he.symm ▸ site_mem_vertices C start hj)
  have hz := path_zero_of_avoids C start length e v havoid hve
  have hvout : v∉(C.actualPairEdge (site C start 0) (site C start length) chord).val := by
    change v∉s(site C start 0,site C start length)
    simp only [Sym2.mem_iff,not_or]
    exact ⟨havoid 0 (by omega),havoid length le_rfl⟩
  change pathChain C start length e+C.edgeIndicator _ e=0
  rw [hz,C.edgeIndicator_zero_of_avoids _ e hvout hve,add_zero]

def filling (start : Fin C.ownerCycle.count) (length : ℕ)
    (chord : (actualLinkSkeleton C.centers).Adj (site C start 0) (site C start length)) :
    ActualFaceFilling C :=
  DiskCovering.N27.Lower.Residual.ActualFaceFilling.ofCycle (closedChain C start length chord)
    (closedChain_closed C start length chord)

def supporters : Finset (Fin C.siteCount) := Finset.univ.image C.actualBoundary.support

theorem escape_support (start : Fin C.ownerCycle.count) (length : ℕ)
    (hcount : length+1<(supporters C).card) :
    ∃ j : Fin C.actualBoundary.size,
      C.actualBoundary.support j∉vertices C start length := by
  by_contra h
  push Not at h
  have hsub : supporters C⊆vertices C start length := by
    intro v hv
    obtain ⟨j,_hj,rfl⟩ := Finset.mem_image.mp hv
    exact h j
  have hcard := (Finset.card_le_card hsub).trans (vertices_card_le C start length)
  omega

/-- General form, retaining precisely the actual connected-collar
premise.  It can be reused outside the four phase parents whenever that
same geometric premise has been proved. -/
theorem supported_on_arc_of_connected
    (hconn : (DiskCovering.N27.Lower.Residual.MixedIncidence.system C).graph.Connected)
    (start : Fin C.ownerCycle.count) (length : ℕ)
    (chord : (actualLinkSkeleton C.centers).Adj (site C start 0) (site C start length))
    (escape : Fin C.actualBoundary.size)
    (hout : C.actualBoundary.support escape∉vertices C start length) :
    ∀ f∈(filling C start length chord).faces, f.val⊆vertices C start length := by
  apply (filling C start length chord).support_inside
    (vertices C start length) (vertices_owners C start length)
    (closedChain_zero_outside C start length chord) hconn
    (DiskCovering.N27.Lower.Residual.MixedIncidence.boundaryFace C escape) (C.actualBoundary.support escape)
    (C.actualBoundary.support_outer escape) ?_ hout
  change C.actualBoundary.support escape∈(C.actualBoundary.outsideFace escape).val
  rw [C.actualBoundary.outside_vertices]
  simp

theorem supported_on_arc (ha : C.outsideBlock.card=0)
    (start : Fin C.ownerCycle.count) (length : ℕ)
    (chord : (actualLinkSkeleton C.centers).Adj (site C start 0) (site C start length))
    (hcount : length+1<(supporters C).card) :
    ∀ f∈(filling C start length chord).faces, f.val⊆vertices C start length := by
  obtain ⟨escape,hout⟩ := escape_support C start length hcount
  exact supported_on_arc_of_connected C (DiskCovering.N27.Lower.Residual.MixedIncidence.system_connected C ha)
    start length chord escape hout

theorem supporters_card {b k : ℕ} (hB : C.owners.card=b) (hk : C.interfaceShell.card=k) :
    (supporters C).card=(Classification.SupportAccounting.used (Classification.BoundaryLabels.support C hB hk)).card := by
  let owner : Fin b → Fin C.siteCount := fun i =>
    C.ownerCycle.owner (Classification.BoundaryLabels.ownerIndex C hB i)
  have hinj : Function.Injective owner := by
    intro i j he
    have hi := C.ownerCycle.owner_injective he
    exact Fin.ext (by simpa only [Classification.BoundaryLabels.ownerIndex,Fin.val_cast] using congrArg Fin.val hi)
  have himage : supporters C=
      (Classification.SupportAccounting.used (Classification.BoundaryLabels.support C hB hk)).image owner := by
    ext v
    simp only [supporters,Classification.SupportAccounting.used,Finset.mem_image,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨j,hj⟩
      let q := (Classification.BoundaryLabels.shellEquiv C hk).symm j
      refine ⟨Classification.BoundaryLabels.support C hB hk q,⟨q,rfl⟩,?_⟩
      dsimp [owner]
      rw [Classification.BoundaryLabels.support_label]
      simpa only [q,Equiv.apply_symm_apply] using hj
    · rintro ⟨o,⟨j,hj⟩,hv⟩
      subst o
      refine ⟨Classification.BoundaryLabels.shellEquiv C hk j,?_⟩
      exact (Classification.BoundaryLabels.support_label C hB hk j).symm.trans hv
  rw [himage,Finset.card_image_of_injective _ hinj]

theorem phase_supporters_ge_six {b k : ℕ}
    (hB : C.owners.card=b) (hk : C.interfaceShell.card=k)
    (hp : (b,k)∈DiskCovering.N27.Lower.Residual.PhaseSupportDomain.parents) : 6≤(supporters C).card := by
  rw [supporters_card C hB hk]
  have hc := DiskCovering.N27.Lower.Residual.PhaseSupportDomain.actual_counts C hB hk hp
  simp only [DiskCovering.N27.Lower.Residual.PhaseSupportDomain.allowedCounts] at hc
  split_ifs at hc <;>
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hc <;>
    omega

/-- The short side of every owner chord of length at most four has only
its original owner labels in its actual selected filling, in all four
phase parents.  Endpoint and triangle identities are unchanged. -/
theorem phase_supported_on_arc {b k : ℕ}
    (hB : C.owners.card=b) (hk : C.interfaceShell.card=k)
    (hp : (b,k)∈DiskCovering.N27.Lower.Residual.PhaseSupportDomain.parents) (ha : C.outsideBlock.card=0)
    (start : Fin C.ownerCycle.count) (length : ℕ) (hlength : length≤4)
    (chord : (actualLinkSkeleton C.centers).Adj (site C start 0) (site C start length)) :
    ∀ f∈(filling C start length chord).faces, f.val⊆vertices C start length := by
  apply supported_on_arc C ha start length chord
  have hcount := phase_supporters_ge_six C hB hk hp
  omega


end
end DiskCovering.N27.Lower.Residual.OwnerArcFilling
