module

public import DiskCovering.N27.Lower.Residual.PhaseClosure.ActualParentOuter
public import DiskCovering.N27.Lower.Residual.PhaseClosure.ActualCanonicalSector
public import DiskCovering.N27.Lower.Residual.PhaseClosure.ActualCanonicalOuter
public import DiskCovering.N27.Lower.Residual.PhaseClosure.OriginalCoreCanonicalBinding
public import DiskCovering.N27.Lower.Residual.PhaseClosure.OneDeepCoreCanonicalBinding

@[expose] public section

/-! One simultaneous ACTUAL entrance for the four requested parents.

The record below is constructed from an arbitrary ActualCompetitor and
the original count tuples. It retains ONE boundary D, ONE cyclic lift L,
ONE canonical word binding A, and ONE physical map on all 27 labels.
Its consumers do not choose a second boundary, lift, owner frame or face
witness. Central graph indices are conclusions, with only one global
two-deep exchange allowed by their original catalogue interface.

This is a common actual-data entrance, not a claim that the final filtered
original-frontier/source cover has been assembled. No new finite table or
numerical certificate is introduced. This source awaits local Lean. -/
namespace DiskCovering.N27.Lower.Residual.PhaseClosure.ActualCanonicalParent
open DiskCovering.Geometry.Basic (length)

open DiskCovering.N27.Lower.Classification DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralBarrier
open Classification.SupportRunOrder Classification.SupportWordEncoding
noncomputable section

variable {R : ℝ} (C : ActualCompetitor R)

abbrev InFour : Prop := DiskCovering.N27.Lower.Residual.PhaseClosure.ActualParentOuter.InFour C

/-- All geometric and canonical choices needed by the four parents.
Every field is constructed by actual_data from the original count-only
input; these are not extra premises on a strict competitor. -/
structure Data where
  inFour : InFour C
  D : DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.Data C.centers C.block
  L : ActualSupportLift C D
  A : DiskCovering.N27.Lower.Residual.PhaseClosure.ActualCanonicalPhysicalWord.Binding C D L
  hcount : C.ownerCycle.count=16 ∨ C.ownerCycle.count=17
  hsize : C.ownerCycle.count+(D.size+C.blockDeep.card)=27
  ha : C.outsideBlock.card=0
  hdeep : deepSites C.centers ⊆ C.block
  hp : Classification.SupportPatternBounds.Parent C.owners.card D.size

/-- An arbitrary real strict competitor in one of the four parents
produces the complete common state, with no catalogue assumption. -/
theorem actual_data (h : InFour C) : Nonempty (Data C) := by
  let D := C.boundary_of_fifteen_le (DiskCovering.N27.Lower.Residual.PhaseClosure.ActualParentOuter.owners_ge_fifteen C h)
  have hp := DiskCovering.N27.Lower.Residual.PhaseClosure.ActualParentOuter.parent_pattern C D h
  have hdeep := DiskCovering.N27.Lower.Residual.PhaseClosure.ActualParentOuter.deep_subset C h
  obtain ⟨L,⟨A⟩⟩ := DiskCovering.N27.Lower.Residual.PhaseClosure.ActualCanonicalPhysicalWord.actual_binding C D hp hdeep
  have hsize : C.ownerCycle.count+(D.size+C.blockDeep.card)=27 := by
    rcases h with h | h | h | h
    · exact Classification.ActualPhaseNetwork.four_parent_size C D DiskCovering.N27.Lower.Residual.PhaseClosure.Goals.first (Or.inl rfl) h
    · exact Classification.ActualPhaseNetwork.four_parent_size C D DiskCovering.N27.Lower.Residual.PhaseClosure.Goals.second (Or.inr (Or.inl rfl)) h
    · exact Classification.ActualPhaseNetwork.four_parent_size C D DiskCovering.N27.Lower.Residual.PhaseClosure.Goals.third
        (Or.inr (Or.inr (Or.inl rfl))) h
    · exact Classification.ActualPhaseNetwork.four_parent_size C D DiskCovering.N27.Lower.Residual.PhaseClosure.Goals.fourth
        (Or.inr (Or.inr (Or.inr rfl))) h
  exact ⟨{
    inFour := h, D := D, L := L, A := A, hcount := A.owner_count,
    hsize := hsize, ha := DiskCovering.N27.Lower.Residual.PhaseClosure.ActualParentOuter.outside_zero C h,
    hdeep := hdeep, hp := hp }⟩

namespace Data
variable {C} (P : Data C)
local instance : NeZero P.D.size := ⟨by have := P.D.size_ge_three; omega⟩

/-- The single common map, used for OII, central and every outer face. -/
def physical : Fin 27 → Fin C.siteCount :=
  DiskCovering.N27.Lower.Residual.PhaseClosure.ActualCanonicalTarget.physical C P.D P.hsize P.A.f P.A.base P.A.reverse

def word : List ℕ := DiskCovering.N27.Lower.Residual.PhaseClosure.ActualCanonicalTarget.word C P.D P.A.f

theorem physical_injective : Function.Injective P.physical :=
  DiskCovering.N27.Lower.Residual.PhaseClosure.ActualCanonicalTarget.physical_injective C P.D P.hsize P.hcount
    P.A.f P.A.base P.A.reverse

/-- The source consumer's Relabel is the pullback of this exact map. -/
theorem relabel_physical {n : ℕ} (hc : C.ownerCycle.count=n+1) (v : Fin 27) :
    Classification.ActualPhaseNetwork.site27 C P.D P.hsize
        ((P.A.relabel hc P.hsize P.ha).label v) = P.physical v :=
  P.A.physical_eq hc P.hsize P.ha v

/-- Original OII faces, not independently created three-point hubs. -/
theorem original_oii_face {n : ℕ} (hc : C.ownerCycle.count=n+1)
    (j : Fin P.word.length) :
    (DiskCovering.N27.Lower.Residual.PhaseClosure.CanonicalOII.face (n+1) P.word j).image P.physical =
      (P.D.outsideFace (shellEdge P.A.f.shift P.A.f.reverse
        (Fin.cast (DiskCovering.N27.Lower.Residual.PhaseClosure.ActualCanonicalTarget.word_length C P.D P.A.f) j))).val :=
  P.A.original_oii_face hc P.hsize j

/-- Exact source sector widths on the same chosen lift, including zero. -/
theorem sector_width (i : Fin P.D.size) :
    Classification.SupportWordCensus.sourceWord C.ownerCycle.count P.D.size P.A.f.index i =
      P.L.increment ((finRotate P.D.size).symm (P.A.sectorIndex i)) :=
  P.A.source_sector_width i

/-- Each positive canonical outer sector is an original literal Catalan
member whose entire physical face set is the same original sector part. -/
theorem canonical_sector (i : Fin P.D.size)
    (hw : 0 < Classification.ActualSectorFilling.width C P.D P.L (P.A.sectorIndex i)) :
    ∃ G ∈ Classification.OuterFanGrammar.catalog
        (Classification.ActualSectorLabels.count C P.D P.L (P.A.sectorIndex i)),
      Classification.OuterFanProduct.table
        (P.physical ∘ DiskCovering.N27.Lower.Residual.PhaseClosure.ActualCanonicalSector.canonicalLabel C P.D P.L P.A i) G =
          Classification.ActualOuterProduct.part C P.D P.L (P.A.sectorIndex i) :=
  DiskCovering.N27.Lower.Residual.PhaseClosure.ActualCanonicalSector.actual_canonical_catalan C P.D P.L P.A i
    P.hsize P.hp P.ha P.hdeep hw

/-- The whole uncanonical Cartesian product uses that same D and L. -/
theorem complete_outer_product :
    (Classification.ActualOuterData.outerFaces C P.D P.L).image Subtype.val ∈
      Classification.ActualOuterProduct.rawOuter C P.D P.L :=
  DiskCovering.N27.Lower.Residual.PhaseClosure.ActualParentOuter.complete_outer_product C P.D P.L P.inFour

/-- The full canonical outer product, including zero-width sectors,
uses P.A and maps onto the entire original outer face family. -/
theorem canonical_outer :
    ∃ F ∈ DiskCovering.N27.Lower.Residual.PhaseClosure.ActualCanonicalOuter.rawOuter C P.D P.L P.A,
      DiskCovering.N27.Lower.Residual.PhaseClosure.ActualCanonicalOuter.mapFaces P.physical F =
        (Classification.ActualOuterData.outerFaces C P.D P.L).image Subtype.val := by
  rcases P.hcount with hc | hc
  · exact DiskCovering.N27.Lower.Residual.PhaseClosure.ActualCanonicalOuter.actual_mem_canonical_rawOuter (n:=15)
      C P.D P.L P.A hc P.hsize P.hp P.ha P.hdeep
  · exact DiskCovering.N27.Lower.Residual.PhaseClosure.ActualCanonicalOuter.actual_mem_canonical_rawOuter (n:=16)
      C P.D P.L P.A hc P.hsize P.hp P.ha P.hdeep

/-- No original face has been dropped by the common necessary network. -/
theorem all_faces : Classification.ActualOuterData.allFaces C P.D P.L = Finset.univ :=
  DiskCovering.N27.Lower.Residual.PhaseClosure.ActualParentOuter.all_faces C P.D P.L P.inFour

theorem nonowner_neighborhood {v : Fin C.siteCount} (hv : v ∉ C.owners) :
    Classification.ActualOuterData.neighbors C P.D P.L v =
      DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors C.centers v :=
  DiskCovering.N27.Lower.Residual.PhaseClosure.ActualParentOuter.nonowner_neighborhood C P.D P.L P.inFour hv

theorem nonowner_degree {v : Fin C.siteCount} (hv : v ∉ C.owners) :
    4 ≤ (Classification.ActualOuterData.neighbors C P.D P.L v).card :=
  DiskCovering.N27.Lower.Residual.PhaseClosure.ActualParentOuter.degree_ge_four C P.D P.L P.inFour hv

theorem no_adjacent_four_four {v w : Fin C.siteCount}
    (hv : v ∉ C.owners) (hw : w ∉ C.owners)
    (hadj : Classification.ActualOuterData.Adj C P.D P.L v w)
    (hdv : (Classification.ActualOuterData.neighbors C P.D P.L v).card=4)
    (hdw : (Classification.ActualOuterData.neighbors C P.D P.L w).card=4) : False :=
  DiskCovering.N27.Lower.Residual.PhaseClosure.ActualParentOuter.no_adjacent_four_four C P.D P.L P.inFour hv hw hadj hdv hdw

theorem every_three_clique_is_listed {a b c : Fin C.siteCount}
    (hab : Classification.ActualOuterData.Adj C P.D P.L a b)
    (hbc : Classification.ActualOuterData.Adj C P.D P.L b c)
    (hca : Classification.ActualOuterData.Adj C P.D P.L c a) :
    ∃ f ∈ Classification.ActualOuterData.allFaces C P.D P.L, f.val={a,b,c} :=
  DiskCovering.N27.Lower.Residual.PhaseClosure.ActualParentOuter.every_three_clique_is_listed C P.D P.L P.inFour hab hbc hca

/-- The physical witness is always C.faceWitness of the same original
face. It is not reselected by a central, OII or outer certificate. -/
theorem original_face_same_witness (f : C.Face) :
    f ∈ Classification.ActualOuterData.allFaces C P.D P.L ∧
      ∀ v ∈ f.val, sqDist (C.faceWitness f) (C.centers v) ≤ C.coveringRadius^2 :=
  DiskCovering.N27.Lower.Residual.PhaseClosure.ActualParentOuter.original_face_same_witness C P.D P.L P.inFour f

/-- First parent: all original 6435 central keys in the common map. -/
theorem first_central (h : DiskCovering.N27.Lower.Residual.PhaseClosure.Goals.InParent C DiskCovering.N27.Lower.Residual.PhaseClosure.Goals.first) :
    ∃ t : DiskCovering.N27.Lower.Residual.PhaseClosure.CoreTransport.Target 6435, ∀ a b : Fin 11,
      (DiskCovering.N27.Lower.Residual.PhaseClosure.OriginalCentralData.entries t.original).graph.adj a b=true ↔
        VoronoiAdjacent C.centers
          (P.physical (DiskCovering.N27.Lower.Residual.PhaseClosure.OriginalCoreCanonicalBinding.label C.ownerCycle.count 9 t.flip a))
          (P.physical (DiskCovering.N27.Lower.Residual.PhaseClosure.OriginalCoreCanonicalBinding.label C.ownerCycle.count 9 t.flip b)) :=
  DiskCovering.N27.Lower.Residual.PhaseClosure.OriginalCoreCanonicalBinding.nine_actual_canonical_entry C P.D
    (P.D.size_eq_shell_card.trans h.2.1) h.2.2.1 P.hdeep P.hsize
    P.A.f P.A.base P.A.reverse

/-- Second parent: all original 8008 one-deep central graph keys. -/
theorem second_central (h : DiskCovering.N27.Lower.Residual.PhaseClosure.Goals.InParent C DiskCovering.N27.Lower.Residual.PhaseClosure.Goals.second) :
    ∃ i : Fin 8008, ∀ a b : Fin 11,
      (DiskCovering.N27.Lower.Residual.PhaseClosure.OneDeepCoreFramesTenData.original i).adj a b=true ↔
        VoronoiAdjacent C.centers
          (P.physical (DiskCovering.N27.Lower.Residual.PhaseClosure.OneDeepCoreCanonicalBinding.label C.ownerCycle.count 10 a))
          (P.physical (DiskCovering.N27.Lower.Residual.PhaseClosure.OneDeepCoreCanonicalBinding.label C.ownerCycle.count 10 b)) :=
  DiskCovering.N27.Lower.Residual.PhaseClosure.OneDeepCoreCanonicalBinding.ten_actual_canonical_entry C P.D
    (P.D.size_eq_shell_card.trans h.2.1) h.2.2.1 P.hdeep P.hsize
    P.A.f P.A.base P.A.reverse

/-- Third parent: all original 1320 complete central graph keys. -/
theorem third_central (h : DiskCovering.N27.Lower.Residual.PhaseClosure.Goals.InParent C DiskCovering.N27.Lower.Residual.PhaseClosure.Goals.third) :
    ∃ t : DiskCovering.N27.Lower.Residual.PhaseClosure.CoreTransport.Target 1320, ∀ a b : Fin 10,
      (DiskCovering.N27.Lower.Residual.PhaseClosure.EightOriginalData.original t.original).graph.adj a b=true ↔
        VoronoiAdjacent C.centers
          (P.physical (DiskCovering.N27.Lower.Residual.PhaseClosure.OriginalCoreCanonicalBinding.label C.ownerCycle.count 8 t.flip a))
          (P.physical (DiskCovering.N27.Lower.Residual.PhaseClosure.OriginalCoreCanonicalBinding.label C.ownerCycle.count 8 t.flip b)) :=
  DiskCovering.N27.Lower.Residual.PhaseClosure.OriginalCoreCanonicalBinding.eight_actual_canonical_entry C P.D
    (P.D.size_eq_shell_card.trans h.2.1) h.2.2.1 P.hdeep P.hsize
    P.A.f P.A.base P.A.reverse

/-- Fourth parent: all original 2002 one-deep complete central graph keys. -/
theorem fourth_central (h : DiskCovering.N27.Lower.Residual.PhaseClosure.Goals.InParent C DiskCovering.N27.Lower.Residual.PhaseClosure.Goals.fourth) :
    ∃ i : Fin 2002, ∀ a b : Fin 10,
      (DiskCovering.N27.Lower.Residual.PhaseClosure.OneDeepCoreFramesNineData.original i).adj a b=true ↔
        VoronoiAdjacent C.centers
          (P.physical (DiskCovering.N27.Lower.Residual.PhaseClosure.OneDeepCoreCanonicalBinding.label C.ownerCycle.count 9 a))
          (P.physical (DiskCovering.N27.Lower.Residual.PhaseClosure.OneDeepCoreCanonicalBinding.label C.ownerCycle.count 9 b)) :=
  DiskCovering.N27.Lower.Residual.PhaseClosure.OneDeepCoreCanonicalBinding.nine_actual_canonical_entry C P.D
    (P.D.size_eq_shell_card.trans h.2.1) h.2.2.1 P.hdeep P.hsize
    P.A.f P.A.base P.A.reverse

end Data



















end
end DiskCovering.N27.Lower.Residual.PhaseClosure.ActualCanonicalParent
