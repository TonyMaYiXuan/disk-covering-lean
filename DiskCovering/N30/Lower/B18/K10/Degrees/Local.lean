module

public import DiskCovering.N30.Lower.B18.K10.Stars.Budget

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.Degrees.B18Actual.TenLocalDegrees
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter Stars.B18Actual.TenStarBudget
open scoped Classical

def four (S : Finset (Finset Site)) := Finset.univ.filter fun i : Interior=>degree S i=4
def possible (S : Finset (Finset Site)) :=
  decide (∀i : Interior,4≤degree S i) && (four S).checkAll (fun i=>(four S).checkAll fun j=>
    i==j || S.checkAll (fun t=>decide (¬(Sum.inr i∈t ∧ Sum.inr j∈t))))

noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ)
local notation "D" => M.diagram
variable (T : DiskCovering.N30.Lower.B18.K10.B18Actual.TenNecessary.Remaining M) (hb : M.diagram.B=18)
local notation "I" => interpret M T.P T.ten hb T.x T.y
local notation "W" => originalWord M T.P T.ten T.whole

include hb in
theorem physical (hm : M.diagram.m=30) (C : Finset (Finset Site)) (id : C=Caps.B18Actual.CapBalanced.originalCenter M T.P T.ten T.x T.y) :
    possible (region C W)=true:=by
  let S:=region C W
  have actual:=all_rows M T hb hm C id
  have inc:=Planar.Mesh.B18Actual.RawMesh.inj M T.P T.ten hb T.x T.y T.pair T.edge
  have val (i : Interior) := actual_degree M T hb hm C id i
  apply Bool.and_eq_true_iff.mpr
  constructor
  · apply decide_eq_true
    intro i
    rw [val i]
    exact interior_degree_at_least_four M.diagram.normalizedCover M.diagram.prepared.private_points _ (mem_interiorSites.mp (center_inside M T hb i))
  · apply (Finset.checkAll_eq_true _ _).mpr
    intro i fi
    apply (Finset.checkAll_eq_true _ _).mpr
    intro j fj
    by_cases eq:i=j
    · simp [eq]
    · apply Bool.or_eq_true_iff.mpr
      apply Or.inr
      apply (Finset.checkAll_eq_true _ _).mpr
      intro t source
      apply decide_eq_true
      rintro ⟨a,b⟩
      have hit:=Finset.mem_image_of_mem (Finset.image I) source
      rw [actual] at hit
      obtain ⟨f,_,same⟩:=Finset.mem_image.mp hit
      have whereI : I (.inr i)∈f.val:=same.symm ▸ Finset.mem_image_of_mem I a
      have whereJ : I (.inr j)∈f.val:=same.symm ▸ Finset.mem_image_of_mem I b
      have diff : I (.inr i)≠I (.inr j):=fun e=>eq (Sum.inr.inj (inc e))
      have x4:=(val i).symm.trans (Finset.mem_filter.mp fi).2
      have y4:=(val j).symm.trans (Finset.mem_filter.mp fj).2
      exact Classification.Quadrilateral.no_adjacent_four M (center_inside M T hb i) (center_inside M T hb j) x4 y4
        (Classification.ShortCaps.original_pair D diff whereI whereJ)
end
end DiskCovering.N30.Lower.B18.K10.Degrees.B18Actual.TenLocalDegrees
