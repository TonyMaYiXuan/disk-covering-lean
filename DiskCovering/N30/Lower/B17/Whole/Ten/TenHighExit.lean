module

public import DiskCovering.N30.Lower.B17.Whole.Ten.TenHighOrdered
public import DiskCovering.N30.Lower.B17.Ears.Two.TwoEarsTen

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Whole.Ten.TenHighExit
open Rings.RingMesh DiskCovering.N30.Lower.B17.Whole.Ten.TenGraph DiskCovering.N30.Lower.B17.Whole.Ten.TenHighSearch DiskCovering.N30.Lower.B17.Whole.Ten.TenHighPrice
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.Outer.SeventeenProfile DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralBarrier
open DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree

/-- In an intact ten-shell competitor one of the thirteen original inner sites
has degree at most five. All 97 receiver markings of the five possible high
cores lead to a contradiction on the original unit pins and original cells. -/
theorem low {ρ : ℝ} (M : StrictModel ρ)
    (P : Data M.diagram.center (originalBlock M.root)) (hk : P.size=10)
    (three : (deepSites M.diagram.center).card=3) (hm : M.diagram.m=30) (hb : M.diagram.B=17)
    (whole : originalBlock M.root=Q M.diagram) (S : Classification.OriginalShape.Shape M P) :
    ∃v∈Q M.diagram,(neighbors M.diagram.center v).card≤5 := by
  classical
  by_contra! high
  have deepHigh (d : Deep) : 6≤(neighbors M.diagram.center (deep M three d)).card :=
    high _ (owned M P hk three (.inr d))
  obtain ⟨valid,small⟩:=high_sparse M P whole hk three hm hb deepHigh
  obtain ⟨p,matched⟩:=complete _ valid small (deep_links M P hk three hm hb whole)
  have few:=Ears.Two.TwoEarsTen.at_most_one M P hm hb hk whole S
  obtain ⟨w,sync⟩:=Rings.RingMesh.physical M P hk (motion p) whole hm hb few
  have net:=Rings.RingMesh.mesh M P hk hb (motion p) whole sync few
  obtain ⟨a,modelEq,word,located⟩:=DiskCovering.N30.Lower.B17.Whole.Ten.TenHighMarks.physical M P hk three hm hb whole p high matched w sync
  rcases Bool.or_eq_true_iff.mp located with invoice|ordered
  · obtain ⟨q,_,found⟩:=List.any_eq_true.mp invoice
    have eq:q.1=a:=eq_of_beq found
    exact paid M P hk three hm hb whole p q.1 q.2.val q.2.property matched ((congrArg TenHighPrice.Address.model eq).trans modelEq) w ((congrArg TenHighPrice.Address.code eq).trans word) net
  · obtain ⟨v,member,found⟩:=List.any_eq_true.mp ordered
    have em:v.1=DiskCovering.N30.Lower.B17.Whole.Ten.TenHighOrdered.mounting v.2:=by
      simp only [orders,List.mem_cons,List.not_mem_nil,or_false] at member
      rcases member with rfl|rfl <;> rfl
    have eq:DiskCovering.N30.Lower.B17.Whole.Ten.TenHighOrdered.mounting v.2=a:=em.symm.trans (eq_of_beq found)
    exact DiskCovering.N30.Lower.B17.Whole.Ten.TenHighOrdered.excluded M P hk three hm hb whole p v.2 matched ((congrArg TenHighPrice.Address.model eq).trans modelEq) w ((congrArg TenHighPrice.Address.code eq).trans word) net

end DiskCovering.N30.Lower.B17.Whole.Ten.TenHighExit
