module

public import DiskCovering.N30.Lower.Classification.B16Profile.OnePathPrice
public import DiskCovering.N30.Lower.Classification.B16Profile.RimCensus

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.B16Profile.SixteenProfile.OnePath
open Root (radius_lt_upperRadius upperRadius upperRadiusQ)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open B17Profile.Path.SeventeenProfile B17Profile.SeventeenProfile B17Profile.SevenArc.SeventeenProfile B17Profile.Outer.SeventeenProfile DiskCovering.N30.Lower.B16.StarFaceGeometry DiskCovering.N30.Lower.Classification.BoundaryFacePrices
open scoped BigOperators Classical
noncomputable section

variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)

def central (f : D.Face) := area f upperRadius+0.6*sector D (deepSites D.center) f
def outer (f : D.Face) := area f upperRadius-0.664*sector D (Finset.univ\Q D) f

theorem collar (hU : D.rho<upperRadius) (f : D.Face) (h : f∈layer D (Q D) 2) : outer D f≤0.687 :=
  two_face D _ _ single_owner (by norm_num [upperRadius,upperRadiusQ]) hU.le h

theorem inner_one (hU : D.rho<upperRadius) (f : D.Face) (h : (f.val∩deepSites D.center).card=1) :
    central D f≤2.003 := B17Profile.Ten.SeventeenProfile.ChordPrices.one_deep_at D _ _ single_deep hU f h

theorem inner_two (hU : D.rho<upperRadius) (f : D.Face) (h : (f.val∩deepSites D.center).card=2) :
    central D f≤0.6*Real.pi+0.739 :=
  B17Profile.Ten.SeventeenProfile.ChordPrices.two_deep_at D _ _ (by norm_num) opposite_shell hU f h

variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))

theorem ordinary (whole : originalBlock M.root=Q M.diagram) (i : Fin P.size)
    (count : ((P.insideFace i).val∩deepSites M.diagram.center).card=1) :
    central M.diagram (P.insideFace i)+outer M.diagram (P.outsideFace i)≤2.535 :=
  B17Profile.Ten.SeventeenProfile.ChordPrices.paired_at M P whole i (deepSites M.diagram.center) (p:=0.664) (q:=0.6)
    (fun h=>(Finset.mem_sdiff.mp h).2 (Finset.mem_inter.mp (P.vertex_mem i)).2)
    (fun h=>(Finset.mem_sdiff.mp h).2 (Finset.mem_inter.mp (P.vertex_mem _)).2) count
    (fun _ h0 h1=>deep_pair h0 h1)

theorem ear (whole : originalBlock M.root=Q M.diagram) (i : Fin P.size)
    (shell : P.insideFace i∈shellTriangles M.diagram) :
    central M.diagram (P.insideFace i)+outer M.diagram (P.outsideFace i)≤1.946 :=
  B17Profile.Ten.SeventeenProfile.ChordPrices.pure_pair_at M P _ _ _ (fun _ h0 h1=>ear_pair h0 h1) whole i shell

theorem outside_charge (hn : M.diagram.m=29) (hb : M.diagram.B=16) :
    (∑ f∈layer M.diagram (Q M.diagram) 1,(area f upperRadius+0.664*sector M.diagram (Q M.diagram) f))+
      9.79*(2*Real.pi)≤DiskCovering.N30.Lower.Classification.OwnerAreaBudget.flux M.diagram/(2*upperRadius^2)+16*2.59 := by
  let D:=M.diagram
  have hU:=D.rho_lt.trans radius_lt_upperRadius
  have U : 0<upperRadius:=by norm_num [upperRadius,upperRadiusQ]
  have single:=singles D M.root hn hb hU
  have none : ears D=0:=Finset.card_eq_zero.mpr (no_owner_faces D M.root hn hb hU)
  have price:=B17Profile.Switch.SeventeenProfile.boundary_price_at D tariff (by norm_num [tariff]) (by norm_num [tariff]) accepted hU
  have hbR : (D.B:ℝ)=16:=by exact_mod_cast hb
  rw [hbR] at price
  have localBound (i : Fin D.B) : area (face D i) upperRadius+0.664*sector D (Q D) (face D i)≤
      chordCapacity 0.664 (B17Profile.Switch.SeventeenProfile.chord D i) := by
    have mem : face D i∈layer D (Q D) 1:=single ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)
    obtain ⟨a,b,ne⟩:=boundary_labels D i
    have H:=one_face D 0.664 U hU.le mem
    rw [chord_of_pair D (Finset.mem_filter.mp mem).2 ne a b (out D _) (out D _) upperRadius] at H
    exact H
  rw [←single,Finset.sum_image (DiskCovering.N30.Lower.Classification.ThreeEdge.no_ears_injective D none).injOn]
  have all:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>localBound i)
  norm_num [tariff] at price
  linarith only [price,all]

include P in
theorem overspent (hn : M.diagram.m=29) (hb : M.diagram.B=16)
    (whole : originalBlock M.root=Q M.diagram) (dc : (deepSites M.diagram.center).card=3)
    (bills : (∑ f∈layer M.diagram (Q M.diagram) 3,central M.diagram f)+
      (∑ f∈layer M.diagram (Q M.diagram) 2,outer M.diagram f)≤
      8*2.535+1.946+0.687+2.003+4*(0.6*Real.pi+0.739)) : False := by
  let D:=M.diagram
  have outPrice:=outside_charge M hn hb
  have hU:=D.rho_lt.trans radius_lt_upperRadius
  have empty:=no_owner_faces D M.root hn hb hU
  have scale:=B17Profile.Outer.SeventeenProfile.layers D (fun f=>area f upperRadius)
  rw [empty,Finset.sum_empty,zero_add,B17Profile.Outer.SeventeenProfile.total] at scale
  have turns:=flux M P whole
  dsimp only at turns
  rw [whole] at turns
  have deep:=B17Profile.Path.SeventeenProfile.full_deep_angles D
  rw [dc] at deep
  dsimp only [central,outer] at bills
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum] at bills outPrice
  norm_num only [Nat.cast_ofNat] at deep
  linarith only [bills,outPrice,scale,turns,deep,strict]

end
end DiskCovering.N30.Lower.Classification.B16Profile.SixteenProfile.OnePath
