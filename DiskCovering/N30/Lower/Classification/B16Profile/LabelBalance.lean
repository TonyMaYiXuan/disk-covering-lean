module

public import DiskCovering.N30.Lower.Classification.B16Profile.OnePathCharges

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.B16Profile.SixteenProfile.LabelBalance
open Root (radius_lt_upperRadius upperRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open B17Profile.Path.SeventeenProfile B17Profile.SeventeenProfile B17Profile.SevenArc.SeventeenProfile B17Profile.Outer.SeventeenProfile DiskCovering.N30.Lower.B16.StarFaceGeometry
open scoped Classical BigOperators
noncomputable section

variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)

def core (w : Fin D.m→ℝ) (f : D.Face) :=
  area f upperRadius+∑ v∈deepSites D.center,w v*angleAt v f

theorem total (w : Fin D.m→ℝ) :
    (∑ f∈layer D (Q D) 3,core D w f)=(∑ f∈layer D (Q D) 3,area f upperRadius)+
      (∑ v∈deepSites D.center,w v)*(2*Real.pi) := by
  unfold core
  rw [Finset.sum_add_distrib,Finset.sum_comm (s:=layer D (Q D) 3) (t:=deepSites D.center),Finset.sum_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro v deep
  rw [←Finset.mul_sum]
  have sub : DiskCovering.N30.Lower.B16.StarFaceGeometry.star D.center v⊆layer D (Q D) 3:=fun f h=>at_deep D deep ((mem_star _ _).mp h)
  rw [all_angles D.normalizedCover (mem_interiorSites.mp (Finset.mem_sdiff.mp deep).1) sub]

theorem on_face (w : Fin D.m→ℝ) (f : D.Face) :
    core D w f=area f upperRadius+∑ v∈f.val∩deepSites D.center,w v*angleAt v f := by
  unfold core
  congr 1
  symm
  apply Finset.sum_subset_zero_on_sdiff Finset.inter_subset_right
  · intro v hv
    have ne : v∉f.val:=fun h=>(Finset.mem_sdiff.mp hv).2 (Finset.mem_inter.mpr ⟨h,(Finset.mem_sdiff.mp hv).1⟩)
    simp [angleAt,ne]
  · intro v hv; rfl

variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))

include P in
theorem contradiction (hn : M.diagram.m=29) (hb : M.diagram.B=16) (whole : originalBlock M.root=Q M.diagram)
    {w : Fin M.diagram.m→ℝ} {t : ℝ}
    (ledger : (∑ f∈layer M.diagram (Q M.diagram) 3,core M.diagram w f)+
      (∑ f∈layer M.diagram (Q M.diagram) 2,DiskCovering.N30.Lower.Classification.B16Profile.SixteenProfile.OnePath.outer M.diagram f)≤t)
    (strict : 16*2.59+t<2*Real.pi*(9.79+0.664+(∑ v∈deepSites M.diagram.center,w v))) : False := by
  let D:=M.diagram
  have outPrice:=DiskCovering.N30.Lower.Classification.B16Profile.SixteenProfile.OnePath.outside_charge M hn hb
  have empty:=no_owner_faces D M.root hn hb (D.rho_lt.trans radius_lt_upperRadius)
  have scale:=B17Profile.Outer.SeventeenProfile.layers D (fun f=>area f upperRadius)
  rw [empty,Finset.sum_empty,zero_add,B17Profile.Outer.SeventeenProfile.total] at scale
  have turns:=flux M P whole
  dsimp only at turns
  rw [whole] at turns
  rw [total] at ledger
  dsimp only [DiskCovering.N30.Lower.Classification.B16Profile.SixteenProfile.OnePath.outer] at ledger
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum] at ledger outPrice
  linarith only [ledger,outPrice,scale,turns,strict]

end
end DiskCovering.N30.Lower.Classification.B16Profile.SixteenProfile.LabelBalance
