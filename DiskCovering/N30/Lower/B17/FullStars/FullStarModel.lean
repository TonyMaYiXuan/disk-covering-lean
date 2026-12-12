module

public import DiskCovering.N30.Lower.B17.FullStars.FullStarRates
public import DiskCovering.N30.Lower.B17.Unmarked.Eleven.ZeroElevenBase
meta import DiskCovering.N30.Lower.B17.Unmarked.Eleven.ZeroElevenBase
meta import DiskCovering.N30.Lower.B17.FullStars.FullStarRates

@[expose] public section
namespace DiskCovering.N30.Lower.B17.FullStars.FullStarModel
open DiskCovering.N30.Lower.B17.FullStars.FullStarRates Whole.Eleven.ElevenCatalog Whole.Eleven.ElevenGraph DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.Outer.SeventeenProfile
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open scoped BigOperators

set_option maxRecDepth 50000 in
private theorem upper_core : ∀m:Fin 664,
    (∀j:Rim,(base (Unmarked.Eleven.ZeroElevenBase.native m)).inner (.inl j)≤8) ∧
    (∀j:Fin 2,(base (Unmarked.Eleven.ZeroElevenBase.native m)).inner (.inr j)≤12):=by native_decide

def key (m:Fin 1038) (w:Whole.Eleven.ElevenWord.Code) (i:Fin 13) : DiskCovering.N30.Lower.B17.FullStars.FullStarPolygon.Key:=
  ⟨min 9 (Whole.Eleven.ElevenWord.degree m w (Unmarked.ZeroTaxOriginal.decode i)-4),by omega⟩

noncomputable section
variable {ρ:ℝ} (M:StrictModel ρ) (P:Data M.diagram.center (originalBlock M.root))
variable (hk:P.size=11) (two:(DiskCovering.Geometry.CentralPatch.CentralBarrier.deepSites M.diagram.center).card=2)
variable (hm:M.diagram.m=30) (hb:M.diagram.B=17) (whole:originalBlock M.root=Q M.diagram)
local notation "D" => M.diagram

include hm hb in
theorem degree_at (p:Placement) (lim:p.model.val<664) (placed:Placed (g M P hk two) p)
    (w:Whole.Eleven.ElevenWord.Code) (H:Whole.Eleven.ElevenWord.Synchronized M P hk p whole w) (i:Fin 13):
    (key p.model w i).val<9 ∧
      DiskCovering.N30.Lower.B17.FullStars.FullStarPolygon.degree (key p.model w i)=Whole.Eleven.ElevenWord.degree p.model w (Unmarked.ZeroTaxOriginal.decode i):=by
  have eq:Unmarked.Eleven.ZeroElevenBase.native ⟨p.model.val,lim⟩=p.model:=Fin.ext rfl
  have upper:=upper_core ⟨p.model.val,lim⟩
  rw [eq] at upper
  have lower:4≤Whole.Eleven.ElevenWord.degree p.model w (Unmarked.ZeroTaxOriginal.decode i):=
    (Whole.Eleven.ElevenWord.degree_rules M P hk two p whole hm hb placed w H).lower _
  have hi:Whole.Eleven.ElevenWord.degree p.model w (Unmarked.ZeroTaxOriginal.decode i)≤12:=by
    cases v:Unmarked.ZeroTaxOriginal.decode i with
    | inl j=>
      have a:=upper.1 j
      have b:=(w.step j).isLt
      simp only [Whole.Eleven.ElevenWord.degree,Whole.Eleven.ElevenWord.widthAt,Whole.Eleven.ElevenWord.advance]
      omega
    | inr j=>exact upper.2 j
  simp only [key,DiskCovering.N30.Lower.B17.FullStars.FullStarPolygon.degree,Fin.val_mk]
  omega

include hm hb in
/-- The same original placement supplies every term of the thirteen-star account. -/
theorem lower (p:Placement) (lim:p.model.val<664) (placed:Placed (g M P hk two) p)
    (w:Whole.Eleven.ElevenWord.Code) (H:Whole.Eleven.ElevenWord.Synchronized M P hk p whole w) (r:Rate) (paid:valid r=true) :
    let site:=name M P hk two p ∘ Unmarked.ZeroTaxOriginal.decode
    let k:=key p.model w
    let angle:=fun i:Fin 13=>(Fee r (k i)/100000:ℝ)
    let polygon:=fun i:Fin 13=>(U r (k i)/100000:ℝ)
    let side:=fun i:Fin 13=>(B r (k i)/100000:ℝ)
    ((r.flux/100000:ℝ)+(r.turn/100000:ℝ)+∑i,angle i)*(2*Real.pi)≤
      (∑f:M.diagram.Face,DiskCovering.N30.Lower.B17.FullStars.FullStarAccount.faceCost M site angle polygon side (r.flux/100000:ℝ) f)+
      ∑j,DiskCovering.N30.Lower.B17.FullStars.FullStarAccount.edgeCost M (r.turn/100000:ℝ) j:=by
  dsimp only
  apply DiskCovering.N30.Lower.B17.FullStars.FullStarAccount.lower M P whole
  · exact fun i=>Whole.Eleven.ElevenGraph.owned M P hk two _
  · intro i
    exact (Whole.Eleven.ElevenWord.physical_degree M P hk two p whole hm hb placed w H (Unmarked.ZeroTaxOriginal.decode i)).symm.trans
      (degree_at M P hk two hm hb whole p lim placed w H i).2.symm
  · intro i;positivity
  · intro i
    have val:=of_decide_eq_true (List.all_eq_true.mp paid (key p.model w i) (List.mem_finRange _))
    have line:((U r (key p.model w i):ℝ)*DiskCovering.N30.Lower.B17.FullStars.FullStarPolygon.coefficient (key p.model w i))≤
        100000*(B r (key p.model w i):ℝ):=by exact_mod_cast val
    linarith only [line]

end
end DiskCovering.N30.Lower.B17.FullStars.FullStarModel
