module

public import DiskCovering.N30.Lower.B17.Curvature.CurvatureRing

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Curvature.CurvatureExit
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.Outer.SeventeenProfile DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary
open Whole.Eleven.ElevenWord Whole.Eleven.ElevenCatalog
noncomputable section
open scoped Classical BigOperators
variable {ρ:ℝ} (M:StrictModel ρ) (P:Data M.diagram.center (originalBlock M.root))
variable (hk:P.size=11) (two:(DiskCovering.Geometry.CentralPatch.CentralBarrier.deepSites M.diagram.center).card=2) (p:Placement)
variable (whole:originalBlock M.root=Q M.diagram)
local notation "D"=>M.diagram

/-- Dispersion at most 21 for the thirteen full stars in a genuine, singly marked
eleven-shell disk. The only input to the finite local tariff is its three-corner degree row. -/
theorem physical (hm:M.diagram.m=30) (hb:M.diagram.B=17) (one:ears D=1) (w:Code) (H:Synchronized M P hk p whole w)
    (lim:p.model.val<664) (place:Placed (g M P hk two) p):
    DiskCovering.N30.Lower.B17.Curvature.CurvatureMass.energy (FullStars.FullStarModel.key p.model w)≤21:=by
  have present:=H.flag.trans one
  have choose:∃a,w.ear=some a:=by cases h:w.ear <;> simp_all
  obtain ⟨⟨a,b⟩,mark⟩:=choose
  have count:=DiskCovering.N30.Lower.B17.Curvature.CurvatureIncidence.width_count M P hk p whole w H one
  have ring:=DiskCovering.N30.Lower.B17.Curvature.CurvatureRing.registered w count mark (H.location a b mark).1
  let m:Fin 664:=⟨p.model.val,lim⟩
  have id:Unmarked.Eleven.ZeroElevenBase.native m=p.model:=Fin.ext rfl
  have rules:Whole.Eleven.ElevenWord.DegreeRules (Unmarked.Eleven.ZeroElevenBase.native m) w:=by
    rw [id]
    exact Whole.Eleven.ElevenWord.degree_rules M P hk two p whole hm hb place w H
  have all:=DiskCovering.N30.Lower.B17.Curvature.CurvatureTiles.local_bound (DiskCovering.N30.Lower.B17.Curvature.CurvatureCatalog.checked m) w rules
  apply DiskCovering.N30.Lower.B17.Curvature.CurvatureCharge.physical M P hk two p whole hm hb one w H lim place
  exact ⟨ring.1,by simpa only [id] using all,ring.2⟩

theorem degrees (hm:M.diagram.m=30) (hb:M.diagram.B=17) (one:ears D=1) (w:Code) (H:Synchronized M P hk p whole w)
    (lim:p.model.val<664) (place:Placed (g M P hk two) p) (i:Fin 13):
    Whole.Eleven.ElevenWord.degree p.model w (Unmarked.ZeroTaxOriginal.decode i)≤10:=by
  have bound:=physical M P hk two p whole hm hb one w H lim place
  let K:=FullStars.FullStarModel.key p.model w
  have oneSquare:DiskCovering.N30.Lower.B17.Curvature.CurvatureMass.deviation (K i)^2≤DiskCovering.N30.Lower.B17.Curvature.CurvatureMass.energy K:=
    Finset.single_le_sum (fun j _=>sq_nonneg (DiskCovering.N30.Lower.B17.Curvature.CurvatureMass.deviation (K j))) (Finset.mem_univ i)
  have maxKey:∀k:FullStars.FullStarPolygon.Key,DiskCovering.N30.Lower.B17.Curvature.CurvatureMass.deviation k^2≤21→FullStars.FullStarPolygon.degree k≤10:=by decide +kernel
  rw [←(FullStars.FullStarModel.degree_at M P hk two hm hb whole p lim place w H i).2]
  exact maxKey (K i) (oneSquare.trans bound)

end
end DiskCovering.N30.Lower.B17.Curvature.CurvatureExit
