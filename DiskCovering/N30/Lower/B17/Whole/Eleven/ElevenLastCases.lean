module

public import DiskCovering.N30.Lower.B17.RemainingRims
public import DiskCovering.N30.Lower.B17.Unmarked.Eleven.ZeroElevenBareThree
public import DiskCovering.N30.Lower.B17.Unmarked.Eleven.ZeroElevenSingleExit
public import DiskCovering.N30.Lower.B17.MarkedEars.MarkedLocalRules
public import DiskCovering.N30.Lower.B17.Unmarked.Eleven.ZeroElevenMany
public import DiskCovering.N30.Lower.B17.MarkedEars.Center.MarkedCenterAngles

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Whole.Eleven.ElevenLastCases
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.Outer.SeventeenProfile DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier
open DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
noncomputable section
variable {ρ:ℝ} (M:StrictModel ρ)
local notation "D" => M.diagram

/-- The three-deep rim is excluded. A zero-ear eleven-rim competitor has two to four
original SSS faces in its recovered centre. A single-ear competitor has a genuine
oriented rim and centre passing the previously certified shell and rod tests. -/
theorem physical (hm:M.diagram.m=30) (hb:M.diagram.B=17):
    ∃P:Data M.diagram.center (originalBlock M.root),∃hk:P.size=11,∃whole:originalBlock M.root=Q D,
    Classification.OriginalShape.Shape M P ∧
    ((ears D=0 ∧ ∃(two:(deepSites M.diagram.center).card=2) (a:Fin P.size) (p:DiskCovering.N30.Lower.B17.Whole.Eleven.ElevenCatalog.Placement)
      (lim:p.model.val<664) (w:DiskCovering.N30.Lower.B17.Whole.Eleven.ElevenWord.Code),
      let C:=DiskCovering.N30.Lower.B17.Whole.Eleven.ElevenCatalog.rebase P a
      DiskCovering.N30.Lower.B17.Whole.Eleven.ElevenCatalog.Placed (DiskCovering.N30.Lower.B17.Whole.Eleven.ElevenCatalog.g M C hk two) p ∧ DiskCovering.N30.Lower.B17.Whole.Eleven.ElevenWord.Synchronized M C hk p whole w ∧
      DiskCovering.N30.Lower.B17.Whole.Eleven.ElevenWord.DegreeRules p.model w ∧ (∃i,DiskCovering.N30.Lower.B17.Whole.Eleven.ElevenWord.degree p.model w i≤5) ∧
      (Unmarked.ZeroTaxAtlas.shellCaps 11 (Unmarked.ZeroTaxAtlas.eleven ⟨p.model.val,lim⟩)).card∈Set.Icc 2 4) ∨
    (ears D=1 ∧ ∃(two:(deepSites M.diagram.center).card=2) (a:Fin P.size) (p:DiskCovering.N30.Lower.B17.Whole.Eleven.ElevenCatalog.Placement)
      (lim:p.model.val<664) (q:Rings.RingMesh.Motion 11) (w:Rings.RingMesh.Code 11),
      let C:=DiskCovering.N30.Lower.B17.Whole.Eleven.ElevenCatalog.rebase P a
      DiskCovering.N30.Lower.B17.Whole.Eleven.ElevenCatalog.Placed (DiskCovering.N30.Lower.B17.Whole.Eleven.ElevenCatalog.g M C hk two) p ∧ Rings.RingMesh.Synchronized M C hk q whole w ∧
      w.ear=some (0,0) ∧ MarkedEars.Caps.MarkedCapMarket.spelling w∈MarkedEars.Eleven.MarkedElevenFront.remainder ∧
      DeepGeometry.Flux.DeepFlux.coverage DeepGeometry.Flux.DeepFlux.profiles p.model true=false ∧
      MarkedEars.Three.MarkedThreeLayer.atPrice MarkedEars.Certificates.Eleven.ThreeTaxes.EarElevenThreeTaxes.rows (Unmarked.ZeroTaxAtlas.eleven ⟨p.model.val,lim⟩)
        (MarkedEars.MarkedTips.relative (Unmarked.ZeroTaxOriginal.motion p) q) w=false ∧
      MarkedEars.MarkedSource.paid w (MarkedEars.Eleven.MarkedElevenTail.oriented (Unmarked.ZeroTaxAtlas.eleven ⟨p.model.val,lim⟩)
        (MarkedEars.MarkedTips.relative (Unmarked.ZeroTaxOriginal.motion p) q))=false ∧
      MarkedEars.Center.MarkedCenterCuts.allowed (Unmarked.ZeroTaxAtlas.eleven ⟨p.model.val,lim⟩)
        (MarkedEars.MarkedTips.relative (Unmarked.ZeroTaxOriginal.motion p) q) w ∧
      MarkedEars.Center.MarkedCenterStars.admits p.model (MarkedEars.MarkedTips.relative (Unmarked.ZeroTaxOriginal.motion p) q) w=true ∧
      MarkedEars.MarkedIncidence.feasible ⟨p.model.val,lim⟩
        (MarkedEars.Center.MarkedCenterWord.read (MarkedEars.MarkedTips.relative (Unmarked.ZeroTaxOriginal.motion p) q) w)=true ∧
      MarkedEars.MarkedLocalRules.mandatory ⟨p.model.val,lim⟩
        (MarkedEars.Center.MarkedCenterWord.read (MarkedEars.MarkedTips.relative (Unmarked.ZeroTaxOriginal.motion p) q) w)=true ∧
      MarkedEars.Center.MarkedCenterAngles.possible (Unmarked.ZeroTaxAtlas.eleven ⟨p.model.val,lim⟩)
        (MarkedEars.MarkedTips.relative (Unmarked.ZeroTaxOriginal.motion p) q) w=true)):=by
  obtain ⟨P,S,whole,_,low,hk,_,few,_⟩:=DiskCovering.N30.Lower.B17.RemainingRims.eleven_only M hm hb
  refine ⟨P,hk,whole,S,?_⟩
  rcases (show ears D=0 ∨ ears D=1 by omega) with none|one
  · obtain ⟨two,a,p,w,lim,placed,H,_,rules,small,_⟩:=DiskCovering.N30.Lower.B17.Whole.Eleven.ElevenOriginalSource.physical M P hk hm hb whole S
    let C:=DiskCovering.N30.Lower.B17.Whole.Eleven.ElevenCatalog.rebase P a;let m:Fin 664:=⟨p.model.val,lim⟩
    let T:=Unmarked.ZeroTaxAtlas.shellCaps 11 (Unmarked.ZeroTaxAtlas.eleven m)
    have s:=Unmarked.Eleven.ZeroElevenBase.shape M P S a
    have pos:T.Nonempty:=by
      by_contra empty
      exact Unmarked.Eleven.ZeroElevenBareThree.excluded M C hk two hm hb whole s none p lim placed w H rules small
        (Finset.not_nonempty_iff_eq_empty.mp empty)
    have multiple:T.card≠1:=fun h=>Unmarked.Eleven.ZeroElevenSingleExit.excluded M C hk two hm hb whole s none p lim placed w H rules small h
    have nonzero:=Finset.card_pos.mpr pos
    have bound:T.card<5:=by
      by_contra high
      have h5:5≤(Unmarked.ZeroTaxAtlas.shellCaps 11 (Unmarked.ZeroTaxAtlas.eleven ⟨p.model.val,lim⟩)).card:=by
        change 5≤T.card;omega
      exact Unmarked.Eleven.ZeroElevenMany.excluded M C hk two hm hb whole s none p lim placed w H rules small h5
    have h2:2≤(Unmarked.ZeroTaxAtlas.shellCaps 11 (Unmarked.ZeroTaxAtlas.eleven ⟨p.model.val,lim⟩)).card:=by
      change 2≤T.card;omega
    have h4:(Unmarked.ZeroTaxAtlas.shellCaps 11 (Unmarked.ZeroTaxAtlas.eleven ⟨p.model.val,lim⟩)).card≤4:=by
      change T.card≤4;omega
    exact Or.inl ⟨none,two,a,p,lim,w,placed,H,rules,small,h2,h4⟩
  · obtain ⟨two,a,p,lim,q,w,place,H,tag,win,flux,price,tail,_⟩:=
      MarkedEars.Eleven.MarkedElevenFront.physical M P hk hm hb whole S one low
    let C:=DiskCovering.N30.Lower.B17.Whole.Eleven.ElevenCatalog.rebase P a
    have star:=MarkedEars.Center.MarkedCenterStars.physical M C hk two p whole hm hb one q w H tag lim place
    have cuts:=MarkedEars.Center.MarkedCenterCuts.original M C hk two whole hm hb one p lim place q w H tag
    have sync:=MarkedEars.Center.MarkedCenterWord.original M C hk p whole hm hb one q w H tag
    have inc:=MarkedEars.MarkedIncidence.physical M C hk two p whole hm hb one (Unmarked.Eleven.ZeroElevenBase.shape M P S a) low lim place _ sync
    have cap:=MarkedEars.MarkedLocalRules.original M C hk two whole hm hb one p lim place q w H tag
    have angular:=MarkedEars.Center.MarkedCenterAngles.original M C hk hb (Unmarked.ZeroTaxOriginal.motion p) q _
      (MarkedEars.MarkedTips.relabel (Unmarked.ZeroTaxOriginal.motion p) q)
      (Unmarked.ZeroTaxOriginal.eleven_network M C whole hk two hm hb p lim place)
      w (Rings.RingMesh.mesh M C hk hb q whole H one.le) tag
    exact Or.inr ⟨one,two,a,p,lim,q,w,place,H,tag,win,flux,price,tail,cuts,star,inc,cap,angular⟩

end
end DiskCovering.N30.Lower.B17.Whole.Eleven.ElevenLastCases
