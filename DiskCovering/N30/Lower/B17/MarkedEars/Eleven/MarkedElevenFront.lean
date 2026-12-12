module

public import DiskCovering.N30.Lower.B17.MarkedEars.Certificates.Eleven.Annuli.EarElevenAnnuli
public import DiskCovering.N30.Lower.B17.MarkedEars.Three.MarkedThreeElevenTaxes
public import DiskCovering.N30.Lower.B17.MarkedEars.Eleven.MarkedElevenTail
public import DiskCovering.N30.Lower.B17.DeepGeometry.Flux.DeepFluxExit
meta import DiskCovering.N30.Lower.B17.MarkedEars.Certificates.Eleven.Annuli.EarElevenAnnuli
meta import DiskCovering.N30.Lower.B17.MarkedEars.Three.MarkedThreeQuote
meta import DiskCovering.N30.Lower.B17.MarkedEars.Eleven.MarkedElevenTail

@[expose] public section
namespace DiskCovering.N30.Lower.B17.MarkedEars.Eleven.MarkedElevenFront
open Three.MarkedThreeQuote Three.MarkedThreeWindow Caps.MarkedCapMarket Rings.RingMesh
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.Outer.SeventeenProfile DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary
open scoped BigOperators

abbrev Index:=Std.HashMap (List Nat) (List Nat)
def rates:=Certificates.Eleven.Annuli.EarElevenAnnuli.rows.toArray
def lookup:Index×Index:=Certificates.Eleven.Annuli.EarElevenAnnuli.rows.zipIdx.foldl (fun (d,b) (r,i)=>
  if r.box.lo=r.box.hi then (d.insert r.box.lo (i::d.getD r.box.lo []),b)
  else let key:=r.box.lo.take 5;(d,b.insert key (i::b.getD key []))) ({},{})
def indices (v:List Nat):=let c:=v.scanl (·+·) 0;lookup.1.getD c []++lookup.2.getD (c.take 5) []
def accepted (v:List Nat):=(indices v).any (fun i=>rates[i]?.any (acceptsFor 11 v))
def remainder := (remaining 11).filter (fun v=>!accepted v)

theorem tariffs : Certificates.Eleven.Annuli.EarElevenAnnuli.rows.all (checkFor 11)=true:=
  Certificates.Eleven.Annuli.EarElevenAnnuli.verified

noncomputable section
variable {ρ:ℝ} (M:StrictModel ρ) (P:Data M.diagram.center (originalBlock M.root))
variable (hk:P.size=11) (hm:M.diagram.m=30) (hb:M.diagram.B=17) (whole:originalBlock M.root=Q M.diagram)
local notation "D" => M.diagram

include hm hb whole in
theorem possible (S:Classification.OriginalShape.Shape M P) (one:ears D=1)
    (low:∃v∈Q D,(DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors M.diagram.center v).card≤5)
    (q:Motion 11) (w:Code 11) (H:Synchronized M P hk q whole w) (tag:w.ear=some (0,0)):
    accepted (spelling w)=false:=by
  cases e:accepted (spelling w) with
  | false=>rfl
  | true=>
    obtain ⟨i,_,hit⟩:=List.any_eq_true.mp e
    cases eq:rates[i]? with
    | none=>simp [eq] at hit
    | some r=>
      have yes:acceptsFor 11 (spelling w) r=true:=by simpa only [eq,Option.any_some] using hit
      have mem:r∈Certificates.Eleven.Annuli.EarElevenAnnuli.rows:=List.mem_of_getElem? (by simpa [rates] using eq)
      have mesh:=Rings.RingMesh.mesh M P hk hb q whole H one.le
      have decode:(Bare.MarkedBareBox.blank (spelling w)).word=w:=decode_spelling tag
      exact (physicalFor M P hk hm hb whole (Or.inr rfl) S one low q _ (decode.symm ▸ mesh) r
        (List.all_eq_true.mp tariffs r mem) yes).elim

include hm hb whole in
theorem physical (S:Classification.OriginalShape.Shape M P) (one:ears D=1)
    (low:∃v∈Q D,(DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors M.diagram.center v).card≤5):
    ∃(two : (DiskCovering.Geometry.CentralPatch.CentralBarrier.deepSites M.diagram.center).card=2) (a:Fin P.size) (p:Whole.Eleven.ElevenCatalog.Placement)
      (bound:p.model.val<664) (q:Motion 11) (w:Code 11),
      let C:=Whole.Eleven.ElevenCatalog.rebase P a
      Whole.Eleven.ElevenCatalog.Placed (Whole.Eleven.ElevenCatalog.g M C hk two) p ∧ Synchronized M C hk q whole w ∧
      w.ear=some (0,0) ∧ spelling w∈remainder ∧ DeepGeometry.Flux.DeepFlux.coverage DeepGeometry.Flux.DeepFlux.profiles p.model true=false ∧
      Three.MarkedThreeLayer.atPrice Certificates.Eleven.ThreeTaxes.EarElevenThreeTaxes.rows (Unmarked.ZeroTaxAtlas.eleven ⟨p.model.val,bound⟩)
        (DiskCovering.N30.Lower.B17.MarkedEars.MarkedTips.relative (Unmarked.ZeroTaxOriginal.motion p) q) w=false ∧
      DiskCovering.N30.Lower.B17.MarkedEars.MarkedSource.paid w (DiskCovering.N30.Lower.B17.MarkedEars.Eleven.MarkedElevenTail.oriented (Unmarked.ZeroTaxAtlas.eleven ⟨p.model.val,bound⟩)
        (DiskCovering.N30.Lower.B17.MarkedEars.MarkedTips.relative (Unmarked.ZeroTaxOriginal.motion p) q))=false ∧
      ∀swap:Bool,DiskCovering.N30.Lower.B17.MarkedEars.MarkedSource.paid w
        (DiskCovering.N30.Lower.B17.MarkedEars.MarkedSource.triples (DiskCovering.N30.Lower.B17.MarkedEars.MarkedSource.central (Whole.Eleven.ElevenGraph.raw M C hk two) q swap))=false:=by
  obtain ⟨two,a,p,lim,q,w,placed,H,tag,win,old⟩:=DiskCovering.N30.Lower.B17.MarkedEars.Eleven.MarkedElevenWindow.physical M P hk hm hb whole S one low
  let C:=Whole.Eleven.ElevenCatalog.rebase P a
  have SC:=Unmarked.Eleven.ZeroElevenBase.shape M P S a
  have alive:DeepGeometry.Flux.DeepFlux.coverage DeepGeometry.Flux.DeepFlux.profiles p.model true=false:=by
    cases e:DeepGeometry.Flux.DeepFlux.coverage DeepGeometry.Flux.DeepFlux.profiles p.model true with
    | false=>rfl
    | true=>exact (DeepGeometry.Flux.DeepFlux.physical M C hk two hm hb whole p placed true one e).elim
  have keep:=possible M C hk hm hb whole SC one low q w H tag
  have tax:=Three.MarkedThreeElevenTaxes.possible M C hk hm hb whole two SC one low p lim placed q w H tag
  let u:=Unmarked.ZeroTaxOriginal.motion p
  have tail:=DiskCovering.N30.Lower.B17.MarkedEars.Eleven.MarkedElevenTail.excluded M C hk hm hb one u q (DiskCovering.N30.Lower.B17.MarkedEars.MarkedTips.relative u q)
    (DiskCovering.N30.Lower.B17.MarkedEars.MarkedTips.relabel u q) (Unmarked.ZeroTaxOriginal.eleven_network M C whole hk two hm hb p lim placed)
    w (Rings.RingMesh.mesh M C hk hb q whole H one.le)
  exact ⟨two,a,p,lim,q,w,placed,H,tag,List.mem_filter.mpr ⟨win,by simp [keep]⟩,alive,tax,tail,old⟩

end
end DiskCovering.N30.Lower.B17.MarkedEars.Eleven.MarkedElevenFront
