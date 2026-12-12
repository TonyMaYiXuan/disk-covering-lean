module

public import DiskCovering.N30.Lower.B17.MarkedEars.Certificates.Three.Annuli.EarThreeAnnuli
meta import DiskCovering.N30.Lower.B17.MarkedEars.Certificates.Three.Annuli.EarThreeAnnuli
meta import DiskCovering.N30.Lower.B17.MarkedEars.Three.MarkedThreeQuote

@[expose] public section
namespace DiskCovering.N30.Lower.B17.MarkedEars.Three.MarkedThreeFront
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N30.Lower.B17.MarkedEars.Three.MarkedThreeQuote DiskCovering.N30.Lower.B17.MarkedEars.Three.MarkedThreeWindow Caps.MarkedCapMarket Rings.RingMesh
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.Outer.SeventeenProfile DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier
open scoped BigOperators

abbrev Index := Std.HashMap (List Nat) (List Nat)
def rates := Certificates.Three.Annuli.EarThreeAnnuli.rows.toArray
def lookup : Index×Index:=Certificates.Three.Annuli.EarThreeAnnuli.rows.zipIdx.foldl (fun (d,b) (r,i)=>
  if r.box.lo=r.box.hi then (d.insert r.box.lo (i::d.getD r.box.lo []),b)
  else let key:=r.box.lo.take 5;(d,b.insert key (i::b.getD key []))) ({},{})
def indices (v : List Nat) :=
  let c:=v.scanl (·+·) 0
  lookup.1.getD c []++lookup.2.getD (c.take 5) []
def accepted (v : List Nat) := (indices v).any (fun i=>rates[i]?.any (DiskCovering.N30.Lower.B17.MarkedEars.Three.MarkedThreeQuote.accepts v))
def remainder := (DiskCovering.N30.Lower.B17.MarkedEars.Three.MarkedThreeWindow.remaining 10).filter (fun v=>!accepted v)

private theorem tariffs : Certificates.Three.Annuli.EarThreeAnnuli.rows.all DiskCovering.N30.Lower.B17.MarkedEars.Three.MarkedThreeQuote.check=true:=
  Certificates.Three.Annuli.EarThreeAnnuli.verified

set_option maxHeartbeats 0 in
set_option maxRecDepth 300000 in
theorem size : (DiskCovering.N30.Lower.B17.MarkedEars.Three.MarkedThreeWindow.words 10).length=44176 ∧
    (DiskCovering.N30.Lower.B17.MarkedEars.Three.MarkedThreeWindow.remaining 10).length=14116 ∧ remainder.length≤309:=by native_decide

noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
variable (hk:P.size=10) (hm:M.diagram.m=30) (hb:M.diagram.B=17) (whole:originalBlock M.root=Q M.diagram)
local notation "D" => M.diagram

include hm hb whole in
theorem physical (three:(deepSites M.diagram.center).card=3) (S:Classification.OriginalShape.Shape M P) (ear:ears D=1)
    (low:∃v∈Q D,(DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors M.diagram.center v).card≤5) :
    ∃m : Fin 1976,∃p : Whole.Ten.TenContours.Frame,∃v : Code 10,Whole.Ten.TenLowMount.Installation M P hk three hb whole m p v ∧
      ∃q : Motion 10,∃w : Code 10,Synchronized M P hk q whole w ∧ w.ear=some (0,0) ∧ spelling w∈remainder:=by
  obtain ⟨m,p,v,A,j,high⟩:=Bare.MarkedBareTen.original M P hk hm hb whole three S ear low
  have actual:∃i,B18.Planar.B18Actual.RunGeometry.steps M P whole i=3:=⟨_,(A.word.steps j).symm.trans high⟩
  obtain ⟨q,w,sync,tag,member⟩:=DiskCovering.N30.Lower.B17.MarkedEars.Three.MarkedThreeWindow.physical M P hk hm hb whole (Or.inl rfl) ear actual
  refine ⟨m,p,v,A,q,w,sync,tag,List.mem_filter.mpr ⟨member,?_⟩⟩
  cases paid:accepted (spelling w) with
  | false=>rfl
  | true=>
    obtain ⟨i,_,use⟩:=List.any_eq_true.mp paid
    cases atI:rates[i]? with
    | none=>simp [atI] at use
    | some r=>
      have chosen:DiskCovering.N30.Lower.B17.MarkedEars.Three.MarkedThreeQuote.accepts (spelling w) r=true:=by simpa only [atI,Option.any_some] using use
      have mem:r∈Certificates.Three.Annuli.EarThreeAnnuli.rows:=List.mem_of_getElem? (by simpa [rates] using atI)
      have ok:=List.all_eq_true.mp tariffs r mem
      have mesh:=Rings.RingMesh.mesh M P hk hb q whole sync ear.le
      have eq:(Bare.MarkedBareBox.blank (spelling w)).word=w:=decode_spelling tag
      exact (DiskCovering.N30.Lower.B17.MarkedEars.Three.MarkedThreeQuote.physical M P hk hm hb whole S ear low q _ (eq.symm ▸ mesh) r ok chosen).elim

end
end DiskCovering.N30.Lower.B17.MarkedEars.Three.MarkedThreeFront
