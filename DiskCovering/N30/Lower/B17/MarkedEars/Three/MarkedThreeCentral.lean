module

public import DiskCovering.N30.Lower.B17.MarkedEars.Three.MarkedThreeTenTaxes

@[expose] public section
namespace DiskCovering.N30.Lower.B17.MarkedEars.Three.MarkedThreeCentral
open DiskCovering.Geometry.Basic (length)
open Caps.MarkedCapMarket Bare.MarkedBarePlan Unmarked.ZeroTaxAtlas Unmarked.ZeroTaxPhysical Unmarked.Model.ZeroBoxRows Rings.RingMesh Leaves.K9.LeafNineTariff
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.Outer.SeventeenProfile DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralBarrier

def accepts (ts : List Triangle) (v : List Nat) (b : Box) :=
  Unmarked.ZeroBoxLookup.inBox b (digits (k:=10) v) && Bare.MarkedBareBox.mounts ts v b

def correct (ts : List Triangle) (v : List Nat) : Bool:=
  let r:=Bare.MarkedBareBox.blank v
  decide (DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarChart.genuine (k:=10) r ∧ (DiskCovering.N30.Lower.B17.MarkedEars.MarkedFullGraph.shape 10 r ts).faces.length≤41)

def phase (ts : List Triangle) (v : List Nat) :=
  Unmarked.ZeroAngles.possible (DiskCovering.N30.Lower.B17.MarkedEars.MarkedFullGraph.shape 10 (Bare.MarkedBareBox.blank v) ts).edges

noncomputable section
open scoped Classical BigOperators
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root)) (hk:P.size=10)
variable (hm:M.diagram.m=30) (hb:M.diagram.B=17) (whole:originalBlock M.root=Q M.diagram)
local notation "D" => M.diagram

theorem phase_ok (u q s : Motion 10) (sites : ∀i,q.site i=u.site (s.site i))
    {fs : Cells} {inside : Fin 13→Fin M.diagram.m} (N : Network M P hk u fs inside)
    (v : List Nat) (mesh : Mesh M P hk hb q (Bare.MarkedBareBox.blank v).word)
    (ok:correct (fsAt fs s) v=true) : phase (fsAt fs s) v=true:=by
  let ds:=Caps.MarkedCapFrames.best fs s
  let r:=Bare.MarkedBareBox.blank v
  have core:=Caps.MarkedCapFrames.matched M P hk u N s ds
  have shell:=Caps.MarkedCapFrames.shallow M P hk u q s sites N ds (by decide)
  have tip:DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarChart.trueTip M P hk hb q r:=by simp [r,Bare.MarkedBareBox.blank,DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarChart.trueTip,MarkedEarRows.Price.tipFaces]
  obtain ⟨geom,size⟩:=of_decide_eq_true ok
  let C:=DiskCovering.N30.Lower.B17.MarkedEars.MarkedFullGraph.chart M P hk hb q r mesh geom tip _ (by decide) shell _ core size
  exact Unmarked.ZeroAngles.necessary D hb C (Leaves.K9.LeafNineArea.original_radius M)

include hm hb whole in
theorem survives (three:(deepSites M.diagram.center).card=3) (S:Classification.OriginalShape.Shape M P) (ear:ears D=1)
    {m : Fin 1976} {p : Whole.Ten.TenContours.Frame} {v : Code 10}
    (A:Whole.Ten.TenLowMount.Installation M P hk three hb whole m p v)
    (q : Motion 10) (w : Code 10) (H:Synchronized M P hk q whole w) (tag:w.ear=some (0,0))
    (boxes : List Box) (special : List DiskCovering.N30.Lower.B17.MarkedEars.MarkedEarRows.Price) :
    let fs:=Unmarked.ZeroTaxAtlas.ten m
    let s:=DiskCovering.N30.Lower.B17.MarkedEars.MarkedTips.relative (Whole.Ten.TenLowMount.motion p) q
    let ts:=fsAt fs s
    ((boxes.filter (Bare.MarkedBareBox.check ts)).any (accepts ts (spelling w))=false) ∧
      (special.any (Caps.MarkedCapFrames.offered ts fs w)=false) ∧ (correct ts (spelling w)=true→phase ts (spelling w)=true):=by
  let fs:=Unmarked.ZeroTaxAtlas.ten m
  let u:=Whole.Ten.TenLowMount.motion p
  let s:=DiskCovering.N30.Lower.B17.MarkedEars.MarkedTips.relative u q
  let ds:=Caps.MarkedCapFrames.best fs s
  let ts:=fsAt fs s
  let N:=Unmarked.ZeroTaxOriginal.ten_network M P whole hk three A
  have sites:=DiskCovering.N30.Lower.B17.MarkedEars.MarkedTips.relabel u q
  have mesh:=Rings.RingMesh.mesh M P hk hb q whole H ear.le
  have eq:(Bare.MarkedBareBox.blank (spelling w)).word=w:=decode_spelling tag
  have core:=Caps.MarkedCapFrames.matched M P hk u N s ds
  have shell:=Caps.MarkedCapFrames.shallow M P hk u q s sites N ds (by decide)
  refine ⟨?_,?_,fun ok=>phase_ok M P hk hb u q s sites N _ (eq.symm ▸ mesh) ok⟩
  · cases paid:(boxes.filter (Bare.MarkedBareBox.check ts)).any (accepts ts (spelling w)) with
    | false=>rfl
    | true=>
      obtain ⟨b,bm,hit⟩:=List.any_eq_true.mp paid
      exact (Bare.MarkedBareBox.original M P hk hm hb ear q _ (eq.symm ▸ mesh) _ shell _ core b
        (List.mem_filter.mp bm).2 (Bool.and_eq_true_iff.mp hit).2).elim
  · cases paid:special.any (Caps.MarkedCapFrames.offered ts fs w) with
    | false=>rfl
    | true=>
      obtain ⟨r,_,hit⟩:=List.any_eq_true.mp paid
      exact (Caps.MarkedCapFrames.physical M P hk hm hb whole (Or.inl rfl) S ear A.low u q s sites N
        (ten_atlas m) ds w mesh r hit).elim

end
end DiskCovering.N30.Lower.B17.MarkedEars.Three.MarkedThreeCentral
