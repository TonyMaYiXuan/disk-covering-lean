module

public import DiskCovering.N30.Lower.B18.Caps.Fields.Two
public import DiskCovering.N30.Lower.B18.Caps.Fields.Three
public import DiskCovering.N30.Lower.B18.K10.Scalar.Domain

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.Marked.B18Actual.TenMarkedHats
open DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter Stars.B18Actual.TenStarGeometry Caps.B18Actual.CapModels

def same (a b : Cut) := a.steps==b.steps && a.ear==b.ear && a.offset==b.offset
def uses (wide : Bool) (w : Cut) :=
  ((if wide then Caps.B18Actual.CapCutWords.broad else Caps.B18Actual.CapCutWords.narrow) : List Cut).any fun z=>same z w
theorem belongs (p : Caps.Fields.B18Actual.CapField.Case) (w : Cut) (ok : uses p.wide w=true) : w∈Caps.Fields.B18Actual.CapField.inputs p:=by
  obtain ⟨z,h,e⟩:=List.any_eq_true.mp ok
  simp only [same,Bool.and_eq_true,beq_iff_eq] at e
  have eq:z=w:=by cases z;cases w;obtain ⟨⟨rfl,rfl⟩,rfl⟩:=e;rfl
  exact eq ▸ h

def found (p : Caps.Fields.B18Actual.CapField.Case) (C : Finset Tile) (W : Word) (s : Fin 10) (back : Bool) (t : Fin 10) (k : Nat) :=
  let w:=Caps.B18Actual.CapRead.reading W s back t k
  uses p.wide w &&
    DiskCovering.N30.Lower.B18.K10.B18Actual.TenFaceMap.fits (Caps.B18Actual.CapAnnulus.gauge s back w) (Caps.B18Actual.CapSharedExit.rows p.center w back) (Stars.B18Actual.TenStarBudget.region C W)

def «matches» (book : Array Caps.Fields.B18Actual.CapField.Certified) (C : Finset Tile) (w : Fans.B18Actual.FanChart.Ring) := match w.ear with
  | none=>false
  | some (j,k)=>(List.finRange 10).any fun s=>
    w.steps.getD s.val 0==0 && [false,true].any fun b=>book.toList.any fun row=>
      found row.pattern C (Fans.B18Actual.FanChart.word w) s b (Fin.ofNat 10 j) k

def blocked (a b : Nat) (C : Finset Tile) (w : Fans.B18Actual.FanChart.Ring) :=
  if a=2 ∧ b=3 then «matches» Caps.Fields.B18Actual.CapFieldThree.bank C w
  else if a=2 ∧ b=4 then «matches» Caps.Fields.B18Actual.CapFieldTwo.bank C w else false

noncomputable section
open scoped Classical
open DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier
variable {ρ : ℝ} (M : StrictModel ρ) (T : DiskCovering.N30.Lower.B18.K10.B18Actual.TenNecessary.Remaining M) (hb : M.diagram.B=18)
local notation "D" => M.diagram
local notation "W" => originalWord M T.P T.ten T.whole
local notation "R" => Planar.B18Actual.MeasuredRing.measured W T.tag

include hb in
theorem original (hm : M.diagram.m=30) (C : Finset Tile) (src : C=Caps.B18Actual.CapBalanced.originalCenter M T.P T.ten T.x T.y) :
    blocked T.a T.b C R=false:=by
  have raw:Stars.B18Actual.TenStarBudget.region C (Fans.B18Actual.FanChart.word R)=DiskCovering.N30.Lower.B18.K10.B18Actual.TenFaceMap.source M T.P T.ten T.whole T.x T.y:=by
    rw [←T.read,src]
    unfold Stars.B18Actual.TenStarBudget.region Caps.B18Actual.CapAnnulus.annulus DiskCovering.N30.Lower.B18.K10.B18Actual.TenFaceMap.source DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter.raw
    simp only [Caps.B18Actual.CapBalanced.originalCenter,Finset.union_assoc]
  have no (book : Array Caps.Fields.B18Actual.CapField.Certified):«matches» book C R=false:=by
    cases tag:T.tag with
    | none=>simp [«matches»,Planar.B18Actual.MeasuredRing.measured]
    | some pair=>
      obtain ⟨j,k⟩:=pair
      apply Bool.eq_false_iff.mpr
      intro used
      have used' : (List.finRange 10).any (fun s =>
          (R).steps.getD s.val 0 == 0 && [false, true].any fun b => book.toList.any fun row =>
            found row.pattern C (Fans.B18Actual.FanChart.word R) s b (Fin.ofNat 10 j) k) = true := by
        simpa only [«matches», Planar.B18Actual.MeasuredRing.measured, tag] using used
      obtain ⟨s,_,hs⟩:=List.any_eq_true.mp used'
      obtain ⟨_,hb'⟩:=Bool.and_eq_true_iff.mp hs
      obtain ⟨back,_,hp⟩:=List.any_eq_true.mp hb'
      obtain ⟨p,_,hit⟩:=List.any_eq_true.mp hp
      obtain ⟨inList,fit⟩:=Bool.and_eq_true_iff.mp hit
      rw [raw] at fit
      exact Caps.Fields.B18Actual.CapField.at_frame M T.P T.ten T.whole hb T.x T.y hm T.pair T.edge p.pool p.pattern p.complete _
        (belongs p.pattern _ inList) _ back fit
  unfold blocked
  split
  · exact no _
  · split
    · exact no _
    · rfl

end
end DiskCovering.N30.Lower.B18.K10.Marked.B18Actual.TenMarkedHats
