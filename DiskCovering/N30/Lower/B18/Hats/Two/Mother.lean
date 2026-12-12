module

public import DiskCovering.N30.Lower.B18.Hats.Two.Data
public import DiskCovering.N30.Lower.B18.Caps.SharedExit
meta import DiskCovering.N30.Lower.B18.Hats.Two.Data
meta import DiskCovering.N30.Lower.B18.Lenses.Disk
meta import DiskCovering.N30.Lower.B18.Caps.SharedExit

@[expose] public section
namespace DiskCovering.N30.Lower.B18.Hats.Two.B18Actual.TwoHatMother
open DiskCovering.Geometry.Basic (length)

open Caps.B18Actual.CapModels Caps.B18Actual.CapCutWords DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount

def route (w : Cut) (k : Nat) :=
  if k<4327 then decide (k<Caps.B18Actual.CapAll.indexed.val.size) && Caps.B18Actual.CapRodPrice.supports (Caps.B18Actual.CapAll.entry k) (faces center w)
  else match motifs[k-4327]? with
  | none=>false
  | some (m,t)=>Lenses.B18Actual.LensDisk.checked (faces center w) m t

def wordAt (i : Nat) := (broad[i]?).getD ⟨[],0,0⟩
def priceAt (i : Nat) := selections.getD i 5000

def check (i : Fin 1935) :=
  let w:=wordAt i.val
  route w (priceAt i.val) && K10.B18Actual.TenFaceMap.fits (frame w) (faces center w) (Caps.B18Actual.CapBalanced.assembled center (word w))

private theorem count : broad.length=1935:=by native_decide
private theorem all_words : ∀i : Fin 1935,check i=true:=by native_decide

theorem routed {w : Cut} (valid : w∈broad) : (∃k,route w k=true) ∧
    K10.B18Actual.TenFaceMap.fits (frame w) (faces center w) (Caps.B18Actual.CapBalanced.assembled center (word w))=true := by
  obtain ⟨idx,equal⟩:=List.mem_iff_get.mp valid
  have i : idx.val<1935:=count ▸ idx.isLt
  have ok:=Bool.and_eq_true_iff.mp (all_words ⟨idx.val,i⟩)
  have same : wordAt idx.val=w:=by simpa [wordAt,List.getElem?_eq_getElem idx.isLt] using equal
  exact ⟨⟨priceAt idx.val,same ▸ ok.1⟩,same ▸ ok.2⟩

noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
local notation "D" => M.diagram
variable (hk : P.size=10) (whole : originalBlock M.root=Q M.diagram) (hb : M.diagram.B=18) (x y : Fin M.diagram.m)

include hb in
theorem at_frame (hm : M.diagram.m=30) (pair : deepSites M.diagram.center={x,y}) (edge : VoronoiAdjacent M.diagram.center x y)
    (q : K10.B18Actual.TenFaceMap.Frame) (w : Cut) (valid : w∈broad) (back : Bool)
    (actual : K10.B18Actual.TenFaceMap.fits q (Caps.B18Actual.CapSharedExit.rows center w back) (K10.B18Actual.TenFaceMap.source M P hk whole x y)=true) :
    False := by
  obtain ⟨⟨k,pass⟩,_⟩:=routed valid
  by_cases priced : k<4327
  · have pay : decide (k<Caps.B18Actual.CapAll.indexed.val.size) && Caps.B18Actual.CapRodPrice.supports (Caps.B18Actual.CapAll.entry k) (faces center w)=true :=
      by simpa [route,priced] using pass
    obtain ⟨fee,physical⟩:=Bool.and_eq_true_iff.mp pay
    exact Caps.B18Actual.CapSharedExit.indexed M P hk whole hb x y hm pair edge q center w back k (of_decide_eq_true fee) physical actual
  · obtain ⟨T⟩:=K10.B18Actual.TenFaceMap.physical M P hk whole hb x y hm pair edge q _ actual
    cases e : motifs[k-4327]? with
    | none=>simp [route,priced,e] at pass
    | some v=>
      obtain ⟨m,t⟩:=v
      have accepted : Lenses.B18Actual.LensDisk.checked (faces center w) m t=true:=by simpa [route,priced,e] using pass
      cases back
      · exact Lenses.B18Actual.LensDisk.original T m t accepted
      · exact Lenses.B18Actual.LensDisk.reflected T m t accepted

include hb in
/-- The two signed single hats on consecutive spokes of the three-edge deep
fan, with the original zero at its central shell corner. All 1,935 admissible
boundary arrangements are covered for this actual mother. -/
theorem excluded (hm : M.diagram.m=30) (pair : deepSites M.diagram.center={x,y}) (edge : VoronoiAdjacent M.diagram.center x y)
    (w : Cut) (valid : w∈broad) (inside : Caps.B18Actual.CapBalanced.originalCenter M P hk x y=Caps.B18Actual.CapBalanced.core center)
    (outside : K10.B18Actual.TenOuter.originalWord M P hk whole=word w) : False := by
  apply at_frame M P hk whole hb x y hm pair edge (frame w) w valid false
  unfold K10.B18Actual.TenFaceMap.source K10.B18Actual.TenOuter.raw
  change K10.B18Actual.TenFaceMap.fits _ _ ((Caps.B18Actual.CapBalanced.originalCenter M P hk x y ∪ _) ∪ _)=true
  rw [inside,outside]
  exact (routed valid).2

end
end DiskCovering.N30.Lower.B18.Hats.Two.B18Actual.TwoHatMother
