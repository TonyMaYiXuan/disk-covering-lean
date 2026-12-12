module

public import DiskCovering.N30.Lower.B18.Caps.Strata
public import DiskCovering.N30.Lower.B18.Caps.SharedExit

@[expose] public section
namespace DiskCovering.N30.Lower.B18.Caps.B18Actual.CapStrata

open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile DiskCovering.N30.Lower.B18.Caps.B18Actual.CapModels DiskCovering.N30.Lower.B18.Caps.B18Actual.CapCutWords

noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
local notation "D" => M.diagram
variable (hk : P.size=10) (whole : originalBlock M.root=Q M.diagram) (hb : M.diagram.B=18) (x y : Fin M.diagram.m)

include hb in
/-- Every member of the stratum uses its own original forty faces, including
the marked genuine ear. The indices name only the central mother and the
numbers of triple receivers, ear width, and ear offset. -/
theorem excluded (hm : M.diagram.m=30) (pair : deepSites M.diagram.center={x,y}) (edge : VoronoiAdjacent M.diagram.center x y)
    (i : Fin bank.val.size) (w : Cut) (inside : w∈words (bank.val.get i).wide)
    (tags : w.steps.count 3=(bank.val.get i).triple ∧ step w w.ear=(bank.val.get i).earWidth ∧
      w.offset=(bank.val.get i).offset)
    (center : DiskCovering.N30.Lower.B18.Caps.B18Actual.CapBalanced.originalCenter M P hk x y=DiskCovering.N30.Lower.B18.Caps.B18Actual.CapBalanced.core (bank.val.get i).center)
    (outside : K10.B18Actual.TenOuter.originalWord M P hk whole=word w) : False := by
  let f:=bank.val.get i
  obtain ⟨k,ok⟩:=all_original (bank.property i) w inside tags
  obtain ⟨range,others⟩:=Bool.and_eq_true_iff.mp ok
  obtain ⟨links,mount⟩:=Bool.and_eq_true_iff.mp others
  apply DiskCovering.N30.Lower.B18.Caps.B18Actual.CapSharedExit.indexed M P hk whole hb x y hm pair edge (frame w) f.center w false k (of_decide_eq_true range) links
  unfold K10.B18Actual.TenFaceMap.source K10.B18Actual.TenOuter.raw
  change K10.B18Actual.TenFaceMap.fits _ _ ((DiskCovering.N30.Lower.B18.Caps.B18Actual.CapBalanced.originalCenter M P hk x y ∪ _) ∪ _)=true
  rw [center,outside]
  exact mount

include hb in
/-- Reflection reverses the cyclic pin between adjacent original owners. It
reuses every canonical price and all one- or two-leg bounds. -/
theorem at_frame (hm : M.diagram.m=30) (pair : deepSites M.diagram.center={x,y}) (edge : VoronoiAdjacent M.diagram.center x y)
    (i : Fin bank.val.size) (w : Cut) (inside : w∈words (bank.val.get i).wide)
    (tags : w.steps.count 3=(bank.val.get i).triple ∧ step w w.ear=(bank.val.get i).earWidth ∧
      w.offset=(bank.val.get i).offset) (q : K10.B18Actual.TenFaceMap.Frame) (back : Bool)
    (actual : K10.B18Actual.TenFaceMap.fits q (DiskCovering.N30.Lower.B18.Caps.B18Actual.CapSharedExit.rows (bank.val.get i).center w back)
      (K10.B18Actual.TenFaceMap.source M P hk whole x y)=true) : False := by
  obtain ⟨k,ok⟩:=all_original (bank.property i) w inside tags
  obtain ⟨range,others⟩:=Bool.and_eq_true_iff.mp ok
  exact DiskCovering.N30.Lower.B18.Caps.B18Actual.CapSharedExit.indexed M P hk whole hb x y hm pair edge q _ w back k (of_decide_eq_true range)
    (Bool.and_eq_true_iff.mp others).1 actual

end
end DiskCovering.N30.Lower.B18.Caps.B18Actual.CapStrata
