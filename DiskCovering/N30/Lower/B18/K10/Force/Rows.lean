module

public import DiskCovering.N30.Lower.B18.K10.Directed
public import DiskCovering.N30.Lower.B18.K10.Terminal.Gate

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.Force.B18Actual.TenForceRows
open DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter Stars.B18Actual.TenStarGeometry Terminal.B18Actual.TenTerminalGate

/-- A scalar fee in an oriented chart pulls back to the same original rod under either
orientation. A face identification uses all three of its original sites. -/
def move (m : Mount) (x : Nat) : Nat:=
  let n:=if x<18 then (Fin.ofNat 18 x-m.q.owner).val else Terminal.B18Actual.TenTerminalGate.encode m.q (DiskCovering.N30.Lower.B18.K10.B18Actual.TenFaceMap.decode Planar.Mesh.B18Actual.RawMesh.zero x)
  if m.back then Caps.B18Actual.CapMirror.vertex n else n

def weights (C : Finset Tile) (r : Fans.B18Actual.FanChart.Ring) (m : Mount) (fs : List (List Nat)) (w : List Nat) :=
  let target:=ring m C (Fans.B18Actual.FanChart.word r)
  let book:=Std.HashMap.ofList ((K9.Shell.B18Actual.NineSource.wireRows target).zip w)
  let ids:=(fs.map (fun f=>48+target.findIdx (fun t=>t.toFinset==(f.map (move m)).toFinset))).toArray
  let map:=fun x=>if x<48 then move m x else ids.getD (x-48) 88
  (K9.Shell.B18Actual.NineSource.wireRows fs).map (fun e=>book.getD (map e.1,map e.2) 0)

def «matches» (C : Finset Tile) (r : Fans.B18Actual.FanChart.Ring) (w : List Nat) (m : Mount) :=
  let fs:=Directed.B18Actual.TenDirectedRoles.rows C r
  DiskCovering.N30.Lower.B18.K10.B18Actual.TenDirected.test fs r (weights C r m fs w)

def blocked (C : Finset Tile) (r : Fans.B18Actual.FanChart.Ring) (book : List (List Nat)) :=
  r.ear.isNone && DiskCovering.N30.Lower.B18.K10.B18Actual.TenFaceMap.fits (Directed.B18Actual.TenDirectedRoles.frame r) (Directed.B18Actual.TenDirectedRoles.rows C r) (Stars.B18Actual.TenStarBudget.region C (Fans.B18Actual.FanChart.word r)) &&
    book.any fun w=>(mounts r).any («matches» C r w)

noncomputable section
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.N30.Lower.Classification B16.Individual.Classification DiskCovering.Geometry.CentralPatch.CentralRootBlock
variable {ρ : ℝ} (M : StrictModel ρ) (T : DiskCovering.N30.Lower.B18.K10.B18Actual.TenNecessary.Remaining M) (hb : M.diagram.B=18)
local notation "W" => originalWord M T.P T.ten T.whole
local notation "R" => Planar.B18Actual.MeasuredRing.measured W T.tag

include hb in
theorem original (hm : M.diagram.m=30) (C : Finset Tile) (src : C=Caps.B18Actual.CapBalanced.originalCenter M T.P T.ten T.x T.y)
    (book : List (List Nat)) : blocked C R book=false:=by
  apply Bool.eq_false_iff.mpr
  intro yes
  obtain ⟨first,plans⟩:=Bool.and_eq_true_iff.mp yes
  have fit:=(Bool.and_eq_true_iff.mp first).2
  obtain ⟨w,_,used⟩:=List.any_eq_true.mp plans
  obtain ⟨m,_,fee⟩:=List.any_eq_true.mp used
  let fs:=Directed.B18Actual.TenDirectedRoles.rows C R
  have actual:Stars.B18Actual.TenStarBudget.region C (Fans.B18Actual.FanChart.word R)=DiskCovering.N30.Lower.B18.K10.B18Actual.TenFaceMap.source M T.P T.ten T.whole T.x T.y:=by
    rw [←T.read,src]
    unfold Stars.B18Actual.TenStarBudget.region Caps.B18Actual.CapAnnulus.annulus DiskCovering.N30.Lower.B18.K10.B18Actual.TenFaceMap.source DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter.raw
    simp only [Caps.B18Actual.CapBalanced.originalCenter,Finset.union_assoc]
  rw [actual] at fit
  obtain ⟨A⟩:=DiskCovering.N30.Lower.B18.K10.B18Actual.TenFaceMap.physical M T.P T.ten T.whole hb T.x T.y hm T.pair T.edge (Directed.B18Actual.TenDirectedRoles.frame R) fs fit
  exact (Bool.eq_false_iff.mp (DiskCovering.N30.Lower.B18.K10.B18Actual.TenDirected.at_table A R (weights C R m fs w))) fee
end
end DiskCovering.N30.Lower.B18.K10.Force.B18Actual.TenForceRows
