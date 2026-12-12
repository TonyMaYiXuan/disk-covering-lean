module

public import DiskCovering.N30.Lower.B18.K10.Terminal.Read
public import DiskCovering.N30.Lower.B18.Caps.Mirror
public import DiskCovering.N30.Lower.B18.K10.Scalar.Domain

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.Terminal.B18Actual.TenTerminalGate
open Root (radius_lt_upperRadius)
open DiskCovering.Geometry.Rod (orient)
open DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter Stars.B18Actual.TenStarGeometry Caps.B18Actual.CapRodPrice
open scoped Classical

structure Mount where
  q : DiskCovering.N30.Lower.B18.K10.B18Actual.TenFaceMap.Frame
  back : Bool
  deriving Inhabited

def encode (q : DiskCovering.N30.Lower.B18.K10.B18Actual.TenFaceMap.Frame) : Site→Nat
  | .inl i=>18+(i-q.owner).val
  | .inr (.inl s)=>36+(s-q.rim).val
  | .inr (.inr v)=>if q.swapDeep=v then 46 else 47
def codes (m : Mount) (t : Tile) := (t.image (fun v=>let n:=encode m.q v;if m.back then Caps.B18Actual.CapMirror.vertex n else n)).sort (·≤·)
def core (m : Mount) (C : Finset Tile) := (C.image (codes m)).sort (·≤·)
def ring (m : Mount) (C : Finset Tile) (W : Word) :=
  let S:=Stars.B18Actual.TenStarBudget.region C W
  let outer:=((S.filter (fun t=>rank t<2)).image (codes m)).sort (·≤·)
  let rim:=((S.filter (fun t=>rank t=2)).image (codes m)).sort (·≤·)
  let cut:=outer.contains [18,19,20]
  let edge:=fun j=>if cut && j==0 then [18,19,20] else if cut && j==1 then
      (outer.find? (fun f=>decide (18∈f ∧ 20∈f ∧ 19∉f))).getD []
    else (outer.find? (fun f=>decide (18+j∈f ∧ 18+((j+1)%18)∈f))).getD []
  let line:=fun i=>(rim.find? (fun f=>decide (36+i∈f ∧ 36+((i+1)%10)∈f))).getD []
  (List.range 18).map edge ++ (List.range 10).map line ++ core m C

def mounts (r : Fans.B18Actual.FanChart.Ring) :=
  (List.finRange 10).flatMap fun s=>[false,true].flatMap fun b=>[false,true].map fun swap=>
    let own:=if r.ear.isSome then Fans.B18Actual.FanChart.origin r+(if b then 2 else 0)
      else «prefix» (Fans.B18Actual.FanChart.word r) (s.val+(if b then 1 else 0))
    (⟨⟨Fin.ofNat 18 own,s,swap⟩,b⟩:Mount)
def starts (r : Fans.B18Actual.FanChart.Ring) (C : Finset Tile) :=
  let equal:=(C.filter (fun t=>Sum.inr (Sum.inr false)∈t)).card==(C.filter (fun t=>Sum.inr (Sum.inr true)∈t)).card
  let ms:=(mounts r).filter (fun m=> !m.q.swapDeep || equal)
  let best:=(ms.map (core · C)).mergeSort (·≤·)
  ms.filter fun m=>core m C==best.getD 0 []
def fastOn (ws : Finset (Nat×Nat)) (p : Packet) :=
  decide (p.common=[]) && p.rods.all (fun e=>e.count==1 &&
    decide ((e.a.val,e.b.val)∈ws ∨ (e.b.val,e.a.val)∈ws))
def fast (fs : List (List Nat)) := fastOn (K9.Shell.B18Actual.NineSource.wireRows fs).toFinset
def run (pool : DiskCovering.N30.Lower.B18.K10.Terminal.B18Actual.TenTerminalRead.Block) (C : Finset Tile) (r : Fans.B18Actual.FanChart.Ring) (m : Mount) :=
  let fs:=ring m C (Fans.B18Actual.FanChart.word r)
  let ws:=(K9.Shell.B18Actual.NineSource.wireRows fs).toFinset
  DiskCovering.N30.Lower.B18.K10.B18Actual.TenFaceMap.fits m.q (if m.back then Caps.B18Actual.CapMirror.faces fs else fs) (Stars.B18Actual.TenStarBudget.region C (Fans.B18Actual.FanChart.word r)) &&
    pool.val.any (fastOn ws)
def blocked (pool : DiskCovering.N30.Lower.B18.K10.Terminal.B18Actual.TenTerminalRead.Block) (c : DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.Code) (r : Fans.B18Actual.FanChart.Ring) :=
  (starts r (DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center c)).any (run pool (DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center c) r)

theorem supported (fs : List (List Nat)) (p : Packet) (ok : fast fs p=true) : supports p fs=true:=by
  obtain ⟨common,yes⟩:=Bool.and_eq_true_iff.mp ok
  have plain:p.common=[]:=of_decide_eq_true common
  apply List.all_eq_true.mpr
  intro leg member
  obtain ⟨n,w⟩:=Bool.and_eq_true_iff.mp (List.all_eq_true.mp yes leg member)
  have bond:link fs leg.a.val leg.b.val:=by simpa only [link,List.mem_toFinset] using of_decide_eq_true w
  apply Bool.or_eq_true_iff.mpr
  exact Or.inl (Bool.and_eq_true_iff.mpr ⟨n,decide_eq_true (by
    simp only [image,plain,or_true,ite_true]
    exact (neighbor_iff _ _ _).mpr bond)⟩)

noncomputable section
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier
variable {ρ : ℝ} (M : StrictModel ρ)
local notation "D" => M.diagram
variable (T : DiskCovering.N30.Lower.B18.K10.B18Actual.TenNecessary.Remaining M) (hb : M.diagram.B=18)
local notation "W" => originalWord M T.P T.ten T.whole
local notation "R" => Planar.B18Actual.MeasuredRing.measured W T.tag

include hb in
theorem original (hm : M.diagram.m=30) (c : DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.Code)
    (src : DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center c=Caps.B18Actual.CapBalanced.originalCenter M T.P T.ten T.x T.y) (pool : DiskCovering.N30.Lower.B18.K10.Terminal.B18Actual.TenTerminalRead.Block) :
    blocked pool c R=false:=by
  apply Bool.eq_false_iff.mpr
  intro yes
  obtain ⟨m,_,hit⟩:=List.any_eq_true.mp yes
  obtain ⟨matchRow,hit⟩:=Bool.and_eq_true_iff.mp hit
  obtain ⟨p,on,used⟩:=List.any_eq_true.mp hit
  let C:=DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center c
  let fs:=ring m C (Fans.B18Actual.FanChart.word R)
  have all:Stars.B18Actual.TenStarBudget.region C (Fans.B18Actual.FanChart.word R)=DiskCovering.N30.Lower.B18.K10.B18Actual.TenFaceMap.source M T.P T.ten T.whole T.x T.y:=by
    rw [←T.read]
    unfold Stars.B18Actual.TenStarBudget.region Caps.B18Actual.CapAnnulus.annulus DiskCovering.N30.Lower.B18.K10.B18Actual.TenFaceMap.source DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter.raw
    simp only [C,src,Caps.B18Actual.CapBalanced.originalCenter,Finset.union_assoc]
  change DiskCovering.N30.Lower.B18.K10.B18Actual.TenFaceMap.fits _ (if m.back then Caps.B18Actual.CapMirror.faces fs else fs) (Stars.B18Actual.TenStarBudget.region C (Fans.B18Actual.FanChart.word R))=true at matchRow
  rw [all] at matchRow
  have ok:=List.all_eq_true.mp pool.property p on
  have paths:=supported fs p used
  cases orient:m.back
  · simp only [orient,Bool.false_eq_true,ite_false] at matchRow
    obtain ⟨A⟩:=DiskCovering.N30.Lower.B18.K10.B18Actual.TenFaceMap.physical M T.P T.ten T.whole hb T.x T.y hm T.pair T.edge m.q fs matchRow
    exact Caps.B18Actual.CapRodPrice.excludes A p ok paths
  · simp only [orient,ite_true] at matchRow
    obtain ⟨A⟩:=DiskCovering.N30.Lower.B18.K10.B18Actual.TenFaceMap.physical M T.P T.ten T.whole hb T.x T.y hm T.pair T.edge m.q (Caps.B18Actual.CapMirror.faces fs) matchRow
    exact Caps.B18Actual.CapRodPrice.excludes_measurements (Caps.B18Actual.CapMirror.measurements A) M.diagram.radius_nonneg (M.diagram.rho_lt.trans radius_lt_upperRadius).le p ok paths
end
end DiskCovering.N30.Lower.B18.K10.Terminal.B18Actual.TenTerminalGate
