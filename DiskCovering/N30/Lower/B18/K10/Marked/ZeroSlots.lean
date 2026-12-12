module

public import DiskCovering.N30.Lower.B18.K10.Marked.Zero
meta import DiskCovering.N30.Lower.B18.K10.Marked.Zero

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.Marked.B18Actual.TenMarkedZeroSlots
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter Stars.B18Actual.TenStarGeometry DiskCovering.N30.Lower.B18.K10.Marked.B18Actual.TenMarkedZero

def degree (C : Finset Tile) (i : Fin 10) := (C.filter fun t=>shell i∈t).card
def anchors (gain : Nat) (c : DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.Code) :=
  (DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center c).card==12 && (Finset.univ : Finset (Fin 10)).checkAll fun s=>
    degree (DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center c) s != 2 || paid (DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center c) {s} gain

set_option maxRecDepth 800000 in
set_option maxHeartbeats 0 in
private theorem capped (b : Fin 2) :
    (DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.choices 2 (3+b.val)).checkAll (anchors 5636)=true:=by
  revert b; native_decide

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem equal :
    (DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.choices 4 4).checkAll (anchors 5636)=true:=by native_decide

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem unequal :
    (DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.choices 3 5).checkAll (anchors 2374)=true:=by native_decide

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem az44 :
    (DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.choices 4 4).checkAll (fun t=>(Finset.univ : Finset (Fin 10)).checkAll
      (fun i=>decide (degree (DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center t) i=2 ∨ i=t.left ∨ i=t.right)))=true:=by native_decide

set_option maxRecDepth 300000 in
set_option maxHeartbeats 0 in
private theorem az35 :
    (DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.choices 3 5).checkAll (fun t=>(Finset.univ : Finset (Fin 10)).checkAll
      (fun i=>decide (degree (DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center t) i=2 ∨ i=t.left ∨ i=t.right)))=true:=by native_decide

noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (T : DiskCovering.N30.Lower.B18.K10.B18Actual.TenNecessary.Remaining M) (hb : M.diagram.B=18)
local notation "D" => M.diagram
local notation "W" => originalWord M T.P T.ten T.whole

include hb in
theorem selected (hm : M.diagram.m=30) (c : DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.Code) (src : DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center c=Caps.B18Actual.CapBalanced.originalCenter M T.P T.ten T.x T.y)
    (s : Fin 10) (empty : ((originalWord M T.P T.ten T.whole).width) s=0) (gain : Nat) (income : gain≤Degrees.B18Actual.TenDegreeScore.score W)
    (rule : (Finset.univ : Finset (Fin 10)).checkAll (fun i=>
      degree (DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center c) i != 2 || paid (DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center c) {i} gain)=true) :
    degree (DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center c) s≠2:=by
  intro deg
  have bound:=(Finset.checkAll_eq_true _ _).mp rule s (Finset.mem_univ _)
  have bill:paid (DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center c) {s} gain=true:=by simpa [deg] using bound
  exact physical M T hb hm _ src {s} (by simpa using empty) gain income bill

include hb in
theorem cap (hm : M.diagram.m=30) (one : ears D=1) (a : T.a=2) (b : T.b=3 ∨ T.b=4)
    (c : DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.Code) (on : c∈DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.choices T.a T.b)
    (src : DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center c=Caps.B18Actual.CapBalanced.originalCenter M T.P T.ten T.x T.y)
    (s : Fin 10) (empty : ((originalWord M T.P T.ten T.whole).width) s=0) : degree (DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center c) s≠2:=by
  obtain ⟨j,sz⟩ : ∃j:Fin 2,T.b=3+j.val:=b.elim (fun h=>⟨0,h⟩) (fun h=>⟨1,h⟩)
  rw [a,sz] at on
  have state:=(Finset.checkAll_eq_true _ _).mp (capped j) c on
  exact selected M T hb hm c src s empty _ (ear_gain M T one) (Bool.and_eq_true_iff.mp state).2

include hb in
theorem bare (hm : M.diagram.m=30) (one : ears D=1) (a : T.a=4) (b : T.b=4)
    (c : DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.Code) (on : c∈DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.choices T.a T.b)
    (src : DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center c=Caps.B18Actual.CapBalanced.originalCenter M T.P T.ten T.x T.y)
    (s : Fin 10) (empty : ((originalWord M T.P T.ten T.whole).width) s=0) : s=c.left ∨ s=c.right:=by
  rw [a,b] at on
  have state:=(Finset.checkAll_eq_true _ _).mp equal c on
  have notFour:=selected M T hb hm c src s empty _ (ear_gain M T one) (Bool.and_eq_true_iff.mp state).2
  exact ((of_decide_eq_true ((Finset.checkAll_eq_true _ _).mp
    ((Finset.checkAll_eq_true _ _).mp az44 c on) s (Finset.mem_univ _)))).resolve_left notFour

include hb in
theorem short_long (hm : M.diagram.m=30) (a : T.a=3) (b : T.b=5)
    (c : DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.Code) (on : c∈DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.choices T.a T.b)
    (src : DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center c=Caps.B18Actual.CapBalanced.originalCenter M T.P T.ten T.x T.y)
    (s : Fin 10) (empty : ((originalWord M T.P T.ten T.whole).width) s=0) (gain : 2374≤Degrees.B18Actual.TenDegreeScore.score W) : s=c.left ∨ s=c.right:=by
  rw [a,b] at on
  have state:=(Finset.checkAll_eq_true _ _).mp unequal c on
  have notFour:=selected M T hb hm c src s empty 2374 gain (Bool.and_eq_true_iff.mp state).2
  exact ((of_decide_eq_true ((Finset.checkAll_eq_true _ _).mp
    ((Finset.checkAll_eq_true _ _).mp az35 c on) s (Finset.mem_univ _)))).resolve_left notFour

end
end DiskCovering.N30.Lower.B18.K10.Marked.B18Actual.TenMarkedZeroSlots
