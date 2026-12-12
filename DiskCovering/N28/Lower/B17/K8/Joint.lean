module

public import DiskCovering.N28.Lower.B17.K8.JointData
public import DiskCovering.N28.Lower.B18.K8.OuterCost
public import DiskCovering.N28.Lower.B17.K8.ShellBound
meta import DiskCovering.N28.Lower.B17.K8.JointData
meta import DiskCovering.N28.Lower.B18.K8.OuterCost
meta import DiskCovering.N28.Lower.B17.K8.ShellBound

@[expose] public section

namespace DiskCovering.N28.Lower.B17.K8.EightJoint
open Root (upperRadius)
open Geometry.Basic (cross length)
open B18.EightShell B18.K8.EightShell.Price
open Geometry.UnitDiskVoronoi DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open Classification.ActualCentral B16.Classification.ActualCentral Geometry.Rod.TwoLayerBoundaryCount Minimality.ThreeFan
open scoped Classical BigOperators

def hData:=B16.OwnerCaps.Radial.Grid.read Data.height
def vData:=B16.OwnerCaps.Radial.Grid.read Data.via
def mData:=B16.OwnerCaps.Radial.Grid.read Data.minima
attribute [irreducible] hData vData mData
def H (i : Cell):=B16.OwnerCaps.Radial.Grid.num hData i.val
def V (i : Cell):=B16.OwnerCaps.Radial.Grid.num vData i.val
def m₁:=B16.OwnerCaps.Radial.Grid.num mData 0
def m₂:=B16.OwnerCaps.Radial.Grid.num mData 1
def m₃:=B16.OwnerCaps.Radial.Grid.num mData 2
def E:=edgeAt 20
def K (i : Cell) (t : Box):=2*((20/11)*H i+21*hi t)/sn t
def shellTest (i : Cell) (t : Box) : Prop:=
  (w i)^2*(1-cs t)>2 ∨ (20/11)*H i+21*hi t≤0 ∨
    (1+K i t*cs t≤(w i)^2 ∧ K i t≤1+(w i)^2*cs t ∧
      ((w i)^2-1+K i t)^2>2*(w i)^2*K i t*(1+cs t))
instance (i : Cell) (t : Box) : Decidable (shellTest i t) :=by unfold shellTest; infer_instance

private theorem byShell (a : Fin 64) : ∀ (b : Fin 8) (t : Box),shellTest (join a b) t :=by
  revert a; native_decide
private theorem byEdge (a : Fin 64) : ∀ (b : Fin 8) (j : Cell),let i:=join a b
    V i≤H j+E i j ∧ m₃≤V i+E i j+V j :=by
  revert a; native_decide
private theorem parts (i : Cell):join ⟨i.val/8,by omega⟩ ⟨i.val%8,by omega⟩=i:=Fin.ext (by dsimp [join]; omega)
theorem shell (i : Cell) (t : Box):shellTest i t:=by
  simpa only [parts] using byShell ⟨i.val/8,by omega⟩ ⟨i.val%8,by omega⟩ t
theorem edges (i j : Cell) : V i≤H j+E i j ∧ m₃≤V i+E i j+V j :=by
  simpa only [parts] using byEdge ⟨i.val/8,by omega⟩ ⟨i.val%8,by omega⟩ j
theorem ends : ∀ i : Cell,m₁≤H i+V i ∧ m₂≤2*V i :=by native_decide

def floorBudget (a : Nat):ℚ:=2*(3141592/10^6)*(431/10)+a*m₁+(7-2*(a:ℚ))*m₂+
    (1+(a:ℚ))*m₃-(251/5)*B16.OwnerCaps.Radial.Grid.upperA
theorem forbid_three : 0<floorBudget 3+(21/10)*(67/250) :=by native_decide
theorem forbid_four : ∀ a : Fin 4,0<floorBudget a.val+(21/10)*(11960/10000) :=by native_decide

noncomputable section

variable {d : Fin 28 → Point} {σ : ℝ} {C : BoundaryCycle d} (A : Frame d σ C)

theorem actual_tax (h8 : A.rim.size=8) (hu : σ<upperRadius) (hn : NormalizedCover d upperRadius)
    (j : Fin A.rim.size) (i : Cell) (rho : (r i:ℝ)*upperRadius≤length (d (C.owner (A.supportOwner j)))) :
    (H i:ℝ)≤(11/20)*(cross (shellPoint A j) (shellPoint A (finRotate _ j))/(2*upperRadius^2)-21*angle A j) :=by
  have all (x y):DiskCovering.N28.Lower.B17.K8.EightShellBound.test 21 (20/11*H x) x y :=shell x y
  have tax:=DiskCovering.N28.Lower.B17.K8.EightShellBound.actual A 21 (fun x=>20/11*H x) (by norm_num) all h8 hu hn j i rho
  push_cast at tax
  linarith only [tax]

end
end DiskCovering.N28.Lower.B17.K8.EightJoint
