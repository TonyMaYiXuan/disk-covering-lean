module

public import DiskCovering.N30.Lower.B18.K10.Stars.Boundary
public import DiskCovering.N30.Lower.B17.FullStars.FullStarNeighbor
public import DiskCovering.N30.Lower.B17.FullStars.FullStarCut

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.Stars.B18Actual.TenStarPorts
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open Classification.BoundaryFacePrices B16.StarFaceGeometry K9.Shell.Ears.NinePath.Ring DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarBudget
open B15.PositiveCells.ShellFan Classification.EighteenFan.OuterPairs
open Classification.ShortCaps Classification.ShortSeparator DiskCovering.Geometry.Rod.TwoLayerBoundaryCount Caps.Quad.B18Actual.QuadLedger DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter DiskCovering.N30.Lower.B18.K10.Stars.B18Actual.TenStarBudget
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier B17.FullStars B17.FullStars.FullStarRates
open scoped BigOperators Classical

abbrev Slot (w : Word) := (i : Fin 10)×Fin (w.width i)
def first (w : Word) (p : Slot w) : Fin 18:=Fin.ofNat 18 («prefix» w p.1.val+offset w p.1 p.2.val)
def cut (w : Word) (p : Slot w) :=w.skip p.1 p.2
def next (w : Word) (p : Slot w) := first w p+(if cut w p then 2 else 1)
def touched (e : Fin 18) (i : Fin 18) := i=e ∨ i=e+2
instance (e i : Fin 18) : Decidable (touched e i):=by unfold touched;infer_instance
def contact (w : Word) (p : Slot w) (e : Fin 18) : Option (Fin 18):=
  if touched e (first w p) then some (first w p) else if touched e (next w p) then some (next w p) else none
def edgeUse (w : Word) (p : Slot w) (j : Fin 18) : Nat:=
  (if j=first w p then 1 else 0)+(if cut w p=true ∧ j=first w p+1 then 1 else 0)
def endUse (w : Word) (p : Slot w) (e j : Fin 18) : Int:=
  if cut w p then (if j=first w p then 1 else 0)+(if j=next w p then 1 else 0)
  else if contact w p e=some j then -1 else 0
def regular (w : Word) (e : Fin 18) := decide (
    (∀p : Slot w,cut w p=true → first w p=e) ∧ (∀j,∑p : Slot w,edgeUse w p j=1) ∧
    (∀j,∑p : Slot w,endUse w p e j=0) ∧ (∑p : Slot w,if cut w p then 1 else 0:Nat)=1)

noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ)
local notation "D" => M.diagram
variable (T : DiskCovering.N30.Lower.B18.K10.B18Actual.TenNecessary.Remaining M) (hb : M.diagram.B=18)
local notation "W" => DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter.originalWord M T.P T.ten T.whole
local notation "I" => DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter.interpret M T.P T.ten hb T.x T.y
local notation "J" => DiskCovering.N30.Lower.B18.K10.B18Actual.TenNetwork.pinOrder M T.P hb

def actual : Slot W≃↥(layer D (Q D) 1):=
  (Equiv.sigmaCongr (finCongr T.ten.symm) (fun _=>Equiv.refl _)).trans (entries M T.P T.whole)

theorem shell_hit (p : Slot W) : I (shell p.1)∈(actual M T p).val.val:=by
  change T.P.vertex (shellIdx M T.P T.ten p.1)∈(atom M T.P T.whole (shellIdx M T.P T.ten p.1) p.2).val
  have ha := (atom_incidence M T.P T.whole (shellIdx M T.P T.ten p.1) p.2).1
  rw [ha]
  simp

theorem owner_next (i : Fin 18) : J (i+1)=N D (J i):=by
  have eq:=DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter.own_succ M T.P i.val
  rw [DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter.turn M T.P hb,DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter.turn M T.P hb] at eq
  have base:Fin.ofNat 18 i.val=i:=Fin.ext (Nat.mod_eq_of_lt i.isLt)
  have step:Fin.ofNat 18 (i.val+1)=i+1:=by apply Fin.ext;rfl
  simpa only [base,step] using eq

theorem start (p : Slot W) :
    Classification.EighteenFan.OuterPairs.left M T.P T.whole (shellIdx M T.P T.ten p.1) p.2=J (first W p):=by
  let s:=shellIdx M T.P T.ten p.1
  let span:=mixed_span M T.P T.whole T.ears_max
  have name : shellAt M T.P p.1.val=s:=by simpa [s] using (shell_at M T.P T.ten p.1.val).symm
  have step:=Planar.B18Actual.RunGeometry.serial_at_of_span M T.P T.whole span s p.2.val p.2.isLt.le
  change Classification.EighteenFan.OuterPairs.left M T.P T.whole s p.2=path D (Planar.B18Actual.RunGeometry.first M T.P s)
    (Planar.B18Actual.RunGeometry.offset M T.P T.whole s p.2.val) at step
  have base:=Planar.B18Actual.RunGeometry.base_at_of_span M T.P T.whole span p.1.val
  rw [name] at base
  rw [base,B15.PositiveCells.ShellFan.path_add] at step
  have eq:=DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter.turn M T.P hb («prefix» W p.1.val+offset W p.1 p.2.val)
  change _=J (first W p) at eq
  rw [←eq]
  unfold DiskCovering.N30.Lower.B18.K10.B18Actual.TenCollar.ownerAt
  rw [true_prefix M T.P T.ten T.whole span,true_offset M T.P T.ten T.whole span]
  exact step

theorem named (p : Slot W) :
    (cut W p=false → Classification.BoundaryFacePrices.face D (J (first W p))=(actual M T p).val) ∧
    (cut W p=true → Ear D (actual M T p).val (J (first W p))):=by
  let i:=shellIdx M T.P T.ten p.1
  have branch:=jump_shape M T.P T.whole T.ears_max i p.2
  dsimp only at branch
  rw [start M T hb p] at branch
  change (decide (jump M T.P T.whole i p.2=2)=false→_) ∧ (decide (jump M T.P T.whole i p.2=2)=true→_)
  rcases branch with ⟨one,_,paid⟩|⟨two,_,paid⟩
  · exact ⟨fun _=>paid,fun h=>by have k:=of_decide_eq_true h;omega⟩
  · exact ⟨fun h=>by simp [two] at h,fun _=>paid⟩
end
end DiskCovering.N30.Lower.B18.K10.Stars.B18Actual.TenStarPorts
