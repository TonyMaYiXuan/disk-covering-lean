module

public import DiskCovering.N30.Lower.B17.FullStars.FullStarZero
public import DiskCovering.N30.Lower.B17.FullStars.FullStarCut

@[expose] public section
namespace DiskCovering.N30.Lower.B17.FullStars.FullStarPort
open DiskCovering.Geometry.Basic (length)
open Whole.Eleven.ElevenGraph Whole.Eleven.ElevenCatalog Whole.Eleven.ElevenWord Whole.Eleven.ElevenNumbering
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.ShortCaps Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open Classification.EighteenFan.OuterPairs Classification.BoundaryFacePrices DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralRootBlock
open scoped Classical BigOperators

def start (w:Code) (z:Outer w):Fin 17:=location w z.1 z.2.val
def stop (w:Code) (z:Outer w):Fin 17:=location w z.1 (z.2.val+1)
def cut (w:Code) (z:Outer w):Bool:=decide (stop w z=start w z+2)
def ear (w:Code):Fin 17:=match w.ear with | none=>0 | some (j,t)=>location w j t.val
def touches (w:Code) (i:Fin 17):Bool:=decide (i=ear w ∨ i=ear w+2)
def keyOf (m:Fin 1038) (w:Code) (z:Outer w):DiskCovering.N30.Lower.B17.FullStars.FullStarPolygon.Key:=
  DiskCovering.N30.Lower.B17.FullStars.FullStarModel.key m w (DiskCovering.N30.Lower.B17.FullStars.FullStarOwners.shellId z.1)
def endCharge (w:Code) (z:Outer w) (i:Fin 17):ℤ:=
 if cut w z then (if i=start w z then 1 else 0)+(if i=stop w z then 1 else 0)
 else if touches w (start w z) then (if i=start w z then -1 else 0)
 else if touches w (stop w z) then (if i=stop w z then -1 else 0) else 0
def covered (w:Code) (z:Outer w) (i:Fin 17):ℕ:=
 (if i=start w z then 1 else 0)+(if cut w z ∧ i=start w z+1 then 1 else 0)
def regular (w:Code):Prop:=
 (∀z:Outer w,if cut w z then start w z=ear w else stop w z=start w z+1) ∧
 (∀i:Fin 17,∑z:Outer w,covered w z i=1) ∧
 (∀i:Fin 17,∑z:Outer w,endCharge w z i=0) ∧
 (∑z:Outer w,if cut w z then 1 else 0:ℕ)=1
instance (w:Code):Decidable (regular w):=by unfold regular;infer_instance

def paid (ordinary neighbor earPrice:DiskCovering.N30.Lower.B17.FullStars.FullStarPolygon.Key→ℚ) (m:Fin 1038) (w:Code) (z:Outer w):ℚ:=
  if cut w z then earPrice (keyOf m w z) else
    if touches w (start w z) || touches w (stop w z) then neighbor (keyOf m w z)
    else ordinary (keyOf m w z)

noncomputable section
variable {ρ:ℝ} (M:StrictModel ρ) (P:Data M.diagram.center (originalBlock M.root))
variable (hk:P.size=11) (hb:M.diagram.B=17) (p:Placement)
variable (whole:originalBlock M.root=Q M.diagram)
local notation "D" => M.diagram

def ownerIndex (i:Fin 17):Fin M.diagram.B:=(shift M P hk hb p i).cast hb.symm
def edgeIndex (i:Fin 17):Fin M.diagram.B:=ownerIndex M P hk hb p (if p.back then i+1 else i)

theorem originalStep (i:Fin 17):
    N D (edgeIndex M P hk hb p i)=ownerIndex M P hk hb p (if p.back then i else i+1):=by
  have shiftOne (a:Fin 17):N D (a.cast hb.symm)=(a+1).cast hb.symm:=by
    rw [show N D (a.cast hb.symm)=finRotate M.diagram.B (a.cast hb.symm) from DiskCovering.N30.Lower.Geometry.RadialBoundaryGeometry.next_eq_finRotate M.diagram.boundary _]
    apply Fin.ext;simp only [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val,Fin.val_cast,hb,Fin.val_add,Fin.val_one]
  cases bit:p.back <;> simp only [edgeIndex,ownerIndex,bit,Bool.false_eq_true,ite_false,ite_true,shiftOne,shift]
  all_goals apply congrArg (Fin.cast hb.symm);abel

def edgeEquiv:Fin 17≃Fin M.diagram.B:=
  Equiv.ofBijective (edgeIndex M P hk hb p) ((Fintype.bijective_iff_injective_and_card _).mpr ⟨by
    intro i j e
    have inj:Function.Injective (ownerIndex M P hk hb p):=fun _ _ h=>
      Whole.Eleven.ElevenWord.distinct_owners M P hk hb p (congrArg (O D) h)
    cases b:p.back
    · exact inj (by simpa [edgeIndex,b] using e)
    · have same:i+1=j+1:=inj (by simpa [edgeIndex,b] using e)
      exact add_right_cancel same,
    by simp only [Fintype.card_fin,hb]⟩)

variable {w:Code}
def actual (H:Synchronized M P hk p whole w):Outer w≃↑(layer D (Q D) 1):=
  (outerEquiv M P hk p whole H).trans (entries M P whole)

theorem endpoints (H:Synchronized M P hk p whole w) (few:ears D≤1) (z:Outer w):
    let port:=outerPort M P hk p whole H z.1 z.2
    left M P whole port.1 port.2=ownerIndex M P hk hb p (if p.back then stop w z else start w z) ∧
    right M P whole port.1 port.2=ownerIndex M P hk hb p (if p.back then start w z else stop w z):=by
  obtain ⟨j,t⟩:=z
  let s:=receiver hk p j;let wd:=widthAt w j;let a:=if p.back then wd-(t.val+1) else t.val
  have wide:=H.widths j
  have ta:=t.isLt
  have ah:a<B15.PositiveCells.ShellFan.width M P whole s:=by dsimp [a,wd,s];rw [←wide];split <;> omega
  let k0:Fin ((B15.PositiveCells.ShellFan.star M P whole s).length-2):=⟨a,by unfold B15.PositiveCells.ShellFan.width at ah;omega⟩
  let k1:Fin ((B15.PositiveCells.ShellFan.star M P whole s).length-2):=⟨a+1,by unfold B15.PositiveCells.ShellFan.width at ah;omega⟩
  have atSite (n:ℕ) (h:n≤wd) (v:Fin ((B15.PositiveCells.ShellFan.star M P whole s).length-2))
      (eq:nativeSlot p.back wd n=v.val):site M P whole s v=ownerIndex M P hk hb p (location w j n):=by
    have cast:=offset_owner M P hk hb p whole H few j h (eq.trans_lt v.isLt)
    apply Fin.ext
    have same:(⟨nativeSlot p.back wd n,eq.trans_lt v.isLt⟩:Fin _)=v:=Fin.ext eq
    rw [same] at cast
    exact by simpa only [ownerIndex,Fin.val_cast] using congrArg Fin.val cast.symm
  change site M P whole s k0=_ ∧ site M P whole s k1=_
  cases bit:p.back
  · exact ⟨atSite t.val ta.le k0 (by simp [k0,a,nativeSlot,bit]), atSite (t.val+1) ta k1
      (by simp [k1,a,nativeSlot,bit])⟩
  · exact ⟨atSite (t.val+1) ta k0 (by simp only [k0,a,nativeSlot,bit,ite_true]),atSite t.val ta.le k1
      (by simp only [k1,a,nativeSlot,bit,ite_true]; omega)⟩

include hb in
theorem shell_hit (H:Synchronized M P hk p whole w) (few:ears D≤1) (two:(DiskCovering.Geometry.CentralPatch.CentralBarrier.deepSites M.diagram.center).card=2)
    (z:Outer w):DeepGeometry.Flux.DeepFlux.coord M P hk two p (DiskCovering.N30.Lower.B17.FullStars.FullStarCoreLedger.lift (DiskCovering.N30.Lower.B17.FullStars.FullStarOwners.shellId z.1))∈
      (actual M P hk p whole H z).val.val:=by
  rw [DiskCovering.N30.Lower.B17.FullStars.FullStarOwners.shell]
  have eq:=outer_original M P hk hb p whole H few z.1 z.2.val z.2.isLt
  change P.vertex (receiver hk p z.1)∈(atom M P whole (outerPort M P hk p whole H z.1 ⟨z.2.val,z.2.isLt⟩).1
    (outerPort M P hk p whole H z.1 ⟨z.2.val,z.2.isLt⟩).2).val
  rw [eq];simp

end
end DiskCovering.N30.Lower.B17.FullStars.FullStarPort
