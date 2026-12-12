module

public import DiskCovering.N29.Lower.B15.K10.PlainFirst
meta import DiskCovering.N29.Lower.B15.K10.PlainFirst

@[expose] public section

namespace DiskCovering.N29.Lower.B15.K10.Classification.OwnerAnnulus.Fifteen.Ten.Plain
open DiskCovering.N29.Lower.Classification (PhysicalDiagram Rim positiveOwners switchPoint)
open DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Ten (Id S gAt price)
open DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen (Frame O ownerAt slot)
open DiskCovering.N29.Lower.Classification.OwnerAnnulus (Full)
open Geometry.Rod (orient)
open scoped Classical
noncomputable section
def remaining := (List.finRange 60).all fun i => if i=0 ∨ price i<0 then true else checked i
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rows : remaining=true := by native_decide

theorem paid (id : Id) (pos : 0≤price id) : checked id=true := by
  by_cases h : id=0
  · simpa only [h] using first
  · have y := List.all_eq_true.mp rows id (List.mem_finRange id)
    simpa only [h,not_lt.mpr pos,or_self,ite_false] using y

variable {n m : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {v o : Fin m→Fin n}

/-- The actual shell, owners and handovers of a ten-shell full annulus live on
one of the twenty original residual addresses. The witnesses retain the exact
owner rotation and the same physical reflection on all points. -/
def Residual {hb : (positiveOwners d).card=15} (_A : Full D Q v o) (_T : Frame m) :=
  m=10 → ∃ (g : S→ℕ) (idx : Id) (f : Bool) (a : S) (B : DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Paths.Drawn g r) (U : Placement (gAt idx) r)
    (s : O) (c : S→Fin m),
    price idx=(-1) ∧ (∀ j,g j=raw idx f a j) ∧
    Function.Bijective c ∧ (∀ j,B.inner j=d (v (c j))) ∧
    (∀ i,B.outer i=d (ownerAt D hb (s+i))) ∧ (∀ i,B.hand i=switchPoint D.turns (slot hb (s+i))) ∧
    U.center=(fun j => Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient f (coord B (oldSite idx f a j))) ∧
    U.anchor=(fun i => Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient f (B.hand (oldHand (offset idx f a) f i)))

theorem original {A : Full D Q v o} {T : Frame m} {hb : (positiveOwners d).card=15}
    (H : DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Paths.Actual (hb:=hb) A T) (hr : 0≤r) (hu : r≤(Root.cap:ℝ)) : Residual (hb:=hb) A T := by
  intro size;subst m
  obtain ⟨_,P,B,shell,owner,hand,src⟩ := H
  obtain ⟨idx,f,a,cls,same⟩ := src rfl
  have g : ∀ j,DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Paths.runs P j=raw idx f a j := same
  obtain ⟨U,pv,pa⟩ := placement B idx f a g
  rcases cls with rest|pos
  · have bij : Function.Bijective (DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Paths.site P) := by
      have eq := funext (DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Paths.spin_eq P)
      rw [eq];exact Equiv.bijective _
    exact ⟨DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Paths.runs P,idx,f,a,B,U,P.start,DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Paths.site P,rest,g,bij,shell,owner,hand,pv,pa⟩
  · exact (exclude U idx rfl (paid idx pos) hr hu).elim
end
end DiskCovering.N29.Lower.B15.K10.Classification.OwnerAnnulus.Fifteen.Ten.Plain
