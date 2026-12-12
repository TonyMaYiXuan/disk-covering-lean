module

public import DiskCovering.N29.Lower.B16.WideDistances
meta import DiskCovering.N29.Lower.B16.WideDistances

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Arcs
open DiskCovering.N29.Lower.Classification (PhysicalDiagram Rim arcStart arcTurnCap cycleNext positiveOwners)
open Residual.Bridge.Receiver.BridgeLeaf (steps rodCount turnLimit liftDiff lifted_short_of_rod lifted_step_bound trigMargin)
open scoped BigOperators
variable {m : ℕ} [NeZero m]

def allowed (g : Fin m→ℕ) (w : Bool) (i j : O) : Prop :=
  turnLimit w<(steps i j:ℚ)*arcTurnCap ∧ (steps i j:ℚ)*arcTurnCap<1-turnLimit w ∧
    ∃ x y,touches g x i ∧ touches g y j ∧ linked w x y
instance (g : Fin m→ℕ) (w : Bool) (i j : O) : Decidable (allowed g w i j) := by
  unfold allowed;infer_instance

def carry (a i : O) : ℚ := if (a+i).val<a.val then 1 else 0
theorem rotated : (∀ a i j : O,DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Window.wrap (a+i) (a+j)=DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Window.wrap i j+carry a j-carry a i) ∧
    (∀ a i j : O,steps (a+i) (a+j)=steps i j) ∧ (∀ i : O,steps i (i+1)=1) := by native_decide

noncomputable section
variable {n : ℕ} {d : Fin n→Point} {mark : Fin n→Rim} {r : ℝ} {D : PhysicalDiagram d mark r}
variable {hb : (positiveOwners d).card=16} {v o : Fin m→Fin n}

def origin (W : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o) : O := W.start+1
def slotAt (W : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o) (i : O) := slot hb (origin W+i)
def phase (W : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o) (i : O) := DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Window.turn D hb (origin W+i)+(carry (origin W) i:ℝ)

theorem physical_hand (W : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o) (i : O) :
    W.drawing.hand i=arcStart D.turns (slotAt W i) := by
  have eq : W.start+i+1=origin W+i := by unfold origin;abel
  have next : cycleNext (slot hb (W.start+i))=slot hb (W.start+i+1) := slot_next hb (W.start+i)
  change _=arcStart D.turns (slot hb (origin W+i))
  rw [W.anchor,D.arcs.closed_arcs.switch_next,next,eq]

theorem delta (W : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o) (i j : O) :
    liftDiff D.turns (slotAt W i) (slotAt W j)=phase W j-phase W i+(DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Window.wrap i j:ℝ) := by
  rw [slotAt,slotAt,DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Window.delta,rotated.1];unfold phase;push_cast;ring

theorem arity (W : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o) (i j : O) : steps (slotAt W i) (slotAt W j)=steps i j :=
  (cast_steps hb _ _).trans (rotated.2.1 _ _ _)

theorem forward (W : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o) (i : O) :
    phase W (i+1)-phase W i≤((arcTurnCap-DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Window.wrap i (i+1):ℚ):ℝ) := by
  have bound:=lifted_step_bound D.arcs (slotAt W i) (slotAt W (i+1))
  rw [arity,rotated.2.2,delta] at bound
  push_cast at bound ⊢
  linarith only [bound]

theorem backward (W : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o) (i j : O) :
    phase W j-phase W i≤(DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Window.wrap j i:ℝ) := by
  have old:=DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Window.nonnegative (D:=D) (hb:=hb) (origin W+j) (origin W+i)
  rw [rotated.1] at old
  unfold phase;push_cast at old;linarith only [old]

theorem chord (W : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o) (hr : 0≤r) (hu : r≤(Root.cap:ℝ)) (w : Bool)
    {i j : O} (edge : allowed W.g w i j) :
    phase W j-phase W i≤((turnLimit w-DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Window.wrap i j:ℚ):ℝ) := by
  obtain ⟨_,branch,x,y,h,k,link⟩:=edge
  have rail:=hand_rod W.drawing hr w h k link
  unfold dist at rail
  rw [physical_hand,physical_hand] at rail
  have br : (steps (slotAt W i) (slotAt W j):ℝ)*(arcTurnCap:ℝ)<1-(turnLimit w:ℝ) := by
    rw [arity];exact_mod_cast branch
  have short:=lifted_short_of_rod D hu (rodCount w) (turnLimit w)
    (by cases w <;> norm_num [turnLimit]) (by cases w <;> norm_num [turnLimit]) br rail (trigMargin w)
  rw [delta] at short
  push_cast;linarith only [short]
end
end DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Arcs
