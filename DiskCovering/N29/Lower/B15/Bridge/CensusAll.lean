module

public import DiskCovering.N29.Lower.B15.Bridge.CensusFirst
meta import DiskCovering.N29.Lower.B15.Bridge.CensusFirst

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeTrace.RunBook.Census
open DiskCovering.N29.Lower.Classification (PhysicalDiagram Rim ShellPatch positiveOwners)
open Geometry.Basic (length)
open Geometry.Circle (mirror)
open Residual.Receiver.BridgeLeaf.Twelve.EnergyRow (orient)
open scoped Classical BigOperators
noncomputable section

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem families : ∀ h : Fin 3,family h=true := by native_decide

variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {hb : (positiveOwners d).card=15}
variable {P : ShellPatch (positiveOwners d) Q D.labels.1} {hk : P.size=10}

theorem select {x : Fin n} {g : Run→ℕ} (R : Ring D x g)
    (sum : (∑ j,g j)=15) (leaf : g 1=2) (cap : ∀ j,g j≤2)
    (many : 9≤(Finset.univ.image (switchSlot g)).card) (hc : covers n d r) (hu : r≤(Root.cap:ℝ)) :
    ∃ i : Id,sourceFor g (back g)=originalWord i ∧ «matches» g (back g)=true ∧
      (price i=(-1) ∨ 0≤price i ∧ price i<208) := by
  obtain ⟨mirror,route⟩ := checked_word families g sum leaf cap many
  obtain ⟨u,sound⟩ := feasible R (back g) mirror hc hu
  unfold destination at route
  dsimp only at route
  split at route
  next => exact (reject_sound _ _ route u sound).elim
  next =>
    split at route
    next =>
      obtain ⟨id,cls⟩ := Bool.and_eq_true_iff.mp route
      exact ⟨_,funext (of_decide_eq_true id),mirror,of_decide_eq_true cls⟩
    next => cases route

def Sourced (Z : DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeExterior.Carriers D Q hb P hk) := ∃ (T : Frame) (Y : Realization D hb (rows T))
    (L : LocalReplay T) (b : Bool),Physical Z T Y ∧ Reading T L b ∧
    ∃ (R : Ring D Z.x (word T L)) (i : Id) (f : Bool) (U : ChargePlacement (sourceFor (word T L) f) r),
      (∀ j,R.label j=Y.l (labels T (word T L) b j)) ∧
      R.hand=(fun j => DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeExterior.handover D hb (owner T (word T L) j)) ∧
      sourceFor (word T L) f=originalWord i ∧ (price i=(-1) ∨ 0≤price i ∧ price i<208) ∧
      U.anchor=(fun j => Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient f (R.hand (oldHand (word T L) f j))) ∧
      U.center=(fun j => Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient f (d (R.label (oldSite (word T L) f j))))

theorem original (Z : DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeExterior.Carriers D Q hb P hk) (route : Routed Z)
    (hc : covers n d r) (hu : r≤(Root.cap:ℝ)) : Sourced Z := by
  obtain ⟨T,Y,L,b,p,_,_,reading,cap,many,_,fs⟩ := route.replay
  let g := word T L
  obtain ⟨R,lab,hand⟩ := raw p g b fs hc
  obtain ⟨i,hit,mirror,cls⟩ := select R reading.length reading.leaf cap many hc hu
  obtain ⟨U,anchors,points⟩ := source_geometry R (back g) mirror
  exact ⟨T,Y,L,b,p,reading,R,i,back g,U,fun j => DFunLike.congr_fun lab j,hand,hit,cls,anchors,points⟩

end
end DiskCovering.N29.Lower.B15.Bridge.Classification.FifteenBridgeTrace.RunBook.Census
