module

public import DiskCovering.N29.Lower.B15.Four.PortRim

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Port.Align
open DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen (Frame read)
open DiskCovering.N29.Lower.Classification (CappedMinimum PhysicalDiagram Rim positiveOwners)
open DiskCovering.N29.Lower.Classification.OwnerAnnulus (Full Index)
open K10.Classification.OwnerAnnulus.Fifteen.Ten (Placement inside raw)
open DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Ten (Id S gAt price)
open Residual.Receiver.BridgeLeaf.Twelve.EnergyRow (orient)
open scoped BigOperators Classical
noncomputable section
variable {n m : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {v o : Fin m→Fin n}

def Addressed (D : PhysicalDiagram d mark r) (Q : Finset (Fin n)) (v : Fin m→Fin n) : Prop:=
  ∀ size : m=10,∃ (idx : Id) (U : Placement (gAt idx) r) (_C : Drawing D Q U),
    price idx=(-1) ∧ ∀ (Z : Census.Tour.Named D Q (fun i:S=>v (finCongr size.symm i))) (π : Census.Index.Pose),
    Census.Index.lookup Z.plan.faces=some (6131,π) →
      raw 0 (U.center∘inside)≤(den.get 0:ℝ)*r^2 ∧
      (∀ k,checked k=true → raw k (U.center∘inside)≤(den.get k:ℝ)*r^2) ∧
      idx≠31 ∧ ∀ k w,DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Annulus.checked k w=true → idx≠DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Annulus.addresses.get k

theorem original {hb : (positiveOwners d).card=15} {A : Full D Q v o} {T : Frame m}
    (H : DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Paths.Actual (hb:=hb) A T)
    (L : B18.K9.Classification.Eighteen.Chord.NineLabels (DiskCovering.N29.Lower.Classification.Eighteen.shell Q (positiveOwners d) D.labels.1) (positiveOwners d) D.labels.1 v o)
    (q14 : Q.card=14) (M : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ))
    (outer : DiskCovering.N29.Lower.B15.Classification.FifteenBridgeArea.whole D≤(DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Annulus.fullCap:ℝ)*r^2) : Addressed D Q v:=by
  intro size;subst m
  obtain ⟨idx,U,C,t,b,discount,ann⟩:=traced H L q14 M.covering.1 cap
  refine ⟨idx,U,C,discount,?_⟩
  intro Z pose lookup
  obtain ⟨B,a,src⟩:=read Z lookup
  obtain ⟨central,ports,combo⟩:=invoice M B (U.center∘inside) pose.1 t C.reflection a b src ann
  have skip (k : DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Annulus.Key) (w : DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Annulus.Pair→ℚ×ℚ) (ok : DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Annulus.checked k w=true) :
      idx≠DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Annulus.addresses.get k:=by
    intro same
    subst idx
    exact DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Annulus.paid_exclude k C M cap outer central (combo k) w ok
  exact ⟨ports 0 first,ports,skip 0 DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Annulus.proposal DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Annulus.first,skip⟩

end
end DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Port.Align
