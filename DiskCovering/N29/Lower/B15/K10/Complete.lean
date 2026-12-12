module

public import DiskCovering.N29.Lower.B15.K10.ExtendedExit
public import DiskCovering.N29.Lower.B15.Four.ShortcutExit
meta import DiskCovering.N29.Lower.B15.K10.ExtendedExit

@[expose] public section

namespace DiskCovering.N29.Lower.B15.K10.Classification.OwnerAnnulus.Fifteen.Ten.Four.Census.Directory
open DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Directory (Joined eligible)
open DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen (active read)
open DiskCovering.N29.Lower.Classification (CappedMinimum PhysicalDiagram Rim)
open DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten (faces graph outer physical)
open DiskCovering.N29.Lower.Classification.OwnerAnnulus (Index)
open DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Ten (Id S address)
open scoped Classical
open Residual.Receiver.BridgeLeaf.Twelve.EnergyRow (orient)

def Covered (i : DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Angular.Four.Id) : Prop :=
  eligible i=true → DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Angular.Four.cutoff 5 ≤ DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Angular.Four.ceiling i →
    (∃ k : Port.Retained.Disk, i=DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tariff.Mask.Book.originalId (Port.Retained.oldId k)) ∨
    (∃ k : Port.Extended.Disk, i=Port.Extended.address k)

instance (i : DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Angular.Four.Id) : Decidable (Covered i) := by unfold Covered;infer_instance

set_option maxHeartbeats 0 in
set_option maxRecDepth 200000 in
theorem all_addresses : ∀ i, Covered i := by native_decide

noncomputable section
variable {n : ℕ} {d : Fin n→Point} {mark : Fin n→Rim} {r : ℝ}
variable {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)} {v : S→Fin n}

theorem ten_exit (read : Joined D Q v) {fans : ℕ} (angles : DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Angular.Four.Eligible D Q fans)
    (five : 5≤fans) (M : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ))
    (outer : DiskCovering.N29.Lower.B15.Classification.FifteenBridgeArea.whole D≤(DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Annulus.fullCap:ℝ)*r^2) (q14 : Q.card=14) : False := by
  obtain ⟨E,idx,U,C,t,l,discount,ord,_,_,_,original⟩ := read
  let chart : DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tariff.Mask.Embedded D Q (DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Index.Domain.Witness.graph E.id) := ⟨E.physical,E.deep,E.faces⟩
  have cut := angles E.id chart
  have mono : DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Angular.Four.cutoff 5≤DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Angular.Four.cutoff fans := by
    have h : (5:ℚ)≤(fans:ℚ) := by exact_mod_cast five
    unfold DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Angular.Four.cutoff
    push_cast
    linarith only [h]
  rcases all_addresses E.id E.active (mono.trans cut) with ⟨i,atRow⟩|⟨i,atRow⟩
  · have alt := original i atRow
    subst idx
    exact Shortcut.retained_impossible E i atRow C M cap outer q14 t l ord
  · exact Shortcut.extended_impossible E i atRow C discount M cap outer q14 t l ord

end
end DiskCovering.N29.Lower.B15.K10.Classification.OwnerAnnulus.Fifteen.Ten.Four.Census.Directory
