module

public import DiskCovering.N29.Lower.B15.Four.AlternatingSource

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Exceptional
open DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen (Frame read)
open DiskCovering.N29.Lower.Classification (CappedMinimum PhysicalDiagram Rim positiveOwners)
open DiskCovering.N29.Lower.Classification.OwnerAnnulus (Full Index)
open K10.Classification.OwnerAnnulus.Fifteen.Ten (Placement inside)
open DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Ten (Id S gAt price)
open Geometry.Rod (orient)
open scoped Classical
noncomputable section
variable {n m : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {v o : Fin m→Fin n}

def Remaining (D : PhysicalDiagram d mark r) (Q : Finset (Fin n)) (v : Fin m→Fin n) :=
  ∀ size : m=10,∃ (idx : Id) (U : Placement (gAt idx) r) (C : Drawing D Q U) (t : Bool) (l : S),
    price idx=(-1) ∧ (∀ j,U.center (inside j)=Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient C.reflection
      (d (v (finCongr size.symm (Port.Align.shift t l j))))) ∧ (idx=59 →
      ∀ (k : TypeId) (Z : Census.Tour.Named D Q (fun i:S=>v (finCongr size.symm i))) (s : Census.Index.Pose),
        Census.Index.lookup Z.plan.faces≠some (row k,s))

theorem original {hb : (positiveOwners d).card=15} {A : Full D Q v o} {T : Frame m}
    (H : DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Paths.Actual (hb:=hb) A T)
    (L : B18.K9.Classification.Eighteen.Chord.NineLabels (DiskCovering.N29.Lower.Classification.Eighteen.shell Q (positiveOwners d) D.labels.1) (positiveOwners d) D.labels.1 v o)
    (q14 : Q.card=14) (M : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ)) : Remaining D Q v:=by
  intro size;subst m
  obtain ⟨idx,U,C,t,l,rest,outer⟩:=Port.Align.traced H L q14 M.covering.1 cap
  refine ⟨idx,U,C,t,l,rest,outer,?_⟩
  intro eq;subst idx
  intro k Z s found
  obtain ⟨B,a,src⟩:=Port.Align.read Z found
  obtain ⟨b,f,h,ok,W,E,match'⟩:=pair q14 B C s.1 t a l src outer
  exact exclude E M cap _ match' (all_six _)

end
end DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Exceptional
