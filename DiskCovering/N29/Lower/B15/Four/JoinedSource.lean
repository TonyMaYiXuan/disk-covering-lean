module

public import DiskCovering.N29.Lower.B15.Four.DiskSource

public import DiskCovering.N29.Lower.B15.K10.CorePortPhysical

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Directory
open DiskCovering.N29.Lower.Classification (CappedMinimum PhysicalDiagram Rim positiveOwners)
open DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen (Frame Reading read)
open DiskCovering.N29.Lower.Classification.OwnerAnnulus (Full Index)
open K10.Classification.OwnerAnnulus.Fifteen.Ten (Placement inside raw)
open DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Ten (Id S Selected gAt)
open Geometry.Rod (orient)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord DiskCovering.N29.Lower.B15.Classification.Eighteen.Chord
open scoped Classical BigOperators
noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)}
variable {v o : S→Fin n}

def attached (E : Source D Q v) (i : DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Index.Id) (fits : E.id=Tariff.Mask.Book.originalId i) : DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Index.Reading i D Q:=
  ⟨E.physical,E.outer,E.deep,by
    have h:=E.faces
    rw [fits,Index.Domain.Witness.graph] at h
    have original : (Tariff.Mask.Book.originalId i).val<6188 := i.isLt
    rw [dite_eq_left original] at h
    exact h⟩

def Joined (D : PhysicalDiagram d mark r) (Q : Finset (Fin n)) (v : S→Fin n) : Prop:=
  ∃ (E : Source D Q v) (idx : Id) (U : Placement (gAt idx) r) (C : Drawing D Q U) (t : Bool) (l : S),
    DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Ten.price idx=(-1) ∧ (∀ j,U.center (inside j)=Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient C.reflection (d (v (Port.Align.shift t l j)))) ∧
    (E.id=Tariff.Mask.Book.originalId 6131 →
      DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Port.raw 0 (U.center∘inside)≤(DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Port.den.get 0:ℝ)*r^2 ∧ idx≠31 ∧
      ∀ h w,DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Annulus.checked h w=true → idx≠DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Annulus.addresses.get h) ∧
    (∀ k,E.id=Tariff.Mask.Book.originalId (DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Exceptional.row k) → idx≠59) ∧
    E.id ≠ Tariff.Mask.Book.originalId 6131 ∧
    ∀ I : K10.Classification.OwnerAnnulus.Fifteen.Ten.Four.Port.Retained.Disk, E.id=Tariff.Mask.Book.originalId (K10.Classification.OwnerAnnulus.Fifteen.Ten.Four.Port.Retained.oldId I) → idx=59

theorem join {hb : (positiveOwners d).card=15} {A : Full D Q v o} {T : Frame 10}
    (H : DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Paths.Actual (hb:=hb) A T)
    (L : NineLabels (shell Q (positiveOwners d) D.labels.1) (positiveOwners d) D.labels.1 v o)
    (q14 : Q.card=14) (M : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ))
    (outer : DiskCovering.N29.Lower.B15.Classification.FifteenBridgeArea.whole D≤(DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Annulus.fullCap:ℝ)*r^2)
    (selection : Selected D Q v) : Joined D Q v:=by
  obtain ⟨E,_⟩:=selection
  obtain ⟨idx,U,C,t,l,discount,order⟩:=Port.Align.traced H L q14 M.covering.1 cap
  refine ⟨E,idx,U,C,t,l,discount,order,?_,?_,?_,?_⟩
  · intro selected
    let B:=attached E 6131 selected
    obtain ⟨central,ports,combo⟩:=Port.Align.invoice M B (U.center∘inside) E.pose.1 t C.reflection E.start l E.shell order
    have skip (k : DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Annulus.Key) (w : DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Annulus.Pair→ℚ×ℚ) (ok : DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Annulus.checked k w=true) : idx≠DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Annulus.addresses.get k:=by
      intro same
      subst idx
      exact DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Annulus.paid_exclude k C M cap outer central (combo k) w ok
    exact ⟨ports 0 DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Port.first,skip 0 DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Annulus.proposal DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Annulus.first,skip⟩
  · intro k selected same
    subst idx
    let B:=attached E (DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Exceptional.row k) selected
    obtain ⟨b,f,h,ok,X,F,src⟩:=DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Exceptional.pair q14 B C E.pose.1 t E.start l E.shell order
    exact DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.exclude F M cap _ src (DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.all_six _)
  · intro selected
    let B:=attached E 6131 selected
    rcases DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Annulus.retained_address idx discount with alt | ⟨k,same⟩
    · subst idx
      let read : DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Index.Reading (DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Exceptional.row 0) D Q := B
      obtain ⟨b,f,h,ok,X,F,src⟩:=DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Exceptional.pair q14 read C E.pose.1 t E.start l E.shell order
      exact DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.exclude F M cap _ src (DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.all_six _)
    · subst idx
      obtain ⟨central,_,combo⟩ := Port.Align.invoice M B (U.center∘inside) E.pose.1 t C.reflection E.start l E.shell order
      exact DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Annulus.paid_exclude k C M cap outer central (combo k) (DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Annulus.allBoundary k) (DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Annulus.all_non_alternating k)

  · intro I selected
    rcases DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Annulus.retained_address idx discount with alt | ⟨k,same⟩
    · exact alt
    · subst idx
      let B:=attached E (K10.Classification.OwnerAnnulus.Fifteen.Ten.Four.Port.Retained.oldId I) selected
      obtain ⟨central,combo⟩:=K10.Classification.OwnerAnnulus.Fifteen.Ten.Four.Port.Retained.invoice I M B (U.center∘inside) E.pose.1 t C.reflection E.start l E.shell order
      exact (DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Annulus.paid_exclude k C M cap outer central (fun _=>combo k) (DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Annulus.allBoundary k) (DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Annulus.all_non_alternating k)).elim

/-- Joins the finite central reader and the actual exterior run without an
assumed catalogue lookup or an externally supplied identification of charts. -/
theorem original {m : ℕ} {v o : Fin m→Fin n} {hb : (positiveOwners d).card=15}
    {A : Full D Q v o} {T : Frame m} (H : DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Paths.Actual (hb:=hb) A T)
    (L : NineLabels (shell Q (positiveOwners d) D.labels.1) (positiveOwners d) D.labels.1 v o)
    (q14 : Q.card=14) (M : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ))
    (outer : DiskCovering.N29.Lower.B15.Classification.FifteenBridgeArea.whole D≤(DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Annulus.fullCap:ℝ)*r^2)
    (select : ∀ h : m=10,Selected D Q (fun i:S=>v (finCongr h.symm i))) (size : m=10) :
    Joined D Q (fun i:S=>v (finCongr size.symm i)):=by
  subst m
  exact join H L q14 M cap outer (select rfl)
end
end DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Directory
