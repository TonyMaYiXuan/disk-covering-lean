module

public import DiskCovering.N29.Lower.B16.K10.SectorDispatch
meta import DiskCovering.N29.Lower.B16.K10.SectorDispatch

@[expose] public section

namespace DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.Recipes
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum Orientation PhysicalDiagram Rim ShellPatch onBlock positiveOwners)
open DiskCovering.N29.Lower.Classification.OwnerAnnulus DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide
open B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Annulus (nodes)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B15.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord B18.Classification.Eighteen.Chord Fin.NatCast
open scoped BigOperators Classical
noncomputable section
variable {n : Nat} {d : Fin n→Point} {mark : Fin n→Rim} {r : ℝ} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {v o : Shell→Fin n} {hb : (positiveOwners d).card=16}
variable {W : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o} {L : DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk.Placement D Q W rfl}
structure Selected (R : SectorRoute D Q W L) where
  family : Family
  layout : Layout
  sheet : Row
  source : R.row.word=word family
  positions : ∀ j : Shell,W.g (pose R.route R.flip R.start j)=(word family).getD j.val 0
  whole : wholeWord W.g R.route R.flip R.start=word family
  read : DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Choices.lookup layout.target=some sheet
  fees : support layout sheet
  sites : ready family R.model layout sheet

attribute [local irreducible] pick fetch atShape DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Choices.lookup threshold DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.family word in
set_option maxHeartbeats 500000 in
theorem selected (R : SectorRoute D Q W L) (P : ShellPatch (positiveOwners d) Q D.labels.1) (ten : P.size=10)
    (A : Full D Q v o) (B : DiskCovering.N29.Lower.B16.Classification.SixteenBlock.Original D P) (M : CappedMinimum 29 n r d)
    (cap : r≤(Root.cap:ℝ)) (auto : Autonomous d mark r D.labels Q) (none : ∀t∈D.labels.1,¬t⊆positiveOwners d)
    (size : (onBlock D.labels.1 Q).card=14) (identity : ∀T : Orientation D.labels,DiskCovering.N29.Lower.Classification.BlockStokes.Identity T Q d v) :
    Nonempty (Selected R) := by
  have book:=cap_plans R.index
  have cash:=bands R.index
  obtain ⟨loc,read,k⟩:=R.lookup
  have qualified : R.row.kind=3 ∧ threshold R.row<14*DiskCovering.N29.Lower.Classification.OriginalArea.faceCap-27/100 := ⟨k,R.rate.2⟩
  simp only [testCap,loc,read,ite_eq_left qualified] at book
  simp only [bandOK,loc,read,ite_eq_left qualified] at cash
  cases fam : DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.family R.row with
  | none=>simp [fam] at book
  | some e=>
    rw [fam] at book cash
    obtain ⟨wordEq,_,transport,_⟩:=of_decide_eq_true book
    have co := transport R.flip R.start
    rw [←R.form.1] at co
    have g := fun (j : Shell)=>(co j j).1
    have budget := R.tax P B M auto size identity
    rw [of_decide_eq_true cash] at budget
    have tips:=R.ear_positions P ten A auto M cap none e wordEq g (fun j k=>(co j k).2)
    have parsed:=Dispatch.routed L.index
    simp only [sourceOK,R.mesh.spec.1,R.description] at parsed
    have good:=(of_decide_eq_true parsed) R.mesh.start R.mesh.backward e ⟨budget,tips⟩
    change assign e R.model=true at good
    cases found:pick e R.model with
    | none=>simp [assign,found] at good
    | some rid=>
      cases tab:fetch rid with
      | none=>simp [assign,found,tab] at good
      | some l=>
        have verified:=fetch_valid tab
        cases entry:DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Choices.lookup l.target with
        | none=>simp [valid,entry] at verified
        | some sheet=>
          have ok : support l sheet := by simpa only [valid,entry,decide_eq_true_eq] using verified
          simp only [assign,found,tab,entry] at good
          have bills := Bool.and_eq_true_iff.mp good
          have billed:=source_row entry bills.1
          have points : ready e R.model l sheet := ⟨billed.2,of_decide_eq_true bills.2⟩
          have names : ∀ e : Family,List.ofFn (fun j : Shell=>(word e).getD j.val 0)=word e := by native_decide
          have whole : wholeWord W.g R.route R.flip R.start=word e := by unfold wholeWord;simp_rw [g];exact names e
          exact ⟨⟨e,l,sheet,wordEq,g,whole,billed.1,ok,points⟩⟩
end
end DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Annulus.Grouped.Recipes
