module

public import DiskCovering.N29.Lower.B16.K10.CapExit

@[expose] public section

namespace DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Annulus.Grouped
open DiskCovering.N29.Lower.B16.Classification.SixteenRingCore (LowShape)
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum Orientation PhysicalDiagram Rim ShellPatch onBlock positiveOwners tripleArea)
open DiskCovering.N29.Lower.Classification.OwnerAnnulus DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen
open scoped BigOperators Classical
noncomputable section
variable {n : Nat} {d : Fin n→Point} {mark : Fin n→Rim} {r : ℝ} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {v o : Shell→Fin n} {hb : (positiveOwners d).card=16}

structure SectorRoute (D : PhysicalDiagram d mark r) (Q : Finset (Fin n)) (W : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o)
    (L : DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk.Placement D Q W rfl) where
  route : DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Routing.Route
  row : Row
  index : DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.Book.Ten.Id
  flip : Bool
  start : Shell
  lookup : DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Routing.entry index=some route ∧ DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Routing.source route=some row ∧ row.kind=3
  form : W.g=DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.raw (DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.Book.Ten.getWord index) flip start ∧ DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Routing.prefixFits (DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.Book.Ten.getWord index) route row
  rate : 0<threshold row ∧ threshold row<14*DiskCovering.N29.Lower.Classification.OriginalArea.faceCap-27/100
  strict : (threshold row:ℝ)*r^2 < |poly (d∘v)|
  frame : Frame W.drawing row route flip start
  chart : chartOK W.g route flip start row.word=true ∧ areaStamp W.g route flip start row.word
  orientation : Orientation D.labels
  positive : ∀ f,0<tripleArea d (orientation.val f)
  mesh : MeshView W L frame orientation
  sector : Sector
  description : Grouped.description mesh.code=some (.sector sector)
  faceTable : sector.ok (Grouped.mesh mesh.code)

theorem sector_remaining (P : ShellPatch (positiveOwners d) Q D.labels.1) (ten : P.size=10)
    (A : Full D Q v o) (Y : DiskCovering.N29.Lower.Classification.OwnerAnnulus.Measured A) (W : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o)
    (M : CappedMinimum 29 n r d) (L : DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk.Placement D Q W rfl) (coarse : 10/49≤r) (cap : r≤(Root.cap:ℝ))
    (auto : Autonomous d mark r D.labels Q) (none : ∀ t∈D.labels.1,¬t⊆positiveOwners d)
    (count : (onBlock D.labels.1 Q).card≤14) (identity : ∀ T : Orientation D.labels, DiskCovering.N29.Lower.Classification.BlockStokes.Identity T Q d v)
    (low : LowShape D Q W) (five : (∀ z∈B15.Classification.FifteenOuter.deep D Q,6≤(neighbors D.labels.1 z).card) → DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.High.After97 D Q W rfl)
    (active : DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.Book.Ten.Active W.g rfl) : Nonempty (SectorRoute D Q W L) := by
  obtain ⟨x,row,i,f,a,loc,read,kind,raw,pr,p,small,strict⟩ :=
    grouped_remaining P ten A Y W M L coarse cap auto none count identity low five active
  have bill:=threshold_charts i
  simp only [testThreshold,loc,read,ite_eq_left kind,Bool.and_eq_true_iff,decide_eq_true_eq] at bill
  have data := bill.2.2.2.2 f a
  rw [←raw] at data
  obtain ⟨Z⟩:=realize W.drawing row x f a bill.1 data.1
  obtain ⟨T,positive⟩:=D.incidences.recurs.original_orientation M
  obtain ⟨V⟩:=observed_mesh W L Z T positive (identity T) (positive_shell A Y W M cap auto none count identity Z data.2)
  have found:=(Bool.and_eq_true_iff.mp V.spec.2).2
  cases h:Grouped.description V.code with
  | none => simp [h] at found
  | some choice =>
    cases choice with
    | cap c => exact (cap_exit A Y W M coarse cap auto none count identity i raw loc read kind small strict L Z T positive V data.1 data.2 h).elim
    | sector s =>
      have known : s.ok (Grouped.mesh V.code) := by
        simpa only [h,decide_eq_true_eq] using found
      exact ⟨⟨x,row,i,f,a,⟨loc,read,kind⟩,⟨raw,pr⟩,⟨p,small⟩,strict,Z,data,T,positive,V,s,h,known⟩⟩
end
end DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Annulus.Grouped
