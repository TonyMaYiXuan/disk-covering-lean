module

public import DiskCovering.N29.Lower.B16.K10.HighPlans
meta import DiskCovering.N29.Lower.B16.K10.HighPlans

@[expose] public section

namespace DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Annulus
open DiskCovering.N29.Lower.B16.Classification.SixteenRingCore (LowShape centralStar local_degree)
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum Orientation PhysicalDiagram Rim ShellPatch onBlock positiveOwners)
open Geometry.Rod (orient)
open DiskCovering.N29.Lower.Classification.OwnerAnnulus DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B15.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord B18.Classification.Eighteen.Chord DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Annulus.HighPatch Fin.NatCast
open scoped BigOperators Classical
noncomputable section
variable {n : Nat} {d : Fin n → Point} {mark : Fin n → Rim} {r : ℝ} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {v o : Shell → Fin n} {hb : (positiveOwners d).card=16}

private theorem pose_comp : ∀ (xf rf hf : Bool) (start a ha : Shell),∃ s b,∀ j : Shell,
    DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.oldShell hf ha (DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.spin s b j)=DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.oldShell rf a (if xf then start-j else start+j) := by native_decide

theorem high_exit (P : ShellPatch (positiveOwners d) Q D.labels.1) (ten : P.size=10)
    (A : Full D Q v o) (Y : DiskCovering.N29.Lower.Classification.OwnerAnnulus.Measured A) (W : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o)
    (M : CappedMinimum 29 n r d) (coarse : 10/49≤r) (cap : r≤(Root.cap:ℝ))
    (auto : Autonomous d mark r D.labels Q) (none : ∀ t∈D.labels.1,¬t⊆positiveOwners d)
    (count : (onBlock D.labels.1 Q).card≤14) (identity : ∀ T : Orientation D.labels, DiskCovering.N29.Lower.Classification.BlockStokes.Identity T Q d v)
    (low : LowShape D Q W) (five : (∀ z∈B15.Classification.FifteenOuter.deep D Q,6≤(neighbors D.labels.1 z).card) → DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.High.After97 D Q W rfl)
    (i : DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.Book.Ten.Id) (f : Bool) (a : Shell) (actual : W.g=DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.raw (DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.Book.Ten.getWord i) f a)
    {x : DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Routing.Route} {row : Row} (loc : DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Routing.entry i=some x) (read : DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Routing.source x=some row)
    (strong : row.kind=3) (minprice : 14*DiskCovering.N29.Lower.Classification.OriginalArea.faceCap-27/100≤threshold row)
    (paid : (threshold row:ℝ)*r^2 < |poly (d∘v)|) : False := by
  have high := high_of_threshold W M count identity low paid minprice
  obtain ⟨h,hf,ha,L,address,faces,_⟩ := five high
  have chk := HighPatch.transport i
  have qualified : row.kind=3 ∧ 14*DiskCovering.N29.Lower.Classification.OriginalArea.faceCap-27/100≤threshold row := ⟨strong,minprice⟩
  simp only [HighPatch.testTransport,loc,read,ite_eq_left qualified] at chk
  cases e0 : chartFamily row with
  | none => simp [e0] at chk
  | some e =>
    rw [e0] at chk
    obtain ⟨wordEq,charts⟩ := of_decide_eq_true chk
    have chart := charts f a
    rw [←actual] at chart
    obtain ⟨s,b,alignment⟩ := pose_comp x.flip f hf x.start a ha
    have atSite (j : Shell) : L (applyShell s b j) = v (W.perm (pose x f a j)) := by
      have eq := address (DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.spin s b j)
      change L (applyShell s b j)=v (W.perm (DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.oldShell hf ha (DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.spin s b j))) at eq
      rw [alignment] at eq
      simpa [pose,DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Routing.position,Fin.val_natCast,Nat.mod_eq_of_lt j.isLt] using eq
    have inside {F : Finset Site13} (hf : F∈DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.High.sourceSet h) : F.image L ∈ D.labels.1 := by
      have m := Finset.mem_image_of_mem (fun F : Finset Site13=>F.image L) hf
      rw [faces] at m
      exact (Finset.mem_filter.mp m).1
    have test := plans_valid e h s b
    cases choice : plan e h s b with
    | star j =>
      have light : degree h s b j+2+wordAt e j < 4 := by simpa [testPlan,choice] using test
      let site := applyShell s b j
      have seen (F : Finset Site13) : L site∈F.image L ↔ site∈F := by simp
      have equiv : centralStar D Q (L site) = degree h s b j := by
        unfold centralStar degree
        rw [←faces,Finset.filter_image,Finset.card_image_of_injective _ (Finset.image_injective L.injective)]
        apply congrArg Finset.card
        ext F
        simp only [Finset.mem_filter,seen,site]
      have deg := local_degree P ten A auto W none (pose x f a j)
      have inQ : v (W.perm (pose x f a j))∈Q := (Finset.mem_filter.mp
        (A.labels.2.1 ▸ Finset.mem_image_of_mem v (Finset.mem_univ _))).1
      have minimum := (original_degree D (Finset.disjoint_left.mp auto.nonowners inQ)).1
      rw [←atSite j,equiv] at deg
      rw [←atSite j] at minimum
      have step := (chart j).1
      omega
    | chord j k =>
      obtain ⟨⟨ne,t,ht,sj,sk⟩,no⟩ :
          adjacent h s b j k ∧ forbidden (wordAt e) j k := by simpa [testPlan,choice] using test
      have labels : applyShell s b j ≠ applyShell s b k := by
        intro eq
        have eq' : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.spin s b j = DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.spin s b k := Fin.ext (congrArg (fun z : Site13 => z.val) eq)
        exact ne ((DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.spin s b).injective eq')
      have edge := adjacent_of_face (inside ht) (L.injective.ne labels)
        (Finset.mem_image_of_mem L sj) (Finset.mem_image_of_mem L sk)
      rw [atSite,atSite] at edge
      exact forbidden_edge W M cap edge ((chart j).2 k no)
    | price c p =>
      simp only [testPlan,choice] at test
      obtain ⟨certificate,owned⟩ := Bool.and_eq_true_iff.mp test
      have boxes : (List.finRange 6).any (fun q=>DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Choices.identified (word e) (0,shapeMasks h s b q) c)=true := certificate
      obtain ⟨q,_,paid⟩:=List.any_eq_true.mp boxes
      obtain ⟨patch,hr,same⟩:=DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Choices.sourced paid
      obtain ⟨kind,trueFaces⟩ : patch.kind=4 ∧ owns h s b p patch := of_decide_eq_true
        (by simpa only [hr] using owned)
      have bill := threshold_charts i
      simp only [testThreshold,loc,read,ite_eq_left strong,Bool.and_eq_true_iff,decide_eq_true_eq] at bill
      have data := bill.2.2.2.2 f a
      rw [←actual,←wordEq,←same] at data
      let sig := fun z : Site13 => Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient (flip x f) (d (L (applyLabel s b p z)))
      apply HighPatch.excluded A Y W M coarse cap auto none count identity hr kind data.1 data.2 sig
      · intro j
        change Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient _ (d (L (applyLabel s b p (DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk.shellSite j)))) = _
        have bound : (DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk.shellSite j).val < 10 := j.isLt
        have placed : applyLabel s b p (DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk.shellSite j) = applyShell s b j := by
          unfold applyLabel
          rw [dite_eq_left bound]
          exact congrArg (applyShell s b) (Fin.ext rfl)
        rw [placed,atSite,W.inner]
      · intro t lt
        let F := (triples patch.tag).getD t.val ∅
        have mem : F∈triples patch.tag := by
          simp [F,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem lt]
        have hface := inside (trueFaces F mem)
        obtain ⟨w,_,rods⟩ := D.face_rods M.covering hface
        exact ⟨Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient (flip x f) w,fun j hj => by
          rw [show sig j=Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient (flip x f) (d (L (applyLabel s b p j))) from rfl,Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.dist_orient]
          exact (rods _ (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hj))).1⟩

theorem grouped_remaining (P : ShellPatch (positiveOwners d) Q D.labels.1) (ten : P.size=10)
    (A : Full D Q v o) (Y : DiskCovering.N29.Lower.Classification.OwnerAnnulus.Measured A) (W : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o)
    (M : CappedMinimum 29 n r d) (L : DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk.Placement D Q W rfl) (coarse : 10/49≤r) (cap : r≤(Root.cap:ℝ))
    (auto : Autonomous d mark r D.labels Q) (none : ∀ t∈D.labels.1,¬t⊆positiveOwners d)
    (count : (onBlock D.labels.1 Q).card≤14) (identity : ∀ T : Orientation D.labels, DiskCovering.N29.Lower.Classification.BlockStokes.Identity T Q d v)
    (low : LowShape D Q W) (five : (∀ z∈B15.Classification.FifteenOuter.deep D Q,6≤(neighbors D.labels.1 z).card) → DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.High.After97 D Q W rfl)
    (active : DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.Book.Ten.Active W.g rfl) :
    ∃ (x : DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Routing.Route) (row : Row) (i : DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.Book.Ten.Id) (f : Bool) (a : Shell),
      DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Routing.entry i=some x ∧ DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Routing.source x=some row ∧ row.kind=3 ∧ W.g=DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.raw (DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.Book.Ten.getWord i) f a ∧
      DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Routing.prefixFits (DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Outer.Book.Ten.getWord i) x row ∧ 0<threshold row ∧
      threshold row<14*DiskCovering.N29.Lower.Classification.OriginalArea.faceCap-27/100 ∧ (threshold row:ℝ)*r^2 < |poly (d∘v)| := by
  obtain ⟨x,row,i,f,a,loc,read,k,raw,pr,positive,_,strict⟩ := remaining A Y W M L coarse cap auto none count identity active
  refine ⟨x,row,i,f,a,loc,read,k,raw,pr,positive,?_,strict⟩
  by_contra! large
  exact high_exit P ten A Y W M coarse cap auto none count identity low five i f a raw loc read k large strict

end
end DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Annulus
