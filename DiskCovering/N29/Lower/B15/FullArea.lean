module

public import DiskCovering.N29.Lower.B15.FullRoute
public import DiskCovering.N29.Lower.Classification.OriginalSmallStar
public import DiskCovering.N29.Lower.B15.SignedArea
public import DiskCovering.N29.Lower.Classification.SharpShellArea

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen
open DiskCovering.N29.Lower.Classification (CappedMinimum Orientation PhysicalDiagram Rim onBlock positiveOwners)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord Eighteen.Chord DiskCovering.N29.Lower.Classification.OriginalArea
open scoped BigOperators Classical
noncomputable section
variable {n k : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {v o : Fin k→Fin n}

/-- In a full fifteen-owner annulus of shell length at least ten, a true
nonowner has degree at most five. Count incidences on the original diagram. -/
theorem low_degree (hn : n=29) (hb : (positiveOwners d).card=15)
    (single : (DiskCovering.N29.Lower.B15.Classification.FifteenOuter.row D 1).card=k) (hk : 10≤k)
    (pair : (DiskCovering.N29.Lower.B15.Classification.FifteenOuter.row D 2).card=15) (noOOO : ∀ f∈D.labels.1,¬f⊆positiveOwners d) :
    ∃ z : Fin n,z∉positiveOwners d ∧ (neighbors D.labels.1 z).card≤5 := by
  let I := Finset.univ \ positiveOwners d
  let F := D.labels.1
  let a := fun f : Finset (Fin n) => (f∩positiveOwners d).card
  have f41 : F.card=41 := by have eq := D.incidences.face_count;change D.labels.1.card=41;omega
  have i14 : I.card=14 := by
    have eq := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (positiveOwners d))
    simp only [Finset.card_univ,Fintype.card_fin] at eq
    change (Finset.univ \ positiveOwners d).card=14;omega
  have ap (f : Finset (Fin n)) (hf : f∈F) :
      (I.filter (fun z => z∈f)).card+(if a f=1 then 1 else 0)+2*(if a f=2 then 1 else 0)=3 := by
    have eq : I.filter (fun z => z∈f)=f \ positiveOwners d := by ext z;simp [I,and_comm]
    rw [eq]
    have split := Finset.card_sdiff_add_card_inter f (positiveOwners d)
    change (f \ positiveOwners d).card+a f=f.card at split
    have three := (D.incidences.faces _ hf).1
    obtain ⟨z,zf,away⟩ := Finset.not_subset.mp (noOOO f hf)
    have nz := Finset.card_pos.mpr (show (f \ positiveOwners d).Nonempty from ⟨z,Finset.mem_sdiff.mpr ⟨zf,away⟩⟩)
    split_ifs <;> omega
  have degreeSum : (∑ z∈I,(neighbors D.labels.1 z).card)=∑ f∈F,(I.filter (fun z => z∈f)).card := by
    calc _ = ∑ z∈I,(F.filter (fun f => z∈f)).card := Finset.sum_congr rfl (fun z hz =>
            (original_degree D (Finset.mem_sdiff.mp hz).2).2.symm)
         _ = ∑ z∈I,∑ f∈F,(if z∈f then 1 else 0) :=
           Finset.sum_congr rfl (fun z _ => (Finset.sum_boole (R := ℕ) (fun f => z∈f) F).symm)
         _ = ∑ f∈F,∑ z∈I,(if z∈f then 1 else 0) := Finset.sum_comm
         _ = _ := Finset.sum_congr rfl (fun f _ => Finset.sum_boole (R := ℕ) (fun z => z∈f) I)
  have partition := Finset.sum_congr (s₁:=F) rfl ap
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_boole,Finset.sum_const,f41,
    smul_eq_mul] at partition
  have c1 : (F.filter (fun f => a f=1)).card=k := single
  have c2 : (F.filter (fun f => a f=2)).card=15 := pair
  rw [c1,c2,←degreeSum] at partition
  by_contra! high
  have lower := Finset.sum_le_sum (s:=I) (f:=fun _ => 6) (g:=fun z => (neighbors D.labels.1 z).card)
    (fun z hz => high z (Finset.mem_sdiff.mp hz).2)
  have budget : (∑ z∈I,(neighbors D.labels.1 z).card)+k+2*15=41*3 := partition
  have lowerBound : 84≤(∑ z∈I,(neighbors D.labels.1 z).card) := by
    simp only [Finset.sum_const,i14,nsmul_eq_mul] at lower
    norm_num at lower
    exact lower
  omega

structure AreaBounds (D : PhysicalDiagram d mark r) (Q : Finset (Fin n)) (v : Fin k→Fin n) : Prop where
  small : ∃ z : Fin n,z∉positiveOwners d ∧ (neighbors D.labels.1 z).card≤5
  outer : DiskCovering.N29.Lower.B15.Classification.FifteenBridgeArea.whole D≤(41*(faceCap:ℝ)-27/100)*r^2
  inner : DiskCovering.N29.Lower.B15.Classification.FifteenBridgeArea.central d v≤((onBlock D.labels.1 Q).card:ℝ)*(faceCap:ℝ)*r^2
  tenLower : k=10 → 8991/500*r^2<DiskCovering.N29.Lower.B15.Classification.FifteenBridgeArea.central d v
  tenAnnulus : k=10 → DiskCovering.N29.Lower.B15.Classification.FifteenBridgeArea.whole D-DiskCovering.N29.Lower.B15.Classification.FifteenBridgeArea.central d v<
    (41*(faceCap:ℝ)-27/100-8991/500)*r^2

theorem area (M : CappedMinimum 29 n r d) (hn : n=29) (hb : (positiveOwners d).card=15)
    (hk : 10≤k) (single : (DiskCovering.N29.Lower.B15.Classification.FifteenOuter.row D 1).card=k) (pair : (DiskCovering.N29.Lower.B15.Classification.FifteenOuter.row D 2).card=15)
    (none : ∀ f∈D.labels.1,¬f⊆positiveOwners d) (hu : r≤(Root.cap:ℝ))
    (disk : ∀ T : Orientation D.labels,DiskCovering.N29.Lower.Classification.BlockStokes.Identity T Q d v)
    (support : k=10 → (8991/500:ℝ)<DiskCovering.N29.Lower.Classification.SharpShell.total d v) : AreaBounds D Q v := by
  have low := low_degree hn hb single hk pair none
  obtain ⟨z,notOwner,deg⟩ := low
  obtain ⟨T,pos⟩ := D.incidences.recurs.original_orientation M
  have wall := DiskCovering.N29.Lower.Classification.SmallStar.contained M T pos z notOwner deg D.labels.1 (Finset.Subset.refl _) (Finset.filter_subset _ _)
  have f41 : D.labels.1.card=41 := by have eq := D.incidences.face_count;omega
  rw [raw_stokes,f41] at wall
  change DiskCovering.N29.Lower.B15.Classification.FifteenBridgeArea.whole D≤(41*(faceCap:ℝ)-27/100)*r^2 at wall
  let F := onBlock D.labels.1 Q
  have identity := disk T
  unfold DiskCovering.N29.Lower.Classification.BlockStokes.Identity at identity
  have center : DiskCovering.N29.Lower.B15.Classification.FifteenBridgeArea.central d v=∑ f∈F,raw T d f := by
    rw [DiskCovering.N29.Lower.B15.Classification.FifteenBridgeArea.central,identity,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro f hf
    have fm := (Finset.mem_filter.mp hf).1
    rw [DiskCovering.N29.Lower.Classification.BlockStokes.mass,dite_eq_left fm,abs_of_pos (pos ⟨f,fm⟩),raw,dite_eq_left fm]
  have cap := Finset.sum_le_sum (s:=F) (fun f hf => raw_cap T M.covering (Finset.mem_filter.mp hf).1)
  simp only [Finset.sum_const,nsmul_eq_mul] at cap
  have strict (ten : k=10) : 8991/500*r^2<DiskCovering.N29.Lower.B15.Classification.FifteenBridgeArea.central d v := by
    by_contra! fail
    apply (not_le.mpr (support ten)) (DiskCovering.N29.Lower.Classification.SharpShell.to_physical (by norm_num) M.covering.1 hu ?_)
    dsimp only [DiskCovering.N29.Lower.B15.Classification.FifteenBridgeArea.central] at fail
    linarith only [fail]
  exact ⟨⟨z,notOwner,deg⟩,wall,by rw [center];linarith only [cap],strict,fun ten => by linarith only [strict ten,wall]⟩

end
end DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen
