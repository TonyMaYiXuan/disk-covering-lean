module

public import DiskCovering.N29.Lower.B16.K10.SectorModel

@[expose] public section

namespace DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Annulus.Grouped
open DiskCovering.N29.Lower.B16.Classification.SixteenRingCore (local_degree)
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum Orientation PhysicalDiagram Rim ShellPatch cover_radius_pos onBlock positiveOwners)
open DiskCovering.N29.Lower.Classification.OwnerAnnulus DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.K9.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord B18.Classification.Eighteen.Chord
open B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Annulus (nodes)
open scoped BigOperators Classical
noncomputable section
variable {n : Nat} {d : Fin n→Point} {mark : Fin n→Rim} {r : ℝ} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {v o : Shell→Fin n} {hb : (positiveOwners d).card=16}
variable {W : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o} {L : DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenDisk.Placement D Q W rfl}
def SectorRoute.center (R : SectorRoute D Q W L) (i : Fin 3) := R.relabel (R.model.deep i.val)
theorem SectorRoute.centers (R : SectorRoute D Q W L) (i : Fin 3) : R.center i∈B15.Classification.FifteenOuter.deep D Q :=
  R.deep_label _ (R.valid.2.2.2.2.2.1 i)
theorem SectorRoute.center_inj (R : SectorRoute D Q W L) : Function.Injective R.center :=
  fun i j eq=>R.valid.2.2.2.2.1 i j (R.relabel.injective eq)
theorem SectorRoute.deg_eq (R : SectorRoute D Q W L) (P : ShellPatch (positiveOwners d) Q D.labels.1)
    (B : DiskCovering.N29.Lower.B16.Classification.SixteenBlock.Original D P) (auto : Autonomous d mark r D.labels Q) (j : Fin 3) :
    (D.labels.1.filter (fun t=>R.center j∈t)).card=R.model.incident (R.model.deep j.val) := by
  let site:=R.center j
  have deep:=R.centers j
  have no:=Finset.disjoint_left.mp auto.nonowners (Finset.mem_sdiff.mp deep).1
  exact (original_degree D no).2.trans ((B.star site deep).2.1.symm.trans (R.incidence _).symm)

private theorem SectorRoute.tax_for (R : SectorRoute D Q W L) (P : ShellPatch (positiveOwners d) Q D.labels.1)
    (B : DiskCovering.N29.Lower.B16.Classification.SixteenBlock.Original D P) (M : CappedMinimum 29 n r d) (auto : Autonomous d mark r D.labels Q)
    (size : (onBlock D.labels.1 Q).card=14) (identity : ∀T:Orientation D.labels,DiskCovering.N29.Lower.Classification.BlockStokes.Identity T Q d v)
    (S : Finset (Fin 3)) (k : Nat) (hp : 0<k)
    (overlap : ∀t∈R.model.faces,(S.filter (fun i=>R.model.deep i.val∈nodes t)).card≤k) :
    S.sum R.model.deepLoss /(k:ℚ) <14*DiskCovering.N29.Lower.Classification.OriginalArea.faceCap-threshold R.row := by
  let F:=onBlock D.labels.1 Q
  have incl : ∀ i : Fin 3,R.center i∉positiveOwners d ∧
      ∀ t∈D.labels.1,R.center i∈t → t∈F := by
    intro i
    have deep:=R.centers i
    exact ⟨Finset.disjoint_left.mp auto.nonowners (Finset.mem_sdiff.mp deep).1,
      fun t ht hi => Finset.mem_filter.mpr ⟨ht,B.incident_in auto deep ht hi⟩⟩
  have meet (f) (hf : f∈F) : ((S.image R.center).filter (fun j=>j∈f)).card≤k := by
    change f ∈ onBlock D.labels.1 Q at hf
    rw [←R.faces] at hf
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hf
    obtain ⟨t,ht,eq⟩ := List.mem_map.mp (List.mem_toFinset.mp hs)
    rw [←eq,Finset.filter_image,Finset.card_image_of_injective _ R.center_inj]
    simpa [SectorRoute.center,Function.comp_def] using overlap t ht
  have bound:=grade_cap k F (S.image R.center) R.center M R.orientation R.positive
    (Finset.filter_subset _ _) incl (fun i hi=>by obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp hi;exact ⟨j,rfl⟩) meet
  rw [Finset.sum_image R.center_inj.injOn] at bound
  simp_rw [R.deg_eq P B auto] at bound
  change (∑ j∈S,(R.model.deepLoss j:ℝ))*r^2 ≤ (k:ℝ)*(((onBlock D.labels.1 Q).card:ℝ)*(DiskCovering.N29.Lower.Classification.OriginalArea.faceCap:ℝ)*r^2-
    ∑ f∈onBlock D.labels.1 Q,DiskCovering.N29.Lower.Classification.OriginalArea.raw R.orientation d f) at bound
  rw [size,←physical_area R.orientation R.positive (identity _)] at bound
  have pos : (0:ℝ)<k := by exact_mod_cast hp
  have rs : 0<r^2 := sq_pos_of_pos (cover_radius_pos M.covering)
  have rate:=mul_lt_mul_of_pos_left R.strict pos
  have bad : (∑ j∈S,(R.model.deepLoss j:ℝ))*r^2 <
      ((14*(DiskCovering.N29.Lower.Classification.OriginalArea.faceCap:ℝ)-(threshold R.row:ℝ))*(k:ℝ))*r^2 := by
    norm_num only [Nat.cast_ofNat] at bound;linarith only [bound,rate]
  have res : ((S.sum R.model.deepLoss : ℚ):ℝ)/(k:ℝ) <14*(DiskCovering.N29.Lower.Classification.OriginalArea.faceCap:ℝ)-(threshold R.row:ℝ) := by
    rw [div_lt_iff₀ pos];push_cast
    exact lt_of_mul_lt_mul_right bad rs.le
  exact_mod_cast res

theorem SectorRoute.tax (R : SectorRoute D Q W L) (P : ShellPatch (positiveOwners d) Q D.labels.1)
    (B : DiskCovering.N29.Lower.B16.Classification.SixteenBlock.Original D P) (M : CappedMinimum 29 n r d) (auto : Autonomous d mark r D.labels Q)
    (size : (onBlock D.labels.1 Q).card=14) (identity : ∀T:Orientation D.labels,DiskCovering.N29.Lower.Classification.BlockStokes.Identity T Q d v) :
    R.model.normalTax <14*DiskCovering.N29.Lower.Classification.OriginalArea.faceCap-threshold R.row := by
  have one (j : Fin 3) : R.model.deepLoss j<14*DiskCovering.N29.Lower.Classification.OriginalArea.faceCap-threshold R.row := by
    simpa using R.tax_for P B M auto size identity {j} 1 (by decide)
      (fun t _=>(Finset.card_le_card (Finset.filter_subset _ _)).trans (by simp))
  by_cases tr : R.model.triangle=true
  · have all:=R.tax_for P B M auto size identity Finset.univ 3 (by decide)
      (fun t _=>(Finset.card_le_card (Finset.filter_subset _ _)).trans (by simp))
    simpa [Sector.normalTax,tr,Fin.sum_univ_succ,one,max_lt_iff,add_assoc] using all
  · have few:=R.valid.2.2.2.2.2.2 tr
    have pair:=R.tax_for P B M auto size identity {0,2} 1 (by decide) (by
      intro t ht
      have atMost (i j : Fin 3) (missing : R.model.deep i.val ∉ nodes t)
          (pair : ∀ z ∈ ({0,2}:Finset (Fin 3)), z=i ∨ z=j) :
          (({0,2}:Finset (Fin 3)).filter (fun i=>R.model.deep i.val∈nodes t)).card ≤ 1 := by
        have sub : (({0,2}:Finset (Fin 3)).filter (fun i=>R.model.deep i.val∈nodes t)) ⊆ {j} := by
          intro z hz
          obtain ⟨member,atNode⟩ := Finset.mem_filter.mp hz
          rcases pair z member with rfl|rfl
          · exact (missing atNode).elim
          · exact Finset.mem_singleton_self _
        exact (Finset.card_le_card sub).trans_eq (Finset.card_singleton _)
      rcases few t ht with a|b
      · exact atMost 0 2 a (by simp only [Finset.mem_insert,Finset.mem_singleton,imp_self,implies_true])
      · exact atMost 2 0 b (by
          intro z hz
          simpa only [Finset.mem_insert,Finset.mem_singleton,or_comm] using hz))
    simpa [Sector.normalTax,tr,one,max_lt_iff] using pair

theorem SectorRoute.ear_positions (R : SectorRoute D Q W L) (P : ShellPatch (positiveOwners d) Q D.labels.1)
    (ten : P.size=10) (A : Full D Q v o) (auto : Autonomous d mark r D.labels Q)
    (M : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ)) (none : ∀t∈D.labels.1,¬t⊆positiveOwners d)
    (e : Family) (_source : R.row.word=word e)
    (g : ∀ j : Shell,W.g (pose R.route R.flip R.start j)=(word e).getD j.val 0)
    (valid : ∀j k : Shell,DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Annulus.HighPatch.forbidden (fun j : Shell=>(word e).getD j.val 0) j k →
      DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Annulus.HighPatch.forbidden W.g (pose R.route R.flip R.start j) (pose R.route R.flip R.start k)) :
    ∀j∈R.model.peaks,0<(word e).getD j.val 0 ∧
      ¬DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Annulus.HighPatch.forbidden (fun k : Shell=>(word e).getD k.val 0) (j-1) (j+1) := by
  intro j mem
  obtain ⟨num,t,ht,first,last⟩:=R.valid.2.2.1 j mem
  let xy:=pose R.route R.flip R.start
  have eq:=local_degree P ten A auto W none (xy j)
  have inQ : v (W.perm (xy j))∈Q := (Finset.mem_filter.mp
    (A.labels.2.1 ▸ Finset.mem_image_of_mem v (Finset.mem_univ _))).1
  have minimum := (original_degree D (Finset.disjoint_left.mp auto.nonowners inQ)).1
  have inc := (R.incidence (shell13 j)).symm.trans num
  rw [R.shell_label] at inc
  rw [inc,g] at eq
  refine ⟨by omega,?_⟩
  intro forbidden
  have ne : ∀j : Shell, shell13 (j-1)≠shell13 (j+1) := by decide
  have edge:=adjacent_of_face (R.trueFace ht) (R.relabel.injective.ne (ne j))
      (Finset.mem_map.mpr ⟨_,first,rfl⟩) (Finset.mem_map.mpr ⟨_,last,rfl⟩)
  rw [R.shell_label,R.shell_label] at edge
  exact DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Annulus.HighPatch.forbidden_edge W M cap edge (valid _ _ forbidden)
end
end DiskCovering.N29.Lower.B16.K10.Classification.SixteenRingCore.TenJoint.Annulus.Grouped
