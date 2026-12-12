module

public import DiskCovering.N29.Lower.B15.Four.MaskAngles

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tariff.Mask
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum FaceSet Orientation PhysicalDiagram Rim ShellPatch diskEdges ownerShell positiveOwners tripleArea)
open DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen (count)
open DiskCovering.N29.Lower.Classification.OwnerAnnulus (Index)
open K10.Classification.OwnerAnnulus.Fifteen.Ten (inside outside)
open DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Ten (S)
open DiskCovering.N29.Lower.Classification.OriginalArea DiskCovering.N29.Lower.B15.Classification.AnnularPrice.Cluster DiskCovering.N29.Lower.Classification.AnnularPrice.Cluster Index.Domain.Witness B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord DiskCovering.N29.Lower.B15.Classification.Eighteen.Chord
open scoped Classical BigOperators
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {G : FaceSet 14}

theorem local_cost (B : Embedded D Q G) (P : ShellPatch (positiveOwners d) Q D.labels.1)
    (A : Autonomous d mark r D.labels Q) (M : CappedMinimum 29 n r d) (hu : r≤(Root.cap:ℝ))
    (T : Orientation D.labels) (pos : ∀ f,0<tripleArea d (T.val f)) (cycle : DiskCovering.N29.Lower.B15.Classification.AnnularPrice.Cluster.Frame P.size)
    (C : Finset (Fin 14)) (take : C⊆deepLabels) {f : Finset (Fin 14)} (fm : f∈G) (valid : validFace G C f) :
    let F:=f.image B.site
    pay T F+(∑ h∈slots P F,pay T (outerFace P h))+
      66/100*(∑ z∈f∩C,DiskCovering.N29.Lower.Classification.OriginalAngles.corner d F (B.site z))≤(roof G C f:ℝ):=by
  let F:=f.image B.site
  let S:=f∩C
  let angle:=fun z=>DiskCovering.N29.Lower.Classification.OriginalAngles.corner d F (B.site z)
  have count : (slots P F).card≤boundary G f:=slot_bound P cycle B.site B.faces f
  have cR : ((slots P F).card:ℝ)≤(boundary G f:ℝ):=by exact_mod_cast count
  change pay T F+_+66/100*(∑ z∈S,angle z)≤_
  by_cases zero : num C f=0
  · have empty : S=∅:=Finset.card_eq_zero.mp zero
    rw [empty,Finset.sum_empty,mul_zero,add_zero]
    have h:=cluster_cost P A M hu T pos cycle F (member B fm)
    simp only [roof,ite_eq_left zero,Rat.cast_add,Rat.cast_mul,Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat]
    norm_num [DiskCovering.N29.Lower.Classification.AnnularPrice.clusterUnit] at h
    linarith only [h,cR]
  have nz : 0<num C f:=Nat.pos_of_ne_zero zero
  have b1:=valid.1 nz
  have core:=joint B M hu T pos fm C nz
  change DiskCovering.N29.Lower.Classification.OriginalArea.area T d F+66/100*(∑ z∈S,angle z)≤_ at core
  rw [pay_eq B A T fm]
  change DiskCovering.N29.Lower.Classification.OriginalArea.area T d F+(∑ h∈slots P F,pay T (outerFace P h))+
    66/100*(∑ z∈S,angle z)≤_
  by_cases empty : (slots P F).card=0
  · rw [Finset.card_eq_zero.mp empty,Finset.sum_empty,add_zero]
    by_cases one : boundary G f=1
    · have cnt : num C f=1:=by have:=valid.2 one;omega
      rw [ite_eq_left cnt] at core
      simp only [roof,ite_eq_right zero,ite_eq_left one,Rat.cast_div,Rat.cast_ofNat]
      linarith only [core]
    · by_cases oneCorner : num C f=1
      · simpa [roof,zero,one,oneCorner] using core
      · by_cases twoCorners : num C f=2
        · simpa [roof,zero,one,oneCorner,twoCorners] using core
        · simpa [roof,zero,one,oneCorner,twoCorners] using core
  · have one : boundary G f=1:=by omega
    have cnt : num C f=1:=by have:=valid.2 one;omega
    obtain ⟨z,eq⟩:=Finset.card_eq_one.mp (show S.card=1 from cnt)
    obtain ⟨h,hid⟩:=Finset.card_eq_one.mp (show (slots P F).card=1 by omega)
    have zc : z∈S:=eq.symm ▸ Finset.mem_singleton_self _
    obtain ⟨zf,chosen⟩:=Finset.mem_inter.mp zc
    have deep:=deepPoint B take chosen
    have inside : P.inside h=F:=(Finset.mem_filter.mp (hid.symm ▸ Finset.mem_singleton_self h : h∈slots P F)).2
    have outside (k : Fin P.size) : B.site z≠P.vertices k:=by
      intro e
      apply (Finset.mem_sdiff.mp deep).2
      rw [e]
      change P.vertices k∈ownerShell Q (positiveOwners d) (diskEdges D.labels.1)
      rw [←P.vertex_set]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ k)
    have zm : B.site z∈P.inside h:=inside.symm ▸ Finset.mem_image_of_mem B.site zf
    have paid:=DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tariff.Paired119.actual P A M hu T pos cycle h zm (outside h) (outside _)
    rw [inside] at paid
    simp only [roof,ite_eq_right zero,ite_eq_left one,eq,hid,Finset.sum_singleton,Rat.cast_div,Rat.cast_ofNat]
    dsimp only [angle]
    linarith only [paid]

end DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tariff.Mask
