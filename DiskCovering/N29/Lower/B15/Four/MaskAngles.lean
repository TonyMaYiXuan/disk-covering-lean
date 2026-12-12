module

public import DiskCovering.N29.Lower.B15.Four.MaskShape

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tariff.Mask
open DiskCovering.N29.Lower.Classification (CappedMinimum FaceSet Orientation PhysicalDiagram Rim tripleArea)
open DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen (count)
open DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Ten (S)
open Geometry.Rod (orient)
open DiskCovering.N29.Lower.Classification.OriginalArea DiskCovering.N29.Lower.B15.Classification.AnnularPrice.Cluster DiskCovering.N29.Lower.Classification.AnnularPrice.Cluster B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen
open scoped Classical BigOperators
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {G : FaceSet 14}

theorem original_area (T : Orientation D.labels) {F : Finset (Fin n)} (fm : F∈D.labels.1) :
    DiskCovering.N29.Lower.Classification.OriginalScaled.value (DiskCovering.N29.Lower.Classification.B17Unit22.OrdinaryFoot.q:ℝ) T d F=DiskCovering.N29.Lower.Classification.OriginalArea.area T d F:=by
  rw [DiskCovering.N29.Lower.Classification.OriginalScaled.value,DiskCovering.N29.Lower.Classification.OriginalArea.raw,DiskCovering.N29.Lower.Classification.OriginalArea.area,dite_eq_left fm,dite_eq_left fm]
  let t:=T.val ⟨F,fm⟩
  change (DiskCovering.N29.Lower.Classification.B17Unit22.OrdinaryFoot.q:ℝ)^2*(orient (d t.1) (d t.2.1) (d t.2.2)/2)=orient _ _ _/2
  rw [show orient (p d t.1) (p d t.2.1) (p d t.2.2)=(DiskCovering.N29.Lower.Classification.B17Unit22.OrdinaryFoot.q:ℝ)^2*orient (d t.1) (d t.2.1) (d t.2.2) from scaled_orient _ _ _]
  ring

theorem joint (B : Embedded D Q G) (M : CappedMinimum 29 n r d) (hu : r≤(Root.cap:ℝ)) (T : Orientation D.labels)
    (pos : ∀ f,0<tripleArea d (T.val f)) {f : Finset (Fin 14)} (fm : f∈G)
    (C : Finset (Fin 14)) (some : 0<num C f) :
    let F:=f.image B.site
    DiskCovering.N29.Lower.Classification.OriginalArea.area T d F+66/100*(∑ z∈f∩C,DiskCovering.N29.Lower.Classification.OriginalAngles.corner d F (B.site z))≤
      (if num C f=1 then (2081/1000:ℝ) else if num C f=2 then 2763/1000 else 3374/1000):=by
  let F:=f.image B.site
  let S:=f∩C
  let angle:=fun z=>DiskCovering.N29.Lower.Classification.OriginalAngles.corner d F (B.site z)
  have full : F∈D.labels.1:=(Finset.mem_filter.mp (member B fm)).1
  have sub : S⊆f:=Finset.inter_subset_left
  have toF (z) (zm : z∈f) : B.site z∈F:=Finset.mem_image_of_mem _ zm
  have count:=three B fm
  have qpos : 0<(DiskCovering.N29.Lower.Classification.B17Unit22.OrdinaryFoot.q:ℝ):=by norm_num [DiskCovering.N29.Lower.Classification.B17Unit22.OrdinaryFoot.q]
  have unit : (DiskCovering.N29.Lower.Classification.B17Unit22.OrdinaryFoot.q:ℝ)*r≤1:=by norm_num [Root.cap] at hu;norm_num [DiskCovering.N29.Lower.Classification.B17Unit22.OrdinaryFoot.q];linarith only [hu]
  have ar:=original_area T full
  change DiskCovering.N29.Lower.Classification.OriginalArea.area T d F+66/100*(∑ z∈S,angle z)≤_
  by_cases one : num C f=1
  · obtain ⟨z,eq⟩:=Finset.card_eq_one.mp (show S.card=1 from one)
    have zm : z∈f:=sub (eq.symm ▸ Finset.mem_singleton_self z)
    have two : (f.erase z).card=2:=by rw [Finset.card_erase_of_mem zm,count]
    obtain ⟨a,b,ab,rest⟩:=Finset.card_eq_two.mp two
    have am:=Finset.mem_erase.mp (show a∈f.erase z by rw [rest];simp)
    have bm:=Finset.mem_erase.mp (show b∈f.erase z by rw [rest];simp)
    have h:=DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tariff.Mesh.physical DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tariff.Repair.one_grid qpos unit M T pos full (toF _ am.2) (toF _ bm.2) (toF _ zm)
      (B.site.injective.ne ab) (B.site.injective.ne am.1) (B.site.injective.ne bm.1)
    rw [ar] at h
    rw [eq,Finset.sum_singleton,ite_eq_left one]
    norm_num [DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tariff.Repair.simplexCaps,Vector.get] at h
    dsimp only [angle]
    linarith only [h]
  by_cases two : num C f=2
  · obtain ⟨a,b,ab,eq⟩:=Finset.card_eq_two.mp (show S.card=2 from two)
    have am : a∈S:=eq.symm ▸ Finset.mem_insert_self _ _
    have bm : b∈S:=eq.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    have miss : ¬f⊆S:=by intro incl;have h:=Finset.card_le_card incl;change f.card≤num C f at h;omega
    obtain ⟨z,zm,nz⟩:=Finset.not_subset.mp miss
    have za : z≠a:=fun h=>nz (h.symm ▸ am)
    have zb : z≠b:=fun h=>nz (h.symm ▸ bm)
    have h:=DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tariff.Mesh.physical DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tariff.Repair.two_grid qpos unit M T pos full (toF _ zm) (toF _ (sub am)) (toF _ (sub bm))
      (B.site.injective.ne za) (B.site.injective.ne zb) (B.site.injective.ne ab)
    rw [ar] at h
    rw [eq,Finset.sum_pair ab,ite_eq_right one,ite_eq_left two]
    norm_num [DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tariff.Repair.simplexCaps,Vector.get] at h
    dsimp only [angle]
    linarith only [h]
  have atMost : num C f≤3:=(Finset.card_le_card sub).trans count.le
  have fc : f.card≤S.card:=by change f.card≤num C f;omega
  have eq : S=f:=Finset.eq_of_subset_of_card_le sub fc
  have face:=DiskCovering.N29.Lower.Classification.OriginalAngles.face D M full
  change (∑ j∈f.image B.site,DiskCovering.N29.Lower.Classification.OriginalAngles.corner d F j)=Real.pi at face
  rw [Finset.sum_image B.site.injective.injOn] at face
  change (∑ z∈f,angle z)=Real.pi at face
  rw [eq,face,ite_eq_right one,ite_eq_right two]
  have cap:=(DiskCovering.N29.Lower.Classification.OriginalScaled.cap qpos unit M T full)
  rw [ar] at cap
  norm_num [faceCap] at cap
  linarith only [cap,Real.pi_lt_d6]

end DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tariff.Mask
