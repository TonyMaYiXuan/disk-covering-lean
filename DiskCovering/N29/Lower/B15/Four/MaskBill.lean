module

public import DiskCovering.N29.Lower.B15.Four.MaskLocal

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tariff.Mask
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum FaceSet Orientation PhysicalDiagram Rim ShellPatch positiveOwners tripleArea)
open DiskCovering.N29.Lower.Classification.OwnerAnnulus (Index)
open DiskCovering.N29.Lower.Classification.OriginalArea DiskCovering.N29.Lower.B15.Classification.AnnularPrice.Cluster DiskCovering.N29.Lower.Classification.AnnularPrice.Cluster Index.Domain.Witness B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord DiskCovering.N29.Lower.B15.Classification.Eighteen.Chord
open scoped Classical BigOperators
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {G : FaceSet 14}

theorem full_angle (B : Embedded D Q G) (A : Autonomous d mark r D.labels Q) (M : CappedMinimum 29 n r d)
    (all : Q∪positiveOwners d=Finset.univ) {z : Fin 14} (deep : B.site z∈deepSet D Q) :
    (∑ f∈G,if z∈f then DiskCovering.N29.Lower.Classification.OriginalAngles.corner d (f.image B.site) (B.site z) else 0)=2*Real.pi:=by
  have no : B.site z∉positiveOwners d:=Finset.disjoint_left.mp A.nonowners (Finset.mem_sdiff.mp deep).1
  have block : (central D Q).filter (fun f=>B.site z∈f)=D.labels.1.filter (fun f=>B.site z∈f):=by
    apply Finset.eq_of_subset_of_card_le
    · intro f m;obtain ⟨fm,zm⟩:=Finset.mem_filter.mp m;exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp fm).1,zm⟩
    · rw [(original_degree D no).2,(block_degree D A all deep).2]
  have iff (f : Finset (Fin 14)) : B.site z∈f.image B.site ↔ z∈f:=by
    constructor
    · intro h;obtain ⟨x,xm,e⟩:=Finset.mem_image.mp h;exact B.site.injective e ▸ xm
    · exact Finset.mem_image_of_mem _
  have h:=DiskCovering.N29.Lower.Classification.OriginalAngles.star D M (B.site z) no
  rw [←block,Finset.sum_filter,←B.faces,Finset.sum_image (Finset.image_injective B.site.injective).injOn] at h
  simpa only [iff] using h

theorem bound (B : Embedded D Q G) (P : ShellPatch (positiveOwners d) Q D.labels.1)
    (A : Autonomous d mark r D.labels Q) (M : CappedMinimum 29 n r d) (hu : r≤(Root.cap:ℝ))
    (T : Orientation D.labels) (pos : ∀ f,0<tripleArea d (T.val f)) (cycle : DiskCovering.N29.Lower.B15.Classification.AnnularPrice.Cluster.Frame P.size)
    (all : Q∪positiveOwners d=Finset.univ) {C : Finset (Fin 14)} (take : C⊆deepLabels)
    (valid : ∀ f∈G,validFace G C f) :
    (∑ f∈central D Q,pay T f)+(∑ i,pay T (outerFace P i))+
      (66/100)*(C.card:ℝ)*(2*Real.pi)≤(∑ f∈G,(roof G C f:ℝ)):=by
  let angle:=fun (f : Finset (Fin 14)) (z : Fin 14)=>DiskCovering.N29.Lower.Classification.OriginalAngles.corner d (f.image B.site) (B.site z)
  have one (f : Finset (Fin 14)) :
      (∑ z∈f∩C,angle f z)=∑ z∈C,if z∈f then angle f z else 0:=by
    have eq : f∩C=C.filter (fun z=>z∈f):=by ext z;simp [and_comm]
    rw [eq,Finset.sum_filter]
  have fee : (∑ f∈G,66/100*(∑ z∈f∩C,angle f z))=(66/100)*(C.card:ℝ)*(2*Real.pi):=by
    simp_rw [one]
    rw [←Finset.mul_sum,Finset.sum_comm]
    have inner (z) (zm : z∈C) : (∑ f∈G,if z∈f then angle f z else 0)=2*Real.pi:=
      full_angle B A M all (deepPoint B take zm)
    rw [Finset.sum_congr rfl inner,Finset.sum_const,nsmul_eq_mul]
    ring
  have slot : (∑ f∈central D Q,∑ i∈slots P f,pay T (outerFace P i))=∑ i,pay T (outerFace P i):=
    Finset.sum_fiberwise_of_maps_to (fun i (_ : i∈(Finset.univ : Finset (Fin P.size)))=>P.inside_mem i) _
  have h:=Finset.sum_le_sum (s:=G) (fun f fm=>local_cost B P A M hu T pos cycle C take fm (valid f fm))
  change (∑ f∈G,((pay T (f.image B.site)+_)+66/100*(∑ z∈f∩C,angle f z)))≤_ at h
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,fee] at h
  rw [←slot,←B.faces,Finset.sum_image (Finset.image_injective B.site.injective).injOn,
    Finset.sum_image (Finset.image_injective B.site.injective).injOn]
  exact h

end DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tariff.Mask
