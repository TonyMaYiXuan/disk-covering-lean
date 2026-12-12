module

public import DiskCovering.N24.Lower.B13.Decorated
public import Mathlib.Data.Multiset.Bind
meta import DiskCovering.N24.Lower.B13.Decorated

@[expose] public section

namespace DiskCovering.N24.Lower.B13.FaceTransport
open DiskCovering.N24.Lower.Minimality (comparisonRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N24.Lower.B13.CoreLabels DiskCovering.N24.Lower.B13.CoreBounds DiskCovering.N24.Lower.B13.CoreDirectory DiskCovering.N24.Lower.B13.CoreExtension DiskCovering.N24.Lower.B13.AnnularLedger DiskCovering.N24.Lower.B13.DecorationChecks DiskCovering.N24.Lower.B13.Decorated
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open scoped BigOperators

def single (i : Fin 9) : Finset (Fin 11) := {Fin.castAdd 2 i}
def pair (i : Fin 9) : Finset (Fin 11) := {Fin.castAdd 2 i,Fin.castAdd 2 (finRotate 9 i)}

def census (j : Fin 14) : Multiset (Finset (Fin 11)) :=
  ((Finset.univ : Finset (Fin 9)).val.bind (fun i=>Multiset.replicate (DiskCovering.N24.Lower.B13.DualShapes.fan j i) (single i))) +
  (Finset.univ : Finset (Fin 9)).val.map pair + (DiskCovering.N24.Lower.B13.DualShapes.central j).val

theorem census_checked : ∀ j : Fin 14,
    (Finset.univ : Finset (Fin 33)).val.map (DiskCovering.N24.Lower.B13.DualShapes.tag j)=census j := by native_decide

private theorem canonical_sum (j : Fin 14) (p : Finset (Fin 11)→ℕ) :
    (∑ q,p (DiskCovering.N24.Lower.B13.DualShapes.tag j q))=
      (∑ i : Fin 9,DiskCovering.N24.Lower.B13.DualShapes.fan j i*p (single i))+(∑ i : Fin 9,p (pair i))+
      ∑ t∈DiskCovering.N24.Lower.B13.DualShapes.central j,p t := by
  have H:=congrArg (fun s : Multiset (Finset (Fin 11))=>(s.map p).sum) (census_checked j)
  simpa only [census,Multiset.map_add,Multiset.sum_add,Multiset.map_bind,Multiset.sum_bind,
    Multiset.map_replicate,Multiset.sum_replicate,nsmul_eq_mul,Multiset.map_map,
    Function.comp_apply,Finset.sum_eq_multiset_sum,Nat.cast_id] using H

def focal (t : Fin 36) (i : Fin 9) : Fin 9 :=
  if t.val/18=0 then shellAct t i else shellAct t (finRotate 9 i)

theorem focal_bijective (t : Fin 36) : Function.Bijective (focal t) := by
  apply Finite.injective_iff_bijective.mp
  by_cases eq : t.val/18=0
  · intro a b h
    exact shell_injective t (by simpa only [focal, ite_eq_left eq] using h)
  · intro a b h
    apply (finRotate 9).injective
    exact shell_injective t (by simpa only [focal, ite_eq_right eq] using h)

theorem edge_transport (t : Fin 36) (i : Fin 9) :
    pair (focal t i)=(pair i).image (act t) := by
  simp only [pair,Finset.image_insert,Finset.image_singleton,act_shell]
  by_cases eq : t.val/18=0
  · have h : finRotate 9 (shellAct t i)=shellAct t (finRotate 9 i) := by
      apply Fin.ext
      simp only [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val,shellAct,eq,ite_true]; omega
    simp only [focal,ite_eq_left eq,h]
  · have h : finRotate 9 (shellAct t (finRotate 9 i))=shellAct t i := by
      apply Fin.ext
      simp only [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val,shellAct,ite_eq_right eq]
      have := i.isLt
      have := Nat.mod_lt (t.val/2) (by decide : 0<9)
      omega
    simp only [focal,ite_eq_right eq,h,Finset.pair_comm]

open scoped Classical
noncomputable section
variable {R : ℝ} (D : RadialStrictVoronoiCover 24 R) (C : DiskCovering.N24.Lower.B13.Central.Patch D) (L : Labels D C)

def physicalTag (t : Fin 36) (f : VoronoiFace D.center) : Finset (Fin 11) :=
  Finset.univ.filter (fun v=>L.site (act t v)∈f.val)

theorem restored (t : Fin 36) (f : VoronoiFace D.center) :
    (physicalTag D C L t f).image (act t)=onFace D C L f := by
  ext v
  constructor
  · intro hv
    obtain ⟨w,hw,rfl⟩:=Finset.mem_image.mp hv
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hw).2⟩
  · intro hv
    obtain ⟨w,rfl⟩:=Finite.surjective_of_injective (act_injective t) v
    exact Finset.mem_image.mpr ⟨_,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hv).2⟩,rfl⟩

private theorem original_tags (t : Fin 36) (j : Fin 14)
    (core : (original D C).image (onFace D C L)=(DiskCovering.N24.Lower.B13.DualShapes.central j).image (fun f=>f.image (act t))) :
    (original D C).image (physicalTag D C L t)=DiskCovering.N24.Lower.B13.DualShapes.central j := by
  apply Finset.image_injective (Finset.image_injective (act_injective t))
  rw [Finset.image_image]
  simpa only [Function.comp_def,restored] using core

private theorem original_inj (t : Fin 36) : Set.InjOn (physicalTag D C L t) (original D C : Set _) := by
  intro f hf g hg e
  apply face_injective D C L hf hg
  rw [←restored D C L t,←restored D C L t,e]

private theorem outer_tag (t : Fin 36) (i : Fin 9) (q : Fin D.B)
    (eq : B14.M23Ledger.third D q=L.site (Fin.castAdd 2 (shellAct t i))) :
    physicalTag D C L t (B14.M23Ledger.outer D q)=single i := by
  ext v
  simp only [physicalTag,single,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
  rw [nonowner_at_outer D (originalBlock_subset C.root (site_mem D C L _)),eq,←act_shell]
  exact ⟨fun h=>(act_injective t (L.site.injective h)).symm,fun h=>by rw [h]⟩

private theorem rim_tag (nine : C.rim.size=9) (t : Fin 36) (i : Fin 9) :
    physicalTag D C L t (C.rim.outsideFace (Fin.cast nine.symm (focal t i)))=pair i := by
  apply Finset.image_injective (act_injective t)
  rw [restored,←edge_transport]
  let w:=focal t i
  let k:=Fin.cast nine.symm w
  have a:=shell_cast D C L nine w
  have b:=shell_cast D C L nine (finRotate 9 w)
  rw [transport_step D C nine w] at b
  ext v
  simp only [onFace,Finset.mem_filter,Finset.mem_univ,true_and,pair,Finset.mem_insert,Finset.mem_singleton]
  change L.site v∈(C.rim.outsideFace k).val ↔ _
  rw [nonowner_at_rim D C (originalBlock_subset C.root (site_mem D C L _)),←a,←b]
  simp only [EmbeddingLike.apply_eq_iff_eq, w]

theorem actual_sum (hu : R≤comparisonRadius) (hb : D.B=13) (hm : D.m=24) (t : Fin 36) (j : Fin 14)
    (core : (original D C).image (onFace D C L)=(DiskCovering.N24.Lower.B13.DualShapes.central j).image (fun f=>f.image (act t)))
    (fansEq : ∀ i : Fin 9,(fans D C L (shellAct t i)).card=DiskCovering.N24.Lower.B13.DualShapes.fan j i)
    (p : Finset (Fin 11)→ℕ) :
    (∑ f : VoronoiFace D.center,p (physicalTag D C L t f))=(∑ q : Fin 33,p (DiskCovering.N24.Lower.B13.DualShapes.tag j q)) := by
  have nine:=(DiskCovering.N24.Lower.B13.Central.nine_shells D hu hb hm C).1
  let slot : Fin 9 ≃ Fin C.rim.size := (Equiv.ofBijective (focal t) (focal_bijective t)).trans (finCongr nine.symm)
  have rim : (∑ k : Fin C.rim.size,p (physicalTag D C L t (C.rim.outsideFace k)))=∑ i : Fin 9,p (pair i) := by
    rw [←Equiv.sum_comp slot (fun k=>p (physicalTag D C L t (C.rim.outsideFace k)))]
    exact Finset.sum_congr rfl (fun i _=>congrArg p (rim_tag D C L nine t i))
  have pick (q : Fin D.B) : ∃ i : Fin 9,B14.M23Ledger.third D q=L.site (Fin.castAdd 2 (shellAct t i)) := by
    obtain ⟨k,hk⟩:=has_index D C L hu hb hm q
    obtain ⟨i,hi⟩:=Finite.surjective_of_injective (shell_injective t) k
    exact ⟨i,hi.symm ▸ hk⟩
  let s (q : Fin D.B):=Classical.choose (pick q)
  have hsite q : B14.M23Ledger.third D q=L.site (Fin.castAdd 2 (shellAct t (s q))) := Classical.choose_spec (pick q)
  have same (i : Fin 9) : Finset.univ.filter (fun q=>s q=i)=fans D C L (shellAct t i) := by
    ext q
    simp only [fans,Finset.mem_filter,Finset.mem_univ,true_and]
    rw [hsite]
    constructor
    · rintro rfl; rfl
    · intro h
      exact (shell_injective t) (Fin.ext (congrArg (fun k : Fin 11 => k.val) (L.site.injective h)))
  have out : (∑ q : Fin D.B,p (physicalTag D C L t (B14.M23Ledger.outer D q)))=
      ∑ i : Fin 9,DiskCovering.N24.Lower.B13.DualShapes.fan j i*p (single i) := by
    have point q:=outer_tag D C L t (s q) q (hsite q)
    simp_rw [point]
    rw [←Finset.sum_fiberwise_of_maps_to' (s:=Finset.univ) (t:=Finset.univ) (g:=s)
      (fun _ _=>Finset.mem_univ _) (fun i=>p (single i))]
    simp only [Finset.sum_const,nsmul_eq_mul,same,fansEq,Nat.cast_id]
  have center : (∑ f∈original D C,p (physicalTag D C L t f))=∑ S∈DiskCovering.N24.Lower.B13.DualShapes.central j,p S := by
    rw [←original_tags D C L t j core,Finset.sum_image]
    exact original_inj D C L t
  rw [canonical_sum,partition_sum D C L hu hb hm,rim,out,center]

/-- Repeated owner-only names are free on each face. Matching the original
nonowner tag on all 33 genuine faces suffices for the priced angle ledger. -/
theorem aligned (hu : R≤comparisonRadius) (hb : D.B=13) (hm : D.m=24) :
    ∃ j : Fin 14,∃ t : Fin 36,∃ e : Fin 33 ≃ VoronoiFace D.center,
      ∀ q v,L.site (act t v)∈(e q).val ↔ v∈DiskCovering.N24.Lower.B13.DualShapes.tag j q := by
  obtain ⟨j,t,core,fan⟩:=DiskCovering.N24.Lower.B13.Decorated.actual D C L hu hb hm
  have size (S : Finset (Fin 11)) : Fintype.card {q : Fin 33 // DiskCovering.N24.Lower.B13.DualShapes.tag j q=S}=
      Fintype.card {f : VoronoiFace D.center // physicalTag D C L t f=S} := by
    have h := actual_sum D C L hu hb hm t j core fan (fun w=>if w=S then 1 else 0)
    rw [Fintype.card_subtype,Fintype.card_subtype]
    simpa only [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one,Nat.cast_id] using h.symm
  let m (S : Finset (Fin 11)) := Fintype.equivOfCardEq (size S)
  refine ⟨j,t,Equiv.ofFiberEquiv m,fun q v=>?_⟩
  have eq:=Equiv.ofFiberEquiv_map m q
  have h:=Finset.ext_iff.mp eq v
  simpa only [physicalTag,Finset.mem_filter,Finset.mem_univ,true_and] using h

end
end DiskCovering.N24.Lower.B13.FaceTransport
