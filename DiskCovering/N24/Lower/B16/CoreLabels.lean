module

public import DiskCovering.N24.Lower.B16.ActualAnnulus
public import DiskCovering.N24.Lower.B13.CoreExtension

@[expose] public section

namespace DiskCovering.N24.Lower.B16.CoreLabels
open DiskCovering.N24.Lower.Minimality (comparisonRadius)
open DiskCovering.Geometry.Basic (cross)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation DiskCovering.Geometry.FiniteComplex.FiniteBoundaryIntegral B13.CoreExtension

def shellEdge (i : Fin 7) : Edge (Fin 8) := (Fin.castAdd 1 i,Fin.castAdd 1 (finRotate 7 i))
def sevenRim : Finset (Edge (Fin 8)) := Finset.univ.image shellEdge

open scoped Classical BigOperators
noncomputable section

variable {R : ℝ} (D : RadialStrictVoronoiCover 24 R) (C : ActualAnnulus D)

structure Labels where
  site : Fin 8 ↪ Fin D.m
  image : Finset.univ.image site=originalBlock C.root
  shell : ∀ i : Fin 7,∃ j : Fin C.rim.size,j.val=i.val ∧ site (Fin.castAdd 1 i)=C.rim.vertex j
  deep : ∀ i : Fin 1,site (Fin.natAdd 7 i)∈deepSites D.center

theorem labels (_hu : R≤comparisonRadius) (hb : D.B=16) (hm : D.m=24) : Nonempty (Labels D C) := by
  have seven:=C.size
  have dim : (deepSites D.center).card=1 := by rw [C.unique_deep]; simp
  have Q:=C.all_interior
  let s (i : Fin 7) := C.rim.vertex (Fin.cast seven.symm i)
  let eqv := (Finset.equivFinOfCardEq dim).symm
  let t (j : Fin 1) : Fin D.m := (eqv j).val
  have shell (i : Fin 7) : s i∈originalBlock C.root∩shellSites D.center := C.rim.vertex_mem _
  have deep (j : Fin 1) : t j∈deepSites D.center := (eqv j).property
  have sep (i : Fin 7) (j : Fin 1) : s i≠t j := fun e=>
    (Finset.mem_sdiff.mp (deep j)).2 (e ▸ (Finset.mem_inter.mp (shell i)).2)
  let atSite : Fin 8 → Fin D.m := fun i => Fin.addCases (m := 7) (n := 1) s t i
  have inj : Function.Injective atSite := by
    intro i
    refine Fin.addCases (m := 7) (n := 1) ?_ ?_ i
    · intro a j; refine Fin.addCases (m := 7) (n := 1) ?_ ?_ j
      · intro b eq
        have k:=C.rim.vertex.injective (show s a=s b from by simpa [atSite] using eq)
        exact congrArg (Fin.castAdd 1) (Fin.cast_injective _ k)
      · intro b eq; exact False.elim (sep a b (by simpa [atSite] using eq))
    · intro a j; refine Fin.addCases (m := 7) (n := 1) ?_ ?_ j
      · intro b eq; exact False.elim (sep b a (by simpa [atSite] using eq.symm))
      · intro b eq
        have k:=eqv.injective (Subtype.ext (show t a=t b from by simpa [atSite] using eq))
        exact congrArg (Fin.natAdd 7) k
  let emb : Fin 8 ↪ Fin D.m:=⟨atSite,inj⟩
  have img : Finset.univ.image emb=originalBlock C.root := by
    apply Finset.eq_of_subset_of_card_le
    · intro j hj
      obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hj
      refine Fin.addCases (m := 7) (n := 1) ?_ ?_ i
      · intro k; simpa [emb,atSite] using (Finset.mem_inter.mp (shell k)).1
      · intro k; have h : t k∈interiorSites D.center := (Finset.mem_sdiff.mp (deep k)).1
        rw [←Q] at h
        simpa [emb,atSite] using h
    · have H:=(Energy.Analytic.RadialStrictVoronoiCover.boundary_add_interior D)
      change D.B+(interiorSites D.center).card=D.m at H
      rw [Q,Finset.card_image_of_injective _ emb.injective,Finset.card_univ,Fintype.card_fin]
      omega
  refine ⟨⟨emb,img,fun i=>⟨Fin.cast seven.symm i,rfl,by simp [emb,atSite,s]⟩,?_⟩⟩
  intro i
  simpa [emb, atSite, Fin.addCases_right] using deep i

variable (L : Labels D C)

def index := Function.invFun L.site
theorem inverse (i : Fin 8) : index D C L (L.site i)=i :=
  Function.leftInverse_invFun L.site.injective i
theorem recover {j : Fin D.m} (hj : j∈originalBlock C.root) : L.site (index D C L j)=j := by
  rw [←L.image] at hj
  obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hj
  rw [inverse]

def code (e : Fin D.m×Fin D.m) := (index D C L e.1,index D C L e.2)
def decode (e : Fin 8×Fin 8) := (L.site e.1,L.site e.2)
def directed (f : VoronoiFace D.center) := directedEdges (positiveTriangle f)
def encoded (f : VoronoiFace D.center) := (directed D f).image (code D C L)
def original : Finset (VoronoiFace D.center) := DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.faces D.center (originalBlock C.root)
def family : Family (Fin 8) := (original D C).image (encoded D C L)

private theorem ends {f : VoronoiFace D.center} (hf : f∈original D C) {e : Fin D.m×Fin D.m}
    (he : e∈directed D f) : e.1∈originalBlock C.root ∧ e.2∈originalBlock C.root := by
  obtain ⟨_,_,a,b,_⟩:=directed_edge_owners D.normalizedCover f he
  exact ⟨(Finset.mem_filter.mp hf).2 a,(Finset.mem_filter.mp hf).2 b⟩

theorem decoded {f : VoronoiFace D.center} (hf : f∈original D C) {e}
    (he : e∈directed D f) : decode D C L (code D C L e)=e := by
  obtain ⟨a,b⟩:=ends D C hf he
  exact Prod.ext (recover D C L a) (recover D C L b)

theorem encoded_iff {f : VoronoiFace D.center} (hf : f∈original D C) (e : Fin 8×Fin 8) :
    e∈encoded D C L f ↔ decode D C L e∈directed D f := by
  constructor
  · intro he
    obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp he
    rwa [decoded D C L hf hq]
  · intro h
    exact Finset.mem_image.mpr ⟨_,h,Prod.ext (inverse D C L _) (inverse D C L _)⟩

private theorem coded_unique {f g : VoronoiFace D.center} (hf : f∈original D C)
    (hg : g∈original D C) {e} (ef : e∈encoded D C L f) (eg : e∈encoded D C L g) : f=g :=
  directed_edge_unique D.normalizedCover f g _ ((encoded_iff D C L hf e).mp ef) ((encoded_iff D C L hg e).mp eg)

theorem injOn : Set.InjOn (encoded D C L) (original D C : Set _) := by
  intro f hf g hg eq
  let t:=positiveTriangle f
  let e:=(t.a,t.b)
  have he : code D C L e∈encoded D C L f := Finset.mem_image_of_mem _ (Finset.mem_insert_self _ _)
  exact coded_unique D C L hf hg he (eq ▸ he)

theorem family_card (_hu : R≤comparisonRadius) (_hb : D.B=16) (_hm : D.m=24) :
    (family D C L).card=7 := by
  have G:=C.face_count
  rw [family,Finset.card_image_of_injOn (injOn D C L)]
  have e : (original D C).image Subtype.val=DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets D.center (originalBlock C.root) := by
    ext t
    constructor
    · intro ht
      obtain ⟨f,hf,rfl⟩:=Finset.mem_image.mp ht
      exact Finset.mem_filter.mpr ⟨f.property,(Finset.mem_filter.mp hf).2⟩
    · intro ht
      obtain ⟨isF,subset⟩:=Finset.mem_filter.mp ht
      exact Finset.mem_image.mpr ⟨⟨_,isF⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,subset⟩,rfl⟩
  rwa [←e,Finset.card_image_of_injective _ Subtype.val_injective] at G

def realization : Realization (List.finRange 8) (family D C L) where
  point i := D.center (L.site i)
  positive := by
    intro t ht
    obtain ⟨f,hf,rfl⟩:=Finset.mem_image.mp ht
    rw [encoded,Finset.sum_image (by
      intro a ha b hb e
      exact (decoded D C L hf ha).symm.trans ((congrArg (decode D C L) e).trans (decoded D C L hf hb)))]
    have eq (e) (he : e∈directed D f) : cross (D.center (L.site (code D C L e).1)) (D.center (L.site (code D C L e).2)) =
        cross (D.center e.1) (D.center e.2) := by
      rw [show L.site (code D C L e).1=e.1 from congrArg Prod.fst (decoded D C L hf he),
        show L.site (code D C L e).2=e.2 from congrArg Prod.snd (decoded D C L hf he)]
    rw [Finset.sum_congr rfl eq]
    exact directed_area_positive D.normalizedCover f
  unique := by
    intro t ht u hu e et eu
    obtain ⟨f,hf,rfl⟩:=Finset.mem_image.mp ht
    obtain ⟨g,hg,rfl⟩:=Finset.mem_image.mp hu
    exact congrArg _ (coded_unique D C L hf hg et eu)
  vertices := fun _ _ e _=>⟨List.mem_finRange e.1,List.mem_finRange e.2⟩
  cyclic := by
    intro t ht e he
    obtain ⟨f,hf,rfl⟩:=Finset.mem_image.mp ht
    let s:=positiveTriangle f
    let a:=index D C L s.a
    let b:=index D C L s.b
    let c:=index D C L s.c
    have shape : encoded D C L f={(a,b),(b,c),(c,a)} := by
      simp [encoded,directed,s,code,DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.directedEdges,a,b,c]
    have real := positiveTriangle_valid D.normalizedCover f
    have build (i j : Fin D.m) (hi : i∈f.val) (hj : j∈f.val) (ne : i≠j) :
        index D C L i≠index D C L j := by
      intro eq
      have hp:=(Finset.mem_filter.mp hf).2
      exact ne ((recover D C L (hp hi)).symm.trans ((congrArg L.site eq).trans (recover D C L (hp hj))))
    have va : s.a∈f.val := by rw [←positiveTriangle_vertices f]; exact Finset.mem_insert_self _ _
    have vb : s.b∈f.val := by rw [←positiveTriangle_vertices f]; simp [s,DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices]
    have vc : s.c∈f.val := by rw [←positiveTriangle_vertices f]; simp [s,DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices]
    have ab : a≠b := build _ _ va vb real.1.1
    have bc : b≠c := build _ _ vb vc real.2.1.1
    have ca : c≠a := build _ _ vc va real.2.2.1
    rw [shape] at he ⊢
    simp only [Finset.mem_insert,Finset.mem_singleton] at he
    rcases he with rfl|rfl|rfl
    · exact ⟨c,List.mem_finRange _,ab,ca.symm,bc,rfl⟩
    · exact ⟨a,List.mem_finRange _,bc,ab.symm,ca,by ext i; simp [triangle]; tauto⟩
    · exact ⟨b,List.mem_finRange _,ca,bc.symm,ab,by ext i; simp [triangle]; tauto⟩

theorem edges_iff (z : Edge (Fin 8)) : z∈edges (family D C L) ↔
    decode D C L z∈allEdges (original D C) (directed D) := by
  constructor
  · intro h
    obtain ⟨f,hf,he⟩:=Finset.mem_biUnion.mp h
    obtain ⟨g,hg,rfl⟩:=Finset.mem_image.mp hf
    exact Finset.mem_biUnion.mpr ⟨g,hg,(encoded_iff D C L hg z).mp he⟩
  · intro h
    obtain ⟨f,hf,he⟩:=Finset.mem_biUnion.mp h
    exact Finset.mem_biUnion.mpr ⟨_,Finset.mem_image_of_mem _ hf,(encoded_iff D C L hf z).mpr he⟩

theorem rim_iff (z : Edge (Fin 8)) : z∈B13.CoreExtension.rim (family D C L) ↔
    decode D C L z∈DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.rim D.center (originalBlock C.root) := by
  change (z∈(edges (family D C L)).filter _) ↔ (_∈(allEdges (original D C) (directed D)).filter _)
  simp only [Finset.mem_filter]
  have es := edges_iff D C L z
  have rev := edges_iff D C L z.swap
  exact and_congr es (not_congr rev)

theorem shell_cast (seven : C.rim.size=7) (i : Fin 7) :
    L.site (Fin.castAdd 1 i)=C.rim.vertex (Fin.cast seven.symm i) := by
  obtain ⟨j,hj,hsite⟩:=L.shell i
  exact hsite.trans (congrArg C.rim.vertex (Fin.ext hj))

theorem transport_step (seven : C.rim.size=7) (i : Fin 7) :
    Fin.cast seven.symm (finRotate 7 i)=finRotate C.rim.size (Fin.cast seven.symm i) := by
  apply Fin.ext
  simp only [Fin.val_cast,DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val,seven]

theorem rim_eq (_hu : R≤comparisonRadius) (_hb : D.B=16) (_hm : D.m=24) :
    B13.CoreExtension.rim (family D C L)=sevenRim := by
  have seven := C.size
  have step (i : Fin 7) : decode D C L (shellEdge i) =
      (C.rim.vertex (Fin.cast seven.symm i),C.rim.vertex (finRotate C.rim.size (Fin.cast seven.symm i))) := by
    exact Prod.ext (shell_cast D C L seven i)
      ((shell_cast D C L seven (finRotate _ i)).trans (congrArg C.rim.vertex (transport_step D C seven i)))
  have inj : Function.Injective (decode D C L) := fun a b eq =>
    Prod.ext (L.site.injective (congrArg Prod.fst eq)) (L.site.injective (congrArg Prod.snd eq))
  ext e
  rw [rim_iff,C.rim.rim_complete]
  constructor
  · intro he
    obtain ⟨j,_,hj⟩:=Finset.mem_image.mp he
    let i:=Fin.cast seven j
    refine Finset.mem_image.mpr ⟨i,Finset.mem_univ _,inj ?_⟩
    simpa [i] using (step i).trans (by simpa [i] using hj)
  · intro he
    obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp he
    exact Finset.mem_image.mpr ⟨_,Finset.mem_univ _,(step i).symm⟩

end
end DiskCovering.N24.Lower.B16.CoreLabels
