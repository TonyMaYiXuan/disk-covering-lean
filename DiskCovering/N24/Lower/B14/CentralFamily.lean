module

public import DiskCovering.N24.Lower.B14.InnerTerminal
public import DiskCovering.N24.Lower.B13.CoreExtension

@[expose] public section

namespace DiskCovering.N24.Lower.B14.CentralFamily
open DiskCovering.Geometry.Basic (cross)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation DiskCovering.Geometry.FiniteComplex.FiniteBoundaryIntegral B13.CoreExtension DiskCovering.N24.Lower.B14.PlacedStress
open scoped Classical BigOperators
noncomputable section

variable {R : ℝ} (D : RadialStrictVoronoiCover 24 R) (C : CentralGeometry D)

structure Labels where
  site : Fin 10 ↪ Fin D.m
  image : Finset.univ.image site=originalBlock C.root

def liftLabel (i : Fin 10) : Fin 24 := ⟨14+i.val,by have := i.isLt; omega⟩
def rimLabel (i : Fin C.rim.size) : Fin 10 := ⟨i.val,by have := C.upper; have := i.isLt; omega⟩

def fromAnnulus (hb : D.B=14) (hm : D.m=24) (ha : (outerNonowners C).card=0)
    (P : Placement D C) (L : DiskCovering.N24.Lower.B14.NoAttachment.Labels D C P.O P.S) : Labels D C := by
  let site : Fin 10 ↪ Fin D.m :=
    ⟨fun i => L.site (liftLabel i),fun i j eq => Fin.ext (by
      have h := congrArg Fin.val (L.site.injective eq)
      dsimp only [liftLabel] at h
      omega)⟩
  refine ⟨site,Finset.eq_of_subset_of_card_le ?_ ?_⟩
  · intro v hv
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hv
    by_cases sh : i.val<C.rim.size
    · let j : Fin C.rim.size := ⟨i.val,sh⟩
      change L.site (liftLabel i)∈originalBlock C.root
      rw [show L.site (liftLabel i)=C.rim.vertex (P.S j) from L.shell_eq j]
      exact (Finset.mem_inter.mp (C.rim.vertex_mem _)).1
    · exact C.allDeep (L.tail_deep (liftLabel i) (by change 14+C.rim.size≤14+i.val; omega))
  · rw [ten_of_no_attachment C hb hm ha,Finset.card_image_of_injective _ site.injective]
    simp

theorem on_rim (hb : D.B=14) (hm : D.m=24) (ha : (outerNonowners C).card=0)
    (P : Placement D C) (L : DiskCovering.N24.Lower.B14.NoAttachment.Labels D C P.O P.S) (i : Fin C.rim.size) :
    (fromAnnulus D C hb hm ha P L).site (rimLabel D C i)=C.rim.vertex (P.S i) :=
  L.shell_eq i

variable (L : Labels D C)

def index := Function.invFun L.site
theorem inverse (i : Fin 10) : index D C L (L.site i)=i :=
  Function.leftInverse_invFun L.site.injective i
theorem recover {j : Fin D.m} (hj : j∈originalBlock C.root) : L.site (index D C L j)=j := by
  rw [←L.image] at hj
  obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hj
  rw [inverse]

def code (e : Fin D.m×Fin D.m) := (index D C L e.1,index D C L e.2)
def decode (e : Fin 10×Fin 10) := (L.site e.1,L.site e.2)
def directed (f : VoronoiFace D.center) := directedEdges (positiveTriangle f)
def encoded (f : VoronoiFace D.center) := (directed D f).image (code D C L)
def original : Finset (VoronoiFace D.center) := DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.faces D.center (originalBlock C.root)
def family : Family (Fin 10) := (original D C).image (encoded D C L)

private theorem ends {f : VoronoiFace D.center} (hf : f∈original D C) {e : Fin D.m×Fin D.m}
    (he : e∈directed D f) : e.1∈originalBlock C.root ∧ e.2∈originalBlock C.root := by
  obtain ⟨_,_,a,b,_⟩:=directed_edge_owners D.normalizedCover f he
  exact ⟨(Finset.mem_filter.mp hf).2 a,(Finset.mem_filter.mp hf).2 b⟩

theorem decoded {f : VoronoiFace D.center} (hf : f∈original D C) {e}
    (he : e∈directed D f) : decode D C L (code D C L e)=e := by
  obtain ⟨a,b⟩:=ends D C hf he
  exact Prod.ext (recover D C L a) (recover D C L b)

theorem encoded_iff {f : VoronoiFace D.center} (hf : f∈original D C) (e : Fin 10×Fin 10) :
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


theorem family_card (hb : D.B=14) (hm : D.m=24) (ha : (outerNonowners C).card=0) :
    (family D C L).card=18-C.rim.size := by
  rw [family,Finset.card_image_of_injOn (injOn D C L)]
  change (DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.faces D.center (originalBlock C.root)).card=_
  rw [central_face_card]
  have e := DiskCovering.Geometry.CentralPatch.CentralPatchEuler.face_count D.normalizedCover C.root C.rootDeep C.allDeep
    (by have := C.patchRange; omega) C.rim
  have n := ten_of_no_attachment C hb hm ha
  omega

def realization : Realization (List.finRange 10) (family D C L) where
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

theorem edges_iff (z : Edge (Fin 10)) : z∈edges (family D C L) ↔
    decode D C L z∈allEdges (original D C) (directed D) := by
  constructor
  · intro h
    obtain ⟨f,hf,he⟩:=Finset.mem_biUnion.mp h
    obtain ⟨g,hg,rfl⟩:=Finset.mem_image.mp hf
    exact Finset.mem_biUnion.mpr ⟨g,hg,(encoded_iff D C L hg z).mp he⟩
  · intro h
    obtain ⟨f,hf,he⟩:=Finset.mem_biUnion.mp h
    exact Finset.mem_biUnion.mpr ⟨_,Finset.mem_image_of_mem _ hf,(encoded_iff D C L hf z).mpr he⟩

theorem rim_iff (z : Edge (Fin 10)) : z∈B13.CoreExtension.rim (family D C L) ↔
    decode D C L z∈DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.rim D.center (originalBlock C.root) := by
  change (z∈(edges (family D C L)).filter _) ↔ (_∈(allEdges (original D C) (directed D)).filter _)
  simp only [Finset.mem_filter]
  change (_ ∧ z.swap ∉ edges (family D C L)) ↔
    (_ ∧ decode D C L z.swap ∉ allEdges (original D C) (directed D))
  rw [edges_iff D C L z,edges_iff D C L z.swap]


def rimEdge (reversed : Bool) (i : Fin C.rim.size) : Edge (Fin 10) :=
  let e := (rimLabel D C i,rimLabel D C (finRotate C.rim.size i))
  if reversed then e.swap else e

def ring (reversed : Bool) := Finset.univ.image (rimEdge D C reversed)

theorem annular_rim (hb : D.B=14) (hm : D.m=24) (ha : (outerNonowners C).card=0)
    (P : Placement D C) (A : DiskCovering.N24.Lower.B14.NoAttachment.Labels D C P.O P.S) :
    B13.CoreExtension.rim (family D C (fromAnnulus D C hb hm ha P A))=ring D C P.rev := by
  let L := fromAnnulus D C hb hm ha P A
  let rotate := finRotate C.rim.size
  let T : Fin C.rim.size ≃ Fin C.rim.size := if P.rev then rotate.trans P.S else P.S
  have edge (i : Fin C.rim.size) : decode D C L (rimEdge D C P.rev i) =
      (C.rim.vertex (T i),C.rim.vertex (rotate (T i))) := by
    have next := P.shell_next i
    cases b : P.rev
    · simp only [b,Bool.false_eq_true,ite_false] at next
      simpa only [T,b,Bool.false_eq_true,ite_false,decode,L,rimEdge] using
        (Prod.ext (on_rim D C hb hm ha P A i)
          ((on_rim D C hb hm ha P A (rotate i)).trans (congrArg C.rim.vertex next.symm)))
    · simp only [b,ite_true] at next
      simpa only [T,b,ite_true,decode,L,rimEdge,Equiv.trans_apply,Prod.swap] using
        (Prod.ext (on_rim D C hb hm ha P A (rotate i))
          ((on_rim D C hb hm ha P A i).trans (congrArg C.rim.vertex next.symm)))
  have inj : Function.Injective (decode D C L) := fun a b eq =>
    Prod.ext (L.site.injective (congrArg Prod.fst eq)) (L.site.injective (congrArg Prod.snd eq))
  ext e
  rw [rim_iff,C.rim.rim_complete]
  constructor
  · intro he
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp he
    refine Finset.mem_image.mpr ⟨T.symm j,Finset.mem_univ _,inj ?_⟩
    have edge_j : (C.rim.vertex j,C.rim.vertex (rotate j)) = decode D C L e := hj
    exact (edge (T.symm j)).trans (by simpa only [T.apply_symm_apply] using edge_j)
  · intro he
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp he
    exact Finset.mem_image.mpr ⟨T i,Finset.mem_univ _,(edge i).symm⟩

end
end DiskCovering.N24.Lower.B14.CentralFamily
