module

public import DiskCovering.N21.Lower.Classification.InnerPatch
public import DiskCovering.Geometry.Rod.InducedTriangleIncidence
public import DiskCovering.Geometry.FiniteComplex.FiniteFaceCochains
public import DiskCovering.N21.Lower.Classification.SmallInnerGraph

@[expose] public section

/-!
One canonical finite graph on the original inner labels.  Its first k
vertices are the actual supported cycle in its actual cyclic order.  The
optional final label is the actual extra origin-covering center.  Real
three-cliques and original III faces are proved to be the same objects.
-/

namespace DiskCovering.N21.Lower.Classification
open Geometry.Basic (length)

open Geometry.UnitDiskVoronoi Geometry.UnitDiskVoronoi.VoronoiInteriorLink Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
open Geometry.CentralPatch.CentralPatchLink Geometry.CentralPatch.CentralPatchBoundary Geometry.CentralPatch.CentralPatchIncidence
open scoped BigOperators
noncomputable section

namespace StrictVoronoiCover.ActualAngularCycle

variable {R : ℝ} {D : StrictVoronoiCover R} (C : D.ActualAngularCycle)

structure InnerLabeling (n : ℕ) where
  label : Fin n ↪ Fin D.m
  image : Finset.univ.image label=D.interiorSites
  ring : Fin C.cycle.length ↪ Fin n
  ring_val : ∀ i, (ring i).val=i.val
  ring_eq : ∀ i, label (ring i)=C.cycle.vertex i

namespace InnerSkeleton

variable {C} (S : C.InnerSkeleton)

def size : ℕ := C.cycle.length+if S.hasExtra then 1 else 0

theorem active_of_lt {t : ℕ} (ht : t<S.size) :
    DiskCovering.N21.Lower.Classification.SmallCorePaths.active C.cycle.length S.hasExtra t=true := by
  cases he : S.hasExtra <;> simp [size,he,DiskCovering.N21.Lower.Classification.SmallCorePaths.active] at ht ⊢ <;> omega

theorem lt_of_active {t : ℕ}
    (ht : DiskCovering.N21.Lower.Classification.SmallCorePaths.active C.cycle.length S.hasExtra t=true) : t<S.size := by
  cases he : S.hasExtra <;> simp [size,he,DiskCovering.N21.Lower.Classification.SmallCorePaths.active] at ht ⊢ <;> omega

def labeling : C.InnerLabeling S.size where
  label := ⟨fun i=>S.label i.val,by
    intro i j hij
    apply Fin.ext
    exact S.label_injective_active (S.active_of_lt i.isLt) (S.active_of_lt j.isLt) hij⟩
  image := by
    ext v
    constructor
    · rintro hv
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hv
      exact S.active_mem i.val (S.active_of_lt i.isLt)
    · intro hv
      obtain ⟨t,ht,he⟩ := S.label_surjective hv
      exact Finset.mem_image.mpr ⟨⟨t,S.lt_of_active ht⟩,Finset.mem_univ _,he⟩
  ring := ⟨fun i=>⟨i.val,by dsimp [size]; omega⟩,by
    intro i j hij
    exact Fin.ext (congrArg (fun x : Fin S.size => x.val) hij)⟩
  ring_val := fun _=>rfl
  ring_eq := S.label_cycle

end InnerSkeleton

namespace InnerLabeling

variable {C} {n : ℕ} (L : C.InnerLabeling n)

theorem label_inner (i : Fin n) : L.label i∈D.interiorSites := by
  rw [← L.image]
  exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩

theorem label_surjective {v : Fin D.m} (hv : v∈D.interiorSites) :
    ∃ i : Fin n, L.label i=v := by
  rw [← L.image] at hv
  obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hv
  exact ⟨i,hi⟩

def graph (i j : Fin n) : Bool := by
  classical
  exact decide (VoronoiAdjacent D.center (L.label i) (L.label j))

theorem graph_iff (i j : Fin n) :
    L.graph i j=true ↔ VoronoiAdjacent D.center (L.label i) (L.label j) := by
  classical
  simp [graph]

theorem graph_symm (i j : Fin n) : L.graph i j=L.graph j i := by
  apply Bool.eq_iff_iff.mpr
  simp only [L.graph_iff]
  exact ⟨fun h=>SimpleGraph.Adj.symm (G:=siteGraph D.center) h,
    fun h=>SimpleGraph.Adj.symm (G:=siteGraph D.center) h⟩

theorem graph_diagonal (i : Fin n) : L.graph i i=false := by
  classical
  apply decide_eq_false_iff_not.mpr
  intro h
  exact h.1 rfl

def code (f : ↥(Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.IIIfaces D)) : Finset (Fin n) :=
  Finset.univ.filter (fun i=>L.label i∈f.val.val)

@[simp] theorem mem_code (f : ↥(Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.IIIfaces D)) (i : Fin n) :
    i∈L.code f ↔ L.label i∈f.val.val := by simp [code]

theorem code_image (f : ↥(Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.IIIfaces D)) : (L.code f).image L.label=f.val.val := by
  ext v
  constructor
  · intro hv
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hv
    exact (L.mem_code f i).mp hi
  · intro hv
    have hvI := (D.mem_IIIfaces_iff_subset f.val).mp f.property hv
    obtain ⟨i,rfl⟩ := L.label_surjective hvI
    exact Finset.mem_image.mpr ⟨i,(L.mem_code f i).mpr hv,rfl⟩

theorem code_card (f : ↥(Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.IIIfaces D)) : (L.code f).card=3 := by
  have hc := congrArg Finset.card (L.code_image f)
  rw [Finset.card_image_of_injective _ L.label.injective] at hc
  exact hc.trans f.val.card

theorem code_injective : Function.Injective L.code := by
  intro f g hfg
  apply Subtype.ext
  apply Subtype.ext
  rw [← L.code_image f,← L.code_image g,hfg]

def faceFamily : Finset (Finset (Fin n)) :=
  Finset.univ.image L.code

theorem faceFamily_card : L.faceFamily.card=(Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.IIIfaces D).card := by
  rw [faceFamily,Finset.card_image_of_injective _ L.code_injective]
  simp

theorem mem_faceFamily (T : Finset (Fin n)) :
    T∈L.faceFamily ↔ T.card=3 ∧
      ∀ i∈T, ∀ j∈T, i≠j → L.graph i j=true := by
  constructor
  · intro hT
    obtain ⟨f,_,rfl⟩ := Finset.mem_image.mp hT
    refine ⟨L.code_card f,?_⟩
    intro i hi j hj hij
    apply (L.graph_iff i j).mpr
    exact ⟨L.label.injective.ne hij,D.witness f.val,
      D.witness_nearest f.val ((L.mem_code f i).mp hi),
      D.witness_nearest f.val ((L.mem_code f j).mp hj)⟩
  · rintro ⟨hcard,hpair⟩
    let t : Fin 3 ↪o Fin n := T.orderEmbOfFin hcard
    have ht (i : Fin 3) : t i∈T := T.orderEmbOfFin_mem hcard i
    have hT : T={t 0,t 1,t 2} := by
      have himage : Finset.univ.image t=T := by
        dsimp [t]
        rw [Finset.image_orderEmbOfFin_univ]
      rw [← himage]
      ext i
      simp only [Finset.mem_image,Finset.mem_univ,true_and,
        Finset.mem_insert,Finset.mem_singleton]
      constructor
      · rintro ⟨j,rfl⟩
        fin_cases j <;> simp
      · rintro (rfl | rfl | rfl)
        · exact ⟨0,rfl⟩
        · exact ⟨1,rfl⟩
        · exact ⟨2,rfl⟩
    have hab := (L.graph_iff (t 0) (t 1)).mp
      (hpair _ (ht 0) _ (ht 1) (t.injective.ne (by decide)))
    have hbc := (L.graph_iff (t 1) (t 2)).mp
      (hpair _ (ht 1) _ (ht 2) (t.injective.ne (by decide)))
    have hca := (L.graph_iff (t 2) (t 0)).mp
      (hpair _ (ht 2) _ (ht 0) (t.injective.ne (by decide)))
    obtain ⟨f,hf⟩ := Geometry.UnitDiskVoronoi.VoronoiNoSeparatingTriangle.normalized_three_cycle_is_face
      D.normalizedCover D.prepared.private_points hab hbc hca
    have hfI : f∈(Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.IIIfaces D) := by
      apply (D.mem_IIIfaces_iff_subset f).mpr
      rw [hf]
      simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]
      exact ⟨L.label_inner _,L.label_inner _,L.label_inner _⟩
    refine Finset.mem_image.mpr ⟨⟨f,hfI⟩,Finset.mem_univ _,?_⟩
    ext i
    rw [L.mem_code,hf,hT]
    simp only [Finset.mem_insert,Finset.mem_singleton,L.label.injective.eq_iff]

theorem faceFamily_eq_triangles : L.faceFamily=DiskCovering.N21.Lower.Classification.SmallInnerGraph.triangles L.graph := by
  ext T
  rw [L.mem_faceFamily]
  simp [DiskCovering.N21.Lower.Classification.SmallInnerGraph.triangles,Finset.mem_powersetCard]

theorem face_of_mem {T : Finset (Fin n)} (hT : T∈L.faceFamily) :
    ∃ f : D.Face, f∈(Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.IIIfaces D) ∧ f.val=T.image L.label := by
  obtain ⟨f,_,hf⟩ := Finset.mem_image.mp hT
  exact ⟨f.val,f.property,by rw [← hf]; exact (L.code_image f).symm⟩

theorem pair_faces_count (i j : Fin n) :
    (L.faceFamily.filter (fun T=>i∈T ∧ j∈T)).card =
      (pairFaces D.center D.interiorSites (L.label i) (L.label j)).card := by
  symm
  apply Finset.card_bij (fun f hf=>L.code
    ⟨f,(D.mem_IIIfaces_iff_subset f).mpr (mem_pairFaces.mp hf).1⟩)
  · intro f hf
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_image.mpr ⟨_,Finset.mem_univ _,rfl⟩,?_,?_⟩
    · exact (L.mem_code _ i).mpr (mem_pairFaces.mp hf).2.1
    · exact (L.mem_code _ j).mpr (mem_pairFaces.mp hf).2.2
  · intro f hf g hg he
    exact congrArg Subtype.val (L.code_injective he)
  · intro T hT
    obtain ⟨hTf,hi,hj⟩ := Finset.mem_filter.mp hT
    obtain ⟨f,_,hf⟩ := Finset.mem_image.mp hTf
    have hfPair : f.val∈pairFaces D.center D.interiorSites (L.label i) (L.label j) := by
      apply mem_pairFaces.mpr
      rw [← hf] at hi hj
      exact ⟨(D.mem_IIIfaces_iff_subset f.val).mp f.property,
        (L.mem_code f i).mp hi,(L.mem_code f j).mp hj⟩
    exact ⟨f.val,hfPair,hf⟩

theorem pair_faces_zero {i j : Fin n} (hne : i≠j) (hij : L.graph i j=false) :
    (L.faceFamily.filter (fun T=>i∈T ∧ j∈T)).card=0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro T hT
  obtain ⟨hT,hi,hj⟩ := Finset.mem_filter.mp hT
  have hh := ((L.mem_faceFamily T).mp hT).2 i hi j hj hne
  rw [hij] at hh
  contradiction

theorem graph_cycle (i : Fin C.cycle.length) :
    L.graph (L.ring i) (L.ring (finRotate C.cycle.length i))=true := by
  apply (L.graph_iff _ _).mpr
  rw [L.ring_eq,L.ring_eq]
  exact (Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.IIIboundary_actual_edge D) _ (C.cycle.edge_mem i)

/-- The boundary condition in finite classification retains the actual
orientation of the selected physical cycle, including its seam. -/
theorem boundary_dir_iff (i j : Fin n) :
    (L.label i,L.label j)∈C.cycle.edges ↔
      i.val<C.cycle.length ∧ j.val=(i.val+1)%C.cycle.length := by
  constructor
  · intro hij
    obtain ⟨q,_,hq⟩ := Finset.mem_image.mp hij
    have hi : i=L.ring q := L.label.injective (by
      rw [L.ring_eq]
      exact (congrArg Prod.fst hq).symm)
    have hj : j=L.ring (finRotate C.cycle.length q) := L.label.injective (by
      rw [L.ring_eq]
      exact (congrArg Prod.snd hq).symm)
    rw [hi,hj,L.ring_val,L.ring_val,Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val]
    exact ⟨q.isLt,rfl⟩
  · rintro ⟨hi,hj⟩
    let q : Fin C.cycle.length := ⟨i.val,hi⟩
    have hqi : L.ring q=i := Fin.ext (L.ring_val q)
    have hqj : L.ring (finRotate C.cycle.length q)=j := by
      apply Fin.ext
      rw [L.ring_val,Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val]
      exact hj.symm
    apply Finset.mem_image.mpr
    refine ⟨q,Finset.mem_univ _,?_⟩
    rw [← L.ring_eq,← L.ring_eq,hqi,hqj]

theorem common_neighbor_count (hR : R≤(upperRadius : ℝ))
    (hB : D.B=12 ∨ D.B=13 ∨ D.B=14)
    (i j : Fin n) (hij : L.graph i j=true) :
    (Finset.univ.filter (fun v : Fin n=>L.graph i v=true ∧ L.graph j v=true)).card =
      if (i.val<C.cycle.length ∧ j.val=(i.val+1)%C.cycle.length) ∨
        (j.val<C.cycle.length ∧ i.val=(j.val+1)%C.cycle.length) then 1 else 2 := by
  have hadj := (L.graph_iff i j).mp hij
  have heq := Geometry.Rod.InducedTriangleIncidence.common_neighbors_card
    D.normalizedCover D.prepared.private_points D.interiorSites L.label L.image hadj
  simp_rw [← L.graph_iff] at heq
  rw [heq]
  obtain ⟨f,hif,hjf,hf⟩ := C.actual_inner_edge_has_face hR hB
    (L.label_inner i) (L.label_inner j) hadj
  have hne : (pairFaces D.center D.interiorSites (L.label i) (L.label j)).Nonempty :=
    ⟨f,mem_pairFaces.mpr ⟨(D.mem_IIIfaces_iff_subset f).mp hf,hif,hjf⟩⟩
  rw [pair_card D.normalizedCover hadj.1 hne, ← D.III_boundary_eq_rim]
  conv_lhs => rw [C.inner_patch_complete hR hB]
  simp only [L.boundary_dir_iff]

theorem graph_link_connected (hR : R≤(upperRadius : ℝ))
    (hB : D.B=12 ∨ D.B=13 ∨ D.B=14) : DiskCovering.N21.Lower.Classification.SmallInnerGraph.LinkConnected L.graph := by
  intro v T hTN hTne hTproper
  obtain ⟨a,ha⟩ := hTne
  have hbExists : ∃ b∈DiskCovering.N21.Lower.Classification.SmallInnerGraph.neighbors L.graph v, b∉T := by
    by_contra! hn
    apply hTproper
    exact Finset.Subset.antisymm hTN hn
  obtain ⟨b,hbN,hbT⟩ := hbExists
  have hva := (L.graph_iff v a).mp ((Finset.mem_filter.mp (hTN ha)).2)
  have hvb := (L.graph_iff v b).mp ((Finset.mem_filter.mp hbN).2)
  obtain ⟨hsize,⟨S⟩⟩ := C.inner_skeleton_exists hR hB
  obtain ⟨p⟩ := S.inner_link_reachable hsize (L.label_inner v)
    (L.label_inner a) (L.label_inner b) hva hvb
  by_contra! hcross
  let U : Finset (Fin D.m) := T.image L.label
  have step {x y : Fin D.m} (hxy : (link D.center D.interiorSites (L.label v)).Adj x y)
      (hx : x∈U) : y∈U := by
    obtain ⟨i,hi,hix⟩ := Finset.mem_image.mp hx
    obtain ⟨hxyne,_,hyv,f,hvf,hxf,hyf,hfI⟩ := hxy
    obtain ⟨j,hjy⟩ := L.label_surjective (hfI hyf)
    by_cases hj : j∈T
    · exact Finset.mem_image.mpr ⟨j,hj,hjy⟩
    have hjN : j∈DiskCovering.N21.Lower.Classification.SmallInnerGraph.neighbors L.graph v := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,(L.graph_iff v j).mpr ?_⟩
      rw [hjy]
      exact ⟨hyv.symm,D.witness f,D.witness_nearest f hvf,D.witness_nearest f hyf⟩
    have hij : L.graph i j=true := by
      apply (L.graph_iff i j).mpr
      rw [hix,hjy]
      exact ⟨hxyne,D.witness f,D.witness_nearest f hxf,D.witness_nearest f hyf⟩
    exact False.elim (hcross i hi j (Finset.mem_sdiff.mpr ⟨hjN,hj⟩) hij)
  have along : ∀ {x y : Fin D.m},
      (link D.center D.interiorSites (L.label v)).Walk x y → x∈U → y∈U := by
    intro x y q
    induction q with
    | nil => exact id
    | cons h q ih => exact fun hx=>ih (step h hx)
  have hbU := along p (Finset.mem_image.mpr ⟨a,ha,rfl⟩)
  obtain ⟨j,hj,hjb⟩ := Finset.mem_image.mp hbU
  exact hbT (L.label.injective hjb ▸ hj)

/-- The orientation of each actual face transported by the same label map. -/
def positiveCode (f : ↥(Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.IIIfaces D)) : Finset (Fin n×Fin n) :=
  Finset.univ.filter fun e=>(L.label e.1,L.label e.2)∈f.val.positiveEdges

@[simp] theorem mem_positiveCode (f : ↥(Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.IIIfaces D)) (i j : Fin n) :
    (i,j)∈L.positiveCode f ↔ (L.label i,L.label j)∈f.val.positiveEdges := by
  simp [positiveCode]

theorem positiveCode_triangle (f : ↥(Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.IIIfaces D)) :
    ∃ a b c : Fin n, a≠b ∧ b≠c ∧ a≠c ∧
      L.code f={a,b,c} ∧ L.positiveCode f={(a,b),(b,c),(c,a)} := by
  have hfI := (D.mem_IIIfaces_iff_subset f.val).mp f.property
  have hp := f.val.positive_labels
  obtain ⟨a,ha⟩ := L.label_surjective (hfI hp.2.2.2.1)
  obtain ⟨b,hb⟩ := L.label_surjective (hfI hp.2.2.2.2.1)
  obtain ⟨c,hc⟩ := L.label_surjective (hfI hp.2.2.2.2.2)
  have hab : a≠b := by intro he; exact hp.1 (ha.symm.trans ((congrArg L.label he).trans hb))
  have hbc : b≠c := by intro he; exact hp.2.1 (hb.symm.trans ((congrArg L.label he).trans hc))
  have hac : a≠c := by intro he; exact hp.2.2.1 (ha.symm.trans ((congrArg L.label he).trans hc))
  refine ⟨a,b,c,hab,hbc,hac,?_,?_⟩
  · have hv : f.val.val={L.label a,L.label b,L.label c} := by
      rw [ha,hb,hc]
      exact DiskCovering.N21.Lower.Classification.ActualFace.eq_three_members f.val hp.1 hp.2.2.1 hp.2.1
        hp.2.2.2.1 hp.2.2.2.2.1 hp.2.2.2.2.2
    ext i
    rw [L.mem_code,hv]
    simp [L.label.injective.eq_iff]
  · ext e
    rcases e with ⟨i,j⟩
    rw [L.mem_positiveCode]
    simp only [Geometry.UnitDiskVoronoi.VoronoiFace.positiveEdges,← ha,← hb,← hc,
      Finset.mem_insert,Finset.mem_singleton,Prod.mk.injEq,L.label.injective.eq_iff]

/-- Integral boundary cancellation on the full original III face family.
This is the orientability premise of the finite graph checker, before its
two choices per sorted triangle are encoded as a subset. -/
theorem positiveCode_boundary (hR : R≤(upperRadius : ℝ))
    (hB : D.B=12 ∨ D.B=13 ∨ D.B=14) (i j : Fin n) :
    (∑ f : ↥(Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.IIIfaces D),
      ((if (i,j)∈L.positiveCode f then (1 : ℤ) else 0)-
       (if (j,i)∈L.positiveCode f then (1 : ℤ) else 0))) =
        DiskCovering.N21.Lower.Classification.SmallInnerGraph.boundaryTarget C.cycle.length i j := by
  let w : Fin D.m×Fin D.m→ℤ := fun e=>
    (if e=(L.label i,L.label j) then 1 else 0)-
      (if e=(L.label j,L.label i) then 1 else 0)
  have hw : ∀ e, w e.swap= -w e := by
    rintro ⟨u,v⟩
    dsimp [w]
    simp only [Prod.mk.injEq,and_comm]
    ring
  have h := Geometry.FiniteComplex.FiniteFaceCochains.directed_boundary_sum_group
    D.prepared.general_position (Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.IIIfaces D) w hw
  have hface (f : D.Face) :
      (∑ e∈f.positiveEdges,w e)=
        (if (L.label i,L.label j)∈f.positiveEdges then (1 : ℤ) else 0)-
        (if (L.label j,L.label i)∈f.positiveEdges then (1 : ℤ) else 0) := by
    simp [w,Finset.sum_sub_distrib]
  simp_rw [hface] at h
  have hleft : (∑ e∈actualDirectedBoundary (Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.IIIfaces D),w e)=
      DiskCovering.N21.Lower.Classification.SmallInnerGraph.boundaryTarget C.cycle.length i j := by
    change (∑ e∈(Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.IIIboundary D),w e)=_
    conv_lhs => rw [C.inner_patch_complete hR hB]
    simp only [w,Finset.sum_sub_distrib]
    simp only [Finset.sum_ite_eq']
    simp only [L.boundary_dir_iff, DiskCovering.N21.Lower.Classification.SmallInnerGraph.boundaryTarget,
      DiskCovering.N21.Lower.Classification.SmallInnerGraph.boundaryDir]
  rw [hleft] at h
  rw [← Finset.sum_attach (Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.IIIfaces D)] at h
  simpa only [Finset.attach_eq_univ, L.mem_positiveCode] using h.symm

theorem graph_oriented (hR : R≤(upperRadius : ℝ))
    (hB : D.B=12 ∨ D.B=13 ∨ D.B=14) (hn : n≤9) :
    DiskCovering.N21.Lower.Classification.SmallInnerGraph.Oriented C.cycle.length L.graph := by
  classical
  have choose_sign (f : ↥(Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.IIIfaces D)) : ∃ sign : Bool, ∀ i j : Fin n,
      ((if (i,j)∈L.positiveCode f then (1 : ℤ) else 0)-
        (if (j,i)∈L.positiveCode f then (1 : ℤ) else 0)) =
          if sign then DiskCovering.N21.Lower.Classification.SmallInnerGraph.coeff (L.code f) i j
            else -DiskCovering.N21.Lower.Classification.SmallInnerGraph.coeff (L.code f) i j := by
    obtain ⟨a,b,c,hab,hbc,hac,hcode,hpositive⟩ := L.positiveCode_triangle f
    obtain ⟨sign,hsgn⟩ := DiskCovering.N21.Lower.Classification.SmallInnerGraph.triangle_cycle_coeff hn a b c hab hbc hac.symm
    exact ⟨sign,by intro i j; simpa only [hcode,hpositive] using hsgn i j⟩
  let sign : ↥(Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.IIIfaces D)→Bool := fun f=>Classical.choose (choose_sign f)
  have hsign (f : ↥(Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.IIIfaces D)) := Classical.choose_spec (choose_sign f)
  let S : Finset (Finset (Fin n)) :=
    (Finset.univ.filter (fun f : ↥(Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.IIIfaces D)=>sign f=true)).image L.code
  have hS : S⊆DiskCovering.N21.Lower.Classification.SmallInnerGraph.triangles L.graph := by
    intro T hT
    obtain ⟨f,_,rfl⟩ := Finset.mem_image.mp hT
    rw [← L.faceFamily_eq_triangles]
    exact Finset.mem_image.mpr ⟨f,Finset.mem_univ _,rfl⟩
  have hmem (f : ↥(Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.IIIfaces D)) : L.code f∈S ↔ sign f=true := by
    simp [S,L.code_injective.eq_iff]
  refine ⟨S,Finset.mem_powerset.mpr hS,?_⟩
  intro i j
  calc
    (∑ T∈DiskCovering.N21.Lower.Classification.SmallInnerGraph.triangles L.graph,
        if T∈S then DiskCovering.N21.Lower.Classification.SmallInnerGraph.coeff T i j else -DiskCovering.N21.Lower.Classification.SmallInnerGraph.coeff T i j) =
      ∑ f : ↥(Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.IIIfaces D),
        if sign f then DiskCovering.N21.Lower.Classification.SmallInnerGraph.coeff (L.code f) i j
          else -DiskCovering.N21.Lower.Classification.SmallInnerGraph.coeff (L.code f) i j := by
        rw [← L.faceFamily_eq_triangles,faceFamily,
          Finset.sum_image L.code_injective.injOn]
        simp only [hmem]
    _ = ∑ f : ↥(Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.IIIfaces D),
        ((if (i,j)∈L.positiveCode f then (1 : ℤ) else 0)-
          (if (j,i)∈L.positiveCode f then (1 : ℤ) else 0)) := by
        apply Finset.sum_congr rfl
        intro f hf
        exact (hsign f i j).symm
    _ = _ := L.positiveCode_boundary hR hB i j

theorem graph_valid (hR : R≤(upperRadius : ℝ))
    (hB : D.B=12 ∨ D.B=13 ∨ D.B=14) (hn : n≤9) (extra : Bool)
    (hextra : extra=true → ∀ v : Fin n, v.val=C.cycle.length →
      2≤(DiskCovering.N21.Lower.Classification.SmallInnerGraph.neighbors L.graph v).card) :
    DiskCovering.N21.Lower.Classification.SmallInnerGraph.Valid C.cycle.length extra L.graph where
  symm:=L.graph_symm
  loop:=L.graph_diagonal
  boundary:=by
    intro i j hij
    apply (L.graph_iff i j).mpr
    exact (Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.IIIboundary_actual_edge D) _
      (C.cycle.edges_subset ((L.boundary_dir_iff i j).mpr hij))
  degree:=by
    intro i j hij
    exact L.common_neighbor_count hR hB i j hij
  extra_degree:=hextra
  link:=L.graph_link_connected hR hB
  oriented:=L.graph_oriented hR hB hn

end InnerLabeling

namespace InnerSkeleton

variable {C} (S : C.InnerSkeleton)

theorem size_eq_interior : S.size=D.I := by
  have hh := congrArg Finset.card S.labeling.image
  rw [Finset.card_image_of_injective _ S.labeling.label.injective] at hh
  simpa [DiskCovering.N21.Lower.Classification.StrictVoronoiCover.I] using hh

theorem extra_degree (he : S.hasExtra=true) (v : Fin S.size)
    (hv : v.val=C.cycle.length) :
    2≤(DiskCovering.N21.Lower.Classification.SmallInnerGraph.neighbors S.labeling.graph v).card := by
  have hphys : S.labeling.label v=S.extra := by
    change S.label v.val=S.extra
    rw [hv,S.label_extra]
  have hleft : S.labeling.graph v (S.labeling.ring S.left)=true := by
    apply (S.labeling.graph_iff _ _).mpr
    rw [hphys,S.labeling.ring_eq]
    exact S.adjacent_left he
  have hright : S.labeling.graph v (S.labeling.ring S.right)=true := by
    apply (S.labeling.graph_iff _ _).mpr
    rw [hphys,S.labeling.ring_eq]
    exact S.adjacent_right he
  have hne := S.labeling.ring.injective.ne S.distinct
  have hh : 1<(DiskCovering.N21.Lower.Classification.SmallInnerGraph.neighbors S.labeling.graph v).card :=
    Finset.one_lt_card.mpr ⟨S.labeling.ring S.left,by simp [DiskCovering.N21.Lower.Classification.SmallInnerGraph.neighbors,hleft],
      S.labeling.ring S.right,by simp [DiskCovering.N21.Lower.Classification.SmallInnerGraph.neighbors,hright],hne⟩
  omega

theorem actual_graph_valid (hR : R≤(upperRadius : ℝ))
    (hB : D.B=12 ∨ D.B=13 ∨ D.B=14)
    (hsize : C.cycle.length=6 ∨ C.cycle.length=7 ∨ C.cycle.length=8) :
    DiskCovering.N21.Lower.Classification.SmallInnerGraph.Valid C.cycle.length S.hasExtra S.labeling.graph := by
  have hn : S.size≤9 := by
    dsimp [size]
    cases S.hasExtra <;> simp <;> omega
  exact S.labeling.graph_valid hR hB hn S.hasExtra S.extra_degree

end InnerSkeleton
end StrictVoronoiCover.ActualAngularCycle
end
end DiskCovering.N21.Lower.Classification
