module

public import DiskCovering.Exact.Certificate.FinsetCheck
public import DiskCovering.N24.Lower.B14.SevenGuards
public import DiskCovering.N24.Lower.B14.OwnerFan

@[expose] public section

namespace DiskCovering.N24.Lower.B14.LeafCore
open DiskCovering.N24.Lower.Minimality (comparisonRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralPatchIncidence DiskCovering.Geometry.CentralPatch.CentralBarrier
open DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarBudget

noncomputable section
open scoped Classical

variable {R : ℝ} (D : RadialStrictVoronoiCover 24 R) (C : CentralGeometry D)

theorem guards_and_degree (hR : R≤comparisonRadius) (hb : D.B=14) (hk : C.rim.size=8)
    (hd : (deepSites D.center).card=1) :
    (DiskCovering.N24.Lower.B14.SupportCircle.used D C.rim).card=8 ∧ ∀ v∈deepSites D.center,(neighbors D.center v).card=6 := by
  have lo := (DiskCovering.N24.Lower.B14.OwnerFan.support_count D hR hb C).1 hk
  have hi : (DiskCovering.N24.Lower.B14.SupportCircle.used D C.rim).card ≤ 8 :=
    (Minimality.OriginalCapacity.groups_le_shells D C.rim).trans_eq hk
  have exclusion : (DiskCovering.N24.Lower.B14.SupportCircle.used D C.rim).card ≠ 7 :=
    DiskCovering.N24.Lower.B14.SevenGuards.exclude D C hR hb hk hd
  have eight : (DiskCovering.N24.Lower.B14.SupportCircle.used D C.rim).card=8 := by omega
  exact ⟨eight,DiskCovering.N24.Lower.B14.SingleDeepArea.degree_six_eight_guards D C hR hb hk hd eight⟩

def shellOnly :=
  (faces D.center (originalBlock C.root)).filter (fun f => C.root.val∉f.val)

theorem two_shell_faces (hR : R≤comparisonRadius) (hb : D.B=14)
    (hk : C.rim.size=8) (hd : (deepSites D.center).card=1) : (shellOnly D C).card=2 := by
  let Q := faces D.center (originalBlock C.root)
  have deep : C.root.val∈deepSites D.center := Finset.mem_sdiff.mpr ⟨C.root.property,C.rootDeep⟩
  have sc := ((guards_and_degree D C hR hb hk hd).2 _ deep)
  have full : Q.filter (fun f=>C.root.val∈f.val)=
      Finset.univ.filter (fun f : D.Face=>C.root.val∈f.val) := by
    ext f
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    exact ⟨And.right,fun m=>⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      DiskCovering.Geometry.CentralPatch.CentralPatchLink.deep_face_subset D.normalizedCover C.root (C.allDeep deep) C.rootDeep f m⟩,m⟩⟩
  have n := incident_card_eq_neighbor_card D.normalizedCover (mem_interiorSites.mp C.root.property)
  rw [Fintype.card_subtype,sc] at n
  have eq := Finset.card_filter_add_card_filter_not (s:=Q) (fun f=>C.root.val∈f.val)
  rw [full,n,DiskCovering.N24.Lower.B14.SingleDeepArea.card_eight D C hk hd] at eq
  change (Q.filter (fun f=>C.root.val∉f.val)).card=2
  omega

theorem original_shell_labels (hd : (deepSites D.center).card=1) {f : D.Face}
    (m : f∈shellOnly D C) {v : Fin D.m} (vf : v∈f.val) : ∃ i,C.rim.vertex i=v := by
  obtain ⟨fm,nr⟩ := Finset.mem_filter.mp m
  have vr := (Finset.mem_filter.mp fm).2 vf
  have shell : v∈shellSites D.center := by
    by_contra no
    have deep : v∈deepSites D.center := Finset.mem_sdiff.mpr ⟨originalBlock_subset C.root vr,no⟩
    have rd : C.root.val∈deepSites D.center := Finset.mem_sdiff.mpr ⟨C.root.property,C.rootDeep⟩
    exact nr ((Finset.card_le_one.mp hd.le _ deep _ rd) ▸ vf)
  have k := Finset.mem_inter.mpr (And.intro vr shell)
  rw [←C.rim.vertex_image] at k
  obtain ⟨i,_,e⟩ := Finset.mem_image.mp k
  exact ⟨i,e⟩

/-- Every shell pair is recorded by the parity of its original incidences.
The two off-star faces and the physical rim thus determine the rest of
the central complex, including absent pairs and triangulated chords. -/
theorem pair_parity {f g : D.Face} (fg : f≠g) (off : shellOnly D C={f,g})
    {i j : Fin C.rim.size} (ij : i≠j) :
    let a := C.rim.vertex i
    let b := C.rim.vertex j
    let edge := j=finRotate C.rim.size i ∨ i=finRotate C.rim.size j
    let star := (pairFaces D.center (originalBlock C.root) a b).filter (fun h=>C.root.val∈h.val)
    star.card = ((if edge then 1 else 0) + (if a∈f.val ∧ b∈f.val then 1 else 0) +
      (if a∈g.val ∧ b∈g.val then 1 else 0))%2 := by
  let a := C.rim.vertex i
  let b := C.rim.vertex j
  let T := pairFaces D.center (originalBlock C.root) a b
  let star := T.filter (fun h=>C.root.val∈h.val)
  let rest := T.filter (fun h=>C.root.val∉h.val)
  have ab : a≠b := C.rim.vertex.injective.ne ij
  have ra : C.root.val≠a := fun e=>C.rootDeep (e.symm ▸ (Finset.mem_inter.mp (C.rim.vertex_mem i)).2)
  have rb : C.root.val≠b := fun e=>C.rootDeep (e.symm ▸ (Finset.mem_inter.mp (C.rim.vertex_mem j)).2)
  have one : star.card≤1 := by
    apply Finset.card_le_one.mpr
    intro h hm k km
    obtain ⟨hp,hd⟩ := Finset.mem_filter.mp hm
    obtain ⟨kp,kd⟩ := Finset.mem_filter.mp km
    obtain ⟨_,ha,hb⟩ := mem_pairFaces.mp hp
    obtain ⟨_,ka,kb⟩ := mem_pairFaces.mp kp
    exact Subtype.ext ((face_vertices_of_three D.normalizedCover h ra rb ab hd ha hb).trans
      (face_vertices_of_three D.normalizedCover k ra rb ab kd ka kb).symm)
  have double : T.card≤2 := pair_card_le_two D.normalizedCover _ ab
  have remEq : rest=({f,g} : Finset D.Face).filter (fun h=>a∈h.val ∧ b∈h.val) := by
    rw [←off]
    ext h
    simp only [rest,T,shellOnly,pairFaces,Finset.mem_filter]
    tauto
  have remainder : rest.card=(if a∈f.val ∧ b∈f.val then 1 else 0)+
      (if a∈g.val ∧ b∈g.val then 1 else 0) := by
    rw [remEq, Finset.filter_insert, Finset.filter_singleton]
    by_cases x : a ∈ f.val ∧ b ∈ f.val <;> by_cases y : a ∈ g.val ∧ b ∈ g.val
    · simp [x, y, Finset.card_pair fg]
    · simp [x, y]
    · simp [x, y]
    · simp [x, y]
  have rim : T.card=1 ↔ j=finRotate C.rim.size i ∨ i=finRotate C.rim.size j := by
    rw [show T.card=1 ↔ _ from pair_card_one_iff_rim D.normalizedCover ab,C.rim.rim_pair_iff_cycle]
    constructor
    · rintro ⟨k,(⟨h,e⟩|⟨h,e⟩)⟩
      · exact Or.inl ((C.rim.vertex.injective e).trans (congrArg _ (C.rim.vertex.injective h).symm))
      · exact Or.inr ((C.rim.vertex.injective e).trans (congrArg _ (C.rim.vertex.injective h).symm))
    · rintro (h|h)
      · exact ⟨i,Or.inl ⟨rfl,congrArg _ h⟩⟩
      · exact ⟨j,Or.inr ⟨rfl,congrArg _ h⟩⟩
  have size : star.card+rest.card=T.card := Finset.card_filter_add_card_filter_not (s:=T) (fun h=>C.root.val∈h.val)
  rw [remainder] at size
  change star.card=_
  change star.card=((if j=finRotate C.rim.size i ∨ i=finRotate C.rim.size j then 1 else 0)+
    (if a∈f.val ∧ b∈f.val then 1 else 0)+(if a∈g.val ∧ b∈g.val then 1 else 0))%2
  split_ifs at * <;> omega

def vertex (size : C.rim.size=8) (i : Fin 8) := C.rim.vertex (i.cast size.symm)

def labels (size : C.rim.size=8) (f : D.Face) :=
  Finset.univ.filter (fun i : Fin 8=>vertex D C size i∈f.val)

def rimEdge (e : Finset (Fin 8)) := Finset.univ.checkAny fun i : Fin 8 =>
  decide (e={i,finRotate 8 i})

def deepPairs (f g : Finset (Fin 8)) : Finset (Finset (Fin 8)) :=
  ((Finset.univ : Finset (Fin 8)).powersetCard 2).filter fun e =>
    ((if rimEdge e then 1 else 0)+(if e⊆f then 1 else 0)+(if e⊆g then 1 else 0))%2=1

private theorem vertex_inj (hk : C.rim.size=8) : Function.Injective (vertex D C hk) :=
  fun _ _ e => Fin.cast_injective _ (C.rim.vertex.injective e)

private theorem image_labels (hk : C.rim.size=8) (hd : (deepSites D.center).card=1)
    {f : D.Face} (sub : f.val⊆originalBlock C.root) :
    (labels D C hk f).image (vertex D C hk)=f.val.erase C.root.val := by
  ext v
  constructor
  · rintro m
    obtain ⟨i,mem,rfl⟩ := Finset.mem_image.mp m
    have sh := (Finset.mem_inter.mp (C.rim.vertex_mem (i.cast hk.symm))).2
    exact Finset.mem_erase.mpr ⟨fun e=>C.rootDeep (e ▸ sh),(Finset.mem_filter.mp mem).2⟩
  · intro m
    obtain ⟨neq,vm⟩ := Finset.mem_erase.mp m
    have sh : v∈shellSites D.center := by
      by_contra bad
      have vDeep : v∈deepSites D.center := Finset.mem_sdiff.mpr ⟨originalBlock_subset C.root (sub vm),bad⟩
      have rDeep : C.root.val∈deepSites D.center := Finset.mem_sdiff.mpr ⟨C.root.property,C.rootDeep⟩
      exact neq (Finset.card_le_one.mp hd.le _ vDeep _ rDeep)
    have inside := Finset.mem_inter.mpr (And.intro (sub vm) sh)
    rw [←C.rim.vertex_image] at inside
    obtain ⟨j,_,e⟩ := Finset.mem_image.mp inside
    let i := j.cast hk
    have same : vertex D C hk i=v := e
    exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,same.symm ▸ vm⟩,same⟩

private theorem pair_rim (hk : C.rim.size=8) {i j : Fin 8} (ne : i≠j) :
    rimEdge {i,j}=true ↔ j.cast hk.symm=finRotate C.rim.size (i.cast hk.symm) ∨
      i.cast hk.symm=finRotate C.rim.size (j.cast hk.symm) := by
  have un (k : Fin 8) : (finRotate 8 k).cast hk.symm=finRotate C.rim.size (k.cast hk.symm) := by
    apply Fin.ext
    change (finRotate 8 k).val=(finRotate C.rim.size _).val
    rw [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val,DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val]
    change (k.val+1)%8=(k.val+1)%C.rim.size
    rw [hk]
  constructor
  · intro h
    obtain ⟨k,_,eq⟩ := (Finset.checkAny_eq_true _ _).mp h
    have E := of_decide_eq_true eq
    have im : i=k ∨ i=finRotate 8 k := by
      have v : i∈({k,finRotate 8 k}:Finset (Fin 8)) := E ▸ Finset.mem_insert_self _ _
      simpa using v
    have jm : j=k ∨ j=finRotate 8 k := by
      have v : j∈({k,finRotate 8 k}:Finset (Fin 8)) := E ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      simpa using v
    rcases im with si | si <;> rcases jm with sj | sj
    · exact False.elim (ne (si.trans sj.symm))
    · have hs : j = finRotate 8 i := sj.trans (congrArg (finRotate 8) si.symm)
      exact Or.inl ((congrArg (Fin.cast hk.symm) hs).trans (un i))
    · have hs : i = finRotate 8 j := si.trans (congrArg (finRotate 8) sj.symm)
      exact Or.inr ((congrArg (Fin.cast hk.symm) hs).trans (un j))
    · exact False.elim (ne (si.trans sj.symm))
  · intro w
    apply (Finset.checkAny_eq_true _ _).mpr
    rcases w with wi|wj
    · rw [←un] at wi
      have e : j=finRotate 8 i := Fin.cast_injective _ wi
      exact ⟨i,Finset.mem_univ _,decide_eq_true (by rw [e])⟩
    · rw [←un] at wj
      have e : i=finRotate 8 j := Fin.cast_injective _ wj
      exact ⟨j,Finset.mem_univ _,decide_eq_true (by rw [e,Finset.pair_comm])⟩

/-- The labelled six star pairs, computed from the two shell triangles,
are exactly the six original incident faces, after deleting their deep
vertex. The source labelling is induced by the actual rim cycle. -/
theorem original_pairs (hR : R≤comparisonRadius) (hb : D.B=14) (hk : C.rim.size=8)
    (hd : (deepSites D.center).card=1) :
    ∃ f g : D.Face,let F := labels D C hk f; let G := labels D C hk g
      f≠g ∧ shellOnly D C={f,g} ∧ F.card=3 ∧ G.card=3 ∧ F≠G ∧
      (deepPairs F G).card=6 ∧ (deepPairs F G)=
        ((faces D.center (originalBlock C.root)).filter (fun h=>C.root.val∈h.val)).image (labels D C hk) := by
  obtain ⟨f,g,fg,off⟩ := Finset.card_eq_two.mp (two_shell_faces D C hR hb hk hd)
  let L := labels D C hk
  let S := (faces D.center (originalBlock C.root)).filter (fun h=>C.root.val∈h.val)
  have fin : f∈shellOnly D C := by rw [off]; simp
  have gin : g∈shellOnly D C := by rw [off]; simp
  have sub {u : D.Face} (m : u∈faces D.center (originalBlock C.root)) : u.val⊆originalBlock C.root :=
    (Finset.mem_filter.mp m).2
  have im {u : D.Face} (m : u∈shellOnly D C) : (L u).image (vertex D C hk)=u.val := by
    obtain ⟨inside,other⟩ := Finset.mem_filter.mp m
    simpa only [Finset.erase_eq_of_notMem other] using image_labels D C hk hd (sub inside)
  have card {u : D.Face} (m : u∈shellOnly D C) : (L u).card=3 := by
    rw [←Finset.card_image_of_injective _ (vertex_inj D C hk),im m,u.card]
  have different : L f≠L g := by
    intro he; exact fg (Subtype.ext ((im fin).symm.trans ((congrArg _ he).trans (im gin))))
  have sc : S.card=6 := by
    have split := Finset.card_filter_add_card_filter_not (s:=faces D.center (originalBlock C.root))
      (fun f=>C.root.val∈f.val)
    change S.card+(shellOnly D C).card=_ at split
    rw [two_shell_faces D C hR hb hk hd,DiskCovering.N24.Lower.B14.SingleDeepArea.card_eight D C hk hd] at split
    omega
  have injective : Set.InjOn L (↑S) := by
    intro a ha b hb eq
    have aa := Finset.mem_filter.mp ha
    have bb := Finset.mem_filter.mp hb
    have va := image_labels D C hk hd (sub aa.1)
    have vb := image_labels D C hk hd (sub bb.1)
    have same : a.val.erase C.root.val=b.val.erase C.root.val :=
      va.symm.trans ((congrArg (Finset.image (vertex D C hk)) eq).trans vb)
    exact Subtype.ext (by
      rw [←Finset.insert_erase aa.2,←Finset.insert_erase bb.2,same])
  have each {u : D.Face} (m : u∈S) : (L u).card=2 := by
    obtain ⟨inside,ru⟩ := Finset.mem_filter.mp m
    rw [←Finset.card_image_of_injective _ (vertex_inj D C hk),
      image_labels D C hk hd (sub inside),Finset.card_erase_of_mem ru,u.card]
  have same : deepPairs (L f) (L g)=S.image L := by
    ext e
    by_cases ec : e.card=2
    · obtain ⟨i,j,ne,rfl⟩ := Finset.card_eq_two.mp ec
      let a := vertex D C hk i
      let b := vertex D C hk j
      let T := (pairFaces D.center (originalBlock C.root) a b).filter (fun h=>C.root.val∈h.val)
      have original := pair_parity D C fg off (i:=i.cast hk.symm) (j:=j.cast hk.symm)
        (fun h => ne (Fin.cast_injective _ h))
      have side (q : D.Face) : ({i,j} : Finset (Fin 8))⊆L q ↔ a∈q.val ∧ b∈q.val := by
        simp only [L, labels, Finset.insert_subset_iff, Finset.singleton_subset_iff,
          Finset.mem_filter, Finset.mem_univ, true_and, a, b]
      have rimEq := pair_rim D C hk ne
      have size : T.card=((if rimEdge {i,j} then 1 else 0)+(if {i,j}⊆L f then 1 else 0)+
          (if {i,j}⊆L g then 1 else 0))%2 := by
        have rebound :
            T.card = (((if j.cast hk.symm = finRotate C.rim.size (i.cast hk.symm) ∨
              i.cast hk.symm = finRotate C.rim.size (j.cast hk.symm) then 1 else 0) +
              (if a ∈ f.val ∧ b ∈ f.val then 1 else 0) +
              (if a ∈ g.val ∧ b ∈ g.val then 1 else 0)) % 2) := original
        simpa only [side, rimEq] using rebound
      have spec : ({i,j} : Finset (Fin 8))∈deepPairs (L f) (L g) ↔ T.card=1 := by
        simp [deepPairs,Finset.mem_powersetCard,ne,size]
      rw [spec]
      constructor
      · intro one
        obtain ⟨u,um⟩ := Finset.card_pos.mp (by omega : 0<T.card)
        obtain ⟨q,ru⟩ := Finset.mem_filter.mp um
        obtain ⟨su,ma,mb⟩ := mem_pairFaces.mp q
        have m : u∈S := Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,su⟩,ru⟩
        have eq : ({i,j} : Finset (Fin 8))=L u := Finset.eq_of_subset_of_card_le
          ((side u).mpr ⟨ma,mb⟩) (by rw [each m]; simp [ne])
        exact Finset.mem_image.mpr ⟨u,m,eq.symm⟩
      · intro m
        obtain ⟨u,um,ue⟩ := Finset.mem_image.mp m
        have sides := (side u).mp ue.symm.subset
        have h := Finset.mem_filter.mp um
        have inT : u∈T := Finset.mem_filter.mpr ⟨mem_pairFaces.mpr ⟨sub h.1,sides⟩,h.2⟩
        have pos := Finset.card_pos.mpr ⟨u,inT⟩
        omega
    · constructor
      · intro m; exact False.elim (ec (Finset.mem_powersetCard.mp (Finset.mem_filter.mp m).1).2)
      · intro m; obtain ⟨u,um,rfl⟩ := Finset.mem_image.mp m; exact False.elim (ec (each um))
  exact ⟨f,g,fg,off,card fin,card gin,different,
    by rw [same,Finset.card_image_iff.mpr injective,sc],same⟩

end
end DiskCovering.N24.Lower.B14.LeafCore
