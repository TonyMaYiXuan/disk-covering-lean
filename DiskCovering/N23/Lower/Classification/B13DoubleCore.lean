module

public import DiskCovering.N23.Lower.Classification.B13UniqueDegrees
public import DiskCovering.N23.Lower.Classification.CentralWheel

@[expose] public section

/-! The actual adjacent-double-deep B13 core.  A common neighbor is the
third vertex of an original face, by the proved no-separating-triangle
theorem.  Exact original-face counts then rule out a deep five and any
pure-shallow central face.  No ear decomposition is assumed. -/
namespace DiskCovering.N23.Lower.Classification.StrictVoronoiCover
open DiskCovering.N23.Lower.Geometry.Classification.StrictVoronoiCover (mem_starFaces)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarBudget
open scoped BigOperators Classical
noncomputable section
variable (D : StrictVoronoiCover)

def commonNeighbors (x y : Fin D.m) : Finset (Fin D.m) :=
  neighbors D.center x ∩ neighbors D.center y

theorem face_third_exists {x y : Fin D.m} {f : D.Face}
    (hx : x∈f.val) (_hy : y∈f.val) : ∃ z∈f.val,x≠z ∧ y≠z := by
  let g : IncidentFace D.center x := ⟨f,hx⟩
  by_cases he : y=other g 0
  · refine ⟨other g 1,other_mem g 1,(other_ne g 1).symm,?_⟩
    rw [he]
    exact other_distinct g
  · exact ⟨other g 0,other_mem g 0,(other_ne g 0).symm,he⟩

abbrev SharedFace (x y : Fin D.m) := {f // f∈D.starFaces x∩D.starFaces y}

def sharedThird {x y : Fin D.m} (f : D.SharedFace x y) : Fin D.m :=
  Classical.choose (D.face_third_exists
    (((DiskCovering.N23.Lower.Geometry.Classification.StrictVoronoiCover.mem_starFaces D) x f.val).mp (Finset.mem_inter.mp f.property).1)
    (((DiskCovering.N23.Lower.Geometry.Classification.StrictVoronoiCover.mem_starFaces D) y f.val).mp (Finset.mem_inter.mp f.property).2))

theorem sharedThird_spec {x y : Fin D.m} (f : D.SharedFace x y) :
    D.sharedThird f∈f.val.val ∧ x≠D.sharedThird f ∧ y≠D.sharedThird f :=
  Classical.choose_spec (D.face_third_exists
    (((DiskCovering.N23.Lower.Geometry.Classification.StrictVoronoiCover.mem_starFaces D) x f.val).mp (Finset.mem_inter.mp f.property).1)
    (((DiskCovering.N23.Lower.Geometry.Classification.StrictVoronoiCover.mem_starFaces D) y f.val).mp (Finset.mem_inter.mp f.property).2))

theorem sharedFace_vertices {x y : Fin D.m} (hxy : x≠y) (f : D.SharedFace x y) :
    f.val.val={x,y,D.sharedThird f} :=
  f.val.eq_three_members hxy (D.sharedThird_spec f).2.1 (D.sharedThird_spec f).2.2
    (((DiskCovering.N23.Lower.Geometry.Classification.StrictVoronoiCover.mem_starFaces D) x f.val).mp (Finset.mem_inter.mp f.property).1)
    (((DiskCovering.N23.Lower.Geometry.Classification.StrictVoronoiCover.mem_starFaces D) y f.val).mp (Finset.mem_inter.mp f.property).2)
    (D.sharedThird_spec f).1

def sharedThirdMap {x y : Fin D.m} (f : D.SharedFace x y) :
    {z // z∈D.commonNeighbors x y} := by
  refine ⟨D.sharedThird f,Finset.mem_inter.mpr ⟨mem_neighbors.mpr ?_,mem_neighbors.mpr ?_⟩⟩
  · exact ⟨(D.sharedThird_spec f).2.1,D.witness f.val,
      D.witness_nearest f.val (((DiskCovering.N23.Lower.Geometry.Classification.StrictVoronoiCover.mem_starFaces D) x f.val).mp (Finset.mem_inter.mp f.property).1),
      D.witness_nearest f.val (D.sharedThird_spec f).1⟩
  · exact ⟨(D.sharedThird_spec f).2.2,D.witness f.val,
      D.witness_nearest f.val (((DiskCovering.N23.Lower.Geometry.Classification.StrictVoronoiCover.mem_starFaces D) y f.val).mp (Finset.mem_inter.mp f.property).2),
      D.witness_nearest f.val (D.sharedThird_spec f).1⟩

theorem sharedThirdMap_bijective {x y : Fin D.m}
    (hxy : VoronoiAdjacent D.center x y) : Function.Bijective (D.sharedThirdMap (x:=x) (y:=y)) := by
  constructor
  · intro f g hfg
    have he : D.sharedThird f=D.sharedThird g := congrArg Subtype.val hfg
    apply Subtype.ext
    apply Subtype.ext
    rw [D.sharedFace_vertices hxy.1,D.sharedFace_vertices hxy.1,he]
  · intro z
    obtain ⟨hzx,hzy⟩ := Finset.mem_inter.mp z.property
    have hxz := mem_neighbors.mp hzx
    have hyz := mem_neighbors.mp hzy
    obtain ⟨f,hf⟩ := D.three_cycle_is_face hxy hyz
      (voronoiDualGraph_symmetric D.center hxz)
    have hx : x∈f.val := by rw [hf];simp
    have hy : y∈f.val := by rw [hf];simp
    let g : D.SharedFace x y := ⟨f,Finset.mem_inter.mpr
      ⟨((DiskCovering.N23.Lower.Geometry.Classification.StrictVoronoiCover.mem_starFaces D) x f).mpr hx,((DiskCovering.N23.Lower.Geometry.Classification.StrictVoronoiCover.mem_starFaces D) y f).mpr hy⟩⟩
    refine ⟨g,Subtype.ext ?_⟩
    have hm := (D.sharedThird_spec g).1
    change D.sharedThird g∈f.val at hm
    rw [hf] at hm
    simp only [Finset.mem_insert,Finset.mem_singleton] at hm
    exact (hm.resolve_left (D.sharedThird_spec g).2.1.symm).resolve_left
      (D.sharedThird_spec g).2.2.symm

/-- There are exactly two actual common neighbors of an actual interior
edge. Extra separating three-cycles are excluded by geometry above. -/
theorem commonNeighbors_card_two {x y : Fin D.m} (hx : x∈D.interiorSites)
    (hxy : VoronoiAdjacent D.center x y) : (D.commonNeighbors x y).card=2 := by
  have hcard := Fintype.card_congr (Equiv.ofBijective D.sharedThirdMap
    (D.sharedThirdMap_bijective hxy))
  simp only [Fintype.card_coe] at hcard
  rw [D.starFaces_inter_card hx hxy.1,ite_eq_left hxy] at hcard
  exact hcard.symm

theorem centralDeep_inner {x : Fin D.m} (hx : x∈D.centralDeep) : x∈D.interiorSites :=
  D.centralBlock_interior (Finset.mem_sdiff.mp hx).1

theorem deep_neighbors_central {x z : Fin D.m} (hx : x∈D.centralDeep)
    (hz : z∈neighbors D.center x) : z∈D.centralBlock :=
  block_deep_neighbors D.centralRoot (deep_bypass D.normalizedCover)
    (Finset.mem_sdiff.mp hx).1 (Finset.mem_sdiff.mp hx).2 (mem_neighbors.mp hz)

theorem deep_star_central {x : Fin D.m} (hx : x∈D.centralDeep) :
    D.starFaces x⊆D.centralFaces := by
  intro f hf
  apply (D.mem_centralFaces f).mpr
  exact DiskCovering.Geometry.CentralPatch.CentralPatchLink.deep_face_subset D.normalizedCover D.centralRoot
    (Finset.mem_sdiff.mp hx).1 (Finset.mem_sdiff.mp hx).2 f
    (((DiskCovering.N23.Lower.Geometry.Classification.StrictVoronoiCover.mem_starFaces D) x f).mp hf)

theorem b13_deep_pair (hB : D.B=13) {x y : Fin D.m}
    (hx : x∈D.centralDeep) (hy : y∈D.centralDeep) (hxy : x≠y) :
    D.centralDeep={x,y} := by
  apply (Finset.eq_of_subset_of_card_le ?_ ?_).symm
  · intro z hz
    rcases (show z=x ∨ z=y by simpa using hz) with rfl | rfl <;> assumption
  · rw [(D.b13_eight_two_counts hB).2.2.2.1]
    simp [hxy]

def deepShellNeighbors (x : Fin D.m) : Finset (Fin D.m) :=
  neighbors D.center x∩D.centralShell

theorem deep_shell_neighbors_eq_erase (hB : D.B=13) {x y : Fin D.m}
    (hx : x∈D.centralDeep) (hy : y∈D.centralDeep)
    (hxy : VoronoiAdjacent D.center x y) :
    D.deepShellNeighbors x=(neighbors D.center x).erase y := by
  have hpair := D.b13_deep_pair hB hx hy hxy.1
  ext z
  constructor
  · intro hz
    obtain ⟨hn,hs⟩ := Finset.mem_inter.mp hz
    refine Finset.mem_erase.mpr ⟨?_,hn⟩
    intro he
    exact (Finset.mem_sdiff.mp hy).2 (he ▸ (Finset.mem_inter.mp hs).2)
  · intro hz
    obtain ⟨hzy,hn⟩ := Finset.mem_erase.mp hz
    have hQ := D.deep_neighbors_central hx hn
    refine Finset.mem_inter.mpr ⟨hn,Finset.mem_inter.mpr ⟨hQ,?_⟩⟩
    by_contra hs
    have hd : z∈D.centralDeep := Finset.mem_sdiff.mpr ⟨hQ,hs⟩
    rw [hpair] at hd
    rcases (show z=x ∨ z=y by simpa using hd) with he | he
    · subst z
      exact self_not_neighbor D.center x hn
    · exact hzy he

theorem deep_shell_neighbors_card (hB : D.B=13) {x y : Fin D.m}
    (hx : x∈D.centralDeep) (hy : y∈D.centralDeep)
    (hxy : VoronoiAdjacent D.center x y) :
    (D.deepShellNeighbors x).card+1=D.degree x := by
  rw [D.deep_shell_neighbors_eq_erase hB hx hy hxy]
  exact Finset.card_erase_add_one (mem_neighbors.mpr hxy)

theorem deep_common_shell (hB : D.B=13) {x y : Fin D.m}
    (hx : x∈D.centralDeep) (hy : y∈D.centralDeep) (hxy : x≠y) :
    D.commonNeighbors x y⊆D.centralShell := by
  intro z hz
  obtain ⟨hzx,hzy⟩ := Finset.mem_inter.mp hz
  have hQ := D.deep_neighbors_central hx hzx
  refine Finset.mem_inter.mpr ⟨hQ,?_⟩
  by_contra hs
  have hd : z∈D.centralDeep := Finset.mem_sdiff.mpr ⟨hQ,hs⟩
  rw [D.b13_deep_pair hB hx hy hxy] at hd
  rcases (show z=x ∨ z=y by simpa using hd) with he | he
  · subst z
    exact self_not_neighbor D.center x hzx
  · subst z
    exact self_not_neighbor D.center y hzy

theorem deep_shell_inter_eq_common (hB : D.B=13) {x y : Fin D.m}
    (hx : x∈D.centralDeep) (hy : y∈D.centralDeep) (hxy : x≠y) :
    D.deepShellNeighbors x∩D.deepShellNeighbors y=D.commonNeighbors x y := by
  ext z
  constructor
  · rintro hz
    obtain ⟨hxz,hyz⟩ := Finset.mem_inter.mp hz
    exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hxz).1,(Finset.mem_inter.mp hyz).1⟩
  · intro hz
    obtain ⟨hxz,hyz⟩ := Finset.mem_inter.mp hz
    have hs := D.deep_common_shell hB hx hy hxy hz
    exact Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hxz,hs⟩,Finset.mem_inter.mpr ⟨hyz,hs⟩⟩

theorem deep_shell_union_card (hB : D.B=13) {x y : Fin D.m}
    (hx : x∈D.centralDeep) (hy : y∈D.centralDeep)
    (hxy : VoronoiAdjacent D.center x y) :
    (D.deepShellNeighbors x∪D.deepShellNeighbors y).card+4=D.degree x+D.degree y := by
  have hxcard := D.deep_shell_neighbors_card hB hx hy hxy
  have hycard := D.deep_shell_neighbors_card hB hy hx (voronoiDualGraph_symmetric D.center hxy)
  have h := Finset.card_union_add_card_inter (D.deepShellNeighbors x) (D.deepShellNeighbors y)
  rw [D.deep_shell_inter_eq_common hB hx hy hxy.1,
    D.commonNeighbors_card_two (D.centralDeep_inner hx) hxy] at h
  omega

theorem b13_central_faces_ten (hB : D.B=13) : D.centralFaces.card=10 := by
  obtain ⟨_,_,hs,hz,_,_⟩ := D.b13_eight_two_counts hB
  have h := D.central_face_count'
  have hQ := D.centralBlock_card
  omega

def centralStarFaces (a : Fin D.m) : Finset D.Face := D.starFaces a∩D.centralFaces

theorem external_star_faces_image (i : Fin D.centralBoundary.size) :
    Finset.univ.image (D.externalStar i).face=
      D.starFaces (D.centralBoundary.vertex i) \ D.centralFaces := by
  ext f
  constructor
  · intro hf
    obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hf
    apply Finset.mem_sdiff.mpr
    constructor
    · apply ((DiskCovering.N23.Lower.Geometry.Classification.StrictVoronoiCover.mem_starFaces D) _ _).mpr
      rw [(D.externalStar i).face_vertices]
      simp
    · intro hc
      exact (D.externalStar i).face_allowed k ((D.mem_centralFaces _).mp hc)
  · intro hf
    obtain ⟨hs,hc⟩ := Finset.mem_sdiff.mp hf
    obtain ⟨k,hk⟩ := (D.externalStar i).face_complete f
      (fun h => hc ((D.mem_centralFaces f).mpr h)) (((DiskCovering.N23.Lower.Geometry.Classification.StrictVoronoiCover.mem_starFaces D) _ f).mp hs)
    exact Finset.mem_image.mpr ⟨k,Finset.mem_univ _,hk⟩

theorem shallow_star_face_count (i : Fin D.centralBoundary.size) :
    D.degree (D.centralBoundary.vertex i)=
      (D.centralStarFaces (D.centralBoundary.vertex i)).card+D.fanLength i+2 := by
  have h := Finset.card_sdiff_add_card_inter (D.starFaces (D.centralBoundary.vertex i)) D.centralFaces
  rw [← D.external_star_faces_image,Finset.card_image_of_injective _
    (D.externalStar i).face.injective,Finset.card_univ,Fintype.card_fin,
    D.starFaces_card (mem_interiorSites.mpr (D.centralVertex_inner i))] at h
  have hlen := D.externalStar_length i
  change _+(D.centralStarFaces (D.centralBoundary.vertex i)).card=_ at h
  omega

theorem shallow_degree_le_central_add_four (hB : D.B=13)
    (i : Fin D.centralBoundary.size) :
    D.degree (D.centralBoundary.vertex i)≤
      (D.centralStarFaces (D.centralBoundary.vertex i)).card+4 := by
  have h := D.shallow_star_face_count i
  have hf := D.b13_all_fans_le_two hB i
  omega

theorem b13_deep_five_false (hB : D.B=13) {x y : Fin D.m}
    (hx : x∈D.centralDeep) (hy : y∈D.centralDeep)
    (hxy : VoronoiAdjacent D.center x y) (hdx : D.degree x=5) : False := by
  obtain ⟨t,ht,ht5,hother⟩ := D.b13_unique_degree_sequence hB
  have hxI := D.centralDeep_inner hx
  have hyI := D.centralDeep_inner hy
  have hxt : x=t := by
    by_contra hn
    have hh := hother x hxI hn
    omega
  subst t
  have hdy : D.degree y=6 := hother y hyI hxy.1.symm
  let N := D.deepShellNeighbors x∪D.deepShellNeighbors y
  have hN : N.card=7 := by
    have h := D.deep_shell_union_card hB hx hy hxy
    change N.card+4=D.degree x+D.degree y at h
    omega
  have hs8 := (D.b13_eight_two_counts hB).2.2.1
  have hex : ∃ s∈D.centralShell,s∉N := by
    by_contra hn
    push Not at hn
    have hc := Finset.card_le_card hn
    rw [hs8,hN] at hc
    omega
  obtain ⟨s,hs,hsN⟩ := hex
  have hsI := D.centralBlock_interior (Finset.mem_inter.mp hs).1
  have hsx : s≠x := by
    intro he
    exact (Finset.mem_sdiff.mp hx).2 (he ▸ (Finset.mem_inter.mp hs).2)
  have hsy : s≠y := by
    intro he
    exact (Finset.mem_sdiff.mp hy).2 (he ▸ (Finset.mem_inter.mp hs).2)
  have hs6 : D.degree s=6 := hother s hsI hsx
  let K := D.starFaces x∪D.starFaces y
  have hKC : K⊆D.centralFaces := Finset.union_subset (D.deep_star_central hx) (D.deep_star_central hy)
  have hK : K.card=9 := by
    have hh := Finset.card_union_add_card_inter (D.starFaces x) (D.starFaces y)
    rw [D.starFaces_card hxI,D.starFaces_card hyI,D.starFaces_inter_card hxI hxy.1,
      ite_eq_left hxy,hdx,hdy] at hh
    change K.card+2=5+6 at hh
    omega
  have hmissing : (D.centralFaces \ K).card=1 := by
    have hh := Finset.card_sdiff_add_card_eq_card hKC
    rw [D.b13_central_faces_ten hB,hK] at hh
    omega
  have hstar : D.centralStarFaces s⊆D.centralFaces \ K := by
    intro f hf
    obtain ⟨hfs,hfc⟩ := Finset.mem_inter.mp hf
    have hsm := ((DiskCovering.N23.Lower.Geometry.Classification.StrictVoronoiCover.mem_starFaces D) s f).mp hfs
    refine Finset.mem_sdiff.mpr ⟨hfc,?_⟩
    intro hk
    rcases Finset.mem_union.mp hk with hfx | hfy
    · have hxadj : s∈neighbors D.center x := mem_neighbors.mpr
        ⟨hsx.symm,D.witness f,D.witness_nearest f (((DiskCovering.N23.Lower.Geometry.Classification.StrictVoronoiCover.mem_starFaces D) x f).mp hfx),
          D.witness_nearest f hsm⟩
      exact hsN (Finset.mem_union.mpr (Or.inl (Finset.mem_inter.mpr ⟨hxadj,hs⟩)))
    · have hyadj : s∈neighbors D.center y := mem_neighbors.mpr
        ⟨hsy.symm,D.witness f,D.witness_nearest f (((DiskCovering.N23.Lower.Geometry.Classification.StrictVoronoiCover.mem_starFaces D) y f).mp hfy),
          D.witness_nearest f hsm⟩
      exact hsN (Finset.mem_union.mpr (Or.inr (Finset.mem_inter.mpr ⟨hyadj,hs⟩)))
  have hstar1 : (D.centralStarFaces s).card≤1 := by
    have hh := Finset.card_le_card hstar
    rwa [hmissing] at hh
  have hsimage : s∈Finset.univ.image D.centralBoundary.vertex := by
    rw [D.centralBoundary.vertex_image]
    exact hs
  obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hsimage
  have hd := D.shallow_degree_le_central_add_four hB i
  rw [hi,hs6] at hd
  omega

theorem b13_adjacent_deep_degree_six (hB : D.B=13) {x y : Fin D.m}
    (hx : x∈D.centralDeep) (hy : y∈D.centralDeep)
    (hxy : VoronoiAdjacent D.center x y) : D.degree x=6 ∧ D.degree y=6 := by
  have hs := (D.b13_eight_two_counts hB).2.2.1
  have hdx := D.b13_eight_degree_bounds hB hs (D.centralDeep_inner hx)
  have hdy := D.b13_eight_degree_bounds hB hs (D.centralDeep_inner hy)
  constructor
  · by_contra hn
    have h5 : D.degree x=5 := by omega
    exact D.b13_deep_five_false hB hx hy hxy h5
  · by_contra hn
    have h5 : D.degree y=5 := by omega
    exact D.b13_deep_five_false hB hy hx (voronoiDualGraph_symmetric D.center hxy) h5

/-- The two complete six-stars exhaust the ten original central faces.
In particular no pure-shallow central ear face remains. -/
theorem b13_double_stars_complete (hB : D.B=13) {x y : Fin D.m}
    (hx : x∈D.centralDeep) (hy : y∈D.centralDeep)
    (hxy : VoronoiAdjacent D.center x y) :
    D.starFaces x∪D.starFaces y=D.centralFaces := by
  have hsub := Finset.union_subset (D.deep_star_central hx) (D.deep_star_central hy)
  apply Finset.eq_of_subset_of_card_le hsub
  obtain ⟨hdx,hdy⟩ := D.b13_adjacent_deep_degree_six hB hx hy hxy
  have hh := Finset.card_union_add_card_inter (D.starFaces x) (D.starFaces y)
  rw [D.starFaces_card (D.centralDeep_inner hx),D.starFaces_card (D.centralDeep_inner hy),
    D.starFaces_inter_card (D.centralDeep_inner hx) hxy.1,ite_eq_left hxy,hdx,hdy] at hh
  rw [D.b13_central_faces_ten hB]
  omega

theorem b13_double_shallow_neighbors_complete (hB : D.B=13) {x y : Fin D.m}
    (hx : x∈D.centralDeep) (hy : y∈D.centralDeep)
    (hxy : VoronoiAdjacent D.center x y) :
    D.deepShellNeighbors x∪D.deepShellNeighbors y=D.centralShell := by
  apply Finset.eq_of_subset_of_card_le ?_ ?_
  · intro z hz
    rcases Finset.mem_union.mp hz with hz | hz <;> exact (Finset.mem_inter.mp hz).2
  · have hh := D.deep_shell_union_card hB hx hy hxy
    obtain ⟨hdx,hdy⟩ := D.b13_adjacent_deep_degree_six hB hx hy hxy
    rw [(D.b13_eight_two_counts hB).2.2.1]
    omega

theorem deep_ne_rim {x : Fin D.m} (hx : x∈D.centralDeep)
    (i : Fin D.centralBoundary.size) : x≠D.centralBoundary.vertex i := by
  intro he
  exact (Finset.mem_sdiff.mp hx).2 (he.symm ▸ (Finset.mem_inter.mp (D.centralBoundary.vertex_mem i)).2)

theorem b13_double_insideFace_vertices (hB : D.B=13) {x y : Fin D.m}
    (hx : x∈D.centralDeep) (hy : y∈D.centralDeep)
    (hxy : VoronoiAdjacent D.center x y) (i : Fin D.centralBoundary.size) :
    ∃ z∈D.centralDeep,(D.centralBoundary.insideFace i).val=
      {D.centralBoundary.vertex i,D.centralBoundary.vertex (finRotate D.centralBoundary.size i),z} := by
  let f := D.centralBoundary.insideFace i
  have hfC : f∈D.centralFaces := (D.mem_centralFaces f).mpr (D.centralBoundary.inside_subset i)
  rw [← D.b13_double_stars_complete hB hx hy hxy] at hfC
  obtain ⟨_,_,ha,hb,hab,_,_⟩ := directed_edge_owners D.normalizedCover f
    (D.centralBoundary.inside_edge i)
  rcases Finset.mem_union.mp hfC with hfx | hfy
  · refine ⟨x,hx,?_⟩
    exact f.eq_three_members hab (D.deep_ne_rim hx i).symm (D.deep_ne_rim hx _).symm
      ha hb (((DiskCovering.N23.Lower.Geometry.Classification.StrictVoronoiCover.mem_starFaces D) x f).mp hfx)
  · refine ⟨y,hy,?_⟩
    exact f.eq_three_members hab (D.deep_ne_rim hy i).symm (D.deep_ne_rim hy _).symm
      ha hb (((DiskCovering.N23.Lower.Geometry.Classification.StrictVoronoiCover.mem_starFaces D) y f).mp hfy)

theorem b13_double_insideFace_rim_members (hB : D.B=13) {x y : Fin D.m}
    (hx : x∈D.centralDeep) (hy : y∈D.centralDeep)
    (hxy : VoronoiAdjacent D.center x y) (i j : Fin D.centralBoundary.size) :
    D.centralBoundary.vertex j∈(D.centralBoundary.insideFace i).val ↔
      j=i ∨ j=finRotate D.centralBoundary.size i := by
  obtain ⟨z,hz,hf⟩ := D.b13_double_insideFace_vertices hB hx hy hxy i
  rw [hf]
  simp only [Finset.mem_insert,Finset.mem_singleton]
  constructor
  · rintro (he | he | he)
    · exact Or.inl (D.centralBoundary.vertex.injective he)
    · exact Or.inr (D.centralBoundary.vertex.injective he)
    · exact (D.deep_ne_rim hz j he.symm).elim
  · rintro (rfl | rfl) <;> simp

theorem b13_double_insideFace_injective (hB : D.B=13) {x y : Fin D.m}
    (hx : x∈D.centralDeep) (hy : y∈D.centralDeep)
    (hxy : VoronoiAdjacent D.center x y) : Function.Injective D.centralBoundary.insideFace := by
  intro i j hij
  have hi : i=j ∨ i=finRotate D.centralBoundary.size j := by
    apply (D.b13_double_insideFace_rim_members hB hx hy hxy j i).mp
    rw [← hij]
    exact (D.b13_double_insideFace_rim_members hB hx hy hxy i i).mpr (Or.inl rfl)
  have hn : finRotate D.centralBoundary.size i=j ∨
      finRotate D.centralBoundary.size i=finRotate D.centralBoundary.size j := by
    apply (D.b13_double_insideFace_rim_members hB hx hy hxy j _).mp
    rw [← hij]
    exact (D.b13_double_insideFace_rim_members hB hx hy hxy i _).mpr (Or.inr rfl)
  rcases hi with he | he
  · exact he
  rcases hn with hn | hn
  · have hf := D.centralBoundary.inside_edge i
    have hp : (D.centralBoundary.vertex i,D.centralBoundary.vertex (finRotate D.centralBoundary.size i))=
        (D.centralBoundary.vertex (finRotate D.centralBoundary.size j),D.centralBoundary.vertex j) :=
      Prod.ext (congrArg D.centralBoundary.vertex he) (congrArg D.centralBoundary.vertex hn)
    rw [hij,hp] at hf
    exact (DiskCovering.Geometry.CentralPatch.CentralPatchIncidence.positive_no_reverse D.normalizedCover _
      (D.centralBoundary.inside_edge j) hf).elim
  · exact (finRotate D.centralBoundary.size).injective hn

theorem b13_rim_faces_disjoint_shared (hB : D.B=13) {x y : Fin D.m}
    (hx : x∈D.centralDeep) (hy : y∈D.centralDeep)
    (hxy : VoronoiAdjacent D.center x y) :
    Disjoint (Finset.univ.image D.centralBoundary.insideFace) (D.starFaces x∩D.starFaces y) := by
  apply Finset.disjoint_left.mpr
  intro f hf hs
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hf
  obtain ⟨z,hz,hf⟩ := D.b13_double_insideFace_vertices hB hx hy hxy i
  have hfx := ((DiskCovering.N23.Lower.Geometry.Classification.StrictVoronoiCover.mem_starFaces D) x _).mp (Finset.mem_inter.mp hs).1
  have hfy := ((DiskCovering.N23.Lower.Geometry.Classification.StrictVoronoiCover.mem_starFaces D) y _).mp (Finset.mem_inter.mp hs).2
  rw [hf] at hfx hfy
  simp only [Finset.mem_insert,Finset.mem_singleton] at hfx hfy
  have hxz : x=z := (hfx.resolve_left (D.deep_ne_rim hx i)).resolve_left (D.deep_ne_rim hx _)
  have hyz : y=z := (hfy.resolve_left (D.deep_ne_rim hy i)).resolve_left (D.deep_ne_rim hy _)
  exact hxy.1 (hxz.trans hyz.symm)

/-- Eight distinct rim faces and exactly the two faces of the original
deep edge are the complete original central face family. -/
theorem b13_double_face_partition (hB : D.B=13) {x y : Fin D.m}
    (hx : x∈D.centralDeep) (hy : y∈D.centralDeep)
    (hxy : VoronoiAdjacent D.center x y) :
    Finset.univ.image D.centralBoundary.insideFace ∪ (D.starFaces x∩D.starFaces y)=
      D.centralFaces := by
  apply Finset.eq_of_subset_of_card_le ?_ ?_
  · intro f hf
    rcases Finset.mem_union.mp hf with hf | hf
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hf
      exact (D.mem_centralFaces _).mpr (D.centralBoundary.inside_subset i)
    · exact D.deep_star_central hx (Finset.mem_inter.mp hf).1
  · rw [Finset.card_union_of_disjoint (D.b13_rim_faces_disjoint_shared hB hx hy hxy),
      Finset.card_image_of_injective _ (D.b13_double_insideFace_injective hB hx hy hxy),
      Finset.card_univ,Fintype.card_fin,D.centralBoundary_size,
      (D.b13_eight_two_counts hB).2.2.1,
      D.starFaces_inter_card (D.centralDeep_inner hx) hxy.1,ite_eq_left hxy,
      D.b13_central_faces_ten hB]

def deepRimFaces (x : Fin D.m) : Finset (Fin D.centralBoundary.size) :=
  Finset.univ.filter (fun i => x∈(D.centralBoundary.insideFace i).val)

theorem b13_deep_star_rim_partition (hB : D.B=13) {x y : Fin D.m}
    (hx : x∈D.centralDeep) (hy : y∈D.centralDeep)
    (hxy : VoronoiAdjacent D.center x y) :
    (D.deepRimFaces x).image D.centralBoundary.insideFace ∪ (D.starFaces x∩D.starFaces y)=
      D.starFaces x := by
  ext f
  constructor
  · intro hf
    rcases Finset.mem_union.mp hf with hf | hf
    · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hf
      exact ((DiskCovering.N23.Lower.Geometry.Classification.StrictVoronoiCover.mem_starFaces D) x _).mpr (Finset.mem_filter.mp hi).2
    · exact (Finset.mem_inter.mp hf).1
  · intro hf
    have hc := D.deep_star_central hx hf
    rw [← D.b13_double_face_partition hB hx hy hxy] at hc
    rcases Finset.mem_union.mp hc with hc | hc
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hc
      exact Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr
        ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,((DiskCovering.N23.Lower.Geometry.Classification.StrictVoronoiCover.mem_starFaces D) x _).mp hf⟩,rfl⟩))
    · exact Finset.mem_union.mpr (Or.inr hc)

theorem b13_deep_rim_faces_four (hB : D.B=13) {x y : Fin D.m}
    (hx : x∈D.centralDeep) (hy : y∈D.centralDeep)
    (hxy : VoronoiAdjacent D.center x y) : (D.deepRimFaces x).card=4 := by
  have hdis : Disjoint ((D.deepRimFaces x).image D.centralBoundary.insideFace)
      (D.starFaces x∩D.starFaces y) :=
    (D.b13_rim_faces_disjoint_shared hB hx hy hxy).mono_left
      (Finset.image_subset_image (Finset.subset_univ _))
  have hh := congrArg Finset.card (D.b13_deep_star_rim_partition hB hx hy hxy)
  rw [Finset.card_union_of_disjoint hdis,
    Finset.card_image_of_injective _ (D.b13_double_insideFace_injective hB hx hy hxy),
    D.starFaces_inter_card (D.centralDeep_inner hx) hxy.1,ite_eq_left hxy,
    D.starFaces_card (D.centralDeep_inner hx),
    (D.b13_adjacent_deep_degree_six hB hx hy hxy).1] at hh
  omega

def sharedAt (x y s : Fin D.m) : Finset D.Face :=
  (D.starFaces x∩D.starFaces y)∩D.starFaces s

theorem sharedAt_card (_hB : D.B=13) {x y : Fin D.m}
    (hx : x∈D.centralDeep) (hy : y∈D.centralDeep)
    (hxy : VoronoiAdjacent D.center x y) (i : Fin D.centralBoundary.size) :
    (D.sharedAt x y (D.centralBoundary.vertex i)).card=
      if D.centralBoundary.vertex i∈D.commonNeighbors x y then 1 else 0 := by
  let s := D.centralBoundary.vertex i
  have hxs : x≠s := D.deep_ne_rim hx i
  have hys : y≠s := D.deep_ne_rim hy i
  have hle : (D.sharedAt x y s).card≤1 := by
    apply Finset.card_le_one.mpr
    intro f hf g hg
    obtain ⟨hfx,hfy,hfs⟩ := show
      f∈D.starFaces x ∧ f∈D.starFaces y ∧ f∈D.starFaces s from
        ⟨(Finset.mem_inter.mp (Finset.mem_inter.mp hf).1).1,
          (Finset.mem_inter.mp (Finset.mem_inter.mp hf).1).2,(Finset.mem_inter.mp hf).2⟩
    obtain ⟨hgx,hgy,hgs⟩ := show
      g∈D.starFaces x ∧ g∈D.starFaces y ∧ g∈D.starFaces s from
        ⟨(Finset.mem_inter.mp (Finset.mem_inter.mp hg).1).1,
          (Finset.mem_inter.mp (Finset.mem_inter.mp hg).1).2,(Finset.mem_inter.mp hg).2⟩
    apply Subtype.ext
    rw [f.eq_three_members hxy.1 hxs hys (((DiskCovering.N23.Lower.Geometry.Classification.StrictVoronoiCover.mem_starFaces D) x f).mp hfx)
      (((DiskCovering.N23.Lower.Geometry.Classification.StrictVoronoiCover.mem_starFaces D) y f).mp hfy) (((DiskCovering.N23.Lower.Geometry.Classification.StrictVoronoiCover.mem_starFaces D) s f).mp hfs),
      g.eq_three_members hxy.1 hxs hys (((DiskCovering.N23.Lower.Geometry.Classification.StrictVoronoiCover.mem_starFaces D) x g).mp hgx)
      (((DiskCovering.N23.Lower.Geometry.Classification.StrictVoronoiCover.mem_starFaces D) y g).mp hgy) (((DiskCovering.N23.Lower.Geometry.Classification.StrictVoronoiCover.mem_starFaces D) s g).mp hgs)]
  have hex : (D.sharedAt x y s).Nonempty ↔ s∈D.commonNeighbors x y := by
    constructor
    · rintro ⟨f,hf⟩
      have hfx := ((DiskCovering.N23.Lower.Geometry.Classification.StrictVoronoiCover.mem_starFaces D) x f).mp (Finset.mem_inter.mp (Finset.mem_inter.mp hf).1).1
      have hfy := ((DiskCovering.N23.Lower.Geometry.Classification.StrictVoronoiCover.mem_starFaces D) y f).mp (Finset.mem_inter.mp (Finset.mem_inter.mp hf).1).2
      have hfs := ((DiskCovering.N23.Lower.Geometry.Classification.StrictVoronoiCover.mem_starFaces D) s f).mp (Finset.mem_inter.mp hf).2
      exact Finset.mem_inter.mpr
        ⟨mem_neighbors.mpr ⟨hxs,D.witness f,D.witness_nearest f hfx,D.witness_nearest f hfs⟩,
          mem_neighbors.mpr ⟨hys,D.witness f,D.witness_nearest f hfy,D.witness_nearest f hfs⟩⟩
    · intro hs
      obtain ⟨hxs',hys'⟩ := Finset.mem_inter.mp hs
      obtain ⟨f,hf⟩ := D.three_cycle_is_face hxy (mem_neighbors.mp hys')
        (voronoiDualGraph_symmetric D.center (mem_neighbors.mp hxs'))
      refine ⟨f,Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨?_,?_⟩,?_⟩⟩
      all_goals apply ((DiskCovering.N23.Lower.Geometry.Classification.StrictVoronoiCover.mem_starFaces D) _ f).mpr;rw [hf];simp
  by_cases hs : s∈D.commonNeighbors x y
  · rw [ite_eq_left hs]
    have hp := Finset.card_pos.mpr (hex.mpr hs)
    exact Nat.le_antisymm hle hp
  · rw [ite_eq_right hs]
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro f hf
    exact hs (hex.mp ⟨f,hf⟩)

theorem b13_shallow_central_star_partition (hB : D.B=13) {x y : Fin D.m}
    (hx : x∈D.centralDeep) (hy : y∈D.centralDeep)
    (hxy : VoronoiAdjacent D.center x y) (i : Fin D.centralBoundary.size) :
    D.centralStarFaces (D.centralBoundary.vertex i)=
      {D.centralBoundary.insideFace ((finRotate D.centralBoundary.size).symm i),
        D.centralBoundary.insideFace i}∪D.sharedAt x y (D.centralBoundary.vertex i) := by
  ext f
  constructor
  · intro hf
    obtain ⟨hs,hc⟩ := Finset.mem_inter.mp hf
    rw [← D.b13_double_face_partition hB hx hy hxy] at hc
    rcases Finset.mem_union.mp hc with hc | hc
    · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hc
      have hm := (D.b13_double_insideFace_rim_members hB hx hy hxy j i).mp
        (((DiskCovering.N23.Lower.Geometry.Classification.StrictVoronoiCover.mem_starFaces D) _ _).mp hs)
      apply Finset.mem_union.mpr
      left
      rcases hm with he | he
      · subst j
        simp
      · have he' : j=(finRotate D.centralBoundary.size).symm i := by
          rw [he,Equiv.symm_apply_apply]
        rw [he']
        simp
    · exact Finset.mem_union.mpr (Or.inr (Finset.mem_inter.mpr ⟨hc,hs⟩))
  · intro hf
    rcases Finset.mem_union.mp hf with hf | hf
    · rcases (show f=D.centralBoundary.insideFace ((finRotate D.centralBoundary.size).symm i) ∨
          f=D.centralBoundary.insideFace i by simpa using hf) with rfl | rfl
      · exact Finset.mem_inter.mpr
          ⟨((DiskCovering.N23.Lower.Geometry.Classification.StrictVoronoiCover.mem_starFaces D) _ _).mpr ((D.b13_double_insideFace_rim_members hB hx hy hxy _ i).mpr
            (Or.inr (Equiv.apply_symm_apply _ _).symm)),
            (D.mem_centralFaces _).mpr (D.centralBoundary.inside_subset _)⟩
      · exact Finset.mem_inter.mpr
          ⟨((DiskCovering.N23.Lower.Geometry.Classification.StrictVoronoiCover.mem_starFaces D) _ _).mpr ((D.b13_double_insideFace_rim_members hB hx hy hxy i i).mpr
            (Or.inl rfl)),(D.mem_centralFaces _).mpr (D.centralBoundary.inside_subset i)⟩
    · exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hf).2,
        D.deep_star_central hx (Finset.mem_inter.mp (Finset.mem_inter.mp hf).1).1⟩

theorem b13_shallow_central_star_card (hB : D.B=13) {x y : Fin D.m}
    (hx : x∈D.centralDeep) (hy : y∈D.centralDeep)
    (hxy : VoronoiAdjacent D.center x y) (i : Fin D.centralBoundary.size) :
    (D.centralStarFaces (D.centralBoundary.vertex i)).card=
      2+(if D.centralBoundary.vertex i∈D.commonNeighbors x y then 1 else 0) := by
  have hprev : (finRotate D.centralBoundary.size).symm i≠i := by
    intro he
    have hn := congrArg (finRotate D.centralBoundary.size) he
    rw [Equiv.apply_symm_apply] at hn
    exact DiskCovering.Geometry.FiniteComplex.FiniteCyclicList.rotate_ne (by have h:=D.centralBoundary.size_ge_three;omega) i hn.symm
  have hne := (D.b13_double_insideFace_injective hB hx hy hxy).ne hprev
  have hdis : Disjoint
      ({D.centralBoundary.insideFace ((finRotate D.centralBoundary.size).symm i),
        D.centralBoundary.insideFace i} : Finset D.Face)
      (D.sharedAt x y (D.centralBoundary.vertex i)) := by
    apply Finset.disjoint_left.mpr
    intro f hf hg
    apply (Finset.disjoint_left.mp (D.b13_rim_faces_disjoint_shared hB hx hy hxy))
      (a:=f) ?_ (Finset.mem_inter.mp hg).1
    rcases (show f=D.centralBoundary.insideFace ((finRotate D.centralBoundary.size).symm i) ∨
      f=D.centralBoundary.insideFace i by simpa using hf) with rfl | rfl
    all_goals exact Finset.mem_image.mpr ⟨_,Finset.mem_univ _,rfl⟩
  rw [D.b13_shallow_central_star_partition hB hx hy hxy,Finset.card_union_of_disjoint hdis,
    D.sharedAt_card hB hx hy hxy]
  rw [Finset.card_pair hne]

theorem b13_shallow_degree_formula (hB : D.B=13) {x y : Fin D.m}
    (hx : x∈D.centralDeep) (hy : y∈D.centralDeep)
    (hxy : VoronoiAdjacent D.center x y) (i : Fin D.centralBoundary.size) :
    D.degree (D.centralBoundary.vertex i)=4+D.fanLength i+
      (if D.centralBoundary.vertex i∈D.commonNeighbors x y then 1 else 0) := by
  rw [D.shallow_star_face_count,D.b13_shallow_central_star_card hB hx hy hxy]
  omega

theorem b13_fan_positive (hB : D.B=13) (i : Fin D.centralBoundary.size) : 1≤D.fanLength i := by
  have hz := D.b13_eight_zeroFans hB (D.b13_eight_two_counts hB).2.2.1
  by_contra hn
  have he : D.fanLength i=0 := by omega
  have hp : 0<D.zeroFans.card := Finset.card_pos.mpr
    ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩⟩
  omega

def rimColour (x : Fin D.m) (i : Fin D.centralBoundary.size) : Bool :=
  decide (x∈(D.centralBoundary.insideFace i).val)

def rimJunction (x : Fin D.m) (i : Fin D.centralBoundary.size) : Prop :=
  D.rimColour x ((finRotate D.centralBoundary.size).symm i)≠D.rimColour x i

theorem b13_rim_has_deep (hB : D.B=13) {x y : Fin D.m}
    (hx : x∈D.centralDeep) (hy : y∈D.centralDeep)
    (hxy : VoronoiAdjacent D.center x y) (i : Fin D.centralBoundary.size) :
    x∈(D.centralBoundary.insideFace i).val ∨ y∈(D.centralBoundary.insideFace i).val := by
  have hc := (D.mem_centralFaces _).mpr (D.centralBoundary.inside_subset i)
  rw [← D.b13_double_stars_complete hB hx hy hxy] at hc
  rcases Finset.mem_union.mp hc with h | h
  · exact Or.inl (((DiskCovering.N23.Lower.Geometry.Classification.StrictVoronoiCover.mem_starFaces D) x _).mp h)
  · exact Or.inr (((DiskCovering.N23.Lower.Geometry.Classification.StrictVoronoiCover.mem_starFaces D) y _).mp h)

theorem b13_junction_common (hB : D.B=13) {x y : Fin D.m}
    (hx : x∈D.centralDeep) (hy : y∈D.centralDeep)
    (hxy : VoronoiAdjacent D.center x y) {i : Fin D.centralBoundary.size}
    (hj : D.rimJunction x i) : D.centralBoundary.vertex i∈D.commonNeighbors x y := by
  let a := (finRotate D.centralBoundary.size).symm i
  have hsa : D.centralBoundary.vertex i∈(D.centralBoundary.insideFace a).val :=
    (D.b13_double_insideFace_rim_members hB hx hy hxy a i).mpr
      (Or.inr (Equiv.apply_symm_apply _ _).symm)
  have hsi : D.centralBoundary.vertex i∈(D.centralBoundary.insideFace i).val :=
    (D.b13_double_insideFace_rim_members hB hx hy hxy i i).mpr (Or.inl rfl)
  have adj (z : Fin D.m) (hz : z∈D.centralDeep) (j : Fin D.centralBoundary.size)
      (hjz : z∈(D.centralBoundary.insideFace j).val)
      (hjs : D.centralBoundary.vertex i∈(D.centralBoundary.insideFace j).val) :
      D.centralBoundary.vertex i∈neighbors D.center z := mem_neighbors.mpr
    ⟨D.deep_ne_rim hz i,D.witness (D.centralBoundary.insideFace j),
      D.witness_nearest _ hjz,D.witness_nearest _ hjs⟩
  by_cases ha : x∈(D.centralBoundary.insideFace a).val
  · have hi : x∉(D.centralBoundary.insideFace i).val := by
      intro hi
      apply hj
      change decide (x∈(D.centralBoundary.insideFace a).val)=
        decide (x∈(D.centralBoundary.insideFace i).val)
      rw [decide_eq_true ha,decide_eq_true hi]
    have hyi := (D.b13_rim_has_deep hB hx hy hxy i).resolve_left hi
    exact Finset.mem_inter.mpr ⟨adj x hx a ha hsa,adj y hy i hyi hsi⟩
  · have hi : x∈(D.centralBoundary.insideFace i).val := by
      by_contra hi
      apply hj
      change decide (x∈(D.centralBoundary.insideFace a).val)=
        decide (x∈(D.centralBoundary.insideFace i).val)
      rw [decide_eq_false ha,decide_eq_false hi]
    have hya := (D.b13_rim_has_deep hB hx hy hxy a).resolve_left ha
    exact Finset.mem_inter.mpr ⟨adj x hx i hi hsi,adj y hy a hya hsa⟩

end
end DiskCovering.N23.Lower.Classification.StrictVoronoiCover
