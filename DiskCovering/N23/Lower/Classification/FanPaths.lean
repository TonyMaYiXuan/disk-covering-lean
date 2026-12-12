module

public import DiskCovering.N23.Lower.Classification.AnnulusFaces

@[expose] public section

/-! The external link of each physical central-rim vertex is a path.
When q=0 its intermediate vertices are exactly actual boundary owners.
For h=0 the intermediate faces advance one step along the same outer
responsibility order.  Zero-length fans are retained. -/
namespace DiskCovering.N23.Lower.Classification.StrictVoronoiCover
open DiskCovering.Geometry.Basic (length)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.CentralPatch.CentralRootBlock
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
open scoped BigOperators Classical
noncomputable section
variable (D : StrictVoronoiCover)

def externalStar (i : Fin D.centralBoundary.size) :
    DiskCovering.Geometry.UnitDiskVoronoi.VoronoiOrientedStarPath.Data D.center (fun f => ¬ f.val ⊆ D.centralBlock)
      (D.centralBoundary.vertex i)
      (D.centralBoundary.vertex (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous D.centralBoundary i))
      (D.centralBoundary.vertex (finRotate D.centralBoundary.size i)) :=
  DiskCovering.Geometry.UnitDiskVoronoi.VoronoiOrientedStarPath.inner D.normalizedCover D.centralRoot
    D.centralRoot_not_shell D.all_deep_in_centralBlock
    D.three_le_originalBlock D.centralBoundary i

theorem externalStar_vertex_adjacent (i : Fin D.centralBoundary.size)
    (k : Fin (D.externalStar i).length) :
    DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.Adjacent D.center D.centralBlock
      (D.centralBoundary.vertex i) ((D.externalStar i).vertex k) := by
  let P := D.externalStar i
  refine ⟨(P.vertex_ne k).symm, ?_⟩
  by_cases hk : k.val < P.length - 1
  · let j : Fin (P.length - 1) := ⟨k.val, hk⟩
    refine ⟨P.face j, P.face_allowed j, ?_, ?_⟩ <;>
      rw [P.face_vertices] <;> simp [j, P]
  · have hlast : k.val = P.length - 1 := by
      have h := k.isLt
      dsimp only [P] at hk h ⊢
      omega
    let j : Fin (P.length - 1) := ⟨P.length - 2, by have h := P.length_ge_two; omega⟩
    have he : (⟨j.val + 1, by have h := j.isLt; omega⟩ : Fin P.length) = k := by
      apply Fin.ext
      dsimp only [j]
      have h := P.length_ge_two
      omega
    refine ⟨P.face j, P.face_allowed j, ?_, ?_⟩
    · rw [P.face_vertices]; simp
    · rw [P.face_vertices, he]; simp [P]

theorem externalStar_middle_owner (hq : D.outsideCentral.card = 0)
    (i : Fin D.centralBoundary.size) (k : Fin (D.externalStar i).length)
    (hk0 : 0 < k.val) (hklast : k.val < (D.externalStar i).length - 1) :
    (D.externalStar i).vertex k ∈ D.boundaryOwners := by
  let P := D.externalStar i
  by_contra hn
  have hQ := (D.no_outside_iff hq (P.vertex k)).mpr hn
  have ha := D.externalStar_vertex_adjacent i k
  rcases DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.inner_exterior_neighbor D.normalizedCover D.centralRoot
    D.centralRoot_not_shell D.all_deep_in_centralBlock
    D.three_le_originalBlock D.centralBoundary i hQ ha with he | he
  · have hidx := congrArg Fin.val (P.vertex.injective (he.trans P.first_eq.symm))
    dsimp at hidx
    omega
  · have hidx := congrArg Fin.val (P.vertex.injective (he.trans P.last_eq.symm))
    dsimp only [P] at hidx
    omega

theorem externalStar_three_le (i : Fin D.centralBoundary.size) :
    3 ≤ (D.externalStar i).length := by
  let P := D.externalStar i
  by_contra hn
  have hp : P.length = 2 := by
    have h := P.length_ge_two
    dsimp only [P] at h hn ⊢
    omega
  let j : Fin (P.length - 1) := ⟨0, by omega⟩
  apply P.face_allowed j
  have hfirst : P.vertex ⟨j.val, by have h := j.isLt; omega⟩ =
      D.centralBoundary.vertex (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous D.centralBoundary i) :=
    P.first_eq
  have hlast : P.vertex ⟨j.val + 1, by have h := j.isLt; omega⟩ =
      D.centralBoundary.vertex (finRotate D.centralBoundary.size i) := by
    convert P.last_eq using 1
    apply congrArg P.vertex
    apply Fin.ext
    dsimp only [j]
    omega
  rw [P.face_vertices, hfirst, hlast]
  intro a ha
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha
  rcases ha with rfl | rfl | rfl
  all_goals exact (Finset.mem_inter.mp (show _ ∈ D.centralBlock ∩ shellSites D.center from
    D.centralBoundary.vertex_mem _)).1

def fanLength (i : Fin D.centralBoundary.size) : ℕ := (D.externalStar i).length - 3

theorem externalStar_length (i : Fin D.centralBoundary.size) :
    (D.externalStar i).length = D.fanLength i + 3 := by
  have h := D.externalStar_three_le i
  dsimp only [fanLength]
  omega

def fanOwner (hq : D.outsideCentral.card = 0) (i : Fin D.centralBoundary.size)
    (k : Fin (D.fanLength i + 1)) : Fin D.B :=
  Classical.choose ((D.owner_iff _).mp
    (D.externalStar_middle_owner hq i
      ⟨k.val + 1, by have h := D.externalStar_length i; have hk := k.isLt; omega⟩
      (by dsimp; omega)
      (by have h := D.externalStar_length i; have hk := k.isLt; dsimp; omega)))

theorem fanOwner_label (hq : D.outsideCentral.card = 0)
    (i : Fin D.centralBoundary.size) (k : Fin (D.fanLength i + 1)) :
    D.boundary.owner (D.fanOwner hq i k) =
      (D.externalStar i).vertex
        ⟨k.val + 1, by have h := D.externalStar_length i; have hk := k.isLt; omega⟩ :=
  Classical.choose_spec ((D.owner_iff _).mp
    (D.externalStar_middle_owner hq i _ (by dsimp; omega)
      (by have h := D.externalStar_length i; have hk := k.isLt; dsimp; omega)))

theorem fanOwner_injective (hq : D.outsideCentral.card = 0)
    (i : Fin D.centralBoundary.size) : Function.Injective (D.fanOwner hq i) := by
  intro k l h
  have hv := congrArg D.boundary.owner h
  rw [D.fanOwner_label, D.fanOwner_label] at hv
  have he := congrArg Fin.val ((D.externalStar i).vertex.injective hv)
  exact Fin.ext (Nat.add_right_cancel (show k.val+1 = l.val+1 from he))

theorem fanLength_lt_boundary (hq : D.outsideCentral.card = 0)
    (i : Fin D.centralBoundary.size) : D.fanLength i < D.B := by
  have h := Fintype.card_le_of_injective (D.fanOwner hq i) (D.fanOwner_injective hq i)
  simp only [Fintype.card_fin] at h
  omega

theorem exterior_outer_edge_forward (hq : D.outsideCentral.card = 0)
    (hc : D.capCount = 0) (f : D.Face) (hf : f ∈ D.exteriorFaces)
    {a b : Fin D.B}
    (he : (D.boundary.owner a, D.boundary.owner b) ∈
      directedEdges (positiveTriangle f)) :
    b = D.boundary.next a ∧ f = D.boundaryFace a := by
  obtain ⟨_, _, ha, hb, hab, _⟩ := directed_edge_owners D.normalizedCover f he
  rcases D.collarFace_complete hq hc f hf with ⟨j, hj⟩ | ⟨j, hj⟩
  · subst f
    have hja := (D.boundaryFace_outer_members hc j a).mp ha
    have hjb := (D.boundaryFace_outer_members hc j b).mp hb
    rcases hja with rfl | hja
    · rcases hjb with hjb | hjb
      · exact (hab (congrArg D.boundary.owner hjb.symm)).elim
      · exact ⟨hjb, rfl⟩
    · rcases hjb with hjb | hjb
      · have hh : (D.boundary.owner (D.boundary.next j), D.boundary.owner j) ∈
          directedEdges (positiveTriangle (D.boundaryFace j)) := by
          simpa only [hja, hjb] using he
        exact (DiskCovering.Geometry.CentralPatch.CentralPatchIncidence.positive_no_reverse D.normalizedCover _
          (D.boundaryFace_direction j) hh).elim
      · exact (hab (congrArg D.boundary.owner (hja.trans hjb.symm))).elim
  · subst f
    exact (hab ((D.rimFace_outer_member j (D.boundary.owner_boundary a) ha).trans
      (D.rimFace_outer_member j (D.boundary.owner_boundary b) hb).symm)).elim

def fanFace (i : Fin D.centralBoundary.size) (k : Fin (D.fanLength i)) : D.Face :=
  (D.externalStar i).face
    ⟨k.val + 1, by have h := D.externalStar_length i; have hk := k.isLt; omega⟩

theorem fanFace_vertices (hq : D.outsideCentral.card = 0)
    (i : Fin D.centralBoundary.size) (k : Fin (D.fanLength i)) :
    (D.fanFace i k).val = {D.centralBoundary.vertex i,
      D.boundary.owner (D.fanOwner hq i k.castSucc),
      D.boundary.owner (D.fanOwner hq i k.succ)} := by
  rw [D.fanOwner_label, D.fanOwner_label]
  exact (D.externalStar i).face_vertices _

theorem fanFace_outer_direction (hq : D.outsideCentral.card = 0)
    (i : Fin D.centralBoundary.size) (k : Fin (D.fanLength i)) :
    (D.boundary.owner (D.fanOwner hq i k.castSucc),
      D.boundary.owner (D.fanOwner hq i k.succ)) ∈
      directedEdges (positiveTriangle (D.fanFace i k)) := by
  let P := D.externalStar i
  let j : Fin (P.length - 1) :=
    ⟨k.val + 1, by dsimp only [P]; have h := D.externalStar_length i; have hk := k.isLt; omega⟩
  have hd := P.face_direction j
  have hz : D.boundary.owner (D.fanOwner hq i k.succ) ∈
      (positiveTriangle (P.face j)).vertices := by
    rw [positiveTriangle_vertices]
    change _ ∈ (D.fanFace i k).val
    rw [D.fanFace_vertices hq]
    simp
  have hvz : D.centralBoundary.vertex i ≠
      D.boundary.owner (D.fanOwner hq i k.succ) := by
    intro he
    exact D.centralVertex_inner i (he.symm ▸ D.boundary.owner_boundary _)
  have haz : D.boundary.owner (D.fanOwner hq i k.castSucc) ≠
      D.boundary.owner (D.fanOwner hq i k.succ) := by
    intro he
    have hidx := D.fanOwner_injective hq i (D.owner_injective he)
    have hval := congrArg Fin.val hidx
    simp only [Fin.val_castSucc, Fin.val_succ] at hval
    omega
  have hd' : (D.centralBoundary.vertex i,
      D.boundary.owner (D.fanOwner hq i k.castSucc)) ∈
        directedEdges (positiveTriangle (D.fanFace i k)) := by
    rw [D.fanOwner_label]
    exact hd
  exact (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiOrientedStarPath.following_edges
    (positiveTriangle_valid D.normalizedCover _) hd' hz hvz.symm haz.symm).1

theorem fanOwner_next (hq : D.outsideCentral.card = 0) (hc : D.capCount = 0)
    (i : Fin D.centralBoundary.size) (k : Fin (D.fanLength i)) :
    D.fanOwner hq i k.succ = D.boundary.next (D.fanOwner hq i k.castSucc) := by
  exact (D.exterior_outer_edge_forward hq hc (D.fanFace i k)
    ((D.mem_exteriorFaces _).mpr ((D.externalStar i).face_allowed _))
    (D.fanFace_outer_direction hq i k)).1

theorem fanFace_boundaryFace (hq : D.outsideCentral.card = 0)
    (hc : D.capCount = 0) (i : Fin D.centralBoundary.size)
    (k : Fin (D.fanLength i)) :
    D.fanFace i k = D.boundaryFace (D.fanOwner hq i k.castSucc) := by
  exact (D.exterior_outer_edge_forward hq hc (D.fanFace i k)
    ((D.mem_exteriorFaces _).mpr ((D.externalStar i).face_allowed _))
    (D.fanFace_outer_direction hq i k)).2

theorem externalStar_first_face (i : Fin D.centralBoundary.size) :
    (D.externalStar i).face ⟨0, by have h := D.externalStar_three_le i; omega⟩ =
      D.centralBoundary.outsideFace (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous D.centralBoundary i) := by
  let P := D.externalStar i
  have hf := P.face_direction ⟨0, by have h := P.length_ge_two; omega⟩
  have hg := D.centralBoundary.outside_edge
    (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous D.centralBoundary i)
  rw [DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.next_previous] at hg
  apply directed_edge_unique D.normalizedCover _ _ _ _ hg
  simpa only [P.first_eq] using hf

theorem externalStar_last_face (i : Fin D.centralBoundary.size) :
    (D.externalStar i).face
      ⟨(D.externalStar i).length - 2, by have h := D.externalStar_three_le i; omega⟩ =
      D.centralBoundary.outsideFace i := by
  let P := D.externalStar i
  let j : Fin (P.length - 1) := ⟨P.length - 2, by have h := P.length_ge_two; omega⟩
  let a : Fin P.length := ⟨j.val, by have h := j.isLt; omega⟩
  let b : Fin P.length := ⟨j.val + 1, by have h := j.isLt; omega⟩
  have hb : P.vertex b = D.centralBoundary.vertex (finRotate D.centralBoundary.size i) := by
    convert P.last_eq using 1
    apply congrArg P.vertex
    apply Fin.ext
    dsimp only [b, j]
    have h := P.length_ge_two
    omega
  have hm : P.vertex b ∈ (positiveTriangle (P.face j)).vertices := by
    rw [positiveTriangle_vertices, P.face_vertices]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    exact Or.inr (Or.inr rfl)
  have hba : P.vertex b ≠ P.vertex a := by
    intro he
    have h := congrArg Fin.val (P.vertex.injective he)
    dsimp only [a, b] at h
    omega
  have he := (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiOrientedStarPath.following_edges
    (positiveTriangle_valid D.normalizedCover _) (P.face_direction j)
    hm (P.vertex_ne b) hba).2
  rw [hb] at he
  exact directed_edge_unique D.normalizedCover _ _ _ he (D.centralBoundary.outside_edge i)

theorem fanOwner_first (hq : D.outsideCentral.card = 0)
    (i : Fin D.centralBoundary.size) :
    D.fanOwner hq i 0 =
      D.supportOwner (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous D.centralBoundary i) := by
  apply D.owner_injective
  rw [D.supportOwner_eq]
  apply D.rimFace_outer_member _ (D.boundary.owner_boundary _)
  rw [← D.externalStar_first_face, (D.externalStar i).face_vertices]
  rw [D.fanOwner_label]
  simp

theorem fanOwner_last (hq : D.outsideCentral.card = 0)
    (i : Fin D.centralBoundary.size) :
    D.fanOwner hq i (Fin.last (D.fanLength i)) = D.supportOwner i := by
  apply D.owner_injective
  rw [D.supportOwner_eq]
  apply D.rimFace_outer_member _ (D.boundary.owner_boundary _)
  rw [← D.externalStar_last_face, (D.externalStar i).face_vertices]
  rw [D.fanOwner_label]
  have he : D.fanLength i + 1 = (D.externalStar i).length - 2 := by
    rw [D.externalStar_length]
    omega
  simp only [Fin.val_last, Finset.mem_insert, Finset.mem_singleton]
  apply Or.inr (Or.inl _)
  apply congrArg (D.externalStar i).vertex
  exact Fin.ext he

/-- The source has two end BII faces even for a zero-length BBI fan. -/
theorem externalStar_middle_complete (_hq : D.outsideCentral.card = 0)
    (_hc : D.capCount = 0) (i : Fin D.centralBoundary.size) (b : Fin D.B)
    (hv : D.centralBoundary.vertex i ∈ (D.boundaryFace b).val) :
    ∃ k : Fin (D.fanLength i), D.fanFace i k = D.boundaryFace b := by
  let P := D.externalStar i
  obtain ⟨j, hj⟩ := P.face_complete (D.boundaryFace b)
    ((D.mem_exteriorFaces _).mp (D.boundaryFace_exterior b)) hv
  have hj0 : 0 < j.val := by
    by_contra hn
    have he : j = ⟨0, by have h := P.length_ge_two; omega⟩ := Fin.ext (by dsimp; omega)
    have hh := D.externalStar_first_face i
    rw [← he, hj] at hh
    exact D.boundaryFace_ne_rimFace b _ hh
  have hjlast : j.val < P.length - 2 := by
    by_contra hn
    have he : j = ⟨P.length - 2, by have h := P.length_ge_two; omega⟩ := by
      apply Fin.ext
      have h := j.isLt
      dsimp
      omega
    have hh := D.externalStar_last_face i
    rw [← he, hj] at hh
    exact D.boundaryFace_ne_rimFace b _ hh
  let k : Fin (D.fanLength i) :=
    ⟨j.val - 1, by dsimp only [P] at hjlast; have h := D.externalStar_length i; omega⟩
  refine ⟨k, ?_⟩
  change P.face ⟨k.val + 1, _⟩ = D.boundaryFace b
  have he : (⟨k.val + 1, by dsimp only [P]; have h := D.externalStar_length i; have hk := k.isLt; omega⟩ :
      Fin (P.length - 1)) = j := by
    apply Fin.ext
    dsimp only [k]
    omega
  rw [he]
  exact hj

def fanPosition (hq : D.outsideCentral.card = 0) :
    (Σ i : Fin D.centralBoundary.size, Fin (D.fanLength i)) → Fin D.B :=
  fun p => D.fanOwner hq p.1 p.2.castSucc

theorem fanPosition_injective (hq : D.outsideCentral.card = 0) (hc : D.capCount = 0) :
    Function.Injective (D.fanPosition hq) := by
  rintro ⟨i, k⟩ ⟨j, l⟩ he
  have hf : D.fanFace i k = D.fanFace j l := by
    rw [D.fanFace_boundaryFace hq hc, D.fanFace_boundaryFace hq hc]
    exact congrArg D.boundaryFace he
  have hv : D.centralBoundary.vertex i ∈ (D.fanFace j l).val := by
    rw [← hf, D.fanFace_vertices hq]
    simp
  rw [D.fanFace_vertices hq] at hv
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv
  have hij : i = j := by
    rcases hv with hv | hv | hv
    · exact D.centralBoundary.vertex.injective hv
    · exact (D.centralVertex_inner i (hv.symm ▸ D.boundary.owner_boundary _)).elim
    · exact (D.centralVertex_inner i (hv.symm ▸ D.boundary.owner_boundary _)).elim
  subst j
  have hkl := D.fanOwner_injective hq i he
  have hkl' : k = l := Fin.castSucc_injective _ hkl
  subst l
  rfl

theorem fanPosition_surjective (hq : D.outsideCentral.card = 0) (hc : D.capCount = 0) :
    Function.Surjective (D.fanPosition hq) := by
  intro b
  have hv := D.boundaryThird_centralShell hq hc b
  dsimp only [centralShell] at hv
  rw [← D.centralBoundary.vertex_image] at hv
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hv
  have hm : D.centralBoundary.vertex i ∈ (D.boundaryFace b).val := by
    rw [hi]
    exact (D.boundaryThird_spec b).1
  obtain ⟨k, hk⟩ := D.externalStar_middle_complete hq hc i b hm
  refine ⟨⟨i, k⟩, ?_⟩
  apply D.boundaryFace_injective hc
  dsimp only [fanPosition]
  rw [← D.fanFace_boundaryFace hq hc]
  exact hk

/-- Every original outer boundary edge is used once.  In particular the
fan count has the physical total B before dihedral quotienting. -/
theorem fanLength_sum (hq : D.outsideCentral.card = 0) (hc : D.capCount = 0) :
    (∑ i : Fin D.centralBoundary.size, D.fanLength i) = D.B := by
  have h := Fintype.card_congr (Equiv.ofBijective (D.fanPosition hq)
    ⟨D.fanPosition_injective hq hc, D.fanPosition_surjective hq hc⟩)
  simpa only [Fintype.card_sigma, Fintype.card_fin] using h

end
end DiskCovering.N23.Lower.Classification.StrictVoronoiCover
