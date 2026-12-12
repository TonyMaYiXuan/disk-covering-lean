module

public import DiskCovering.N23.Lower.Classification.OuterCaps
public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarBudget

@[expose] public section

/-! Exact degree accounting on the complete original face family.  The
central disk, owner-edge faces, and central-rim faces form a bijection,
so the same partition is usable for both counting and area sums. -/
namespace DiskCovering.N23.Lower.Classification.StrictVoronoiCover
open DiskCovering.Geometry.UnitDiskVoronoi (unitBoundaryCells)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open scoped BigOperators Classical
noncomputable section
variable (D : StrictVoronoiCover)

def fullFace : {f // f ∈ D.centralFaces} ⊕
    (Fin D.B ⊕ Fin D.centralBoundary.size) → D.Face
  | .inl f => f.val
  | .inr i => D.collarFace i

theorem fullFace_bijective (hq : D.outsideCentral.card = 0) (hc : D.capCount = 0) :
    Function.Bijective D.fullFace := by
  constructor
  · intro x y he
    cases x with
    | inl f =>
      cases y with
      | inl g => exact congrArg Sum.inl (Subtype.ext he)
      | inr j =>
        have hj := D.collarFace_exterior j
        change D.fullFace (Sum.inr j) ∈ D.exteriorFaces at hj
        rw [← he] at hj
        exact ((Finset.mem_sdiff.mp hj).2 f.property).elim
    | inr i =>
      cases y with
      | inl g =>
        have hi := D.collarFace_exterior i
        change D.fullFace (Sum.inr i) ∈ D.exteriorFaces at hi
        rw [he] at hi
        exact ((Finset.mem_sdiff.mp hi).2 g.property).elim
      | inr j => exact congrArg Sum.inr (D.collarFace_injective hc he)
  · intro f
    by_cases hf : f ∈ D.centralFaces
    · exact ⟨Sum.inl ⟨f,hf⟩, rfl⟩
    · have hext : f ∈ D.exteriorFaces := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hf⟩
      rw [← D.collarFace_image hq hc] at hext
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hext
      exact ⟨Sum.inr i, hi⟩

def fullFaceEquiv (hq : D.outsideCentral.card = 0) (hc : D.capCount = 0) :
    ({f // f ∈ D.centralFaces} ⊕ (Fin D.B ⊕ Fin D.centralBoundary.size)) ≃ D.Face :=
  Equiv.ofBijective D.fullFace (D.fullFace_bijective hq hc)

theorem sum_faces {M : Type*} [AddCommMonoid M]
    (hq : D.outsideCentral.card = 0) (hc : D.capCount = 0) (w : D.Face → M) :
    (∑ f, w f) = (∑ f : {f // f ∈ D.centralFaces}, w f.val) +
      (∑ i : Fin D.B, w (D.boundaryFace i)) +
      (∑ i : Fin D.centralBoundary.size, w (D.centralBoundary.outsideFace i)) := by
  have h := Equiv.sum_comp (D.fullFaceEquiv hq hc) w
  change (∑ x, w (D.fullFace x)) = (∑ f, w f) at h
  simpa only [fullFace, collarFace,
    Fintype.sum_sum_type, add_assoc] using h.symm

def interiorFaceCount (f : D.Face) : ℕ := (f.val ∩ D.interiorSites).card
def degree (i : Fin D.m) : ℕ := (DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors D.center i).card

theorem central_interior_count (f : D.Face) (hf : f ∈ D.centralFaces) :
    D.interiorFaceCount f = 3 := by
  have hsub : f.val ⊆ D.interiorSites :=
    ((D.mem_centralFaces f).mp hf).trans D.centralBlock_interior
  rw [interiorFaceCount, Finset.inter_eq_left.mpr hsub, f.card]

theorem boundary_interior_count (hc : D.capCount = 0) (i : Fin D.B) :
    D.interiorFaceCount (D.boundaryFace i) = 1 := by
  have he : (D.boundaryFace i).val ∩ D.interiorSites = {D.boundaryThird i} := by
    ext a
    rw [D.boundaryFace_vertices]
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨ha, hi⟩
      rcases ha with ha | ha | ha
      · exact (mem_interiorSites.mp hi (ha.symm ▸ D.boundary.owner_boundary i)).elim
      · exact (mem_interiorSites.mp hi (ha.symm ▸ D.boundary.owner_boundary _)).elim
      · exact ha
    · rintro rfl
      exact ⟨Or.inr (Or.inr rfl), mem_interiorSites.mpr (D.boundaryThird_inner hc i)⟩
  simp only [interiorFaceCount, he, Finset.card_singleton]

theorem rim_interior_count (i : Fin D.centralBoundary.size) :
    D.interiorFaceCount (D.centralBoundary.outsideFace i) = 2 := by
  have he : (D.centralBoundary.outsideFace i).val ∩ D.interiorSites =
      {D.centralBoundary.vertex i,
        D.centralBoundary.vertex (finRotate D.centralBoundary.size i)} := by
    ext a
    rw [D.centralBoundary.outside_vertices]
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨ha, hi⟩
      rcases ha with ha | ha | ha
      · exact Or.inl ha
      · exact Or.inr ha
      · exact (mem_interiorSites.mp hi (ha.symm ▸ D.centralBoundary.support_outer i)).elim
    · rintro (rfl | rfl)
      · exact ⟨Or.inl rfl, mem_interiorSites.mpr (D.centralVertex_inner i)⟩
      · exact ⟨Or.inr (Or.inl rfl), mem_interiorSites.mpr (D.centralVertex_inner _)⟩
  have hne : D.centralBoundary.vertex i ≠
      D.centralBoundary.vertex (finRotate D.centralBoundary.size i) := by
    intro hh
    have hh' := D.centralBoundary.vertex.injective hh
    have hv := congrArg Fin.val hh'
    rw [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val] at hv
    have hs := D.centralBoundary.size_ge_three
    have hi := i.isLt
    by_cases hstep : i.val + 1 < D.centralBoundary.size
    · rw [Nat.mod_eq_of_lt hstep] at hv
      omega
    · have he : i.val + 1 = D.centralBoundary.size := by omega
      rw [he, Nat.mod_self] at hv
      omega
  simp only [interiorFaceCount, he]
  exact Finset.card_pair hne

theorem incident_count (i : Fin D.m) (hi : i ∈ D.interiorSites) :
    D.degree i = ((Finset.univ : Finset D.Face).filter (fun f => i ∈ f.val)).card := by
  have hi' : i ∉ unitBoundaryCells D.center := mem_interiorSites.mp hi
  have h := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarBudget.incident_card_eq_neighbor_card D.normalizedCover hi'
  let e : DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarBudget.IncidentFace D.center i ≃
      {f // f ∈ ((Finset.univ : Finset D.Face).filter (fun f => i ∈ f.val))} :=
    { toFun := fun f => ⟨f.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, f.property⟩⟩
      invFun := fun f => ⟨f.val, (Finset.mem_filter.mp f.property).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  change (DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors D.center i).card = _
  rw [← h, Fintype.card_congr e, Fintype.card_coe]

theorem degree_face_double_count :
    (∑ i ∈ D.interiorSites, D.degree i) = ∑ f, D.interiorFaceCount f := by
  calc
    _ = ∑ i ∈ D.interiorSites, ∑ f : D.Face, if i ∈ f.val then (1 : ℕ) else 0 := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [D.incident_count i hi, Finset.card_filter]
    _ = ∑ f : D.Face, ∑ i ∈ D.interiorSites, if i ∈ f.val then (1 : ℕ) else 0 := by
      rw [Finset.sum_comm]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro f _
      rw [← Finset.card_filter]
      apply congrArg Finset.card
      ext i
      simp only [Finset.mem_filter, Finset.mem_inter, and_comm]

theorem degree_total (hq : D.outsideCentral.card = 0) (hc : D.capCount = 0) :
    (∑ i ∈ D.interiorSites, D.degree i) =
      3 * D.centralFaces.card + D.B + 2 * D.centralShell.card := by
  rw [D.degree_face_double_count, D.sum_faces hq hc]
  have h3 (f : {f // f ∈ D.centralFaces}) : D.interiorFaceCount f.val = 3 :=
    D.central_interior_count f.val f.property
  simp only [h3,
    D.boundary_interior_count hc, D.rim_interior_count,
    Finset.sum_const, Finset.card_univ, Fintype.card_coe, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_id, D.centralBoundary_size]
  omega

/-- The formula includes covers with fewer than 23 irredundant centers. -/
theorem degree_euler (hq : D.outsideCentral.card = 0) (hc : D.capCount = 0) :
    (∑ i ∈ D.interiorSites, D.degree i) + D.centralShell.card + 6 = 6 * D.I + D.B := by
  have hd := D.degree_total hq hc
  have hf := D.central_face_count'
  have hI := D.interior_split
  have hQ := D.centralBlock_card
  omega

theorem b13_degree_census (hB : D.B = 13) (hq : D.outsideCentral.card = 0) :
    (∑ i ∈ D.interiorSites, D.degree i) + D.centralShell.card = 6 * D.I + 7 := by
  have h := D.degree_euler hq (D.b13_capCount_zero hB)
  omega

/-- Some genuine interior site has degree four or five.  No fixed number
of irredundant centers is assumed. -/
theorem b13_small_degree (hB : D.B = 13) (hq : D.outsideCentral.card = 0) :
    ∃ i ∈ D.interiorSites, D.degree i = 4 ∨ D.degree i = 5 := by
  by_contra! hn
  have hlow (i : Fin D.m) (hi : i ∈ D.interiorSites) : 6 ≤ D.degree i := by
    have hd := D.interior_degree_four i hi
    have hh := hn i hi
    change 4 ≤ D.degree i at hd
    omega
  have hs := Finset.sum_le_sum hlow
  have hc := D.b13_degree_census hB hq
  have h8 := D.b13_central_eight_le hB
  simp only [Finset.sum_const, nsmul_eq_mul] at hs
  change D.I * 6 ≤ _ at hs
  omega

theorem b13_four_or_two_five (hB : D.B = 13) (hq : D.outsideCentral.card = 0)
    (hs : 9 ≤ D.centralShell.card) :
    (∃ i ∈ D.interiorSites, D.degree i = 4) ∨
      ∃ a ∈ D.interiorSites, ∃ b ∈ D.interiorSites,
        a ≠ b ∧ D.degree a = 5 ∧ D.degree b = 5 := by
  by_cases h4 : ∃ i ∈ D.interiorSites, D.degree i = 4
  · exact Or.inl h4
  right
  push Not at h4
  obtain ⟨a, ha, hda⟩ := D.b13_small_degree hB hq
  have ha5 : D.degree a = 5 := hda.resolve_left (h4 a ha)
  by_contra hn
  push Not at hn
  have lower (b : Fin D.m) (hb : b ∈ D.interiorSites.erase a) : 6 ≤ D.degree b := by
    obtain ⟨hba, hbI⟩ := Finset.mem_erase.mp hb
    have hd := D.interior_degree_four b hbI
    have hno4 := h4 b hbI
    have hno5 : D.degree b ≠ 5 := by
      intro h5
      exact hn a ha b hbI hba.symm ha5 h5
    change 4 ≤ D.degree b at hd
    omega
  have hsum := Finset.sum_le_sum lower
  simp only [Finset.sum_const, nsmul_eq_mul, Nat.cast_id] at hsum
  have hsplit := Finset.sum_erase_add D.interiorSites D.degree ha
  have hcard := Finset.card_erase_add_one ha
  have hc := D.b13_degree_census hB hq
  change (D.interiorSites.erase a).card + 1 = D.I at hcard
  omega

def starFaces (i : Fin D.m) : Finset D.Face := Finset.univ.filter (fun f => i ∈ f.val)

theorem starFaces_card {i : Fin D.m} (hi : i ∈ D.interiorSites) :
    (D.starFaces i).card = D.degree i := (D.incident_count i hi).symm

theorem starFaces_inter_card {a b : Fin D.m} (ha : a ∈ D.interiorSites)
    (hab : a ≠ b) :
    (D.starFaces a ∩ D.starFaces b).card =
      if VoronoiAdjacent D.center a b then 2 else 0 := by
  have he : D.starFaces a ∩ D.starFaces b =
      Finset.univ.filter (fun f : D.Face => a ∈ f.val ∧ b ∈ f.val) := by
    ext f
    simp only [starFaces, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [he]
  by_cases hadj : VoronoiAdjacent D.center a b
  · rw [ite_eq_left hadj]
    exact DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink.interior_pair_faces_card D.normalizedCover
      (mem_interiorSites.mp ha) hadj
  · rw [ite_eq_right hadj]
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro f hf
    obtain ⟨hfa, hfb⟩ := (Finset.mem_filter.mp hf).2
    exact hadj ⟨hab, D.witness f, D.witness_nearest f hfa, D.witness_nearest f hfb⟩

theorem adjacent_five_star_union_card {a b : Fin D.m} (ha : a ∈ D.interiorSites)
    (hb : b ∈ D.interiorSites) (hab : VoronoiAdjacent D.center a b)
    (hda : D.degree a = 5) (hdb : D.degree b = 5) :
    (D.starFaces a ∪ D.starFaces b).card = 8 := by
  have hsum := Finset.card_union_add_card_inter (D.starFaces a) (D.starFaces b)
  rw [D.starFaces_card ha, D.starFaces_card hb,
    D.starFaces_inter_card ha hab.1, ite_eq_left hab, hda, hdb] at hsum
  omega

end
end DiskCovering.N23.Lower.Classification.StrictVoronoiCover
