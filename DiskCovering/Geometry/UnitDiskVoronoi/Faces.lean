module

public import DiskCovering.Geometry.UnitDiskVoronoi.Cells
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Sort

@[expose] public section

/-! Actual triple-owner faces, their canonical circumcenter witnesses, and finite site indexing. -/

namespace DiskCovering.Geometry.UnitDiskVoronoi
open DiskCovering.Geometry.Basic (BoundaryCircumcenter FourPointCocircular PerturbationCurve blend blend_distance_difference circumcenter cross length length_nonneg length_sq sqNorm vsub)

noncomputable section

/-- The actual finite face set: three distinct center labels with a common
Voronoi point in the unit disk. This is a geometric extraction, not an
external certificate or an assumption that a supplied face table is complete. -/
noncomputable def voronoiFaces {m : ℕ} (centers : Fin m → Point) :
    Finset (Finset (Fin m)) := by
  classical
  exact (Finset.univ.powersetCard 3).filter
    (fun s => ∃ p, ∀ i ∈ s, VoronoiCell centers i p)

theorem mem_voronoiFaces_iff {m : ℕ} (centers : Fin m → Point)
    (s : Finset (Fin m)) :
    s ∈ voronoiFaces centers ↔
      s.card = 3 ∧ ∃ p, ∀ i ∈ s, VoronoiCell centers i p := by
  classical
  simp [voronoiFaces, Finset.mem_powersetCard]

/-- A face is indexed by its unordered set of three actual center labels. -/
abbrev VoronoiFace {m : ℕ} (centers : Fin m → Point) :=
  ↥(voronoiFaces centers)

namespace VoronoiFace
open DiskCovering.Geometry.Basic (BoundaryCircumcenter FourPointCocircular PerturbationCurve circumcenter cross vsub)

variable {m : ℕ} {centers : Fin m → Point}

theorem card (f : VoronoiFace centers) : f.val.card = 3 :=
  ((mem_voronoiFaces_iff centers f.val).mp f.prop).1

/-- Increasing labels eliminate the six permutations of any center triple. -/
noncomputable def labels (f : VoronoiFace centers) : Fin 3 ↪o Fin m :=
  f.val.orderEmbOfFin f.card

theorem labels_mem (f : VoronoiFace centers) (i : Fin 3) :
    f.labels i ∈ f.val :=
  f.val.orderEmbOfFin_mem f.card i

theorem mem_iff_labels (f : VoronoiFace centers) (i : Fin m) :
    i ∈ f.val ↔ i = f.labels 0 ∨ i = f.labels 1 ∨ i = f.labels 2 := by
  classical
  constructor
  · intro hi
    have hmem : i ∈ Finset.univ.image f.labels := by
      unfold labels
      rw [Finset.image_orderEmbOfFin_univ]
      exact hi
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hmem
    fin_cases j <;> simp
  · intro hi
    rcases hi with rfl | rfl | rfl <;> exact f.labels_mem _

/-- The free face point is the explicit circumcenter of the sorted triple. -/
noncomputable def witness (f : VoronoiFace centers) : Point :=
  DiskCovering.Geometry.Basic.circumcenter (centers (f.labels 0))
    (centers (f.labels 1)) (centers (f.labels 2))

theorem unique_witness
    (hnoThree : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      Basic.PerturbationCurve.orientation (centers i) (centers j) (centers k) ≠ 0)
    (f : VoronoiFace centers) {p : Point}
    (hp : ∀ i ∈ f.val, VoronoiCell centers i p) : p = f.witness := by
  have hi := hp _ (f.labels_mem 0)
  have hj := hp _ (f.labels_mem 1)
  have hk := hp _ (f.labels_mem 2)
  have hij : f.labels 0 ≠ f.labels 1 := f.labels.injective.ne (by decide)
  have hjk : f.labels 1 ≠ f.labels 2 := f.labels.injective.ne (by decide)
  have hik : f.labels 0 ≠ f.labels 2 := f.labels.injective.ne (by decide)
  have harea : cross (vsub (centers (f.labels 1)) (centers (f.labels 0)))
      (vsub (centers (f.labels 2)) (centers (f.labels 0))) ≠ 0 :=
    hnoThree _ _ _ hij hjk hik
  exact Basic.PerturbationCurve.equidistant_center_unique harea
    ⟨le_antisymm (hi.2 _) (hj.2 _), le_antisymm (hi.2 _) (hk.2 _)⟩
    (Basic.PerturbationCurve.circum_equidistant _ _ _ harea)

theorem witness_mem
    (hnoThree : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      Basic.PerturbationCurve.orientation (centers i) (centers j) (centers k) ≠ 0)
    (f : VoronoiFace centers) (i : Fin m) (hi : i ∈ f.val) :
    VoronoiCell centers i f.witness := by
  obtain ⟨p, hp⟩ := ((mem_voronoiFaces_iff centers f.val).mp f.prop).2
  rw [← f.unique_witness hnoThree hp]
  exact hp i hi

/-- In general position the three listed centers are exactly all owners of
this interior vertex. Hence distinct rows cannot name the same vertex. -/
theorem owners_iff
    (hnoThree : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      Basic.PerturbationCurve.orientation (centers i) (centers j) (centers k) ≠ 0)
    (hnoFour : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      ¬ FourPointCocircular (centers i) (centers j) (centers k) (centers l))
    (hnoBoundary : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      ¬ BoundaryCircumcenter (centers i) (centers j) (centers k))
    (f : VoronoiFace centers) (i : Fin m) :
    VoronoiCell centers i f.witness ↔ i ∈ f.val := by
  have hi := f.witness_mem hnoThree _ (f.labels_mem 0)
  have hj := f.witness_mem hnoThree _ (f.labels_mem 1)
  have hk := f.witness_mem hnoThree _ (f.labels_mem 2)
  have hvertex := triple_voronoi_tie_is_trivalent_interior centers
    hnoThree hnoFour hnoBoundary
    (f.labels.injective.ne (by decide : (0 : Fin 3) ≠ 1))
    (f.labels.injective.ne (by decide : (1 : Fin 3) ≠ 2))
    (f.labels.injective.ne (by decide : (0 : Fin 3) ≠ 2)) hi hj hk
  exact ⟨fun h => (f.mem_iff_labels i).mpr (hvertex.2.2 i h),
    f.witness_mem hnoThree i⟩

theorem witness_injective
    (hnoThree : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      Basic.PerturbationCurve.orientation (centers i) (centers j) (centers k) ≠ 0)
    (hnoFour : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      ¬ FourPointCocircular (centers i) (centers j) (centers k) (centers l))
    (hnoBoundary : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      ¬ BoundaryCircumcenter (centers i) (centers j) (centers k)) :
    Function.Injective (witness (centers := centers)) := by
  intro f g hfg
  apply Subtype.ext
  ext i
  rw [← f.owners_iff hnoThree hnoFour hnoBoundary i,
    ← g.owners_iff hnoThree hnoFour hnoBoundary i, hfg]

end VoronoiFace

/-- Every geometric triple tie occurs in the extracted finite set, with its
same point as the explicitly computed face witness. -/
theorem triple_voronoi_tie_mem_faces
    {m : ℕ} (centers : Fin m → Point)
    (hnoThree : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      Basic.PerturbationCurve.orientation (centers i) (centers j) (centers k) ≠ 0)
    {p : Point} {i j k : Fin m}
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (hi : VoronoiCell centers i p) (hj : VoronoiCell centers j p)
    (hk : VoronoiCell centers k p) :
    ∃ f : VoronoiFace centers, f.val = {i,j,k} ∧ f.witness = p := by
  classical
  have hcard : ({i,j,k} : Finset (Fin m)).card = 3 := by
    simp [hij,hjk,hik]
  have hp : ∀ l ∈ ({i,j,k} : Finset (Fin m)), VoronoiCell centers l p := by
    intro l hl
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl <;> assumption
  let f : VoronoiFace centers :=
    ⟨{i,j,k}, (mem_voronoiFaces_iff centers _).mpr ⟨hcard,p,hp⟩⟩
  exact ⟨f,rfl,(f.unique_witness hnoThree hp).symm⟩

theorem voronoiFaces_card_le_choose {m : ℕ} (centers : Fin m → Point) :
    (voronoiFaces centers).card ≤ m.choose 3 := by
  classical
  calc
    (voronoiFaces centers).card ≤ (Finset.univ.powersetCard 3).card :=
      Finset.card_filter_le _ _
    _ = m.choose 3 := by simp [Finset.card_powersetCard]

theorem triple_voronoi_face_witness_rods
    {m : ℕ} (centers : Fin m → Point) {r : ℝ}
    (hcover : covers m centers r)
    (hnoThree : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      Basic.PerturbationCurve.orientation (centers i) (centers j) (centers k) ≠ 0)
    (hnoFour : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      ¬ FourPointCocircular (centers i) (centers j) (centers k) (centers l))
    (hnoBoundary : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      ¬ BoundaryCircumcenter (centers i) (centers j) (centers k))
    {p : Point} {i j k : Fin m}
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (hi : VoronoiCell centers i p) (hj : VoronoiCell centers j p)
    (hk : VoronoiCell centers k p) :
    sqNorm p < 1 ∧
      length (vsub p (centers i)) ≤ r ∧
      length (vsub p (centers j)) ≤ r ∧
      length (vsub p (centers k)) ≤ r := by
  have hvertex := triple_voronoi_tie_is_trivalent_interior centers
    hnoThree hnoFour hnoBoundary hij hjk hik hi hj hk
  obtain ⟨l, hl⟩ := hcover.2 p (by
    change sqDist p (0, 0) ≤ 1
    simpa [sqDist, sqNorm] using hvertex.1.le)
  have hdi : sqDist p (centers i) ≤ r ^ 2 :=
    le_trans (hi.2 l) hl
  have hdj : sqDist p (centers j) ≤ r ^ 2 :=
    le_trans (hj.2 l) hl
  have hdk : sqDist p (centers k) ≤ r ^ 2 :=
    le_trans (hk.2 l) hl
  have hlen (q : Fin m) (hd : sqDist p (centers q) ≤ r ^ 2) :
      length (vsub p (centers q)) ≤ r := by
    have hs : length (vsub p (centers q)) ^ 2 = sqDist p (centers q) := by
      rw [length_sq]
      rfl
    have hn := length_nonneg (vsub p (centers q))
    have hr := hcover.1
    nlinarith
  exact ⟨hvertex.1, hlen i hdi, hlen j hdj, hlen k hdk⟩

/-- The common Voronoi edge of two centers is convex. In particular, any
blend of two points that both tie the same pair remains on that pair's
bisector and remains in both closed cells. This is the local geometric fact
needed before proving that the extracted pair-face incidence is an interval. -/
theorem pair_voronoi_blend
    {m : ℕ} {centers : Fin m → Point} {i j : Fin m}
    (p q : Point) (_hij : i ≠ j)
    (hip : VoronoiCell centers i p) (hjp : VoronoiCell centers j p)
    (hiq : VoronoiCell centers i q) (hjq : VoronoiCell centers j q)
    {a : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) :
    VoronoiCell centers i (blend a p q) ∧
      VoronoiCell centers j (blend a p q) ∧
      sqDist (blend a p q) (centers i) =
        sqDist (blend a p q) (centers j) := by
  have hi := cell_blend ha ha1 hip hiq
  have hj := cell_blend ha ha1 hjp hjq
  exact ⟨hi, hj, le_antisymm (hi.2 j) (hj.2 i)⟩

theorem pair_third_tie_propagates_to_endpoint
    {m : ℕ} {centers : Fin m → Point} {i k : Fin m}
    (p q : Point) (hip : VoronoiCell centers i p)
    (hiq : VoronoiCell centers i q)
    (hkp : VoronoiCell centers k p)
    {a : ℝ} (ha : 0 < a) (ha1 : a < 1)
    (hka : VoronoiCell centers k (blend a p q)) :
    VoronoiCell centers k q := by
  have hpi : sqDist p (centers i) = sqDist p (centers k) :=
    le_antisymm (hip.2 k) (hkp.2 i)
  have hia : VoronoiCell centers i (blend a p q) :=
    cell_blend ha.le ha1.le hip hiq
  have hiaK : sqDist (blend a p q) (centers i) =
      sqDist (blend a p q) (centers k) :=
    le_antisymm (hia.2 k) (hka.2 i)
  have hdiff := blend_distance_difference a p q (centers i) (centers k)
  have hqEq : sqDist q (centers i) = sqDist q (centers k) := by
    nlinarith
  refine ⟨hiq.1, ?_⟩
  intro j
  nlinarith [hiq.2 j]

/-- Every row of the extracted face set automatically supplies its interior
free point and all three required rods. No face-witness premise is supplied
by the caller. -/
theorem VoronoiFace.witness_rods
    {m : ℕ} {centers : Fin m → Point} {r : ℝ}
    (hcover : covers m centers r)
    (hnoThree : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      Basic.PerturbationCurve.orientation (centers i) (centers j) (centers k) ≠ 0)
    (hnoFour : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      ¬ FourPointCocircular (centers i) (centers j) (centers k) (centers l))
    (hnoBoundary : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      ¬ BoundaryCircumcenter (centers i) (centers j) (centers k))
    (f : VoronoiFace centers) :
    sqNorm f.witness < 1 ∧
      ∀ i ∈ f.val, length (vsub f.witness (centers i)) ≤ r := by
  have hi := f.witness_mem hnoThree _ (f.labels_mem 0)
  have hj := f.witness_mem hnoThree _ (f.labels_mem 1)
  have hk := f.witness_mem hnoThree _ (f.labels_mem 2)
  have hrods := triple_voronoi_face_witness_rods centers hcover
    hnoThree hnoFour hnoBoundary
    (f.labels.injective.ne (by decide : (0 : Fin 3) ≠ 1))
    (f.labels.injective.ne (by decide : (1 : Fin 3) ≠ 2))
    (f.labels.injective.ne (by decide : (0 : Fin 3) ≠ 2)) hi hj hk
  refine ⟨hrods.1,?_⟩
  intro i hi
  rcases (f.mem_iff_labels i).mp hi with rfl | rfl | rfl
  · exact hrods.2.1
  · exact hrods.2.2.1
  · exact hrods.2.2.2

/-- Extend an injective boundary ordering of a finite center set to a
surjective list of `slotCount` sites. The remaining center labels are put in
the next slots and excess slots use the supplied padding map. -/
theorem exists_surjective_site_map
    {boundaryCount centerCount slotCount : ℕ}
    (boundaryCount_le_slots : boundaryCount ≤ slotCount)
    (centerCount_le_slots : centerCount ≤ slotCount)
    (boundaryLabels : Fin boundaryCount → Fin centerCount)
    (boundaryLabels_injective : Function.Injective boundaryLabels)
    (padding : Fin (slotCount-centerCount) → Fin centerCount) :
    ∃ site : Fin slotCount → Fin centerCount,
      Function.Surjective site ∧
      ∀ i : Fin boundaryCount,
        site ⟨i.val, by omega⟩ = boundaryLabels i := by
  classical
  let used : Finset (Fin centerCount) := Finset.univ.image boundaryLabels
  have husedCard : used.card = boundaryCount := by
    dsimp [used]
    rw [Finset.card_image_of_injective _ boundaryLabels_injective]
    simp
  have boundary_le_centers : boundaryCount ≤ centerCount := by
    have hle : used.card ≤ centerCount := by
      simpa using (Finset.card_le_univ used)
    omega
  let missing : Finset (Fin centerCount) := Finset.univ \ used
  have hmissingCard : missing.card = centerCount - boundaryCount := by
    dsimp [missing]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ used), husedCard]
    simp
  let missingEnum : Fin (centerCount-boundaryCount) ≃
      {x : Fin centerCount // x ∈ missing} :=
    (Finset.equivFinOfCardEq hmissingCard).symm
  let site : Fin slotCount → Fin centerCount := fun i =>
    if hi : i.val < boundaryCount then
      boundaryLabels ⟨i.val,hi⟩
    else if hi : i.val < centerCount then
      (missingEnum ⟨i.val-boundaryCount, by omega⟩).val
    else padding ⟨i.val-centerCount, by omega⟩
  have hsiteBoundary (i : Fin boundaryCount) :
      site ⟨i.val, by omega⟩ = boundaryLabels i := by
    simp [site]
  refine ⟨site, ?_, hsiteBoundary⟩
  intro x
  by_cases hx : x ∈ used
  · obtain ⟨i,hi,hix⟩ := Finset.mem_image.mp hx
    have hslot : i.val < slotCount := lt_of_lt_of_le i.isLt boundaryCount_le_slots
    refine ⟨⟨i.val,hslot⟩,?_⟩
    rw [hsiteBoundary i]
    exact hix
  · have hxMissing : x ∈ missing := by
      simp [missing,used,hx]
    let j : Fin (centerCount-boundaryCount) := missingEnum.symm ⟨x,hxMissing⟩
    have hsum : boundaryCount + (centerCount-boundaryCount) = centerCount :=
      Nat.add_sub_of_le boundary_le_centers
    have hsiteLt : boundaryCount+j.val < slotCount := by
      have hj := j.isLt
      omega
    refine ⟨⟨boundaryCount+j.val,hsiteLt⟩,?_⟩
    have hnotBoundary : ¬ boundaryCount+j.val < boundaryCount := by omega
    have hbelowCenter : boundaryCount+j.val < centerCount := by
      have hj := j.isLt
      omega
    have heq : missingEnum j = ⟨x,hxMissing⟩ :=
      Equiv.apply_symm_apply missingEnum ⟨x,hxMissing⟩
    simp [site,hnotBoundary,hbelowCenter,j,heq]

end
end DiskCovering.Geometry.UnitDiskVoronoi
