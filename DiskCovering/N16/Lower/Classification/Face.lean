module

public import DiskCovering.Geometry.UnitDiskVoronoi.Faces
public import DiskCovering.N16.Lower.Classification.Grid
public import DiskCovering.N16.Lower.Classification.RodTable
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Sort

@[expose] public section

/-! N16 adapters for actual unit-disk Voronoi faces, followed by the
16-slot auxiliary-rod specialization. The shared provider owns the geometric proofs. -/

namespace DiskCovering.N16.Lower.Classification
open Geometry.Basic (BoundaryCircumcenter FourPointCocircular blend length sqNorm vsub)
open Geometry.UnitDiskVoronoi (VoronoiCell)

open DiskCovering.N16.Root

/-- The actual finite face set: three distinct center labels with a common
Voronoi point in the unit disk. This is a geometric extraction, not an
external certificate or an assumption that a supplied face table is complete. -/
noncomputable abbrev voronoiFaces {m : ℕ} (centers : Fin m → Point) :
    Finset (Finset (Fin m)) :=
  Geometry.UnitDiskVoronoi.voronoiFaces (m := m) (centers := centers)

theorem mem_voronoiFaces_iff {m : ℕ} (centers : Fin m → Point)
    (s : Finset (Fin m)) :
    s ∈ voronoiFaces centers ↔
      s.card = 3 ∧ ∃ p, ∀ i ∈ s, VoronoiCell centers i p := by
  exact Geometry.UnitDiskVoronoi.mem_voronoiFaces_iff
     (m := m) (centers := centers) (s := s)

/-- A face is indexed by its unordered set of three actual center labels. -/
noncomputable abbrev VoronoiFace {m : ℕ} (centers : Fin m → Point) :=
  Geometry.UnitDiskVoronoi.VoronoiFace (m := m) (centers := centers)

namespace VoronoiFace

variable {m : ℕ} {centers : Fin m → Point}

theorem card (f : VoronoiFace centers) : f.val.card = 3 := by
  exact Geometry.UnitDiskVoronoi.VoronoiFace.card
     (m := m) (centers := centers) (f := f)

/-- Increasing labels eliminate the six permutations of any center triple. -/
noncomputable abbrev labels (f : VoronoiFace centers) : Fin 3 ↪o Fin m :=
  Geometry.UnitDiskVoronoi.VoronoiFace.labels (m := m) (centers := centers) (f := f)

theorem labels_mem (f : VoronoiFace centers) (i : Fin 3) :
    f.labels i ∈ f.val := by
  exact Geometry.UnitDiskVoronoi.VoronoiFace.labels_mem
     (m := m) (centers := centers) (f := f) (i := i)

theorem mem_iff_labels (f : VoronoiFace centers) (i : Fin m) :
    i ∈ f.val ↔ i = f.labels 0 ∨ i = f.labels 1 ∨ i = f.labels 2 := by
  exact Geometry.UnitDiskVoronoi.VoronoiFace.mem_iff_labels
     (m := m) (centers := centers) (f := f) (i := i)

/-- The free face point is the explicit circumcenter of the sorted triple. -/
noncomputable abbrev witness (f : VoronoiFace centers) : Point :=
  Geometry.UnitDiskVoronoi.VoronoiFace.witness (m := m) (centers := centers) (f := f)

theorem unique_witness
    (hnoThree : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      DiskCovering.N16.Lower.Classification.SitePerturbationCurve.orientation (centers i) (centers j) (centers k) ≠ 0)
    (f : VoronoiFace centers) {p : Point}
    (hp : ∀ i ∈ f.val, VoronoiCell centers i p) : p = f.witness := by
  exact Geometry.UnitDiskVoronoi.VoronoiFace.unique_witness
     (m := m) (centers := centers) (hnoThree := hnoThree) (f := f) (p := p) (hp := hp)

theorem witness_mem
    (hnoThree : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      DiskCovering.N16.Lower.Classification.SitePerturbationCurve.orientation (centers i) (centers j) (centers k) ≠ 0)
    (f : VoronoiFace centers) (i : Fin m) (hi : i ∈ f.val) :
    VoronoiCell centers i f.witness := by
  exact Geometry.UnitDiskVoronoi.VoronoiFace.witness_mem
     (m := m) (centers := centers) (hnoThree := hnoThree) (f := f) (i := i) (hi := hi)

/-- In general position the three listed centers are exactly all owners of
this interior vertex. Hence distinct rows cannot name the same vertex. -/
theorem owners_iff
    (hnoThree : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      DiskCovering.N16.Lower.Classification.SitePerturbationCurve.orientation (centers i) (centers j) (centers k) ≠ 0)
    (hnoFour : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      ¬ FourPointCocircular (centers i) (centers j) (centers k) (centers l))
    (hnoBoundary : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      ¬ BoundaryCircumcenter (centers i) (centers j) (centers k))
    (f : VoronoiFace centers) (i : Fin m) :
    VoronoiCell centers i f.witness ↔ i ∈ f.val := by
  exact Geometry.UnitDiskVoronoi.VoronoiFace.owners_iff
     (m := m) (centers := centers) (hnoThree := hnoThree) (hnoFour := hnoFour)
     (hnoBoundary := hnoBoundary) (f := f) (i := i)

theorem witness_injective
    (hnoThree : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      DiskCovering.N16.Lower.Classification.SitePerturbationCurve.orientation (centers i) (centers j) (centers k) ≠ 0)
    (hnoFour : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      ¬ FourPointCocircular (centers i) (centers j) (centers k) (centers l))
    (hnoBoundary : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      ¬ BoundaryCircumcenter (centers i) (centers j) (centers k)) :
    Function.Injective (witness (centers := centers)) := by
  exact Geometry.UnitDiskVoronoi.VoronoiFace.witness_injective
     (m := m) (centers := centers) (hnoThree := hnoThree) (hnoFour := hnoFour)
     (hnoBoundary := hnoBoundary)

end VoronoiFace

/-- Every geometric triple tie occurs in the extracted finite set, with its
same point as the explicitly computed face witness. -/
theorem triple_voronoi_tie_mem_faces
    {m : ℕ} (centers : Fin m → Point)
    (hnoThree : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      SitePerturbationCurve.orientation (centers i) (centers j) (centers k) ≠ 0)
    {p : Point} {i j k : Fin m}
    (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (hi : VoronoiCell centers i p) (hj : VoronoiCell centers j p)
    (hk : VoronoiCell centers k p) :
    ∃ f : VoronoiFace centers, f.val = {i,j,k} ∧ f.witness = p := by
  exact Geometry.UnitDiskVoronoi.triple_voronoi_tie_mem_faces
     (m := m) (centers := centers) (hnoThree := hnoThree) (p := p) (i := i) (j := j) (k := k)
     (hij := hij) (hjk := hjk) (hik := hik) (hi := hi) (hj := hj) (hk := hk)

theorem voronoiFaces_card_le_choose {m : ℕ} (centers : Fin m → Point) :
    (voronoiFaces centers).card ≤ m.choose 3 := by
  exact Geometry.UnitDiskVoronoi.voronoiFaces_card_le_choose
     (m := m) (centers := centers)

theorem voronoiFaces_card_le_560 {m : ℕ} (centers : Fin m → Point)
    (hm : m ≤ 16) : (voronoiFaces centers).card ≤ 560 := by
  calc
    (voronoiFaces centers).card ≤ m.choose 3 := voronoiFaces_card_le_choose centers
    _ ≤ (16 : ℕ).choose 3 := Nat.choose_le_choose 3 hm
    _ = 560 := by decide +kernel

theorem triple_voronoi_face_witness_rods
    {m : ℕ} (centers : Fin m → Point) {r : ℝ}
    (hcover : covers m centers r)
    (hnoThree : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      SitePerturbationCurve.orientation (centers i) (centers j) (centers k) ≠ 0)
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
  exact Geometry.UnitDiskVoronoi.triple_voronoi_face_witness_rods
     (m := m) (centers := centers) (r := r) (hcover := hcover) (hnoThree := hnoThree)
     (hnoFour := hnoFour) (hnoBoundary := hnoBoundary) (p := p) (i := i) (j := j) (k := k)
     (hij := hij) (hjk := hjk) (hik := hik) (hi := hi) (hj := hj) (hk := hk)

/-- The common Voronoi edge of two centers is convex. In particular, any
blend of two points that both tie the same pair remains on that pair's
bisector and remains in both closed cells. This is the local geometric fact
needed before proving that the extracted pair-face incidence is an interval. -/
theorem pair_voronoi_blend
    {m : ℕ} {centers : Fin m → Point} {i j : Fin m}
    (p q : Point) (hij : i ≠ j)
    (hip : VoronoiCell centers i p) (hjp : VoronoiCell centers j p)
    (hiq : VoronoiCell centers i q) (hjq : VoronoiCell centers j q)
    {a : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) :
    VoronoiCell centers i (blend a p q) ∧
      VoronoiCell centers j (blend a p q) ∧
      sqDist (blend a p q) (centers i) =
        sqDist (blend a p q) (centers j) := by
  exact Geometry.UnitDiskVoronoi.pair_voronoi_blend
     p q hij hip hjp hiq hjq ha ha1

theorem pair_third_tie_propagates_to_endpoint
    {m : ℕ} {centers : Fin m → Point} {i k : Fin m}
    (p q : Point) (hip : VoronoiCell centers i p)
    (hiq : VoronoiCell centers i q)
    (hkp : VoronoiCell centers k p)
    {a : ℝ} (ha : 0 < a) (ha1 : a < 1)
    (hka : VoronoiCell centers k (blend a p q)) :
    VoronoiCell centers k q := by
  exact Geometry.UnitDiskVoronoi.pair_third_tie_propagates_to_endpoint
     (m := m) (centers := centers) (i := i) (k := k) (p := p) (q := q) (hip := hip) (hiq := hiq)
     (hkp := hkp) (a := a) (ha := ha) (ha1 := ha1) (hka := hka)

/-- Every row of the extracted face set automatically supplies its interior
free point and all three required rods. No face-witness premise is supplied
by the caller. -/
theorem VoronoiFace.witness_rods
    {m : ℕ} {centers : Fin m → Point} {r : ℝ}
    (hcover : covers m centers r)
    (hnoThree : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      SitePerturbationCurve.orientation (centers i) (centers j) (centers k) ≠ 0)
    (hnoFour : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      ¬ FourPointCocircular (centers i) (centers j) (centers k) (centers l))
    (hnoBoundary : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      ¬ BoundaryCircumcenter (centers i) (centers j) (centers k))
    (f : VoronoiFace centers) :
    sqNorm f.witness < 1 ∧
      ∀ i ∈ f.val, length (vsub f.witness (centers i)) ≤ r := by
  exact Geometry.UnitDiskVoronoi.VoronoiFace.witness_rods
     (m := m) (centers := centers) (r := r) (hcover := hcover) (hnoThree := hnoThree)
     (hnoFour := hnoFour) (hnoBoundary := hnoBoundary) (f := f)

/-- Once a finite dual face list and its three center-to-witness bounds are
available, this lemma assembles those bounds with the two boundary rod
families into the exact `auxiliary` relation consumed by `CaseRealization`. -/
theorem auxiliary_all_rods_le_of_parts
    (boundary : ℕ) (faces : List Face) (z : ℕ → Point) (ρ : ℝ)
    (hfirst : ∀ i, i < boundary →
      length (vsub (z i) (z (boundary+i))) ≤ ρ)
    (hsecond : ∀ i, i < boundary →
      length (vsub (z i) (z (boundary+(i+1)%boundary))) ≤ ρ)
    (hfaces : ∀ q : Face × ℕ, q ∈ faces.zipIdx →
      length (vsub (z (boundary+16+q.2)) (z (boundary+q.1.1))) ≤ ρ ∧
      length (vsub (z (boundary+16+q.2)) (z (boundary+q.1.2.1))) ≤ ρ ∧
      length (vsub (z (boundary+16+q.2)) (z (boundary+q.1.2.2))) ≤ ρ) :
    ∀ e ∈ auxiliary boundary faces, length (vsub (z e.1) (z e.2)) ≤ ρ := by
  intro e he
  refine Geometry.Rod.IndexedRodTable.length_le boundary 16 faces Face.sites Prod.mk z ρ
    (fun _ _ => rfl) (fun i => hfirst i i.isLt) (fun i => hsecond i i.isLt) ?_
    ((Geometry.Rod.IndexedRodTable.mem_orderedEdges _ _ _ _ _ _).mp he)
  intro i v hv
  have h := hfaces (faces[i], i.val)
    (List.mk_mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem i.isLt))
  simp only [Face.sites, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl
  · exact h.1
  · exact h.2.1
  · exact h.2.2

/-- Extend an injective boundary ordering of a finite center set to a
surjective list of `slotCount` sites. The remaining center labels are put in
the next slots and excess slots repeat the first boundary label. -/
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
  exact Geometry.UnitDiskVoronoi.exists_surjective_site_map
     (boundaryCount := boundaryCount) (centerCount := centerCount) (slotCount := slotCount)
     (boundaryCount_le_slots := boundaryCount_le_slots)
     (centerCount_le_slots := centerCount_le_slots) (boundaryLabels := boundaryLabels)
     (boundaryLabels_injective := boundaryLabels_injective) (padding := padding)


end DiskCovering.N16.Lower.Classification
