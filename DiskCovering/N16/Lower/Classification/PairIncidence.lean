module

public import DiskCovering.N16.Lower.Classification.TripleEdge

@[expose] public section

/-! Actual shared Voronoi segments and the face witnesses at their ends. -/

namespace DiskCovering.N16.Lower.Classification
open Geometry.Basic (BoundaryCircumcenter FourPointCocircular blend blend_sqNorm dot sqDist_pos sqNorm unitDisk_iff)
open Geometry.UnitDiskVoronoi (VoronoiCell)

open DiskCovering.N16.Root

structure PairExtrema {m : ℕ} (centers : Fin m → Point) (i j : Fin m) where
  minimum : Point
  maximum : Point
  distinct : minimum ≠ maximum
  minimum_i : VoronoiCell centers i minimum
  minimum_j : VoronoiCell centers j minimum
  maximum_i : VoronoiCell centers i maximum
  maximum_j : VoronoiCell centers j maximum
  bounds : ∀ q, VoronoiCell centers i q → VoronoiCell centers j q →
    dot (pairNormal (centers i) (centers j)) minimum ≤
        dot (pairNormal (centers i) (centers j)) q ∧
    dot (pairNormal (centers i) (centers j)) q ≤
        dot (pairNormal (centers i) (centers j)) maximum
  minimum_kind : sqNorm minimum = 1 ∨ ∃ f : VoronoiFace centers,
    i ∈ f.val ∧ j ∈ f.val ∧ f.witness = minimum
  maximum_kind : sqNorm maximum = 1 ∨ ∃ f : VoronoiFace centers,
    i ∈ f.val ∧ j ∈ f.val ∧ f.witness = maximum

/-- Projection extrema of the real common cell are distinct and each is
either a boundary tie or the witness of an extracted face. -/
theorem actual_pair_has_extrema {m : ℕ}
    (centers : Fin m → Point) (hinj : Function.Injective centers)
    (hcenters : ∀ i, inUnitDisk (centers i))
    (hnoThree : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      SitePerturbationCurve.orientation (centers i) (centers j) (centers k) ≠ 0)
    (hnoFour : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      ¬ FourPointCocircular (centers i) (centers j) (centers k) (centers l))
    (hnoBoundary : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      ¬ BoundaryCircumcenter (centers i) (centers j) (centers k))
    {i j : Fin m} (hij : i ≠ j)
    (hne : ∃ p, VoronoiCell centers i p ∧ VoronoiCell centers j p) :
    Nonempty (PairExtrema centers i j) := by
  obtain ⟨lo, hi, hloi, hloj, hhii, hhij, hbounds⟩ :=
    shared_pair_cell_projection_extrema centers hne
  obtain ⟨p, q, hpq, hpi, hpj, hqi, hqj⟩ :=
    actual_pair_cell_nontrivial centers hinj hcenters hnoThree hnoFour hnoBoundary hij hne
  have hlohi : lo ≠ hi := by
    intro heq
    have hpBounds := hbounds p hpi hpj
    have hqBounds := hbounds q hqi hqj
    have heqProj : dot (pairNormal (centers i) (centers j)) p =
        dot (pairNormal (centers i) (centers j)) q := by
      rw [heq] at hpBounds hqBounds
      linarith
    exact hpq (pair_tie_normal_projection_injective hij hinj hpi hpj hqi hqj heqProj)
  have hloKind : sqNorm lo = 1 ∨ ∃ f : VoronoiFace centers,
      i ∈ f.val ∧ j ∈ f.val ∧ f.witness = lo := by
    have hmin : ∀ q, VoronoiCell centers i q → VoronoiCell centers j q →
        dot (pairNormal (centers i) (centers j)) lo ≤
          dot (pairNormal (centers i) (centers j)) q := by
      intro q hqi hqj
      exact (hbounds q hqi hqj).1
    rcases shared_pair_min_projection_has_boundary_or_third_owner
      centers hinj hij hloi hloj hmin with h | ⟨k, hki, hkj, hk⟩
    · exact Or.inl h
    · obtain ⟨f, hval, hwitness⟩ := triple_voronoi_tie_mem_faces centers hnoThree
        hij (Ne.symm hkj) (Ne.symm hki) hloi hloj hk
      right
      refine ⟨f, ?_, ?_, hwitness⟩ <;> rw [hval] <;> simp
  have hhiKind : sqNorm hi = 1 ∨ ∃ f : VoronoiFace centers,
      i ∈ f.val ∧ j ∈ f.val ∧ f.witness = hi := by
    have hmax : ∀ q, VoronoiCell centers i q → VoronoiCell centers j q →
        dot (pairNormal (centers i) (centers j)) q ≤
          dot (pairNormal (centers i) (centers j)) hi := by
      intro q hqi hqj
      exact (hbounds q hqi hqj).2
    rcases shared_pair_max_projection_has_boundary_or_third_owner
      centers hinj hij hhii hhij hmax with h | ⟨k, hki, hkj, hk⟩
    · exact Or.inl h
    · obtain ⟨f, hval, hwitness⟩ := triple_voronoi_tie_mem_faces centers hnoThree
        hij (Ne.symm hkj) (Ne.symm hki) hhii hhij hk
      right
      refine ⟨f, ?_, ?_, hwitness⟩ <;> rw [hval] <;> simp
  exact ⟨⟨lo, hi, hlohi, hloi, hloj, hhii, hhij, hbounds, hloKind, hhiKind⟩⟩

/-- Every actual triangular face containing the pair is witnessed at one
of the two endpoints of its shared Voronoi segment. -/
theorem PairExtrema.face_witness_at_endpoint {m : ℕ}
    {centers : Fin m → Point} {i j : Fin m}
    (e : PairExtrema centers i j) (hinj : Function.Injective centers)
    (hnoThree : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      SitePerturbationCurve.orientation (centers i) (centers j) (centers k) ≠ 0)
    (hij : i ≠ j) (f : VoronoiFace centers)
    (hif : i ∈ f.val) (hjf : j ∈ f.val) :
    f.witness = e.minimum ∨ f.witness = e.maximum := by
  have hfi := f.witness_mem hnoThree i hif
  have hfj := f.witness_mem hnoThree j hjf
  have hb := e.bounds f.witness hfi hfj
  let n := pairNormal (centers i) (centers j)
  by_cases hmin : dot n f.witness = dot n e.minimum
  · left
    exact pair_tie_normal_projection_injective hij hinj hfi hfj
      e.minimum_i e.minimum_j hmin
  by_cases hmax : dot n f.witness = dot n e.maximum
  · right
    exact pair_tie_normal_projection_injective hij hinj hfi hfj
      e.maximum_i e.maximum_j hmax
  have hlt1 : dot n e.minimum < dot n f.witness :=
    lt_of_le_of_ne hb.1 (Ne.symm hmin)
  have hlt2 : dot n f.witness < dot n e.maximum :=
    lt_of_le_of_ne hb.2 hmax
  obtain ⟨a, ha, ha1, hprojection⟩ := strict_between_real_convex hlt1 hlt2
  have hblend : f.witness = blend a e.minimum e.maximum :=
    pair_tie_is_blend_of_normal_projection hij hinj
      e.minimum_i e.minimum_j e.maximum_i e.maximum_j hfi hfj ha.le ha1.le hprojection
  obtain ⟨k, hk, hki, hkj⟩ := face_exists_third_label f i j
  have hkowner := f.witness_mem hnoThree k hk
  rw [hblend] at hkowner
  have htwo := pair_shared_edge_strict_interior_has_exactly_two_owners
    centers hnoThree hij e.distinct e.minimum_i e.minimum_j e.maximum_i e.maximum_j ha ha1
  rcases htwo.2.2 k hkowner with h | h
  · exact (hki h).elim
  · exact (hkj h).elim

/-- The witness of every extracted face is strictly inside the unit disk. -/
theorem VoronoiFace.witness_interior {m : ℕ} {centers : Fin m → Point}
    (hnoThree : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      SitePerturbationCurve.orientation (centers i) (centers j) (centers k) ≠ 0)
    (hnoFour : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      ¬ FourPointCocircular (centers i) (centers j) (centers k) (centers l))
    (hnoBoundary : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      ¬ BoundaryCircumcenter (centers i) (centers j) (centers k))
    (f : VoronoiFace centers) : sqNorm f.witness < 1 := by
  have htie := triple_voronoi_tie_is_trivalent_interior centers
    hnoThree hnoFour hnoBoundary
    (f.labels.injective.ne (by decide : (0 : Fin 3) ≠ 1))
    (f.labels.injective.ne (by decide : (1 : Fin 3) ≠ 2))
    (f.labels.injective.ne (by decide : (0 : Fin 3) ≠ 2))
    (f.witness_mem hnoThree _ (f.labels_mem 0))
    (f.witness_mem hnoThree _ (f.labels_mem 1))
    (f.witness_mem hnoThree _ (f.labels_mem 2))
  exact htie.1

/-- A point of the common cell on the unit circle is one of the two
projection extrema of that same cell. -/
theorem PairExtrema.boundary_at_endpoint {m : ℕ}
    {centers : Fin m → Point} {i j : Fin m}
    (e : PairExtrema centers i j) (hinj : Function.Injective centers)
    (hij : i ≠ j) {p : Point} (hpunit : sqNorm p = 1)
    (hpi : VoronoiCell centers i p) (hpj : VoronoiCell centers j p) :
    p = e.minimum ∨ p = e.maximum := by
  have hb := e.bounds p hpi hpj
  let n := pairNormal (centers i) (centers j)
  by_cases hmin : dot n p = dot n e.minimum
  · left
    exact pair_tie_normal_projection_injective hij hinj hpi hpj
      e.minimum_i e.minimum_j hmin
  by_cases hmax : dot n p = dot n e.maximum
  · right
    exact pair_tie_normal_projection_injective hij hinj hpi hpj
      e.maximum_i e.maximum_j hmax
  have hlt1 : dot n e.minimum < dot n p := lt_of_le_of_ne hb.1 (Ne.symm hmin)
  have hlt2 : dot n p < dot n e.maximum := lt_of_le_of_ne hb.2 hmax
  obtain ⟨a, ha, ha1, hprojection⟩ := strict_between_real_convex hlt1 hlt2
  have hblend : p = blend a e.minimum e.maximum :=
    pair_tie_is_blend_of_normal_projection hij hinj
      e.minimum_i e.minimum_j e.maximum_i e.maximum_j hpi hpj ha.le ha1.le hprojection
  have hlo := (unitDisk_iff e.minimum).mp e.minimum_i.1
  have hhi := (unitDisk_iff e.maximum).mp e.maximum_i.1
  have hweighted : a * sqNorm e.minimum + (1-a) * sqNorm e.maximum ≤ 1 := by
    have h1 := mul_le_mul_of_nonneg_left hlo ha.le
    have h2 := mul_le_mul_of_nonneg_left hhi (sub_nonneg.mpr ha1.le)
    nlinarith
  have hpenalty : 0 < a * (1-a) * sqDist e.minimum e.maximum :=
    mul_pos (mul_pos ha (sub_pos.mpr ha1)) (sqDist_pos e.distinct)
  have hinside : sqNorm (blend a e.minimum e.maximum) < 1 := by
    rw [blend_sqNorm]
    linarith
  rw [hblend] at hpunit
  exact False.elim ((not_lt_of_ge (le_of_eq hpunit.symm)) hinside)

/-- An actual pair with no common boundary point has exactly two incident
three-center faces. -/
theorem pair_faces_eq_two_of_no_boundary {m : ℕ}
    (centers : Fin m → Point) (hinj : Function.Injective centers)
    (hcenters : ∀ i, inUnitDisk (centers i))
    (hnoThree : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      SitePerturbationCurve.orientation (centers i) (centers j) (centers k) ≠ 0)
    (hnoFour : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      ¬ FourPointCocircular (centers i) (centers j) (centers k) (centers l))
    (hnoBoundary : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      ¬ BoundaryCircumcenter (centers i) (centers j) (centers k))
    {i j : Fin m} (hij : i ≠ j)
    (hne : ∃ p, VoronoiCell centers i p ∧ VoronoiCell centers j p)
    (hnot : ∀ p, sqNorm p = 1 → ¬ (VoronoiCell centers i p ∧ VoronoiCell centers j p)) :
    (voronoiPairFaces centers i j).card = 2 := by
  classical
  obtain ⟨e⟩ := actual_pair_has_extrema centers hinj hcenters
    hnoThree hnoFour hnoBoundary hij hne
  obtain ⟨f, hfi, hfj, hfpoint⟩ : ∃ f : VoronoiFace centers,
      i ∈ f.val ∧ j ∈ f.val ∧ f.witness = e.minimum := by
    rcases e.minimum_kind with h | h
    · exact False.elim (hnot e.minimum h ⟨e.minimum_i, e.minimum_j⟩)
    · exact h
  obtain ⟨g, hgi, hgj, hgpoint⟩ : ∃ g : VoronoiFace centers,
      i ∈ g.val ∧ j ∈ g.val ∧ g.witness = e.maximum := by
    rcases e.maximum_kind with h | h
    · exact False.elim (hnot e.maximum h ⟨e.maximum_i, e.maximum_j⟩)
    · exact h
  have hfmem : f.val ∈ voronoiPairFaces centers i j := by
    simp [voronoiPairFaces, Geometry.UnitDiskVoronoi.voronoiPairFaces, f.prop, hfi, hfj]
  have hgmem : g.val ∈ voronoiPairFaces centers i j := by
    simp [voronoiPairFaces, Geometry.UnitDiskVoronoi.voronoiPairFaces, g.prop, hgi, hgj]
  have hfg : f.val ≠ g.val := by
    intro heq
    have hfg' : f = g := Subtype.ext heq
    have hpoints : f.witness = g.witness := congrArg VoronoiFace.witness hfg'
    exact e.distinct (hfpoint.symm.trans (hpoints.trans hgpoint))
  have hlower : 1 < (voronoiPairFaces centers i j).card :=
    Finset.one_lt_card.mpr ⟨f.val, hfmem, g.val, hgmem, hfg⟩
  have hupper := voronoiPairFaces_card_le_two centers hinj hnoThree hnoFour hnoBoundary hij
  omega

/-- If an actual pair meets the unit circle, at most one of its segment
endpoints can be a face witness. -/
theorem pair_faces_le_one_of_boundary {m : ℕ}
    (centers : Fin m → Point) (hinj : Function.Injective centers)
    (hcenters : ∀ i, inUnitDisk (centers i))
    (hnoThree : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      SitePerturbationCurve.orientation (centers i) (centers j) (centers k) ≠ 0)
    (hnoFour : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      ¬ FourPointCocircular (centers i) (centers j) (centers k) (centers l))
    (hnoBoundary : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      ¬ BoundaryCircumcenter (centers i) (centers j) (centers k))
    {i j : Fin m} (hij : i ≠ j) {p : Point} (hpunit : sqNorm p = 1)
    (hpi : VoronoiCell centers i p) (hpj : VoronoiCell centers j p) :
    (voronoiPairFaces centers i j).card ≤ 1 := by
  classical
  obtain ⟨e⟩ := actual_pair_has_extrema centers hinj hcenters
    hnoThree hnoFour hnoBoundary hij ⟨p, hpi, hpj⟩
  have hpEnd := e.boundary_at_endpoint hinj hij hpunit hpi hpj
  have hfaceEqual (f g : VoronoiFace centers)
      (hfi : i ∈ f.val) (hfj : j ∈ f.val)
      (hgi : i ∈ g.val) (hgj : j ∈ g.val) : f.witness = g.witness := by
    have hfEnd := e.face_witness_at_endpoint hinj hnoThree hij f hfi hfj
    have hgEnd := e.face_witness_at_endpoint hinj hnoThree hij g hgi hgj
    have hfInside := f.witness_interior hnoThree hnoFour hnoBoundary
    have hgInside := g.witness_interior hnoThree hnoFour hnoBoundary
    rcases hpEnd with hpmin | hpmax
    · have hf : f.witness = e.maximum := by
        rcases hfEnd with h | h
        · rw [h, ← hpmin, hpunit] at hfInside
          exact False.elim ((lt_irrefl _) hfInside)
        · exact h
      have hg : g.witness = e.maximum := by
        rcases hgEnd with h | h
        · rw [h, ← hpmin, hpunit] at hgInside
          exact False.elim ((lt_irrefl _) hgInside)
        · exact h
      exact hf.trans hg.symm
    · have hf : f.witness = e.minimum := by
        rcases hfEnd with h | h
        · exact h
        · rw [h, ← hpmax, hpunit] at hfInside
          exact False.elim ((lt_irrefl _) hfInside)
      have hg : g.witness = e.minimum := by
        rcases hgEnd with h | h
        · exact h
        · rw [h, ← hpmax, hpunit] at hgInside
          exact False.elim ((lt_irrefl _) hgInside)
      exact hf.trans hg.symm
  apply Finset.card_le_one.mpr
  intro a ha b hb
  have ha' := Finset.mem_filter.mp ha
  have hb' := Finset.mem_filter.mp hb
  let f : VoronoiFace centers := ⟨a, ha'.1⟩
  let g : VoronoiFace centers := ⟨b, hb'.1⟩
  have heq := hfaceEqual f g ha'.2.1 ha'.2.2 hb'.2.1 hb'.2.2
  have hfg := VoronoiFace.witness_injective hnoThree hnoFour hnoBoundary heq
  exact congrArg Subtype.val hfg

end DiskCovering.N16.Lower.Classification
