module

public import DiskCovering.N14.Lower.Geometry.StrictAffineSupport
public import DiskCovering.N14.Lower.Geometry.TriangleVoronoiBarrier

@[expose] public section

/-! Every real adjacency has a strict two-owner support in the open target
disk.  At a triple vertex a small displacement on the pair bisector drops
the third owner, while the finitely many other strict margins persist. -/

namespace DiskCovering.N14.Lower.Geometry.ActualPairSupport
open DiskCovering.Geometry.Basic (PreparedCover cross sqNorm unitDisk_iff vadd vsmul vsub)
open DiskCovering.Geometry.UnitDiskVoronoi (VoronoiCell unitBoundaryCells)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.N14.Lower.Geometry.StrictAffineSupport
noncomputable section

theorem strict_pair_witness {budget : ℕ} {ρ : ℝ} (C : PreparedCover budget ρ)
    {i j : Fin C.m} (hij : VoronoiAdjacent C.center i j) :
    ∃ p, sqNorm p < 1 ∧ VoronoiCell C.center i p ∧ VoronoiCell C.center j p ∧
      ∀ k, k ≠ i → k ≠ j → sqDist p (C.center i) < sqDist p (C.center k) := by
  classical
  obtain ⟨p, hpint, hip, hjp⟩ :=
    DiskCovering.N14.Lower.Geometry.TriangleVoronoiBarrier.adjacent_has_interior_witness C hij
  by_cases hexact : ∀ k, VoronoiCell C.center k p → k = i ∨ k = j
  · refine ⟨p, hpint, hip, hjp, ?_⟩
    intro k hki hkj
    exact voronoi_strictly_farther_of_not_owner hip (fun hk =>
      (hexact k hk).elim hki hkj)
  push Not at hexact
  obtain ⟨k, hkp, hki, hkj⟩ := hexact
  have hall := (triple_voronoi_tie_is_trivalent_interior C.center
    C.general_position.no_three C.general_position.no_four C.general_position.no_boundary_three
    hij.1 hkj.symm hki.symm hip hjp hkp).2.2
  let area := cross (vsub (C.center j) (C.center i)) (vsub (C.center k) (C.center i))
  have harea : area ≠ 0 := C.general_position.no_three i j k hij.1 hkj.symm hki.symm
  let direction := vsmul (-area) (pairNormal (C.center i) (C.center j))
  let path : ℝ → Point := fun t => vadd p (vsmul t direction)
  let domain : Set Point := {q | sqNorm q < 1 ∧ ∀ l : Fin C.m,
    l = i ∨ l = j ∨ l = k ∨ sqDist q (C.center i) < sqDist q (C.center l)}
  have hdomain : IsOpen domain := by
    have hnorm : IsOpen {q : Point | sqNorm q < 1} :=
      isOpen_lt (by fun_prop [sqNorm]) continuous_const
    have hother (l : Fin C.m) : IsOpen {q : Point |
        l = i ∨ l = j ∨ l = k ∨ sqDist q (C.center i) < sqDist q (C.center l)} := by
      by_cases hli : l = i
      · simpa only [hli, true_or, Set.ofPred_true] using isOpen_univ
      by_cases hlj : l = j
      · simp only [hlj, or_true, true_or, Set.ofPred_true]
        exact isOpen_univ
      by_cases hlk : l = k
      · simp only [hlk, or_true, true_or, Set.ofPred_true]
        exact isOpen_univ
      simpa only [hli, hlj, hlk, false_or] using
        (isOpen_lt (by fun_prop [sqDist] : Continuous (fun q => sqDist q (C.center i)))
          (by fun_prop [sqDist] : Continuous (fun q => sqDist q (C.center l))))
    have hrepr : domain = {q : Point | sqNorm q < 1} ∩
        ⋂ l : Fin C.m, {q : Point |
          l = i ∨ l = j ∨ l = k ∨ sqDist q (C.center i) < sqDist q (C.center l)} := by
      ext q
      simp only [domain, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
    rw [hrepr]
    exact hnorm.inter (isOpen_iInter_of_finite hother)
  have hpdomain : p ∈ domain := by
    refine ⟨hpint, ?_⟩
    intro l
    by_cases hli : l = i
    · exact Or.inl hli
    by_cases hlj : l = j
    · exact Or.inr (Or.inl hlj)
    by_cases hlk : l = k
    · exact Or.inr (Or.inr (Or.inl hlk))
    refine Or.inr (Or.inr (Or.inr ?_))
    exact voronoi_strictly_farther_of_not_owner hip (fun hl =>
      (hall l hl).elim hli (fun h => h.elim hlj hlk))
  have hpath : Continuous path := by
    dsimp only [path]
    fun_prop [vadd, vsmul]
  have hpre : IsOpen (path ⁻¹' domain) := hdomain.preimage hpath
  have hzero : (0 : ℝ) ∈ path ⁻¹' domain := by
    simpa [path, vadd, vsmul] using hpdomain
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hpre 0 hzero
  let t : ℝ := ε / 2
  have ht : 0 < t := by dsimp [t]; linarith
  have htball : t ∈ Metric.ball (0 : ℝ) ε := by
    change dist t 0 < ε
    dsimp [t]
    rw [Real.dist_eq, abs_of_nonneg (by positivity)]
    linarith
  have htdomain : path t ∈ domain := hball htball
  have heqp : sqDist p (C.center i) = sqDist p (C.center j) :=
    le_antisymm (hip.2 j) (hjp.2 i)
  have heqk : sqDist p (C.center i) = sqDist p (C.center k) :=
    le_antisymm (hip.2 k) (hkp.2 i)
  have hpair : sqDist (path t) (C.center i) = sqDist (path t) (C.center j) := by
    have he : sqDist (path t) (C.center i) - sqDist (path t) (C.center j) =
        sqDist p (C.center i) - sqDist p (C.center j) := by
      dsimp [path, direction, area, pairNormal, vadd, vsmul, vsub, cross, sqDist]
      ring
    rw [heqp, sub_self] at he
    exact sub_eq_zero.mp he
  have hthird : sqDist (path t) (C.center i) < sqDist (path t) (C.center k) := by
    have he : sqDist (path t) (C.center k) - sqDist (path t) (C.center i) =
        sqDist p (C.center k) - sqDist p (C.center i) + 2 * t * area ^ 2 := by
      dsimp [path, direction, area, pairNormal, vadd, vsmul, vsub, cross, sqDist]
      ring
    have hpos : 0 < 2 * t * area ^ 2 := mul_pos (by linarith) (sq_pos_of_ne_zero harea)
    rw [← heqk, sub_self, zero_add] at he
    linarith
  have hstrict (l : Fin C.m) (hli : l ≠ i) (hlj : l ≠ j) :
      sqDist (path t) (C.center i) < sqDist (path t) (C.center l) := by
    rcases htdomain.2 l with hl | hl | hl | hl
    · exact (hli hl).elim
    · exact (hlj hl).elim
    · simpa only [hl] using hthird
    · exact hl
  have hiq : VoronoiCell C.center i (path t) := by
    refine ⟨(unitDisk_iff _).2 htdomain.1.le, ?_⟩
    intro l
    by_cases hli : l = i
    · simp [hli]
    by_cases hlj : l = j
    · simpa only [hlj] using hpair.le
    exact (hstrict l hli hlj).le
  exact ⟨path t, htdomain.1, hiq, voronoi_owner_of_equal_distance hiq hpair, hstrict⟩

theorem strict_pair_support {budget : ℕ} {ρ : ℝ} (C : PreparedCover budget ρ)
    {i j : Fin C.m} (hij : VoronoiAdjacent C.center i j) :
    ∃ H : StrictSupport C.center {i, j}, sqNorm H.point < 1 := by
  classical
  obtain ⟨p, hp, hi, hj, hs⟩ := strict_pair_witness C hij
  let level := sqDist p (C.center i)
  have eqi : supportValue p level (C.center i) = sqNorm (C.center i) := by
    have he := norm_sub_supportValue p (C.center i) level
    dsimp only [level] at he
    linarith
  have eqj : supportValue p level (C.center j) = sqNorm (C.center j) := by
    have he := norm_sub_supportValue p (C.center j) level
    have hd := le_antisymm (hi.2 j) (hj.2 i)
    dsimp only [level] at he
    linarith
  refine ⟨{
    point := p
    level := level
    lower := ?_
    equality := ?_ }, hp⟩
  · intro k
    have he := norm_sub_supportValue p (C.center k) level
    have hk := hi.2 k
    dsimp only [level] at he
    linarith
  · intro k
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro heq
      by_contra hn
      push Not at hn
      have hlt := hs k hn.1 hn.2
      have he := norm_sub_supportValue p (C.center k) level
      dsimp only [level] at he
      linarith
    · rintro (rfl | rfl)
      · exact eqi
      · exact eqj

/-- A non-boundary actual pair has two distinct actual faces. The endpoints
are the extrema of the very same compact shared-cell segment; strict pair
support proves that this segment is nontrivial. -/
theorem two_faces_of_no_boundary_pair {budget : ℕ} {ρ : ℝ}
    (C : PreparedCover budget ρ) {i j : Fin C.m}
    (hij : VoronoiAdjacent C.center i j)
    (hboundary : ∀ p, sqNorm p = 1 →
      ¬ (VoronoiCell C.center i p ∧ VoronoiCell C.center j p)) :
    ∃ f g : C.Face, f ≠ g ∧ i ∈ f.val ∧ j ∈ f.val ∧ i ∈ g.val ∧ j ∈ g.val := by
  classical
  obtain ⟨w, hw, hwi, hwj, hstrict⟩ := strict_pair_witness C hij
  have howners : ∀ k, VoronoiCell C.center k w → k = i ∨ k = j := by
    intro k hk
    by_cases hki : k = i
    · exact Or.inl hki
    by_cases hkj : k = j
    · exact Or.inr hkj
    exact ((not_lt_of_ge (hk.2 i)) (hstrict k hki hkj)).elim
  obtain ⟨q, _, hwq, hqi, hqj⟩ := shared_pair_two_owner_interior_point_extends_with_projection
    C.center C.centers_injective hij.1 hw hwi hwj howners
  obtain ⟨pmin, pmax, hmini, hminj, hmaxi, hmaxj, hext⟩ :=
    shared_pair_cell_projection_extrema C.center hij.2
  have hmin := fun p hpi hpj => (hext p hpi hpj).1
  have hmax := fun p hpi hpj => (hext p hpi hpj).2
  have hne : pmin ≠ pmax := by
    intro he
    have hmw := hmin w hwi hwj
    have hqm := hmax q hqi hqj
    rw [he] at hmw
    linarith
  have hminEnd := shared_pair_min_projection_has_boundary_or_third_owner
    C.center C.centers_injective hij.1 hmini hminj hmin
  have hmaxEnd := shared_pair_max_projection_has_boundary_or_third_owner
    C.center C.centers_injective hij.1 hmaxi hmaxj hmax
  have hminThird : ∃ k, k ≠ i ∧ k ≠ j ∧ VoronoiCell C.center k pmin := by
    rcases hminEnd with hb | ht
    · exact (hboundary pmin hb ⟨hmini, hminj⟩).elim
    · exact ht
  have hmaxThird : ∃ k, k ≠ i ∧ k ≠ j ∧ VoronoiCell C.center k pmax := by
    rcases hmaxEnd with hb | ht
    · exact (hboundary pmax hb ⟨hmaxi, hmaxj⟩).elim
    · exact ht
  obtain ⟨k, hki, hkj, hk⟩ := hminThird
  obtain ⟨l, hli, hlj, hl⟩ := hmaxThird
  obtain ⟨f, hf, hfw⟩ := triple_voronoi_tie_mem_faces C.center C.general_position.no_three
    hij.1 hkj.symm hki.symm hmini hminj hk
  obtain ⟨g, hg, hgw⟩ := triple_voronoi_tie_mem_faces C.center C.general_position.no_three
    hij.1 hlj.symm hli.symm hmaxi hmaxj hl
  refine ⟨f, g, ?_, ?_, ?_, ?_, ?_⟩
  · intro hfg
    apply hne
    calc
      pmin = f.witness := hfw.symm
      _ = g.witness := by rw [hfg]
      _ = pmax := hgw
  all_goals simp [hf, hg]

theorem no_boundary_pair_of_inner {budget : ℕ} {ρ : ℝ}
    (C : PreparedCover budget ρ) {i j : Fin C.m} (hi : i ∉ C.boundaryOwners) :
    ∀ p, sqNorm p = 1 → ¬ (VoronoiCell C.center i p ∧ VoronoiCell C.center j p) := by
  classical
  intro p hp hcells
  apply hi
  simp only [DiskCovering.Geometry.Basic.PreparedCover.boundaryOwners, unitBoundaryCells,
    Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨p, hp, hcells.1⟩

/-- Every edge of a face with an inner endpoint has its other real face.
Only the pair's own segment and the finite three-owner extraction are used. -/
theorem other_face_of_inner {budget : ℕ} {ρ : ℝ}
    (C : PreparedCover budget ρ) (f : C.Face) {i j : Fin C.m}
    (hij : i ≠ j) (hif : i ∈ f.val) (hjf : j ∈ f.val)
    (hi : i ∉ C.boundaryOwners) :
    ∃ g : C.Face, g ≠ f ∧ i ∈ g.val ∧ j ∈ g.val := by
  have hedge : VoronoiAdjacent C.center i j :=
    ⟨hij, C.faceWitness f, C.faceWitness_nearest f hif, C.faceWitness_nearest f hjf⟩
  obtain ⟨a, b, hab, hia, hja, hib, hjb⟩ := two_faces_of_no_boundary_pair C hedge
    (no_boundary_pair_of_inner C hi)
  by_cases haf : a = f
  · exact ⟨b, by intro hbf; exact hab (haf.trans hbf.symm), hib, hjb⟩
  · exact ⟨a, haf, hia, hja⟩

end
end DiskCovering.N14.Lower.Geometry.ActualPairSupport
