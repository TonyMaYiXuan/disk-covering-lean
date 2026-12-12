module

public import DiskCovering.Geometry.Circle.EmptyEdgeTriangle
public import DiskCovering.Geometry.Rod.TriangleWitnessContainment
public import DiskCovering.Geometry.Radial.RadialNormalization

@[expose] public section

/-!
Actual three-cycles of the irredundant Voronoi dual are actual triple-owner
faces.  The proof uses true pair-owner witnesses throughout.

Instead of assuming a topological realization of a graph separator, the
distance-difference inverse places an enclosed site's entire cell in the
triangle of the three edge witnesses.  Its boundary lies in the three
outer disks; their common point then contradicts a genuine private point.
The remaining empty-circle argument identifies the actual common vertex.
-/

namespace DiskCovering.Geometry.UnitDiskVoronoi.VoronoiNoSeparatingTriangle
open DiskCovering.Geometry.Rod (orient orient_cyclic)
open DiskCovering.Geometry.Basic (InTriangle cross disk_contains_barycentric sqDist_pos sqNorm_nonneg vsub)
open Rod.TriangleWitnessContainment
noncomputable section

/-- An actual irredundant Voronoi three-cycle cannot strictly enclose any
other physical center.  No embedding, separation, or cell-union premise is
used: the witness triangle and all its coverage are constructed here. -/
theorem no_strictly_enclosed_site {n : ℕ} {centers : Fin n → Point} {r : ℝ}
    (hc : covers n centers r) (hprivate : PrivateWitnesses centers r)
    {a b c v : Fin n}
    (hab : VoronoiAdjacent centers a b) (hbc : VoronoiAdjacent centers b c)
    (hca : VoronoiAdjacent centers c a)
    (habv : 0 < cross (vsub (centers a) (centers v)) (vsub (centers b) (centers v)))
    (hbcv : 0 < cross (vsub (centers b) (centers v)) (vsub (centers c) (centers v)))
    (hcav : 0 < cross (vsub (centers c) (centers v)) (vsub (centers a) (centers v))) :
    False := by
  obtain ⟨u, hua, hub, huc⟩ := Circle.EmptyEdgeTriangle.common_point_of_voronoi_triangle
    hc.1 hc hab hbc hca habv hbcv hcav
  obtain ⟨_, qAB, hABa, hABb⟩ := hab
  obtain ⟨_, qBC, hBCb, hBCc⟩ := hbc
  obtain ⟨_, qCA, hCAc, hCAa⟩ := hca
  have heAB : sqDist qAB (centers a) = sqDist qAB (centers b) :=
    le_antisymm (hABa.2 b) (hABb.2 a)
  have heBC : sqDist qBC (centers b) = sqDist qBC (centers c) :=
    le_antisymm (hBCb.2 c) (hBCc.2 b)
  have heCA : sqDist qCA (centers c) = sqDist qCA (centers a) :=
    le_antisymm (hCAc.2 a) (hCAa.2 c)
  obtain ⟨lam, hlam, hsum, hvx, hvy⟩ :=
    positive_barycentric_of_cross habv hbcv hcav
  let A : Fin 3 → Point := ![centers a, centers b, centers c]
  let Q : Fin 3 → Point := ![qBC,qCA,qAB]
  let s : Fin 3 → ℝ :=
    ![sqDist qBC (centers v)-sqDist qBC (centers b),
      sqDist qCA (centers v)-sqDist qCA (centers c),
      sqDist qAB (centers v)-sqDist qAB (centers a)]
  have hs : ∀ i, 0 ≤ s i := by
    intro i
    fin_cases i
    · exact sub_nonneg.mpr (hBCb.2 v)
    · exact sub_nonneg.mpr (hCAc.2 v)
    · exact sub_nonneg.mpr (hABa.2 v)
  have hQ : ∀ i j : Fin 3, j ≠ i → gap (centers v) (A j) (Q i) = -s i := by
    intro i j hji
    fin_cases i <;> fin_cases j
    all_goals try {exact (hji rfl).elim}
    all_goals dsimp [A, Q, s, gap]
    all_goals linarith only [heAB, heBC, heCA]
  have hcross : 0 < cross (vsub (A 0) (centers v)) (vsub (A 1) (centers v)) := habv
  have hva : v ≠ a := by
    intro he
    subst v
    simp [cross, vsub] at habv
  have hvb : v ≠ b := by
    intro he
    subst v
    simp [cross, vsub] at habv
  have hvc : v ≠ c := by
    intro he
    subst v
    simp [cross, vsub] at hbcv
  let E : ℝ := ∑ i, lam i*sqDist (centers v) (A i)
  have hE : 0 < E := by
    have h0 := mul_pos (hlam 0) (sqDist_pos ((private_centers_injective hprivate).ne hva))
    have h1 : 0 ≤ lam 1 * sqDist (centers v) (centers b) :=
      mul_nonneg (hlam 1).le (sqNorm_nonneg (vsub (centers v) (centers b)))
    have h2 : 0 ≤ lam 2 * sqDist (centers v) (centers c) :=
      mul_nonneg (hlam 2).le (sqNorm_nonneg (vsub (centers v) (centers c)))
    dsimp [E, A]
    simp [Fin.sum_univ_succ]
    linarith only [h0, h1, h2]
  have hconstant (p : Point) : (∑ i, lam i*gap (centers v) (A i) p) = E :=
    weighted_gap_constant (centers v) A lam hsum hvx hvy p
  have harea : 0 < orient qBC qCA qAB :=
    witness_orientation_positive (centers v) A Q lam s E hlam hsum hE
      hcross hs hQ hconstant
  obtain ⟨x, hxunit, hxv, hxother⟩ := hprivate v
  have hxcell : VoronoiCell centers v x := private_point_cell hxunit hxv hxother
  have hxgap : ∀ i, 0 ≤ gap (centers v) (A i) x := by
    intro i
    fin_cases i
    · exact sub_nonneg.mpr (hxcell.2 a)
    · exact sub_nonneg.mpr (hxcell.2 b)
    · exact sub_nonneg.mpr (hxcell.2 c)
  have hxtri : InTriangle qBC qCA qAB x :=
    nearest_mem_witness_triangle (centers v) A Q lam s hlam hsum hvx hvy
      hcross.ne' hs hQ hxgap
  have hxcover := witness_triangle_covered harea hua hub huc
    (cell_distance_le hc hBCb) (cell_distance_le hc hBCc)
    (cell_distance_le hc hCAc) (cell_distance_le hc hCAa)
    (cell_distance_le hc hABa) (cell_distance_le hc hABb) hxtri
  rcases hxcover with hxa | hxb | hxc
  · exact not_le_of_gt (hxother a (Ne.symm hva)) hxa
  · exact not_le_of_gt (hxother b (Ne.symm hvb)) hxb
  · exact not_le_of_gt (hxother c (Ne.symm hvc)) hxc

/-- Three actual pair-owner witnesses supply an equidistant point inside
the target disk.  If a witness already has the third owner it suffices;
otherwise reciprocal positive gaps give its explicit convex combination. -/
theorem triangle_has_equidistant_unit_point {n : ℕ} {centers : Fin n → Point}
    {a b c : Fin n}
    (hab : VoronoiAdjacent centers a b) (hbc : VoronoiAdjacent centers b c)
    (hca : VoronoiAdjacent centers c a) :
    ∃ o : Point, inUnitDisk o ∧ sqDist o (centers a) = sqDist o (centers b) ∧
      sqDist o (centers a) = sqDist o (centers c) := by
  obtain ⟨_, qAB, hABa, hABb⟩ := hab
  obtain ⟨_, qBC, hBCb, hBCc⟩ := hbc
  obtain ⟨_, qCA, hCAc, hCAa⟩ := hca
  have heAB : sqDist qAB (centers a) = sqDist qAB (centers b) :=
    le_antisymm (hABa.2 b) (hABb.2 a)
  have heBC : sqDist qBC (centers b) = sqDist qBC (centers c) :=
    le_antisymm (hBCb.2 c) (hBCc.2 b)
  have heCA : sqDist qCA (centers c) = sqDist qCA (centers a) :=
    le_antisymm (hCAc.2 a) (hCAa.2 c)
  let s0 := sqDist qBC (centers a)-sqDist qBC (centers b)
  let s1 := sqDist qCA (centers b)-sqDist qCA (centers c)
  let s2 := sqDist qAB (centers c)-sqDist qAB (centers a)
  have hs0 : 0 ≤ s0 := sub_nonneg.mpr (hBCb.2 a)
  have hs1 : 0 ≤ s1 := sub_nonneg.mpr (hCAc.2 b)
  have hs2 : 0 ≤ s2 := sub_nonneg.mpr (hABa.2 c)
  by_cases hz0 : s0 = 0
  · have he : sqDist qBC (centers a) = sqDist qBC (centers b) := sub_eq_zero.mp hz0
    exact ⟨qBC, hBCb.1, he, he.trans heBC⟩
  by_cases hz1 : s1 = 0
  · have he : sqDist qCA (centers b) = sqDist qCA (centers c) := sub_eq_zero.mp hz1
    exact ⟨qCA, hCAc.1, heCA.symm.trans he.symm, heCA.symm⟩
  by_cases hz2 : s2 = 0
  · have he : sqDist qAB (centers c) = sqDist qAB (centers a) := sub_eq_zero.mp hz2
    exact ⟨qAB, hABa.1, heAB, he.symm⟩
  have hp0 : 0 < s0 := lt_of_le_of_ne hs0 (Ne.symm hz0)
  have hp1 : 0 < s1 := lt_of_le_of_ne hs1 (Ne.symm hz1)
  have hp2 : 0 < s2 := lt_of_le_of_ne hs2 (Ne.symm hz2)
  let N : ℝ := 1/s0+1/s1+1/s2
  have hN : 0 < N := by dsimp [N]; positivity
  let w : Fin 3 → ℝ := ![(1/s0)/N,(1/s1)/N,(1/s2)/N]
  let Q : Fin 3 → Point := ![qBC,qCA,qAB]
  let o : Point := baryPoint w Q
  have hw : ∀ i, 0 ≤ w i := by
    intro i
    fin_cases i <;> dsimp [w] <;> positivity
  have hwsum : (∑ i, w i) = 1 := by
    have hh : (1/s0)/N+(1/s1)/N+(1/s2)/N = 1 := by
      rw [← add_div, ← add_div]
      exact div_self hN.ne'
    simpa [w, Fin.sum_univ_succ, add_assoc] using hh
  have ht0 : w 0*s0 = 1/N := by
    dsimp [w]
    field_simp [hz0, hN.ne']
  have ht1 : w 1*s1 = 1/N := by
    dsimp [w]
    field_simp [hz1, hN.ne']
  have ht2 : w 2*s2 = 1/N := by
    dsimp [w]
    field_simp [hz2, hN.ne']
  have hvalsAB (i : Fin 3) : gap (centers b) (centers a) (Q i) = (![s0,-s1,0] i) := by
    fin_cases i <;> dsimp [Q, gap, s0, s1]
    all_goals linarith only [heAB, heCA]
  have hvalsAC (i : Fin 3) : gap (centers c) (centers a) (Q i) = (![s0,0,-s2] i) := by
    fin_cases i <;> dsimp [Q, gap, s0, s2]
    all_goals linarith only [heBC, heCA]
  have hoAB : sqDist o (centers a) = sqDist o (centers b) := by
    apply sub_eq_zero.mp
    change gap (centers b) (centers a) o = 0
    rw [show gap (centers b) (centers a) o =
        ∑ i, w i*gap (centers b) (centers a) (Q i) from
      gap_baryPoint (centers b) (centers a) w Q hwsum]
    simp_rw [hvalsAB]
    simp [Fin.sum_univ_succ]
    nlinarith only [ht0, ht1]
  have hoAC : sqDist o (centers a) = sqDist o (centers c) := by
    apply sub_eq_zero.mp
    change gap (centers c) (centers a) o = 0
    rw [show gap (centers c) (centers a) o =
        ∑ i, w i*gap (centers c) (centers a) (Q i) from
      gap_baryPoint (centers c) (centers a) w Q hwsum]
    simp_rw [hvalsAC]
    simp [Fin.sum_univ_succ]
    nlinarith only [ht0, ht2]
  have hunit : inUnitDisk o := by
    have hh : sqDist o (0,0) ≤ (1 : ℝ)^2 := by
      apply disk_contains_barycentric w Q o (0,0) 1 hw hwsum rfl rfl
      intro i
      fin_cases i
      · simpa [Q, inUnitDisk] using hBCb.1
      · simpa [Q, inUnitDisk] using hCAc.1
      · simpa [Q, inUnitDisk] using hABa.1
    simpa [inUnitDisk] using hh
  exact ⟨o, hunit, hoAB, hoAC⟩

/-- Along the perpendicular bisector of a,b, changes of the two power
differences have the ratio of the actual oriented side determinants. -/
theorem bisector_gap_relation {a b c d q o : Point}
    (hqab : sqDist q a = sqDist q b) (hoab : sqDist o a = sqDist o b) :
    orient a b c*((sqDist q d-sqDist q a)-(sqDist o d-sqDist o a)) =
      orient a b d*((sqDist q c-sqDist q a)-(sqDist o c-sqDist o a)) := by
  have hz : (sqDist q b-sqDist q a)-(sqDist o b-sqDist o a) = 0 := by
    rw [hqab, hoab]
    ring
  calc
    _ = orient a b d*((sqDist q c-sqDist q a)-(sqDist o c-sqDist o a))-
        cross (vsub c a) (vsub d a)*
          ((sqDist q b-sqDist q a)-(sqDist o b-sqDist o a)) := by
      dsimp [orient, cross, vsub, sqDist]
      ring
    _ = _ := by rw [hz]; ring

/-- Any point inside the a,b,c circumcircle lies on the c side of an
actual empty ab edge.  This is a continuous geometric conclusion, not an
assumed planar property of a supplied graph. -/
theorem inner_circle_point_on_inner_side {a b c d q o : Point}
    (harea : 0 < orient a b c)
    (hqab : sqDist q a = sqDist q b)
    (hqc : sqDist q a ≤ sqDist q c) (hqd : sqDist q a ≤ sqDist q d)
    (hoab : sqDist o a = sqDist o b) (hoac : sqDist o a = sqDist o c)
    (hinner : sqDist o d < sqDist o a) : 0 < orient a b d := by
  have hrel := bisector_gap_relation (c := c) (d := d) hqab hoab
  have hoc : sqDist o c-sqDist o a = 0 := sub_eq_zero.mpr hoac.symm
  rw [hoc, sub_zero] at hrel
  have hleft : 0 < orient a b c*
      ((sqDist q d-sqDist q a)-(sqDist o d-sqDist o a)) := by
    apply mul_pos harea
    linarith only [hqd, hinner]
  by_contra hnot
  have hright := mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hnot)
    (sub_nonneg.mpr hqc)
  rw [← hrel] at hright
  exact not_le_of_gt hleft hright

/-- If another actual center is inside the true circumcircle of a
three-cycle, it is strictly inside all three physical sides. -/
theorem closer_center_strictly_enclosed {n : ℕ} {centers : Fin n → Point}
    {a b c v : Fin n} {o : Point}
    (hab : VoronoiAdjacent centers a b) (hbc : VoronoiAdjacent centers b c)
    (hca : VoronoiAdjacent centers c a)
    (harea : 0 < orient (centers a) (centers b) (centers c))
    (hoab : sqDist o (centers a) = sqDist o (centers b))
    (hoac : sqDist o (centers a) = sqDist o (centers c))
    (hinner : sqDist o (centers v) < sqDist o (centers a)) :
    0 < cross (vsub (centers a) (centers v)) (vsub (centers b) (centers v)) ∧
    0 < cross (vsub (centers b) (centers v)) (vsub (centers c) (centers v)) ∧
    0 < cross (vsub (centers c) (centers v)) (vsub (centers a) (centers v)) := by
  obtain ⟨_, qAB, hABa, hABb⟩ := hab
  obtain ⟨_, qBC, hBCb, hBCc⟩ := hbc
  obtain ⟨_, qCA, hCAc, hCAa⟩ := hca
  have habv := inner_circle_point_on_inner_side harea
    (le_antisymm (hABa.2 b) (hABb.2 a)) (hABa.2 c) (hABa.2 v) hoab hoac hinner
  have hareaB : 0 < orient (centers b) (centers c) (centers a) := by
    rw [← orient_cyclic]
    exact harea
  have hareaC : 0 < orient (centers c) (centers a) (centers b) := by
    rw [orient_cyclic]
    exact harea
  have hbcv := inner_circle_point_on_inner_side hareaB
    (le_antisymm (hBCb.2 c) (hBCc.2 b)) (hBCb.2 a) (hBCb.2 v)
    (hoab.symm.trans hoac) hoab.symm (hinner.trans_eq hoab)
  have hcav := inner_circle_point_on_inner_side hareaC
    (le_antisymm (hCAc.2 a) (hCAa.2 c)) (hCAc.2 b) (hCAc.2 v)
    hoac.symm (hoac.symm.trans hoab) (hinner.trans_eq hoac)
  have hcyc (p q : Point) : orient p q (centers v) =
      cross (vsub p (centers v)) (vsub q (centers v)) := by
    dsimp [orient, cross, vsub]
    ring
  exact ⟨by simpa only [hcyc] using habv,
    by simpa only [hcyc] using hbcv, by simpa only [hcyc] using hcav⟩

/-- A positively oriented actual Voronoi three-cycle has a real common
cell point in an irredundant equal-disk cover. -/
theorem triangle_common_cell_positive {n : ℕ} {centers : Fin n → Point} {r : ℝ}
    (hc : covers n centers r) (hprivate : PrivateWitnesses centers r)
    {a b c : Fin n}
    (hab : VoronoiAdjacent centers a b) (hbc : VoronoiAdjacent centers b c)
    (hca : VoronoiAdjacent centers c a)
    (harea : 0 < orient (centers a) (centers b) (centers c)) :
    ∃ o : Point, VoronoiCell centers a o ∧ VoronoiCell centers b o ∧
      VoronoiCell centers c o := by
  obtain ⟨o, hunit, hoab, hoac⟩ := triangle_has_equidistant_unit_point hab hbc hca
  have hnear : ∀ v, sqDist o (centers a) ≤ sqDist o (centers v) := by
    intro v
    by_contra! hinner
    obtain ⟨hav, hbv, hcv⟩ := closer_center_strictly_enclosed hab hbc hca harea hoab hoac hinner
    exact no_strictly_enclosed_site hc hprivate hab hbc hca hav hbv hcv
  exact ⟨o, ⟨hunit, hnear⟩, ⟨hunit, fun v => hoab.symm.trans_le (hnear v)⟩,
    ⟨hunit, fun v => hoac.symm.trans_le (hnear v)⟩⟩

private theorem adjacent_symm {n : ℕ} {centers : Fin n → Point} {a b : Fin n}
    (h : VoronoiAdjacent centers a b) : VoronoiAdjacent centers b a := by
  obtain ⟨hab, p, ha, hb⟩ := h
  exact ⟨Ne.symm hab, p, hb, ha⟩

/-- Orientation-free form.  Noncollinearity is the only general-position
condition required for the geometric common-cell conclusion. -/
theorem triangle_common_cell {n : ℕ} {centers : Fin n → Point} {r : ℝ}
    (hc : covers n centers r) (hprivate : PrivateWitnesses centers r)
    {a b c : Fin n}
    (hab : VoronoiAdjacent centers a b) (hbc : VoronoiAdjacent centers b c)
    (hca : VoronoiAdjacent centers c a)
    (harea : orient (centers a) (centers b) (centers c) ≠ 0) :
    ∃ o : Point, VoronoiCell centers a o ∧ VoronoiCell centers b o ∧
      VoronoiCell centers c o := by
  by_cases hpos : 0 < orient (centers a) (centers b) (centers c)
  · exact triangle_common_cell_positive hc hprivate hab hbc hca hpos
  · have hneg : orient (centers a) (centers b) (centers c) < 0 :=
      lt_of_le_of_ne (le_of_not_gt hpos) harea
    have hswap : 0 < orient (centers a) (centers c) (centers b) := by
      have he : orient (centers a) (centers c) (centers b) =
          -orient (centers a) (centers b) (centers c) := by
        dsimp [orient, cross, vsub]
        ring
      rw [he]
      linarith
    obtain ⟨o, ha, hc', hb⟩ := triangle_common_cell_positive hc hprivate
      (adjacent_symm hca) (adjacent_symm hbc) (adjacent_symm hab) hswap
    exact ⟨o, ha, hb, hc'⟩

/-- Every three-cycle in the actual normalized irredundant Voronoi dual
is an actual extracted face.  This is the no-separating-triangle conclusion,
with no unproved embedding, cut, frontier, or common-point premise. -/
theorem normalized_three_cycle_is_face {n : ℕ} {centers : Fin n → Point} {r : ℝ}
    (h : Radial.RadialNormalization.NormalizedCover centers r)
    (hprivate : PrivateWitnesses centers r) {a b c : Fin n}
    (hab : VoronoiAdjacent centers a b) (hbc : VoronoiAdjacent centers b c)
    (hca : VoronoiAdjacent centers c a) :
    ∃ f : VoronoiFace centers, f.val = {a,b,c} := by
  have hac : a ≠ c := Ne.symm hca.1
  have harea : orient (centers a) (centers b) (centers c) ≠ 0 :=
    h.no_three_collinear a b c hab.1 hbc.1 hac
  obtain ⟨o, ha, hb, hc⟩ := triangle_common_cell h.covering hprivate hab hbc hca harea
  obtain ⟨f, hf, _⟩ := triple_voronoi_tie_mem_faces centers h.no_three_collinear
    hab.1 hbc.1 hac ha hb hc
  exact ⟨f, hf⟩

theorem normalized_three_cycle_mem_faces {n : ℕ} {centers : Fin n → Point} {r : ℝ}
    (h : Radial.RadialNormalization.NormalizedCover centers r)
    (hprivate : PrivateWitnesses centers r) {a b c : Fin n}
    (hab : VoronoiAdjacent centers a b) (hbc : VoronoiAdjacent centers b c)
    (hca : VoronoiAdjacent centers c a) :
    ({a,b,c} : Finset (Fin n)) ∈ voronoiFaces centers := by
  obtain ⟨f, hf⟩ := normalized_three_cycle_is_face h hprivate hab hbc hca
  rw [← hf]
  exact f.prop

end
end DiskCovering.Geometry.UnitDiskVoronoi.VoronoiNoSeparatingTriangle
