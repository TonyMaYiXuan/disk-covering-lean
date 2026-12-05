module

public import DiskCovering.N27.Lower.Classification.ShortPathBounds

@[expose] public section

/-!
The actual short-path owner-span table of global §F. Both orientations of
the unit-circle chord are retained through the two complementary phase
bounds. No combinatorial short arc is identified with a geometric short
arc. In particular, the B=14 actual owner graph has no internal chord.
-/

namespace DiskCovering.N27.Classification.ActualCompetitor

open UnitDiskVoronoi VoronoiInteriorLink ShortPaths
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 0
variable {R : ℝ} (C : ActualCompetitor R)

/-- Actual endpoint counts rule out the complete center path, in both
possible angular directions. This is the real-geometric Farkas step. -/
theorem owner_path_impossible_of_balanced_endpoints (row : Fin 3)
    {i j : Fin C.ownerCycle.count}
    (p : (siteGraph C.centers).Walk (C.ownerCycle.owner i) (C.ownerCycle.owner j))
    (hlen : p.length ≤ pathLength row) (s t : Fin 2)
    (hab : (endpoint i s).val ≤ (endpoint j t).val)
    (hforward : (endpoint j t).val-(endpoint i s).val ≤ maxSide row)
    (hbackward : C.ownerCycle.count-((endpoint j t).val-(endpoint i s).val) ≤ maxSide row) :
    False := by
  let a := endpoint i s
  let b := endpoint j t
  let G := C.ownerPhase b-C.ownerPhase a
  have hcap0 : 0 ≤ gapCap := by norm_num [gapCap]
  have hf := C.ownerPhase_difference_bound a b hab
  have hb := C.ownerPhase_complement_bound a b hab
  have hfCount : ((b.val-a.val : ℕ) : ℝ) ≤ (maxSide row : ℝ) := by exact_mod_cast hforward
  have hbCount : ((C.ownerCycle.count-(b.val-a.val) : ℕ) : ℝ) ≤ (maxSide row : ℝ) := by
    exact_mod_cast hbackward
  have hfAngle : G ≤ (maxSide row : ℝ)*gapCap :=
    hf.trans (mul_le_mul_of_nonneg_right hfCount hcap0)
  have hbAngle : 2*Real.pi-G ≤ (maxSide row : ℝ)*gapCap :=
    hb.trans (mul_le_mul_of_nonneg_right hbCount hcap0)
  rcases scalar_gates row with ⟨hangle0,hanglepi,hsine,hbudget⟩
  have hG : angleFloor row ≤ G ∧ G ≤ 2*Real.pi-angleFloor row := by
    constructor <;> linarith
  have hA : C.ownerEndpoint i s = PolarChordDistance.polarPoint 1 (C.ownerPhase a) := by
    simp [ownerEndpoint,ownerPhase,a,boundaryPoint,PolarChordDistance.polarPoint]
  have hB : C.ownerEndpoint j t = PolarChordDistance.polarPoint 1 (C.ownerPhase b) := by
    simp [ownerEndpoint,ownerPhase,b,boundaryPoint,PolarChordDistance.polarPoint]
  let q := ((pathLength row : ℝ)+1)*upperRadius
  have hfar : 4*q^2 < sqDist (C.ownerEndpoint i s) (C.ownerEndpoint j t) := by
    apply PolarChordDistance.sqDist_gt_of_radial_sum
      (R := 1) (S := 1) (H := 1) (eta := G) (angleMin := angleFloor row)
      hA hB rfl (by
        exact mul_nonneg (by positivity) upperRadius_pos.le) (by norm_num) (by norm_num)
      hangle0 hanglepi hG
    dsimp [q]
    nlinarith only [hsine]
  have hnear := C.ownerEndpoint_path_bound p hlen s t
  have hnear' : length (vsub (C.ownerEndpoint i s) (C.ownerEndpoint j t)) ≤ 2*q := by
    dsimp [q]
    nlinarith only [hnear]
  have hsquare := mul_self_le_mul_self
    (length_nonneg (vsub (C.ownerEndpoint i s) (C.ownerEndpoint j t))) hnear'
  have hlength : length (vsub (C.ownerEndpoint i s) (C.ownerEndpoint j t))^2 =
      sqDist (C.ownerEndpoint i s) (C.ownerEndpoint j t) := by
    exact length_sq _
  nlinarith only [hsquare,hlength,hfar]

private theorem owner_path_span_ordered (row : Fin 3)
    (hside : C.ownerCycle.count ≤ 2*maxSide row)
    {i j : Fin C.ownerCycle.count} (hij : i.val ≤ j.val)
    (p : (siteGraph C.centers).Walk (C.ownerCycle.owner i) (C.ownerCycle.owner j))
    (hlen : p.length ≤ pathLength row) :
    cyclicSpan i j ≤ C.ownerCycle.count-maxSide row-2 := by
  by_cases he : i = j
  · subst j
    simp
  have hij' : i.val < j.val := by
    have hv : i.val ≠ j.val := fun h => he (Fin.ext h)
    omega
  have hlow : 14 ≤ C.ownerCycle.count := by rw [C.ownerCycle_count]; exact C.owners_range.1
  have hM : maxSide row+2 ≤ C.ownerCycle.count := by
    fin_cases row <;> norm_num [maxSide] <;> omega
  by_contra hbad
  obtain ⟨s,t,hab,hforward,hbackward⟩ := balanced_endpoints hM hside i j hij'
    (Nat.lt_of_not_ge hbad)
  exact C.owner_path_impossible_of_balanced_endpoints row p hlen s t hab hforward hbackward

/-- General form of the actual span obstruction. The cardinal premise is
precisely the case where both chosen endpoint sides can have at most M
responsibility angles. -/
theorem owner_path_span (row : Fin 3) (hside : C.ownerCycle.count ≤ 2*maxSide row)
    {i j : Fin C.ownerCycle.count}
    (p : (siteGraph C.centers).Walk (C.ownerCycle.owner i) (C.ownerCycle.owner j))
    (hlen : p.length ≤ pathLength row) :
    cyclicSpan i j ≤ C.ownerCycle.count-maxSide row-2 := by
  by_cases hij : i.val ≤ j.val
  · exact C.owner_path_span_ordered row hside hij p hlen
  · rw [cyclicSpan_comm]
    apply C.owner_path_span_ordered row hside (le_of_not_ge hij) p.reverse
    simpa using hlen

theorem owner_one_edge_span {i j : Fin C.ownerCycle.count}
    (p : (siteGraph C.centers).Walk (C.ownerCycle.owner i) (C.ownerCycle.owner j))
    (hlen : p.length ≤ 1) : cyclicSpan i j ≤ C.owners.card-13 := by
  have hside : C.ownerCycle.count ≤ 2*maxSide (0 : Fin 3) := by
    rw [C.ownerCycle_count]
    have h := C.owners_range.2
    norm_num [maxSide]
    omega
  have h := C.owner_path_span 0 hside p (by simpa [pathLength] using hlen)
  simpa [maxSide,C.ownerCycle_count,Nat.sub_sub] using h

theorem owner_two_edge_span {i j : Fin C.ownerCycle.count}
    (p : (siteGraph C.centers).Walk (C.ownerCycle.owner i) (C.ownerCycle.owner j))
    (hlen : p.length ≤ 2) : cyclicSpan i j ≤ C.owners.card-12 := by
  have hside : C.ownerCycle.count ≤ 2*maxSide (1 : Fin 3) := by
    rw [C.ownerCycle_count]
    have h := C.owners_range.2
    norm_num [maxSide]
    omega
  have h := C.owner_path_span 1 hside p (by simpa [pathLength] using hlen)
  simpa [maxSide,C.ownerCycle_count,Nat.sub_sub] using h

theorem owner_three_edge_span (hB : C.owners.card ≤ 16) {i j : Fin C.ownerCycle.count}
    (p : (siteGraph C.centers).Walk (C.ownerCycle.owner i) (C.ownerCycle.owner j))
    (hlen : p.length ≤ 3) : cyclicSpan i j ≤ C.owners.card-10 := by
  have hside : C.ownerCycle.count ≤ 2*maxSide (2 : Fin 3) := by
    simpa [C.ownerCycle_count,maxSide] using hB
  have h := C.owner_path_span 2 hside p (by simpa [pathLength] using hlen)
  simpa [maxSide,C.ownerCycle_count,Nat.sub_sub] using h

theorem owner_common_neighbor_span {i j : Fin C.ownerCycle.count} {v : Fin C.siteCount}
    (hi : VoronoiAdjacent C.centers (C.ownerCycle.owner i) v)
    (hj : VoronoiAdjacent C.centers v (C.ownerCycle.owner j)) :
    cyclicSpan i j ≤ C.owners.card-12 := by
  let p : (siteGraph C.centers).Walk (C.ownerCycle.owner i) (C.ownerCycle.owner j) :=
    .cons hi (.cons hj .nil)
  apply C.owner_two_edge_span p
  change 2 ≤ 2
  omega

end
end DiskCovering.N27.Classification.ActualCompetitor

