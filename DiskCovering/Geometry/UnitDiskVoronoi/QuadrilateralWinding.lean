module

public import DiskCovering.Geometry.Rod.Triangulation
public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiEdgeScreen
public import DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles

@[expose] public section

/-! Signed turns of a quadrilateral with a chosen interior diagonal.
The two oriented closed triangles suffice, including for a concave boundary. -/
namespace DiskCovering.Geometry.UnitDiskVoronoi.QuadrilateralWinding
open DiskCovering.Geometry.Rod (orient orient_cyclic orient_first orient_reverse orient_second triangle_of_halfplanes)
open DiskCovering.Geometry.Basic (InTriangle blend cross dot vsub)

open Basic.SignedAngle DiskCovering.Geometry.UnitDiskVoronoi.VoronoiEdgeScreen
noncomputable section

private theorem crossing_parameter {u v : ℝ} (h : u * v < 0) :
    v / (v - u) ∈ Set.Ioo (0 : ℝ) 1 := by
  rcases mul_neg_iff.mp h with ⟨hu, hv⟩ | ⟨hu, hv⟩
  · have hden : v - u < 0 := by linarith
    exact ⟨div_pos_of_neg_of_neg hv hden, (div_lt_iff_of_neg hden).2 (by linarith)⟩
  · have hden : 0 < v - u := by linarith
    exact ⟨div_pos hv hden, (div_lt_iff₀ hden).2 (by linarith)⟩

private theorem proper_crossing {a b c d : Point}
    (hab : orient a b c * orient a b d < 0) (hcd : orient c d a * orient c d b < 0) :
    ∃ s ∈ Set.Ioo (0 : ℝ) 1, ∃ t ∈ Set.Ioo (0 : ℝ) 1, blend s a b = blend t c d := by
  let k := orient a b d - orient a b c
  have hk : k ≠ 0 := by
    intro hz
    have he : orient a b c = orient a b d := by dsimp [k] at hz; linarith
    rw [he] at hab
    exact (not_lt_of_ge (mul_self_nonneg _)) hab
  have hden : orient c d b - orient c d a = -k := by
    dsimp [k, orient, cross, vsub]
    ring
  refine ⟨_, crossing_parameter hcd, _, crossing_parameter hab, ?_⟩
  rw [hden]
  change blend (orient c d b / -k) a b = blend (orient a b d / k) c d
  apply Prod.ext <;> dsimp only [blend] <;> field_simp [hk] <;>
    dsimp [k, orient, cross, vsub] <;> ring

/-- A positively oriented simple four-edge boundary admits a positive
triangulation along one of its diagonals. -/
theorem exists_positive_diagonal {a b c d : Point}
    (harea : 0 < orient a b c + orient a c d)
    (habc : orient a b c ≠ 0) (hacd : orient a c d ≠ 0)
    (habd : orient a b d ≠ 0) (hbcd : orient b c d ≠ 0)
    (hAC : ∀ s ∈ Set.Ioo (0 : ℝ) 1, ∀ t ∈ Set.Ioo (0 : ℝ) 1, blend s a b ≠ blend t c d)
    (hBD : ∀ s ∈ Set.Ioo (0 : ℝ) 1, ∀ t ∈ Set.Ioo (0 : ℝ) 1, blend s b c ≠ blend t d a) :
    (0 < orient a b c ∧ 0 < orient a c d) ∨ (0 < orient b c d ∧ 0 < orient b d a) := by
  by_contra hdiag
  push Not at hdiag
  obtain ⟨hleft, hright⟩ := hdiag
  have hsum : orient a b c + orient a c d = orient b c d + orient a b d := by
    dsimp [orient, cross, vsub]
    ring
  have hrot : orient b d a = orient a b d := (orient_cyclic _ _ _).symm
  rw [hrot] at hright
  have hBCD : orient b c a = orient a b c := (orient_cyclic _ _ _).symm
  have hDAB : orient d a b = orient a b d := orient_cyclic _ _ _
  have hDAC : orient d a c = orient a c d := orient_cyclic _ _ _
  have hCDA : orient c d a = orient a c d := (orient_cyclic _ _ _).symm
  have hCDB : orient c d b = orient b c d := (orient_cyclic _ _ _).symm
  rcases lt_or_gt_of_ne habc with hA | hA
  · have hB : 0 < orient a c d := by linarith
    rcases lt_or_gt_of_ne habd with hC | hC
    · have hD : 0 < orient b c d := by linarith
      obtain ⟨s, hs, t, ht, he⟩ := proper_crossing (a := b) (b := c) (c := d) (d := a)
        (by rw [hBCD]; exact mul_neg_of_pos_of_neg hD hA)
        (by rw [hDAB, hDAC]; exact mul_neg_of_neg_of_pos hC hB)
      exact hBD s hs t ht he
    · have hD : orient b c d < 0 := by
        by_contra! hn
        exact (not_lt_of_ge (hright (lt_of_le_of_ne hn hbcd.symm))) hC
      obtain ⟨s, hs, t, ht, he⟩ := proper_crossing (a := a) (b := b) (c := c) (d := d)
        (mul_neg_of_neg_of_pos hA hC)
        (by rw [hCDA, hCDB]; exact mul_neg_of_pos_of_neg hB hD)
      exact hAC s hs t ht he
  · have hB : orient a c d < 0 := lt_of_le_of_ne (hleft hA) hacd
    rcases lt_or_gt_of_ne habd with hC | hC
    · have hD : 0 < orient b c d := by linarith
      obtain ⟨s, hs, t, ht, he⟩ := proper_crossing (a := a) (b := b) (c := c) (d := d)
        (mul_neg_of_pos_of_neg hA hC)
        (by rw [hCDA, hCDB]; exact mul_neg_of_neg_of_pos hB hD)
      exact hAC s hs t ht he
    · have hD : orient b c d < 0 := by
        by_contra! hn
        exact (not_lt_of_ge (hright (lt_of_le_of_ne hn hbcd.symm))) hC
      obtain ⟨s, hs, t, ht, he⟩ := proper_crossing (a := b) (b := c) (c := d) (d := a)
        (by rw [hBCD]; exact mul_neg_of_neg_of_pos hD hA)
        (by rw [hDAB, hDAC]; exact mul_neg_of_pos_of_neg hC hB)
      exact hBD s hs t ht he

private theorem separated_triangle {a b c x : Point}
    (habc : 0 < orient a b c) (hx : orient a b x < 0) :
    ∃ w, 0 < dot w (vsub a x) ∧ 0 < dot w (vsub b x) ∧ 0 < dot w (vsub c x) := by
  let w : Point := (a.2 - b.2, b.1 - a.1)
  have h (v : Point) : dot w (vsub v x) = orient a b v - orient a b x := by
    dsimp [w, dot, vsub, orient, cross]
    ring
  exact ⟨w, by rw [h, orient_first]; linarith, by rw [h, orient_second]; linarith,
    by rw [h]; linarith⟩

private theorem outside_fan_chain {a b d y x : Point}
    (hayd : 0 < orient a y d) (hybd : 0 < orient y b d)
    (hxa : orient a y x < 0) (hxb : orient y b x < 0) :
    edgeTurn x b d + edgeTurn x d a = edgeTurn x b y + edgeTurn x y a := by
  obtain ⟨w, ha, hy, hd⟩ := separated_triangle hayd hxa
  obtain ⟨v, hy', hb, hd'⟩ := separated_triangle hybd hxb
  unfold edgeTurn
  linarith only [turn_add_of_halfPlane ha hy hd, turn_add_of_halfPlane hy' hb hd',
    turn_antisymm_of_halfPlane ha hd, turn_antisymm_of_halfPlane hy' hb,
    turn_antisymm_of_halfPlane ha hy]

private theorem outside_triangle_halfPlane {a b c x : Point}
    (habc : 0 < orient a b c) (hx : ¬ InTriangle a b c x) :
    ∃ w, 0 < dot w (vsub a x) ∧ 0 < dot w (vsub b x) ∧ 0 < dot w (vsub c x) := by
  by_cases hab : orient a b x < 0
  · exact separated_triangle habc hab
  by_cases hbc : orient b c x < 0
  · obtain ⟨w, hb, hc, ha⟩ := separated_triangle (by rw [← orient_cyclic]; exact habc) hbc
    exact ⟨w, ha, hb, hc⟩
  have hca : orient c a x < 0 := by
    by_contra! hn
    exact hx (triangle_of_halfplanes habc (le_of_not_gt hab) (le_of_not_gt hbc) hn)
  have hcab : 0 < orient c a b := by rw [orient_cyclic]; exact habc
  obtain ⟨w, hc, ha, hb⟩ := separated_triangle hcab hca
  exact ⟨w, ha, hb, hc⟩

private theorem edgeTurn_pos {a b x : Point} (h : 0 < orient a b x) :
    0 < edgeTurn x a b := by
  have hc : 0 < cross (vsub a x) (vsub b x) := by
    rw [← show orient x a b = cross (vsub a x) (vsub b x) from rfl, orient_cyclic]
    exact h
  unfold edgeTurn turn value
  rw [ite_eq_left hc.le]
  apply div_pos _ (by positivity)
  apply lt_of_le_of_ne (Basic.VectorAngle.angle_mem_Icc _ _).1
  intro he
  have hz := Basic.VectorAngle.cross_eq_of_nonneg hc.le
  rw [← he, Real.sin_zero, mul_zero] at hz
  exact hc.ne' hz

/-- Replace the two outer edges opposite the first star by its two link
edges. The four directed link edges then give positive total turn. -/
theorem turn_pos_of_joined_fans {a b c d x y : Point}
    (habx : 0 < orient a b x) (hbcx : 0 < orient b c x)
    (hcyx : 0 < orient c y x) (hyax : 0 < orient y a x)
    (hayd : 0 < orient a y d) (hycd : 0 < orient y c d) :
    0 < edgeTurn x a b + edgeTurn x b c + edgeTurn x c d + edgeTurn x d a := by
  have hchain := outside_fan_chain hayd hycd (by rw [orient_reverse]; linarith only [hyax])
    (by rw [orient_reverse]; linarith only [hcyx])
  linarith only [hchain, edgeTurn_pos habx, edgeTurn_pos hbcx, edgeTurn_pos hcyx,
    edgeTurn_pos hyax]

theorem oriented_area_of_joined_fans {a b c d x y : Point}
    (habx : 0 < orient a b x) (hbcx : 0 < orient b c x)
    (hcyx : 0 < orient c y x) (hyax : 0 < orient y a x)
    (hayd : 0 < orient a y d) (hycd : 0 < orient y c d) :
    0 < orient a b c + orient a c d := by
  have he : orient a b c + orient a c d =
      orient a b x + orient b c x + orient c y x + orient y a x + orient a y d +
        orient y c d := by
    dsimp [orient, cross, vsub]
    ring
  linarith only [he, habx, hbcx, hcyx, hyax, hayd, hycd]

private theorem triangle_turn_pos {a b c x : Point} (habc : 0 < orient a b c)
    (hx : InTriangle a b c x) (hab : orient a b x ≠ 0)
    (hbc : orient b c x ≠ 0) (hca : orient c a x ≠ 0) :
    0 < edgeTurn x a b + edgeTurn x b c + edgeTurn x c a := by
  obtain ⟨hab', hbc', hca'⟩ := (Rod.InTriangle.halfplanes (hp := hx)) habc
  exact add_pos (add_pos (edgeTurn_pos (lt_of_le_of_ne hab' hab.symm))
    (edgeTurn_pos (lt_of_le_of_ne hbc' hbc.symm))) (edgeTurn_pos (lt_of_le_of_ne hca' hca.symm))

theorem cycleTurn_four (a : Fin 4 → Point) (x : Point) :
    cycleTurn a (finRotate 4) x =
      edgeTurn x (a 0) (a 1) + edgeTurn x (a 1) (a 2) +
        edgeTurn x (a 2) (a 3) + edgeTurn x (a 3) (a 0) := by
  unfold cycleTurn
  simp [Fin.sum_univ_succ, add_assoc]

private theorem outside_triangle_turn {a b c x : Point}
    (habc : 0 < orient a b c) (hx : ¬ InTriangle a b c x) :
    edgeTurn x a b + edgeTurn x b c + edgeTurn x c a = 0 ∧
      edgeTurn x a c + edgeTurn x c a = 0 := by
  obtain ⟨w, ha, hb, hc⟩ := outside_triangle_halfPlane habc hx
  unfold edgeTurn
  have hcancel := turn_antisymm_of_halfPlane ha hc
  constructor
  · rw [turn_add_of_halfPlane ha hb hc]
    linarith only [hcancel]
  · linarith only [hcancel]

theorem turn_zero_outside {a b c d x : Point}
    (habc : 0 < orient a b c) (hacd : 0 < orient a c d)
    (hx : ¬ (InTriangle a b c x ∨ InTriangle a c d x)) :
    edgeTurn x a b + edgeTurn x b c + edgeTurn x c d + edgeTurn x d a = 0 := by
  obtain ⟨hABC, hcancel⟩ := outside_triangle_turn habc (fun h => hx (Or.inl h))
  have hACD := (outside_triangle_turn hacd (fun h => hx (Or.inr h))).1
  linarith only [hABC, hACD, hcancel]

theorem turn_pos_inside {a b c d x : Point}
    (habc : 0 < orient a b c) (hacd : 0 < orient a c d)
    (hx : InTriangle a b c x ∨ InTriangle a c d x)
    (hab : orient a b x ≠ 0) (hbc : orient b c x ≠ 0) (hac : orient a c x ≠ 0)
    (hcd : orient c d x ≠ 0) (hda : orient d a x ≠ 0) :
    0 < edgeTurn x a b + edgeTurn x b c + edgeTurn x c d + edgeTurn x d a := by
  have hca : orient c a x ≠ 0 := by rw [orient_reverse]; exact neg_ne_zero.mpr hac
  rcases hx with hx | hx
  · have houtside : ¬ InTriangle a c d x := by
      intro hin
      have hleft := ((Rod.InTriangle.halfplanes (hp := hin)) hacd).1
      have hright := ((Rod.InTriangle.halfplanes (hp := hx)) habc).2.2
      rw [orient_reverse] at hright
      exact hac (by linarith only [hleft, hright])
    obtain ⟨w, ha, hc, hd⟩ := outside_triangle_halfPlane hacd houtside
    have hpos := triangle_turn_pos habc hx hab hbc hca
    unfold edgeTurn at hpos ⊢
    linarith only [hpos, turn_add_of_halfPlane hc hd ha]
  · have houtside : ¬ InTriangle a b c x := by
      intro hin
      have hleft := ((Rod.InTriangle.halfplanes (hp := hx)) hacd).1
      have hright := ((Rod.InTriangle.halfplanes (hp := hin)) habc).2.2
      rw [orient_reverse] at hright
      exact hac (by linarith only [hleft, hright])
    obtain ⟨w, ha, hb, hc⟩ := outside_triangle_halfPlane habc houtside
    have hpos := triangle_turn_pos hacd hx hac hcd hda
    unfold edgeTurn at hpos ⊢
    linarith only [hpos, turn_add_of_halfPlane ha hb hc]

end
end DiskCovering.Geometry.UnitDiskVoronoi.QuadrilateralWinding
