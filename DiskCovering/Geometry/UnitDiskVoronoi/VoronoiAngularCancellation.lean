module

public import DiskCovering.Geometry.Rod.AngularHolonomy
public import DiskCovering.Geometry.UnitDiskVoronoi.OrientedFaces

@[expose] public section

namespace DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAngularCancellation
open DiskCovering.Geometry.Basic (cross vsub)

open Basic.VectorAngle Rod.AngularHolonomy
open scoped BigOperators
noncomputable section

private theorem cross_reverse (u v : Point) : cross v u = -cross u v := by
  dsimp [cross]
  ring

/-- The complete finite sign analysis for a positive triangle. -/
theorem signed_triangle_turn {u v w : Point}
    (harea : 0 < cross (vsub v u) (vsub w u))
    (huv : cross u v ≠ 0) (hvw : cross v w ≠ 0) (hwu : cross w u ≠ 0) :
    signedAngle u v + signedAngle v w + signedAngle w u = 0 ∨
      signedAngle u v + signedAngle v w + signedAngle w u = 2*Real.pi := by
  have hsum : 0 < cross u v + cross v w + cross w u := by
    have he : cross (vsub v u) (vsub w u) =
        cross u v + cross v w + cross w u := by dsimp [cross, vsub]; ring
    rwa [he] at harea
  by_cases hA : 0 < cross u v
  · by_cases hB : 0 < cross v w
    · by_cases hC : 0 < cross w u
      · right
        rw [signedAngle_of_pos hA, signedAngle_of_pos hB, signedAngle_of_pos hC]
        exact three_angles_eq_two_pi hA hB hC
      · have hCneg : cross w u < 0 := lt_of_le_of_ne (le_of_not_gt hC) hwu
        have hUW : 0 < cross u w := by rw [cross_reverse w u]; linarith
        have ha := angle_add_of_cross_pos hA hB hUW
        left
        rw [signedAngle_of_pos hA, signedAngle_of_pos hB, signedAngle_of_neg hCneg]
        rw [angle_symm w u]
        linarith
    · have hBneg : cross v w < 0 := lt_of_le_of_ne (le_of_not_gt hB) hvw
      have hWV : 0 < cross w v := by rw [cross_reverse v w]; linarith
      by_cases hC : 0 < cross w u
      · have ha := angle_add_of_cross_pos hC hA hWV
        left
        rw [signedAngle_of_pos hA, signedAngle_of_neg hBneg, signedAngle_of_pos hC]
        rw [angle_symm w v] at ha
        linarith
      · have hCneg : cross w u < 0 := lt_of_le_of_ne (le_of_not_gt hC) hwu
        have hUW : 0 < cross u w := by rw [cross_reverse w u]; linarith
        have ha := angle_add_of_cross_pos hUW hWV hA
        left
        rw [signedAngle_of_pos hA, signedAngle_of_neg hBneg, signedAngle_of_neg hCneg]
        rw [angle_symm u w, angle_symm w v] at ha
        linarith
  · have hAneg : cross u v < 0 := lt_of_le_of_ne (le_of_not_gt hA) huv
    have hVU : 0 < cross v u := by rw [cross_reverse u v]; linarith
    by_cases hB : 0 < cross v w
    · by_cases hC : 0 < cross w u
      · have ha := angle_add_of_cross_pos hB hC hVU
        left
        rw [signedAngle_of_neg hAneg, signedAngle_of_pos hB, signedAngle_of_pos hC]
        rw [angle_symm v u] at ha
        linarith
      · have hCneg : cross w u < 0 := lt_of_le_of_ne (le_of_not_gt hC) hwu
        have hUW : 0 < cross u w := by rw [cross_reverse w u]; linarith
        have ha := angle_add_of_cross_pos hVU hUW hB
        left
        rw [signedAngle_of_neg hAneg, signedAngle_of_pos hB, signedAngle_of_neg hCneg]
        rw [angle_symm v u, angle_symm u w] at ha
        linarith
    · have hBneg : cross v w < 0 := lt_of_le_of_ne (le_of_not_gt hB) hvw
      have hWV : 0 < cross w v := by rw [cross_reverse v w]; linarith
      by_cases hC : 0 < cross w u
      · have ha := angle_add_of_cross_pos hWV hVU hC
        left
        rw [signedAngle_of_neg hAneg, signedAngle_of_neg hBneg, signedAngle_of_pos hC]
        rw [angle_symm w v, angle_symm v u] at ha
        linarith
      · have hCneg : cross w u < 0 := lt_of_le_of_ne (le_of_not_gt hC) hwu
        exact False.elim (by linarith)

theorem positive_edges_sum {m : ℕ} {centers : Fin m → Point}
    (f : DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFace centers) (w : Fin m → Fin m → ℝ) :
    (∑ e ∈ f.positiveEdges, w e.1 e.2) =
      w (f.labels 0) f.positiveSecond + w f.positiveSecond f.positiveThird +
        w f.positiveThird (f.labels 0) := by
  classical
  have hd := f.positive_labels
  have hABBC : (f.labels 0,f.positiveSecond) ≠
      (f.positiveSecond,f.positiveThird) := fun h => hd.1 (congrArg Prod.fst h)
  have hABCA : (f.labels 0,f.positiveSecond) ≠
      (f.positiveThird,f.labels 0) := fun h => hd.2.2.1 (congrArg Prod.fst h)
  have hBCCA : (f.positiveSecond,f.positiveThird) ≠
      (f.positiveThird,f.labels 0) := fun h => hd.2.1 (congrArg Prod.fst h)
  simp [DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFace.positiveEdges, hABBC, hABCA, hBCCA, add_assoc]

def leftSide (a b x : Point) : ℝ := cross (vsub b a) (vsub x a)

theorem leftSide_convex (a b : Point) : Convex ℝ {x | 0 ≤ leftSide a b x} := by
  rw [convex_iff_add_mem]
  intro x hx y hy s t hs ht hst
  change 0 ≤ leftSide a b (s • x + t • y)
  have he : leftSide a b (s • x + t • y) =
      s*leftSide a b x + t*leftSide a b y := by
    calc
      _ = s*leftSide a b x + t*leftSide a b y +
          (s+t-1)*cross (vsub b a) a := by
        change (b.1-a.1)*(s*x.2+t*y.2-a.2) -
            (b.2-a.2)*(s*x.1+t*y.1-a.1) =
          s*((b.1-a.1)*(x.2-a.2)-(b.2-a.2)*(x.1-a.1)) +
          t*((b.1-a.1)*(y.2-a.2)-(b.2-a.2)*(y.1-a.1)) +
          (s+t-1)*((b.1-a.1)*a.2-(b.2-a.2)*a.1)
        ring
      _ = _ := by rw [hst]; ring
  rw [he]
  exact add_nonneg (mul_nonneg hs hx) (mul_nonneg ht hy)

theorem leftSide_relative (a b x : Point) :
    leftSide a b x = cross (vsub a x) (vsub b x) := by
  dsimp [leftSide, cross, vsub]
  ring

end
end DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAngularCancellation
