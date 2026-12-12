module

import DiskCovering.N30.Configuration
import DiskCovering.N30.Root.Radius
public import DiskCovering.N30.Upper.MidpointData
meta import DiskCovering.N30.Upper.MidpointData

@[expose] public section

namespace DiskCovering.N30.Upper
open Root (radius radius_pos)
open Geometry.Basic (InTriangle)

def deltaStation (k : Fin 3) : Formula :=
  ((Formula.param (multiplier k)).times (gapFactor k)).times (gapNumerator k)

def stationSquare (k j : Fin 3) : Formula :=
  let n := stationNumerator k
  let d := stationDen k
  let a := siteExpr (stationSites k j)
  (normExpr (subExpr n (d.times a.1,d.times a.2))).diff (radiusExpr.square.times d.square)

theorem station_identity_checked : ∀ k : Fin 3, Polynomial.twoRelations (deltaStation k)
    (stationDen k) ((Formula.param (multiplier k)).times (derivativeFactor k))
    (stationRow k) (stationLevel k) = true := by native_decide

theorem station_distance_checked : ∀ k j : Fin 3, Polynomial.relation
    (stationSquare k j) (incidenceFactor k j) (stationLevel k) = true := by native_decide

def nonzeroExpr (f : Formula) : Bool := f.safe && Lower.Exact.RationalProgram.nonzeroCheck f.box

theorem nonzeroExpr_sound {f : Formula} (h : nonzeroExpr f = true) :
    f.val Root.exactRoot ≠ 0 := by
  obtain ⟨hs, hn⟩ := Bool.and_eq_true_iff.mp h
  exact Lower.Exact.RationalProgram.nonzeroCheck_sound hn (Formula.sound Root.exactRoot_spec f hs)

theorem station_signs : ∀ k : Fin 3,
    nonzeroExpr ((Formula.param (multiplier k)).times (gapFactor k)) = true ∧
    nonzeroExpr (stationDen k) = true ∧ (stationPoint k).1.positive = true := by
  native_decide

theorem station_y (k : Fin 3) :
    (pointAt Root.exactRoot (stationPoint k)).2 = Root.exactRoot (stationVariable k) := by
  have h0 := Polynomial.twoRelations_sound Root.exactRoot_spec (station_identity_checked k)
  have hg := (mul_eq_zero.mp h0).resolve_left (nonzeroExpr_sound (station_signs k).1)
  have hd := nonzeroExpr_sound (station_signs k).2.1
  change (stationNumerator k).2.val Root.exactRoot +
    -(Root.exactRoot (stationVariable k) * (stationDen k).val Root.exactRoot) = 0 at hg
  change (stationNumerator k).2.val Root.exactRoot * ((stationDen k).val Root.exactRoot)⁻¹ = _
  rw [show (stationNumerator k).2.val Root.exactRoot =
    Root.exactRoot (stationVariable k) * (stationDen k).val Root.exactRoot by linarith only [hg]]
  field_simp [hd]

theorem station_distance (k j : Fin 3) : sqDist (pointAt Root.exactRoot (stationPoint k))
    (centers (stationSites k j)) = radius^2 := by
  let n := pointAt Root.exactRoot (stationNumerator k)
  let d := (stationDen k).val Root.exactRoot
  let a := centers (stationSites k j)
  have hd : d ≠ 0 := nonzeroExpr_sound (station_signs k).2.1
  have h := Polynomial.relation_sound Root.exactRoot_spec (station_distance_checked k j)
  have ha := congrArg Prod.fst (site_binding (stationSites k j))
  have hb := congrArg Prod.snd (site_binding (stationSites k j))
  change (siteExpr (stationSites k j)).1.val Root.exactRoot = a.1 at ha
  change (siteExpr (stationSites k j)).2.val Root.exactRoot = a.2 at hb
  let u := (siteExpr (stationSites k j)).1.val Root.exactRoot
  let v := (siteExpr (stationSites k j)).2.val Root.exactRoot
  change (n.1 + -(d*u))*(n.1 + -(d*u)) + (n.2 + -(d*v))*(n.2 + -(d*v))
    + -(radius*radius*(d*d)) = 0 at h
  change u = a.1 at ha
  change v = a.2 at hb
  rw [ha,hb] at h
  have hs : (n.1-d*a.1)^2 + (n.2-d*a.2)^2 = radius^2*d^2 := by
    linear_combination h
  change (n.1*d⁻¹-a.1)^2 + (n.2*d⁻¹-a.2)^2 = radius^2
  field_simp [hd]
  linear_combination hs

def axialWitness (k : Fin 3) : PairExpr := (radiusExpr,.param (stationVariable k))

theorem incident_axis (k : Fin 3) : centers (stationC k) = (0,Root.exactRoot (stationVariable k)) := by
  rw [← site_binding]
  fin_cases k <;>
    change (((0 : ℚ) : ℝ), _) = (0, _) <;>
    rw [Rat.cast_zero] <;> rfl

theorem station_point (k : Fin 3) :
    pointAt Root.exactRoot (stationPoint k) = pointAt Root.exactRoot (axialWitness k) := by
  have hy := station_y k
  have hx := Formula.positive_sound Root.exactRoot_spec (station_signs k).2.2
  have hd := station_distance k 2
  change sqDist (pointAt Root.exactRoot (stationPoint k)) (centers (stationC k)) = radius^2 at hd
  rw [incident_axis] at hd
  simp only [sqDist, hy, sub_self, zero_pow (by decide : 2 ≠ 0), add_zero, sub_zero] at hd
  apply Prod.ext
  · change (stationPoint k).1.val Root.exactRoot = radius
    change ((stationPoint k).1.val Root.exactRoot)^2 = radius^2 at hd
    exact (sq_eq_sq₀ hx.le radius_pos.le).mp hd
  · exact hy

theorem axial_distance (k j : Fin 3) : sqDist (pointAt Root.exactRoot (axialWitness k))
    (centers (stationSites k j)) = radius^2 := by
  rw [← station_point k]
  exact station_distance k j

def missingIncident (i : Fin 10) (j : Fin 3) : Formula :=
  distExpr (missingWitness i) (siteExpr ((siteFaces (missingFace i)).labels j))

def sourceDistance (i : Fin 10) (j : Fin 3) : Formula :=
  match distanceSource i j with
  | none => radiusExpr.square
  | some (k,l) => distExpr (axialWitness k) (siteExpr (stationSites k l))

theorem missing_checked : ∀ i : Fin 10, ∀ j : Fin 3,
    Polynomial.equal (missingIncident i j) (sourceDistance i j) = true := by
  native_decide

theorem source_distance (i : Fin 10) (j : Fin 3) :
    (sourceDistance i j).val Root.exactRoot = radius^2 := by
  unfold sourceDistance
  split
  · simp [radiusExpr, Formula.square, Formula.val, Root.radius, pow_two]
  · rw [dist_value,site_binding]
    exact axial_distance _ _

theorem missing_distance (i : Fin 10) (j : Fin 3) :
    sqDist (pointAt Root.exactRoot (missingWitness i))
      (centers ((siteFaces (missingFace i)).labels j)) = radius^2 := by
  have h := (Polynomial.equal_sound Root.exactRoot (missing_checked i j)).trans (source_distance i j)
  simpa only [missingIncident,dist_value,site_binding] using h

theorem missing_triangle_covered (k : Fin 10) {p : Point}
    (hp : InTriangle (centers (siteFaces (missingFace k)).a) (centers (siteFaces (missingFace k)).b)
      (centers (siteFaces (missingFace k)).c) p) : ∃ i : Fin 30, sqDist p (centers i) ≤ radius^2 := by
  let f := siteFaces (missingFace k)
  let w := pointAt Root.exactRoot (missingWitness k)
  have ha : sqDist w (centers f.a) ≤ radius^2 := (missing_distance k 0).le
  have hb : sqDist w (centers f.b) ≤ radius^2 := (missing_distance k 1).le
  have hc : sqDist w (centers f.c) ≤ radius^2 := (missing_distance k 2).le
  rcases Geometry.Basic.QuadrilateralFiveDisks.triangle_common_witness ha hb hc hp with h | h | h
  · exact ⟨f.a,h⟩
  · exact ⟨f.b,h⟩
  · exact ⟨f.c,h⟩

end DiskCovering.N30.Upper
