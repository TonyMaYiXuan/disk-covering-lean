module

public import DiskCovering.N23.Upper.ChartBindings
public import DiskCovering.N23.Upper.RodIdentities

@[expose] public section

open DiskCovering.N23.Root.Internal (radius centers)

/-! Exact, same-root contact binding.  The 99 rods are reduced to seventeen
primitive lengths.  Sixteen are algebraic circle identities throughout the
root box; the last is the actual seam equation.  No interval containing zero
is ever used as an equality proof. -/

namespace DiskCovering.N23.Upper
open Root (boundary boundaryAt centersAt realization realizationAt reflectedCenter)
open Geometry.Circle (mirror sqNorm_mirror)
open Geometry.Basic (sqNorm vadd vsmul vsub)

theorem centersAt_reflection (z : Root.Vector) (i : Fin 23) :
    centersAt z (reflectedCenter i) = mirror (centersAt z i) := by
  rw [← raw_center_binding, ← raw_center_binding]
  fin_cases i <;> simp [reflectedCenter,RawChart.center,mirror,
    RawChart.C,RawChart.M0,RawChart.P22,RawChart.re,RawChart.M3,
    RawChart.Q23,vadd,vsub]

theorem centerDerivative_reflection (z : Root.Vector) (hz : z ∈ Root.RootBox)
    (j : Fin 4) (i : Fin 23) :
    Root.Program.centerDerivative z j (reflectedCenter i) =
      mirror (Root.Program.centerDerivative z j i) := by
  have hx : (fun t => (centersAt (Function.update z j t) (reflectedCenter i)).1) =
      (fun t => (centersAt (Function.update z j t) i).1) := by
    funext t
    simpa only [mirror] using congrArg Prod.fst (centersAt_reflection (Function.update z j t) i)
  have hy : (fun t => (centersAt (Function.update z j t) (reflectedCenter i)).2) =
      (fun t => -(centersAt (Function.update z j t) i).2) := by
    funext t
    exact congrArg Prod.snd (centersAt_reflection (Function.update z j t) i)
  apply Prod.ext
  · have hd := Root.Program.center_x_derivative z hz j (reflectedCenter i)
    rw [hx] at hd
    exact hd.unique (Root.Program.center_x_derivative z hz j i)
  · have hd := Root.Program.center_y_derivative z hz j (reflectedCenter i)
    rw [hy] at hd
    exact hd.unique (Root.Program.center_y_derivative z hz j i).neg

private theorem w7_to_p21 (q : RawChart) :
    sqDist (q.w 6) q.P21 = sqNorm q.b := by
  dsimp [RawChart.P21,RawChart.P22,RawChart.M3,RawChart.Q23,
    RawChart.C,RawChart.re,vadd,vsub,sqDist,sqNorm]
  ring

private theorem w6_to_p10 (q : RawChart) :
    sqDist (q.w 5) q.P10 = q.r^2 := by
  dsimp [RawChart.P10,RawChart.re,vadd,sqDist]
  ring

private theorem w5_to_p17 (q : RawChart) :
    sqDist (q.w 4) q.P17 = q.r^2 := by
  dsimp [RawChart.P17,RawChart.re,vadd,sqDist]
  ring

private theorem w3_to_p11 (q : RawChart) :
    sqDist (q.w 2) q.P11 = sqNorm q.b := by
  dsimp [RawChart.P11,vsub,sqDist,sqNorm]
  ring

theorem raw_unit_a (z : Root.Vector) : sqNorm (rawAt z).a = (z 0)^2 := by
  change sqNorm (vsmul (z 0) (Root.Program.chart_u0 z)) = _
  rw [chart_u0_formula, norm_scaled, stereo_unit, mul_one]

theorem raw_unit_b (z : Root.Vector) : sqNorm (rawAt z).b = (z 0)^2 := by
  change sqNorm (vsmul (z 0) (Root.Program.chart_u2 z)) = _
  rw [norm_scaled, chart_u2_formula]
  have hn : sqNorm (-(stereo (z 2)).1,(stereo (z 2)).2) =
      sqNorm (stereo (z 2)) := by dsimp [sqNorm]; ring
  rw [hn, stereo_unit, mul_one]

theorem raw_boundary7 (z : Root.Vector) (hz : z ∈ Root.RootBox) :
    sqNorm ((rawAt z).w 6) = 1 ∧
      sqDist ((rawAt z).w 6) (rawAt z).P22 = (z 0)^2 := by
  have hp := raw_center_norm_ne_zero z hz 22
  change sqNorm (rawAt z).P22 ≠ 0 at hp
  have hr := (Root.Program.radicand50_positive z hz).le
  rw [boundary_radicand_binding, ← raw_P22_binding] at hr
  rw [raw_P22_binding] at hp ⊢
  change sqNorm (Root.Program.chart_w7 z) = 1 ∧
    sqDist (Root.Program.chart_w7 z) (Root.Program.chart_P22 z) = (z 0)^2
  rw [chart_w7_formula]
  exact boundaryMinus_incidence _ _ hp (by simpa only [raw_P22_binding] using hr)

theorem raw_circle15 (z : Root.Vector) (hz : z ∈ Root.RootBox) :
    sqDist (rawAt z).p15 (vadd (rawAt z).M2 (rawAt z).a) = (z 0)^2 ∧
      sqDist (rawAt z).p15 ((rawAt z).w 3) = (z 0)^2 := by
  rw [raw_p15_formula]
  apply equalMinus_incidence
  · exact (raw_p15_distance_positive z hz).ne'
  · have h := (Root.Program.radicand151_positive z hz).le
    rw [p15_radicand_binding] at h
    rw [raw_M2_binding]
    change 0 ≤ (z 0*z 0 - sqNorm (vsub (Root.Program.chart_w4 z)
      (vadd (Root.Program.chart_M2 z) (vsmul (z 0) (Root.Program.chart_u0 z))))/4) /
        sqNorm (vsub (Root.Program.chart_w4 z)
          (vadd (Root.Program.chart_M2 z) (vsmul (z 0) (Root.Program.chart_u0 z))))
    exact h

theorem raw_circle8 (z : Root.Vector) (hz : z ∈ Root.RootBox) :
    sqDist (rawAt z).p8 (vadd (rawAt z).Q12 (2*(rawAt z).a.1,0)) = (z 0)^2 ∧
      sqDist (rawAt z).p8 ((rawAt z).w 1) = (z 0)^2 := by
  rw [raw_p8_formula]
  apply equalMinus_incidence
  · exact (raw_p8_distance_positive z hz).ne'
  · have h := (Root.Program.radicand211_positive z hz).le
    rw [p8_radicand_binding] at h
    rw [raw_Q12_binding]
    simpa only [rawAt,vsmul,mul_assoc] using! h

theorem raw_circle18 (z : Root.Vector) (hz : z ∈ Root.RootBox) :
    sqDist (rawAt z).p18 (1,0) = (z 0)^2 ∧
      sqDist (rawAt z).p18 (vadd (rawAt z).M0 (rawAt z).re) = (z 0)^2 := by
  have hr := (Root.Program.radicand242_positive z hz).le
  rw [right_radicand_binding] at hr
  have hp := right_axis_intersection (Root.Program.chart_M0 z).1 (z 0) hr
  rw [← chart_P18_formula] at hp
  change sqDist (Root.Program.chart_P18 z) (1,0) = _ ∧ _
  have hm : vadd (rawAt z).M0 (rawAt z).re =
      ((Root.Program.chart_M0 z).1+z 0,0) := by
    rw [raw_M0_binding]
    change vadd (Root.Program.chart_M0 z) (z 0,0) = _
    have hy : (Root.Program.chart_M0 z).2 = 0 := by
      norm_num [Root.Program.chart_M0, Root.Program.node26]
    simp [vadd,hy]
  rw [hm]
  exact hp

theorem raw_boundary_and_primitives (z : Root.Vector) (hz : z ∈ Root.RootBox) :
    (∀ i : Fin 7, sqNorm ((rawAt z).w i) = 1) ∧
    (∀ i : Fin 17, (rawAt z).primitiveSquared i =
      if i = 15 then (z 0)^2+Root.Program.seam z else (z 0)^2) := by
  let q := rawAt z
  have hb : sqNorm q.b = q.r^2 := raw_unit_b z
  have h7 := raw_boundary7 z hz
  have hn21 : sqNorm q.P21 ≠ 0 := raw_center_norm_ne_zero z hz 21
  have hn10 : sqNorm q.P10 ≠ 0 := raw_center_norm_ne_zero z hz 10
  have hn17 : sqNorm q.P17 ≠ 0 := raw_center_norm_ne_zero z hz 17
  have hn15 : sqNorm q.p15 ≠ 0 := raw_center_norm_ne_zero z hz 15
  have hn11 : sqNorm q.P11 ≠ 0 := raw_center_norm_ne_zero z hz 11
  have hn8 : sqNorm q.p8 ≠ 0 := raw_center_norm_ne_zero z hz 8
  have h6n : sqNorm (q.w 5) = 1 := by
    rw [raw_w6_formula, otherBoundary_norm _ _ hn21]
    exact h7.1
  have h6d : sqDist (q.w 5) q.P21 = q.r^2 := by
    rw [raw_w6_formula, otherBoundary_distance _ _ hn21, w7_to_p21, hb]
  have h5n : sqNorm (q.w 4) = 1 := by
    rw [raw_w5_formula, otherBoundary_norm _ _ hn10]
    exact h6n
  have h5d : sqDist (q.w 4) q.P10 = q.r^2 := by
    rw [raw_w5_formula, otherBoundary_distance _ _ hn10, w6_to_p10]
  have h4n : sqNorm (q.w 3) = 1 := by
    rw [raw_w4_formula, otherBoundary_norm _ _ hn17]
    exact h5n
  have h4d : sqDist (q.w 3) q.P17 = q.r^2 := by
    rw [raw_w4_formula, otherBoundary_distance _ _ hn17, w5_to_p17]
  have hp15 := raw_circle15 z hz
  have h3n : sqNorm (q.w 2) = 1 := by
    rw [raw_w3_formula, otherBoundary_norm _ _ hn15]
    exact h4n
  have h3d : sqDist (q.w 2) q.p15 = q.r^2 := by
    rw [raw_w3_formula, otherBoundary_distance _ _ hn15, distance_comm]
    exact hp15.2
  have h2n : sqNorm (q.w 1) = 1 := by
    rw [raw_w2_formula, otherBoundary_norm _ _ hn11]
    exact h3n
  have h2d : sqDist (q.w 1) q.P11 = q.r^2 := by
    rw [raw_w2_formula, otherBoundary_distance _ _ hn11, w3_to_p11, hb]
  have hp8 := raw_circle8 z hz
  have h1n : sqNorm (q.w 0) = 1 := by
    rw [raw_w1_formula, otherBoundary_norm _ _ hn8]
    exact h2n
  have h1d : sqDist (q.w 0) q.p8 = q.r^2 := by
    rw [raw_w1_formula, otherBoundary_distance _ _ hn8, distance_comm]
    exact hp8.2
  have hp18 := raw_circle18 z hz
  have hs : sqDist q.p18 (q.w 0) = (z 0)^2+Root.Program.seam z := by
    have h := seam_binding z
    change Root.Program.seam z = sqDist q.p18 (q.w 0)-(z 0)^2 at h
    linarith only [h]
  constructor
  · intro i
    fin_cases i
    · exact h1n
    · exact h2n
    · exact h3n
    · exact h4n
    · exact h5n
    · exact h6n
    · exact h7.1
  · intro i
    fin_cases i <;> norm_num [RawChart.primitiveSquared,RawChart.primitiveVector,
      norm_sub_eq_distance]
    · exact raw_unit_a z
    · exact raw_unit_b z
    · exact h7.2
    · exact h6d
    · exact h5d
    · exact h4d
    · exact hp15.1
    · rw [distance_comm]; exact hp15.2
    · exact h3d
    · exact h2d
    · exact hp8.1
    · rw [distance_comm]; exact hp8.2
    · exact h1d
    · exact hp18.1
    · exact hp18.2
    · exact hs
    · dsimp [RawChart.re,sqNorm,q,rawAt]; ring

theorem boundaryAt_unit (z : Root.Vector) (hz : z ∈ Root.RootBox) (i : Fin 15) :
    sqNorm (boundaryAt z i) = 1 := by
  rw [← raw_boundary_binding]
  have hu := (raw_boundary_and_primitives z hz).1
  fin_cases i <;> norm_num [RawChart.boundary,sqNorm_mirror,hu]
  norm_num [sqNorm]

theorem rod_contact_at_root (e : Fin 99) :
    sqDist (realization (RawChart.rodEnds e).1)
      (realization (RawChart.rodEnds e).2) = radius^2 := by
  rw [show realization = realizationAt Root.exactRoot from rfl]
  rw [← raw_node_binding, ← raw_node_binding]
  apply RawChart.contacts_of_primitives
  intro i
  have h := (raw_boundary_and_primitives Root.exactRoot Root.exactRoot_isRoot.1).2 i
  simpa only [Root.seam_zero,add_zero,ite_self,rawAt,radius] using h

theorem boundary_unit (i : Fin 15) : sqNorm (boundary i) = 1 :=
  boundaryAt_unit Root.exactRoot Root.exactRoot_isRoot.1 i

end DiskCovering.N23.Upper
