module

public import DiskCovering.N12.Lower.Candidate.Model
meta import DiskCovering.N12.Lower.Candidate.Model

@[expose] public section
set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace DiskCovering.N12.Lower.Candidate
open Root (KKT Params RootBox anchors kktBounds kkt_geometric rootBox_positive)
open Geometry.Basic (cross dot vsub)
open scoped BigOperators
open Energy.Analytic.CosinePolynomial
noncomputable section

theorem stressPosition_anchor (x : Params) (i : Fin 9) :
    stressPosition x (Fin.castAdd 18 i) = anchors x i := by
  simp [stressPosition]

theorem halfAngle_sin_cos (x : Params) (hk : KKT x) (hx : RootBox x) :
    Real.sin (halfAngle x) = x 5 ∧ Real.cos (halfAngle x) = x 4 := by
  have h0 := (kkt_geometric hk).1
  have hc := rootBox_positive hx 4
  have hb : (-1:ℚ) ≤ (kktBounds 5).lo ∧ (kktBounds 5).hi ≤ 1 := by
    native_decide
  have hl : -(1:ℝ) ≤ ((kktBounds 5).lo : ℝ) := by exact_mod_cast hb.1
  have hu : ((kktBounds 5).hi : ℝ) ≤ (1:ℝ) := by exact_mod_cast hb.2
  have hs : -(1:ℝ) ≤ x 5 ∧ x 5 ≤ 1 :=
    ⟨hl.trans (hx 5).1,(hx 5).2.trans hu⟩
  constructor
  · exact Real.sin_arcsin hs.1 hs.2
  · rw [halfAngle,Real.cos_arcsin]
    have hr : 0 ≤ 1-(x 5)^2 := by nlinarith [sq_nonneg (x 4)]
    have hh := Real.sq_sqrt hr
    have hn := Real.sqrt_nonneg (1-(x 5)^2)
    nlinarith

theorem kkt_sqrt_three (x : Params) (hk : KKT x) (hx : RootBox x) :
    Real.sqrt 3 = x 6 := by
  rw [← (kkt_geometric hk).2.2.2.2.2]
  exact Real.sqrt_sq (rootBox_positive hx 6).le

private theorem anchorAngles_expanded (x : Params) :
    anchorAngles x =
      ![-(2*Real.pi/3)-2*halfAngle x, -(2*Real.pi/3),
        -(2*Real.pi/3)+2*halfAngle x, -(2*halfAngle x),0,
        2*halfAngle x, 2*Real.pi/3-2*halfAngle x,2*Real.pi/3,
        2*Real.pi/3+2*halfAngle x] := by
  funext i
  fin_cases i <;> norm_num [anchorAngles] <;> ring

/-- The nine algebraic anchors are the nine actual circle points in the
claimed cyclic angle order.  Positivity selects both square-root branches. -/
theorem anchors_eq_circle (x : Params) (hk : KKT x) (hx : RootBox x)
    (i : Fin 9) :
    anchors x i = (Real.cos (anchorAngles x i),Real.sin (anchorAngles x i)) := by
  have hh := halfAngle_sin_cos x hk hx
  have hz := kkt_sqrt_three x hk hx
  have hzsq : (x 6)^2 = 3 := (kkt_geometric hk).2.2.2.2.2
  have h0 := (kkt_geometric hk).1
  have hc2 : Real.cos (2*halfAngle x) = (x 4)^2-(x 5)^2 := by
    simp only [Real.cos_two_mul,hh.2]
    nlinarith
  have hs2 : Real.sin (2*halfAngle x) = 2*(x 4)*(x 5) := by
    rw [Real.sin_two_mul,hh.1,hh.2]
    ring
  have hp : 2*Real.pi/3 = Real.pi-Real.pi/3 := by ring
  have hcp : Real.cos (2*Real.pi/3) = -(1:ℝ)/2 := by
    rw [hp,Real.cos_sub,Real.cos_pi,Real.sin_pi,Real.cos_pi_div_three]
    norm_num
  have hsp : Real.sin (2*Real.pi/3) = (x 6)/2 := by
    rw [hp,Real.sin_sub,Real.cos_pi,Real.sin_pi,Real.sin_pi_div_three,hz]
    ring
  rw [anchorAngles_expanded]
  fin_cases i <;> apply Prod.ext
  all_goals
    norm_num [anchors,Real.cos_add,Real.cos_sub,Real.sin_add,Real.sin_sub,
      Real.cos_neg,Real.sin_neg,hcp,hsp,hc2,hs2,hzsq]
  all_goals ring

private theorem sqDist_circle_eq (a b : ℝ) :
    sqDist (Real.cos a,Real.sin a) (Real.cos b,Real.sin b) =
      2*(1-Real.cos (b-a)) := by
  rw [Real.cos_sub]
  unfold sqDist
  nlinarith [Real.sin_sq_add_cos_sq a, Real.sin_sq_add_cos_sq b]

theorem candidate_chords (x : Params) (hk : KKT x) (hx : RootBox x)
    (e : Fin 36) :
    sqDist (stressPosition x (Fin.castAdd 18 (pairIndices e).1))
      (stressPosition x (Fin.castAdd 18 (pairIndices e).2)) =
        2*(1-Real.cos (phase (fun k => (frequency e k : ℝ)) (candidateGaps x))) := by
  simp only [stressPosition_anchor,anchors_eq_circle x hk hx,
    sqDist_circle_eq,candidate_phase_eq_angles]

def anchorSpeed (v : Fin 9 → ℝ) (i : Fin 9) : ℝ :=
  ∑ k, if k.val < i.val then v k else 0

theorem phase_eq_speed_difference (v : Fin 9 → ℝ) (e : Fin 36) :
    phase (fun k => (frequency e k : ℝ)) v =
      anchorSpeed v (pairIndices e).2-anchorSpeed v (pairIndices e).1 := by
  fin_cases e <;> norm_num [phase,frequency,pairIndices,anchorSpeed,
    Fin.sum_univ_succ]

def angularVelocity (x : Params) (v : Fin 9 → ℝ) (i : Fin 27) : Point :=
  if h : i.val < 9 then
    let j : Fin 9 := ⟨i.val,h⟩
    (-(anchorSpeed v j)*(anchors x j).2,
       anchorSpeed v j*(anchors x j).1)
  else (0,0)

theorem angularVelocity_anchor (x : Params) (v : Fin 9 → ℝ) (i : Fin 9) :
    angularVelocity x v (Fin.castAdd 18 i) =
      (-(anchorSpeed v i)*(anchors x i).2,anchorSpeed v i*(anchors x i).1) := by
  simp [angularVelocity]

theorem circle_cross (a b : ℝ) :
    cross (Real.cos a,Real.sin a) (Real.cos b,Real.sin b) = Real.sin (b-a) := by
  rw [Real.sin_sub]
  unfold cross
  ring

theorem pair_velocity_work (a b : Point) (s t : ℝ) :
    dot (vsub a b) (vsub (-s*a.2,s*a.1) (-t*b.2,t*b.1)) =
      (t-s)*cross a b := by
  unfold dot vsub cross
  ring

end
end DiskCovering.N12.Lower.Candidate
