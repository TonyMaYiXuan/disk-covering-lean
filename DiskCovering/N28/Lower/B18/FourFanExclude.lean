module

public import DiskCovering.N28.Lower.B18.FourFanCutPrice
public import DiskCovering.N28.Lower.B18.FourFanEndpointPrice
public import DiskCovering.Geometry.Basic.PrincipalAngleLift

@[expose] public section

namespace DiskCovering.N28.Lower.B18.FourFaceFan
open Root (upperRadius upperRadiusQ)
open Geometry.Basic (cross length)

open Classification.ActualCentral Classification.OwnerJensen
open Geometry.UnitDiskVoronoi Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open Minimality.OwnerEdgeTax
open Geometry.Rod.TwoLayerBoundaryCount Geometry.Wheel.PolarChordDistance
open scoped Classical BigOperators
noncomputable section

variable {c : Fin 28 → Point} {r : ℝ} {C : BoundaryCycle c}

private theorem next_iterate_eq (j : Fin C.count) (k : ℕ) :
    (C.next^[k] j).val = (j.val+k)%C.count := by
  have step : C.next = (finRotate C.count : Fin C.count → Fin C.count) :=
    funext (fun i => Fin.ext (Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val i).symm)
  rw [step,Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_iterate_val]

private theorem sum_circular (h18 : C.count = 18) (j : Fin C.count) (w : Fin C.count → ℝ) :
    (∑ k ∈ Finset.range 18, w (C.next^[k] j)) = ∑ i, w i := by
  let _ : NeZero C.count := ⟨by omega⟩
  have h (i : Fin C.count) : C.next^[i.val] j = Equiv.addLeft j i := by
    apply Fin.ext
    rw [next_iterate_eq]
    rfl
  calc
    _ = ∑ k ∈ Finset.range C.count,w (C.next^[k] j) := by
      exact congrArg (fun m => ∑ k ∈ Finset.range m, w (C.next^[k] j)) h18.symm
    _ = ∑ i : Fin C.count,w (Equiv.addLeft j i) := by simp only [←Fin.sum_univ_eq_sum_range,h]
    _ = _ := Equiv.sum_comp (Equiv.addLeft j) w

private def O (j : Fin C.count) (k : ℕ) : Point :=
  scaled upperRadius (c (C.owner (C.next^[k] j)))

private def D (j : Fin C.count) : ℝ := ∑ k ∈ Finset.range 4, delta C (C.next^[k] j)

private theorem lower_radius (hn : NormalizedCover c upperRadius) (j : Fin C.count) (k : ℕ) :
    (upperRadius⁻¹ - 1) ≤ length (O j k) := by
  have h0 : (0:ℝ) < upperRadius := by norm_num [upperRadius,upperRadiusQ]
  have p := boundary_center_far hn.covering (C.owner_boundary (C.next^[k] j))
  unfold O scaled
  rw [Geometry.Basic.OrthogonalPhase.scale_length (inv_nonneg.mpr h0.le)]
  have he := mul_le_mul_of_nonneg_left p (inv_nonneg.mpr h0.le)
  have e : upperRadius⁻¹*(1-upperRadius) = upperRadius⁻¹-1 := by field_simp [h0.ne']
  rwa [e] at he

private theorem geometry (hn : NormalizedCover c upperRadius) (j : Fin C.count)
    (hz : sqDist (O j 0) (O j 4) ≤ 16) :
    let P := length (O j 0)*length (O j 4)
    294/25 ≤ P ∧ D j ∈ Set.Icc (0:ℝ) (5/4) ∧ 4*P*Real.sin (D j/2)^2 ≤ sqDist (O j 0) (O j 4) ∧
      cross (O j 0) (O j 4) = P*Real.sin (D j) := by
  let P := length (O j 0)*length (O j 4)
  have hU : 0 < upperRadius := by norm_num [upperRadius,upperRadiusQ]
  have hh : upperRadius < 1/2 := by norm_num [upperRadius,upperRadiusQ]
  have hM : 0 < upperRadius⁻¹ - 1 := by norm_num [upperRadius,upperRadiusQ]
  have lens0 (k : ℕ) : 0 < length (O j k) := hM.trans_le (lower_radius hn j k)
  have hP : (294/25:ℝ) ≤ P := by
    have hprod := mul_le_mul (lower_radius hn j 0) (lower_radius hn j 4) hM.le (lens0 0).le
    apply le_trans _ hprod
    norm_num [upperRadius,upperRadiusQ]
  change _ ≤ P ∧ _
  have step (k : ℕ) :
      2*Real.pi*Geometry.Basic.SignedAngle.turn (O j k) (O j (k+1)) = delta C (C.next^[k] j) := by
    unfold O scaled delta edgeTurn
    rw [Geometry.Basic.OrthogonalPhase.scale_turn (inv_pos.mpr hU),Function.iterate_succ_apply']
  let L : Geometry.Basic.PrincipalAngleLift.Lift (O j) 4 := Geometry.Basic.PrincipalAngleLift.actual (O j) (fun k _ => lens0 k)
  have hd : D j = 2*Real.pi*(L.angle 4-L.angle 0) := by
    rw [L.total,Geometry.Basic.PrincipalAngleLift.prefix,Finset.mul_sum,D]
    exact Finset.sum_congr rfl (fun k _ => (step k).symm)
  have reps₁ := L.polar 0 (by omega)
  have reps₂ := L.polar 4 (by omega)
  have hphase : Real.cos (D j) = Real.cos (2*Real.pi*L.angle 4-2*Real.pi*L.angle 0) := by
    rw [hd,mul_sub]
  have hdist := sqDist_polar_halfangle reps₁ reps₂ hphase
  have lower : 4*P*Real.sin (D j/2)^2 ≤ sqDist (O j 0) (O j 4) := by
    rw [hdist]
    have hp0 : 0 ≤ 1-(Real.sin (D j/2))^2 := by
      linarith only [Real.sin_sq_add_cos_sq (D j/2),sq_nonneg (Real.cos (D j/2))]
    nlinarith only [mul_nonneg hp0 (sq_nonneg (length (O j 0)-length (O j 4)))]
  refine ⟨hP,?_,lower,?_⟩
  · have hpos (k : ℕ) : 0 ≤ delta C (C.next^[k] j) := by
      unfold delta
      exact mul_nonneg (by positivity) (Classification.OwnerPositive.turn_pos C hn hh _).le
    have hs : Real.arcsin upperRadius < 1/4 := by
      apply (Real.arcsin_lt_iff_lt_sin (by norm_num [upperRadius,upperRadiusQ])
        (by constructor <;> linarith [Real.pi_gt_three])).mpr
      have hs := Real.sin_ge_sub_cube (show 0 ≤ (1/4:ℝ) by norm_num)
      norm_num [upperRadius,upperRadiusQ] at hs ⊢
      linarith only [hs]
    have hcap (k : ℕ) : delta C (C.next^[k] j) ≤ 1/2 := by
      have hh' := (edge_domain C hn hU hh (C.next^[k] j)).2
      change _ ≤ Real.arcsin upperRadius/Real.pi at hh'
      unfold delta
      apply le_trans (mul_le_mul_of_nonneg_left hh' (by positivity))
      rw [show 2*Real.pi*(Real.arcsin upperRadius/Real.pi)=2*Real.arcsin upperRadius by
        field_simp [Real.pi_ne_zero]]
      linarith only [hs]
    have hD0 : 0 ≤ D j := Finset.sum_nonneg (fun k _ => hpos k)
    have hD2 : D j ≤ 2 := by
      calc
        _ ≤ ∑ _k ∈ Finset.range 4, (1/2:ℝ) := Finset.sum_le_sum (fun k _ => hcap k)
        _ = _ := by norm_num
    refine ⟨hD0,?_⟩
    by_contra! hbig
    have hsin := Real.sin_le_sin_of_le_of_le_pi_div_two
      (by linarith only [Real.pi_pos] : -(Real.pi/2) ≤ 5/8)
      (by linarith only [hD2,Real.pi_gt_three] : D j/2 ≤ Real.pi/2)
      (by linarith only [hbig] : (5/8:ℝ) ≤ D j/2)
    have low : (73/125:ℝ) ≤ Real.sin (D j/2) := by
      have hh := Real.sin_ge_sub_cube (show 0 ≤ (5/8:ℝ) by norm_num)
      norm_num at hh
      linarith only [hsin,hh]
    have hsq : (73/125:ℝ)^2 ≤ Real.sin (D j/2)^2 :=
      pow_le_pow_left₀ (by norm_num) low 2
    have hmul := mul_le_mul hP hsq (sq_nonneg (73/125:ℝ)) (by positivity : 0 ≤ P)
    norm_num at hmul
    linarith only [hz,lower,hmul]
  · calc
      _ = cross (polarPoint (length (O j 0)) (2*Real.pi*L.angle 0))
          (polarPoint (length (O j 4)) (2*Real.pi*L.angle 4)) := congrArg₂ cross reps₁ reps₂
      _ = _ := by rw [hd,mul_sub]; simp only [polarPoint,cross,Real.sin_sub]; ring

private theorem complement_payment (hn : NormalizedCover c upperRadius) (h18 : C.count = 18)
    (j : Fin C.count) :
    (389/50)*(2*Real.pi-D j)-14/5+endpointCredit (O j 0)+endpointCredit (O j 4) ≤
      ∑ k ∈ Finset.range 14, edgePrice upperRadius (c (C.owner (C.next^[k+4] j)))
        (c (C.owner (C.next^[k+4+1] j))) := by
  have hhalf : upperRadius < 1/2 := by norm_num [upperRadius,upperRadiusQ]
  let δ (k : ℕ) := delta C (C.next^[k] j)
  let E (k : ℕ) := edgePrice upperRadius
    (c (C.owner (C.next^[k] j))) (c (C.owner (C.next^[k+1] j)))
  let bonus (k : ℕ) := if k=0 then endpointCredit (O j 4) else if k=13 then endpointCredit (O j 0) else 0
  have hz : C.next^[18] j = j := by
    apply Fin.ext
    rw [next_iterate_eq,←h18,Nat.add_mod_right,Nat.mod_eq_of_lt j.isLt]
  have supports (k : ℕ) (_hk : k ∈ Finset.range 14) :
      (389/50)*δ (k+4)-1/5+bonus k ≤ E (k+4) := by
    by_cases h0 : k=0
    · subst k
      have hnext := Function.iterate_succ_apply' C.next 4 j
      simpa [bonus,δ,E,O,hnext] using (edge_endpoint C hn (C.next^[4] j) false)
    · by_cases h13 : k=13
      · subst k
        have hnext : C.next (C.next^[17] j) = j :=
          (Function.iterate_succ_apply' C.next 17 j).symm.trans hz
        have bound := edge_endpoint C hn (C.next^[17] j) true
        change (389/50)*δ 17-1/5+
            endpointCredit (scaled upperRadius (c (C.owner (C.next (C.next^[17] j))))) ≤
          edgePrice upperRadius (c (C.owner (C.next^[17] j))) (c (C.owner (C.next (C.next^[17] j)))) at bound
        rw [hnext] at bound
        change (389/50)*δ 17-1/5+endpointCredit (O j 0) ≤
          edgePrice upperRadius (c (C.owner (C.next^[17] j))) (c (C.owner (C.next^[18] j)))
        rw [hz]
        exact bound
      · have e := edge_support C hn (C.next^[k+4] j)
        simpa only [bonus,ite_eq_right h0,ite_eq_right h13,δ,E,add_zero,Function.iterate_succ_apply'] using e
  have turns : (∑ k ∈ Finset.range 14, δ (k+4)) = 2*Real.pi-D j := by
    have s := sum_circular h18 j (delta C)
    have hw := Geometry.Radial.BoundaryCenterWinding.boundary_centers_turn_one C hn hhalf
    have one : ∑ i, delta C i = 2*Real.pi := by simp only [delta,←Finset.mul_sum,edgeTurn,hw,mul_one]
    rw [one,Finset.sum_range_add δ 4 14] at s
    simp only [Nat.add_comm 4] at s
    change (∑ k ∈ Finset.range 4,δ k)+(∑ k ∈ Finset.range 14,δ (k+4)) = _ at s
    change _ = 2*Real.pi-(∑ k ∈ Finset.range 4,δ k)
    linarith only [s]
  have bonuses : (∑ k ∈ Finset.range 14, bonus k) = endpointCredit (O j 0)+endpointCredit (O j 4) := by
    simp only [bonus,Finset.sum_range_succ,Finset.sum_range_zero]
    norm_num
    ring
  have hs := Finset.sum_le_sum supports
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,turns,bonuses] at hs
  norm_num at hs
  linarith only [hs]

/-- In the actual B18 diagram with no owner-only face, every original
advancing shell fan has at most three faces. -/
theorem advance_le_three (A : Frame c r C) (hn : NormalizedCover c upperRadius)
    (h18 : C.count = 18) (ho : IsEmpty (OwnerFace c)) (i : Fin A.rim.size) :
    A.advance i ≤ 3 := by
  by_contra! long
  obtain ⟨j,budget,ha,hb⟩ := outside_budget A hn h18 ho i (by omega)
  let S := scaled upperRadius (c (A.rim.vertex i))
  let P := length (O j 0)*length (O j 4)
  have ha' : sqDist (O j 0) S ≤ 4 := ha
  have hb' : sqDist (O j 4) S ≤ 4 := hb
  obtain ⟨hZ,lower⟩ := cutArea_lower ha' hb'
  obtain ⟨hP,hD,hZmin,he⟩ := geometry hn j hZ
  have pay := complement_payment hn h18 j
  have cred := credits_lower
    ((show 0 < upperRadius⁻¹ - 1 by norm_num [upperRadius,upperRadiusQ]).trans_le (lower_radius hn j 0))
    ((show 0 < upperRadius⁻¹ - 1 by norm_num [upperRadius,upperRadiusQ]).trans_le (lower_radius hn j 4))
  have cut := cut_price hP hD hZmin hZ
  rw [he] at lower
  change _ + (cross (O j 0) S + cross S (O j 4))/2 ≤ _ at budget
  linarith only [budget,lower,pay,cred,cut]

end
end DiskCovering.N28.Lower.B18.FourFaceFan
