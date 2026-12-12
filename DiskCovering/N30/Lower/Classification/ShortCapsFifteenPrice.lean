module

public import DiskCovering.N30.Lower.Classification.ShortCapsSideFaces
meta import DiskCovering.N30.Lower.Classification.ShortCapsSideFaces

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.ShortCaps
open Root (upperRadius upperRadiusQ)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (cross length sqNorm_nonneg vsub)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.N30.Lower.Classification.ShortSeparator DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open scoped BigOperators
noncomputable section
variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)

def fullRod : RodPrice := ⟨2,1.8657,1.1563⟩
def smallRod : RodPrice := ⟨2,1.8657,1.135⟩

private theorem bills :
    DiskCovering.N30.Lower.Classification.AngleSupport.check 1.8657 0.443 20 0 (1/2)=true ∧
    fullRod.check 18 0 (6/5)=true ∧ smallRod.check 18 0 0.77=true ∧
    1.7*(4*upperRadiusQ^2)≤Price.chordFloor 0.77 := by native_decide

/-- Reduction of the actual separator height when either of the two named rods is
shorter than the full diameter. This is a Gram identity on the three original sites. -/
private theorem lens_gain (a p b : Point) (A : ℝ) (hA : 0<A)
    (M : ℝ) (hM : M≤A) (h₁ : sqDist p a≤M) (h₂ : sqDist p b≤M)
    (hx : 1.7*A≤sqDist a b) :
    0.85*(A-M)+(cross a b-cross a p-cross p b) ≤ Real.sqrt (sqDist a b*(A-sqDist a b/4)) := by
  let x := sqDist a b
  let v := sqDist p a
  let w := sqDist p b
  let t := cross a b-cross a p-cross p b
  let s := Real.sqrt (x*(A-x/4))
  have x0 : 0≤x := sqNorm_nonneg (vsub a b)
  have eq : 4*t^2=2*x*(v+w)-x^2-(v-w)^2 := by dsimp [x,v,w,t,cross,sqDist]; ring
  have hsq : t^2≤x*(M-x/4) := by
    nlinarith only [eq,sq_nonneg (v-w),mul_le_mul_of_nonneg_left h₁ x0,mul_le_mul_of_nonneg_left h₂ x0]
  have major : t^2≤x*(A-x/4) := by nlinarith only [hsq,mul_le_mul_of_nonneg_left hM x0]
  have ssq : s^2=x*(A-x/4) := Real.sq_sqrt ((sq_nonneg t).trans major)
  have s0 : 0≤s := Real.sqrt_nonneg _
  have top : s≤A := by nlinarith only [ssq,sq_nonneg (x-2*A),hA,s0]
  have ht : t≤s := by nlinarith only [ssq,s0,major]
  have H := mul_le_mul_of_nonneg_left (show t+s≤2*A by linarith) (sub_nonneg.mpr ht)
  have K := mul_le_mul_of_nonneg_right hx (sub_nonneg.mpr hM)
  change 0.85*(A-M)+t≤s
  apply (mul_le_mul_iff_right₀ (show 0<2*A by positivity)).mp
  nlinarith only [H,K,ssq,hsq]

private theorem gain_rebate (v : ℝ) :
    0.0145 ≤ 0.85*(4*upperRadius^2-v)+sideRebate v := by
  unfold sideRebate
  have hz := le_max_left (0:ℝ) ((DiskCovering.N30.Lower.Classification.AngleSupport.charge:ℝ)-6.685*upperRadius^2-
    2*(DiskCovering.N30.Lower.Classification.BoundaryFacePrices.coefficient 1.97 5.7:ℝ)*v)
  have hr := le_max_right (0:ℝ) ((DiskCovering.N30.Lower.Classification.AngleSupport.charge:ℝ)-6.685*upperRadius^2-
    2*(DiskCovering.N30.Lower.Classification.BoundaryFacePrices.coefficient 1.97 5.7:ℝ)*v)
  generalize max (0:ℝ) ((DiskCovering.N30.Lower.Classification.AngleSupport.charge:ℝ)-6.685*upperRadius^2-
    2*(DiskCovering.N30.Lower.Classification.BoundaryFacePrices.coefficient 1.97 5.7:ℝ)*v)=t at hz hr ⊢
  norm_num [DiskCovering.N30.Lower.Classification.AngleSupport.charge,upperRadius,upperRadiusQ,DiskCovering.N30.Lower.Classification.BoundaryFacePrices.coefficient] at hz hr ⊢
  linarith only [hz,hr]

/-- The residual side of an actual two-step cap in a fifteen-owner diagram has at
least forty original faces. The longer of its two true rods and the original
residual face touching that rod pay one common price. -/
theorem fifteen_two_price {i : Fin D.B} (P : Bridge D i (path D i 2)) (h15 : D.B=15)
    (hU : D.rho<upperRadius) : 39<(outsideFaces D P).card := by
  let a := point D i 0
  let b := point D i 2
  let p := D.center P.middle
  let d := DiskCovering.Geometry.Basic.SignedAngle.value a b
  let x := sqDist a b
  let A := 4*upperRadius^2
  let v := rodSq D P
  let s := Real.sqrt (x*(A-x/4))
  have U0 : 0<upperRadius := by norm_num [upperRadius,upperRadiusQ]
  have hA : 0<A := by dsimp [A]; positivity
  have ua : sqDist p a≤v := le_max_left _ _
  have ub : sqDist p b≤v := le_max_right _ _
  have hM : v≤A := by
    apply max_le
    · have H := rod D P.left.symm
      change sqDist p a≤(2*D.rho)^2 at H
      dsimp [A]; nlinarith only [H,pow_le_pow_left₀ D.radius_nonneg hU.le 2]
    · have H := rod D P.right
      change sqDist p b≤(2*D.rho)^2 at H
      dsimp [A]; nlinarith only [H,pow_le_pow_left₀ D.radius_nonneg hU.le 2]
  have row (j : ℕ) : (1.8657:ℝ)*DiskCovering.Geometry.Basic.SignedAngle.value (point D i (2+j)) (point D i (2+j+1)) ≤
      cross (point D i (2+j)) (point D i (2+j+1))+0.443 := by
    obtain ⟨hg,hh,h₁,hgeo,hcross⟩ := switch_angle_budget D hU (path D i (2+j))
    have H := (DiskCovering.N30.Lower.Classification.AngleSupport.affine_support bills.1 (by norm_num) (by norm_num) hg hh h₁ hgeo).trans_eq
      (congrArg (fun z : ℝ=>z+(0.443:ℚ)) hcross.symm)
    simpa [point,path_step] using H
  have chain := Finset.sum_le_sum (s:=Finset.range 13) (fun j _=>row j)
  rw [←Finset.mul_sum,Finset.sum_add_distrib] at chain
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at chain
  change 1.8657*arcTurn D i 2 13≤arcCross D i 2 13+(13:ℝ)*0.443 at chain
  rw [remaining_turn D P (by omega : 2+13=D.B) (by decide) hU] at chain
  change 1.8657*(2*Real.pi-d)≤_ at chain
  have dh := endpoint_angle D P hU
  change |d|<6/5 at dh
  have d0 : 0≤d := by
    have H := Finset.sum_le_sum (s:=Finset.range 13) (fun j _=> (le_abs_self _).trans (outer_gap D hU (path D i (2+j))))
    simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at H
    have HH : arcTurn D i 2 13≤(13:ℝ)*0.43964 := by
      unfold arcTurn
      simp only [point,path_step]
      exact_mod_cast H
    rw [remaining_turn D P (by omega : 2+13=D.B) (by decide) hU] at HH
    change 2*Real.pi-d≤_ at HH
    linarith only [HH,Real.pi_gt_d6]
  have footprint' := footprint D P (Or.inl rfl) hU
  have fs : s < (fullRod.loss:ℝ)-(fullRod.slope:ℝ)*d+cross a b := by
    have H := RodPrice.check_sound (w:=fullRod) (p:=a) (q:=b) (r:=upperRadius) 18 bills.2.1
      (by norm_num) (by norm_num) (by simpa using d0) (by norm_num; exact (abs_lt.mp dh).2.le) U0.le le_rfl
      (by norm_num [fullRod]) footprint'
    have hAeq : (2*upperRadius)^2=A := by dsimp [A]; ring
    rw [hAeq] at H
    exact H
  have budget := residual_with_rebate D P (by omega : 2+13=D.B) (by decide) (by omega) hU
  change arcCross D i 2 13+cross a p+cross p b+sideRebate v≤_ at budget
  have low : 1.8657*d-1.142≤cross a p+cross p b+sideRebate v := by
    by_cases h : d≤0.77
    · have H := RodPrice.check_sound (w:=smallRod) (p:=a) (q:=b) (r:=upperRadius) 18 bills.2.2.1
        (by norm_num) (by norm_num) (by simpa using d0) h U0.le le_rfl (by norm_num [smallRod]) footprint'
      have hL := lens_area (r:=upperRadius) (a:=a) (p:=p) (b:=b)
        (show sqDist p a≤(2*upperRadius)^2 by dsimp [A] at hM; nlinarith only [ua,hM])
        (show sqDist p b≤(2*upperRadius)^2 by dsimp [A] at hM; nlinarith only [ub,hM])
      norm_num [smallRod] at H
      have Z : 0≤sideRebate v := le_max_left _ _
      linarith only [H,hL,Z]
    · have far (u : Fin D.B) : 1-upperRadius≤length (D.center (D.boundary.owner u)) :=
        (sub_le_sub_left hU.le 1).trans (boundary_center_far D.covering (D.boundary.owner_boundary u))
      have hx := Price.chord_floor_le (p:=a) (q:=b) (l:=0.77) (by norm_num) (by norm_num)
        (le_of_not_ge h) (abs_lt.mp dh).2.le (far _) (far _)
      have intv : (1.7:ℝ)*A≤(Price.chordFloor 0.77:ℝ) := by
        have hq : ((1.7 * (4 * upperRadiusQ ^ 2) : ℚ) : ℝ) ≤ (Price.chordFloor 0.77 : ℝ) :=
          Rat.cast_le.mpr bills.2.2.2
        norm_num [A, upperRadius] at hq ⊢
        exact hq
      have gain := lens_gain a p b A hA v hM ua ub (intv.trans hx)
      change 0.85*(A-v)+(cross a b-cross a p-cross p b)≤s at gain
      have rebate := gain_rebate v
      change 0.0145≤0.85*(A-v)+sideRebate v at rebate
      norm_num [fullRod] at fs
      linarith only [gain,rebate,fs]
  by_contra! hn
  have top := mul_le_mul_of_nonneg_right (show ((outsideFaces D P).card:ℝ)≤39 by exact_mod_cast hn)
    (by norm_num [DiskCovering.N30.Lower.Classification.AngleSupport.charge,upperRadiusQ] : 0≤(DiskCovering.N30.Lower.Classification.AngleSupport.charge:ℝ))
  have hc : 39*(DiskCovering.N30.Lower.Classification.AngleSupport.charge:ℝ)+13*0.443+1.142 < 1.8657*(2*Real.pi) := by
    norm_num [DiskCovering.N30.Lower.Classification.AngleSupport.charge,upperRadiusQ]; linarith only [Real.pi_gt_d6]
  linarith only [budget,low,hc,chain,top]

/-- Every proper short cap has no nonowner inside it at fifteen owners. -/
theorem fifteen_cap_empty {i : Fin D.B} {k : ℕ} (P : Bridge D i (path D i k))
    (h₀ : 0<k) (hk : k≤11) (h15 : D.B=15) (hN : D.m≤30) (hU : D.rho<upperRadius) :
    insideSites D P=∅ := by
  have limit := twelve_edges D (a:=k) (b:=D.B-k) (by omega) hU P
  have h3 : k≤3 := by omega
  obtain h1|h2|h3' : k=1 ∨ k=2 ∨ k=3 := by omega
  · subst k
    exact Finset.card_eq_zero.mp (one_step_capacity D P)
  all_goals
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x hx
    have cap := one_inside_count D h₀ (by omega) P hx
    have total : (outsideFaces D P).card+(capFaces D P).card=D.faces.card := by
      rw [outsideFaces,Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _),Finset.card_univ]
      exact Fintype.card_coe _
    have euler := (diagram_faces D).2
  · subst k
    have H := fifteen_two_price D P h15 hU
    omega
  · subst k
    have H := outside_faces_count D (l:=12) (by omega) (by decide) (by omega) (by decide) P hU 0 (by decide)
    norm_num [Price.single] at H
    have HH : 38<(outsideFaces D P).card := by exact_mod_cast H
    omega

end
end DiskCovering.N30.Lower.Classification.ShortCaps
