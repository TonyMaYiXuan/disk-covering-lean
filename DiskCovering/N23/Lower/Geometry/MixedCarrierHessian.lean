module

public import DiskCovering.N23.Lower.Geometry.MixedCarrierCapacity
public import DiskCovering.Energy.SupportCapacity.SupportCapacityRadialTwoSevenths

@[expose] public section

/-! Exact algebra behind joint mixed-carrier concavity. The cosine
branch is paid for by the already proved radial curvature T''>2(T')².
No sampled Hessian, matrix search or derivative certificate is used.
-/
namespace DiskCovering.N23.Lower.Geometry.MixedCarrierHessian

noncomputable section

def P (A B : ℝ) : ℝ := 9+A^2-B^2
def Q (A B : ℝ) : ℝ := 9-A^2+B^2
def C (A B : ℝ) : ℝ := A^2+B^2-9
def gramSq (A B : ℝ) : ℝ := 4*A^2*B^2-(C A B)^2
def gram (A B : ℝ) : ℝ := Real.sqrt (gramSq A B)

def firstA (A B G : ℝ) : ℝ := -P A B/(A*G)
def firstB (A B G : ℝ) : ℝ := -Q A B/(B*G)
def secondAA (A B G : ℝ) : ℝ := -C A B/(A^2*G)+2*P A B*Q A B/G^3
def secondBB (A B G : ℝ) : ℝ := -C A B/(B^2*G)+2*P A B*Q A B/G^3
def secondAB (A B G : ℝ) : ℝ := 72*A*B/G^3

def numeratorAA (A B : ℝ) : ℝ :=
  -(C A B+2*P A B*A)*gramSq A B+2*P A B*Q A B*A^2
def numeratorBB (A B : ℝ) : ℝ :=
  -(C A B+2*Q A B*B)*gramSq A B+2*P A B*Q A B*B^2
def paidAA (A B G : ℝ) : ℝ := numeratorAA A B/(A^2*G^3)
def paidBB (A B G : ℝ) : ℝ := numeratorBB A B/(B^2*G^3)

theorem gram_factor (A B : ℝ) :
    gramSq A B=(9-(A-B)^2)*((A+B)^2-9) := by
  unfold gramSq C
  ring

theorem gram_sum_form (A B : ℝ) :
    gramSq A B=18*(A^2+B^2)-81-(A^2-B^2)^2 := by
  unfold gramSq C
  ring

theorem PQ_identity (A B : ℝ) : P A B*Q A B=81-(A^2-B^2)^2 := by
  unfold P Q
  ring

theorem gram_add_P_sq (A B : ℝ) : gramSq A B+(P A B)^2=36*A^2 := by
  unfold gramSq C P
  ring

theorem gram_add_Q_sq (A B : ℝ) : gramSq A B+(Q A B)^2=36*B^2 := by
  unfold gramSq C Q
  ring

private theorem branch_bounds {A B : ℝ} (hA : 3≤A) (hAu : A≤4)
    (hB : 2≤B) (hBA : B≤A) (hQ : 0≤Q A B) :
    0<P A B ∧ 0≤P A B*Q A B ∧ 13≤A^2+B^2 ∧
      72≤gramSq A B ∧ A*Q A B≤36 ∧ 0<C A B := by
  have hA0 : 0≤A := by linarith only [hA]
  have hB0 : 0≤B := by linarith only [hB]
  have hw0 : 0≤A^2-B^2 := by nlinarith only [hBA,hA0,hB0]
  have hw9 : A^2-B^2≤9 := by dsimp only [Q] at hQ;linarith only [hQ]
  have hq9 : Q A B≤9 := by dsimp only [Q];linarith only [hw0]
  have hp : 0<P A B := by dsimp only [P];linarith only [hw0]
  have hs : 13≤A^2+B^2 := by nlinarith only [hA,hB]
  have hw2 : (A^2-B^2)^2≤81 := by nlinarith only [hw0,hw9]
  have hd : 72≤gramSq A B := by rw [gram_sum_form];linarith only [hs,hw2]
  have haq : A*Q A B≤36 := by
    calc
      A*Q A B≤4*9 := mul_le_mul hAu hq9 hQ (by norm_num)
      _=36 := by norm_num
  exact ⟨hp,mul_nonneg hp.le hQ,hs,hd,haq,by dsimp only [C];linarith only [hs]⟩

theorem cosine_gram_pos {A B : ℝ} (hA : 3≤A) (hAu : A≤4)
    (hB : 2≤B) (hBA : B≤A) (hQ : 0≤Q A B) : 0<gram A B := by
  apply Real.sqrt_pos.mpr
  have h := branch_bounds hA hAu hB hBA hQ
  linarith only [h.2.2.2.1]

theorem paidAA_negative {A B G : ℝ} (hA : 3≤A) (hAu : A≤4)
    (hB : 2≤B) (hBA : B≤A) (hQ : 0≤Q A B) (hG : 0<G) :
    paidAA A B G<0 := by
  obtain ⟨hp,_,_,hd,haq,hc⟩ := branch_bounds hA hAu hB hBA hQ
  have hA0 : 0<A := by linarith only [hA]
  have hd0 : 0<gramSq A B := by linarith only [hd]
  have hdq : 0<gramSq A B-A*Q A B := by linarith only [hd,haq]
  have h₁ := mul_pos hc hd0
  have h₂ := mul_pos (mul_pos (by positivity : 0<2*P A B) hA0) hdq
  have hn : numeratorAA A B<0 := by
    have hi : numeratorAA A B=
        -C A B*gramSq A B-2*P A B*A*(gramSq A B-A*Q A B) := by
      unfold numeratorAA
      ring
    rw [hi]
    linarith only [h₁,h₂]
  exact div_neg_of_neg_of_pos hn (by positivity)

/-- This is the polynomial numerator of the determinant after the
positive factor (A+B)²-9 has been cleared. It avoids any choice of
square-root normalization or numerical matrix evaluation. -/
def determinantNumerator (A B : ℝ) : ℝ :=
  (P A B*Q A B-36*(A^2+B^2)+
      2*(A+B)*C A B*(9+(A-B)^2)+4*P A B*Q A B*A*B)*((A+B)^2-9)-
    4*P A B*Q A B*A*B*(A+B)

theorem determinant_polynomial_identity (A B : ℝ) :
    (numeratorAA A B*numeratorBB A B-72^2*A^4*B^4)*((A+B)^2-9)=
      determinantNumerator A B*(gramSq A B)^2 := by
  unfold numeratorAA numeratorBB determinantNumerator gramSq P Q C
  ring

private theorem determinant_lower_nonneg {A B : ℝ} (hA : 3≤A)
    (hB : 2≤B) (hBA : B≤A) (hPQ : 0≤P A B*Q A B) :
    0≤P A B*Q A B*(1+11*A*B/4)+54*(A^2+B^2)-810 := by
  have hA0 : 0≤A := by linarith only [hA]
  have hB0 : 0≤B := by linarith only [hB]
  have hAB : 6≤A*B := by nlinarith only [hA,hB,mul_nonneg (by linarith : 0≤A-3) (by linarith : 0≤B-2)]
  have hs : 13≤A^2+B^2 := by nlinarith only [hA,hB]
  by_cases hs15 : 15≤A^2+B^2
  · have hm := mul_nonneg hPQ (show 0≤1+11*A*B/4 by nlinarith only [hAB])
    linarith only [hm,hs15]
  · have hw0 : 0≤A^2-B^2 := by nlinarith only [hBA,hA0,hB0]
    have hw7 : A^2-B^2≤7 := by nlinarith only [hB,hs15]
    have hp32 : 32≤P A B*Q A B := by
      rw [PQ_identity]
      nlinarith only [hw0,hw7]
    have hm : 560≤P A B*Q A B*(1+11*A*B/4) := by
      calc
        560=32*(1+11*6/4) := by norm_num
        _≤P A B*Q A B*(1+11*A*B/4) := by
          apply mul_le_mul hp32
          · nlinarith only [hAB]
          · norm_num
          · exact hPQ
    linarith only [hm,hs]

theorem determinantNumerator_nonneg {A B : ℝ} (hA : 3≤A) (hAu : A≤4)
    (hB : 2≤B) (hBA : B≤A) (hQ : 0≤Q A B) :
    0≤determinantNumerator A B := by
  obtain ⟨_,hpq,hs,_,_,hc⟩ := branch_bounds hA hAu hB hBA hQ
  have hL : 5≤A+B := by linarith only [hA,hB]
  have hL0 : 0≤A+B := by linarith only [hL]
  have hden : 0<(A+B)^2-9 := by nlinarith only [hL]
  have hratio : 0≤5*((A+B)^2-9)-16*(A+B) := by
    have h := mul_nonneg (show 0≤A+B-5 by linarith only [hL])
      (show 0≤5*(A+B)+9 by linarith only [hL])
    nlinarith only [h]
  have hterm : 90*C A B≤2*(A+B)*C A B*(9+(A-B)^2) := by
    have h₁ := mul_le_mul_of_nonneg_right hL hc.le
    have h₂ := mul_le_mul_of_nonneg_left
      (show (9 : ℝ)≤9+(A-B)^2 by nlinarith only [sq_nonneg (A-B)])
      (show 0≤2*(A+B)*C A B by positivity)
    nlinarith only [h₁,h₂]
  have hx := mul_nonneg
    (show 0≤2*(A+B)*C A B*(9+(A-B)^2)-90*C A B by linarith only [hterm]) hden.le
  have hy := mul_nonneg
    (show 0≤P A B*Q A B*A*B/4 by
      exact div_nonneg (mul_nonneg (mul_nonneg hpq (by linarith only [hA]))
        (by linarith only [hB])) (by norm_num)) hratio
  have hz := mul_nonneg (determinant_lower_nonneg hA hB hBA hpq) hden.le
  have hid : determinantNumerator A B=
      (P A B*Q A B*(1+11*A*B/4)+54*(A^2+B^2)-810)*((A+B)^2-9)+
      (2*(A+B)*C A B*(9+(A-B)^2)-90*C A B)*((A+B)^2-9)+
      (P A B*Q A B*A*B/4)*(5*((A+B)^2-9)-16*(A+B)) := by
    unfold determinantNumerator C
    ring
  rw [hid]
  linarith only [hx,hy,hz]

theorem paid_determinant_nonneg {A B G : ℝ} (hA : 3≤A) (hAu : A≤4)
    (hB : 2≤B) (hBA : B≤A) (hQ : 0≤Q A B) (hG : 0<G) :
    0≤paidAA A B G*paidBB A B G-(secondAB A B G)^2 := by
  have hA0 : 0<A := by linarith only [hA]
  have hB0 : 0<B := by linarith only [hB]
  have hL : 5≤A+B := by linarith only [hA,hB]
  have hden : 0<(A+B)^2-9 := by nlinarith only [hL]
  have hn : 0≤numeratorAA A B*numeratorBB A B-72^2*A^4*B^4 := by
    have hm := mul_nonneg (determinantNumerator_nonneg hA hAu hB hBA hQ)
      (sq_nonneg (gramSq A B))
    rw [←determinant_polynomial_identity] at hm
    exact nonneg_of_mul_nonneg_left hm hden
  have hid : paidAA A B G*paidBB A B G-(secondAB A B G)^2=
      (numeratorAA A B*numeratorBB A B-72^2*A^4*B^4)/(A^2*B^2*G^6) := by
    unfold paidAA paidBB secondAB
    field_simp [hA0.ne',hB0.ne',hG.ne']
  rw [hid]
  exact div_nonneg hn (by positivity)

theorem paid_quadratic_nonpos {A B G : ℝ} (hA : 3≤A) (hAu : A≤4)
    (hB : 2≤B) (hBA : B≤A) (hQ : 0≤Q A B) (hG : 0<G)
    (x y : ℝ) :
    paidAA A B G*x^2+2*secondAB A B G*x*y+paidBB A B G*y^2≤0 := by
  have hm := paidAA_negative hA hAu hB hBA hQ hG
  have hd := paid_determinant_nonneg hA hAu hB hBA hQ hG
  have hsq := sq_nonneg (paidAA A B G*x+secondAB A B G*y)
  have hp := mul_nonneg hd (sq_nonneg y)
  have hid : paidAA A B G*
      (paidAA A B G*x^2+2*secondAB A B G*x*y+paidBB A B G*y^2)=
      (paidAA A B G*x+secondAB A B G*y)^2+
        (paidAA A B G*paidBB A B G-(secondAB A B G)^2)*y^2 := by ring
  have hprod : 0≤paidAA A B G*
      (paidAA A B G*x^2+2*secondAB A B G*x*y+paidBB A B G*y^2) := by
    rw [hid]
    exact add_nonneg hsq hp
  nlinarith only [hm,hprod]

theorem paidAA_eq {A B G : ℝ} (hA : A≠0) (hG : G≠0)
    (hG2 : G^2=gramSq A B) :
    secondAA A B G+2*firstA A B G=paidAA A B G := by
  calc
    _=(-(C A B+2*P A B*A)*G^2+2*P A B*Q A B*A^2)/(A^2*G^3) := by
      unfold secondAA firstA
      field_simp [hA,hG]; ring
    _=paidAA A B G := by rw [hG2];rfl

theorem paidBB_eq {A B G : ℝ} (hB : B≠0) (hG : G≠0)
    (hG2 : G^2=gramSq A B) :
    secondBB A B G+2*firstB A B G=paidBB A B G := by
  calc
    _=(-(C A B+2*Q A B*B)*G^2+2*P A B*Q A B*B^2)/(B^2*G^3) := by
      unfold secondBB firstB
      field_simp [hB,hG]; ring
    _=paidBB A B G := by rw [hG2];rfl

/-- Actual chain-rule form. Curvature bounds are supplied by the
radial function itself in the continuous consumer, not by a record. -/
theorem composite_second_nonpos {A B G x y xx yy : ℝ}
    (hA : 3≤A) (hAu : A≤4) (hB : 2≤B) (hBA : B≤A)
    (hQ : 0≤Q A B) (hG : 0<G) (hG2 : G^2=gramSq A B)
    (hxx : 2*x^2≤xx) (hyy : 2*y^2≤yy) :
    secondAA A B G*x^2+2*secondAB A B G*x*y+secondBB A B G*y^2+
      firstA A B G*xx+firstB A B G*yy≤0 := by
  have hA0 : 0<A := by linarith only [hA]
  have hB0 : 0<B := by linarith only [hB]
  have hp := (branch_bounds hA hAu hB hBA hQ).1
  have hfa : firstA A B G≤0 := div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hp.le) (by positivity)
  have hfb : firstB A B G≤0 := div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hQ) (by positivity)
  have hx := mul_le_mul_of_nonpos_left hxx hfa
  have hy := mul_le_mul_of_nonpos_left hyy hfb
  have hm := paid_quadratic_nonpos hA hAu hB hBA hQ hG x y
  rw [←paidAA_eq hA0.ne' hG.ne' hG2,←paidBB_eq hB0.ne' hG.ne' hG2] at hm
  nlinarith only [hx,hy,hm]

def rayFirst (A H : ℝ) : ℝ := -3/(A*H)
def raySecond (A H : ℝ) : ℝ := 3*(2*A^2-9)/(A^2*H^3)

theorem ray_paid_nonpos {A H : ℝ} (hA : 3≤A) (hA2 : 13≤A^2)
    (hH : 0<H) (hH2 : H^2=A^2-9) : raySecond A H+2*rayFirst A H≤0 := by
  have hA0 : 0<A := by linarith only [hA]
  have hprod := mul_nonneg (show 0≤A-3 by linarith only [hA])
    (show 0≤A^2-9 by linarith only [hA2])
  have hn : 3*(2*A^2-9)-6*A*(A^2-9)≤0 := by nlinarith only [hprod,hA2]
  have hid : raySecond A H+2*rayFirst A H=
      (3*(2*A^2-9)-6*A*H^2)/(A^2*H^3) := by
    unfold rayFirst raySecond
    field_simp [hA0.ne',hH.ne']; ring
  rw [hid,hH2]
  exact div_nonpos_of_nonpos_of_nonneg hn (by positivity)

theorem ray_composite_second_nonpos {A H x xx : ℝ}
    (hA : 3≤A) (hA2 : 13≤A^2) (hH : 0<H) (hH2 : H^2=A^2-9)
    (hxx : 2*x^2≤xx) : raySecond A H*x^2+rayFirst A H*xx≤0 := by
  have hA0 : 0<A := by linarith only [hA]
  have hf : rayFirst A H≤0 :=
    div_nonpos_of_nonpos_of_nonneg (by norm_num) (mul_nonneg hA0.le hH.le)
  have hm := mul_nonpos_of_nonpos_of_nonneg (ray_paid_nonpos hA hA2 hH hH2) (sq_nonneg x)
  have hc := mul_le_mul_of_nonpos_left hxx hf
  nlinarith only [hm,hc]

end
end DiskCovering.N23.Lower.Geometry.MixedCarrierHessian
