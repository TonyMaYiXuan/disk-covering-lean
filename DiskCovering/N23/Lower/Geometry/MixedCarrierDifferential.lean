module

public import DiskCovering.N23.Lower.Geometry.MixedCarrierHessian
public import DiskCovering.N23.Lower.Energy.TwoBranchConcavity

@[expose] public section

/-! Actual derivatives and seam matching for the two mixed-carrier
angle formulas. Both candidate formulas are smooth throughout the
radial rectangle, including the other branch. Only their curvature
signs depend on the branch. This is what permits the Dini gluing lemma.
-/
namespace DiskCovering.N23.Lower.Geometry.MixedCarrierDifferential

open DiskCovering.N23.Lower.Geometry.MixedCarrierHessian
noncomputable section

def cosine (A B : ℝ) : ℝ := C A B/(2*A*B)
def cosineAngle (A B : ℝ) : ℝ := Real.arccos (cosine A B)
def rayRoot (A : ℝ) : ℝ := Real.sqrt (A^2-9)
def rayAngle (A : ℝ) : ℝ := Real.arcsin (3/A)
def safeAngle (A B : ℝ) : ℝ := if 0≤Q A B then cosineAngle A B else rayAngle A

def Rect (A B : ℝ) : Prop := 3<A ∧ A<4 ∧ 2<B ∧ B<3

theorem rect_pos {A B : ℝ} (h : Rect A B) : 0<A ∧ 0<B ∧ B<A := by
  exact ⟨by linarith only [h.1],by linarith only [h.2.2.1],by linarith only [h.1,h.2.2.2]⟩

theorem gramSq_pos {A B : ℝ} (h : Rect A B) : 0<gramSq A B := by
  have hd : 0<A-B ∧ A-B<2 := by constructor <;> linarith only [h.1,h.2.1,h.2.2.1,h.2.2.2]
  have hs : 5<A+B := by linarith only [h.1,h.2.2.1]
  rw [gram_factor]
  apply mul_pos <;> nlinarith only [hd.1,hd.2,hs]

theorem gram_pos {A B : ℝ} (h : Rect A B) : 0<gram A B :=
  Real.sqrt_pos.mpr (gramSq_pos h)

theorem gram_sq {A B : ℝ} (h : Rect A B) : (gram A B)^2=gramSq A B :=
  Real.sq_sqrt (gramSq_pos h).le

theorem cosine_mem {A B : ℝ} (h : Rect A B) : cosine A B∈Set.Ioo (0 : ℝ) 1 := by
  obtain ⟨hA,hB,hBA⟩ := rect_pos h
  have hc : 0<C A B := by unfold C;nlinarith only [h.1,h.2.2.1]
  have hd : 0<A-B ∧ A-B<2 := by constructor <;> linarith only [h.1,h.2.1,h.2.2.1,h.2.2.2]
  refine ⟨div_pos hc (by positivity),?_⟩
  apply (div_lt_one (by positivity : 0<2*A*B)).mpr
  unfold C
  nlinarith only [hd.1,hd.2]

theorem cosine_root {A B : ℝ} (h : Rect A B) :
    Real.sqrt (1-(cosine A B)^2)=gram A B/(2*A*B) := by
  obtain ⟨hA,hB,_⟩ := rect_pos h
  have hsq : (gram A B/(2*A*B))^2=1-(cosine A B)^2 := by
    unfold cosine
    field_simp [hA.ne',hB.ne']
    have hg := gram_sq h
    unfold gramSq at hg
    nlinarith only [hg]
  rw [←hsq,Real.sqrt_sq (div_nonneg (gram_pos h).le (by positivity))]

theorem hasDerivAt_cosine {a b : ℝ→ℝ} {t da db : ℝ}
    (ha : HasDerivAt a da t) (hb : HasDerivAt b db t) (h : Rect (a t) (b t)) :
    HasDerivAt (fun z=>cosine (a z) (b z))
      (P (a t) (b t)/(2*(a t)^2*b t)*da+
        Q (a t) (b t)/(2*a t*(b t)^2)*db) t := by
  obtain ⟨hA,hB,_⟩ := rect_pos h
  have hc := (((ha.fun_pow 2).fun_add (hb.fun_pow 2)).sub_const 9).fun_div
    ((ha.const_mul 2).fun_mul hb) (by positivity : 2*a t*b t≠0)
  convert hc using 1
  · rfl
  · unfold P Q
    field_simp [hA.ne',hB.ne']
    ring

theorem hasDerivAt_gram {a b : ℝ→ℝ} {t da db : ℝ}
    (ha : HasDerivAt a da t) (hb : HasDerivAt b db t) (h : Rect (a t) (b t)) :
    HasDerivAt (fun z=>gram (a z) (b z))
      ((2*a t*Q (a t) (b t)*da+2*b t*P (a t) (b t)*db)/gram (a t) (b t)) t := by
  have hc := (((ha.fun_pow 2).const_mul 4).fun_mul (hb.fun_pow 2)).fun_sub
    ((((ha.fun_pow 2).fun_add (hb.fun_pow 2)).sub_const 9).fun_pow 2)
  change HasDerivAt (fun z => gramSq (a z) (b z)) _ t at hc
  have hg := hc.sqrt (gramSq_pos h).ne'
  convert hg using 1
  · rfl
  · change _=(_)/(2*gram (a t) (b t))
    unfold P Q
    field_simp [(gram_pos h).ne']
    ring

theorem hasDerivAt_cosineAngle {a b : ℝ→ℝ} {t da db : ℝ}
    (ha : HasDerivAt a da t) (hb : HasDerivAt b db t) (h : Rect (a t) (b t)) :
    HasDerivAt (fun z=>cosineAngle (a z) (b z))
      (firstA (a t) (b t) (gram (a t) (b t))*da+
        firstB (a t) (b t) (gram (a t) (b t))*db) t := by
  obtain ⟨hA,hB,_⟩ := rect_pos h
  have hc := cosine_mem h
  have hd := (Real.hasDerivAt_arccos (by linarith only [hc.1] : cosine (a t) (b t)≠-1)
    (ne_of_lt hc.2)).comp t (hasDerivAt_cosine ha hb h)
  convert hd using 1
  · rfl
  · rw [cosine_root h]
    unfold firstA firstB
    field_simp [hA.ne',hB.ne',(gram_pos h).ne']
    ring

theorem hasDerivAt_firstA {a b : ℝ→ℝ} {t da db : ℝ}
    (ha : HasDerivAt a da t) (hb : HasDerivAt b db t) (h : Rect (a t) (b t)) :
    HasDerivAt (fun z=>firstA (a z) (b z) (gram (a z) (b z)))
      (secondAA (a t) (b t) (gram (a t) (b t))*da+
        secondAB (a t) (b t) (gram (a t) (b t))*db) t := by
  obtain ⟨hA,hB,_⟩ := rect_pos h
  have hG := gram_pos h
  have hg := hasDerivAt_gram ha hb h
  have hp := ((ha.fun_pow 2).const_add 9).fun_sub (hb.fun_pow 2)
  have hd := hp.fun_neg.fun_div (ha.fun_mul hg) (by positivity : a t*gram (a t) (b t)≠0)
  have hGP : (gram (a t) (b t))^2+(P (a t) (b t))^2=36*(a t)^2 := by
    rw [gram_sq h]
    exact gram_add_P_sq _ _
  convert hd using 1
  · rfl
  · symm
    calc
      _= ((-C (a t) (b t)*(gram (a t) (b t))^2+
            2*P (a t) (b t)*Q (a t) (b t)*(a t)^2)*da+
          2*a t*b t*((gram (a t) (b t))^2+(P (a t) (b t))^2)*db)/
            ((a t)^2*(gram (a t) (b t))^3) := by
        unfold P Q C
        field_simp [hA.ne',hG.ne']
        ring
      _=secondAA (a t) (b t) (gram (a t) (b t))*da+
          secondAB (a t) (b t) (gram (a t) (b t))*db := by
        rw [hGP]
        unfold secondAA secondAB
        field_simp [hA.ne',hG.ne']
        ring

theorem hasDerivAt_firstB {a b : ℝ→ℝ} {t da db : ℝ}
    (ha : HasDerivAt a da t) (hb : HasDerivAt b db t) (h : Rect (a t) (b t)) :
    HasDerivAt (fun z=>firstB (a z) (b z) (gram (a z) (b z)))
      (secondAB (a t) (b t) (gram (a t) (b t))*da+
        secondBB (a t) (b t) (gram (a t) (b t))*db) t := by
  obtain ⟨hA,hB,_⟩ := rect_pos h
  have hG := gram_pos h
  have hg := hasDerivAt_gram ha hb h
  have hq := ((hasDerivAt_const t (9 : ℝ)).fun_sub (ha.fun_pow 2)).fun_add (hb.fun_pow 2)
  have hd := hq.fun_neg.fun_div (hb.fun_mul hg) (by positivity : b t*gram (a t) (b t)≠0)
  have hGQ : (gram (a t) (b t))^2+(Q (a t) (b t))^2=36*(b t)^2 := by
    rw [gram_sq h]
    exact gram_add_Q_sq _ _
  convert hd using 1
  · rfl
  · symm
    calc
      _= (2*a t*b t*((gram (a t) (b t))^2+(Q (a t) (b t))^2)*da+
          (-C (a t) (b t)*(gram (a t) (b t))^2+
            2*P (a t) (b t)*Q (a t) (b t)*(b t)^2)*db)/
            ((b t)^2*(gram (a t) (b t))^3) := by
        unfold P Q C
        field_simp [hB.ne',hG.ne']
        ring
      _=secondAB (a t) (b t) (gram (a t) (b t))*da+
          secondBB (a t) (b t) (gram (a t) (b t))*db := by
        rw [hGQ]
        unfold secondBB secondAB
        field_simp [hB.ne',hG.ne']
        ring

theorem rayRoot_pos {A : ℝ} (hA : 3<A) : 0<rayRoot A :=
  Real.sqrt_pos.mpr (by nlinarith only [hA])

theorem rayRoot_sq {A : ℝ} (hA : 3<A) : (rayRoot A)^2=A^2-9 :=
  Real.sq_sqrt (by nlinarith only [hA])

theorem ray_argument_root {A : ℝ} (hA : 3<A) :
    Real.sqrt (1-(3/A)^2)=rayRoot A/A := by
  have hA0 : 0<A := by linarith only [hA]
  have hs : (rayRoot A/A)^2=1-(3/A)^2 := by
    field_simp [hA0.ne']
    nlinarith only [rayRoot_sq hA]
  rw [←hs,Real.sqrt_sq (div_nonneg (rayRoot_pos hA).le hA0.le)]

theorem hasDerivAt_rayRoot {a : ℝ→ℝ} {t da : ℝ}
    (ha : HasDerivAt a da t) (hA : 3<a t) :
    HasDerivAt (fun z=>rayRoot (a z)) (a t*da/rayRoot (a t)) t := by
  have h := ((ha.pow 2).sub_const 9).sqrt
    (show (a t)^2-9≠0 by nlinarith only [hA])
  convert h using 1
  · rfl
  · change _=(_)/(2*rayRoot (a t))
    field_simp [(rayRoot_pos hA).ne']
    ring

theorem hasDerivAt_rayAngle {a : ℝ→ℝ} {t da : ℝ}
    (ha : HasDerivAt a da t) (hA : 3<a t) :
    HasDerivAt (fun z=>rayAngle (a z)) (rayFirst (a t) (rayRoot (a t))*da) t := by
  have hA0 : 0<a t := by linarith only [hA]
  have harg : 0<3/a t ∧ 3/a t<1 :=
    ⟨div_pos (by norm_num) hA0,(div_lt_one hA0).mpr hA⟩
  have h := (Real.hasDerivAt_arcsin (by linarith only [harg.1] : 3/a t≠-1)
    (ne_of_lt harg.2)).comp t ((hasDerivAt_const t (3 : ℝ)).div ha hA0.ne')
  convert h using 1
  · rfl
  · rw [ray_argument_root hA]
    unfold rayFirst
    field_simp [hA0.ne',(rayRoot_pos hA).ne']
    ring

theorem hasDerivAt_rayFirst {a : ℝ→ℝ} {t da : ℝ}
    (ha : HasDerivAt a da t) (hA : 3<a t) :
    HasDerivAt (fun z=>rayFirst (a z) (rayRoot (a z)))
      (raySecond (a t) (rayRoot (a t))*da) t := by
  have hA0 : 0<a t := by linarith only [hA]
  have hH := rayRoot_pos hA
  have hd := (hasDerivAt_const t (-3 : ℝ)).fun_div
    (ha.fun_mul (hasDerivAt_rayRoot ha hA)) (by positivity : a t*rayRoot (a t)≠0)
  convert hd using 1
  · rfl
  · symm
    calc
      _=3*((rayRoot (a t))^2+(a t)^2)*da/((a t)^2*(rayRoot (a t))^3) := by
        field_simp [hA0.ne',hH.ne']
        ring
      _=raySecond (a t) (rayRoot (a t))*da := by
        rw [rayRoot_sq hA]
        unfold raySecond
        ring

theorem seam_value {A B : ℝ} (h : Rect A B) (hQ : Q A B=0) :
    cosineAngle A B=rayAngle A := by
  obtain ⟨hA,hB,_⟩ := rect_pos h
  have hsq : (B/A)^2=1-(3/A)^2 := by
    field_simp [hA.ne']
    dsimp only [Q] at hQ
    nlinarith only [hQ]
  have hcos : Real.cos (Real.arcsin (3/A))=B/A := by
    rw [Real.cos_arcsin,←hsq,Real.sqrt_sq (div_nonneg hB.le hA.le)]
  have hratio : cosine A B=B/A := by
    unfold cosine C
    field_simp [hA.ne',hB.ne']
    dsimp only [Q] at hQ
    nlinarith only [hQ]
  unfold cosineAngle rayAngle
  rw [hratio,←hcos]
  exact Real.arccos_cos (Real.arcsin_nonneg.mpr (by positivity))
    ((Real.arcsin_le_pi_div_two _).trans (by linarith [Real.pi_pos]))

theorem seam_first {A B : ℝ} (h : Rect A B) (hQ : Q A B=0) :
    firstA A B (gram A B)=rayFirst A (rayRoot A) ∧ firstB A B (gram A B)=0 := by
  obtain ⟨hA,hB,_⟩ := rect_pos h
  have hH : rayRoot A=B := by
    apply (sq_eq_sq₀ (rayRoot_pos h.1).le hB.le).mp
    rw [rayRoot_sq h.1]
    dsimp only [Q] at hQ
    linarith only [hQ]
  have hG : gram A B=6*B := by
    apply (sq_eq_sq₀ (gram_pos h).le (by positivity)).mp
    have hid := gram_add_Q_sq A B
    rw [hQ,←gram_sq h] at hid
    norm_num at hid
    nlinarith only [hid]
  have hp : P A B=18 := by dsimp only [P,Q] at hQ ⊢;linarith only [hQ]
  constructor
  · rw [hG,hH]
    unfold firstA rayFirst
    rw [hp]
    field_simp [hA.ne',hB.ne']
    ring
  · unfold firstB
    rw [hQ,neg_zero,zero_div]

theorem safeAngle_continuousAt {a b : ℝ→ℝ} {t : ℝ}
    (ha : ContinuousAt a t) (hb : ContinuousAt b t) (h : Rect (a t) (b t)) :
    ContinuousAt (fun z=>safeAngle (a z) (b z)) t := by
  obtain ⟨hA,hB,_⟩ := rect_pos h
  have hq : ContinuousAt (fun z=>Q (a z) (b z)) t := by
    unfold Q
    exact (continuousAt_const.sub (ha.pow 2)).add (hb.pow 2)
  have hc : ContinuousAt (fun z=>cosineAngle (a z) (b z)) t := by
    apply Real.continuous_arccos.continuousAt.comp
    exact (((ha.pow 2).add (hb.pow 2)).sub_const 9).div
      ((ha.const_mul 2).mul hb) (by positivity : 2*a t*b t≠0)
  have hr : ContinuousAt (fun z=>rayAngle (a z)) t :=
    Real.continuous_arcsin.continuousAt.comp (continuousAt_const.div ha hA.ne')
  exact DiskCovering.N23.Lower.Energy.TwoBranchConcavity.continuousAt_choose hq hc hr (seam_value h)

theorem hasDerivAt_safeAngle {a b : ℝ→ℝ} {t da db : ℝ}
    (ha : HasDerivAt a da t) (hb : HasDerivAt b db t) (h : Rect (a t) (b t)) :
    HasDerivAt (fun z=>safeAngle (a z) (b z))
      (if 0≤Q (a t) (b t) then
        firstA (a t) (b t) (gram (a t) (b t))*da+
          firstB (a t) (b t) (gram (a t) (b t))*db
       else rayFirst (a t) (rayRoot (a t))*da) t := by
  have hq : ContinuousAt (fun z=>Q (a z) (b z)) t := by
    unfold Q
    exact (continuousAt_const.sub (ha.continuousAt.pow 2)).add (hb.continuousAt.pow 2)
  exact DiskCovering.N23.Lower.Energy.TwoBranchConcavity.hasDerivAt_choose
    (df := fun z => firstA (a z) (b z) (gram (a z) (b z))*da+
      firstB (a z) (b z) (gram (a z) (b z))*db)
    (dg := fun z => rayFirst (a z) (rayRoot (a z))*da)
    hq (hasDerivAt_cosineAngle ha hb h) (hasDerivAt_rayAngle ha h.1) (seam_value h)
    (by
      intro hz
      obtain ⟨h₁,h₂⟩ := seam_first h hz
      rw [h₁,h₂,zero_mul,add_zero])

end
end DiskCovering.N23.Lower.Geometry.MixedCarrierDifferential
