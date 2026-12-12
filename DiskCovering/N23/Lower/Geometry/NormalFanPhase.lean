module

public import DiskCovering.N23.Lower.Geometry.FarNormalPhase

@[expose] public section

/-! A fixed lower radius of the same endpoint yields a normal chord's
phase-to-view ratio. The finite fan bands need only one sine comparison
at their left endpoint; the complete angle interval follows by concavity.
The interpolation retains the original chord phase and original arc. -/
namespace DiskCovering.N23.Lower.Geometry.NormalFanPhase
open Root (U U_pos)
open DiskCovering.Geometry.Basic (length length_nonneg)

open DiskCovering.Geometry.UnitDiskVoronoi Energy.SupportCapacity Energy.SupportCapacity.SupportCapacityGeometry
noncomputable section

theorem small_radius_ratio {B q v p : ℝ}
    (hq : 0 ≤ q) (hqB : q ≤ B) (hB : B ≤ 2)
    (hbase : Real.sin (q*Real.pi/6) ≤ Real.sqrt 3*B/4)
    (hv : v ∈ Set.Icc (0 : ℝ) (1/6))
    (hp : p ∈ Set.Icc (0 : ℝ) (1/2))
    (hsin : B*Real.sin (2*Real.pi*v)/2 ≤ Real.sin (Real.pi*p)) :
    q*v ≤ p := by
  let ε := B-q
  have hε : 0 ≤ ε := sub_nonneg.mpr hqB
  have hB' : B ∈ Set.Icc ε 2 := ⟨by dsimp only [ε]; linarith, hB⟩
  have he : 0 ≤ DiskCovering.N23.Lower.Geometry.FarNormalPhase.sineDifference B ε (Real.pi/3) := by
    dsimp only [DiskCovering.N23.Lower.Geometry.FarNormalPhase.sineDifference, ε]
    rw [show (B-(B-q))/2*(Real.pi/3) = q*Real.pi/6 by ring,
      Real.sin_pi_div_three]
    linarith only [hbase]
  have hθ : 2*Real.pi*v ∈ Set.Icc (0 : ℝ) (Real.pi/3) := by
    constructor <;> nlinarith only [Real.pi_pos, hv.1, hv.2]
  have hc := Energy.Analytic.PolarEnvelope.concave_chord_lower
    (DiskCovering.N23.Lower.Geometry.FarNormalPhase.sineDifference_concave hε hB')
    (by positivity : (0 : ℝ) < Real.pi/3) hθ
    (show (0 : ℝ) ≤ DiskCovering.N23.Lower.Geometry.FarNormalPhase.sineDifference B ε 0 by
      simp only [DiskCovering.N23.Lower.Geometry.FarNormalPhase.sineDifference, mul_zero, Real.sin_zero, sub_self, le_refl]) he
  have hdiff : 0 ≤ DiskCovering.N23.Lower.Geometry.FarNormalPhase.sineDifference B ε (2*Real.pi*v) := by
    simpa only [sub_zero, sub_self, zero_div, zero_mul, zero_add] using hc
  have hs : Real.sin (Real.pi*(q*v)) ≤ Real.sin (Real.pi*p) := by
    dsimp only [DiskCovering.N23.Lower.Geometry.FarNormalPhase.sineDifference, ε] at hdiff
    rw [show (B-(B-q))/2*(2*Real.pi*v) = Real.pi*(q*v) by ring] at hdiff
    linarith only [hsin, hdiff]
  have hq2 : q ≤ 2 := hqB.trans hB
  have hqv0 : 0 ≤ Real.pi*(q*v) := mul_nonneg Real.pi_pos.le (mul_nonneg hq hv.1)
  have hqv1 : Real.pi*(q*v) ≤ Real.pi/2 := by
    have h := mul_le_mul hq2 hv.2 hv.1 (by norm_num : (0 : ℝ) ≤ 2)
    nlinarith only [h, Real.pi_pos]
  have has := Real.arcsin_le_arcsin hs
  rw [Real.arcsin_sin (by linarith only [hqv0, Real.pi_pos]) hqv1,
    Real.arcsin_sin (by nlinarith only [Real.pi_pos, hp.1])
      (by nlinarith only [Real.pi_pos, hp.2])] at has
  exact le_of_mul_le_mul_left has Real.pi_pos

theorem large_radius_ratio {B q v p : ℝ}
    (hB : 2 ≤ B) (hqB : q ≤ B)
    (hv : v ∈ Set.Icc (0 : ℝ) (1/6))
    (hp : p ∈ Set.Icc (0 : ℝ) (1/2))
    (hsin : B*Real.sin (2*Real.pi*v)/2 ≤ Real.sin (Real.pi*p)) :
    q*v ≤ p := by
  have hbase : (2-(0 : ℝ))*Real.pi/6 ≤ Real.arcsin (Real.sqrt 3*2/4) := by
    rw [show Real.sqrt 3*2/4 = Real.sin (Real.pi/3) by
      rw [Real.sin_pi_div_three]; ring,
      Real.arcsin_sin (by nlinarith only [Real.pi_pos]) (by nlinarith only [Real.pi_pos])]
    nlinarith only [Real.pi_pos]
  have h := DiskCovering.N23.Lower.Geometry.FarNormalPhase.linear_phase_of_sine
    (by norm_num : (0 : ℝ) ≤ 0) (by norm_num : (3/2 : ℝ) ≤ 2-0)
    (by norm_num : (2 : ℝ) ≤ 2) hbase hB hv hp hsin
  have hm := mul_le_mul_of_nonneg_right hqB hv.1
  linarith only [h, hm]

theorem endpoint_projection (A B : Point) :
    length A*Real.sin (DiskCovering.Geometry.Basic.VectorAngle.angle A B) ≤ edgeLength A B := by
  have hθ := DiskCovering.Geometry.Basic.VectorAngle.angle_mem_Icc A B
  have hs := Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2
  have hc := congrArg (fun z : ℝ => (length A)^2*z)
    (Real.sin_sq_add_cos_sq (DiskCovering.Geometry.Basic.VectorAngle.angle A B))
  have hd := DiskCovering.N23.Lower.Geometry.EarChordDistance.chord_square A B
  have hid : (edgeLength A B)^2 = (length A*Real.sin (DiskCovering.Geometry.Basic.VectorAngle.angle A B))^2 +
      (length B-length A*Real.cos (DiskCovering.Geometry.Basic.VectorAngle.angle A B))^2 := by
    nlinarith only [hc, hd]
  apply (sq_le_sq₀ (mul_nonneg (length_nonneg A) hs) (show 0 ≤ edgeLength A B from length_nonneg _)).mp
  nlinarith only [hid, sq_nonneg (length B-length A*Real.cos (DiskCovering.Geometry.Basic.VectorAngle.angle A B))]

theorem actual_ratio {A B : Point} {a p R q : ℝ}
    (ha : a ∈ physicalDomain U) (hp : p ∈ Set.Icc (0 : ℝ) (1/2))
    (hE : viewShare A B ≤ E U a p)
    (hphase : Real.sin (Real.pi*p) = edgeLength A B/(2*U))
    (hR : U*R ≤ length A) (hq : 0 ≤ q) (hqR : q ≤ R)
    (hgate : (R ≤ 2 ∧ Real.sin (q*Real.pi/6) ≤ Real.sqrt 3*R/4) ∨ 2 ≤ R) :
    q*viewShare A B ≤ p := by
  have hv : viewShare A B ∈ Set.Icc (0 : ℝ) (1/6) :=
    ⟨div_nonneg (DiskCovering.Geometry.Basic.VectorAngle.angle_mem_Icc A B).1 (by positivity),
      hE.trans (DiskCovering.N23.Lower.Geometry.AdjacentCapLensPrice.normal_le_sixth ha hp)⟩
  have hm := mul_le_mul_of_nonneg_right hR
    (Real.sin_nonneg_of_nonneg_of_le_pi (DiskCovering.Geometry.Basic.VectorAngle.angle_mem_Icc A B).1
      (DiskCovering.Geometry.Basic.VectorAngle.angle_mem_Icc A B).2)
  have ht := endpoint_projection A B
  have hlen : edgeLength A B = 2*U*Real.sin (Real.pi*p) := by
    rw [hphase]
    field_simp [U_pos.ne']
  have haeq : 2*Real.pi*viewShare A B = DiskCovering.Geometry.Basic.VectorAngle.angle A B := by
    unfold viewShare
    field_simp [Real.pi_ne_zero]
  have hsin : R*Real.sin (2*Real.pi*viewShare A B)/2 ≤ Real.sin (Real.pi*p) := by
    rw [haeq]
    have hprod : U*(R*Real.sin (DiskCovering.Geometry.Basic.VectorAngle.angle A B)) ≤
        U*(2*Real.sin (Real.pi*p)) := by nlinarith only [hm, ht, hlen]
    have hc := le_of_mul_le_mul_left hprod U_pos
    linarith only [hc]
  rcases hgate with h | h
  · exact small_radius_ratio hq hqR h.1 h.2 hv hp hsin
  · exact large_radius_ratio h hqR hv hp hsin

theorem interpolated_net {a p v η e θ q : ℝ}
    (ha : a ∈ physicalDomain U) (hp : p ∈ Set.Icc (0 : ℝ) (1/2))
    (he : e ∈ Set.Icc (0 : ℝ) (3/10)) (hθ : θ ∈ Set.Icc (0 : ℝ) 1)
    (hq : 0 < q) (hbalance : θ*e*q+1-θ = η*q)
    (hview : v ≤ E U a p) (hratio : q*v ≤ p) :
    v-η*p ≤ θ*pricedEnvelope .E U e a := by
  have hE := DiskCovering.N23.Lower.Geometry.EarCurvature.pricedEnvelope_maximum .E ha he hp
  have hnet : v-e*p ≤ pricedEnvelope .E U e a := by linarith only [hview, hE]
  have hw := mul_le_mul_of_nonneg_left hnet hθ.1
  have hr := mul_le_mul_of_nonneg_left hratio (sub_nonneg.mpr hθ.2)
  have hwq := mul_le_mul_of_nonneg_left hw hq.le
  have hb := congrArg (fun t : ℝ => t*p) hbalance
  have htotal : q*(v-η*p) ≤ q*(θ*pricedEnvelope .E U e a) := by
    nlinarith only [hwq, hr, hb]
  exact le_of_mul_le_mul_left htotal hq

theorem interpolated_net_of_bound {v p η e θ q H : ℝ}
    (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (hq : 0 < q)
    (hbalance : θ*e*q+1-θ = η*q)
    (hnet : v-e*p ≤ H) (hratio : q*v ≤ p) :
    v-η*p ≤ θ*H := by
  have hw := mul_le_mul_of_nonneg_left hnet hθ.1
  have hr := mul_le_mul_of_nonneg_left hratio (sub_nonneg.mpr hθ.2)
  have hwq := mul_le_mul_of_nonneg_left hw hq.le
  have hb := congrArg (fun t : ℝ => t*p) hbalance
  have htotal : q*(v-η*p) ≤ q*(θ*H) := by
    nlinarith only [hwq,hr,hb]
  exact le_of_mul_le_mul_left htotal hq

theorem window_radius_ratio {B q V v p : ℝ}
    (hq : 0 ≤ q) (hqB : q ≤ B)
    (hV : V ∈ Set.Ioc (0 : ℝ) (1/3))
    (hgate : (B ≤ 2 ∧ Real.sin (q*Real.pi*V/2) ≤
      B*Real.sin (Real.pi*V)/2) ∨ 2 ≤ B)
    (hv : v ∈ Set.Icc (0 : ℝ) V) (hp : p ∈ Set.Icc (0 : ℝ) (1/2))
    (hsin : B*Real.sin (Real.pi*v)/2 ≤ Real.sin (Real.pi*p)) :
    q*v ≤ 2*p := by
  rcases hgate with hsmall | hlarge
  · let ε := B-q
    have hε : 0 ≤ ε := sub_nonneg.mpr hqB
    have hB : B ∈ Set.Icc ε 2 := ⟨by dsimp only [ε]; linarith,hsmall.1⟩
    have hc : ConcaveOn ℝ (Set.Icc (0 : ℝ) (Real.pi*V))
        (DiskCovering.N23.Lower.Geometry.FarNormalPhase.sineDifference B ε) := by
      refine ⟨convex_Icc _ _,?_⟩
      intro x hx y hy a b ha hb hab
      apply (DiskCovering.N23.Lower.Geometry.FarNormalPhase.sineDifference_concave hε hB).2
      · exact ⟨hx.1,by nlinarith only [hx.2,hV.2,Real.pi_pos]⟩
      · exact ⟨hy.1,by nlinarith only [hy.2,hV.2,Real.pi_pos]⟩
      · exact ha
      · exact hb
      · exact hab
    have he : 0 ≤ DiskCovering.N23.Lower.Geometry.FarNormalPhase.sineDifference B ε (Real.pi*V) := by
      dsimp only [DiskCovering.N23.Lower.Geometry.FarNormalPhase.sineDifference,ε]
      rw [show (B-(B-q))/2*(Real.pi*V) = q*Real.pi*V/2 by ring]
      linarith only [hsmall.2]
    have hh := Energy.Analytic.PolarEnvelope.concave_chord_lower hc (mul_pos Real.pi_pos hV.1)
      (show Real.pi*v ∈ Set.Icc (0 : ℝ) (Real.pi*V) from
        ⟨mul_nonneg Real.pi_pos.le hv.1,mul_le_mul_of_nonneg_left hv.2 Real.pi_pos.le⟩)
      (show (0 : ℝ) ≤ DiskCovering.N23.Lower.Geometry.FarNormalPhase.sineDifference B ε 0 by
        simp only [DiskCovering.N23.Lower.Geometry.FarNormalPhase.sineDifference,mul_zero,Real.sin_zero,sub_self,le_refl]) he
    have hdiff : 0 ≤ DiskCovering.N23.Lower.Geometry.FarNormalPhase.sineDifference B ε (Real.pi*v) := by
      simpa only [sub_zero,sub_self,zero_div,zero_mul,zero_add] using hh
    dsimp only [DiskCovering.N23.Lower.Geometry.FarNormalPhase.sineDifference,ε] at hdiff
    rw [show (B-(B-q))/2*(Real.pi*v) = Real.pi*(q*v/2) by ring] at hdiff
    have hs : Real.sin (Real.pi*(q*v/2)) ≤ Real.sin (Real.pi*p) := by
      linarith only [hsin,hdiff]
    have hq2 := hqB.trans hsmall.1
    have hqv : q*v ≤ 2*V := mul_le_mul hq2 hv.2 hv.1 (by norm_num)
    have ha := Real.arcsin_le_arcsin hs
    have hlo : -(Real.pi/2) ≤ Real.pi*(q*v/2) :=
      (neg_nonpos.mpr (div_nonneg Real.pi_pos.le (by norm_num))).trans
        (mul_nonneg Real.pi_pos.le (div_nonneg (mul_nonneg hq hv.1) (by norm_num)))
    have hhi : Real.pi*(q*v/2) ≤ Real.pi/2 := by
      have hhalf : q*v/2 ≤ 1/2 := by linarith only [hqv,hV.2]
      nlinarith only [mul_le_mul_of_nonneg_left hhalf Real.pi_pos.le]
    rw [Real.arcsin_sin hlo hhi, Real.arcsin_sin (by nlinarith only [hp.1,Real.pi_pos])
        (by nlinarith only [hp.2,Real.pi_pos])] at ha
    have h := le_of_mul_le_mul_left ha Real.pi_pos
    linarith only [h]
  · have hv' : v/2 ∈ Set.Icc (0 : ℝ) (1/6) :=
      ⟨by linarith only [hv.1],by linarith only [hv.2,hV.2]⟩
    have hs : B*Real.sin (2*Real.pi*(v/2))/2 ≤ Real.sin (Real.pi*p) := by
      rw [show 2*Real.pi*(v/2) = Real.pi*v by ring]
      exact hsin
    have h := large_radius_ratio hlarge hqB hv' hp hs
    linarith only [h]

end
end DiskCovering.N23.Lower.Geometry.NormalFanPhase
