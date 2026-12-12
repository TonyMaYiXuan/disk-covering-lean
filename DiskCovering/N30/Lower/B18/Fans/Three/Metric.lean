module

public import DiskCovering.N30.Lower.B18.Fans.Three.Frame

@[expose] public section
namespace DiskCovering.N30.Lower.B18.Fans.Three.B18Actual.ThreeFanMetric
open DiskCovering.Geometry.Basic (cross dot length length_nonneg length_sq vsub)
open DiskCovering.N30.Lower.B18.Fans.Three.B18Actual.ThreeFanFrame DiskCovering.N30.Lower.B18.Fans.Three.B18Actual.ThreeFanWitness
noncomputable section

/-- The positive endpoint radius product and signed polar angle determine
the normal distance of the chord from the origin. Unequal radii contribute
the nonnegative half-difference to both midpoint and half-chord squares. -/
theorem equations {A C S : Point} (F : Frame A C S) {g d : ℝ}
    (g2 : g^2=length A*length C) (oriented : cross A C=g^2*Real.sin d)
    (scalar : dot A C=g^2*Real.cos d) :
    let v:=(length C-length A)/2
    F.a^2=g^2*(Real.sin (d/2))^2+v^2 ∧
    F.w^2+F.c^2=g^2*(Real.cos (d/2))^2+v^2 ∧
    F.c=g^2*Real.sin d/(2*F.a) ∧
    2*F.a*F.w=v*(length A+length C) ∧
    ((length A+length C)/2)^2=g^2+v^2:=by
  let v:=(length C-length A)/2
  have x:=data F
  obtain ⟨cross_,_,_,_,_,la,lc,_⟩:=x
  have det:=dot_coords F.e F.unit A C
  rw [F.left,F.right] at det
  dsimp only [dot,Prod.fst,Prod.snd] at det
  have c:=Real.cos_two_mul (d/2)
  rw [show 2*(d/2)=d by ring] at c
  have hcos : Real.cos d=1-2*(Real.sin (d/2))^2:=by nlinarith only [c,Real.sin_sq_add_cos_sq (d/2)]
  have di : (F.w-F.a)*(F.w+F.a)+(-F.c)*(-F.c)=g^2*Real.cos d:=det.trans scalar
  have sinTerm:=di
  rw [hcos] at sinTerm
  have cosTerm:=di
  rw [c] at cosTerm
  dsimp only
  refine ⟨?_,?_,(eq_div_iff (mul_ne_zero (by norm_num) F.a0.ne')).mpr (by nlinarith only [cross_,oriented]),?_,?_⟩
  · nlinarith only [la,lc,g2,sinTerm]
  · nlinarith only [la,lc,g2,cosTerm]
  · nlinarith only [la,lc]
  · nlinarith only [g2]

theorem half_difference {a b g m q : ℝ} (m0 : 0<m) (q0 : 0<q)
    (a0 : m≤a) (a1 : a≤q) (b0 : m≤b) (b1 : b≤q) (prod : g^2=a*b) :
    |(b-a)/2|≤(g^2/m-m)/2 ∧ |(b-a)/2|≤(q-g^2/q)/2:=by
  have pa:=mul_le_mul_of_nonneg_right a0 (m0.le.trans b0)
  have pb:=mul_le_mul_of_nonneg_right b0 (m0.le.trans a0)
  have qa:=mul_le_mul_of_nonneg_right a1 (m0.le.trans b0)
  have qb:=mul_le_mul_of_nonneg_right b1 (m0.le.trans a0)
  have ba : b≤g^2/m:=(le_div_iff₀ m0).mpr (by nlinarith only [pa,prod])
  have aa : a≤g^2/m:=(le_div_iff₀ m0).mpr (by nlinarith only [pb,prod])
  have ab : g^2/q≤b:=(div_le_iff₀ q0).mpr (by nlinarith only [qa,prod])
  have bb : g^2/q≤a:=(div_le_iff₀ q0).mpr (by nlinarith only [qb,prod])
  constructor <;> apply abs_le.mpr <;> constructor <;> linarith only [ba,aa,ab,bb,a0,b0,a1,b1]

/-- The shell-angle cosine law and both endpoint legs restrict the same product.
The lower squared end chord is as important as its upper bound on reflex cells. -/
theorem product_lens {A C S : Point} (F : Frame A C S) {z θ : ℝ}
    (legs : DiskCovering.N30.Lower.B18.Fans.Three.B18Actual.ThreeFanWitness.legSq A S≤4 ∧ DiskCovering.N30.Lower.B18.Fans.Three.B18Actual.ThreeFanWitness.legSq C S≤4)
    (prod : z=length (vsub A S)*length (vsub C S))
    (angle : dot (vsub A S) (vsub C S)=z*Real.cos θ) :
    0≤z ∧ z≤4 ∧ 2*z*(1-Real.cos θ)≤4*F.a^2 ∧
    4*F.a^2≤Four.B18Actual.FourFanPrice.curve (Real.cos θ) z:=by
  let x:=length (vsub A S)
  let y:=length (vsub C S)
  have x0 : 0≤x:=length_nonneg _
  have y0 : 0≤y:=length_nonneg _
  have x2 : x^2=DiskCovering.N30.Lower.B18.Fans.Three.B18Actual.ThreeFanWitness.legSq A S:=length_sq _
  have y2 : y^2=DiskCovering.N30.Lower.B18.Fans.Three.B18Actual.ThreeFanWitness.legSq C S:=length_sq _
  have xu : x≤2:=(sq_le_sq₀ x0 (by norm_num : (0:ℝ)≤2)).mp (by nlinarith only [x2,legs.1])
  have yu : y≤2:=(sq_le_sq₀ y0 (by norm_num : (0:ℝ)≤2)).mp (by nlinarith only [y2,legs.2])
  have b:=DiskCovering.N30.Lower.B18.Fans.Three.B18Actual.ThreeFanFrame.data F
  have d : 4*F.a^2=x^2+y^2-2*z*Real.cos θ:=by
    nlinarith only [b.2.2.1,angle,x2,y2,b.2.2.2.1,b.2.2.2.2.1]
  change z=x*y at prod
  have bound:=mul_nonneg (by nlinarith only [x2,legs.1] : 0≤4-x^2) (by nlinarith only [y2,legs.2] : 0≤4-y^2)
  subst z
  exact ⟨mul_nonneg x0 y0,by nlinarith only [mul_le_mul xu yu y0 (by norm_num : (0:ℝ)≤2)],
    by nlinarith only [d,sq_nonneg (x-y)],by dsimp only [Four.B18Actual.FourFanPrice.curve];nlinarith only [d,bound]⟩

end
end DiskCovering.N30.Lower.B18.Fans.Three.B18Actual.ThreeFanMetric
