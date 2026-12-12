module

public import DiskCovering.N29.Lower.B18.BlendAverage
public import DiskCovering.N29.Lower.B18.BlendPhase
public import DiskCovering.Energy.Simplex.QuinticSimplex
public import DiskCovering.Exact.Interval.IntervalArithmetic
meta import DiskCovering.N29.Lower.B18.BlendAverage
meta import DiskCovering.N29.Lower.B18.BlendPhase
meta import DiskCovering.Energy.Simplex.QuinticSimplex

@[expose] public section

namespace DiskCovering.N29.Lower.B18.Classification.Eighteen.Blend.Polar
open DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord K9.Classification.Eighteen.Chord DiskCovering.N29.Lower.B18.Classification.Eighteen.Ports DiskCovering.N29.Lower.B18.Classification.Eighteen.PortRow Energy.Simplex.QuarticSimplex Exact.Interval
open scoped BigOperators
noncomputable section

/-- Signed cosine and sine amplitudes in a true displaced physical chord. -/
structure Harmonic where
  offset : ℚ
  cosine : ℚ
  sine : ℚ
  deriving Repr

def radius : ℚ := surplusApprox/2
def center (p : Fin 36) : ℚ := ceilingAngle p-radius
def flag (p : Fin 36) (i : Fin 9) : Bool := decide (i∈mask p)
def sign (b : Bool) : ℤ := if b then -1 else 1
def cosBox (p : Fin 36) : Bounds :=
  let q := Exact.Interval.RationalTrig.cosRadianBounds (center p)
  ⟨q.1,q.2⟩
def sinBox (p : Fin 36) : Bounds :=
  let q := Exact.Interval.RationalTrig.sinRadianBounds (center p)
  ⟨q.1,q.2⟩

def trigSeries (first second : ℝ) : Fin 6→ℝ :=
  ![first,second,-first/2,-second/6,first/24,second/120]
def seriesBox (h : Harmonic) (p : Fin 36) : Fin 6→Bounds :=
  let c := cosBox p
  let s := sinBox p
  let first := addBounds (scaleBounds c h.cosine) (scaleBounds s h.sine)
  let second := subBounds (scaleBounds c h.sine) (scaleBounds s h.cosine)
  ![first,second,scaleBounds first (-1/2),scaleBounds second (-1/6),scaleBounds first (1/24),scaleBounds second (1/120)]
def magnitude (h : Harmonic) := |h.cosine|+|h.sine|
def reserve (h : Harmonic) := magnitude h*(radius^6/720+eps)

def elem (b : Fin 5→Bool) (k : Fin 6) : ℤ :=
  ∑ s∈(Finset.univ : Finset (Fin 5)).powersetCard k.val,∏ j∈s,sign (b j)

def oracle (h : Harmonic) (p : Fin 36) (b : Fin 5→Bool) : ℚ :=
  h.offset+(∑ k : Fin 6,(scaleBounds (seriesBox h p k)
    (radius^k.val*(elem b k:ℚ)/Nat.choose 5 k.val)).lo)-reserve h

theorem interval (h : Harmonic) (p : Fin 36) :
    let c := Real.cos (center p:ℝ)
    let s := Real.sin (center p:ℝ)
    ∀ k,Contains (seriesBox h p k) (trigSeries (c*(h.cosine:ℝ)+s*(h.sine:ℝ))
      (c*(h.sine:ℝ)-s*(h.cosine:ℝ)) k) := by
  intro c s k
  have small : |center p|≤7 := (show ∀ p : Fin 36,|center p|≤7 by native_decide) p
  have hc : Contains (cosBox p) c := Exact.Interval.RationalTrig.cosRadian_enclosed _ small
  have hs : Contains (sinBox p) s := Exact.Interval.RationalTrig.sinRadian_enclosed _ small
  have hF := addBounds_contains (scaleBounds_contains hc h.cosine) (scaleBounds_contains hs h.sine)
  have hG := subBounds_contains (scaleBounds_contains hc h.sine) (scaleBounds_contains hs h.cosine)
  fin_cases k
  · exact hF
  · exact hG
  · convert scaleBounds_contains hF (-1/2) using 1 <;> norm_num [trigSeries,seriesBox]; ring
  · convert scaleBounds_contains hG (-1/6) using 1 <;> norm_num [trigSeries,seriesBox]; ring
  · convert scaleBounds_contains hF (1/24) using 1 <;> norm_num [trigSeries,seriesBox]; ring
  · convert scaleBounds_contains hG (1/120) using 1 <;> norm_num [trigSeries,seriesBox]; ring

theorem scaled (p : Fin 36) (t : Fin 5→Fin 9) (C : Fin 6→ℝ) :
    polar (fun i => (radius:ℝ)*(sign (flag p i):ℝ)) C t =
      ∑ k : Fin 6,C k/(Nat.choose 5 k.val:ℝ)*(radius:ℝ)^k.val*(elem (flag p ∘ t) k:ℝ) := by
  unfold polar
  apply Finset.sum_congr rfl
  intro k _
  have step (s : Finset (Fin 5)) (hs : s∈(Finset.univ : Finset (Fin 5)).powersetCard k.val) :
      monomial (fun i => (radius:ℝ)*(sign (flag p i):ℝ)) s t =
        (radius:ℝ)^k.val*∏ j∈s,(sign (flag p (t j)):ℝ) := by
    rw [monomial,Finset.prod_mul_distrib,Finset.prod_const,(Finset.mem_powersetCard.mp hs).2]
  simp_rw [Finset.sum_congr rfl step]
  unfold elem
  push_cast
  simp only [Function.comp_apply,←Finset.mul_sum]
  ring

theorem poly (h : Harmonic) (c z : ℝ) :
    let d := Real.cos c*(h.cosine:ℝ)+Real.sin c*(h.sine:ℝ)
    let e := Real.cos c*(h.sine:ℝ)-Real.sin c*(h.cosine:ℝ)
    |((h.cosine:ℝ)*Real.cos (c+z)+(h.sine:ℝ)*Real.sin (c+z))-
      ∑ k : Fin 6,trigSeries d e k*z^k.val|≤(magnitude h:ℝ)*|z|^6/720 := by
  intro d e
  let error (s : ℝ) := Real.cos (s+z)-Energy.Simplex.QuinticSimplex.cosine5 s z
  have hc : |error c|≤|z|^6/720 := Energy.Simplex.QuinticSimplex.cosine5_error _ _
  have hs : |error (c-Real.pi/2)|≤|z|^6/720 := Energy.Simplex.QuinticSimplex.cosine5_error _ _
  have id : ((h.cosine:ℝ)*Real.cos (c+z)+(h.sine:ℝ)*Real.sin (c+z))-
      (∑ k : Fin 6,trigSeries d e k*z^k.val)=(h.cosine:ℝ)*error c+(h.sine:ℝ)*error (c-Real.pi/2) := by
    dsimp [d,e,error,Energy.Simplex.QuinticSimplex.cosine5,trigSeries]
    rw [show c-Real.pi/2+z=(c+z)-Real.pi/2 by ring]
    simp [Fin.sum_univ_succ,Real.cos_sub,Real.sin_sub,Real.cos_pi_div_two,Real.sin_pi_div_two]; ring
  rw [id]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  have e₁ := mul_le_mul_of_nonneg_left hc (abs_nonneg (h.cosine:ℝ))
  have e₂ := mul_le_mul_of_nonneg_left hs (abs_nonneg (h.sine:ℝ))
  simp only [magnitude,Rat.cast_add,Rat.cast_abs]
  linarith only [e₁,e₂]

/-- Each of the 36 ordered physical displacements is bounded at the same
simplex point, including its signed sine coefficient. -/
theorem angular (h : Harmonic) (p : Fin 36) (x : Fin 9→ℝ) (hx : ∀ i,0≤x i) (one : ∑ i,x i=1) :
    let θ := (ceilingAngle p:ℝ)-surplus*share p x
    average x (fun t => (oracle h p (flag p ∘ t):ℝ)) ≤
      (h.offset:ℝ)+(h.cosine:ℝ)*Real.cos θ+(h.sine:ℝ)*Real.sin θ := by
  intro θ
  let z := fun i => (radius:ℝ)*(sign (flag p i):ℝ)
  let c := (center p:ℝ)
  let C := trigSeries (Real.cos c*(h.cosine:ℝ)+Real.sin c*(h.sine:ℝ))
    (Real.cos c*(h.sine:ℝ)-Real.sin c*(h.cosine:ℝ))
  have coeff (t : Fin 5→Fin 9) : (oracle h p (flag p ∘ t):ℝ)≤
      ((h.offset:ℝ)+polar z C t)-(reserve h:ℝ) := by
    rw [show z=fun i => (radius:ℝ)*(sign (flag p i):ℝ) from rfl,scaled,oracle]
    push_cast
    apply sub_le_sub_right
    apply add_le_add_right
    apply Finset.sum_le_sum
    intro k _
    have h' := (scaleBounds_contains (interval h p k) (radius^k.val*(elem (flag p ∘ t) k:ℚ)/Nat.choose 5 k.val)).1
    push_cast at h'
    convert h' using 1; ring
  have avg := average_mono x hx _ _ coeff
  rw [average_sub,average_add,average_const x one,average_const x one,polar_representation x z one] at avg
  let y := ∑ i,x i*z i
  have pos : 0≤(radius:ℝ) := by norm_num [radius,surplusApprox]
  have bound : |y|≤(radius:ℝ) := phase_abs_le x z hx one _ (fun i => by
    cases hv : flag p i <;> simp [z,hv,sign,abs_of_nonneg pos])
  have sh : 0≤share p x ∧ share p x≤1 := ⟨Finset.sum_nonneg (fun i _ => hx i),
    one ▸ Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ (mask p)) (fun i _ _ => hx i)⟩
  have yy : y=(radius:ℝ)*(1-2*share p x) := by
    have term (i) : x i*z i=(radius:ℝ)*x i-2*(radius:ℝ)*(if i∈mask p then x i else 0) := by
      by_cases hi : i∈mask p <;> simp [z,sign,flag,hi] <;> ring
    dsimp only [y]
    simp_rw [term]
    rw [Finset.sum_sub_distrib,←Finset.mul_sum,←Finset.mul_sum,one,←Finset.sum_filter]
    rw [share,Finset.filter_mem_eq_of_subset (Finset.subset_univ (mask p))]
    ring
  have diff : θ-(c+y)= -((surplus-(surplusApprox:ℝ))*share p x) := by
    rw [yy]; dsimp [θ,c,center,radius]; push_cast; ring
  have near : |θ-(c+y)|≤(eps:ℝ) := by
    rw [diff,abs_neg,abs_mul,abs_of_nonneg sh.1]
    simpa only [mul_one] using mul_le_mul DiskCovering.N29.Lower.B18.Classification.Eighteen.PortRow.approx sh.2 sh.1 (by norm_num [eps] : 0≤(eps:ℝ))
  have cp := (Real.abs_cos_sub_cos_le θ (c+y)).trans near
  have sp := (Real.abs_sin_sub_sin_le θ (c+y)).trans near
  have oneTerm (a u v : ℝ) (g : |u-v|≤(eps:ℝ)) : a*v-(eps:ℝ)*|a|≤a*u := by
    have ee := mul_le_mul_of_nonneg_left g (abs_nonneg a)
    rw [←abs_mul] at ee
    linarith only [(abs_le.mp ee).1]
  have taylor := (abs_le.mp (poly h c y)).1
  have mag : 0≤(magnitude h:ℝ) := by simp [magnitude]; positivity
  have upper := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg y) bound 6) mag
  change average x _≤(h.offset:ℝ)+(∑ k : Fin 6,C k*y^k.val)-(reserve h:ℝ) at avg
  change -((magnitude h:ℝ)*|y|^6/720)≤((h.cosine:ℝ)*Real.cos (c+y)+(h.sine:ℝ)*Real.sin (c+y))-
    (∑ k : Fin 6,C k*y^k.val) at taylor
  have cost : (reserve h:ℝ)=(magnitude h:ℝ)*(radius^6/720+(eps:ℝ)) := by simp [reserve]
  rw [cost] at avg
  have magnitudeId : (magnitude h:ℝ)=|(h.cosine:ℝ)|+|(h.sine:ℝ)| := by simp [magnitude]
  rw [magnitudeId] at avg upper taylor
  linarith only [avg,upper,taylor,oneTerm (h.cosine:ℝ) _ _ cp,oneTerm (h.sine:ℝ) _ _ sp]

end
end DiskCovering.N29.Lower.B18.Classification.Eighteen.Blend.Polar
