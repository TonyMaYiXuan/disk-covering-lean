module

public import DiskCovering.N29.Lower.B18.BlendPhase
public import DiskCovering.N29.Lower.B18.BlendFirstData
public import DiskCovering.Exact.Interval.IntervalArithmetic
meta import DiskCovering.N29.Lower.B18.BlendPhase
meta import DiskCovering.N29.Lower.B18.BlendFirstData

@[expose] public section

namespace DiskCovering.N29.Lower.B18.Classification.Eighteen.Blend.First
open Geometry.Basic (length)
open DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord K9.Classification.Eighteen.Chord DiskCovering.N29.Lower.B18.Classification.Eighteen.Ports DiskCovering.N29.Lower.B18.Classification.Eighteen.PortRow Exact.Interval
open scoped BigOperators

def centerAngle (p : Fin 36) := ceilingAngle p-(if 0∈mask p then surplusApprox else 0)
def realCross (p : Fin 36) : ℚ :=
  let (i,j) := portData.get p;
  -(realPart.get i*realPart.get j+imagPart.get i*imagPart.get j)
def imagCross (p : Fin 36) : ℚ :=
  let (i,j) := portData.get p
  realPart.get i*imagPart.get j-imagPart.get i*realPart.get j
def constant (p : Fin 36) : ℚ :=
  let (i,j) := portData.get p
  ((realPart.get i)^2+(imagPart.get i)^2+(realPart.get j)^2+(imagPart.get j)^2)/2
def err : ℚ := 11/1000
def centralFloor (p : Fin 36) : ℚ :=
  let c := Exact.Interval.RationalTrig.cosRadianBounds (centerAngle p)
  let s := Exact.Interval.RationalTrig.sinRadianBounds (centerAngle p)
  2*conductance.get p*(constant p+(scaleBounds ⟨c.1,c.2⟩ (realCross p)).lo+
    (scaleBounds ⟨s.1,s.2⟩ (imagCross p)).lo-err*(|realCross p|+|imagCross p|))

theorem angular_tests : pairs=portData ∧ (1435/1000:ℚ)<(∑ p,floorPair.get p) ∧
    ∀ p,|centerAngle p|≤7 ∧ 0≤conductance.get p ∧ floorPair.get p≤centralFloor p := by native_decide

noncomputable section
theorem perturb (p : Fin 36) (x : Fin 9→ℝ) (hx : ∀ i,0≤x i) (hs : ∑ i,x i=1) (h0 : 99/100≤x 0) :
    |((ceilingAngle p:ℝ)-surplus*share p x)-(centerAngle p:ℝ)|≤(err:ℝ) := by
  let m := share p x
  have pos : 0≤m := Finset.sum_nonneg (fun i _ => hx i)
  have all (T : Finset (Fin 9)) : (∑ i∈T,x i)≤1 := hs ▸ Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ T) (fun i _ _ => hx i)
  have hi : m≤1 := all (mask p)
  have approxTerm : |(surplus-(surplusApprox:ℝ))*m|≤(eps:ℝ) := by
    rw [abs_mul,abs_of_nonneg pos]
    simpa only [mul_one] using mul_le_mul DiskCovering.N29.Lower.B18.Classification.Eighteen.PortRow.approx hi pos (by norm_num [eps]:0≤(eps:ℝ))
  have ab := abs_le.mp approxTerm
  apply abs_le.mpr
  by_cases hz : (0:Fin 9)∈mask p
  · have heavy : x 0≤m := Finset.single_le_sum (fun i _ => hx i) hz
    simp only [centerAngle,hz,ite_eq_left,Rat.cast_sub]
    change -(err:ℝ)≤((ceilingAngle p:ℝ)-surplus*m)-((ceilingAngle p:ℝ)-surplusApprox) ∧ _
    norm_num [eps,err,surplusApprox] at ab ⊢
    constructor <;> linarith only [ab.1,ab.2,h0,hi,heavy]
  · have small := all (insert 0 (mask p))
    rw [Finset.sum_insert hz] at small
    change x 0+m≤1 at small
    have center : centerAngle p=ceilingAngle p := by
      unfold centerAngle
      rw [ite_eq_right hz,sub_zero]
    rw [center]
    change -(err:ℝ)≤((ceilingAngle p:ℝ)-surplus*m)-(ceilingAngle p:ℝ) ∧ _
    norm_num [eps,err,surplusApprox] at ab ⊢
    constructor <;> linarith only [ab.1,ab.2,small,pos,h0]

private theorem weighted_error (a c t u : ℝ) (h : |t-u|≤c) :
    u*a-c*|a|≤t*a := by
  have e := mul_le_mul_of_nonneg_right h (abs_nonneg a)
  rw [←abs_mul] at e
  linarith only [(abs_le.mp e).1]

theorem ray_lower (p : Fin 36) (x : Fin 9→ℝ) (hx : ∀ i,0≤x i) (hs : ∑ i,x i=1) (h0 : 99/100≤x 0) :
    let θ := (ceilingAngle p:ℝ)-surplus*share p x
    (floorPair.get p:ℝ)≤2*(conductance.get p:ℝ)*((constant p:ℝ)+Real.cos θ*(realCross p:ℝ)+Real.sin θ*(imagCross p:ℝ)) := by
  intro θ
  let b := centerAngle p
  let a := realCross p
  let d := imagCross p
  let co := Exact.Interval.RationalTrig.cosRadianBounds b
  let si := Exact.Interval.RationalTrig.sinRadianBounds b
  have checks := angular_tests.2.2 p
  have c := (scaleBounds_contains (a:=⟨co.1,co.2⟩) (Exact.Interval.RationalTrig.cosRadian_enclosed b checks.1) a).1
  have s := (scaleBounds_contains (a:=⟨si.1,si.2⟩) (Exact.Interval.RationalTrig.sinRadian_enclosed b checks.1) d).1
  have ltθ : |θ-(b:ℝ)|≤(err:ℝ) := perturb p x hx hs h0
  have c' := weighted_error (a:ℝ) _ _ _ ((Real.abs_cos_sub_cos_le θ (b:ℝ)).trans ltθ)
  have s' := weighted_error (d:ℝ) _ _ _ ((Real.abs_sin_sub_sin_le θ (b:ℝ)).trans ltθ)
  have w0 : 0≤2*(conductance.get p:ℝ) := by
    have h : 0≤(conductance.get p:ℝ) := by exact_mod_cast checks.2.1
    linarith
  have inner : (constant p:ℝ)+((scaleBounds ⟨co.1,co.2⟩ a).lo:ℝ)+((scaleBounds ⟨si.1,si.2⟩ d).lo:ℝ)-
      (err:ℝ)*(|(a:ℝ)|+|(d:ℝ)|)≤(constant p:ℝ)+Real.cos θ*(a:ℝ)+Real.sin θ*(d:ℝ) := by
    linarith only [c,s,c',s']
  have start : (floorPair.get p:ℝ)≤(centralFloor p:ℝ) := by exact_mod_cast checks.2.2
  apply start.trans
  simpa [centralFloor,co,si,a,d,b] using mul_le_mul_of_nonneg_left inner w0

theorem energy_floor {n : ℕ} (o : Fin 9→Fin n) (w : Fin 9→Point)
    (nr : ∀ i,o i≠o (finRotate 9 i)) (hw : ∀ i,0<length (w i))
    (wind : (∑ i,turn w i)=2*Real.pi) (caps' : ∀ i,|turn w i|≤(capAt o i:ℝ))
    (h0 : 99/100≤coordinate o w 0) :
    let u := fun i => displaced (realPart.get i:ℝ) (imagPart.get i:ℝ) (w i)
    (1435/1000:ℝ)<∑ p : Fin 36,(conductance.get p:ℝ)*sqDist (u (pairs.get p).1) (u (pairs.get p).2) := by
  intro u
  obtain ⟨_,pos,one,_⟩ := simplex o w wind caps'
  have start : (1435/1000:ℝ)<∑ p,(floorPair.get p:ℝ) := by
    simpa only [Rat.cast_sum, Rat.cast_div, Rat.cast_ofNat] using
      (Rat.cast_lt.mpr angular_tests.2.1 : (↑(_ : ℚ) : ℝ) < ↑(_ : ℚ))
  apply start.trans_le
  apply Finset.sum_le_sum
  intro p _
  have lower := ray_lower p (coordinate o w) pos one h0
  rw [angular_tests.1]
  dsimp only [u]
  rw [displaced_chord o w (fun i => (realPart.get i:ℝ))
    (fun i => (imagPart.get i:ℝ)) nr hw wind caps' p]
  apply lower.trans_eq
  simp only [constant,realCross,imagCross,Rat.cast_div,Rat.cast_add,Rat.cast_neg,Rat.cast_sub,
    Rat.cast_mul,Rat.cast_pow,Rat.cast_ofNat]
  ring

end
end DiskCovering.N29.Lower.B18.Classification.Eighteen.Blend.First
