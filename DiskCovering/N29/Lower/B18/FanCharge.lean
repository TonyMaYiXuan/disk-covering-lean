module

public import DiskCovering.N29.Lower.B18.FanOriginal
public import DiskCovering.N29.Lower.B18.K9.Chord
meta import DiskCovering.N29.Lower.B18.FanOriginal

@[expose] public section

namespace DiskCovering.N29.Lower.B18.Classification.Eighteen.Fan
open DiskCovering.N29.Lower.Classification.TenInnerRadial Exact.Interval
open scoped BigOperators
noncomputable section

def obs : Fin 4 → ℚ := ![3,31/10,16/5,451/100]
def weight : Fin 4 → ℚ := ![157/1000,28/1000,14/1000,801/1000]
def premium : Fin 3 → ℚ := ![0,191/1000,227/1000]
def mult (j : Fin 3) : ℚ := (j.val:ℚ)+1

theorem observations : (∀ i,149/100 < obs i ∧ obs i≤451/100 ∧ 0<weight i) ∧
    ∑ i,weight i=1 := by native_decide

def mass (s : ℝ) := ∑ i,(weight i:ℝ)*beta (obs i) s
def cone (v : ℝ) := 2*Real.arcsin (2/v)
def charge (j : Fin 3) (s t v δ : ℝ) :=
  (mass s+mass t)/2+(mass v+(premium j:ℝ)*cone v-181/1000)/(mult j:ℝ)+
    (716/1000-(premium j:ℝ))*δ-103/1000*(s*t)*Real.sin δ

def upperMass (B : Bounds) : ℚ := ∑ k,weight k*(angleRow B (obs k)).upper
def massCheck (B : Bounds) := decide (∀ k,(angleRow B (obs k)).check B (obs k)=true)

theorem upperMass_sound {B : Bounds} (proof : massCheck B=true) {z : ℝ} (hz : Contains B z) :
    mass z≤(upperMass B:ℝ) := by
  have H : ∀ k,(angleRow B (obs k)).check B (obs k)=true := of_decide_eq_true proof
  simp only [mass,upperMass,Rat.cast_sum,Rat.cast_mul]
  exact Finset.sum_le_sum (fun k _ => mul_le_mul_of_nonneg_left ((angleRow B (obs k)).sound (H k) hz)
    (by exact_mod_cast (observations.1 k).2.2.le))

def positiveSlope (S T : Bounds) (d : ℚ) (j : Fin 3) : ℚ :=
  716/1000-premium j-103/1000*S.lo*T.lo*(1-d^2/6)
def negativeSlope (S T : Bounds) (j : Fin 3) : ℚ :=
  103/1000*S.hi*T.hi-(716/1000-premium j)
def offset (S T V : Bounds) (c : ℚ) (j : Fin 3) : ℚ :=
  (upperMass S+upperMass T)/2+(upperMass V+premium j*(2*c)-181/1000)/mult j

def jointCheck (S T V : Bounds) (d c : ℚ) : Bool :=
  ((massCheck S && massCheck T) && (massCheck V && Exact.Interval.InverseTrigUpper.asinCheck (2/V.lo) c)) &&
    decide (0<S.lo ∧ 0<T.lo ∧ 0<V.lo ∧ 0≤d ∧ d≤1 ∧ ∀ j,
      offset S T V c j+max 0 (positiveSlope S T d j)*d≤213/1000 ∧
      offset S T V c j+max 0 (negativeSlope S T j)*d≤213/1000)

private theorem one_side {a b z D : ℝ} (ha : a≤b) (hz : 0≤z) (hD : z≤D) :
    a*z≤(max 0 b)*D :=
  (mul_le_mul_of_nonneg_right (ha.trans (le_max_right _ _)) hz).trans
    (mul_le_mul_of_nonneg_left hD (le_max_left _ _))

/-- A checked radial box pays all three multiplicities and both signs
of the actual angle. All four footprints share the same radial arguments. -/
theorem joint_sound {S T V : Bounds} {d c : ℚ} (C : jointCheck S T V d c=true)
    (j : Fin 3) {s t v δ : ℝ} (hs : Contains S s) (ht : Contains T t)
    (hv : Contains V v) (hδ : |δ|≤(d:ℝ)) : charge j s t v δ≤213/1000 := by
  obtain ⟨HC,limits⟩ := Bool.and_eq_true_iff.mp C
  obtain ⟨Hst,Hvc⟩ := Bool.and_eq_true_iff.mp HC
  obtain ⟨Hs,Ht⟩ := Bool.and_eq_true_iff.mp Hst
  obtain ⟨Hv,Hc⟩ := Bool.and_eq_true_iff.mp Hvc
  obtain ⟨sl,tl,vl,dl,du,lim⟩ := of_decide_eq_true limits
  have S0 : (0:ℝ)<S.lo := by exact_mod_cast sl
  have T0 : (0:ℝ)<T.lo := by exact_mod_cast tl
  have V0 : (0:ℝ)<V.lo := by exact_mod_cast vl
  have d0 : (0:ℝ)≤d := by exact_mod_cast dl
  have d1 : (d:ℝ)≤1 := by exact_mod_cast du
  have premium_nonneg : ∀ i : Fin 3, 0≤premium i := by decide +kernel
  have cost0 : 0≤(premium j:ℝ) := by exact_mod_cast premium_nonneg j
  have m0 : 0<(mult j:ℝ) := by dsimp [mult]; positivity
  have coneCap := Exact.Interval.InverseTrigUpper.asin_sound Hc (x:=2/v) (by
    push_cast; exact div_le_div_of_nonneg_left (by norm_num) V0 hv.1)
  have base : (mass s+mass t)/2+(mass v+(premium j:ℝ)*cone v-181/1000)/(mult j:ℝ)≤
      (offset S T V c j:ℝ) := by
    unfold cone offset; push_cast
    apply add_le_add (by linarith [upperMass_sound Hs hs,upperMass_sound Ht ht])
    apply div_le_div_of_nonneg_right _ m0.le
    linarith only [upperMass_sound Hv hv,mul_le_mul_of_nonneg_left (show 2*Real.arcsin (2/v)≤2*c by linarith) cost0]
  have lb : (S.lo:ℝ)*T.lo≤s*t := mul_le_mul hs.1 ht.1 T0.le (S0.le.trans hs.1)
  have ub : s*t≤(S.hi:ℝ)*T.hi := mul_le_mul hs.2 ht.2 (T0.le.trans ht.1) (S0.le.trans (hs.1.trans hs.2))
  have st : 0≤s*t := mul_nonneg (S0.le.trans hs.1) (T0.le.trans ht.1)
  have P : (offset S T V c j:ℝ)+max 0 (positiveSlope S T d j:ℝ)*d≤213/1000 := by
    simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_max, Rat.cast_zero, Rat.cast_div, Rat.cast_ofNat]
      using (Rat.cast_le (K := ℝ)).mpr (lim j).1
  have N : (offset S T V c j:ℝ)+max 0 (negativeSlope S T j:ℝ)*d≤213/1000 := by
    simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_max, Rat.cast_zero, Rat.cast_div, Rat.cast_ofNat]
      using (Rat.cast_le (K := ℝ)).mpr (lim j).2
  unfold charge
  rcases le_total 0 δ with hpos|hneg
  · have upper : δ≤(d:ℝ) := (le_abs_self _).trans hδ
    have θ₂ := pow_le_pow_left₀ hpos upper 2
    have sd : 0≤1-(d:ℝ)^2/6 := by nlinarith [pow_le_pow_left₀ d0 d1 2]
    have hsine : δ*(1-(d:ℝ)^2/6) ≤ Real.sin δ := by
      nlinarith only [Real.sin_ge_sub_cube hpos,mul_le_mul_of_nonneg_right θ₂ hpos]
    have pa := one_side (a:=(716/1000-(premium j:ℝ))-103/1000*(s*t)*(1-(d:ℝ)^2/6))
      (b:=(positiveSlope S T d j:ℝ)) (by
        unfold positiveSlope; push_cast
        nlinarith only [mul_le_mul_of_nonneg_right lb sd]) hpos upper
    nlinarith only [P,base,pa,mul_le_mul_of_nonneg_left hsine st]
  · have hz := neg_nonneg.mpr hneg
    have upper : -δ≤(d:ℝ) := by simpa only [abs_of_nonpos hneg] using hδ
    have hsine := mul_le_mul_of_nonneg_left (Real.sin_le hz) st
    rw [Real.sin_neg] at hsine
    have pa := one_side (a:=103/1000*(s*t)-(716/1000-(premium j:ℝ)))
      (b:=(negativeSlope S T j:ℝ)) (by unfold negativeSlope; push_cast; linarith) hz upper
    nlinarith only [N,base,pa,hsine]

end
end DiskCovering.N29.Lower.B18.Classification.Eighteen.Fan
