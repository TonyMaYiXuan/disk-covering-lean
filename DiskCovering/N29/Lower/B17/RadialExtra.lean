module

public import DiskCovering.N29.Lower.B17.RadialExtraData
public import DiskCovering.N29.Lower.B18.OffsetLeaf
meta import DiskCovering.N29.Lower.B17.RadialExtraData
meta import DiskCovering.N29.Lower.B18.OffsetLeaf

@[expose] public section

/-! The second deep disk pays two fixed circles and the translated circle
of the near disk at a single pair of distances. The quadratic dependence
on the very same squared eccentricity is retained to the endpoint test. -/
namespace DiskCovering.N29.Lower.B17.B17Unit22.RadialExtra
open DiskCovering.N29.Lower.Classification Exact.Interval Classification.TenInnerRadial Geometry.Circle.HarmonicCircleMass Geometry.Circle.HarmonicCapTree
open scoped BigOperators
namespace Box
def tables (T : Bounds) := Vector.ofFn (fun i : Fin 2 => angleRow T (radius i))
def fixedPay (T : Bounds) : ℚ := ∑ i,weight i*((tables T).get i).upper
def fixedOK (T : Bounds) := decide (∀ i : Fin 2,((tables T).get i).check T (radius i)=true)
def level (T S : Bounds) (y : ℚ) :=
  let v := B18.Classification.Eighteen.Offset.projectionBox T S y
  addBounds (scaleBounds v linear) (scaleBounds (mulBounds S (subBounds (mulBounds v v) (pointBounds (y/2)))) quad)
def ceiling (T S : Bounds) (y : ℚ) := (mulBounds (B18.Classification.Eighteen.Offset.root S) (level T S y)).hi
def bottom (T S : Bounds) := (B18.Classification.Eighteen.Offset.gap T S)^2
def movingPay (T S : Bounds) := proposeAngle (S.lo/2)+max (ceiling T S (bottom T S)) (ceiling T S (eccentricity^2))
def leaf (T S : Bounds) := ((fixedOK T && decide (0<S.lo ∧ CheckSqrt (B18.Classification.Eighteen.Offset.sineBox S) (B18.Classification.Eighteen.Offset.root S))) &&
    Exact.Interval.InverseTrigUpper.acosCheck (S.lo/2) (proposeAngle (S.lo/2))) && decide (fixedPay T+lam*movingPay T S≤cap)
def outside (T S : Bounds) : Bool := decide (eccentricity<T.lo-S.hi ∨ eccentricity<S.lo-T.hi)
def run (T S : Bounds) : Nat→Bool
  | 0 => outside T S || leaf T S
  | k+1 => (outside T S || leaf T S) ||
    (if S.hi-S.lo≤T.hi-T.lo then run (leftHalf T) S k && run (rightHalf T) S k
     else run T (leftHalf S) k && run T (rightHalf S) k)
end Box
open DiskCovering.N29.Lower.B17.B17Unit22.RadialExtra.Box

noncomputable def fixedMass (t : ℝ) : ℝ := ∑ i,(weight i:ℝ)*beta (radius i) t
noncomputable def supply (t s y : ℝ) := fixedMass t+(lam:ℝ)*capMass linear quad t s y

theorem fixed_sound {T : Bounds} {t : ℝ} (ok : fixedOK T=true) (ht : Contains T t) :
    fixedMass t≤(fixedPay T:ℝ) := by
  unfold fixedOK at ok
  have good : ∀ i : Fin 2,((tables T).get i).check T (radius i)=true := of_decide_eq_true ok
  have weights : ∀ i : Fin 2,0≤weight i := by native_decide
  simp only [fixedMass,fixedPay,Rat.cast_sum,Rat.cast_mul]
  exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left
    (((tables T).get i).sound (good i) ht) (by exact_mod_cast weights i))

theorem leaf_sound {T S : Bounds} {t s y : ℝ} (ok : leaf T S=true)
    (ht : Contains T t) (hs : Contains S s) (hi : y≤(eccentricity:ℝ)^2) (dy : (t-s)^2≤y) :
    supply t s y≤(cap:ℝ) := by
  obtain ⟨checks,cost⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨head,angle⟩ := Bool.and_eq_true_iff.mp checks
  obtain ⟨fixed,arithmetic⟩ := Bool.and_eq_true_iff.mp head
  obtain ⟨sp,rt⟩ := of_decide_eq_true arithmetic
  have sp' : (0:ℝ)<S.lo := by exact_mod_cast sp
  have sr := Exact.Interval.sqrt rt (x:=1-s^2/4) (by
    constructor <;> dsimp [B18.Classification.Eighteen.Offset.sineBox] <;> push_cast <;>
      nlinarith only [pow_le_pow_left₀ sp'.le hs.1 2,pow_le_pow_left₀ (sp'.trans_le hs.1).le hs.2 2])
  have ar := Exact.Interval.InverseTrigUpper.acos_sound angle (show ((S.lo/2:ℚ):ℝ)≤s/2 by push_cast; linarith [hs.1])
  have bound (z : ℚ) : capMass linear quad t s z≤(proposeAngle (S.lo/2):ℝ)+(ceiling T S z:ℝ) := by
    let w := (t^2-s^2-(z:ℝ))/(2*s)
    have proj : Contains (B18.Classification.Eighteen.Offset.projectionBox T S z) w := B18.Classification.Eighteen.Offset.projection_mem ht hs sp z
    have half : Contains (pointBounds (z/2)) ((z:ℝ)/2) := by simpa only [Rat.cast_div,Rat.cast_ofNat] using pointBounds_contains (z/2)
    have B := addBounds_contains (scaleBounds_contains proj linear)
      (scaleBounds_contains (mulBounds_contains hs (subBounds_contains (mulBounds_contains proj proj) half)) quad)
    have rhs := (mulBounds_contains sr B).2
    change Real.sqrt (1-s^2/4)*(w*(linear:ℝ)+(s*(w*w-(z:ℝ)/2))*(quad:ℝ))≤(ceiling T S z:ℝ) at rhs
    change Real.arccos (s/2)+Real.sqrt (1-s^2/4)*((linear:ℝ)*w+(quad:ℝ)*s*(w^2-(z:ℝ)/2))≤_
    nlinarith only [ar,rhs]
  have gap' : (B18.Classification.Eighteen.Offset.gap T S:ℝ)≤|t-s| := by
    unfold B18.Classification.Eighteen.Offset.gap; push_cast
    exact max_le (abs_nonneg _) (max_le (by linarith [ht.1,hs.2,le_abs_self (t-s)])
      (by linarith [hs.1,ht.2,neg_le_abs (t-s)]))
  have low : (bottom T S:ℝ)≤y := by
    unfold bottom; push_cast
    have h := pow_le_pow_left₀ (show (0:ℝ)≤(B18.Classification.Eighteen.Offset.gap T S:ℝ) by unfold B18.Classification.Eighteen.Offset.gap; push_cast; exact le_max_left _ _) gap' 2
    rw [sq_abs] at h;exact h.trans dy
  have endpoints : ∀ z∈[bottom T S,eccentricity^2],capMass linear quad t s (z:ℝ)≤(movingPay T S:ℝ) := by
    intro z hz
    rcases List.mem_cons.mp hz with rfl|hz
    · unfold movingPay;push_cast;exact (bound _).trans (add_le_add_right (le_max_left _ _) _)
    · obtain rfl := List.mem_singleton.mp hz
      unfold movingPay
      push_cast
      have hcast : ((eccentricity^2 : ℚ) : ℝ) = (eccentricity : ℝ)^2 := Rat.cast_pow _ _
      have h := bound (eccentricity^2)
      rw [hcast] at h
      exact h.trans (add_le_add_right (le_max_right _ _) _)
  have phys := Geometry.Circle.HarmonicCapEnvelope.capMass_le_of_y_endpoints (b:=(linear:ℝ)) (c:=(quad:ℝ)) (t:=t) (s:=s)
    (low:=(bottom T S:ℝ)) (high:=((eccentricity^2:ℚ):ℝ)) (by norm_num [quad]) (sp'.trans_le hs.1)
    ⟨low,by simpa only [Rat.cast_pow] using hi⟩ (endpoints _ (by simp)) (endpoints _ (by simp))
  have upper : (fixedPay T:ℝ)+(lam:ℝ)*(movingPay T S:ℝ)≤(cap:ℝ) := by exact_mod_cast (of_decide_eq_true cost)
  exact (add_le_add (fixed_sound fixed ht) (mul_le_mul_of_nonneg_left phys (by norm_num [lam]))).trans upper

theorem run_sound {T S : Bounds} {k : Nat} (ok : run T S k=true) {t s y : ℝ}
    (ht : Contains T t) (hs : Contains S s) (hi : y≤(eccentricity:ℝ)^2)
    (dy : (t-s)^2≤y) (dif : |t-s|≤(eccentricity:ℝ)) : supply t s y≤(cap:ℝ) := by
  have pay {J K : Bounds} (h : (outside J K || leaf J K)=true) (u : Contains J t) (v : Contains K s) :
      supply t s y≤(cap:ℝ) := by
    rcases Bool.or_eq_true_iff.mp h with drop|keep
    · obtain ⟨a,b⟩ := _root_.abs_le.mp dif
      rcases (of_decide_eq_true drop : eccentricity<J.lo-K.hi ∨ eccentricity<K.lo-J.hi) with z|z
      · have z' : (eccentricity:ℝ)<(J.lo:ℝ)-K.hi := by
          simpa only [Rat.cast_sub] using (Rat.cast_lt (K := ℝ)).2 z
        exfalso;linarith [u.1,v.2]
      · have z' : (eccentricity:ℝ)<(K.lo:ℝ)-J.hi := by
          simpa only [Rat.cast_sub] using (Rat.cast_lt (K := ℝ)).2 z
        exfalso;linarith [u.2,v.1]
    · exact leaf_sound keep u v hi dy
  induction k generalizing T S with
  | zero => exact pay ok ht hs
  | succ k ih =>
    rcases Bool.or_eq_true_iff.mp ok with h|h
    · exact pay h ht hs
    · split at h
      · obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp h
        rcases midpoint_cases ht with v|v
        · exact ih l v hs
        · exact ih r v hs
      · obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp h
        rcases midpoint_cases hs with v|v
        · exact ih l ht v
        · exact ih r ht v

end DiskCovering.N29.Lower.B17.B17Unit22.RadialExtra
