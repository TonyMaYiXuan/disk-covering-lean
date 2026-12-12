module

public import DiskCovering.N29.Lower.B18.MarkedEdge
public import DiskCovering.N29.Lower.B18.FanTangents

@[expose] public section

namespace DiskCovering.N29.Lower.B18.Classification.Eighteen.Shared
open Geometry.Basic (dot length length_nonneg length_sq length_vsub_swap length_vsub_triangle sqDist_eq vsmul vsub)
open Geometry.Radial (length_vsmul_nonneg sqDist_swap sqDist_vsmul)
open Exact.Interval DiskCovering.N29.Lower.Classification.TenInnerRadial Geometry.Basic.VectorAngle DiskCovering.N29.Lower.B18.Classification.Eighteen.Marked Geometry.Rod.TwoLayerBoundaryCount
open scoped Classical
def allowance (S W : Bounds) := max (angleRow W S.lo).upper (angleRow S W.lo).upper
def rectangle (S W : Bounds) := ((angleRow W S.lo).check W S.lo && (angleRow S W.lo).check S W.lo) &&
  decide (0<S.lo ∧ 0<W.lo ∧ 0≤allowance S W ∧ allowance S W≤3/2)
@[no_expose] def rectangleFast (S W : Bounds) : Bool :=
  let a := angleRow W S.lo
  let b := angleRow S W.lo
  let al := max a.upper b.upper
  decide (0 < S.lo ∧ 0 < W.lo ∧ 0 ≤ al ∧ al ≤ 3 / 2) && (a.check W S.lo && b.check S W.lo)
@[csimp] theorem rectangle_eq_fast : rectangle = rectangleFast := by
  funext S W; unfold rectangle rectangleFast allowance; rw [Bool.and_comm]
def outerW (S T V : Bounds) : Bounds := ⟨max (V.lo-1) (max (S.lo-1) (T.lo-1)),min S.hi T.hi+1⟩
def innerW (S T : Bounds) : Bounds := ⟨max (S.lo-1) (T.lo-1),1+7/20⟩
def tax (both : Bool) (V : Bounds) : ℚ := if both then (V.lo-7/20-2)^2 else 0
def available (both : Bool) (S T V : Bounds) := 4-tax both V-(DiskCovering.N29.Lower.B18.Classification.Eighteen.Fan.gap S T)^2
def cosine (both : Bool) (S T V : Bounds) := 1-available both S T V/(2*S.lo*T.lo)
def paired (S T W : Bounds) := allowance S W+allowance T W
def commonWindow (both : Bool) (S T V : Bounds) : ℚ :=
  min (82/100) (min (proposeAngle (cosine both S T V))
    (min (paired S T (outerW S T V)) (if both then paired S T (innerW S T) else 82/100)))
def pairCheck (S T W : Bounds) := rectangle S W && rectangle T W
def windowTest (both : Bool) (S T V : Bounds) :=
  ((pairCheck S T (outerW S T V) && (!both || pairCheck S T (innerW S T))) &&
    Exact.Interval.InverseTrigUpper.acosCheck (cosine both S T V) (proposeAngle (cosine both S T V))) &&
      decide (0<S.lo ∧ 0<T.lo ∧ 7/20+2≤V.lo)

noncomputable section

private theorem radial_difference {p w : Point} (r : sqDist p w≤1) : |length p-length w|≤1 := by
  have d := length_le_radius_of_sqDist_le (show (0:ℝ)≤1 by norm_num) (by simpa only [one_pow] using r : sqDist p w≤(1:ℝ)^2)
  have u := length_vsub_triangle p w (0,0)
  have v := length_vsub_triangle w p (0,0)
  rw [length_vsub_zero,length_vsub_zero] at u
  rw [length_vsub_zero,length_vsub_zero,length_vsub_swap w p] at v
  exact _root_.abs_le.mpr ⟨by linarith,by linarith⟩

/-- A simultaneous similarity of the edge and witness reaches one of the
two lower sides of the radial rectangle and can only shorten the rod. -/
private theorem side {p w : Point} {T K : Bounds} (pp : 0<length p) (pw : 0<length w)
    (tp : Contains T (length p)) (wk : Contains K (length w)) (first : (0:ℝ)<T.lo)
    (cmp : (K.lo:ℝ)/length w≤(T.lo:ℝ)/length p) (rod : sqDist p w≤1)
    (ok : (angleRow K T.lo).check K T.lo=true) : angle p w≤((angleRow K T.lo).upper:ℝ) := by
  let a := (T.lo:ℝ)/length p
  have ap : 0<a := div_pos first pp
  have u : a≤1 := (div_le_one pp).mpr tp.1
  have cut : a*length p=(T.lo:ℝ) := div_mul_cancel₀ _ pp.ne'
  have wk' : Contains K (a*length w) := ⟨(div_le_iff₀ pw).mp cmp,
    (by simpa only [one_mul] using (mul_le_mul_of_nonneg_right u pw.le).trans (show 1*length w≤(K.hi:ℝ) by simpa using wk.2))⟩
  have rr : sqDist (vsmul a p) (vsmul a w)≤1 := by
    rw [sqDist_vsmul]
    nlinarith only [mul_le_mul_of_nonneg_left rod (sq_nonneg a),pow_le_pow_left₀ ap.le u 2]
  have form : dot (vsmul a p) (vsmul a w)=a^2*dot p w := by dsimp [vsmul,dot]; ring
  rw [sqDist_eq,←length_sq,←length_sq,length_vsmul_nonneg _ _ ap.le,length_vsmul_nonneg _ _ ap.le,cut,form] at rr
  have dotnorm : ((a*length w)^2+(T.lo:ℝ)^2-1)/(2*(a*length w)*T.lo)≤dot p w/(length p*length w) := by
    apply (div_le_div_iff₀ (by positivity) (mul_pos pp pw)).mpr
    have non := mul_le_mul_of_nonneg_right rr (mul_nonneg pp.le pw.le)
    rw [←cut] at non ⊢
    nlinarith only [non]
  have β := (angleRow K T.lo).sound ok wk'
  unfold beta Geometry.Circle.CircleDiskCapacity.width at β
  rw [div_mul_cancel₀ _ Real.pi_ne_zero] at β
  simp only [one_pow] at β
  exact (Real.arccos_le_arccos dotnorm).trans β

private theorem rect_sound {S W : Bounds} {p w : Point} (sp : Contains S (length p)) (wp : Contains W (length w))
    (rod : sqDist p w≤1) (ok : rectangle S W=true) :
    length p*length w*Real.cos (allowance S W:ℝ)≤dot p w ∧
      0≤(allowance S W:ℝ) ∧ (allowance S W:ℝ)≤Real.pi / 2 := by
  obtain ⟨rows,raw⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp rows
  obtain ⟨sl,wl,al,ah⟩ := of_decide_eq_true raw
  have so : (0:ℝ)<S.lo := by exact_mod_cast sl
  have wo : (0:ℝ)<W.lo := by exact_mod_cast wl
  have pp := so.trans_le sp.1
  have pw := wo.trans_le wp.1
  have top : (allowance S W:ℝ)≤3/2 := by
    have h : (allowance S W : ℝ) ≤ ((3 / 2 : ℚ) : ℝ) := Rat.cast_le.mpr ah
    push_cast at h
    exact h
  have val : angle p w≤(allowance S W:ℝ) := by
    rcases le_total ((W.lo:ℝ)/length w) ((S.lo:ℝ)/length p) with h|h
    · exact (side pp pw sp wp so h rod a).trans (by exact_mod_cast (le_max_left _ _ : (angleRow W S.lo).upper≤allowance S W))
    · have h' := side pw pp wp sp wo h (by rw [sqDist_swap]; exact rod) b
      rw [Geometry.Basic.VectorAngle.angle_symm w p] at h'
      exact h'.trans (by exact_mod_cast (le_max_right _ _ : (angleRow S W.lo).upper≤allowance S W))
  have half : (allowance S W:ℝ)≤Real.pi / 2 := by linarith [Real.pi_gt_three]
  have hπ : (allowance S W:ℝ)≤Real.pi := by linarith [Real.pi_pos]
  rw [Geometry.Basic.VectorAngle.gram p w]
  exact ⟨mul_le_mul_of_nonneg_left (Real.cos_le_cos_of_nonneg_of_le_pi (angle_mem_Icc _ _).1 hπ val)
    (mul_nonneg pp.le pw.le),by exact_mod_cast al,half⟩

private theorem pair_sound {S T W : Bounds} {p z w : Point}
    (hs : Contains S (length p)) (ht : Contains T (length z)) (hw : Contains W (length w))
    (p0 : 0<length p) (z0 : 0<length z) (w0 : 0<length w)
    (pr : sqDist p w≤1) (zr : sqDist z w≤1) (ok : pairCheck S T W=true) :
    angle p z≤(paired S T W:ℝ) := by
  obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨x,x0,x1⟩ := rect_sound hs hw pr l
  obtain ⟨y,y0,y1⟩ := rect_sound ht hw zr r
  simpa only [paired,Rat.cast_add] using Geometry.Rod.AngularWitness.cap_pair p0 z0 w0 x0 x1 y0 y1 x y

structure Scalar (s t v δ : ℝ) (both : Bool) : Prop where
  low : 151/100≤s ∧ 151/100≤t
  rim : 351/100≤v
  step : |δ|≤82/100
  witnesses : ∃ p z o wo : Point, length p=s ∧ length z=t ∧ length o=v ∧ dot p z=s*t*Real.cos δ ∧
    sqDist p wo≤1 ∧ sqDist z wo≤1 ∧ sqDist o wo≤1 ∧
    (both=true → sqDist p z+(v-7/20-2)^2≤4 ∧ ∃ wi : Point,
      0<length wi ∧ length wi≤1+7/20 ∧ sqDist p wi≤1 ∧ sqDist z wi≤1)

theorem outer_contains {p z o w : Point} {S T V : Bounds}
    (hs : Contains S (length p)) (ht : Contains T (length z)) (hv : Contains V (length o))
    (pr : sqDist p w≤1) (zr : sqDist z w≤1) (orr : sqDist o w≤1) : Contains (outerW S T V) (length w) := by
  obtain ⟨p0,p1⟩ := _root_.abs_le.mp (radial_difference pr)
  obtain ⟨z0,z1⟩ := _root_.abs_le.mp (radial_difference zr)
  obtain ⟨o0,o1⟩ := _root_.abs_le.mp (radial_difference orr)
  constructor <;> dsimp [outerW] <;> push_cast
  · exact max_le (by linarith [hv.1]) (max_le (by linarith [hs.1]) (by linarith [ht.1]))
  · have z : length w-1≤min (S.hi:ℝ) T.hi := le_min (by linarith [hs.2]) (by linarith [ht.2]); linarith

theorem inner_contains {p z w : Point} {S T : Bounds}
    (hs : Contains S (length p)) (ht : Contains T (length z)) (cap : length w≤1+7/20)
    (pr : sqDist p w≤1) (zr : sqDist z w≤1) : Contains (innerW S T) (length w) := by
  have p1 := (_root_.abs_le.mp (radial_difference pr)).2
  have z1 := (_root_.abs_le.mp (radial_difference zr)).2
  constructor <;> dsimp [innerW] <;> push_cast
  · exact max_le (by linarith [hs.1]) (by linarith [ht.1])
  · exact cap

theorem windowInputs {s t v δ : ℝ} {both : Bool} (H : Scalar s t v δ both)
    {S T V : Bounds} (hs : Contains S s) (ht : Contains T t) (hv : Contains V v)
    (vl : 7/20+2≤(V.lo:ℝ)) :
    (outerW S T V).lo≤(outerW S T V).hi ∧
    (both=true → (innerW S T).lo≤(innerW S T).hi) ∧
    (DiskCovering.N29.Lower.B18.Classification.Eighteen.Fan.gap S T:ℝ)^2+2*s*t*(1-Real.cos δ)+(tax both V:ℝ)≤4 := by
  obtain ⟨p,z,o,w,pp,zp,op,dot',pr,zr,orr,inside⟩ := H.witnesses
  have wr := outer_contains (pp.symm ▸ hs) (zp.symm ▸ ht) (op.symm ▸ hv) pr zr orr
  have gap : (DiskCovering.N29.Lower.B18.Classification.Eighteen.Fan.gap S T:ℝ)≤|s-t| := by
    unfold DiskCovering.N29.Lower.B18.Classification.Eighteen.Fan.gap; push_cast
    exact max_le (abs_nonneg _) (max_le (by linarith [hs.1,ht.2,le_abs_self (s-t)]) (by linarith [ht.1,hs.2,neg_le_abs (s-t)]))
  have gg := pow_le_pow_left₀ (show 0≤(DiskCovering.N29.Lower.B18.Classification.Eighteen.Fan.gap S T:ℝ) by unfold DiskCovering.N29.Lower.B18.Classification.Eighteen.Fan.gap; push_cast; exact le_max_left _ _) gap 2
  rw [sq_abs] at gg
  have form : sqDist p z=(s-t)^2+2*s*t*(1-Real.cos δ) := by
    rw [sqDist_eq,←length_sq,←length_sq,pp,zp,dot']; ring
  refine ⟨by exact_mod_cast wr.1.trans wr.2,?_,?_⟩
  · intro b
    obtain ⟨_,wi,_,wiHi,pr',zr'⟩ := inside b
    have l := (_root_.abs_le.mp (radial_difference pr')).2
    have r := (_root_.abs_le.mp (radial_difference zr')).2
    have avail : max ((S.lo:ℝ)-1) ((T.lo:ℝ)-1)≤1+7/20 := by
      rw [pp] at l; rw [zp] at r
      exact max_le (by linarith [hs.1]) (by linarith [ht.1])
    have b : ((max (S.lo - 1) (T.lo - 1) : ℚ) : ℝ) ≤ ((1 + 7 / 20 : ℚ) : ℝ) := by
      push_cast
      exact avail
    exact Rat.cast_le.mp b
  · cases both with
    | true =>
      have lens := (inside rfl).1
      rw [form] at lens
      have a := pow_le_pow_left₀ (show 0≤(V.lo:ℝ)-7/20-2 by linarith)
        (show (V.lo:ℝ)-7/20-2≤v-7/20-2 by linarith [hv.1]) 2
      norm_num only [tax,ite_true,Rat.cast_pow,Rat.cast_sub,Rat.cast_div,Rat.cast_ofNat] at *
      nlinarith only [gg,lens,a]
    | false =>
      have da := length_le_radius_of_sqDist_le (show (0:ℝ)≤1 by norm_num) (by simpa using pr : sqDist p w≤(1:ℝ)^2)
      have db := length_le_radius_of_sqDist_le (show (0:ℝ)≤1 by norm_num) (by simpa using zr : sqDist z w≤(1:ℝ)^2)
      have tr := length_vsub_triangle p w z
      rw [length_vsub_swap w z] at tr
      have cc := pow_le_pow_left₀ (length_nonneg _) (show length (vsub p z)≤2 by linarith) 2
      rw [length_sq] at cc
      change sqDist p z≤(2:ℝ)^2 at cc
      rw [form] at cc
      norm_num [tax]; nlinarith only [cc,gg]

theorem window_sound {s t v δ : ℝ} {both : Bool} (H : Scalar s t v δ both)
    {S T V : Bounds} (hs : Contains S s) (ht : Contains T t) (hv : Contains V v)
    (ck : windowTest both S T V=true) : |δ|≤(commonWindow both S T V:ℝ) := by
  obtain ⟨main,num⟩ := Bool.and_eq_true_iff.mp ck
  obtain ⟨pair,chord⟩ := Bool.and_eq_true_iff.mp main
  obtain ⟨po,pi⟩ := Bool.and_eq_true_iff.mp pair
  obtain ⟨sl,tl,vl⟩ := of_decide_eq_true num
  have s0 : (0:ℝ)<S.lo := by exact_mod_cast sl
  have t0 : (0:ℝ)<T.lo := by exact_mod_cast tl
  have base : 7/20+2≤(V.lo:ℝ) := by
    have h : ((7 / 20 + 2 : ℚ) : ℝ) ≤ (V.lo : ℝ) := Rat.cast_le.mpr vl
    push_cast at h
    exact h
  have absPi : |δ|≤Real.pi := by linarith [H.step,Real.pi_gt_three]
  have lens := (windowInputs H hs ht hv base).2.2
  have st := mul_le_mul hs.1 ht.1 t0.le (s0.trans_le hs.1).le
  have arg : (cosine both S T V:ℝ)≤Real.cos δ := by
    have ineq : 1-Real.cos δ≤(available both S T V:ℝ)/(2*(S.lo:ℝ)*T.lo) := by
      apply (le_div_iff₀ (by positivity)).mpr
      unfold available; push_cast
      nlinarith only [lens,mul_le_mul_of_nonneg_right st (sub_nonneg.mpr (Real.cos_le_one δ))]
    unfold cosine; push_cast; linarith only [ineq]
  have angle := Exact.Interval.InverseTrigUpper.acos_sound chord arg
  rw [←Real.cos_abs,Real.arccos_cos (abs_nonneg _) absPi] at angle
  obtain ⟨p,z,o,w,pp,zp,op,dot',pr,zr,orr,inside⟩ := H.witnesses
  have signed : Geometry.Basic.VectorAngle.angle p z=|δ| := by
    unfold Geometry.Basic.VectorAngle.angle
    rw [dot',pp,zp,mul_div_cancel_left₀ _ (mul_pos (s0.trans_le hs.1) (t0.trans_le ht.1)).ne',
      ←Real.cos_abs,Real.arccos_cos (abs_nonneg _) absPi]
  have hr := outer_contains (pp.symm ▸ hs) (zp.symm ▸ ht) (op.symm ▸ hv) pr zr orr
  have oPos : 0<length w := by have h := (_root_.abs_le.mp (radial_difference orr)).2; rw [op] at h; linarith [H.rim]
  have out := pair_sound (pp.symm ▸ hs) (zp.symm ▸ ht) hr (pp.symm ▸ s0.trans_le hs.1)
    (zp.symm ▸ t0.trans_le ht.1) oPos pr zr po
  rw [signed] at out
  unfold commonWindow; push_cast
  apply le_min H.step (le_min angle (le_min out ?_))
  cases both with
  | false => simpa using H.step
  | true =>
    have ckI : pairCheck S T (innerW S T)=true := by simpa using pi
    obtain ⟨_,wi,positive,wiHi,pw,zw⟩ := inside rfl
    have ix := pair_sound (pp.symm ▸ hs) (zp.symm ▸ ht)
      (inner_contains (pp.symm ▸ hs) (zp.symm ▸ ht) wiHi pw zw)
      (pp.symm ▸ s0.trans_le hs.1) (zp.symm ▸ t0.trans_le ht.1) positive pw zw ckI
    simpa only [signed, ite_eq_left trivial] using ix

end
end DiskCovering.N29.Lower.B18.Classification.Eighteen.Shared
