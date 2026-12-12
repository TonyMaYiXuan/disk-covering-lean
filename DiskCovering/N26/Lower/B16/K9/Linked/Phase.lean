module

public import DiskCovering.N26.Lower.B16.K9.Winding.Original
public import DiskCovering.Geometry.Wheel.RelativeBoundaryAngle
public import DiskCovering.Geometry.CentralPatch.DiskRayCone
public import DiskCovering.Exact.Interval.RationalTrig50
meta import DiskCovering.N26.Lower.B16.K9.Winding.Original

@[expose] public section

namespace DiskCovering.N26.Lower.B16.K9.Linked.Residual.B16NineLinked
open DiskCovering.N26.Lower.Exact (workingUpper)
open DiskCovering.Geometry.Basic (length length_nonneg length_sq sqNorm vsub)
open DiskCovering.Geometry.Wheel.RelativeBoundaryAngle DiskCovering.Geometry.Wheel.PolarChordDistance DiskCovering.N26.Lower.B16.K9.Residual.B16Nine DiskCovering.N26.Lower.B16.K9.Residual.B16Nine.OriginalWinding DiskCovering.N26.Lower.B16.K9.Residual.B16Nine.PocketTurns
open DiskCovering.N26.Lower.Classification Classification.ActualCentral DiskCovering.N26.Lower.Candidate DiskCovering.Geometry.UnitDiskVoronoi
open scoped BigOperators
noncomputable section

def wc : ℚ := 7776491138/10^11
def sc : ℚ := 12432472842/10^11

private theorem sin_tests :
    DiskCovering.Exact.Interval.RationalTrig50.checkSmallSinPi (2*wc) ⟨2*(234700091/10^9),1⟩=true ∧
    DiskCovering.Exact.Interval.RationalTrig50.checkSmallSinPi (2*sc) ⟨3*(234700091/10^9),1⟩=true := by native_decide

theorem aperture_bounds :
    Real.arcsin (2*workingUpper)≤2*Real.pi*(wc:ℝ) ∧
    Real.arcsin (3*workingUpper)≤2*Real.pi*(sc:ℝ) := by
  have applyTest (a m : ℚ) (small : 0≤a ∧ a≤1/4)
      (yes : DiskCovering.Exact.Interval.RationalTrig50.checkSmallSinPi (2*a) ⟨m,1⟩=true) :
      Real.arcsin (m:ℝ)≤2*Real.pi*(a:ℝ) := by
    have H := (DiskCovering.Exact.Interval.RationalTrig50.checkSmallSinPi_sound yes).1
    have h := Real.arcsin_le_arcsin H
    push_cast at h
    have lo : 0≤(a:ℝ) := by exact_mod_cast small.1
    have hi : (a:ℝ)≤1/4 := by
      simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ)).mpr small.2
    have eq := Real.arcsin_sin (x:=Real.pi*(2*(a:ℝ)))
      (by nlinarith [Real.pi_pos,mul_nonneg Real.pi_pos.le lo])
      (by nlinarith [mul_le_mul_of_nonneg_left hi Real.pi_pos.le])
    change Real.arcsin (_:ℝ)≤Real.arcsin (Real.sin (Real.pi*(2*(a:ℝ)))) at h
    rw [eq] at h
    linarith
  constructor
  · have h := applyTest wc _ (by norm_num [wc]) sin_tests.1
    norm_num only [Rat.cast_mul,Rat.cast_div,Rat.cast_pow,Rat.cast_ofNat,workingUpper] at h ⊢
    exact h
  · have h := applyTest sc _ (by norm_num [sc]) sin_tests.2
    norm_num only [Rat.cast_mul,Rat.cast_div,Rat.cast_pow,Rat.cast_ofNat,workingUpper] at h ⊢
    exact h

def represents (p : Point) (t : ℝ) := p=polarPoint (length p) (2*Real.pi*t)

def localPhase (p : Point) (a : ℝ) := angleLift p (2*Real.pi*a)/(2*Real.pi)

theorem local_near {p : Point} {a r : ℝ} (r0 : 0≤r) (r1 : r<1)
    (dist : length (vsub p (boundaryPoint a))≤r) :
    represents p (localPhase p a) ∧ 0<length p ∧
    |localPhase p a-a|≤Real.arcsin r/(2*Real.pi) := by
  have h : sqDist p (unitPoint (2*Real.pi*a))≤4*(r/2)^2 := by
    rw [show unitPoint (2*Real.pi*a)=boundaryPoint a by simp [unitPoint,polarPoint,boundaryPoint]]
    change sqNorm (vsub p (boundaryPoint a))≤_
    rw [←length_sq]
    nlinarith only [mul_self_le_mul_self (length_nonneg _) dist]
  have proj := projection_pos_of_close (by linarith : 0≤r/2) (by linarith : r/2<1/2) h
  have u := angleLift_cap (by linarith : 0≤r/2) (by linarith : r/2<1/2) h
  have den : 0<2*Real.pi := by positivity
  refine ⟨?_,length_pos_of_projection proj,?_⟩
  · unfold represents localPhase
    rw [mul_div_cancel₀ _ den.ne']
    exact angleLift_represents proj
  · rw [localPhase,show angleLift p (2*Real.pi*a)/(2*Real.pi)-a =
      (angleLift p (2*Real.pi*a)-2*Real.pi*a)/(2*Real.pi) by field_simp,
      abs_div,abs_of_pos den]
    apply div_le_div_of_nonneg_right _ den.le
    simpa only [show 2*(r/2)=r by ring] using u

/-- A nonzero point represented in two turn coordinates cannot have a
nonzero integral difference inside the open unit interval. -/
theorem one_lift {p : Point} {s t : ℝ} (pos : 0<length p)
    (hs : represents p s) (ht : represents p t) (near : |s-t|<1) : s=t := by
  have same := hs.symm.trans ht
  have hc : Real.cos (2*Real.pi*s)=Real.cos (2*Real.pi*t) :=
    mul_left_cancel₀ pos.ne' (congrArg Prod.fst same)
  have hn : Real.sin (2*Real.pi*s)=Real.sin (2*Real.pi*t) :=
    mul_left_cancel₀ pos.ne' (congrArg Prod.snd same)
  have co : Real.cos (2*Real.pi*s-2*Real.pi*t)=1 := by
    rw [Real.cos_sub,hc,hn]
    nlinarith only [Real.sin_sq_add_cos_sq (2*Real.pi*t)]
  obtain ⟨k,hk⟩ := (Real.cos_eq_one_iff _).mp co
  have ds : s-t=(k:ℝ) := by
    have h : (s-t)*(2*Real.pi)=(k:ℝ)*(2*Real.pi) := by linarith
    exact mul_right_cancel₀ (by positivity : 2*Real.pi≠0) h
  rw [ds,abs_lt] at near
  have h1 : (-1:ℤ)<k := by exact_mod_cast near.1
  have h2 : k<(1:ℤ) := by exact_mod_cast near.2
  have : k=0 := by omega
  rw [this,Int.cast_zero] at ds
  linarith

theorem transfer_window {p : Point} {s a b u v : ℝ} (pos : 0<length p)
    (rep : represents p s) (second : represents p b)
    (pa : |s-a|≤u) (pb : |b-a|≤v) (small : u+v<1) : |s-a|≤v := by
  have nn := abs_sub_le s a b
  rw [abs_sub_comm a b] at nn
  exact (one_lift pos rep second (by linarith)).symm ▸ pb

theorem signed_difference {p q : Point} {s t : ℝ} (hp : 0<length p) (hq : 0<length q)
    (ps : represents p s) (qt : represents q t) (small : |s-t|+|DiskCovering.Geometry.Basic.SignedAngle.turn p q|<1) :
    DiskCovering.Geometry.Basic.SignedAngle.turn p q=t-s := by
  have rep : represents q (s+DiskCovering.Geometry.Basic.SignedAngle.turn p q) := by
    unfold represents DiskCovering.Geometry.Basic.SignedAngle.turn
    rw [show 2*Real.pi*(s+DiskCovering.Geometry.Basic.SignedAngle.value p q/(2*Real.pi))=
      2*Real.pi*s+DiskCovering.Geometry.Basic.SignedAngle.value p q by field_simp [Real.pi_ne_zero]]
    exact DiskCovering.Geometry.Basic.SignedAngle.second_endpoint_phase hp ps
  have b : |(s+DiskCovering.Geometry.Basic.SignedAngle.turn p q)-t|<1 := by
    rw [show s+DiskCovering.Geometry.Basic.SignedAngle.turn p q-t=(s-t)+DiskCovering.Geometry.Basic.SignedAngle.turn p q by ring]
    exact (abs_add_le _ _).trans_lt small
  linarith only [one_lift hq rep qt b]

end
end DiskCovering.N26.Lower.B16.K9.Linked.Residual.B16NineLinked
