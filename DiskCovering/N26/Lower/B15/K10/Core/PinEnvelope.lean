module

public import DiskCovering.Exact.Interval.RationalTrig50
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section

namespace DiskCovering.N26.Lower.B15.K10.Core.Residual.B15TenCore.PinEnvelope

structure Pin where
  mid : ℚ
  width : ℚ
  cx : ℚ
  sy : ℚ
  floor : ℚ
  deriving DecidableEq, Repr

def eps : ℚ := 1/10^7
def tau : ℚ := 62831853/10^7
def Pin.tangentError (p : Pin) : ℚ := (7*p.width)^3/6 + 3*eps

def Pin.check (p : Pin) : Bool :=
  decide (0≤p.width ∧ p.width≤1/2) &&
    (Exact.Interval.RationalTrig50.checkCosPi (2*p.mid) ⟨p.cx-eps,p.cx+eps⟩ &&
    (Exact.Interval.RationalTrig50.checkSinPi (2*p.mid) ⟨p.sy-eps,p.sy+eps⟩ &&
     Exact.Interval.RationalTrig50.checkCosPi (2*p.width) ⟨p.floor,1⟩))

private theorem rounding_product {a b x e : ℝ} (h : |a-b| ≤ e) (hx : |x|≤1) :
    -e ≤ (a-b)*x ∧ (a-b)*x ≤ e := by
  apply abs_le.mp
  rw [abs_mul]
  exact (mul_le_mul_of_nonneg_left hx (abs_nonneg _)).trans (by simpa using h)

private theorem tau_accuracy : |2*Real.pi-(tau:ℝ)| ≤ (eps:ℝ) := by
  rw [abs_le]
  constructor <;> norm_num [tau,eps] <;> linarith only [Real.pi_gt_d20,Real.pi_lt_d20]

/-- Two radial and two tangent rows for an actual pin with its actual phase
coordinate. Each coefficient is the rational value used by the finite dual. -/
theorem Pin.rowsWith (p : Pin) (rate : ℚ) (slope : 2*Real.pi≤(rate:ℝ)) (ok : p.check=true) {u : ℝ}
    (hd : |u-(p.mid:ℝ)| ≤ (p.width:ℝ)) :
    (let x := Real.cos (2*Real.pi*u)
    let y := Real.sin (2*Real.pi*u)
    let z := u-(p.mid:ℝ);
    -(p.cx:ℝ)*x-(p.sy:ℝ)*y ≤ -(p.floor:ℝ)+2*(eps:ℝ) ∧
      (p.cx:ℝ)*x+(p.sy:ℝ)*y ≤ 1+2*(eps:ℝ) ∧
      -(p.sy:ℝ)*x+(p.cx:ℝ)*y-(tau:ℝ)*z ≤ (((rate*p.width)^3/6+3*eps:ℚ):ℝ) ∧
      (p.sy:ℝ)*x-(p.cx:ℝ)*y+(tau:ℝ)*z ≤ (((rate*p.width)^3/6+3*eps:ℚ):ℝ)) := by
  dsimp only
  obtain ⟨hw,checks⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨hc,checks⟩ := Bool.and_eq_true_iff.mp checks
  obtain ⟨hs,hf⟩ := Bool.and_eq_true_iff.mp checks
  obtain ⟨_,wh⟩ : 0≤p.width ∧ p.width≤1/2 := of_decide_eq_true hw
  have half : (p.width:ℝ)≤1/2 := by
    simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).2 wh
  let m := 2*Real.pi*(p.mid:ℝ)
  let a := 2*Real.pi*u
  let z := u-(p.mid:ℝ)
  let d := 2*Real.pi*z
  have cv := Exact.Interval.RationalTrig50.checkCosPi_sound hc
  have sv := Exact.Interval.RationalTrig50.checkSinPi_sound hs
  have fv := (Exact.Interval.RationalTrig50.checkCosPi_sound hf).1
  change ((p.cx-eps:ℚ):ℝ)≤_ ∧ _≤((p.cx+eps:ℚ):ℝ) at cv
  change ((p.sy-eps:ℚ):ℝ)≤_ ∧ _≤((p.sy+eps:ℚ):ℝ) at sv
  change (p.floor:ℝ)≤Real.cos (Real.pi*((2*p.width:ℚ):ℝ)) at fv
  push_cast at cv sv fv
  have c : |(p.cx:ℝ)-Real.cos m|≤(eps:ℝ) := by
    dsimp [m]; rw [show 2*Real.pi*(p.mid:ℝ)=Real.pi*(2*(p.mid:ℝ)) by ring,abs_le]
    constructor <;> linarith only [cv.1,cv.2]
  have ss : |(p.sy:ℝ)-Real.sin m|≤(eps:ℝ) := by
    dsimp [m]; rw [show 2*Real.pi*(p.mid:ℝ)=Real.pi*(2*(p.mid:ℝ)) by ring,abs_le]
    constructor <;> linarith only [sv.1,sv.2]
  have cx := rounding_product c (Real.abs_cos_le_one a)
  have cy := rounding_product c (Real.abs_sin_le_one a)
  have sx := rounding_product ss (Real.abs_cos_le_one a)
  have sy := rounding_product ss (Real.abs_sin_le_one a)
  have diff : a-m=d := by dsimp [a,m,d,z]; ring
  have dot_id : Real.cos a*Real.cos m+Real.sin a*Real.sin m=Real.cos d := by
    rw [←diff,Real.cos_sub]
  have cross_id : Real.sin a*Real.cos m-Real.cos a*Real.sin m=Real.sin d := by
    rw [←diff,Real.sin_sub]
  have twopi : 0≤2*Real.pi := by positivity
  have abs_d : |d|=2*Real.pi*|z| := by
    dsimp only [d]
    rw [abs_mul,abs_of_nonneg twopi]
  have dw : |d|≤2*Real.pi*(p.width:ℝ) := by
    rw [abs_d]; exact mul_le_mul_of_nonneg_left hd twopi
  have dpi : 2*Real.pi*(p.width:ℝ)≤Real.pi := by
    nlinarith only [mul_le_mul_of_nonneg_left half twopi]
  have f : (p.floor:ℝ)≤Real.cos (2*Real.pi*(p.width:ℝ)) := by
    rw [show 2*Real.pi*(p.width:ℝ)=Real.pi*(2*(p.width:ℝ)) by ring]
    exact fv
  have lower : (p.floor:ℝ)≤Real.cos d := by
    calc
      (p.floor:ℝ) ≤ Real.cos (2*Real.pi*(p.width:ℝ)) := f
      _ ≤ Real.cos |d| := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) dpi dw
      _ = _ := Real.cos_abs _
  have d7 : |d|≤(rate:ℝ)*(p.width:ℝ) := dw.trans (mul_le_mul_of_nonneg_right
    slope ((abs_nonneg _).trans hd))
  have cubed : |d|^3≤((rate:ℝ)*(p.width:ℝ))^3 := pow_le_pow_left₀ (abs_nonneg _) d7 3
  have rem := abs_le.mp (Real.abs_sub_sin_le d)
  have tg := rounding_product tau_accuracy (hd.trans (by linarith only [half]))
  have τz : (2*Real.pi-(tau:ℝ))*z=d-(tau:ℝ)*z := by dsimp [d]; ring
  rw [τz] at tg
  have err : (((rate*p.width)^3/6+3*eps:ℚ):ℝ)=((rate:ℝ)*(p.width:ℝ))^3/6+3*(eps:ℝ) := by
    push_cast; ring
  change -(p.cx:ℝ)*Real.cos a-(p.sy:ℝ)*Real.sin a ≤ -(p.floor:ℝ)+2*(eps:ℝ) ∧
    (p.cx:ℝ)*Real.cos a+(p.sy:ℝ)*Real.sin a ≤ 1+2*(eps:ℝ) ∧
    -(p.sy:ℝ)*Real.cos a+(p.cx:ℝ)*Real.sin a-(tau:ℝ)*z ≤ (((rate*p.width)^3/6+3*eps:ℚ):ℝ) ∧
    (p.sy:ℝ)*Real.cos a-(p.cx:ℝ)*Real.sin a+(tau:ℝ)*z ≤ (((rate*p.width)^3/6+3*eps:ℚ):ℝ)
  rw [err]
  constructor
  · linarith only [cx.1,sy.1,dot_id,lower]
  constructor
  · linarith only [cx.2,sy.2,dot_id,Real.cos_le_one d]
  constructor
  · linarith only [sx.1,cy.2,cross_id,rem.1,cubed,tg.2]
  · linarith only [sx.2,cy.1,cross_id,rem.2,cubed,tg.1]

theorem Pin.rows (p : Pin) (ok : p.check=true) {u : ℝ}
    (hd : |u-(p.mid:ℝ)| ≤ (p.width:ℝ)) :
    (let x := Real.cos (2*Real.pi*u)
    let y := Real.sin (2*Real.pi*u)
    let z := u-(p.mid:ℝ);
    -(p.cx:ℝ)*x-(p.sy:ℝ)*y ≤ -(p.floor:ℝ)+2*(eps:ℝ) ∧
      (p.cx:ℝ)*x+(p.sy:ℝ)*y ≤ 1+2*(eps:ℝ) ∧
      -(p.sy:ℝ)*x+(p.cx:ℝ)*y-(tau:ℝ)*z ≤ (p.tangentError:ℝ) ∧
      (p.sy:ℝ)*x-(p.cx:ℝ)*y+(tau:ℝ)*z ≤ (p.tangentError:ℝ)) :=
  p.rowsWith 7 (by norm_num; linarith only [Real.pi_lt_d2]) ok hd

end DiskCovering.N26.Lower.B15.K10.Core.Residual.B15TenCore.PinEnvelope
