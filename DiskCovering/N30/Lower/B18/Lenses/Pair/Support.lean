module

public import DiskCovering.N30.Lower.B18.Lenses.Pair
public import DiskCovering.Geometry.UnitDiskVoronoi.Circle

@[expose] public section

namespace DiskCovering.N30.Lower.B18.Lenses.Pair.B18Actual.PairLens
open DiskCovering.N30.Lower.B18.Lenses.B18Actual.PairLens (intersection single vertical)

structure Inside (x y c s r : ℝ) : Prop where
  plus : (x-c)^2+(y-s)^2≤r^2
  minus : (x-c)^2+(y+s)^2≤r^2

theorem radial {x y c s r : ℝ} (I : Inside x y c s r) (r0 : 0≤r) (r1 : r≤1)
    (cc : 0≤c) (unit : c^2+s^2=1) : 0≤x := by
  by_contra! h
  have negative:=mul_nonpos_of_nonneg_of_nonpos cc h.le
  have rs:=pow_le_pow_left₀ r0 r1 2
  nlinarith only [I.plus,I.minus,unit,negative,rs,sq_pos_of_neg h,sq_nonneg y]

/-- Both disks can be narrowed to any smaller aperture. In the symmetric
lens the least projection for a given absolute ordinate is at -|y|. -/
theorem narrow {x y C S c s r : ℝ} (I : Inside x y C S r) (rx : 0≤x)
    (hc : C≤c) (hs : s≤S) (s0 : 0≤s)
    (old : C^2+S^2=1) (new : c^2+s^2=1) : Inside x (-|y|) c s r := by
  have worst : (x-C)^2+(-|y|-S)^2≤r^2:=by
    rcases le_total 0 y with hy|hy
    · rw [abs_of_nonneg hy]
      nlinarith only [I.minus]
    · rw [abs_of_nonpos hy]
      nlinarith only [I.plus]
  have dx:=mul_nonneg rx (sub_nonneg.mpr hc)
  have dy:=mul_nonneg (abs_nonneg y) (sub_nonneg.mpr hs)
  have dy0:=mul_nonneg (abs_nonneg y) s0
  constructor <;> nlinarith only [worst,old,new,dx,dy,dy0]

/-- Decreasing the direction angle in [0,pi/2] is safe when taking a lower
support of a symmetric lens. This avoids differentiating the square root at
the endpoint where the two constraint disks are tangent. -/
theorem direction_lower {x y Q B q b : ℝ} (rx : 0≤x) (qq : q≤Q) (bb : B≤b) (b0 : 0≤B) :
    q*x+b*(-|y|)≤Q*x+B*y := by
  have dx:=mul_nonneg (sub_nonneg.mpr qq) rx
  have dy:=mul_nonneg (sub_nonneg.mpr bb) (abs_nonneg y)
  have tail:=mul_le_mul_of_nonneg_left (neg_abs_le y) b0
  nlinarith only [dx,dy,tail]

structure Probe where
  radius : ℚ
  sLo : ℚ
  cLo : ℚ
  qLo : ℚ
  bHi : ℚ
  sumLo : ℚ
  rootHi : ℚ
  lower : ℚ

/-- sumLo bounds sin(aperture+direction); rootHi is an outward upper
bound for sqrt(r²-sLo²), invoked only on the common-chord branch. -/
def checked (p : Probe) :=
  decide (0≤p.radius ∧ p.radius≤1 ∧ 0≤p.sLo ∧ 0≤p.qLo ∧
    (p.radius<p.sLo ∨ p.lower≤p.sumLo-p.radius ∨
      (p.radius*p.bHi≤p.sLo ∧ 0≤p.rootHi ∧
       p.radius^2-p.sLo^2≤p.rootHi^2 ∧ p.lower≤p.qLo*(p.cLo-p.rootHi))))

theorem at_fixed {x y c s q b : ℝ} (p : Probe) (ok : checked p=true)
    (I : Inside x y c s p.radius) (cc : 0≤c) (ss : 0≤s) (qq : 0≤q) (bb : 0≤b)
    (aperture : c^2+s^2=1) (direction : q^2+b^2=1)
    (sl : (p.sLo:ℝ)≤s) (cl : (p.cLo:ℝ)≤c) (ql : (p.qLo:ℝ)≤q) (bu : b≤(p.bHi:ℝ))
    (joined : (p.sumLo:ℝ)≤c*q+s*b) : (p.lower:ℝ)≤q*x+b*y := by
  obtain ⟨r0,r1,s0,q0,cases⟩:=of_decide_eq_true ok
  have hr : (0:ℝ)≤p.radius:=by exact_mod_cast r0
  have one : (p.radius:ℝ)≤1:=by exact_mod_cast r1
  rcases cases with impossible|simple|⟨active,nonneg,bound,quote⟩
  · have absurd : (p.radius:ℝ)<p.sLo:=by exact_mod_cast impossible
    have actual:=vertical hr I.plus I.minus
    linarith
  · have h : (p.lower:ℝ)≤(p.sumLo:ℝ)-(p.radius:ℝ):=by exact_mod_cast simple
    linarith only [h,joined,single hr direction I.plus]
  · have switch : (p.radius:ℝ)*p.bHi≤p.sLo:=by exact_mod_cast active
    have cut : (p.radius:ℝ)*b≤s:=(mul_le_mul_of_nonneg_left bu hr).trans (switch.trans sl)
    have sr:=vertical hr I.plus I.minus
    have rad : 0≤(p.radius:ℝ)^2-s^2:=sub_nonneg.mpr (pow_le_pow_left₀ ss sr 2)
    let h:=Real.sqrt ((p.radius:ℝ)^2-s^2)
    have h0 : 0≤h:=Real.sqrt_nonneg _
    have hsq : h^2+s^2=(p.radius:ℝ)^2:=by dsimp [h];rw [Real.sq_sqrt rad];ring
    have qup : (0:ℝ)≤p.rootHi:=by exact_mod_cast nonneg
    have qs : (0:ℝ)≤p.sLo:=by exact_mod_cast s0
    have qlow : (0:ℝ)≤p.qLo:=by exact_mod_cast q0
    have qu : (p.radius:ℝ)^2-(p.sLo:ℝ)^2≤(p.rootHi:ℝ)^2:=by exact_mod_cast bound
    have rt : h≤(p.rootHi:ℝ):= (sq_le_sq₀ h0 qup).mp
      (by nlinarith only [hsq,qu,pow_le_pow_left₀ qs sl 2])
    have hc : h≤c:= (sq_le_sq₀ h0 cc).mp
      (by nlinarith only [hsq,aperture,pow_le_pow_left₀ hr one 2])
    have paid : (p.lower:ℝ)≤(p.qLo:ℝ)*((p.cLo:ℝ)-(p.rootHi:ℝ)):=by exact_mod_cast quote
    have lower:=mul_le_mul_of_nonneg_left (sub_le_sub cl rt) qlow
    exact paid.trans (lower.trans ((mul_le_mul_of_nonneg_right ql (sub_nonneg.mpr hc)).trans
      (intersection hr ss qq bb h0 direction hsq cut I.plus I.minus)))

/-- The input real aperture and direction may range continuously over their
whole boxes. Each quoted rational support is consumed only on the narrower
angle and proves the bound at the original point. -/
theorem on_box {x y C S Q B c s q b : ℝ} (p : Probe) (ok : checked p=true)
    (I : Inside x y C S p.radius) (CC : 0≤C) (old : C^2+S^2=1)
    (dc : C≤c) (ds : s≤S) (dq : q≤Q) (db : B≤b) (B0 : 0≤B)
    (cc : 0≤c) (ss : 0≤s) (qq : 0≤q) (bb : 0≤b)
    (aperture : c^2+s^2=1) (direction : q^2+b^2=1)
    (sl : (p.sLo:ℝ)≤s) (cl : (p.cLo:ℝ)≤c) (ql : (p.qLo:ℝ)≤q) (bu : b≤(p.bHi:ℝ))
    (joined : (p.sumLo:ℝ)≤c*q+s*b) : (p.lower:ℝ)≤Q*x+B*y := by
  obtain ⟨r0,r1,_⟩:=of_decide_eq_true ok
  have x0:=radial I (by exact_mod_cast r0) (by exact_mod_cast r1) CC old
  have sample:=narrow I x0 dc ds ss old aperture
  exact (at_fixed p ok sample cc ss qq bb aperture direction sl cl ql bu joined).trans
    (direction_lower x0 dq db B0)

end DiskCovering.N30.Lower.B18.Lenses.Pair.B18Actual.PairLens
