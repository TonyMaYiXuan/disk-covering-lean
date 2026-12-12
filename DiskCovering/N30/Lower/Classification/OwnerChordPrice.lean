module

public import DiskCovering.N30.Lower.Classification.OwnerEdgeGeometry
public import DiskCovering.Energy.Simplex.QuinticSimplex

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.OwnerChordPrice
open Root (upperRadius upperRadiusQ)
open Geometry.Radial (RadialStrictVoronoiCover)
open Geometry.Basic (cross)
open DiskCovering.N30.Lower.Classification.OwnerEdgeGeometry
open scoped BigOperators
noncomputable section

structure Row where
  m : ℚ
  q : ℚ
  b : ℚ

def v (w : Row) := (17/2)*w.b
def chordBound (l u : ℚ) := u^2-l^4/12+u^6/360
def curvature (w : Row) (l u : ℚ) := l-u^3/6-2*w.b*chordBound l u+v w
def constant : ℚ := 1-upperRadiusQ^2

def acceptable (w : Row) (l u : ℚ) : Prop :=
  let c:=DiskCovering.N30.Lower.Classification.AngleSupport.cosBound l
  let k:=DiskCovering.N30.Lower.Classification.AngleSupport.lowerRoot c 18 0 c
  let a:=curvature w l u
  w.m*u+8*w.b*upperRadiusQ^2 ≤ w.q ∨ c^2<constant ∨
    (0<a ∧ ((v w*c)^2 ≤ a*(w.q+v w*constant-w.m*u) ∨
      (0≤k ∧ k≤c ∧ 2*c*k<k^2+constant ∧ v w*c≤a*k ∧
        w.m*u ≤ a*k^2-2*v w*c*k+v w*constant+w.q)))

instance (w : Row) (l u : ℚ) : Decidable (acceptable w l u) := by unfold acceptable; infer_instance

def check (w : Row) : ℕ→ℚ→ℚ→Bool
  | 0,l,u => decide (acceptable w l u)
  | n+1,l,u => if acceptable w l u then true else
    check w n l ((l+u)/2) && check w n ((l+u)/2) u

private theorem leaf_sound (w : Row) (hm : 0≤w.m) (hb : 0≤w.b)
    {l u : ℚ} {g h e : ℝ} (acc : acceptable w l u) (hl : 0≤l)
    (hg : (l:ℝ)≤g) (hgu : g≤(u:ℝ)) (hhi : g≤1/2) (hh : 0≤h)
    (hgeo : h^2+1-upperRadius^2≤2*h*Real.cos (g/2))
    (dist : e≤2*h^2*(1-Real.cos g)+17/4*(2*h*Real.cos (g/2)-h^2-1+upperRadius^2))
    (short : e≤4*upperRadius^2) :
    (w.m:ℝ)*g-(w.q:ℝ)≤h^2*Real.sin g-2*(w.b:ℝ)*e := by
  let c:=DiskCovering.N30.Lower.Classification.AngleSupport.cosBound l
  let k:=DiskCovering.N30.Lower.Classification.AngleSupport.lowerRoot c 18 0 c
  let a:=curvature w l u
  have hl' : 0 ≤ (l : ℝ) := Rat.cast_nonneg.mpr hl
  have g0 := hl'.trans hg
  have m0 : 0 ≤ (w.m : ℝ) := Rat.cast_nonneg.mpr hm
  have b0 : 0 ≤ (w.b : ℝ) := Rat.cast_nonneg.mpr hb
  have Hm := mul_le_mul_of_nonneg_left hgu m0
  have HC : (constant:ℝ)=1-upperRadius^2 := by simp [constant,upperRadius]
  have Hv : (v w:ℝ)=(17/2)*(w.b:ℝ) := by simp [v]
  have hlc : Real.cos (g/2) ≤ (c:ℝ) := by
    exact DiskCovering.N30.Lower.Classification.AngleSupport.interval_cos hl hg hhi
  have Hc := mul_le_mul_of_nonneg_left hlc (show 0≤2*h by linarith)
  have useGap := hgeo.trans Hc
  change _ ∨ c^2<constant ∨ (0<a ∧ (_ ∨ (0≤k ∧ k≤c ∧ _ ∧ _ ∧ _))) at acc
  rcases acc with cheap|impossible|⟨ha,full|⟨hk,hkc,hr,deriv,last⟩⟩
  · have hcheap : (w.m:ℝ)*(u:ℝ)+8*(w.b:ℝ)*upperRadius^2≤(w.q:ℝ) := by
      change _+8*(w.b:ℝ)*(upperRadiusQ:ℝ)^2≤_; exact_mod_cast cheap
    have hsin := Real.sin_nonneg_of_nonneg_of_le_pi g0 (by linarith [Real.pi_gt_three])
    nlinarith only [Hm,hcheap,mul_le_mul_of_nonneg_left short b0,mul_nonneg (sq_nonneg h) hsin]
  · have hc' : (c:ℝ)^2<(constant:ℝ) := by exact_mod_cast impossible
    nlinarith only [hc',useGap,sq_nonneg (h-(c:ℝ)),HC]
  all_goals
    have ha' : 0 < (a : ℝ) := Rat.cast_pos.mpr ha
    have A : (a:ℝ)=(l:ℝ)-(u:ℝ)^3/6-2*(w.b:ℝ)*(chordBound l u:ℝ)+(v w:ℝ) := by
      dsimp only [a,curvature]; push_cast; ring
    have hsin : (l:ℝ)-(u:ℝ)^3/6 ≤ Real.sin g := by
      linarith only [Real.sin_ge_sub_cube g0,pow_le_pow_left₀ g0 hgu 3,hg]
    have chord : 2*(1-Real.cos g)≤(chordBound l u:ℝ) := by
      have series:=(abs_le.mp (Energy.Simplex.QuinticSimplex.cosine5_error 0 g)).1
      simp only [zero_add,Energy.Simplex.QuinticSimplex.cosine5,Real.cos_zero,Real.sin_zero,
        zero_mul,one_mul,sub_zero,abs_of_nonneg g0] at series
      unfold chordBound; push_cast
      linarith only [series,pow_le_pow_left₀ g0 hgu 2,pow_le_pow_left₀ hl' hg 4,
        pow_le_pow_left₀ g0 hgu 6]
    have dist' : e≤h^2*(chordBound l u:ℝ)+17/4*(2*h*(c:ℝ)-h^2-(constant:ℝ)) := by
      nlinarith only [dist,HC,Hc,mul_le_mul_of_nonneg_left chord (sq_nonneg h)]
    have lower : (a:ℝ)*h^2-2*(v w:ℝ)*(c:ℝ)*h+(v w:ℝ)*(constant:ℝ) ≤
        h^2*Real.sin g-2*(w.b:ℝ)*e := by
      rw [A,Hv]
      nlinarith only [mul_le_mul_of_nonneg_left hsin (sq_nonneg h),mul_le_mul_of_nonneg_left dist' b0]
    apply le_trans _ lower
  · have H : ((v w:ℝ)*(c:ℝ))^2 ≤ (a:ℝ)*((w.q:ℝ)+(v w:ℝ)*(constant:ℝ)-(w.m:ℝ)*(u:ℝ)) := by
      exact_mod_cast full
    apply (mul_le_mul_iff_right₀ ha').mp
    nlinarith only [H,sq_nonneg ((a:ℝ)*h-(v w:ℝ)*(c:ℝ)),mul_le_mul_of_nonneg_left Hm ha'.le]
  · have Hrk : 2*(c:ℝ)*(k:ℝ)<(k:ℝ)^2+(constant:ℝ) := by exact_mod_cast hr
    have Hkh : (k:ℝ)≤h := by
      by_contra! bad
      have hkc' : (k : ℝ) ≤ (c : ℝ) := Rat.cast_le.mpr hkc
      nlinarith only [useGap,HC,Hrk,mul_nonneg (sub_nonneg.mpr bad.le)
        (show 0≤2*(c:ℝ)-(k:ℝ)-h by linarith)]
    have Hder : (v w:ℝ)*(c:ℝ)≤(a:ℝ)*(k:ℝ) := by exact_mod_cast deriv
    have Hp : (w.m:ℝ)*(u:ℝ)≤(a:ℝ)*(k:ℝ)^2-2*(v w:ℝ)*(c:ℝ)*(k:ℝ)+(v w:ℝ)*(constant:ℝ)+(w.q:ℝ) := by
      exact_mod_cast last
    have Hnon := mul_nonneg (sub_nonneg.mpr Hkh)
      (show 0≤(a:ℝ)*h+(a:ℝ)*(k:ℝ)-2*(v w:ℝ)*(c:ℝ) by
        linarith only [Hder,mul_le_mul_of_nonneg_left Hkh ha'.le])
    nlinarith only [Hm,Hnon,Hp]

private theorem sound (w : Row) (hm : 0≤w.m) (hb : 0≤w.b) {depth : ℕ} {l u : ℚ} {g h e : ℝ}
    (ok : check w depth l u=true) (hl : 0≤l) (hg : (l:ℝ)≤g) (hgu : g≤(u:ℝ))
    (hhi : g≤1/2) (hh : 0≤h) (hgeo : h^2+1-upperRadius^2≤2*h*Real.cos (g/2))
    (dist : e≤2*h^2*(1-Real.cos g)+17/4*(2*h*Real.cos (g/2)-h^2-1+upperRadius^2)) (hs : e≤4*upperRadius^2) :
    (w.m:ℝ)*g-(w.q:ℝ)≤h^2*Real.sin g-2*(w.b:ℝ)*e := by
  induction depth generalizing l u with
  | zero => exact leaf_sound w hm hb (of_decide_eq_true ok) hl hg hgu hhi hh hgeo dist hs
  | succ n ih =>
    by_cases acc : acceptable w l u
    · exact leaf_sound w hm hb acc hl hg hgu hhi hh hgeo dist hs
    · simp only [check,ite_eq_right acc,Bool.and_eq_true] at ok
      rcases le_total g (((l+u)/2:ℚ):ℝ) with H|H
      · exact ih ok.1 hl hg H
      · have hlu : l≤u := Rat.cast_le.mp (hg.trans hgu)
        exact ih ok.2 (by linarith) H hgu

theorem physical {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) (hU : D.rho<upperRadius)
    (w : Row) {d : ℕ} (hc : check w d 0 (1/2)=true) (hm : 0≤w.m) (hb : 0≤w.b) (i : Fin D.B) :
    let a:=D.center (D.boundary.owner i)
    let b:=D.center (D.boundary.owner (D.boundary.next i))
    (w.m:ℝ)*Geometry.Basic.SignedAngle.value a b-(w.q:ℝ)≤cross a b-2*(w.b:ℝ)*sqDist a b := by
  obtain ⟨hg,hu,hh,_,hgeo,crossEq,dist,hs⟩ := edge_bounds_exact D hU i
  dsimp only
  rw [crossEq]
  exact sound w hm hb hc (by norm_num) (by simpa using hg) (by simpa using hu) hu hh hgeo dist hs

end
end DiskCovering.N30.Lower.Classification.OwnerChordPrice
