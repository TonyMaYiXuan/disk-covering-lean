module

public import DiskCovering.N30.Lower.Classification.ThreeEdge.Sixteen
public import DiskCovering.N30.Lower.B18.Caps.Quad.Square
meta import DiskCovering.N30.Lower.Classification.ThreeEdge.Price
meta import DiskCovering.N30.Lower.Classification.ThreeEdge.Sixteen
meta import DiskCovering.N30.Lower.B18.Caps.Quad.Square

@[expose] public section

namespace DiskCovering.N30.Lower.B18.Caps.Quad.B18Actual.QuadRoot
open Root (upperRadius upperRadiusQ)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (cross length length_sq sqNorm vsub)

open DiskCovering.N30.Lower.Classification Classification.ThreeEdge Classification.ThreeEdge.Price Classification.ShortSeparator
open B16.StarFaceGeometry B16.TwoFiveStars

def tangent : Nat → ℚ
  | 1 | 2 => 23/40
  | 3 => 14/25
  | 4 => 191/500
  | _ => 13/50

def offset : Nat → ℚ
  | 1 => -6
  | 2 => -157/25
  | 3 => -801/100
  | 4 => -1009/100
  | 5 => -1159/100
  | _ => -326/25

def rod (k : Nat) : Classification.ShortCaps.RodPrice := ⟨k,0,0⟩
def rate (k : Nat) : ℚ := 3/tangent k+1+tangent k/(4+2*tangent k)
def cost (k : Nat) : ℚ := (1-3*(tangent k)^2)/(4*tangent k*(3-(tangent k)^2))
def lowerArea : ℚ := 1299038/1000000

def leaf (k : Nat) (l u : ℚ) : Bool :=
  let c := (rod k).cosUpper l
  let b := Classification.AngleSupport.lowerRoot c 21 0 c
  let z := 2*b*sine l
  decide (c^2<1-upperRadiusQ^2 ∨ (0≤b ∧ b≤c ∧ 2*c*b<b^2+1-upperRadiusQ^2 ∧
    2*upperRadiusQ^2*(41/5*u+offset k+rate k-lowerArea) ≤ 2*b^2*sine l*cosine u+2*cost k*z^2))

def verify (k : Nat) : Nat → ℚ → ℚ → Bool
  | 0,l,u => leaf k l u
  | n+1,l,u => leaf k l u || (verify k n l ((l+u)/2) && verify k n ((l+u)/2) u)

private theorem accepted : ∀ j : Fin 8, verify (j.val+1) 11 0 2=true := by native_decide

private theorem rates {k : Nat} (lo : 1≤k) (hi : k≤8) :
    0<tangent k ∧ 3*tangent k^2<1 ∧ 0≤cost k ∧ 0≤rate k := by
  interval_cases k <;> norm_num [tangent,rate,cost]

private theorem at_leaf {l u : ℚ} {k : Nat} {d x K C : ℝ}
    (G : Geometry (rod k) d x K C) (ck : 0≤cost k) (ok : leaf k l u=true)
    (l0 : 0≤l) (u2 : u≤2) (dl : (l:ℝ)≤d) (du : d≤(u:ℝ)) :
    2*upperRadius^2*(41/5*d+(offset k:ℝ)+(rate k:ℝ)-(lowerArea:ℝ))≤C+2*(cost k:ℝ)*x^2 := by
  let c:=(rod k).cosUpper l
  let b:=Classification.AngleSupport.lowerRoot c 21 0 c
  let z:=2*b*sine l
  have hh:=lower_radius (rod k) G.nonneg l0 dl (du.trans (by exact_mod_cast u2)) G.foot
  have data : c^2<1-upperRadiusQ^2 ∨ (0≤b ∧ b≤c ∧ 2*c*b<b^2+1-upperRadiusQ^2 ∧
    2*upperRadiusQ^2*(41/5*u+offset k+rate k-lowerArea) ≤ 2*b^2*sine l*cosine u+2*cost k*z^2) :=
    of_decide_eq_true ok
  obtain ⟨bn,bc,st,cert⟩:=data.resolve_left hh.1
  have bh:=hh.2 bc st
  have b0 : 0≤(b:ℝ):=Rat.cast_nonneg.mpr bn
  have sl : 0≤(sine l:ℝ):=Rat.cast_nonneg.mpr (le_max_left _ _)
  have cu : 0≤(cosine u:ℝ):=Rat.cast_nonneg.mpr (le_max_left _ _)
  obtain ⟨hs,hc⟩:=half_angles l0 u2 dl du
  have prod:=mul_le_mul (mul_le_mul (pow_le_pow_left₀ b0 bh 2) hs sl (sq_nonneg G.h))
    hc cu (mul_nonneg (sq_nonneg G.h) (sl.trans hs))
  have zx : (z:ℝ)≤x:=by
    dsimp [z];push_cast;linarith only [mul_le_mul bh hs sl G.nonneg,G.chord]
  have z0 : 0≤(z:ℝ):=by dsimp [z];push_cast; positivity
  have grow:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ z0 zx 2) (Rat.cast_nonneg.mpr ck)
  have lhs:=mul_le_mul_of_nonneg_left du (show 0≤2*upperRadius^2*(41/5:ℝ) by positivity)
  have rat : 2*upperRadius^2*(41/5*(u:ℝ)+(offset k:ℝ)+(rate k:ℝ)-(lowerArea:ℝ))
      ≤2*(b:ℝ)^2*(sine l:ℝ)*(cosine u:ℝ)+2*(cost k:ℝ)*(z:ℝ)^2 := by
    have h : ((2*upperRadiusQ^2*(41/5*u+offset k+rate k-lowerArea):ℚ):ℝ) ≤
        ((2*b^2*sine l*cosine u+2*cost k*z^2:ℚ):ℝ) := Rat.cast_le.mpr cert
    have hu : upperRadius=(upperRadiusQ:ℝ) := by norm_num [upperRadius,upperRadiusQ]
    rw [hu]
    push_cast at h ⊢
    exact h
  linarith only [lhs,rat,prod,G.cross_eq,grow]

private theorem descend {k : Nat} {d x K C : ℝ} (G : Geometry (rod k) d x K C)
    (ck : 0≤cost k) (n : Nat) {l u : ℚ} (ok : verify k n l u=true)
    (l0 : 0≤l) (u2 : u≤2) (dl : (l:ℝ)≤d) (du : d≤(u:ℝ)) :
    2*upperRadius^2*(41/5*d+(offset k:ℝ)+(rate k:ℝ)-(lowerArea:ℝ))≤C+2*(cost k:ℝ)*x^2 := by
  induction n generalizing l u with
  | zero => exact at_leaf G ck ok l0 u2 dl du
  | succ n ih =>
    rcases Bool.or_eq_true_iff.mp ok with here|kids
    · exact at_leaf G ck here l0 u2 dl du
    obtain ⟨left,right⟩:=Bool.and_eq_true_iff.mp kids
    have lu:=Rat.cast_le.mp (dl.trans du)
    by_cases eq : d≤(((l+u)/2:ℚ):ℝ)
    · exact ih left l0 (by linarith) dl eq
    · exact ih right (by linarith) u2 (le_of_not_ge eq) du

/-- A three-rod shell cut and the original face touching its middle rod pay a
single common supporting line. The root belongs to this very cut. -/
theorem physical {n : Nat} {R : ℝ} (D : RadialStrictVoronoiCover n R) {i : Fin D.B} {k : Nat}
    (P : Classification.ThreeEdge.Chain D i (path D i k)) (f : D.Face) (pf : P.p∈f.val) (sf : P.s∈f.val)
    (hU : D.rho<upperRadius) (h1 : 1≤k) (h8 : k≤8) :
    let a:=point D i 0
    let b:=point D i k
    41/5*DiskCovering.Geometry.Basic.SignedAngle.value a b+(offset k:ℝ) ≤
      (cross a b+2*cutArea a (D.center P.p) (D.center P.s) b)/(2*upperRadius^2)+
        maximumArea-area f upperRadius := by
  dsimp only
  let a:=point D i 0
  let b:=point D i k
  let d:=DiskCovering.Geometry.Basic.SignedAngle.value a b
  let x:=length (vsub b a)
  let K:=cutArea a (D.center P.p) (D.center P.s) b
  let t:=tangent k
  obtain ⟨tp,ts,cp,rp⟩:=rates h1 h8
  have tpos : 0<(t:ℝ):=Rat.cast_pos.mpr tp
  have small : (t:ℝ)^2<3:=by
    have hs : 3*(t:ℝ)^2<1:=by exact_mod_cast ts
    linarith only [hs]
  let j : Fin 8:=⟨k-1,by omega⟩
  have idx : j.val+1=k:=by dsimp [j]; omega
  have pay:=accepted j
  rw [idx] at pay
  have G:=physical_price D P hU ⟨h1,by omega⟩ (rod k) rfl
  have d0:=(footprint D P hU ⟨h1,by omega⟩).1
  have d2:=endpoint_angle D P hU
  change |d|<2 at d2
  have L:=descend G cp 11 pay (by decide) (by decide) (by simpa using d0) (by simpa using (abs_lt.mp d2).2.le)
  change 2*upperRadius^2*(41/5*d+(offset k:ℝ)+(rate k:ℝ)-(lowerArea:ℝ))≤cross a b+2*(cost k:ℝ)*x^2 at L
  have ch:=DiskCovering.N30.Lower.B18.Caps.Quad.B18Actual.QuadSquare.chain_abs a (D.center P.p) (D.center P.s) b tpos small
  have fa:=DiskCovering.N30.Lower.B18.Caps.Quad.B18Actual.QuadSquare.face_charge D f P.middle.1 pf sf tp (by decide : (0:ℚ)<1)
  norm_num only [Rat.cast_one,one_pow,one_mul,mul_one] at fa
  have left:=div_le_div_of_nonneg_right (Classification.ShortCaps.rod D P.left) (show 0≤4*(t:ℝ) by positivity)
  have right:=div_le_div_of_nonneg_right (Classification.ShortCaps.rod D P.right) (show 0≤4*(t:ℝ) by positivity)
  have chord : x^2=sqDist a b:=by
    rw [show x=length (vsub b a) by rfl,length_sq]
    dsimp [vsub,sqNorm,sqDist];ring
  have mulArea : D.rho^2*area f D.rho = upperRadius^2*area f upperRadius := by
    have hp:=Classification.OwnerAreaBudget.positive_radius D
    have up : 0<upperRadius:=by norm_num [upperRadius,upperRadiusQ]
    unfold area
    field_simp [hp.ne',up.ne']
  have cEq : DiskCovering.N30.Lower.B18.Caps.Quad.B18Actual.QuadSquare.chordPrice (t:ℝ)=(cost k:ℝ):=by
    simp [DiskCovering.N30.Lower.B18.Caps.Quad.B18Actual.QuadSquare.chordPrice,cost,t]
  have budget : |K|+upperRadius^2*area f upperRadius ≤ (rate k:ℝ)*D.rho^2-(cost k:ℝ)*x^2 := by
    rw [←mulArea,chord]
    rw [cEq,add_div,add_div] at ch
    have cancel : (2*D.rho)^2/(4*(t:ℝ))=D.rho^2/(t:ℝ):=by field_simp [tpos.ne']; ring
    rw [cancel] at left right
    change sqDist a (D.center P.p)/(4*(t:ℝ))≤_ at left
    change sqDist (D.center P.s) b/(4*(t:ℝ))≤_ at right
    dsimp only [K,t] at left right ch ⊢
    dsimp only [rate]
    push_cast
    have rhs_id :
        (1/(tangent k:ℝ)+1+(tangent k:ℝ)/(4+2*(tangent k:ℝ)))*D.rho^2 +
          D.rho^2/(tangent k:ℝ) + D.rho^2/(tangent k:ℝ) =
        (3/(tangent k:ℝ)+1+(tangent k:ℝ)/(4+2*(tangent k:ℝ)))*D.rho^2 := by ring
    linarith only [fa,left,right,ch,rhs_id]
  have inc:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ D.radius_nonneg hU.le 2) (Rat.cast_nonneg.mpr rp)
  have base : (lowerArea:ℝ)≤maximumArea:=by
    simpa [lowerArea] using maximum_lower.le
  have ub:=mul_le_mul_of_nonneg_left base (show 0≤2*upperRadius^2 by positivity)
  have up : 0<2*upperRadius^2:=by norm_num [upperRadius,upperRadiusQ]
  change 41/5*d+(offset k:ℝ)≤(cross a b+2*K)/(2*upperRadius^2)+maximumArea-area f upperRadius
  have frac : (cross a b+2*K)/(2*upperRadius^2)*(2*upperRadius^2) = cross a b+2*K:=div_mul_cancel₀ _ up.ne'
  apply (mul_le_mul_iff_left₀ up).mp
  linarith only [L,budget,inc,neg_le_abs K,ub,frac]

end DiskCovering.N30.Lower.B18.Caps.Quad.B18Actual.QuadRoot
