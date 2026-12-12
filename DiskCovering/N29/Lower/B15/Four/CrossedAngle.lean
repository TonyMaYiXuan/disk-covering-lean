module

public import DiskCovering.N29.Lower.B15.Four.Crossed
public import DiskCovering.N29.Lower.Classification.TenInnerReplay
meta import DiskCovering.N29.Lower.B15.Four.Crossed

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Crossed
open DiskCovering.N29.Lower.Classification.OwnerAnnulus (side)
open DiskCovering.N29.Lower.Classification.TenInnerRadial

def Q0 : ℚ := 1/Root.cap
def asinProposal (x : ℚ) := x+x^3/6+3*x^5/(40*(1-x^2))+1/10^10
def xlo (b : ℚ) := lowerRoot (Q0^2-b^2)
def yhi (a : ℚ) := lowerRoot (1-a^2)+1/rootScale
def base (a b : ℚ) := (xlo b-yhi a)*a/Q0
def top (a b : ℚ) := lowerRoot (1-(base a b)^2)+1/rootScale
def priceLeaf (slope intercept : ℚ) (a b : ℚ) :=
  decide (0≤a ∧ b≤1 ∧ 0≤xlo b ∧ (xlo b)^2≤Q0^2-b^2 ∧
    0≤yhi a ∧ 1-a^2≤(yhi a)^2 ∧ yhi a≤xlo b ∧
    0≤top a b ∧ 1-(base a b)^2≤(top a b)^2 ∧
    (1+2*top a b)^2+2*slope*asinProposal (b/Q0) < intercept) &&
    Exact.Interval.InverseTrigUpper.asinCheck (b/Q0) (asinProposal (b/Q0))
def priceRun (slope intercept : ℚ) (a b : ℚ) : ℕ→Bool
  | 0=>priceLeaf slope intercept a b
  | fuel+1=>priceLeaf slope intercept a b || (priceRun slope intercept a ((a+b)/2) fuel && priceRun slope intercept ((a+b)/2) b fuel)

def leaf := priceLeaf 41 (21453/1000)
def run := priceRun 41 (21453/1000)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem checked : run 0 1 16=true := by native_decide

noncomputable section
theorem priced_sound (slope intercept : ℚ) (positive : 0<slope) {a b : ℚ} {u s h dist θ : ℝ} (low : (a:ℝ)≤u) (high : u≤(b:ℝ))
    (sp : 0≤s) (obs : Real.sqrt ((Q0:ℝ)^2-u^2)-Real.sqrt (1-u^2)≤s)
    (leg : (s*u/(Q0:ℝ))^2≤h) (lens : dist≤1+2*Real.sqrt (1-h)) (ds : 0≤dist)
    (turn : θ=2*Real.arcsin (u/(Q0:ℝ))) (fuel : ℕ) (ok : priceRun slope intercept a b fuel=true) :
    dist^2+(slope:ℝ)*θ<(intercept:ℝ) := by
  have qp : 0<(Q0:ℝ) := by norm_num [Q0,Root.cap]
  have «local» {a b : ℚ} (low : (a:ℝ)≤u) (high : u≤(b:ℝ)) (ok : priceLeaf slope intercept a b=true) :
      dist^2+(slope:ℝ)*θ<(intercept:ℝ) := by
    obtain ⟨num,as⟩:=Bool.and_eq_true_iff.mp ok
    obtain ⟨al,bh,xpos,xsq,ypos,ysq,order,zpos,zsq,fee⟩:=of_decide_eq_true num
    have aa : 0≤(a:ℝ) := by exact_mod_cast al
    have bb : (b:ℝ)≤1 := by exact_mod_cast bh
    have yp : 0≤(yhi a:ℝ) := by exact_mod_cast ypos
    have ymax : 1-(a:ℝ)^2≤(yhi a:ℝ)^2 := by exact_mod_cast ysq
    have xmax : (xlo b:ℝ)^2≤(Q0:ℝ)^2-(b:ℝ)^2 := by exact_mod_cast xsq
    have zb : 0≤(top a b:ℝ) := by exact_mod_cast zpos
    have qz : 1-(base a b:ℝ)^2≤(top a b:ℝ)^2 := by exact_mod_cast zsq
    have cmp : (yhi a:ℝ)≤xlo b := by exact_mod_cast order
    have up:=aa.trans low
    have uu:=pow_le_pow_left₀ up high 2
    have ll:=pow_le_pow_left₀ aa low 2
    have x : (xlo b:ℝ)≤Real.sqrt ((Q0:ℝ)^2-u^2) := Real.le_sqrt_of_sq_le (by linarith only [xmax,uu])
    have y : Real.sqrt (1-u^2)≤(yhi a:ℝ) := Real.sqrt_le_iff.mpr ⟨yp,by linarith only [ymax,ll]⟩
    have mul:=mul_le_mul (by linarith only [obs,x,y] : (xlo b:ℝ)-yhi a≤s) low aa sp
    have qmul:=div_le_div_of_nonneg_right mul qp.le
    have base0 : 0≤(base a b:ℝ) := by unfold base;push_cast;exact div_nonneg (mul_nonneg (sub_nonneg.mpr cmp) aa) qp.le
    have basehi : (base a b:ℝ)≤s*u/(Q0:ℝ) := by simpa only [base,Rat.cast_div,Rat.cast_mul,Rat.cast_sub] using qmul
    have sqbase:=pow_le_pow_left₀ base0 basehi 2
    have root := Real.sqrt_le_iff.mpr ⟨zb,(by linarith only [leg,sqbase,qz] : 1-h≤(top a b:ℝ)^2)⟩
    have d:=pow_le_pow_left₀ ds (by linarith only [lens,root] : dist≤1+2*(top a b:ℝ)) 2
    have θhi:=Exact.Interval.InverseTrigUpper.asin_sound as (show u/(Q0:ℝ)≤((b/Q0:ℚ):ℝ) by
      rw [Rat.cast_div];exact div_le_div_of_nonneg_right high qp.le)
    have margin : (1+2*(top a b:ℝ))^2+2*(slope:ℝ)*(asinProposal (b/Q0):ℝ)<(intercept:ℝ) := by exact_mod_cast fee
    have scaled:=mul_le_mul_of_nonneg_left θhi (show 0≤(slope:ℝ) by exact_mod_cast positive.le)
    rw [turn];linarith only [margin,d,scaled]
  induction fuel generalizing a b with
  | zero=>exact «local» low high ok
  | succ k ih=>
    rcases Bool.or_eq_true_iff.mp ok with win|more
    · exact «local» low high win
    obtain ⟨l,h⟩:=Bool.and_eq_true_iff.mp more
    by_cases side : u≤(((a+b)/2:ℚ):ℝ)
    · exact ih low side l
    · exact ih (le_of_not_ge side) high h

theorem sound {a b : ℚ} {u s h dist θ : ℝ} (low : (a:ℝ)≤u) (high : u≤(b:ℝ))
    (sp : 0≤s) (obs : Real.sqrt ((Q0:ℝ)^2-u^2)-Real.sqrt (1-u^2)≤s)
    (leg : (s*u/(Q0:ℝ))^2≤h) (lens : dist≤1+2*Real.sqrt (1-h)) (ds : 0≤dist)
    (turn : θ=2*Real.arcsin (u/(Q0:ℝ))) (fuel : ℕ) (ok : run a b fuel=true) :
    dist^2+41*θ<21453/1000 := by
  have cost:=priced_sound 41 (21453/1000) (by decide) low high sp obs leg lens ds turn fuel ok
  norm_num at cost ⊢
  exact cost

end
end DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Crossed
