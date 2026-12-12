module

public import DiskCovering.N29.Lower.B15.Four.AngleSimplex
public import DiskCovering.N29.Lower.B15.Four.MeshData
public import DiskCovering.Exact.Interval.ScalarTrigInterval
meta import DiskCovering.N29.Lower.B15.Four.AngleSimplex
meta import DiskCovering.N29.Lower.B15.Four.MeshData

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tariff.Mesh
open Exact.Interval.RationalTrig
def qAngle (i : Fin 97) : ℚ:=i.val/96
def piTick (u : ℤ) : ℤ:=if 0≤u then 3141592653589793239 else 3141592653589793238
def sample (u : ℤ) (i : Fin 97) : ℚ:=(halfSin.get i:ℚ)/10^18+(u:ℚ)*i.val*piTick u/(9600*10^18)
def tick (u : ℤ) (i : Fin 97) : ℤ:=⌈sample u i*10^9⌉
def endSlot (i j : Fin 97) : Fin 97:=⟨96-i.val-j.val,by omega⟩
def accepts (u v w roof : ℤ) : Bool:=decide (∀ i j : Fin 97,i.val+j.val≤96 →
    tick u i+tick v j+tick w (endSlot i j)+gridError≤roof)

theorem table (i : Fin 97) :
    Real.sin (2*(i.val:ℝ)*(Real.pi/96))/2≤(halfSin.get i:ℝ)/10^18 := by
  by_cases h : i=0 ∨ i=48 ∨ i=96
  · have nonneg : ∀ j : Fin 97, (j=0 ∨ j=48 ∨ j=96) → 0 ≤ halfSin.get j := by decide +kernel
    have sin_zero (j : Fin 97) (hj : j=0 ∨ j=48 ∨ j=96) :
        Real.sin (2*(j.val:ℝ)*(Real.pi/96)) = 0 := by
      rcases hj with rfl|rfl|rfl
      · simp
      · rw [show (2:ℝ)*((48:Fin 97).val:ℝ)*(Real.pi/96)=Real.pi by norm_num; ring, Real.sin_pi]
      · rw [show (2:ℝ)*((96:Fin 97).val:ℝ)*(Real.pi/96)=2*Real.pi by norm_num; ring, Real.sin_two_pi]
    rw [sin_zero i h, zero_div]
    exact div_nonneg (by exact_mod_cast nonneg i h) (by positivity)
  have cmp : (sinTurnBounds (qAngle i)).2/2≤(halfSin.get i:ℚ)/10^18 :=
    (by native_decide : ∀ j : Fin 97,¬(j=0 ∨ j=48 ∨ j=96) →
       (sinTurnBounds (qAngle j)).2/2≤(halfSin.get j:ℚ)/10^18) i h
  have interval : 0≤qAngle i ∧ qAngle i≤1:=by
    have H : (i.val:ℚ)<97:=by exact_mod_cast i.isLt
    unfold qAngle
    constructor
    · positivity
    · have L : i.val≤96:=by omega
      have Q : (i.val:ℚ)≤96:=by exact_mod_cast L
      linarith only [Q]
  have S:=(sinTurn_enclosed _ interval).2
  have eq : 2*Real.pi*(qAngle i:ℝ)=2*(i.val:ℝ)*(Real.pi/96):=by unfold qAngle;push_cast;ring
  rw [eq] at S
  have rat : ((sinTurnBounds (qAngle i)).2:ℝ)/2≤(halfSin.get i:ℝ)/10^18:=by exact_mod_cast cmp
  linarith only [S,rat]

theorem price (u : ℤ) (i : Fin 97) :
    f ((u:ℝ)/100) (i.val*(Real.pi/96))≤(tick u i:ℝ)/10^9 := by
  have ceil : sample u i*10^9≤(tick u i:ℚ):=Int.le_ceil _
  have bound : (sample u i:ℝ)*10^9≤(tick u i:ℝ):=by exact_mod_cast ceil
  have piLo : (3141592653589793238:ℝ)≤Real.pi*10^18:=by linarith only [Real.pi_gt_d20]
  have piHi : Real.pi*10^18≤3141592653589793239:=by linarith only [Real.pi_lt_d20]
  have proc : (u:ℝ)*i.val*(Real.pi*10^18)≤(u:ℝ)*(i.val:ℝ)*(piTick u:ℝ):=by
    by_cases s : 0≤u
    · have uu : (0:ℝ)≤u:=by exact_mod_cast s
      simpa only [piTick,ite_eq_left s,Int.cast_ofNat] using mul_le_mul_of_nonneg_left piHi
        (mul_nonneg uu (Nat.cast_nonneg i.val))
    · have uu : (u:ℝ)≤0:=by exact_mod_cast (le_of_not_ge s)
      simpa only [piTick,ite_eq_right s,Int.cast_ofNat] using mul_le_mul_of_nonpos_left piLo
        (mul_nonpos_of_nonpos_of_nonneg uu (Nat.cast_nonneg i.val))
  have S:=table i
  rw [show 2*(i.val:ℝ)*(Real.pi/96)=2*(i.val*(Real.pi/96)) by ring] at S
  unfold sample at bound;push_cast at bound
  unfold f
  nlinarith only [bound,S,proc]

theorem defect : 3*(Real.pi/96)^2/4≤(gridError:ℝ)/10^9 := by
  have hi : Real.pi≤3141592653589793239/10^18:=by linarith only [Real.pi_lt_d20]
  have sq:=pow_le_pow_left₀ Real.pi_pos.le hi 2
  norm_num [gridError] at sq ⊢
  linarith only [sq]

theorem sound {u v w roof : ℤ} (ok : accepts u v w roof=true) {a b c : ℝ} (ha : 0≤a) (hb : 0≤b)
    (hc : 0≤c) (sum : a+b+c=Real.pi) :
    f ((u:ℝ)/100) a+f ((v:ℝ)/100) b+f ((w:ℝ)/100) c≤(roof:ℝ)/10^9 := by
  let h:=Real.pi/96
  have grid (i j k : ℕ) (total : i+j+k=96) :
      f ((u:ℝ)/100) (i*h)+f ((v:ℝ)/100) (j*h)+f ((w:ℝ)/100) (k*h)≤((roof:ℝ)-gridError)/10^9:=by
    let I : Fin 97:=⟨i,by omega⟩
    let J : Fin 97:=⟨j,by omega⟩
    let K : Fin 97:=⟨k,by omega⟩
    have eq : endSlot I J=K:=Fin.ext (by dsimp [endSlot,I,J,K];omega)
    unfold accepts at ok
    have got:=of_decide_eq_true ok I J (show I.val+J.val≤96 by dsimp [I,J];omega)
    rw [eq] at got
    have cap : (tick u I:ℝ)+tick v J+tick w K+gridError≤roof:=by exact_mod_cast got
    have A:=price u I
    have B:=price v J
    have C:=price w K
    change f _ (i*h)≤_ at A
    change f _ (j*h)≤_ at B
    change f _ (k*h)≤_ at C
    linarith only [A,B,C,cap]
  have p:=simplex (N:=96) (h:=h) ((u:ℝ)/100) ((v:ℝ)/100) ((w:ℝ)/100) (by dsimp [h];positivity)
    ha hb hc (by dsimp [h];linarith only [sum]) grid
  dsimp only [h] at p
  linarith only [p,defect]

theorem first_check : accepts 0 15 75 firstCap=true:=by native_decide
end DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tariff.Mesh
