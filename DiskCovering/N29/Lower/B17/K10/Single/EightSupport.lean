module

public import DiskCovering.N29.Lower.Residual.Bridge.TwinPrice
meta import DiskCovering.N29.Lower.Residual.Bridge.TwinPrice
public import DiskCovering.N29.Lower.B17.K10.Single.EightAngles
meta import DiskCovering.N29.Lower.B17.K10.Single.EightAngles
public import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.Exact.Certificate.CompactStream
public import DiskCovering.N29.Lower.Classification.RadialGrid

@[expose] public section

section
namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleEight.Support
open DiskCovering.Exact.Certificate
open Fan.B17Unit22.FanScalar Exact.Interval
open Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.Port.Twins
open scoped Classical
abbrev Line:=Fin 129
def aData : CompactStream.Payload := ⟨129, String.intercalate "" [
    "0^8S*009Ak5)lpsKp7bs003b^zd$tuM=PyzK5^RWLIqF(d7okca2L$/U.7:6YcDgTU&~i]?2fqZmp78)j0FY!c.3)BkQc]4-$pmS,X-hOgaYt;c)SSLZuaHh",
    "xqo+a1:L;&w@+~s)QY-,y];a)Ta~qQ-CS3;K?Ezv.*0MEV^;u5qdNN)a-l5gq_7!9.+l#%,wdYx,(SrM(ByJI0E9pUWq/LlPzEvq0#hB"
  ]⟩
def indices : CompactStream.Payload := ⟨4097, String.intercalate "" [
    "00C1&1OOm[2L_cPBvl6o00003np*%6u9UzKtE8^NEvXCu3=SSS0~U.H0L7xP0552azzX?sumXaF3-:9r]Qw:4uaE(b7WDuV4Q~(u0J[k_00;f75CDSZW[?y~",
    "(Q&H,GF)b-j1!opLga.%sI4JtBxg/g.v#JJcgSJ.09HY"
  ]⟩
def coefficients : Array ℤ:=aData.decode.getD #[]
def indicesArray : Array ℤ:=indices.decode.getD #[]
def slope (i : Line) : ℚ:=((i.val:ℚ)-64)/32
def intercept (i : Line) : ℚ:=(coefficients.getD i.val 0:ℚ)/10^6
def pick (l h : ℚ) : Line:=⟨(indicesArray.getD (Int.toNat ⌊(l+h)*512⌋) 0).toNat%129,Nat.mod_lt _ (by decide)⟩
def eta : ℚ:=1/4
def coeff (i : Line) : Coeff:=⟨-slope i,-eta,1⟩
def bin (j : Fin 256) : Band:=⟨(j.val:ℚ)/256,((j.val:ℚ)+1)/256⟩
theorem valid : ∀ i : Line,eta*Exact.Interval.ScalarTrigInterval.piBounds.hi≤ intercept i ∧ ∀ j : Fin 256,(bin j).ok ∧
    priceAt samples (coeff i) (bin j) 0≤ intercept i := by native_decide
attribute [irreducible] aData indices coefficients indicesArray
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleEight.Support
end

namespace DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleEight.Support
open Fan.B17Unit22.FanScalar Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.Port.Twins Exact.Interval DiskCovering.N29.Lower.Classification.TenInnerRadial
open scoped Classical

def roof (l h : ℚ) := let i:=pick l h;intercept i+max (slope i*l) (slope i*h)
def rate : ℚ:=47/5
def sharp : ℚ:=21898/10000

noncomputable section
theorem line {β R z A : ℝ} (light : 0≤β ∧ β≤Real.pi) (r0 : 0≤R) (r1 : R≤1)
    (side : z=4*R^2*(Real.sin β)^2) (ar : A≤R^2*(Real.sin (2*β)/2+Real.sin β)) (i : Line) :
    A+(eta:ℝ)*β≤(intercept i:ℝ)+(slope i:ℝ)*z := by
  let x:=β/Real.pi
  have ux : 0≤x ∧ x≤1:=⟨div_nonneg light.1 Real.pi_pos.le,(div_le_one Real.pi_pos).mpr light.2⟩
  obtain ⟨k,kb,lo,hi⟩:=DiskCovering.N29.Lower.Classification.RadialGrid.exists_cell 255 (z:=256*x)
    (by linarith only [ux.1]) (by norm_num; linarith only [ux.2])
  let j : Fin 256:=⟨k,by omega⟩
  have contains : (bin j).has x:=by
    constructor <;> dsimp [Fan.B17Unit22.FanScalar.Band.has,bin,j] <;> push_cast <;> linarith only [lo,hi]
  obtain ⟨zero,cert⟩:=valid i
  obtain ⟨ok,bill⟩:=cert j
  have main:=priced Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.Port.Twins.Price.selected_angles (q:=coeff i) ok contains (0:ℚ)
  have back : Real.pi*x=β:=by dsimp [x];field_simp
  rw [back] at main
  have one:=(show val (coeff i) β≤(priceAt samples (coeff i) (bin j) 0:ℝ) by simpa using main).trans
    (show (priceAt samples (coeff i) (bin j) 0:ℝ)≤ intercept i by exact_mod_cast bill)
  have zcost : (eta:ℝ)*β≤(intercept i:ℝ):=(mul_le_mul_of_nonneg_left (light.2.trans Exact.Interval.ScalarTrigInterval.pi_contains.2) (by norm_num [eta])).trans (by exact_mod_cast zero)
  have trig : 1-Real.cos (2*β)=2*(Real.sin β)^2:=by rw [Real.cos_two_mul];nlinarith only [Real.sin_sq_add_cos_sq β]
  simp only [coeff,val,Rat.cast_neg,Rat.cast_one,one_mul,trig] at one
  have r2 : R^2≤1:=by simpa using pow_le_pow_left₀ r0 r1 2
  rw [side]
  nlinarith only [ar,mul_le_mul_of_nonneg_left one (sq_nonneg R),mul_le_mul_of_nonneg_left zcost (sub_nonneg.mpr r2)]

theorem segment {β R z A : ℝ} (light : 0≤β ∧ β≤Real.pi) (r0 : 0≤R) (r1 : R≤1)
    (side : z=4*R^2*(Real.sin β)^2) (ar : A≤R^2*(Real.sin (2*β)/2+Real.sin β))
    {l h : ℚ} (sl : (l:ℝ)≤z) (sh : z≤(h:ℝ)) : A+(eta:ℝ)*β≤(roof l h:ℝ) := by
  let i:=pick l h
  have val:=line light r0 r1 side ar i
  have hi:=(scaleBounds_contains (a:=⟨l,h⟩) (x:=z) (show Contains ⟨l,h⟩ z from ⟨sl,sh⟩) (slope i)).2
  have bound : (slope i:ℝ)*z≤(max (slope i*l) (slope i*h):ℝ) := by
    simpa [scaleBounds,mulBounds,pointBounds,mul_comm] using hi
  change _≤((intercept i+max (slope i*l) (slope i*h):ℚ):ℝ)
  push_cast at bound ⊢;linarith only [val,bound]
end

def delta (b : Bounds) := roof (4*b.lo^2) (4*b.hi^2)-b.lo*(1+DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.DeepRim.rootLo (1-b.hi^2))
def single (b : Bounds) := decide (0≤b.lo ∧ 0≤DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.DeepRim.rootLo (1-b.hi^2) ∧
    (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.DeepRim.rootLo (1-b.hi^2))^2≤1-b.hi^2) && DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.DeepRim.test rate (sharp-delta b) false b
def uniform (b : Bounds) : Nat→Bool
  | 0=>single b
  | k+1=>single b || (uniform (Geometry.Circle.HarmonicCapTree.leftHalf b) k && uniform (Geometry.Circle.HarmonicCapTree.rightHalf b) k)
theorem all_regular : uniform ⟨0,1⟩ 13=true:=by native_decide

noncomputable section
theorem regular {β R A h m x:ℝ} (E:DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.DeepRim.Edge false h m x A) (light:0≤β ∧ β≤Real.pi) (r0:0≤R) (r1:R≤1)
    (side : 4*h^2=4*R^2*(Real.sin β)^2) (ar : A≤R^2*(Real.sin (2*β)/2+Real.sin β)) :
    (rate:ℝ)*Real.arctan x-(m^2-h^2)*x/2+A+(eta:ℝ)*β<(sharp:ℝ) := by
  let volume:=h*(1+Real.sqrt (1-h^2))
  have packet : DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.DeepRim.Edge false h m x volume:={E with area:=le_refl _}
  have leaf {b:Bounds} (hit:Contains b h) (cert:single b=true) :
      (rate:ℝ)*Real.arctan x-(m^2-h^2)*x/2+A+(eta:ℝ)*β<(sharp:ℝ) := by
    obtain ⟨base,checked⟩:=Bool.and_eq_true_iff.mp cert
    obtain ⟨lo,rp,rs⟩:=of_decide_eq_true base
    have cost:=DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.DeepRim.test_sound packet hit checked
    have l0 : (0:ℝ)≤b.lo:=by exact_mod_cast lo
    have left:=pow_le_pow_left₀ l0 hit.1 2;have right:=pow_le_pow_left₀ E.h0 hit.2 2
    have rpos : 0≤(DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.DeepRim.rootLo (1-b.hi^2):ℝ):=by exact_mod_cast rp
    have lowRoot : (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.DeepRim.rootLo (1-b.hi^2):ℝ)≤Real.sqrt (1-h^2):=by
      apply (sq_le_sq₀ rpos (Real.sqrt_nonneg _)).mp
      rw [Real.sq_sqrt (by linarith only [pow_le_pow_left₀ E.h0 E.h1 2] : 0≤1-h^2)]
      have own : (DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.DeepRim.rootLo (1-b.hi^2):ℝ)^2≤1-(b.hi:ℝ)^2:=by exact_mod_cast rs
      linarith only [own,right]
    have charge:=segment light r0 r1 side ar (l:=4*b.lo^2) (h:=4*b.hi^2)
      (by push_cast;linarith only [left]) (by push_cast;linarith only [right])
    have keep : (b.lo:ℝ)*(1+(DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.DeepRim.rootLo (1-b.hi^2):ℝ))≤volume:=
      mul_le_mul hit.1 (add_le_add (le_refl 1) lowRoot) (by linarith only [rpos]) E.h0
    simp only [delta,Rat.cast_sub,Rat.cast_mul,Rat.cast_add,Rat.cast_one] at cost
    linarith only [charge,cost,keep]
  have cover {b:Bounds} (tree:Nat) (ok:uniform b tree=true) (hit:Contains b h) :
      (rate:ℝ)*Real.arctan x-(m^2-h^2)*x/2+A+(eta:ℝ)*β<(sharp:ℝ) := by
    induction tree generalizing b with
    | zero=>exact leaf hit ok
    | succ k ih=>
      rcases Bool.or_eq_true_iff.mp ok with yes|both
      · exact leaf hit yes
      · obtain ⟨l,r⟩:=Bool.and_eq_true_iff.mp both
        rcases Geometry.Circle.HarmonicCapTree.midpoint_cases hit with left|right
        · exact ih l left
        · exact ih r right
  have domain : Contains (⟨0,1⟩ : Bounds) h := by
    change ((0:ℚ):ℝ)≤h ∧ h≤((1:ℚ):ℝ)
    norm_num only [Rat.cast_zero,Rat.cast_one]
    exact ⟨E.h0,E.h1⟩
  exact cover 13 all_regular domain
end
end DiskCovering.N29.Lower.B17.K10.Single.Classification.SeventeenTen.SingleEight.Support
