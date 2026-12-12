module

public import DiskCovering.N29.Lower.B16.ChordData
public import DiskCovering.N29.Lower.B16.ChordTip
public import DiskCovering.N29.Lower.Classification.RadialGrid
meta import DiskCovering.N29.Lower.B16.ChordData
meta import DiskCovering.N29.Lower.B16.ChordTip
meta import DiskCovering.N29.Lower.Classification.RadialGrid

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Cut
open Exact.Interval Geometry.Circle.HarmonicCapTree DiskCovering.N29.Lower.Classification.TenInnerRadial
open scoped BigOperators Classical
noncomputable section

def stripe (j : Fin 512) : Bounds := ⟨DiskCovering.N29.Lower.Classification.SharpShell.scale-1+(j.val:ℚ)/512,DiskCovering.N29.Lower.Classification.SharpShell.scale-1+((j.val:ℚ)+1)/512⟩
def jump (j : Fin 512) := proposeAngle (lowerRoot (1-(1/(stripe j).lo)^2))
def weight (endpt : Bool) : ℚ := if endpt then 22 else 44
def extra (endpt : Bool) : ℚ := if endpt then endFee else 0
def tariff (b : Bool) (j : Fin 512) : DiskCovering.N29.Lower.Classification.SharpShell.Price :=
  ⟨19/weight b,1/weight b,(ordinary+supporter+extra b-(if b then 22*jump j else 0))/weight b⟩
def test (b : Bool) (j : Fin 512) : Bool :=
  Exact.Interval.InverseTrigUpper.asinCheck (1/(stripe j).lo) (jump j) &&
    DiskCovering.N29.Lower.Classification.SharpShell.run (tariff b j) (stripe j) DiskCovering.N29.Lower.Classification.SharpShell.dDomain 36
set_option maxHeartbeats 0 in
theorem first_price : test true 73=true := by native_decide

theorem cover {v : ℝ} (dom : Contains DiskCovering.N29.Lower.Classification.SharpShell.vDomain v) : ∃ j : Fin 512,Contains (stripe j) v := by
  have loV : (DiskCovering.N29.Lower.Classification.SharpShell.scale:ℝ)-1≤v := by simpa [DiskCovering.N29.Lower.Classification.SharpShell.vDomain] using dom.1
  have hiV : v≤(DiskCovering.N29.Lower.Classification.SharpShell.scale:ℝ) := dom.2
  obtain ⟨k,sz,lo,hi⟩ := DiskCovering.N29.Lower.Classification.RadialGrid.exists_cell 511 (z:=512*(v-((DiskCovering.N29.Lower.Classification.SharpShell.scale:ℝ)-1)))
    (by linarith only [loV]) (by norm_num; linarith only [hiV])
  exact ⟨⟨k,by omega⟩,by dsimp [stripe,Contains];push_cast;constructor <;> linarith only [lo,hi]⟩

def cost (b : Bool) (v : ℝ) := (weight b:ℝ)*beta DiskCovering.N29.Lower.Classification.SharpShell.scale v+(if b then 22*Real.arcsin (1/v) else 0)
theorem unused (b : Bool) {v : ℝ} (dom : Contains DiskCovering.N29.Lower.Classification.SharpShell.vDomain v) :
    cost b v≤(ordinary+extra b:ℚ) := by
  have up := ((angleRow DiskCovering.N29.Lower.Classification.SharpShell.vDomain DiskCovering.N29.Lower.Classification.SharpShell.scale).sound DiskCovering.N29.Lower.Classification.SharpShell.foot_checked.1 dom).trans
    (show (((angleRow DiskCovering.N29.Lower.Classification.SharpShell.vDomain DiskCovering.N29.Lower.Classification.SharpShell.scale).upper):ℝ)≤DiskCovering.N29.Lower.Classification.SharpShell.footCap by exact_mod_cast DiskCovering.N29.Lower.Classification.SharpShell.foot_checked.2)
  have ok : Exact.Interval.InverseTrigUpper.asinCheck (1/(DiskCovering.N29.Lower.Classification.SharpShell.scale-1)) (29/100)=true := by native_decide
  have lo : (0:ℝ)<(DiskCovering.N29.Lower.Classification.SharpShell.scale:ℝ)-1 := by norm_num [DiskCovering.N29.Lower.Classification.SharpShell.scale]
  have l : (DiskCovering.N29.Lower.Classification.SharpShell.scale:ℝ)-1≤v := by simpa [DiskCovering.N29.Lower.Classification.SharpShell.vDomain] using dom.1
  have inv : Real.arcsin (1/v)≤(29/100:ℚ) := Exact.Interval.InverseTrigUpper.asin_sound ok (by
    push_cast;exact div_le_div_of_nonneg_left (by norm_num) lo l)
  cases b <;> norm_num [cost,weight,extra,endFee,ordinary,DiskCovering.N29.Lower.Classification.SharpShell.footCap] at up inv ⊢ <;> linarith

theorem used (H : ∀ b j,test b j=true) (b : Bool) {v x W δ : ℝ}
    (dom : Contains DiskCovering.N29.Lower.Classification.SharpShell.vDomain v) (angle : Contains DiskCovering.N29.Lower.Classification.SharpShell.dDomain δ) (F : DiskCovering.N29.Lower.Classification.EightPrice.Face x W v δ) :
    cost b v+19*δ-x^2*Real.sin δ/2≤(ordinary+supporter+extra b:ℚ) := by
  obtain ⟨j,hit⟩ := cover dom
  obtain ⟨checked,row⟩ := Bool.and_eq_true_iff.mp (H b j)
  have pos : 0<((stripe j).lo:ℝ) := by
    change (0:ℝ)<((DiskCovering.N29.Lower.Classification.SharpShell.scale-1+(j.val:ℚ)/512:ℚ):ℝ)
    norm_num [DiskCovering.N29.Lower.Classification.SharpShell.scale]; positivity
  have cut := Exact.Interval.InverseTrigUpper.asin_sound checked (show 1/v≤((1/(stripe j).lo:ℚ):ℝ) by
    push_cast;exact div_le_div_of_nonneg_left (by norm_num) pos hit.1)
  rw [one_div] at cut
  have raw := DiskCovering.N29.Lower.Classification.SharpShell.run_sound (P:=tariff b j)
    (by cases b <;> norm_num [tariff,weight]) (by cases b <;> norm_num [tariff,weight]) 36 row hit angle F
  unfold DiskCovering.N29.Lower.Classification.SharpShell.Charge at raw
  cases b <;> norm_num [tariff,weight,cost,extra,ordinary,supporter,endFee] at raw ⊢ <;> linarith only [raw,cut]
end
end DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Cut
