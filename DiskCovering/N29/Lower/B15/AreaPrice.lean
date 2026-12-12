module

public import DiskCovering.N29.Lower.B15.AreaTariff
public import DiskCovering.N29.Lower.B15.AreaData
meta import DiskCovering.N29.Lower.B15.AreaTariff
meta import DiskCovering.N29.Lower.B15.AreaData

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Classification.FifteenArea
open Exact.Interval DiskCovering.N29.Lower.Classification.TenInnerRadial
open scoped BigOperators

def tariff (k : Bool) : Tariff := if k then ⟨3,24,12,247/100⟩ else ⟨18,37,8,579/100⟩
def footprintCap : ℚ := 2236/10000
def strip (j : Fin 32) : Bounds :=
  ⟨DiskCovering.N29.Lower.Classification.EightPrice.q-1+(j.val:ℚ)/32,DiskCovering.N29.Lower.Classification.EightPrice.q-1+((j.val:ℚ)+1)/32⟩
def coneUp (j : Fin 32) := proposeAngle (lowerRoot (1-4/(strip j).lo^2))
def coupon (k : Bool) (m : Fin 11) (j : Fin 32) : ℚ :=
  (tariff k).c*(multipliers.getD ((if k then 352 else 0)+32*m.val+j.val) 0)/32
def edgePrice (k : Bool) (m : Fin 11) (j : Fin 32) : DiskCovering.N29.Lower.Classification.EightPrice.Price :=
  let T := tariff k
  let l := coupon k m j
  let count := ((m.val:ℚ)+1)
  ⟨count*(T.g+l)/(2*T.p),count/T.p,
    (T.p*footprintCap+count*T.fee-(T.c-l)*coneUp j)/T.p⟩
def test (k : Bool) (m : Fin 11) (j : Fin 32) : Bool :=
  let x := coupon k m j
  let V := strip j
  decide (0≤x ∧ x≤(tariff k).c ∧ 1≤V.lo) &&
    Exact.Interval.InverseTrigUpper.asinCheck (2/V.lo) (coneUp j) &&
    DiskCovering.N29.Lower.Classification.EightPrice.run (edgePrice k m j) V ⟨0,41/50⟩ 24
theorem checked : ∀ k m j,test k m j=true := by native_decide

private theorem cell (n : ℕ) {x : ℝ} (low : 0≤x) (high : x≤(n:ℝ)+1) :
    ∃ j : ℕ, j≤n ∧ (j:ℝ)≤x ∧ x≤(j:ℝ)+1 := by
  induction n with
  | zero => exact ⟨0,by omega,by simpa using low,by simpa using high⟩
  | succ n ih =>
    by_cases h : x≤(n:ℝ)+1
    · obtain ⟨j,le,a,b⟩ := ih h
      exact ⟨j,by omega,a,b⟩
    · exact ⟨n+1,le_rfl,by push_cast; linarith,by simpa using high⟩

theorem owner_strip {v : ℝ} (hv : (DiskCovering.N29.Lower.Classification.EightPrice.q:ℝ)-1≤v ∧ v≤DiskCovering.N29.Lower.Classification.EightPrice.q) :
    ∃ j : Fin 32,Contains (strip j) v := by
  obtain ⟨j,bound,lo,hi⟩ := cell 31 (x:=32*(v-((DiskCovering.N29.Lower.Classification.EightPrice.q:ℝ)-1))) (by linarith only [hv.1]) (by norm_num; linarith only [hv.2])
  refine ⟨⟨j,by omega⟩,?_⟩
  dsimp [Contains,strip]; push_cast; constructor <;> linarith

theorem tariff_pos (k : Bool) : 0<(tariff k).p ∧ 0≤(tariff k).g ∧ 0≤(tariff k).c := by
  cases k <;> norm_num [tariff]

noncomputable section
theorem cone_bound {k : Bool} {m : Fin 11} {j : Fin 32} {v : ℝ} (hv : Contains (strip j) v) :
    Real.arcsin (2/v)≤(coneUp j:ℝ) ∧ 0≤(coupon k m j:ℝ) ∧ (coupon k m j:ℝ)≤(tariff k).c := by
  obtain ⟨raw,_⟩ := Bool.and_eq_true_iff.mp (checked k m j)
  obtain ⟨valid,trig⟩ := Bool.and_eq_true_iff.mp raw
  obtain ⟨a,b,lo⟩ := of_decide_eq_true valid
  have hpos : 0<((strip j).lo:ℝ) := by
    have h : (1:ℝ)≤((strip j).lo:ℝ) := by exact_mod_cast lo
    linarith
  refine ⟨Exact.Interval.InverseTrigUpper.asin_sound trig ?_,by exact_mod_cast a,by exact_mod_cast b⟩
  push_cast
  exact div_le_div_of_nonneg_left (by norm_num) hpos hv.1

/-- A per-owner multiplier is shared by all its true positive sides in this
radius strip. The check still covers every real angle and witness radius. -/
theorem positive_edge (k : Bool) (m : Fin 11) (j : Fin 32) {v δ x W : ℝ}
    (hv : Contains (strip j) v) (ha : 0≤δ ∧ δ≤82/100) (F : DiskCovering.N29.Lower.Classification.EightPrice.Face x W v δ) :
    ((tariff k).p:ℝ)*DiskCovering.N29.Lower.Classification.TenInnerRadial.beta DiskCovering.N29.Lower.Classification.EightPrice.q v +
      ((m.val:ℝ)+1)*((((tariff k).g:ℝ)+(coupon k m j:ℝ))*δ/2-x^2*Real.sin δ/2) +
      (((tariff k).c:ℝ)-(coupon k m j:ℝ))*coneUp j <
    ((tariff k).p:ℝ)*footprintCap+((m.val:ℝ)+1)*(tariff k).fee := by
  have ok := (Bool.and_eq_true_iff.mp (checked k m j)).2
  have pp := (tariff_pos k).1
  have l := (cone_bound (k:=k) (m:=m) hv).2.1
  have lq : 0≤coupon k m j := by exact_mod_cast l
  have hg := (tariff_pos k).2.1
  have gain : 0≤(edgePrice k m j).angular := by dsimp [edgePrice]; positivity
  have area : 0≤(edgePrice k m j).area := by dsimp [edgePrice]; positivity
  have z := DiskCovering.N29.Lower.Classification.EightPrice.run_sound gain area 24 ok hv (by
    norm_num [Contains] at ha ⊢
    exact ha) F
  have hp : (0:ℝ)<(tariff k).p := by exact_mod_cast pp
  unfold DiskCovering.N29.Lower.Classification.EightPrice.Price.Charge at z
  dsimp only [edgePrice] at z
  push_cast at z
  field_simp [hp.ne'] at z
  nlinarith only [z]

end
end DiskCovering.N29.Lower.B15.Classification.FifteenArea
