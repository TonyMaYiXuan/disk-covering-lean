module

public import DiskCovering.N29.Lower.B17.Valence.Budget

@[expose] public section

namespace DiskCovering.N29.Lower.B17.Valence.B17Unit22.ValenceBudget
open DiskCovering.N29.Lower.Classification DiskCovering.N29.Lower.B17.B17Unit22.TipChain Fan.B17Unit22.FanCentral Fan.B17Unit22.FanScalar Classification.B17Unit22.FanTriangle Exact.Interval.ScalarTrigInterval

def height (μ : Nat→Int) (s : Payment) : Int :=
  max 0 (max (s.da+μ s.a) (max (s.db+μ s.b) (s.dc+μ s.c)))

def shifted (μ : Nat→Int) (s : Payment) (cap : ℚ) : Payment :=
  {s with da:=s.da+μ s.a-height μ s, db:=s.db+μ s.b-height μ s,
          dc:=s.dc+μ s.c-height μ s, cap:=cap}

noncomputable def rate (μ : Nat→Int) (z : Nat) : ℝ := (μ z:ℝ)/100000

def upperFace (μ : Nat→Int) (s : Payment) (cap : ℚ) : ℚ :=
  cap+1/250-(height μ s:ℚ)*piBounds.lo/100000

theorem translated {k l : Nat} (μ : Nat→Int) (p : Nat→Point) (s : Payment) (cap : ℚ)
    (initial : checksAt k s=true) (altered : checksAt l (shifted μ s cap)=true)
    (chart : Chart (p s.a) (p s.b) (p s.c)) :
    centerCost (rate μ) p s=localScore p (shifted μ s cap)-(height μ s:ℝ)*Real.pi/100000 := by
  have total := congrArg (fun t : ℝ=>(height μ s:ℝ)*t/100000) chart.1
  rw [centerCost,original_score_form p s initial,original_score_form p _ altered]
  dsimp only [corners,weight,Fan.B17Unit22.FanCentral.Payment.keys,shifted,coeffA,coeffB,coeffC,area,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,ValenceBudget.weight,Fan.B17Unit22.FanCentral.key_amount,rate,add_zero]
  simp only [Fan.B17Unit22.FanCentral.key]
  push_cast
  linear_combination -total

theorem shifted_upper {k l : Nat} (μ : Nat→Int) (p : Nat→Point) (s : Payment) (cap : ℚ)
    (initial : checksAt k s=true) (altered : checksAt l (shifted μ s cap)=true)
    (chart : Chart (p s.a) (p s.b) (p s.c)) :
    centerCost (rate μ) p s≤(upperFace μ s cap:ℝ) := by
  rw [translated μ p s cap initial altered chart]
  have price : localScore p (shifted μ s cap) ≤ (cap:ℝ)+1/250 := charged_at p _ altered chart
  have h : 0≤(height μ s:ℝ) := by exact_mod_cast le_max_left 0 _
  have pi := mul_le_mul_of_nonneg_left pi_contains.1 h
  unfold upperFace
  push_cast
  linarith only [price,pi]

end DiskCovering.N29.Lower.B17.Valence.B17Unit22.ValenceBudget
