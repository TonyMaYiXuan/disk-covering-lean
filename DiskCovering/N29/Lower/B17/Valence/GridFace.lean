module

public import DiskCovering.N29.Lower.B17.Valence.Nodes
public import DiskCovering.N29.Lower.B17.Valence.BlendExit

@[expose] public section

namespace DiskCovering.N29.Lower.B17.Valence.B17Unit22.ValenceBudget.Grid
open Fan.B17Unit22.FanScalar Fan.B17Unit22.FanCentral Classification.B17Unit22.FanTriangle Fan.B17Unit22.FanLedger DiskCovering.N29.Lower.B17.B17Unit22.TipChain DiskCovering.N29.Lower.Classification Fan.B17Unit22.FanWords Exact.Interval.ScalarTrigInterval
open DiskCovering.N29.Lower.B17.Valence.B17Unit22.ValenceBudget.Sample

def addRate (q : Coeff) (e : Int) : Coeff := {q with d:=q.d+(e:ℚ)/100000}
structure Terms where
  a : Coeff
  b : Coeff
  c : Coeff
  deriving DecidableEq, Inhabited
def angles (μ : Nat→Int) (s : Payment) : Terms := ⟨addRate (coeffA s) (μ s.a),
  addRate (coeffB s) (μ s.b),addRate (coeffC s) (μ s.c)⟩
def Terms.minPrice (t : Terms) := min t.a.d (min t.b.d t.c.d)
def Terms.cap (t : Terms) (v : Int) := max (limitValue t.a t.b t.c v) (DiskCovering.N29.Lower.B17.Valence.B17Unit22.ValenceBudget.Blend.piUp (-t.minPrice))
def Terms.bound (t : Terms) (v : Int) := accepted t.a t.b t.c v

theorem physical (μ : Nat→Int) (p : Nat→Point) (s : Payment) (n : Int)
    {k : Nat} (ok : checksAt k s=true) (chart : Chart (p s.a) (p s.b) (p s.c)) (table : (angles μ s).bound n=true) :
    centerCost (rate μ) p s≤((angles μ s).cap n:ℝ) := by
  let t:=angles μ s
  let a:=corner (p s.a) (p s.b) (p s.c)
  let b:=corner (p s.b) (p s.c) (p s.a)
  let c:=corner (p s.c) (p s.a) (p s.b)
  let top:=val t.a a+val t.b b+val t.c c
  let bot:=-(t.a.d:ℝ)*a-(t.b.d:ℝ)*b-(t.c.d:ℝ)*c
  obtain ⟨sum,R,r0,r1,A,B,C,ar⟩:=chart
  change a+b+c=Real.pi at sum
  have pos (u v w : Point) : 0≤corner u v w := (Geometry.Basic.VectorAngle.angle_mem_Icc _ _).1
  have atTop : top≤(t.cap n:ℝ) := by
    apply (continuous table (pos _ _ _) (pos _ _ _) (pos _ _ _) sum).trans
    exact_mod_cast le_max_left (limitValue t.a t.b t.c n) _
  have aboveA : (t.minPrice:ℝ)≤t.a.d := by exact_mod_cast min_le_left t.a.d (min t.b.d t.c.d)
  have aboveB : (t.minPrice:ℝ)≤t.b.d := by exact_mod_cast (min_le_right t.a.d _).trans (min_le_left t.b.d t.c.d)
  have aboveC : (t.minPrice:ℝ)≤t.c.d := by exact_mod_cast (min_le_right t.a.d _).trans (min_le_right t.b.d t.c.d)
  have atZero : bot≤(t.cap n:ℝ) := by
    have turn := DiskCovering.N29.Lower.B17.Valence.B17Unit22.ValenceBudget.Blend.turn_up (-t.minPrice)
    have lap := congrArg (fun z : ℝ=>(t.minPrice:ℝ)*z) sum
    have end0 : (DiskCovering.N29.Lower.B17.Valence.B17Unit22.ValenceBudget.Blend.piUp (-t.minPrice):ℝ)≤(t.cap n:ℝ) := by exact_mod_cast le_max_right _ _
    push_cast at turn
    dsimp only [bot]
    linarith only [mul_le_mul_of_nonneg_right aboveA (pos _ _ _ : 0≤a),
      mul_le_mul_of_nonneg_right aboveB (pos _ _ _ : 0≤b),mul_le_mul_of_nonneg_right aboveC (pos _ _ _ : 0≤c),lap,turn,end0]
  have trig (x : ℝ) : 2*(1-Real.cos (2*x))=4*(Real.sin x)^2 := by
    rw [Real.cos_two_mul];linarith only [Real.sin_sq_add_cos_sq x]
  have eq : centerCost (rate μ) p s=R^2*top+(1-R^2)*bot := by
    rw [centerCost,original_score_form p s ok,area,A,B,C,ar]
    simp only [corners,Fan.B17Unit22.FanCentral.Payment.keys,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,weight,key_amount,add_zero]
    dsimp only [key,top,bot,t,a,b,c,angles,addRate,val,coeffA,coeffB,coeffC,rate]
    simp only [add_zero,Rat.cast_zero,zero_mul]
    push_cast
    have A':=trig (corner (p s.a) (p s.b) (p s.c))
    have B':=trig (corner (p s.b) (p s.c) (p s.a))
    have C':=trig (corner (p s.c) (p s.a) (p s.b))
    linear_combination -R^2*((s.wa:ℝ)/100000)*A' -R^2*((s.wb:ℝ)/100000)*B' -R^2*((s.wc:ℝ)/100000)*C'
  rw [eq]
  have rem : 0≤1-R^2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr r1) (by linarith : 0≤1+R)]
  linarith only [mul_le_mul_of_nonneg_left atTop (sq_nonneg R),mul_le_mul_of_nonneg_left atZero rem]
end DiskCovering.N29.Lower.B17.Valence.B17Unit22.ValenceBudget.Grid
