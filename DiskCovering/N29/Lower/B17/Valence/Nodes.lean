module

public import DiskCovering.N29.Lower.B17.Valence.Grid
public import DiskCovering.N29.Lower.B17.Fan.ScalarProbe

@[expose] public section

namespace DiskCovering.N29.Lower.B17.Valence.B17Unit22.ValenceBudget.Grid
open Fan.B17Unit22.FanScalar Exact.Interval.ScalarTrigInterval

def node (q : Coeff) (i : Nat) : Int :=
  let m : ℚ := (i:ℚ)/128
  ⌈10000000*(atMid q (read samples (m/2)) (read samples m) m).hi⌉

def values (q : Coeff) : Array Int := Array.ofFn (n:=129) fun i=>node q i.val
def get (v : Array Int) (i : Nat) := v[i]?.getD 0
def accepted (q r s : Coeff) (limit : Int) : Bool :=
  let a:=values q
  let b:=values r
  let c:=values s
  (List.range 129).all fun j=>(List.range (j+1)).all fun i=>decide (get a i+get b (j-i)+get c (128-j)≤limit)

private theorem get_ofFn (f : Fin 129 → Int) {i : Nat} (h : i < 129) :
    get (Array.ofFn f) i = f ⟨i, h⟩ := by
  simp [get, h]

private theorem witnessed (q : Coeff) {i : Nat} (valid : i≤128) :
    val q ((i:ℝ)*step)≤(get (values q) i:ℝ)/10000000 := by
  let m : ℚ := (i:ℚ)/128
  have m0 : 0≤m := by dsimp [m];positivity
  have m1 : m≤1 := by dsimp [m];exact (div_le_one (by norm_num)).mpr (by exact_mod_cast valid)
  have half := read_ok trig_checked (u:=m/2) ⟨by linarith,by linarith⟩
  have full := read_ok trig_checked ⟨m0,m1⟩
  have support := (mid_sound (q:=q) half full).1.2
  have scale : (10000000:ℝ)*((atMid q (read samples (m/2)) (read samples m) m).hi:ℝ)≤(node q i:ℝ) := by
    exact_mod_cast (Int.le_ceil (10000000*(atMid q (read samples (m/2)) (read samples m) m).hi))
  have h : i<129 := by omega
  have eq : get (values q) i=node q i := get_ofFn (fun j => node q j.val) h
  rw [eq,show (i:ℝ)*step=Real.pi*(m:ℝ) by dsimp [step,m];push_cast;ring]
  linarith only [scale,support]

def correction (q r s : Coeff) : ℚ :=
  (errorFactor q+errorFactor r+errorFactor s)*(piBounds.hi/128)^2/4
def limitValue (q r s : Coeff) (v : Int) : ℚ := (v:ℚ)/10000000+correction q r s

theorem continuous {q r s : Coeff} {n : Int} (ok : accepted q r s n=true)
    {a b c : ℝ} (a0 : 0≤a) (b0 : 0≤b) (c0 : 0≤c) (total : a+b+c=Real.pi) :
    val q a+val r b+val s c≤(limitValue q r s n:ℝ) := by
  have nodes (i j : Nat) (ij : i≤j) (jn : j≤128) : knot q r s i j≤(n:ℝ)/10000000 := by
    have A:=witnessed q (ij.trans jn)
    have B:=witnessed r (i:=j-i) (by omega)
    have C:=witnessed s (i:=128-j) (by omega)
    have raw:=List.all_eq_true.mp (List.all_eq_true.mp ok j (List.mem_range.mpr (by omega))) i (List.mem_range.mpr (by omega))
    have bound : (get (values q) i:ℝ)+get (values r) (j-i)+get (values s) (128-j)≤(n:ℝ) := by exact_mod_cast of_decide_eq_true raw
    unfold knot
    rw [Nat.cast_sub ij] at B
    rw [Nat.cast_sub jn,Nat.cast_ofNat] at C
    linarith only [A,B,C,bound]
  have result:=simplex q r s a0 b0 c0 total nodes
  have err (f : Coeff) : 0≤(errorFactor f:ℝ) := by unfold errorFactor;push_cast;positivity
  have range : step≤(piBounds.hi:ℝ)/128 := div_le_div_of_nonneg_right pi_contains.2 (by norm_num)
  have sq := mul_self_le_mul_self step_pos.le range
  have factor := mul_le_mul_of_nonneg_left sq (add_nonneg (add_nonneg (err q) (err r)) (err s))
  unfold limitValue correction
  push_cast
  nlinarith only [result,factor]
end DiskCovering.N29.Lower.B17.Valence.B17Unit22.ValenceBudget.Grid
