module

public import DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.Simplex
public import DiskCovering.Exact.Certificate.FiniteTable
public import DiskCovering.Exact.Interval.RationalTrigBounds

@[expose] public section

namespace DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring

/-- Integer endpoints in millionths. There is one first-order cache for all
vertex and squared-edge prices on the 192-division triangular mesh. -/
structure Bounds where
  sHi : ℤ
  cLo : ℤ
  cHi : ℤ
  aLo : ℤ
  aHi : ℤ

def ticks (i : ℕ) : Bounds :=
  let t := (i:ℚ)/192
  let s := Exact.Interval.RationalTrig.sinTurnBounds t
  let c := Exact.Interval.RationalTrig.cosTurnBounds t
  ⟨⌈1000000*s.2⌉,⌊1000000*c.1⌋,⌈1000000*c.2⌉,
    ⌊3141592*t⌋,⌈3141593*t⌉⟩

@[noinline] def table : Vector Bounds 193 := Vector.ofFn (fun i=>ticks i.val)

def read (i : ℕ) : Bounds := if h : i<193 then table.get ⟨i,h⟩ else ticks i

@[csimp] theorem ticks_read : ticks=read:=by
  funext i
  dsimp only [read]
  split
  · simp only [table,Exact.Certificate.FiniteTable.vector_get_ofFn]
  · rfl

private theorem up (t : ℚ) : (t:ℝ)≤(⌈t⌉:ℤ):=by exact_mod_cast Int.le_ceil t
private theorem down (t : ℚ) : ((⌊t⌋:ℤ):ℝ)≤t:=by exact_mod_cast Int.floor_le t

theorem encloses {i : ℕ} (hi : i≤192) :
    let B:=ticks i;let a:=node 192 i
    1000000*Real.sin (2*a)≤B.sHi ∧ (B.cLo:ℝ)≤1000000*Real.cos (2*a) ∧
    1000000*Real.cos (2*a)≤B.cHi ∧ (B.aLo:ℝ)≤1000000*a ∧ 1000000*a≤B.aHi:=by
  let t : ℚ:=(i:ℚ)/192
  have h0 : 0≤t:=by dsimp only [t];positivity
  have h1 : t≤1:=by
    dsimp only [t]
    have v : (i:ℚ)≤192:=by exact_mod_cast hi
    linarith only [v]
  have arg : 2*Real.pi*(t:ℝ)=2*node 192 i:=by dsimp only [t,node];push_cast;ring
  have c:=Exact.Interval.RationalTrig.cosTurn_enclosed t ⟨h0,h1⟩
  have s:=Exact.Interval.RationalTrig.sinTurn_enclosed t ⟨h0,h1⟩
  rw [arg] at c s
  have hiS:=up (1000000*(Exact.Interval.RationalTrig.sinTurnBounds t).2)
  have loC:=down (1000000*(Exact.Interval.RationalTrig.cosTurnBounds t).1)
  have hiC:=up (1000000*(Exact.Interval.RationalTrig.cosTurnBounds t).2)
  have loA:=down (3141592*t);have hiA:=up (3141593*t)
  push_cast at hiS loC hiC loA hiA
  have tr : 0≤(t:ℝ):=Rat.cast_nonneg.mpr h0
  have low:=mul_le_mul_of_nonneg_right Real.pi_gt_d6.le tr
  have high:=mul_le_mul_of_nonneg_right Real.pi_lt_d6.le tr
  change 1000000*Real.sin (2*node 192 i)≤_ ∧ _≤1000000*Real.cos (2*node 192 i) ∧
    1000000*Real.cos (2*node 192 i)≤_ ∧ _≤1000000*node 192 i ∧ 1000000*node 192 i≤_
  constructor
  · exact le_trans (mul_le_mul_of_nonneg_left s.2 (by norm_num : (0:ℝ)≤1000000)) hiS
  refine ⟨?_,?_,?_,?_⟩
  · exact loC.trans (mul_le_mul_of_nonneg_left c.1 (by norm_num))
  · exact (mul_le_mul_of_nonneg_left c.2 (by norm_num : (0:ℝ)≤1000000)).trans hiC
  · change ((⌊3141592*t⌋:ℤ):ℝ)≤1000000*node 192 i; linarith only [loA,low,arg]
  · change 1000000*node 192 i≤((⌈3141593*t⌉:ℤ):ℝ); linarith only [hiA,high,arg]

/-- A face coefficient is an integer multiple of 10^-4. Its price is
bounded from above at a mesh vertex in units of 1/(2·10^10). -/
noncomputable def rate (w : ℤ) : ℝ := (w:ℝ)/10000
noncomputable def money (cap : ℤ) : ℝ := (cap:ℝ)/20000000000
def charge (w k : ℤ) (t : Bounds) : ℤ :=
  10000*t.sHi + max (k*(1000000-t.cLo)) (k*(1000000-t.cHi)) +
    2*max (w*t.aHi) (w*t.aLo)

private theorem priced {lo hi a : ℝ} (w : ℝ) (l : lo≤a) (h : a≤hi) :
    w*a≤max (w*hi) (w*lo):=by
  rcases le_total 0 w with pos|neg
  · exact (mul_le_mul_of_nonneg_left h pos).trans (le_max_left _ _)
  · exact (mul_le_mul_of_nonpos_left l neg).trans (le_max_right _ _)

theorem tick_price (w k : ℤ) {i : ℕ} (hi : i≤192) :
    part (rate w) (rate k) (node 192 i)≤money (charge w k (ticks i)):=by
  obtain ⟨S,L,H,A,B⟩:=encloses hi
  have q:=priced (w:ℝ) A B
  have r:=priced (k:ℝ) (sub_le_sub_left H 1000000) (sub_le_sub_left L 1000000)
  dsimp only [part,rate,money,charge];push_cast
  linarith only [q,r,S]

def grid (w u v k l m cap : ℤ) : Bool :=
  decide (∀i j : Fin 193, i.val+j.val≤192 →
    charge w k (ticks i.val)+charge u l (ticks j.val)+charge v m (ticks (192-i.val-j.val))≤cap)

theorem grid_sound {w u v k l m cap : ℤ} (ok : grid w u v k l m cap=true) {i j h : ℕ}
    (total : i+j+h=192) :
    part (rate w) (rate k) (node 192 i)+part (rate u) (rate l) (node 192 j)+
      part (rate v) (rate m) (node 192 h)≤money cap:=by
  have hi193 : i < 193 := by omega
  have hj193 : j < 193 := by omega
  have hij192 : i + j ≤ 192 := by omega
  have hsub : 192 - i - j = h := by omega
  unfold grid at ok
  have check:=(of_decide_eq_true ok) ⟨i,hi193⟩ ⟨j,hj193⟩ hij192
  clear ok
  change charge w k (ticks i)+charge u l (ticks j)+charge v m (ticks (192-i-j))≤cap at check
  rw [hsub] at check
  have upper : ((charge w k (ticks i):ℤ):ℝ)+((charge u l (ticks j):ℤ):ℝ)+((charge v m (ticks h):ℤ):ℝ)≤cap:=by exact_mod_cast check
  have a:=tick_price w k (i:=i) (by omega)
  have b:=tick_price u l (i:=j) (by omega)
  have c:=tick_price v m (i:=h) (by omega)
  dsimp only [money] at a b c ⊢
  linarith only [upper,a,b,c]

end DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring
