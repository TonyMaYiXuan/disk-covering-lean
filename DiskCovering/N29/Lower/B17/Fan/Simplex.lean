module

public import DiskCovering.N29.Lower.B17.Fan.Scalar

@[expose] public section

/-! Dyadic covering of the closed (A,B,C) angle simplex. Each leaf subtracts
one slope from all three prices and restores it using the exact total π. -/
namespace DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanScalar
open Exact.Interval Exact.Interval.ScalarTrigInterval DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanCentral

structure PointSample where
  sl : Int
  sh : Int
  cl : Int
  ch : Int
deriving Inhabited

def PointSample.data (x : PointSample) : Trigs :=
  ⟨⟨(x.sl:ℚ)/10000000,(x.sh:ℚ)/10000000⟩,⟨(x.cl:ℚ)/10000000,(x.ch:ℚ)/10000000⟩⟩

def validData (tab : Array PointSample) := (List.range tab.size).all fun i => (tab[i]!.data).ok ((i:ℚ)/1024)

def precise (t : ℚ) : Trigs :=
  let a := Exact.Interval.RationalTrig.sinTurnBounds t
  let b := Exact.Interval.RationalTrig.cosTurnBounds t
  ⟨⟨a.1,a.2⟩,⟨b.1,b.2⟩⟩

def read (tab : Array PointSample) (u : ℚ) : Trigs :=
  let i := (u*1024).num.toNat
  if i<tab.size ∧ (i:ℚ)/1024=u then tab[i]!.data else precise u

theorem read_ok {tab : Array PointSample} (h : validData tab=true) {u : ℚ} (domain : 0≤u ∧ u≤1) :
    (read tab u).ok u=true := by
  dsimp only [read]
  split
  · rename_i hit
    have sample := List.all_eq_true.mp h _ (List.mem_range.mpr hit.1)
    rw [hit.2] at sample
    exact sample
  · simp [precise,Trigs.ok,Exact.Interval.RationalTrig.checkSinTurn,Exact.Interval.RationalTrig.checkCosTurn,domain.1,domain.2]

structure Band where
  lo : ℚ
  hi : ℚ
deriving DecidableEq, Inhabited

def Band.mid (b : Band) := (b.lo+b.hi)/2
def Band.width (b : Band) := b.hi-b.lo
def Band.ok (b : Band) := 0≤b.lo ∧ b.lo≤b.hi ∧ b.hi≤1
instance (b : Band) : Decidable b.ok := inferInstanceAs (Decidable (0≤b.lo ∧ b.lo≤b.hi ∧ b.hi≤1))
def Band.has (b : Band) (t : ℝ) := (b.lo:ℝ)≤t ∧ t≤(b.hi:ℝ)
def Band.lower (b : Band) : Band := ⟨b.lo,b.mid⟩
def Band.upper (b : Band) : Band := ⟨b.mid,b.hi⟩

private theorem midpoint_ok {b : Band} (ok : b.ok) :
    (0≤b.mid ∧ b.mid≤1) ∧ (0≤b.mid/2 ∧ b.mid/2≤1) := by
  obtain ⟨a,c,d⟩ := ok
  dsimp [Band.mid]; constructor <;> constructor <;> linarith

private theorem radians {b : Band} {x : ℝ} (hit : b.has x) :
    |Real.pi*x-Real.pi*(b.mid:ℝ)|≤Real.pi*(b.width:ℝ)/2 := by
  obtain ⟨l,h⟩ := hit
  have L := mul_le_mul_of_nonneg_left l Real.pi_pos.le
  have U := mul_le_mul_of_nonneg_left h Real.pi_pos.le
  dsimp only [Band.mid,Band.width];push_cast;rw [_root_.abs_le];constructor <;> linarith only [L,U]

def coeffA (p : Payment) : Coeff := ⟨(p.wa:ℚ)/100000,(p.da:ℚ)/100000,0⟩
def coeffB (p : Payment) : Coeff := ⟨(p.wb:ℚ)/100000,(p.db:ℚ)/100000,0⟩
def coeffC (p : Payment) : Coeff := ⟨(p.wc:ℚ)/100000,(p.dc:ℚ)/100000+(if p.id<27 then DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanLedger.eta else 0),0⟩

def grad (tab : Array PointSample) (q : Coeff) (b : Band) :=
  let e := slopeAt q (read tab (b.mid/2)) (read tab b.mid)
  (e.lo+e.hi)/2

def priceAt (tab : Array PointSample) (q : Coeff) (b : Band) (l : ℚ) :=
  bill q (read tab (b.mid/2)) (read tab b.mid) b.mid b.width l

theorem priced {tab : Array PointSample} (validated : validData tab=true) {q : Coeff} {b : Band} (ok : b.ok)
    {x : ℝ} (hit : b.has x) (l : ℚ) : val q (Real.pi*x)-(l:ℝ)*(Real.pi*x)≤(priceAt tab q b l:ℝ) :=
  bill_sound (read_ok validated (midpoint_ok ok).2) (read_ok validated (midpoint_ok ok).1) (radians hit)

def third (a b : Band) : Band := ⟨max 0 (1-a.hi-b.hi),1-a.lo-b.lo⟩
def median (a b c : ℚ) := max (min a b) (min (max a b) c)

def leaf (tab : Array PointSample) (p : Payment) (a b : Band) : Bool :=
  let c := third a b
  let l := median (grad tab (coeffA p) a) (grad tab (coeffB p) b) (grad tab (coeffC p) c)
  decide (a.ok ∧ b.ok ∧ c.ok ∧ (scaleBounds piBounds l).hi+priceAt tab (coeffA p) a l+
    priceAt tab (coeffB p) b l+priceAt tab (coeffC p) c l≤p.cap+1/250)

private theorem leaf_bound {tab : Array PointSample} (validated : validData tab=true) {p : Payment} {a b : Band}
    (ok : leaf tab p a b=true) {x y z : ℝ} (hx : a.has x) (hy : b.has y) (hz : 0≤z) (sum : x+y+z=1) :
    val (coeffA p) (Real.pi*x)+val (coeffB p) (Real.pi*y)+val (coeffC p) (Real.pi*z)≤(p.cap:ℝ)+1/250 := by
  let c := third a b
  let l := median (grad tab (coeffA p) a) (grad tab (coeffB p) b) (grad tab (coeffC p) c)
  obtain ⟨ba,bb,bc,checked⟩ := of_decide_eq_true ok
  have hc : c.has z := by
    obtain ⟨xl,xu⟩ := hx;obtain ⟨yl,yu⟩ := hy
    dsimp only [c,third,Band.has];push_cast
    exact ⟨max_le hz (by linarith only [sum,xu,yu]),by linarith only [sum,xl,yl]⟩
  have L := priced validated (q:=(coeffA p)) ba hx l
  have M := priced validated (q:=(coeffB p)) bb hy l
  have R := priced validated (q:=(coeffC p)) bc hc l
  have cert : ((scaleBounds piBounds l).hi:ℝ)+(priceAt tab (coeffA p) a l:ℝ)+(priceAt tab (coeffB p) b l:ℝ)+
      (priceAt tab (coeffC p) c l:ℝ)≤(p.cap:ℝ)+1/250 := by
    have castCheck := Rat.cast_le (K:=ℝ).mpr checked
    push_cast at castCheck
    norm_num at castCheck
    exact castCheck
  have restore := (scaleBounds_contains pi_contains l).2
  have lap := congrArg (fun t : ℝ => (l:ℝ)*Real.pi*t) sum
  linarith only [L,M,R,cert,restore,lap]

def children (a b : Band) := [(a.lower,b.lower),(a.lower,b.upper),(a.upper,b.lower),(a.upper,b.upper)]
def walk (tab : Array PointSample) (p : Payment) : Nat→Band→Band→Bool
  | 0,a,b => decide (1<a.lo+b.lo) || leaf tab p a b
  | n+1,a,b => decide (1<a.lo+b.lo) || leaf tab p a b ||
      (children a b).all (fun h => walk tab p n h.1 h.2)

private theorem child {a b : Band} {x y : ℝ} (hx : a.has x) (hy : b.has y) :
    ∃ z∈children a b,z.1.has x ∧ z.2.has y := by
  by_cases s : x≤(a.mid:ℝ) <;> by_cases t : y≤(b.mid:ℝ)
  · exact ⟨(a.lower,b.lower),by simp [children],⟨hx.1,s⟩,⟨hy.1,t⟩⟩
  · exact ⟨(a.lower,b.upper),by simp [children],⟨hx.1,s⟩,⟨le_of_not_ge t,hy.2⟩⟩
  · exact ⟨(a.upper,b.lower),by simp [children],⟨le_of_not_ge s,hx.2⟩,⟨hy.1,t⟩⟩
  · exact ⟨(a.upper,b.upper),by simp [children],⟨le_of_not_ge s,hx.2⟩,⟨le_of_not_ge t,hy.2⟩⟩

theorem walk_bound {tab : Array PointSample} (validated : validData tab=true) {p : Payment} {n : Nat} {a b : Band}
    (ok : walk tab p n a b=true) {x y z : ℝ} (hx : a.has x) (hy : b.has y) (hz : 0≤z) (sum : x+y+z=1) :
    val (coeffA p) (Real.pi*x)+val (coeffB p) (Real.pi*y)+val (coeffC p) (Real.pi*z)≤(p.cap:ℝ)+1/250 := by
  induction n generalizing a b with
  | zero =>
    rcases Bool.or_eq_true_iff.mp ok with bad | h
    · have fail : 1<(a.lo:ℝ)+b.lo := by exact_mod_cast of_decide_eq_true bad
      linarith only [hx.1,hy.1,hz,sum,fail]
    · exact leaf_bound validated h hx hy hz sum
  | succ n ih =>
    rcases Bool.or_eq_true_iff.mp ok with done | sub
    · rcases Bool.or_eq_true_iff.mp done with bad | h
      · have fail : 1<(a.lo:ℝ)+b.lo := by exact_mod_cast of_decide_eq_true bad
        linarith only [hx.1,hy.1,hz,sum,fail]
      · exact leaf_bound validated h hx hy hz sum
    · obtain ⟨q,m,l,r⟩ := child hx hy
      exact ih (List.all_eq_true.mp sub q m) l r

end DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanScalar
