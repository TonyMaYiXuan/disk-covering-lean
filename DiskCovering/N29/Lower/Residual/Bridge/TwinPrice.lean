module

public import DiskCovering.N29.Lower.Residual.Bridge.TwinRods
public import DiskCovering.N29.Lower.B17.Fan.ScalarData
meta import DiskCovering.N29.Lower.Residual.Bridge.TwinRods
meta import DiskCovering.N29.Lower.B17.Fan.ScalarData

@[expose] public section

namespace DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.Port.Twins.Price
open B17.Fan.B17Unit22.FanScalar Exact.Interval Exact.Interval.ScalarTrigInterval
open scoped BigOperators Classical
noncomputable section

structure Tariff where
  a : Coeff
  b : Coeff
  c : Coeff
  cap : ℚ

def row (t : Kind) (j : Face t) : Tariff :=
  let at' := fun h => (⟨rod t j h,-rate t j h,0⟩:Coeff)
  ⟨at' 0,at' 1,at' 2,limit t j⟩

theorem selected_angles : validData samples=true := by native_decide

def leaf (tab : Array PointSample) (p : Tariff) (a b : Band) : Bool :=
  let c := third a b
  let l := median (grad tab (p.a) a) (grad tab (p.b) b) (grad tab (p.c) c)
  decide (a.ok ∧ b.ok ∧ c.ok ∧ (scaleBounds piBounds l).hi+priceAt tab (p.a) a l+
    priceAt tab (p.b) b l+priceAt tab (p.c) c l≤p.cap)

private theorem leaf_bound {tab : Array PointSample} (validated : validData tab=true) {p : Tariff} {a b : Band}
    (ok : leaf tab p a b=true) {x y z : ℝ} (hx : a.has x) (hy : b.has y) (hz : 0≤z) (sum : x+y+z=1) :
    val (p.a) (Real.pi*x)+val (p.b) (Real.pi*y)+val (p.c) (Real.pi*z)≤(p.cap:ℝ) := by
  let c := third a b
  let l := median (grad tab (p.a) a) (grad tab (p.b) b) (grad tab (p.c) c)
  obtain ⟨ba,bb,bc,checked⟩ := of_decide_eq_true ok
  have hc : c.has z := by
    obtain ⟨xl,xu⟩ := hx;obtain ⟨yl,yu⟩ := hy
    dsimp only [c,third,B17.Fan.B17Unit22.FanScalar.Band.has];push_cast
    exact ⟨max_le hz (by linarith only [sum,xu,yu]),by linarith only [sum,xl,yl]⟩
  have L := priced validated (q:=(p.a)) ba hx l
  have M := priced validated (q:=(p.b)) bb hy l
  have R := priced validated (q:=(p.c)) bc hc l
  have cert : ((scaleBounds piBounds l).hi:ℝ)+(priceAt tab (p.a) a l:ℝ)+(priceAt tab (p.b) b l:ℝ)+
      (priceAt tab (p.c) c l:ℝ)≤(p.cap:ℝ) := by exact_mod_cast checked
  have restore := (scaleBounds_contains pi_contains l).2
  have lap := congrArg (fun t : ℝ => (l:ℝ)*Real.pi*t) sum
  linarith only [L,M,R,cert,restore,lap]

def walk (tab : Array PointSample) (p : Tariff) : Nat→Band→Band→Bool
  | 0,a,b => decide (1<a.lo+b.lo) || leaf tab p a b
  | n+1,a,b => decide (1<a.lo+b.lo) || leaf tab p a b ||
      (children a b).all (fun h => walk tab p n h.1 h.2)

private theorem child_has {a b : Band} {x y : ℝ} (hx : a.has x) (hy : b.has y) :
    ∃ z∈children a b,z.1.has x ∧ z.2.has y := by
  by_cases s : x≤(a.mid:ℝ) <;> by_cases t : y≤(b.mid:ℝ)
  · exact ⟨(a.lower,b.lower),by simp [children],⟨hx.1,s⟩,⟨hy.1,t⟩⟩
  · exact ⟨(a.lower,b.upper),by simp [children],⟨hx.1,s⟩,⟨le_of_not_ge t,hy.2⟩⟩
  · exact ⟨(a.upper,b.lower),by simp [children],⟨le_of_not_ge s,hx.2⟩,⟨hy.1,t⟩⟩
  · exact ⟨(a.upper,b.upper),by simp [children],⟨le_of_not_ge s,hx.2⟩,⟨le_of_not_ge t,hy.2⟩⟩

theorem walk_bound {tab : Array PointSample} (validated : validData tab=true) {p : Tariff} {n : Nat} {a b : Band}
    (ok : walk tab p n a b=true) {x y z : ℝ} (hx : a.has x) (hy : b.has y) (hz : 0≤z) (sum : x+y+z=1) :
    val (p.a) (Real.pi*x)+val (p.b) (Real.pi*y)+val (p.c) (Real.pi*z)≤(p.cap:ℝ) := by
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
    · obtain ⟨q,m,l,r⟩ := child_has hx hy
      exact ih (List.all_eq_true.mp sub q m) l r

def fullBand : Band := ⟨0,1⟩

def zeroPrice (p : Tariff) : ℚ := max 0 (max (-p.a.d) (max (-p.b.d) (-p.c.d)))
def checked (t : Kind) (j : Face t) :=
  let p := row t j
  decide (zeroPrice p*piBounds.hi≤p.cap) && walk samples p 30 fullBand fullBand
theorem unit_bound {depth : Nat} (p : Tariff) (okRow : walk samples p depth fullBand fullBand=true) {a b c:ℝ} (ha : a∈Set.Icc (0:ℝ) Real.pi)
    (hb : b∈Set.Icc (0:ℝ) Real.pi) (hc : c∈Set.Icc (0:ℝ) Real.pi) (sum : a+b+c=Real.pi) :
    val (p.a) a+val (p.b) b+val (p.c) c≤(p.cap:ℝ) := by
  have h := okRow
  have domain {t:ℝ} (bound : t∈Set.Icc (0:ℝ) Real.pi) : fullBand.has (t/Real.pi) :=
    ⟨by simpa [fullBand] using div_nonneg bound.1 Real.pi_pos.le,by simpa [fullBand] using (div_le_one Real.pi_pos).mpr bound.2⟩
  have lap : a/Real.pi+b/Real.pi+c/Real.pi=1 := by rw [←add_div,←add_div,sum,div_self Real.pi_ne_zero]
  have endpt := walk_bound selected_angles h (domain ha) (domain hb) (div_nonneg hc.1 Real.pi_pos.le) lap
  have cancel (t : ℝ) : Real.pi*(t/Real.pi)=t := by field_simp
  simpa only [cancel] using endpt

theorem zero_bound (p : Tariff) (test : zeroPrice p*piBounds.hi≤p.cap) {a b c : ℝ}
    (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) (sum : a+b+c=Real.pi) :
    -(p.a.d:ℝ)*a-(p.b.d:ℝ)*b-(p.c.d:ℝ)*c≤(p.cap:ℝ) := by
  have h0 : 0≤zeroPrice p := le_max_left _ _
  have hA : -p.a.d≤zeroPrice p := (le_max_left _ _).trans (le_max_right _ _)
  have hB : -p.b.d≤zeroPrice p := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hC : -p.c.d≤zeroPrice p := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have a' := mul_le_mul_of_nonneg_right (show -(p.a.d:ℝ)≤(zeroPrice p:ℝ) by exact_mod_cast hA) ha
  have b' := mul_le_mul_of_nonneg_right (show -(p.b.d:ℝ)≤(zeroPrice p:ℝ) by exact_mod_cast hB) hb
  have c' := mul_le_mul_of_nonneg_right (show -(p.c.d:ℝ)≤(zeroPrice p:ℝ) by exact_mod_cast hC) hc
  have lim : (zeroPrice p:ℝ)*piBounds.hi≤(p.cap:ℝ) := by exact_mod_cast test
  have up := mul_le_mul_of_nonneg_left pi_contains.2 (by exact_mod_cast h0 : 0≤(zeroPrice p:ℝ))
  have all := congrArg (fun v : ℝ => (zeroPrice p:ℝ)*v) sum
  linarith only [a',b',c',all,lim,up]

end
end DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.Port.Twins.Price
