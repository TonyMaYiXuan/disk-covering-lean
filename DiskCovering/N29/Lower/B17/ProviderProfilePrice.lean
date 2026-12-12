module

public import DiskCovering.N29.Lower.B17.ProviderProfileData
public import DiskCovering.N29.Lower.B17.MarkedSweep
meta import DiskCovering.N29.Lower.B17.ProviderProfileData
meta import DiskCovering.N29.Lower.B17.MarkedSweep

@[expose] public section

namespace DiskCovering.N29.Lower.B17.B17Unit22.ProviderProfile
open DiskCovering.N29.Lower.Classification Classification.TenInnerRadial DiskCovering.N29.Lower.B17.B17Unit22.TipChain DiskCovering.N29.Lower.B17.B17Unit22.TipArea Classification.B17Unit22.OrdinaryFoot DiskCovering.N29.Lower.B17.B17Unit22.OrdinaryFoot Fan.B17Unit22.FanOuter Classification.B17Unit22.FanOuter Exact.Interval
open scoped BigOperators
def knot (j : Nat) : ℚ := 3609/800-1+(j:ℚ)^2/256^2
def interval (i : Fin 256) : Bounds := ⟨knot i.val,knot (i.val+1)⟩
def validBin (i : Fin 256) : Bool :=
  let t := interval i
  let b := angleRow t (3609/800)
  let (h,k) := tariff.get i
  decide (3<t.lo ∧ 0≤h ∧ h≤1 ∧ 0≤k ∧ k≤1) &&
    Exact.Interval.RationalTrig.checkSinRadian h (1/(t.lo-1)) 2 && Exact.Interval.RationalTrig.checkSinRadian k (2/t.lo) 2 &&
    b.check t (3609/800) && decide (b.upper/5≤charges.get 0 ∧ h+b.upper/5≤charges.get 1 ∧ k+b.upper/5≤charges.get 2)
theorem checked_tariff : (∀ i,validBin i=true) ∧
    10*charges.get 0+5*charges.get 1+2*charges.get 2 < (6/5:ℚ)*(31415/10000) := by native_decide

theorem local_price {t : ℝ} (dom : (3609/800:ℝ)-1≤t ∧ t≤3609/800) :
    foot t/5≤(charges.get 0:ℝ) ∧
    Real.arcsin (1/(t-1))+foot t/5≤(charges.get 1:ℝ) ∧ Real.arcsin (2/t)+foot t/5≤(charges.get 2:ℝ) := by
  obtain ⟨i,low,high⟩ := Fan.B17Unit22.FanProduct.bin (fun j=>(knot j:ℝ)) t (n:=255)
    (by norm_num [knot]; linarith only [dom.1]) (by norm_num [knot];linarith only [dom.2])
  let tbox := interval i
  have mem : Contains tbox t := ⟨low,high⟩
  have rc := checked_tariff.1 i
  simp only [validBin,Bool.and_eq_true,decide_eq_true_eq] at rc
  obtain ⟨⟨⟨⟨⟨base,h0,h1,k0,k1⟩,ha⟩,ka⟩,ba⟩,c0,c1,c2⟩ := rc
  have rule {u x : ℚ} {s : ℝ} (lo : 0≤u) (hi : u≤1) (h : Exact.Interval.RationalTrig.checkSinRadian u x 2=true)
      (pos : 0≤s) (cap : s≤1) (comp : s≤(x:ℝ)) : Real.arcsin s≤(u:ℝ) := by
    apply (Real.arcsin_le_iff_le_sin (show s∈Set.Icc (-1:ℝ) 1 from ⟨by linarith,cap⟩) ?_).mpr
    · exact comp.trans (Exact.Interval.RationalTrig.sinRadianBounds_sound _ _ _ h).1
    · constructor <;> linarith [show (0:ℝ)≤u by exact_mod_cast lo,show (u:ℝ)≤1 by exact_mod_cast hi,Real.pi_gt_three]
  have pos : 3<(tbox.lo:ℝ) := by exact_mod_cast base
  have t3 : 3<t := pos.trans_le mem.1
  have h := rule h0 h1 ha (s:=1/(t-1)) (div_nonneg (by norm_num) (by linarith)) ((div_le_iff₀ (by linarith)).mpr (by linarith))
    (by push_cast;exact one_div_le_one_div_of_le (by linarith) (by linarith only [mem.1]))
  have k := rule k0 k1 ka (s:=2/t) (by positivity) ((div_le_iff₀ (by linarith)).mpr (by linarith))
    (by push_cast;exact div_le_div_of_nonneg_left (by norm_num) (by linarith) mem.1)
  have footB := (angleRow tbox (3609/800)).sound ba mem
  have same : ((3609/800:ℚ):ℝ)=DiskCovering.N29.Lower.B17.B17Unit22.DeepCircle.Q := by norm_num [DiskCovering.N29.Lower.B17.B17Unit22.DeepCircle.Q]
  rw [same,←MarkedLedger.Chart.foot_eq] at footB
  exact ⟨(div_le_div_of_nonneg_right footB (by norm_num)).trans (by exact_mod_cast c0),
    (add_le_add h (div_le_div_of_nonneg_right footB (by norm_num))).trans (by exact_mod_cast c1),
    (add_le_add k (div_le_div_of_nonneg_right footB (by norm_num))).trans (by exact_mod_cast c2)⟩

end DiskCovering.N29.Lower.B17.B17Unit22.ProviderProfile
