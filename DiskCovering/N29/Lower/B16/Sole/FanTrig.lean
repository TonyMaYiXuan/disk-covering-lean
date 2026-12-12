module

public import DiskCovering.N29.Lower.B16.Sole.HighStrips
public import DiskCovering.N29.Lower.NativeKernel
public import DiskCovering.N29.Lower.Classification.IntegerRadianBounds
meta import DiskCovering.N29.Lower.NativeKernel
meta import DiskCovering.N29.Lower.Classification.IntegerRadianBounds

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.FanSweep
open Exact.Interval Exact.Interval.ScalarTrigInterval DiskCovering.N29.Lower.Classification.TenInnerRadial B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Invoice

def piLo : ℚ := 314159265358979323846/10^20
def piHi : ℚ := 314159265358979323847/10^20

private def cosTabN : Nat := 1024
private def cosTabPi12 : Nat := 3141592653590

@[no_expose] def cosTab : Array Int :=
  Array.ofFn fun (k : Fin (cosTabN + 1)) =>
    Lower.NativeKernel.Trig.cosProposal (k.val * cosTabPi12 / cosTabN)

private def bracketCosTab (c : ℚ) : Nat := Id.run do
  let target := c.num * (Lower.NativeKernel.Trig.cosScale : Int)
  let cden : Int := c.den
  let mut lo : Nat := 0
  let mut hi : Nat := cosTabN
  while lo + 1 < hi do
    let mid := (lo + hi) / 2
    if cosTab[mid]! * cden ≤ target then hi := mid else lo := mid
  return lo

@[no_expose] def proposeUpperAngle (c : ℚ) : ℚ :=
  if 1 ≤ c then 0
  else if c ≤ -1 then piHi
  else
    let loIdx := bracketCosTab c
    let angLo := loIdx * cosTabPi12 / cosTabN
    let angHi := (loIdx + 1) * cosTabPi12 / cosTabN
    let pNat12 : Nat :=
      if loIdx ≥ 8 && loIdx + 8 ≤ cosTabN then
        let c0 := cosTab[loIdx]!
        let c1 := cosTab[loIdx + 1]!
        let cden : Int := c.den
        let target := c.num * (Lower.NativeKernel.Trig.cosScale : Int)
        let dC := c0 * cden - c1 * cden
        let num := (c0 * cden - target) * ((angHi - angLo : Nat) : Int)
        let frac := if dC > 0 then num / dC else ((angHi - angLo : Nat) : Int)
        let p0 := (angLo : Int) + frac
        let sinC : Int := (Lower.NativeKernel.Trig.lowerRootNat
          (cden * cden - c.num * c.num) (cden * cden).toNat : Int)
        if sinC > 0 then
          let denom := cden * sinC
          let cp0 := Lower.NativeKernel.Trig.cosProposal p0.toNat
          let p1 := p0 + (cp0 * cden - target) / denom
          let cp1 := Lower.NativeKernel.Trig.cosProposal p1.toNat
          let p2 := p1 + (cp1 * cden - target) / denom + 200
          if p2 ≥ 0 then p2.toNat else 0
        else
          Lower.NativeKernel.Trig.bisectAngle c.num c.den angLo angHi 24 + 500
      else
        Lower.NativeKernel.Trig.bisectAngle c.num c.den angLo angHi 24 + 500
    ((pNat12 / 100 + 1 : Nat) : ℚ) / 10000000000

@[no_expose] abbrev proposeAngleApprox := proposeUpperAngle

/-- Table+Newton proposal with outward rational Taylor verification. -/
def upperAngle (c : ℚ) :=
  if 1≤c then 0 else
  let p : ℚ := proposeUpperAngle c
  if 0≤p ∧ p≤piLo ∧ Exact.Interval.RationalTrig.checkCosRadian p (-2) c then p else
    let p2 : ℚ := ((bisectAngle c 0 (3141592654*angleScale/10^9) 44+256:ℕ):ℚ)/angleScale
    if 0≤p2 ∧ p2≤piLo ∧ Exact.Interval.RationalTrig.checkCosRadian p2 (-2) c then p2 else piHi

theorem upper_angle {x : ℝ} {c : ℚ} (bound : (c:ℝ)≤x) : Real.arccos x≤(upperAngle c:ℝ) := by
  have of_check {p : ℚ} (h0 : 0 ≤ p) (hpi : p ≤ piLo)
      (ok : Exact.Interval.RationalTrig.checkCosRadian p (-2) c = true) : Real.arccos x ≤ (p : ℝ) := by
    have hc : (Exact.Interval.RationalTrig.cosRadianBounds p).2 ≤ c := (of_decide_eq_true ok).2.2
    have pp : 0 ≤ (p : ℝ) := by exact_mod_cast h0
    have ph : (p : ℝ) ≤ Real.pi := (Rat.cast_le.mpr hpi).trans pi_contains.1
    have h := Exact.Interval.RationalTrig.cosRadian_enclosed p
      (by rw [abs_of_nonneg h0]; exact hpi.trans (by norm_num [piLo]))
    have hc' := h.2.trans ((Rat.cast_le.mpr hc).trans bound)
    simpa only [Real.arccos_cos pp ph] using Real.arccos_le_arccos hc'
  unfold upperAngle
  split
  · rename_i big
    have one : (1 : ℝ) ≤ (c : ℝ) := by
      simpa only [Rat.cast_one] using (Rat.cast_le.mpr big : ((1 : ℚ) : ℝ) ≤ (c : ℝ))
    rw [Real.arccos_of_one_le (one.trans bound), Rat.cast_zero]
  · dsimp only
    split
    · rename_i good; exact of_check good.1 good.2.1 good.2.2
    · split
      · rename_i good2; exact of_check good2.1 good2.2.1 good2.2.2
      · exact (Real.arccos_le_pi x).trans pi_contains.2

def inverseCos (C : Bounds) : Bounds := ⟨piLo-upperAngle (-C.hi),upperAngle C.lo⟩
theorem inverse_cos {C : Bounds} {x : ℝ} (mem : Contains C x) : Contains (inverseCos C) (Real.arccos x) := by
  have lower:=upper_angle (c:= -C.hi) (x:= -x) (by simpa using neg_le_neg mem.2)
  rw [Real.arccos_neg] at lower
  refine ⟨?_,upper_angle mem.1⟩
  unfold inverseCos;push_cast
  linarith only [lower,show (piLo:ℝ)≤Real.pi from pi_contains.1]

def cosineBox (A : Bounds) : Bounds:=⟨(Exact.Interval.RationalTrig.cosRadianBounds A.hi).1,(Exact.Interval.RationalTrig.cosRadianBounds A.lo).2⟩
def sineBox (A : Bounds) : Bounds:=⟨(Exact.Interval.RationalTrig.sinRadianBounds A.lo).1,(Exact.Interval.RationalTrig.sinRadianBounds A.hi).2⟩
def legal (A : Bounds) := 0≤A.lo ∧ A.lo≤A.hi ∧ A.hi≤61/100
instance (A : Bounds) : Decidable (legal A):=by unfold legal;infer_instance

theorem trigs {A : Bounds} {a : ℝ} (ok : legal A) (mem : Contains A a) :
    Contains (cosineBox A) (Real.cos a) ∧ Contains (sineBox A) (Real.sin a) := by
  obtain ⟨l,ord,h⟩:=ok
  have ol : (0:ℝ)≤A.lo:=by exact_mod_cast l
  have hh : (A.hi:ℝ)≤61/100 := by
    simpa only [Rat.cast_div, Rat.cast_ofNat] using
      (Rat.cast_le.mpr h : (A.hi : ℝ) ≤ ((61 / 100 : ℚ) : ℝ))
  have m : (A.hi:ℝ)≤Real.pi/2:=by linarith only [Real.pi_gt_three,hh]
  have ml:=ol.trans mem.1
  have left : |A.lo|≤7:=by rw [abs_of_nonneg l];linarith only [ord,h]
  have right : |A.hi|≤7:=by rw [abs_of_nonneg (l.trans ord)];linarith only [h]
  have hm:=Exact.Interval.RationalTrig.cosRadian_enclosed A.hi right
  have hl:=Exact.Interval.RationalTrig.cosRadian_enclosed A.lo left
  have sm:=Exact.Interval.RationalTrig.sinRadian_enclosed A.hi right
  have sl:=Exact.Interval.RationalTrig.sinRadian_enclosed A.lo left
  exact ⟨⟨hm.1.trans (Real.cos_le_cos_of_nonneg_of_le_pi ml (by linarith only [m,Real.pi_pos]) mem.2),
    (Real.cos_le_cos_of_nonneg_of_le_pi ol (by linarith only [mem.2,m,Real.pi_pos]) mem.1).trans hl.2⟩,
    ⟨sl.1.trans (Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith only [ol,Real.pi_pos]) (mem.2.trans m) mem.1),
      (Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith only [ml,Real.pi_pos]) m mem.2).trans sm.2⟩⟩

def globalCos : ℚ := lowerRoot (1-1/q^2)
theorem global_ok : 0≤globalCos ∧ globalCos^2≤1-1/q^2:=by decide +kernel

def handCos (U : Bounds) :=
  max (1-1/(2*U.lo^2)) (if U.hi^2≤q^2-1 then max globalCos (cone q U.hi) else globalCos)

theorem hand_cos {R u : ℝ} {U : Bounds} (base : (q:ℝ)≤R) (inR : u≤R) (mem : Contains U u)
    (pos : 0<U.lo) : (handCos U:ℝ)≤cone R u := by
  have lo : (0:ℝ)<U.lo:=by exact_mod_cast pos
  have up:=lo.trans_le mem.1
  have qp : (0:ℝ)<q:=by norm_num [q]
  have r1 : (1:ℝ)-1/(2*(U.lo:ℝ)^2)≤cone R u:=by
    have inv:=div_le_div_of_nonneg_left (show (0:ℝ)≤1 by norm_num) (show 0<2*(U.lo:ℝ)^2 by positivity)
      (show 2*(U.lo:ℝ)^2≤2*u^2 by linarith only [pow_le_pow_left₀ lo.le mem.1 2])
    have form : cone u u=1-1/(2*u^2):=by unfold cone;field_simp [up.ne'];ring
    have r:=cone_radius le_rfl inR up;rw [form] at r;linarith only [r,inv]
  have global:=cone_global up base (z:=(globalCos:ℝ)) (by exact_mod_cast global_ok.1) (by exact_mod_cast global_ok.2)
  unfold handCos
  split
  · rename_i small
    have e : (U.hi:ℝ)^2≤(q:ℝ)^2-1:=by exact_mod_cast small
    have high:=up.trans_le mem.2
    have uq : u≤(q:ℝ):=mem.2.trans ((sq_le_sq₀ high.le qp.le).mp (by linarith only [e]))
    have r:=(cone_decreasing up mem.2 qp e).trans (cone_radius uq base up)
    push_cast;exact max_le r1 (max_le global (by simpa only [cone,Rat.cast_div,Rat.cast_pow,Rat.cast_sub,Rat.cast_add,
      Rat.cast_mul,Rat.cast_one,Rat.cast_ofNat] using r))
  · push_cast;exact max_le r1 global

end DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.FanSweep
