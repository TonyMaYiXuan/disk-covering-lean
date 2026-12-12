module

public import DiskCovering.N29.Lower.Residual.Twelve.AreaWindows
public import DiskCovering.N29.Lower.Residual.Twelve.IrregularRods
public import DiskCovering.N29.Lower.NativeKernel
meta import DiskCovering.N29.Lower.NativeKernel

@[expose] public section

namespace DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows
open Bridge.Receiver.BridgeLeaf (Slot)
open Geometry.Basic (cross dot)
open Geometry.Rod (orient)
open DiskCovering.N29.Lower.Classification Geometry.Radial.UnitDiskVoronoi Geometry.UnitDiskVoronoi
open scoped Classical
noncomputable section

structure Phase where
  lo : ℚ
  hi : ℚ
  cosine : ℤ
  sine : ℤ
  cosError : ℚ
  sinError : ℚ
  cosWidth : ℚ
  deriving DecidableEq, Repr

def Phase.c (s : Phase) : ℚ := (s.cosine:ℚ)/10^6
def Phase.s (s : Phase) : ℚ := (s.sine:ℚ)/10^6
def Phase.intercept (p : Phase) : ℚ := -p.cosWidth+p.cosError+p.sinError
def Phase.checked (p : Phase) : Bool :=
  decide (0≤p.lo ∧ p.lo≤p.hi ∧ p.hi≤1) &&
    (Exact.Interval.RationalTrig.checkCosTurn ((p.lo+p.hi)/2) (p.c-p.cosError) (p.c+p.cosError) &&
    (Exact.Interval.RationalTrig.checkSinTurn ((p.lo+p.hi)/2) (p.s-p.sinError) (p.s+p.sinError) &&
      Exact.Interval.RationalTrig.checkCosTurn ((p.hi-p.lo)/2) p.cosWidth 2))

private theorem integerTaylor_den_pos (sine : Bool) (n : Int) (d : Nat) (hd : 0 < d) (k : Nat) :
    0 < (Lower.NativeKernel.Trig.integerTaylor sine n d k).2.2 := by
  induction k with
  | zero =>
    cases sine
    · change (0 : Int) < 1; decide
    · change (0 : Int) < (d : Int); exact_mod_cast hd
  | succ k ih =>
    unfold Lower.NativeKernel.Trig.integerTaylor
    dsimp only
    have hd' : (0 : Int) < (d : Int) := by exact_mod_cast hd
    have hf : (0 : Int) < (Lower.NativeKernel.Trig.taylorFactor sine k : Int) := by
      unfold Lower.NativeKernel.Trig.taylorFactor; cases sine <;> simp <;> positivity
    exact mul_pos ih (mul_pos (mul_pos hd' hd') hf)

private theorem integerTaylor_ratio_eq (sine : Bool) (n : Int) (d : Nat) (hd : 0 < d) (k : Nat) :
    let st := Lower.NativeKernel.Trig.integerTaylor sine n d k
    ((st.1 : ℚ) / (st.2.2 : ℚ), (st.2.1 : ℚ) / (st.2.2 : ℚ)) =
      if sine then Exact.Interval.RationalTrig.sinTaylorState ((n : ℚ) / (d : ℚ)) k
      else Exact.Interval.RationalTrig.cosTaylorState ((n : ℚ) / (d : ℚ)) k := by
  induction k with
  | zero =>
    cases sine <;> simp [Lower.NativeKernel.Trig.integerTaylor, Exact.Interval.RationalTrig.sinTaylorState,
      Exact.Interval.RationalTrig.cosTaylorState]
  | succ k ih =>
    set st := Lower.NativeKernel.Trig.integerTaylor sine n d k
    have hden : 0 < st.2.2 := integerTaylor_den_pos sine n d hd k
    have hden' : (st.2.2 : ℚ) ≠ 0 := by exact_mod_cast ne_of_gt hden
    have hxd : (d : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hd
    have hfpos : 0 < Lower.NativeKernel.Trig.taylorFactor sine k := by
      unfold Lower.NativeKernel.Trig.taylorFactor; cases sine <;> simp
    have hf' : (Lower.NativeKernel.Trig.taylorFactor sine k : ℚ) ≠ 0 := by
      exact_mod_cast Nat.ne_of_gt hfpos
    have hstep :
        (((-st.1 * (n * n) : Int) : ℚ) /
            ((st.2.2 * ((d : Int) * (d : Int) * (Lower.NativeKernel.Trig.taylorFactor sine k : Int)) : Int) : ℚ),
         ((st.2.1 * ((d : Int) * (d : Int) * (Lower.NativeKernel.Trig.taylorFactor sine k : Int)) +
            -st.1 * (n * n) : Int) : ℚ) /
            ((st.2.2 * ((d : Int) * (d : Int) * (Lower.NativeKernel.Trig.taylorFactor sine k : Int)) : Int) : ℚ)) =
        (-((st.1 : ℚ) / (st.2.2 : ℚ)) * ((n : ℚ) / (d : ℚ)) ^ 2 /
            (Lower.NativeKernel.Trig.taylorFactor sine k : ℚ),
          ((st.2.1 : ℚ) / (st.2.2 : ℚ)) +
            (-((st.1 : ℚ) / (st.2.2 : ℚ)) * ((n : ℚ) / (d : ℚ)) ^ 2 /
              (Lower.NativeKernel.Trig.taylorFactor sine k : ℚ))) := by
      push_cast; exact Prod.ext (by field_simp) (by field_simp)
    cases sine
    · simp only [Bool.false_eq_true, ite_false] at ih ⊢
      rw [Exact.Interval.RationalTrig.cosTaylorState, ← ih]
      simpa only [Lower.NativeKernel.Trig.integerTaylor, Lower.NativeKernel.Trig.taylorFactor,
        Bool.false_eq_true, ite_false, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one] using hstep
    · simp only [ite_true] at ih ⊢
      rw [Exact.Interval.RationalTrig.sinTaylorState, ← ih]
      simpa only [Lower.NativeKernel.Trig.integerTaylor, Lower.NativeKernel.Trig.taylorFactor,
        ite_true, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat] using hstep

theorem turnTaylorFrac_spec (sine : Bool) (uNum : Int) (uDen : Nat) (hd : 0 < uDen) :
    let res := Lower.NativeKernel.TrigExt.turnTaylorFrac sine uNum uDen
    0 < res.2 ∧ (res.1 : ℚ) / (res.2 : ℚ) =
      if sine then Exact.Interval.RationalTrig.sinTurnCenter ((uNum : ℚ) / (uDen : ℚ))
      else Exact.Interval.RationalTrig.cosTurnCenter ((uNum : ℚ) / (uDen : ℚ)) := by
  unfold Lower.NativeKernel.TrigExt.turnTaylorFrac
  set rawN : Int := Lower.NativeKernel.TrigExt.twoPiNum * uNum
  set rawD : Nat := Lower.NativeKernel.TrigExt.twoPiDen * uDen
  have hrawD : 0 < rawD := Nat.mul_pos (by decide) hd
  set g := Nat.gcd rawN.natAbs rawD
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right _ hrawD
  have hg_dvdD : g ∣ rawD := Nat.gcd_dvd_right _ _
  have hg_dvdN : (g : Int) ∣ rawN := Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_left _ _)
  set xN : Int := if g ≤ 1 then rawN else rawN / (g : Int)
  set xD : Nat := if g ≤ 1 then rawD else rawD / g
  have hxD_pos : 0 < xD := by
    dsimp only [xD]
    split_ifs
    · exact hrawD
    · exact Nat.div_pos (Nat.le_of_dvd hrawD hg_dvdD) hg_pos
  have hx_eq : (xN : ℚ) / (xD : ℚ) = 2 * Exact.Interval.RationalTrig.piApprox * ((uNum : ℚ) / (uDen : ℚ)) := by
    have hbase : (rawN : ℚ) / (rawD : ℚ) = 2 * Exact.Interval.RationalTrig.piApprox * ((uNum : ℚ) / (uDen : ℚ)) := by
      dsimp only [rawN, rawD, Lower.NativeKernel.TrigExt.twoPiNum, Lower.NativeKernel.TrigExt.twoPiDen,
        Exact.Interval.RationalTrig.piApprox]
      have hu : (uDen : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hd
      push_cast; field_simp; ring
    rw [← hbase]
    dsimp only [xN, xD]
    split_ifs
    · rfl
    · have hDmul : rawD / g * g = rawD := Nat.div_mul_cancel hg_dvdD
      have hNmul : rawN / (g : Int) * (g : Int) = rawN := Int.ediv_mul_cancel hg_dvdN
      have hg0 : (g : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hg_pos
      have hD0 : ((rawD / g : Nat) : ℚ) ≠ 0 := by
        have hpos : 0 < rawD / g := Nat.div_pos (Nat.le_of_dvd hrawD hg_dvdD) hg_pos
        exact_mod_cast Nat.ne_of_gt hpos
      have hDcast : ((rawD / g : Nat) : ℚ) * (g : ℚ) = (rawD : ℚ) := by exact_mod_cast hDmul
      have hNcast : ((rawN / (g : Int) : Int) : ℚ) * (g : ℚ) = (rawN : ℚ) := by exact_mod_cast hNmul
      rw [← hNcast, ← hDcast, mul_div_mul_right _ _ hg0]
  refine ⟨integerTaylor_den_pos sine xN xD hxD_pos 24, ?_⟩
  have hrat := congrArg Prod.snd (integerTaylor_ratio_eq sine xN xD hxD_pos 24)
  dsimp only at hrat ⊢
  rw [hrat, hx_eq]
  cases sine <;> rfl

theorem checkTurnInt_eq (sine : Bool) (u lo hi : ℚ) :
    Lower.NativeKernel.TrigExt.checkTurnInt sine u.num u.den lo.num lo.den hi.num hi.den =
      if sine then Exact.Interval.RationalTrig.checkSinTurn u lo hi else Exact.Interval.RationalTrig.checkCosTurn u lo hi := by
  unfold Lower.NativeKernel.TrigExt.checkTurnInt
  have hu0 : (0 : Int) ≤ u.num ↔ (0 : ℚ) ≤ u := by
    conv_rhs => rw [← Rat.num_div_den u]
    have hd : (0 : ℚ) < (u.den : ℚ) := by exact_mod_cast u.den_pos
    rw [le_div_iff₀ hd, zero_mul, ← Int.cast_zero (R := ℚ), Int.cast_le]
  have hu1 : u.num ≤ (u.den : Int) ↔ u ≤ 1 := by
    conv_rhs => rw [← Rat.num_div_den u]
    have hd : (0 : ℚ) < (u.den : ℚ) := by exact_mod_cast u.den_pos
    rw [div_le_iff₀ hd, one_mul, ← Int.cast_natCast (R := ℚ) u.den, Int.cast_le]
  by_cases hrange : 0 ≤ u ∧ u ≤ 1
  · have hcond : (decide (0 ≤ u.num) && decide (u.num ≤ (u.den : Int))) = true := by
      simp [hu0.mpr hrange.1, hu1.mpr hrange.2]
    rw [ite_eq_left hcond]
    have htf := turnTaylorFrac_spec sine u.num u.den u.den_pos
    set sd := Lower.NativeKernel.TrigExt.turnTaylorFrac sine u.num u.den
    have hd_pos : (0 : Int) < sd.2 := htf.1
    have hval : (sd.1 : ℚ) / (sd.2 : ℚ) =
        if sine then Exact.Interval.RationalTrig.sinTurnCenter u else Exact.Interval.RationalTrig.cosTurnCenter u := by
      simpa [Rat.num_div_den u] using htf.2
    set eNum : Int := 10 * u.num + (u.den : Int)
    set eDen : Int := Lower.NativeKernel.Trig.radianErrDen * (u.den : Int)
    have heDen_pos : (0 : Int) < eDen := by
      have : (0 : Int) < (u.den : Int) := by exact_mod_cast u.den_pos
      have : (0 : Int) < Lower.NativeKernel.Trig.radianErrDen := by decide
      positivity
    have herr : (eNum : ℚ) / (eDen : ℚ) = Exact.Interval.RationalTrig.turnError u := by
      dsimp only [eNum, eDen, Lower.NativeKernel.Trig.radianErrDen, Exact.Interval.RationalTrig.turnError]
      conv_rhs => rw [← Rat.num_div_den u]
      have hud : (u.den : ℚ) ≠ 0 := by exact_mod_cast u.den_nz
      push_cast; field_simp; ring
    have hdenE_pos : (0 : Int) < sd.2 * eDen := mul_pos hd_pos heDen_pos
    have hdenE_q : (0 : ℚ) < ((sd.2 * eDen : Int) : ℚ) := by exact_mod_cast hdenE_pos
    have hlo_q : (0 : ℚ) < (lo.den : ℚ) := by exact_mod_cast lo.den_pos
    have hhi_q : (0 : ℚ) < (hi.den : ℚ) := by exact_mod_cast hi.den_pos
    have hsub : ((sd.1 * eDen - sd.2 * eNum : Int) : ℚ) / ((sd.2 * eDen : Int) : ℚ) =
        (sd.1 : ℚ) / (sd.2 : ℚ) - (eNum : ℚ) / (eDen : ℚ) := by
      have h1 : (sd.2 : ℚ) ≠ 0 := by exact_mod_cast ne_of_gt hd_pos
      have h2 : (eDen : ℚ) ≠ 0 := by exact_mod_cast ne_of_gt heDen_pos
      push_cast; field_simp
    have hadd : ((sd.1 * eDen + sd.2 * eNum : Int) : ℚ) / ((sd.2 * eDen : Int) : ℚ) =
        (sd.1 : ℚ) / (sd.2 : ℚ) + (eNum : ℚ) / (eDen : ℚ) := by
      have h1 : (sd.2 : ℚ) ≠ 0 := by exact_mod_cast ne_of_gt hd_pos
      have h2 : (eDen : ℚ) ≠ 0 := by exact_mod_cast ne_of_gt heDen_pos
      push_cast; field_simp
    have hlo_iff :
        lo.num * (sd.2 * eDen) ≤ (sd.1 * eDen - sd.2 * eNum) * (lo.den : Int) ↔
          lo ≤ (sd.1 : ℚ) / (sd.2 : ℚ) - (eNum : ℚ) / (eDen : ℚ) := by
      conv_rhs => rw [← hsub, ← Rat.num_div_den lo]
      rw [div_le_div_iff₀ hlo_q hdenE_q]
      have hL : (lo.num : ℚ) * ((sd.2 * eDen : Int) : ℚ) = ((lo.num * (sd.2 * eDen) : Int) : ℚ) := by push_cast; rfl
      have hR : ((sd.1 * eDen - sd.2 * eNum : Int) : ℚ) * (lo.den : ℚ) =
          (((sd.1 * eDen - sd.2 * eNum) * (lo.den : Int) : Int) : ℚ) := by push_cast; rfl
      rw [hL, hR, Int.cast_le]
    have hhi_iff :
        (sd.1 * eDen + sd.2 * eNum) * (hi.den : Int) ≤ hi.num * (sd.2 * eDen) ↔
          (sd.1 : ℚ) / (sd.2 : ℚ) + (eNum : ℚ) / (eDen : ℚ) ≤ hi := by
      conv_rhs => rw [← hadd, ← Rat.num_div_den hi]
      rw [div_le_div_iff₀ hdenE_q hhi_q]
      have hL : ((sd.1 * eDen + sd.2 * eNum : Int) : ℚ) * (hi.den : ℚ) =
          (((sd.1 * eDen + sd.2 * eNum) * (hi.den : Int) : Int) : ℚ) := by push_cast; rfl
      have hR : (hi.num : ℚ) * ((sd.2 * eDen : Int) : ℚ) = ((hi.num * (sd.2 * eDen) : Int) : ℚ) := by push_cast; rfl
      rw [hL, hR, Int.cast_le]
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq, hlo_iff, hhi_iff, herr]
    cases sine
    · simp only [Bool.false_eq_true, ite_false] at hval ⊢
      simp only [Exact.Interval.RationalTrig.checkCosTurn, Exact.Interval.RationalTrig.cosTurnBounds, decide_eq_true_eq,
        hrange.1, hrange.2, true_and, hval]
    · simp only [ite_true] at hval ⊢
      simp only [Exact.Interval.RationalTrig.checkSinTurn, Exact.Interval.RationalTrig.sinTurnBounds, decide_eq_true_eq,
        hrange.1, hrange.2, true_and, hval]
  · have hcond : ¬((decide (0 ≤ u.num) && decide (u.num ≤ (u.den : Int))) = true) := by
      simp [hu0, hu1]; intro h1; exact not_le.mp (fun h2 => hrange ⟨h1, h2⟩)
    rw [ite_eq_right hcond]
    symm
    cases sine
    · simp only [Bool.false_eq_true, ite_false, Exact.Interval.RationalTrig.checkCosTurn, decide_eq_false_iff_not]
      intro h; exact hrange ⟨h.1, h.2.1⟩
    · simp only [ite_true, Exact.Interval.RationalTrig.checkSinTurn, decide_eq_false_iff_not]
      intro h; exact hrange ⟨h.1, h.2.1⟩

def Phase.checkedNative (p : Phase) : Bool :=
  let m := (p.lo + p.hi) / 2
  let w := (p.hi - p.lo) / 2
  let cLo := p.c - p.cosError
  let cHi := p.c + p.cosError
  let sLo := p.s - p.sinError
  let sHi := p.s + p.sinError
  decide (0 ≤ p.lo ∧ p.lo ≤ p.hi ∧ p.hi ≤ 1) &&
    (Lower.NativeKernel.TrigExt.checkTurnInt false m.num m.den cLo.num cLo.den cHi.num cHi.den &&
    (Lower.NativeKernel.TrigExt.checkTurnInt true m.num m.den sLo.num sLo.den sHi.num sHi.den &&
      Lower.NativeKernel.TrigExt.checkTurnInt false w.num w.den p.cosWidth.num p.cosWidth.den 2 1))

@[csimp] theorem Phase.checked_eq_native : @Phase.checked = @Phase.checkedNative := by
  funext p
  unfold Phase.checked Phase.checkedNative
  dsimp only
  rw [checkTurnInt_eq false ((p.lo + p.hi) / 2) (p.c - p.cosError) (p.c + p.cosError),
      checkTurnInt_eq true ((p.lo + p.hi) / 2) (p.s - p.sinError) (p.s + p.sinError),
      show Lower.NativeKernel.TrigExt.checkTurnInt false
          ((p.hi - p.lo) / 2).num ((p.hi - p.lo) / 2).den p.cosWidth.num p.cosWidth.den 2 1 =
        Lower.NativeKernel.TrigExt.checkTurnInt false
          ((p.hi - p.lo) / 2).num ((p.hi - p.lo) / 2).den p.cosWidth.num p.cosWidth.den
          (2 : ℚ).num (2 : ℚ).den from rfl,
      checkTurnInt_eq false ((p.hi - p.lo) / 2) p.cosWidth 2]
  simp only [Bool.false_eq_true, ite_false, ite_true]

private theorem errorProduct {v w e : ℝ} (a : |v|≤e) (b : |w|≤1) : v*w≤e := by
  calc
    v*w≤|v*w| := le_abs_self _
    _ = |v| * |w| := abs_mul _ _
    _ ≤ e*1 := mul_le_mul a b (abs_nonneg _) ((abs_nonneg _).trans a)
    _ = _ := mul_one _

theorem Phase.sound (p : Phase) (checked : p.checked=true) {u : ℝ}
    (a : (p.lo:ℝ)≤u) (b : u≤(p.hi:ℝ)) :
    -(p.c:ℝ)*Real.cos (2*Real.pi*u)-(p.s:ℝ)*Real.sin (2*Real.pi*u)≤(p.intercept:ℝ) := by
  obtain ⟨range,tests⟩ := Bool.and_eq_true_iff.mp checked
  obtain ⟨c,tests⟩ := Bool.and_eq_true_iff.mp tests
  obtain ⟨s,h⟩ := Bool.and_eq_true_iff.mp tests
  obtain ⟨aa,ab,bb⟩ := of_decide_eq_true range
  let m := 2*Real.pi*(((p.lo+p.hi)/2:ℚ):ℝ)
  let d := 2*Real.pi*(((p.hi-p.lo)/2:ℚ):ℝ)
  let t := 2*Real.pi*u
  have C := Exact.Interval.RationalTrig.cosTurnBounds_sound _ _ _ c
  have S := Exact.Interval.RationalTrig.sinTurnBounds_sound _ _ _ s
  have W := (Exact.Interval.RationalTrig.cosTurnBounds_sound _ _ _ h).1
  change _≤Real.cos m ∧ Real.cos m≤_ at C
  change _≤Real.sin m ∧ Real.sin m≤_ at S
  change (p.cosWidth:ℝ)≤Real.cos d at W
  push_cast at C S
  have Hc : |Real.cos m-(p.c:ℝ)|≤(p.cosError:ℝ) := abs_le.mpr ⟨by linarith [C.1],by linarith [C.2]⟩
  have Hs : |Real.sin m-(p.s:ℝ)|≤(p.sinError:ℝ) := abs_le.mpr ⟨by linarith [S.1],by linarith [S.2]⟩
  have U0 : 0≤(p.lo:ℝ) := by exact_mod_cast aa
  have U1 : (p.hi:ℝ)≤1 := by exact_mod_cast bb
  have E : |t-m|≤d := by
    apply abs_le.mpr
    dsimp [t,m,d];push_cast
    constructor <;> nlinarith only [mul_nonneg Real.pi_pos.le (sub_nonneg.mpr a),mul_nonneg Real.pi_pos.le (sub_nonneg.mpr b)]
  have D : d≤Real.pi := by
    dsimp [d]
    push_cast
    nlinarith only [mul_nonneg Real.pi_pos.le U0,mul_nonneg Real.pi_pos.le (sub_nonneg.mpr U1)]
  have cmp := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg (t-m)) D E
  rw [Real.cos_abs,Real.cos_sub] at cmp
  have EC := errorProduct Hc (abs_le.mpr ⟨Real.neg_one_le_cos t,Real.cos_le_one t⟩)
  have ES := errorProduct Hs (abs_le.mpr ⟨Real.neg_one_le_sin t,Real.sin_le_one t⟩)
  change -(p.c:ℝ)*Real.cos t-(p.s:ℝ)*Real.sin t≤_
  unfold Phase.intercept;push_cast
  linarith only [cmp,W,EC,ES]

private theorem periodic (v : Slot→ℝ) (i j : Slot) :
    boundaryPoint (DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.Census.arc v i j)=boundaryPoint (v j-v i) := by
  by_cases h : j.val< i.val <;> simp [DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.Census.arc,Bridge.Receiver.BridgeLeaf.Window.wrap,h,boundaryPoint_period_one]

private theorem phase_raw (v : Slot→ℝ) (i j : Slot) :
    (dot (boundaryPoint (v i)) (boundaryPoint (v j)),cross (boundaryPoint (v i)) (boundaryPoint (v j)))=
      boundaryPoint (DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.Census.arc v i j) := by
  rw [periodic]
  ext <;> dsimp [dot,cross,boundaryPoint] <;>
    rw [show 2*Real.pi*(v j-v i)=2*Real.pi*v j-2*Real.pi*v i by ring] <;>
    simp only [Real.cos_sub,Real.sin_sub] <;> ring

variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {A : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {hb : (positiveOwners d).card=17}
variable {P : ShellPatch (positiveOwners d) Q A.labels.1} {hs : P.size=9} {Y : Worded A Q hb P hs}

def anchor (K : CanonicalAnnulus Y) (i : Slot) := DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient K.action.1 (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.RealRows.qPoint K i)

theorem anchor_phase (K : CanonicalAnnulus Y) (i j : Slot) :
    (dot (anchor K i) (anchor K j),cross (anchor K i) (anchor K j))=
      boundaryPoint (DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.Census.arc (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.originalTurn K) i j) := by
  let a := K.action
  let v := Bridge.Receiver.BridgeLeaf.Window.turn A hb
  rw [show DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.Census.arc (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.originalTurn K) i j=DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.Census.arc v (DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.Census.first a.1 a.2 i j) (DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.Census.last a.1 a.2 i j)
      from DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.Census.lift_arc _ _ _ _ _,←phase_raw]
  have id (k : Slot) : DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.RealRows.qPoint K k=boundaryPoint (v (DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.Census.endpoint a.1 a.2 k)) := rfl
  cases h : a.1
  · simp only [anchor,DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient,show K.action.1=false from h,h,ite_false,Bool.false_eq_true,
      DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.Census.first,DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.Census.last,id]
  · simp only [anchor,DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient,show K.action.1=true from h,h,ite_true,DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.Census.first,DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.Census.last,id]
    ext <;> dsimp [dot,cross,DiskCovering.N29.Lower.Residual.Receiver.mirror,Geometry.Circle.mirror] <;> ring

theorem original_support (K : CanonicalAnnulus Y) (id : Id) (same : K.w=DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.word id)
    (hc : covers n d r) (hu : r≤(Root.cap:ℝ)) (i j : Slot) (p : Phase) (ok : p.checked=true)
    (lo : p.lo≤lower id i j) (hi : upper id i j≤p.hi) :
    -(p.c:ℝ)*dot (anchor K i) (anchor K j)-(p.s:ℝ)*cross (anchor K i) (anchor K j)≤(p.intercept:ℝ) := by
  have range := original K id same hc hu i j
  have price := p.sound ok ((by exact_mod_cast lo : (p.lo:ℝ)≤_).trans range.1)
    (range.2.trans (by exact_mod_cast hi))
  have D := congrArg Prod.fst (anchor_phase K i j)
  have C := congrArg Prod.snd (anchor_phase K i j)
  change dot (anchor K i) (anchor K j)=Real.cos _ at D
  change cross (anchor K i) (anchor K j)=Real.sin _ at C
  rw [D,C];exact price

end
end DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows
