module

public import DiskCovering.N29.Lower.Residual.Nine.EarAreaPrice
public import DiskCovering.N29.Lower.NativeKernel
meta import DiskCovering.N29.Lower.NativeKernel

@[expose] public section

namespace DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.Tight
open Bridge.Receiver.BridgeLeaf (Slot)
open DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.Irregular DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows Classification.Receiver.BridgeLeaf.Twelve.Irregular.AreaRows DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price
open scoped Classical

def million : ℕ := 10^6
def precision : ℕ := 10^12
def nearest (x : ℚ) : ℤ := ⌊million*x+1/2⌋
def down (x : ℚ) : ℚ := (⌊precision*x⌋:ℚ)/precision
def up (x : ℚ) : ℚ := -down (-x)

def angle (l h : ℚ) : Phase :=
  let t:=(l+h)/2;let w:=(h-l)/2
  let C:=Exact.Interval.RationalTrig.cosTurnBounds t;let S:=Exact.Interval.RationalTrig.sinTurnBounds t
  let c:=nearest (Exact.Interval.RationalTrig.cosTurnCenter t);let s:=nearest (Exact.Interval.RationalTrig.sinTurnCenter t)
  let dx:=fun (v : ℤ) (b : ℚ×ℚ) => up (max |(v:ℚ)/million-b.1| |(v:ℚ)/million-b.2|)
  ⟨l,h,c,s,dx c C,dx s S,down (Exact.Interval.RationalTrig.cosTurnBounds w).1⟩

def angleNative (l h : ℚ) : Phase :=
  let (c, s, cosErr, sinErr, cosWidth) :=
    Lower.NativeKernel.TrigExt.tightAngleData l.num l.den h.num h.den
  ⟨l, h, c, s, (cosErr : ℚ) / precision, (sinErr : ℚ) / precision, (cosWidth : ℚ) / precision⟩

private theorem floor_rat_div_eq_ediv (a b : ℤ) (hb : 0 < b) :
    ⌊(a : ℚ) / (b : ℚ)⌋ = Int.ediv a b := by
  rw [Int.floor_eq_iff]
  have hbq : (0 : ℚ) < (b : ℚ) := by exact_mod_cast hb
  have hdiv : b * Int.ediv a b + Int.emod a b = a := Int.mul_ediv_add_emod a b
  have hlo : 0 ≤ Int.emod a b := Int.emod_nonneg a (ne_of_gt hb)
  have hhi : Int.emod a b < b := Int.emod_lt_of_pos a hb
  have h1 : Int.ediv a b * b ≤ a := by nlinarith
  have h2 : a < (Int.ediv a b + 1) * b := by nlinarith
  constructor
  · rw [le_div_iff₀ hbq]; exact_mod_cast h1
  · rw [div_lt_iff₀ hbq]; exact_mod_cast h2

private theorem reduced_div_eq (num : ℤ) (den : ℕ) (hd : 0 < den) :
    let g := Nat.gcd num.natAbs den
    let n' : ℤ := if g ≤ 1 then num else num / (g : ℤ)
    let d' : ℕ := if g ≤ 1 then den else den / g
    0 < d' ∧ (n' : ℚ) / (d' : ℚ) = (num : ℚ) / (den : ℚ) := by
  set g := Nat.gcd num.natAbs den
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right _ hd
  have hg_dvdD : g ∣ den := Nat.gcd_dvd_right _ _
  have hg_dvdN : (g : ℤ) ∣ num := Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_left _ _)
  dsimp only
  split_ifs
  · exact ⟨hd, rfl⟩
  · have hpos : 0 < den / g := Nat.div_pos (Nat.le_of_dvd hd hg_dvdD) hg_pos
    refine ⟨hpos, ?_⟩
    have hDmul : den / g * g = den := Nat.div_mul_cancel hg_dvdD
    have hNmul : num / (g : ℤ) * (g : ℤ) = num := Int.ediv_mul_cancel hg_dvdN
    have hg0 : (g : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hg_pos
    have hDcast : ((den / g : ℕ) : ℚ) * (g : ℚ) = (den : ℚ) := by exact_mod_cast hDmul
    have hNcast : ((num / (g : ℤ) : ℤ) : ℚ) * (g : ℚ) = (num : ℚ) := by exact_mod_cast hNmul
    rw [← hNcast, ← hDcast, mul_div_mul_right _ _ hg0]

private theorem nearestMillion_eq (s d : ℤ) (hd : 0 < d) :
    Lower.NativeKernel.TrigExt.nearestMillion s d = nearest ((s : ℚ) / (d : ℚ)) := by
  unfold Lower.NativeKernel.TrigExt.nearestMillion nearest million
    Lower.NativeKernel.TrigExt.millionInt
  have hd0 : (d : ℚ) ≠ 0 := by exact_mod_cast ne_of_gt hd
  have h2d : 0 < 2 * d := by omega
  rw [← floor_rat_div_eq_ediv (2 * 1000000 * s + d) (2 * d) h2d]
  congr 1; push_cast; field_simp; ring

private theorem dxPrec12_eq (v sE dE denE : ℤ) (hden : 0 < denE) :
    ((Lower.NativeKernel.TrigExt.dxPrec12 v sE dE denE : ℤ) : ℚ) / precision =
      up (max |(v : ℚ) / million - ((sE : ℚ) - (dE : ℚ)) / (denE : ℚ)|
              |(v : ℚ) / million - ((sE : ℚ) + (dE : ℚ)) / (denE : ℚ)|) := by
  unfold Lower.NativeKernel.TrigExt.dxPrec12 up down precision million
    Lower.NativeKernel.TrigExt.millionInt
  set a1 : ℤ := v * denE - 1000000 * (sE - dE)
  set a2 : ℤ := v * denE - 1000000 * (sE + dE)
  set m : ℤ := max (Int.ofNat a1.natAbs) (Int.ofNat a2.natAbs)
  have hden0 : (denE : ℚ) ≠ 0 := by exact_mod_cast ne_of_gt hden
  have hden_pos : (0 : ℚ) < (denE : ℚ) := by exact_mod_cast hden
  have ha1 : |(v : ℚ) / (10^6 : ℕ) - ((sE : ℚ) - (dE : ℚ)) / (denE : ℚ)| =
      ((Int.ofNat a1.natAbs : ℤ) : ℚ) / (1000000 * (denE : ℚ)) := by
    have hdiff : (v : ℚ) / (10^6 : ℕ) - ((sE : ℚ) - (dE : ℚ)) / (denE : ℚ) =
        (a1 : ℚ) / (1000000 * (denE : ℚ)) := by
      dsimp only [a1]; push_cast; field_simp
    rw [hdiff, abs_div, abs_of_pos (by positivity : (0 : ℚ) < 1000000 * (denE : ℚ))]
    congr 1
    rw [← Int.cast_abs, Int.abs_eq_natAbs]; rfl
  have ha2 : |(v : ℚ) / (10^6 : ℕ) - ((sE : ℚ) + (dE : ℚ)) / (denE : ℚ)| =
      ((Int.ofNat a2.natAbs : ℤ) : ℚ) / (1000000 * (denE : ℚ)) := by
    have hdiff : (v : ℚ) / (10^6 : ℕ) - ((sE : ℚ) + (dE : ℚ)) / (denE : ℚ) =
        (a2 : ℚ) / (1000000 * (denE : ℚ)) := by
      dsimp only [a2]; push_cast; field_simp
    rw [hdiff, abs_div, abs_of_pos (by positivity : (0 : ℚ) < 1000000 * (denE : ℚ))]
    congr 1
    rw [← Int.cast_abs, Int.abs_eq_natAbs]; rfl
  have hm : max |(v : ℚ) / (10^6 : ℕ) - ((sE : ℚ) - (dE : ℚ)) / (denE : ℚ)|
                |(v : ℚ) / (10^6 : ℕ) - ((sE : ℚ) + (dE : ℚ)) / (denE : ℚ)| =
      (m : ℚ) / (1000000 * (denE : ℚ)) := by
    rw [ha1, ha2]
    have hd : (0 : ℚ) < 1000000 * (denE : ℚ) := by positivity
    dsimp only [m]
    by_cases hle : Int.ofNat a1.natAbs ≤ Int.ofNat a2.natAbs
    · have hq : ((Int.ofNat a1.natAbs : ℤ) : ℚ) ≤ ((Int.ofNat a2.natAbs : ℤ) : ℚ) := by exact_mod_cast hle
      rw [max_eq_right hle, max_eq_right (div_le_div_of_nonneg_right hq hd.le)]
    · have hle' : Int.ofNat a2.natAbs ≤ Int.ofNat a1.natAbs := le_of_not_ge hle
      have hq : ((Int.ofNat a2.natAbs : ℤ) : ℚ) ≤ ((Int.ofNat a1.natAbs : ℤ) : ℚ) := by exact_mod_cast hle'
      rw [max_eq_left hle', max_eq_left (div_le_div_of_nonneg_right hq hd.le)]
  rw [hm]
  have harg : ((10^12 : ℕ) : ℚ) * -((m : ℚ) / (1000000 * (denE : ℚ))) =
      ((0 - 1000000 * m : ℤ) : ℚ) / (denE : ℚ) := by
    push_cast; field_simp; ring
  rw [harg, floor_rat_div_eq_ediv (0 - 1000000 * m) denE hden]
  push_cast; ring

@[csimp] theorem angle_eq_native : @angle = @angleNative := by
  funext l h
  unfold angle angleNative Lower.NativeKernel.TrigExt.tightAngleData
  set tNum : ℤ := l.num * (h.den : ℤ) + h.num * (l.den : ℤ)
  set wNum : ℤ := h.num * (l.den : ℤ) - l.num * (h.den : ℤ)
  set twDen : ℕ := 2 * l.den * h.den
  have htw_pos : 0 < twDen := Nat.mul_pos (Nat.mul_pos (by decide) l.den_pos) h.den_pos
  have ht_red := reduced_div_eq tNum twDen htw_pos
  have hw_red := reduced_div_eq wNum twDen htw_pos
  set gt := Nat.gcd tNum.natAbs twDen
  set tN : ℤ := if gt ≤ 1 then tNum else tNum / (gt : ℤ)
  set tD : ℕ := if gt ≤ 1 then twDen else twDen / gt
  set gw := Nat.gcd wNum.natAbs twDen
  set wN : ℤ := if gw ≤ 1 then wNum else wNum / (gw : ℤ)
  set wD : ℕ := if gw ≤ 1 then twDen else twDen / gw
  have htD_pos : 0 < tD := ht_red.1
  have hwD_pos : 0 < wD := hw_red.1
  have ht_eq : (tN : ℚ) / (tD : ℚ) = (l + h) / 2 := by
    rw [ht_red.2]
    conv_rhs => rw [← Rat.num_div_den l, ← Rat.num_div_den h]
    have hl : (l.den : ℚ) ≠ 0 := by exact_mod_cast l.den_nz
    have hh : (h.den : ℚ) ≠ 0 := by exact_mod_cast h.den_nz
    dsimp only [tNum, twDen]; push_cast; field_simp
  have hw_eq : (wN : ℚ) / (wD : ℚ) = (h - l) / 2 := by
    rw [hw_red.2]
    conv_rhs => rw [← Rat.num_div_den l, ← Rat.num_div_den h]
    have hl : (l.den : ℚ) ≠ 0 := by exact_mod_cast l.den_nz
    have hh : (h.den : ℚ) ≠ 0 := by exact_mod_cast h.den_nz
    dsimp only [wNum, twDen]; push_cast; field_simp
  have hct := turnTaylorFrac_spec false tN tD htD_pos
  have hst := turnTaylorFrac_spec true tN tD htD_pos
  have hwt := turnTaylorFrac_spec false wN wD hwD_pos
  set cs := (Lower.NativeKernel.TrigExt.turnTaylorFrac false tN tD).1
  set cd := (Lower.NativeKernel.TrigExt.turnTaylorFrac false tN tD).2
  set ss := (Lower.NativeKernel.TrigExt.turnTaylorFrac true tN tD).1
  set sd := (Lower.NativeKernel.TrigExt.turnTaylorFrac true tN tD).2
  set ws := (Lower.NativeKernel.TrigExt.turnTaylorFrac false wN wD).1
  set wd := (Lower.NativeKernel.TrigExt.turnTaylorFrac false wN wD).2
  have hcd_pos : 0 < cd := hct.1
  have hsd_pos : 0 < sd := hst.1
  have hwd_pos : 0 < wd := hwt.1
  have hcs_val : (cs : ℚ) / (cd : ℚ) = Exact.Interval.RationalTrig.cosTurnCenter ((l + h) / 2) := by
    simpa [ht_eq] using hct.2
  have hss_val : (ss : ℚ) / (sd : ℚ) = Exact.Interval.RationalTrig.sinTurnCenter ((l + h) / 2) := by
    simpa [ht_eq] using hst.2
  have hws_val : (ws : ℚ) / (wd : ℚ) = Exact.Interval.RationalTrig.cosTurnCenter ((h - l) / 2) := by
    simpa [hw_eq] using hwt.2
  set teNum : ℤ := 10 * tN + (tD : ℤ)
  set teDen : ℤ := Lower.NativeKernel.Trig.radianErrDen * (tD : ℤ)
  have hteDen_pos : 0 < teDen := by
    have : (0 : ℤ) < (tD : ℤ) := by exact_mod_cast htD_pos
    have : (0 : ℤ) < Lower.NativeKernel.Trig.radianErrDen := by decide
    positivity
  have hterr : (teNum : ℚ) / (teDen : ℚ) = Exact.Interval.RationalTrig.turnError ((l + h) / 2) := by
    rw [← ht_eq]
    dsimp only [teNum, teDen, Lower.NativeKernel.Trig.radianErrDen, Exact.Interval.RationalTrig.turnError]
    have : (tD : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt htD_pos
    push_cast; field_simp; ring
  set weNum : ℤ := 10 * wN + (wD : ℤ)
  set weDen : ℤ := Lower.NativeKernel.Trig.radianErrDen * (wD : ℤ)
  have hweDen_pos : 0 < weDen := by
    have : (0 : ℤ) < (wD : ℤ) := by exact_mod_cast hwD_pos
    have : (0 : ℤ) < Lower.NativeKernel.Trig.radianErrDen := by decide
    positivity
  have hwerr : (weNum : ℚ) / (weDen : ℚ) = Exact.Interval.RationalTrig.turnError ((h - l) / 2) := by
    rw [← hw_eq]
    dsimp only [weNum, weDen, Lower.NativeKernel.Trig.radianErrDen, Exact.Interval.RationalTrig.turnError]
    have : (wD : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hwD_pos
    push_cast; field_simp; ring
  have hc_eq : Lower.NativeKernel.TrigExt.nearestMillion cs cd =
      nearest (Exact.Interval.RationalTrig.cosTurnCenter ((l + h) / 2)) := by
    rw [nearestMillion_eq cs cd hcd_pos, hcs_val]
  have hs_eq : Lower.NativeKernel.TrigExt.nearestMillion ss sd =
      nearest (Exact.Interval.RationalTrig.sinTurnCenter ((l + h) / 2)) := by
    rw [nearestMillion_eq ss sd hsd_pos, hss_val]
  have hcb1 : (((cs * teDen : ℤ) : ℚ) - ((cd * teNum : ℤ) : ℚ)) / ((cd * teDen : ℤ) : ℚ) =
      (Exact.Interval.RationalTrig.cosTurnBounds ((l + h) / 2)).1 := by
    unfold Exact.Interval.RationalTrig.cosTurnBounds
    rw [← hcs_val, ← hterr]
    have h1 : (cd : ℚ) ≠ 0 := by exact_mod_cast ne_of_gt hcd_pos
    have h2 : (teDen : ℚ) ≠ 0 := by exact_mod_cast ne_of_gt hteDen_pos
    push_cast; field_simp
  have hcb2 : (((cs * teDen : ℤ) : ℚ) + ((cd * teNum : ℤ) : ℚ)) / ((cd * teDen : ℤ) : ℚ) =
      (Exact.Interval.RationalTrig.cosTurnBounds ((l + h) / 2)).2 := by
    unfold Exact.Interval.RationalTrig.cosTurnBounds
    rw [← hcs_val, ← hterr]
    have h1 : (cd : ℚ) ≠ 0 := by exact_mod_cast ne_of_gt hcd_pos
    have h2 : (teDen : ℚ) ≠ 0 := by exact_mod_cast ne_of_gt hteDen_pos
    push_cast; field_simp
  have hsb1 : (((ss * teDen : ℤ) : ℚ) - ((sd * teNum : ℤ) : ℚ)) / ((sd * teDen : ℤ) : ℚ) =
      (Exact.Interval.RationalTrig.sinTurnBounds ((l + h) / 2)).1 := by
    unfold Exact.Interval.RationalTrig.sinTurnBounds
    rw [← hss_val, ← hterr]
    have h1 : (sd : ℚ) ≠ 0 := by exact_mod_cast ne_of_gt hsd_pos
    have h2 : (teDen : ℚ) ≠ 0 := by exact_mod_cast ne_of_gt hteDen_pos
    push_cast; field_simp
  have hsb2 : (((ss * teDen : ℤ) : ℚ) + ((sd * teNum : ℤ) : ℚ)) / ((sd * teDen : ℤ) : ℚ) =
      (Exact.Interval.RationalTrig.sinTurnBounds ((l + h) / 2)).2 := by
    unfold Exact.Interval.RationalTrig.sinTurnBounds
    rw [← hss_val, ← hterr]
    have h1 : (sd : ℚ) ≠ 0 := by exact_mod_cast ne_of_gt hsd_pos
    have h2 : (teDen : ℚ) ≠ 0 := by exact_mod_cast ne_of_gt hteDen_pos
    push_cast; field_simp
  have hwb1 : ((ws * weDen - wd * weNum : ℤ) : ℚ) / ((wd * weDen : ℤ) : ℚ) =
      (Exact.Interval.RationalTrig.cosTurnBounds ((h - l) / 2)).1 := by
    unfold Exact.Interval.RationalTrig.cosTurnBounds
    rw [← hws_val, ← hwerr]
    have h1 : (wd : ℚ) ≠ 0 := by exact_mod_cast ne_of_gt hwd_pos
    have h2 : (weDen : ℚ) ≠ 0 := by exact_mod_cast ne_of_gt hweDen_pos
    push_cast; field_simp
  have hce : ((Lower.NativeKernel.TrigExt.dxPrec12
      (Lower.NativeKernel.TrigExt.nearestMillion cs cd) (cs * teDen) (cd * teNum) (cd * teDen) : ℤ) : ℚ) / precision =
      up (max |(nearest (Exact.Interval.RationalTrig.cosTurnCenter ((l + h) / 2)) : ℚ) / million - (Exact.Interval.RationalTrig.cosTurnBounds ((l + h) / 2)).1|
              |(nearest (Exact.Interval.RationalTrig.cosTurnCenter ((l + h) / 2)) : ℚ) / million - (Exact.Interval.RationalTrig.cosTurnBounds ((l + h) / 2)).2|) := by
    rw [dxPrec12_eq _ _ _ _ (mul_pos hcd_pos hteDen_pos), hc_eq, hcb1, hcb2]
  have hse : ((Lower.NativeKernel.TrigExt.dxPrec12
      (Lower.NativeKernel.TrigExt.nearestMillion ss sd) (ss * teDen) (sd * teNum) (sd * teDen) : ℤ) : ℚ) / precision =
      up (max |(nearest (Exact.Interval.RationalTrig.sinTurnCenter ((l + h) / 2)) : ℚ) / million - (Exact.Interval.RationalTrig.sinTurnBounds ((l + h) / 2)).1|
              |(nearest (Exact.Interval.RationalTrig.sinTurnCenter ((l + h) / 2)) : ℚ) / million - (Exact.Interval.RationalTrig.sinTurnBounds ((l + h) / 2)).2|) := by
    rw [dxPrec12_eq _ _ _ _ (mul_pos hsd_pos hteDen_pos), hs_eq, hsb1, hsb2]
  have hcw : ((Int.ediv (Lower.NativeKernel.TrigExt.precInt * (ws * weDen - wd * weNum)) (wd * weDen) : ℤ) : ℚ) / precision =
      down (Exact.Interval.RationalTrig.cosTurnBounds ((h - l) / 2)).1 := by
    unfold down precision Lower.NativeKernel.TrigExt.precInt
    rw [← hwb1, ← floor_rat_div_eq_ediv _ _ (mul_pos hwd_pos hweDen_pos)]
    congr 2; push_cast; rw [mul_div_assoc]
  dsimp only
  congr 1 <;> first | exact hc_eq.symm | exact hs_eq.symm | exact hce.symm | exact hse.symm | exact hcw.symm

def phases (w : Slot→ℕ) : Vector Phase 136 :=
  let matrix:=DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Screen.closed w
  let cell:=fun i j : Slot=>(Exact.Root.IntegerDifferenceClosure.matrixGet (2*DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Screen.den) matrix i j:ℚ)/DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Screen.den
  Vector.ofFn fun k=>
    let a:=pair k;let n:=Bridge.Receiver.BridgeLeaf.Window.wrap a.1 a.2
    angle (-cell a.2 a.1+n) (cell a.1 a.2+n)

theorem source_window (w : Slot→ℕ) (k : Fin 136) : (phases w).get k=angle (lo w (pair k).1 (pair k).2) (hi w (pair k).1 (pair k).2) := by
  simp [phases,lo,hi,neg_div,Exact.Certificate.FiniteTable.vector_get_ofFn]

end DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.Tight
