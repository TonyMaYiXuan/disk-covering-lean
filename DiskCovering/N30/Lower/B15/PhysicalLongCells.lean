module

public import DiskCovering.N30.Lower.Classification.PinRodWindow
meta import DiskCovering.N30.Lower.Classification.PinRodWindow

@[expose] public section

namespace DiskCovering.N30.Lower.B15.PhysicalLongCells
open Root (radius)
open Geometry.Radial (RadialStrictVoronoiCover)

open Classification.OwnerWindows Classification.OwnerRealizations Classification.PinRodWindow Geometry.Basic.UnitDiskVoronoi Geometry.UnitDiskVoronoi
noncomputable section

variable {n : Nat} (D : RadialStrictVoronoiCover n radius)

abbrev steps (i j : Fin 15) := Classification.PinRodWindow.steps i j
abbrev delta (i j : Fin 15) := Classification.PinRodWindow.delta D i j
abbrev Joins (hb : D.B=15) (l : LengthBand) (i j : Fin 15) := Classification.PinRodWindow.Joins D hb l i j

def minimum (l : LengthBand) : Nat := match l with | .four => 3 | .six => 4 | .eight => 6

private theorem count_gates : ∀ (l : LengthBand) (i j : Fin 15),
    minimum l≤steps i j →
      (i≠j ∧ ((steps j i : Nat) : ℚ)*maxTurn<1-l.cap) := by native_decide

theorem actual_window_upper (hb : D.B=15) (i j : Fin 15) :
    delta D i j ≤ (steps i j : ℝ)*(maxTurn : ℝ) := Classification.PinRodWindow.actual_window_upper D hb i j

theorem swap_delta {i j : Fin 15} (h : i≠j) : delta D i j+delta D j i=1 :=
  Classification.PinRodWindow.swap_delta D h

/-- Four rods cannot span three or more responsibilities on a short cell.
The corresponding sharp counting thresholds for six and eight rods are four and six. -/
theorem no_short_tail (hb : D.B=15) (l : LengthBand) (i j : Fin 15)
    (hm : minimum l≤steps i j) (hs : delta D i j≤1/2) (p : Joins D hb l i j) : False := by
  obtain ⟨hne,ht⟩ := count_gates l i j hm
  have hrev : (steps j i : ℝ)*(maxTurn : ℝ)<1-(l.cap : ℝ) := by exact_mod_cast ht
  have hmin := (actual_window_upper D hb j i).trans_lt hrev
  have hsum := swap_delta D hne
  have hh : (l.cap : ℝ)<1/2 := by
    have lifted : (l.cap : ℝ) < ((1/2 : ℚ) : ℝ) := Rat.cast_lt.mpr (short_gates l).2
    simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using lifted
  have hpos : 0<(l.cap : ℝ) := by exact_mod_cast (short_gates l).1
  have hsmall := cap D hb l i j p (by linarith) (by linarith)
  linarith

/-- For unrestricted paths the two possible orientations must be kept.
The conclusion refers only to the cyclic indices; no angle is supplied. -/
theorem actual_path_locality (hb : D.B=15) (l : LengthBand) (i j : Fin 15)
    (p : Joins D hb l i j) : steps i j<minimum l ∨ steps j i<minimum l := by
  by_contra! hn
  obtain ⟨hne,hr⟩:=count_gates l i j hn.1
  have hf : (steps i j : ℝ)*(maxTurn : ℝ)<1-(l.cap : ℝ) := by
    exact_mod_cast (count_gates l j i hn.2).2
  have hh : (steps j i : ℝ)*(maxTurn : ℝ)<1-(l.cap : ℝ) := by exact_mod_cast hr
  have huv := (actual_window_upper D hb i j).trans_lt hf
  have hvu := (actual_window_upper D hb j i).trans_lt hh
  have hsum := swap_delta D hne
  have hp : 0<(l.cap : ℝ) := by exact_mod_cast (short_gates l).1
  have bound := cap D hb l i j p (by linarith) huv
  linarith

theorem residual (hb : D.B=15) (l : LengthBand) (i j : Fin 15) (s : Nat) (hs : 0<s)
    (hc : steps i j=s+2) (hshort : delta D i j≤1/2) (p : Joins D hb l i j) :
    (l=.six ∧ s=1) ∨ (l=.eight ∧ 1≤s ∧ s≤3) := by
  have hn : ¬minimum l≤steps i j := fun h => no_short_tail D hb l i j h hshort p
  cases l <;> simp only [minimum] at hn <;> simp <;> omega

end
end DiskCovering.N30.Lower.B15.PhysicalLongCells
