module

public import DiskCovering.N30.Lower.B15.Phases.Block000
public import DiskCovering.N30.Lower.B15.Phases.Block001
public import DiskCovering.N30.Lower.B15.HighDeep.Catalog
public import Mathlib.Order.Fin.Basic

@[expose] public section

namespace DiskCovering.N30.Lower.B15.Phases

/-- The same unwrapped sequence includes the final closing lift. A cap
on each successor gap implies the full-circle lower and upper arc bounds. -/
theorem ordered_window (t : Fin 16→ℝ)
    (hclose : t (Fin.last 15)-t 0=2*Real.pi)
    (hcap : ∀ i : Fin 15, t i.succ-t i.castSucc ≤ (cap : ℝ))
    (p : Pair) (hij : p.i<p.j) :
    Exact.Interval.Contains p.window (difference (fun i => t i.castSucc) p) := by
  let f (i : Fin 16) := t i-(i.val : ℝ)*(cap : ℝ)
  have hanti : Antitone f := Fin.antitone_iff_succ_le.mpr (fun i => by
    dsimp [f]
    push_cast
    linarith [hcap i])
  have hall (i j : Fin 16) (h : i≤j) :
      t j-t i ≤ ((j.val : ℝ)-(i.val : ℝ))*(cap : ℝ) := by
    have hu := hanti h
    dsimp [f] at hu
    linarith
  have hp := (Exact.Interval.ScalarTrigInterval.pi_contains).1
  have hupper := hall p.i.castSucc p.j.castSucc (by exact hij.le)
  have hleft := hall 0 p.i.castSucc (Fin.zero_le _)
  have hright := hall p.j.castSucc (Fin.last 15) (Fin.le_last _)
  change _ ≤ _ ∧ _ ≤ _
  simp only [Pair.window,difference,Fin.val_zero,Fin.val_castSucc,Fin.val_last] at *
  push_cast at *
  constructor <;> linarith

def OrderedExcludes (c : Certificate) : Prop :=
  ∀ (z : DiskCovering.N30.Lower.B15.Annulus.Site→Point) (t : Fin 16→ℝ),
    (∀ e ∈ c.rods, e.cost z ≤ (DiskCovering.N30.Lower.B15.Annulus.radiusCap : ℝ)^2) →
    (∀ i, z (toSite i) = (Real.cos (t i.castSucc),Real.sin (t i.castSucc))) →
    DiskCovering.N30.Lower.B15.Annulus.area (DiskCovering.N30.Lower.B15.Annulus.cutCycle c.word) z ≤
        (17*(DiskCovering.N30.Lower.B15.Annulus.tri : ℝ)-(c.tax : ℝ))*(DiskCovering.N30.Lower.B15.Annulus.radiusCap : ℝ)^2 →
    t (Fin.last 15)-t 0=2*Real.pi →
    (∀ i : Fin 15, t i.succ-t i.castSucc ≤ (cap : ℝ)) → False

theorem ordered_of_check (c : Certificate) (h : check c=true) : OrderedExcludes c := by
  intro z t hrs hu hc hw hg
  apply check_sound c h z (fun i => t i.castSucc) hrs hu hc
  intro p hp
  have hall := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).2).1
  have hgood := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp hall p hp)).1
  exact ordered_window t hw hg p (of_decide_eq_true hgood).1

theorem first_ring_exit : OrderedExcludes Block000.cert :=
  ordered_of_check _ Block000.accepted

theorem second_low_deep_exit : OrderedExcludes Block001.cert :=
  ordered_of_check _ Block001.accepted

theorem second_high_deep_exit (i : Fin 99) : DiskCovering.N30.Lower.B15.Annulus.Valid (DiskCovering.N30.Lower.B15.HighDeep.entry i).physical :=
  DiskCovering.N30.Lower.B15.HighDeep.entry_sound i

end DiskCovering.N30.Lower.B15.Phases
