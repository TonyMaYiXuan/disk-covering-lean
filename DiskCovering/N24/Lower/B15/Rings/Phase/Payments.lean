module

public import DiskCovering.N24.Lower.B16.PhasePayments
public import DiskCovering.N24.Lower.B15.Rings.Phase.Range

@[expose] public section

namespace DiskCovering.N24.Lower.B15.Rings.Phase.PhasePayments
open DiskCovering.N24.Lower.B15.Rings.Phase.PhaseNetwork DiskCovering.N24.Lower.B15.Rings.Phase.PhaseAffine DiskCovering.N24.Lower.B15.Rings.Phase.PhaseCurvature DiskCovering.N24.Lower.B15.Rings.Phase.PhaseTaylor DiskCovering.N24.Lower.B15.Rings.Phase.PhaseDomain
open scoped BigOperators
noncomputable section

structure Plane where
  term : Term
  slope : ℚ
  lo : ℚ
  hi : ℚ

def T (t : Term) (x : Axis → ℝ) := ∑ i,(t.form i:ℝ)*x i
def fee (p : Plane) (a : Axis → ℝ) :=
  let z:=T p.term a
  max ((p.term.weight:ℝ)*((p.lo:ℝ)-z)^2-(p.slope:ℝ)*p.lo)
      ((p.term.weight:ℝ)*((p.hi:ℝ)-z)^2-(p.slope:ℝ)*p.hi)
def charge (p : Plane) (a y : Axis → ℝ) := (p.slope:ℝ)*T p.term y+fee p a

private theorem T_sub (t : Term) (a y : Axis → ℝ) :
    T t (fun i=>y i-a i)=T t y-T t a := by simp [T,mul_sub,Finset.sum_sub_distrib]

theorem paid (ps : List Plane) (a y : Axis → ℝ)
    (hb : ∀ p∈ps,0≤p.term.weight)
    (hy : ∀ p∈ps,T p.term y∈Set.Icc (p.lo:ℝ) p.hi) :
    value (ps.map Plane.term) (fun i=>y i-a i)≤(ps.map (fun p=>charge p a y)).sum := by
  induction ps with
  | nil => simp [value]
  | cons p ps ih =>
    have box := hy p (List.mem_cons_self ..)
    have weight : 0 ≤ (p.term.weight : ℝ) := by exact_mod_cast hb p (List.mem_cons_self ..)
    have h := B16.PhasePayments.pay_square (a := T p.term a) (k := (p.slope : ℝ)) weight box.1 box.2
    have rest := ih (fun q h => hb q (List.mem_cons_of_mem _ h)) (fun q h => hy q (List.mem_cons_of_mem _ h))
    change (p.term.weight:ℝ)*T p.term (fun i=>y i-a i)^2+
      value (ps.map Plane.term) (fun i=>y i-a i)≤charge p a y+(ps.map (fun q=>charge q a y)).sum
    rw [T_sub]
    exact add_le_add h rest

/-- A support for a physical common-phase vector, including both indefinite
directions and all fifteen coordinate errors. -/
theorem lower (n : Net) (m : Modes) (ok : DiskCovering.N24.Lower.B15.Rings.Phase.PhaseCurvature.check n m=true)
    (a y : Axis → ℝ) (ha : InRange a) (hy : InRange y) (ps : List Plane)
    (same : ps.map Plane.term=penalties m) (hb : ∀ p∈ps,0≤p.term.weight)
    (hp : ∀ p∈ps,T p.term y∈Set.Icc (p.lo:ℝ) p.hi) :
    E n a+DiskCovering.N24.Lower.B15.Rings.Phase.PhaseTaylor.linear n a y-(ps.map (fun p=>charge p a y)).sum/2≤E n y := by
  have l := DiskCovering.N24.Lower.B15.Rings.Phase.PhaseTaylor.lower n m ok a y ha hy
  have r := paid ps a y hb hp
  rw [same] at r
  linarith

end
end DiskCovering.N24.Lower.B15.Rings.Phase.PhasePayments
