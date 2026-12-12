module

public import DiskCovering.N25.Lower.Classification.Preparation
public import DiskCovering.Geometry.Radial.BoundaryPathSpan
public import DiskCovering.Geometry.Radial.RadialCycleNeighbors

@[expose] public section

/-! Shared switch-phase scale, cap ticks and elementary arc/chord turn bounds. -/

namespace DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.SwitchPaths
open Root (radius)
open Geometry.Basic (length length_nonneg length_sq vsub)

open DiskCovering.N25.Lower.Classification Geometry.UnitDiskVoronoi
noncomputable section

variable {ρ : ℝ} (C : Prepared25 ρ)

/-- The two true unit switches cannot subtend a phase between the two
symmetric cap endpoints. The caller may use either lift of their phases. -/
theorem angular_gap (k : Fin 4) (a b : Fin C.boundary.count) {g : ℝ}
    (periodic : Real.cos (2*Real.pi*g)=
      Real.cos (2*Real.pi*C.boundary.turns b.succ-2*Real.pi*C.boundary.turns a.succ))
    (near : length (vsub (C.boundary.switch a) (C.boundary.switch b))≤2*((k.val+1 : ℕ) : ℝ)*ρ) :
    g<(Classification.AngularCaps.cap k : ℝ) ∨ 1-(Classification.AngularCaps.cap k : ℝ)<g := by
  by_contra! h
  let A : ℝ := Classification.AngularCaps.cap k
  let θ := 2*Real.pi*A
  have cap₀ : 0<A := by dsimp only [A]; exact_mod_cast (Classification.AngularCaps.finite_facts k).1
  have cap₁ : A<1/2 := by
    have hq : ((Classification.AngularCaps.cap k : ℚ) : ℝ) < ((1/2 : ℚ) : ℝ) :=
      Rat.cast_lt.mpr (Classification.AngularCaps.finite_facts k).2.1
    simpa [A] using hq
  have pp : 0<2*Real.pi := by positivity
  have tlo : θ≤2*Real.pi*g := mul_le_mul_of_nonneg_left h.1 pp.le
  have tup : 2*Real.pi*g≤2*Real.pi-θ := by
    have hh := mul_le_mul_of_nonneg_left h.2 pp.le
    dsimp only [θ,A]
    linarith
  have sinCap := Classification.AngularCaps.radius_lt_sine_cap k
  let q : ℝ := (k.val+1 : ℕ)*ρ
  have q₀ : 0≤q := mul_nonneg (by positivity) C.cover.1
  have qr : q≤((k.val+1 : Nat) : ℝ)*radius :=
    mul_le_mul_of_nonneg_left C.radius_lt.le (by positivity)
  have bound : 2*q<2*1*Real.sin (θ/2) := by
    rw [show θ/2=Real.pi*A by dsimp only [θ]; ring]
    dsimp only [A]
    linarith
  have far := Geometry.Wheel.PolarChordDistance.sqDist_gt_of_radial_sum
    (R:=1) (S:=1) (eta:=2*Real.pi*g) (angleMin:=θ) (H:=1) (r:=q)
    (p:=C.boundary.switch a) (q:=C.boundary.switch b)
    (by simp [Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.switch,boundaryPoint,Geometry.Wheel.PolarChordDistance.polarPoint])
    (by simp [Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.switch,boundaryPoint,Geometry.Wheel.PolarChordDistance.polarPoint])
    periodic q₀ (by norm_num) (by norm_num) (le_of_lt (mul_pos pp cap₀))
    (by dsimp only [θ]; nlinarith only [mul_lt_mul_of_pos_left cap₁ pp]) ⟨tlo,tup⟩ bound
  have hp : length (vsub (C.boundary.switch a) (C.boundary.switch b))≤2*q := by
    simpa only [q,mul_assoc] using near
  have sq := mul_self_le_mul_self (length_nonneg _) hp
  have id : length (vsub (C.boundary.switch a) (C.boundary.switch b))^2 =
      sqDist (C.boundary.switch a) (C.boundary.switch b) := length_sq _
  nlinarith only [sq,id,far]

def turn (a b : Fin C.boundary.count) : ℝ :=
  let x := C.boundary.turns b.succ-C.boundary.turns a.succ
  if a.val≤b.val then x else x+1

theorem turn_cos (a b : Fin C.boundary.count) :
    Real.cos (2*Real.pi*turn C a b)=
      Real.cos (2*Real.pi*C.boundary.turns b.succ-2*Real.pi*C.boundary.turns a.succ) := by
  dsimp only [turn]
  split_ifs
  · congr 1
    ring
  · rw [show 2*Real.pi*(C.boundary.turns b.succ-C.boundary.turns a.succ+1)=
      (2*Real.pi*C.boundary.turns b.succ-2*Real.pi*C.boundary.turns a.succ)+2*Real.pi by ring,
      Real.cos_add_two_pi]

def ShortTurn (k : Fin 4) (a b : Fin C.boundary.count) : Prop :=
  turn C a b < (Classification.AngularCaps.cap k : ℝ) ∨ 1-(Classification.AngularCaps.cap k : ℝ)<turn C a b

end
end DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.SwitchPaths

namespace DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.WindowReplay

open DiskCovering.N25.Lower.Classification DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.SwitchPaths
noncomputable section

variable {ρ : ℝ} (C : Prepared25 ρ)

def width {n : Nat} (a b : Fin n) : Nat := if a.val≤b.val then b.val-a.val else n-(a.val-b.val)
def scale : Int := 10000000
def ticks (k : Fin 4) : Int := ![768676,1587442,2546858,4058615] k

theorem ticks_eq (k : Fin 4) : (ticks k : ℝ)=(scale : ℝ)*(Classification.AngularCaps.cap k : ℝ) := by
  fin_cases k <;> norm_num [ticks,scale,Classification.AngularCaps.cap]

/-- Responsibility arcs close at the one original seam of the circle. -/
theorem turn_le (a b : Fin C.boundary.count) :
    turn C a b≤(width a b : ℝ)*(Classification.AngularCaps.cap 0 : ℝ) := by
  let A : ℝ := Classification.AngularCaps.cap 0
  have hgap (i : Fin C.boundary.count) :
      C.boundary.turns i.succ-C.boundary.turns i.castSucc≤A := by
    simpa only [A,Classification.AngularCaps.candidate_cap_binding] using (C.gap_lt_cap i).le
  by_cases hab : a.val≤b.val
  · have fac := Geometry.Radial.BoundaryPathSpan.sequence_difference_bound C.boundary.turns A hgap
      a.succ b.succ (by simpa only [Fin.val_succ] using Nat.succ_le_succ hab)
    have he : b.succ.val-a.succ.val=b.val-a.val := by simp
    simpa only [turn,width,ite_eq_left hab,he] using fac
  · have comp := Geometry.Radial.BoundaryPathSpan.BoundaryCycle.phase_complement C.boundary hgap
      b.succ a.succ (by have h := Nat.le_of_lt (Nat.lt_of_not_ge hab); simpa using h)
    have he : a.succ.val-b.succ.val=a.val-b.val := by simp
    simp only [Geometry.Radial.BoundaryPathSpan.BoundaryCycle.phase,he] at comp
    simp only [turn,width,ite_eq_right hab]
    apply (mul_le_mul_iff_of_pos_left (by positivity : 0<2*Real.pi)).mp
    dsimp only [A] at comp
    nlinarith only [comp]

theorem turn_nonneg (a b : Fin C.boundary.count) : 0≤turn C a b := by
  have hp : C.boundary.turns (Fin.last C.boundary.count)=C.boundary.turns 0+1 := C.boundary.period
  dsimp only [turn]
  split_ifs with h
  · apply sub_nonneg.mpr
    apply C.boundary.turns_strict.monotone
    exact Fin.le_def.mpr (by simp only [Fin.val_succ]; omega)
  · have l := C.boundary.turns_strict.monotone
      (show (0 : Fin (C.boundary.count+1))≤b.succ from Fin.zero_le _)
    have r := C.boundary.turns_strict.monotone
      (show a.succ≤Fin.last C.boundary.count by
        apply Fin.le_def.mpr
        simp only [Fin.val_succ,Fin.val_last]
        have := a.isLt
        omega)
    linarith

end
end DiskCovering.N25.Lower.B15.K9.Exterior.NineExterior.WindowReplay
