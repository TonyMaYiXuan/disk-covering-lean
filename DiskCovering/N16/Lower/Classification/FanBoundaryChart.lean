module

public import DiskCovering.N16.Lower.Classification.CyclicAngleReindex
public import DiskCovering.N16.Lower.Classification.FanAngleLift

@[expose] public section

/-! The forward chart keeps the physical phase and extends the actual boundary
lift by whole turns. Its (k)-th gap is the responsibility arc of owner (k)
in the rotated ordering. -/

namespace DiskCovering.N16.Lower.Classification

open DiskCovering.N16.Root

open DiskCovering.N16.Lower.Classification.Model

noncomputable section

def fanChartOwner {ρ : ℝ} (s : TwoCoreInput ρ) (rotation : Fin s.B) (k : ℕ) : Fin s.B :=
  ⟨(rotation.val + k) % s.B, Nat.mod_lt _ (Nat.zero_lt_of_lt rotation.isLt)⟩

def fanChartTurn (ρ : ℝ) (s : TwoCoreInput ρ) (rotation : Fin s.B) (k : ℕ) : ℝ :=
  twoCoreBoundaryTurn ρ s (fanChartOwner s rotation k).val +
    (((rotation.val + k) / s.B : ℕ) : ℝ)

theorem fanChart_period (ρ : ℝ) (s : TwoCoreInput ρ) (rotation : Fin s.B) (k : ℕ) :
    fanChartTurn ρ s rotation (k + s.B) = fanChartTurn ρ s rotation k + 1 := by
  let a := twoCoreBoundaryTurn ρ s
  change a ((rotation.val+(k+s.B))%s.B) + (((rotation.val+(k+s.B))/s.B : ℕ) : ℝ) =
    a ((rotation.val+k)%s.B) + (((rotation.val+k)/s.B : ℕ) : ℝ) + 1
  rw [← Nat.add_assoc, Nat.add_mod_right, Nat.add_div_right _ (Nat.zero_lt_of_lt rotation.isLt)]
  push_cast
  ring

theorem fanChart_gap (ρ : ℝ) (s : TwoCoreInput ρ) (rotation : Fin s.B) (k : ℕ) :
    fanChartTurn ρ s rotation (k+1) - fanChartTurn ρ s rotation k =
      twoCoreArc ρ s (fanChartOwner s rotation k) := by
  let n := rotation.val+k
  let a := twoCoreBoundaryTurn ρ s
  let i := fanChartOwner s rotation k
  have hi := i.isLt
  have ha : a (i.val+1) - a i.val = twoCoreArc ρ s i := by
    simp only [a, twoCoreBoundaryTurn, dite_eq_left (show i.val+1 ≤ s.B by omega),
      dite_eq_left (show i.val ≤ s.B by omega)]
    exact (twoCoreArc_eq_turn_gap ρ s i).symm
  change a ((n+1)%s.B) + (((n+1)/s.B : ℕ) : ℝ) -
    (a (n%s.B) + ((n/s.B : ℕ) : ℝ)) = twoCoreArc ρ s i
  change a (n%s.B+1) - a (n%s.B) = _ at ha
  have hm : n%s.B < s.B := Nat.mod_lt _ (Nat.zero_lt_of_lt rotation.isLt)
  have hmod : (n+1)%s.B = (n%s.B+1)%s.B := (Nat.mod_add_mod n s.B 1).symm
  by_cases h : n%s.B+1 < s.B
  · rw [Nat.mod_eq_of_lt h] at hmod
    have hd := Nat.succ_div_of_mod_ne_zero (show (n+1)%s.B ≠ 0 by rw [hmod]; omega)
    rw [hmod, hd]
    linarith
  · have he : n%s.B+1 = s.B := by omega
    rw [he, Nat.mod_self] at hmod
    have hd := Nat.succ_div_of_mod_eq_zero hmod
    rw [hmod, hd]
    push_cast
    have hlast : a s.B = 1 := twoCoreBoundaryTurn_last ρ s
    have hfirst : a 0 = 0 := twoCoreBoundaryTurn_first ρ s
    rw [he, hlast] at ha
    rw [hfirst]
    linarith

theorem fanChart_gap_bounds (ρ : ℝ) (s : TwoCoreInput ρ) (rotation : Fin s.B) (k : ℕ) :
    0 < fanChartTurn ρ s rotation (k+1) - fanChartTurn ρ s rotation k ∧
      fanChartTurn ρ s rotation (k+1) - fanChartTurn ρ s rotation k ≤ 9974/100000 := by
  rw [fanChart_gap]
  exact ⟨div_pos (s.boundary.gap_pos _) (by positivity), (twoCoreArc_bounds ρ s _).2⟩

theorem fanChart_span_bounds (ρ : ℝ) (s : TwoCoreInput ρ) (rotation : Fin s.B)
    (i j : ℕ) (hij : i ≤ j) :
    0 ≤ fanChartTurn ρ s rotation j - fanChartTurn ρ s rotation i ∧
      fanChartTurn ρ s rotation j - fanChartTurn ρ s rotation i ≤
        ((j-i : ℕ) : ℝ) * (9974/100000) := by
  constructor
  · apply sub_nonneg.mpr
    apply monotone_nat_of_le_succ (f := fanChartTurn ρ s rotation) _ hij
    intro k
    exact sub_nonneg.mp (fanChart_gap_bounds ρ s rotation k).1.le
  · exact fan_gap_chain_upper _ j _ (fun k _ => (fanChart_gap_bounds ρ s rotation k).2) i j hij le_rfl

theorem fanChart_left_angle (ρ : ℝ) (s : TwoCoreInput ρ) (rotation : Fin s.B) (k : ℕ) :
    2*Real.pi * fanChartTurn ρ s rotation k =
      s.boundary.angle ⟨(fanChartOwner s rotation k).val, by omega⟩ +
        2*Real.pi * (((rotation.val+k)/s.B : ℕ) : ℝ) := by
  let i := fanChartOwner s rotation k
  have hi := i.isLt
  change 2*Real.pi * (twoCoreBoundaryTurn ρ s i.val + _) = _
  simp only [twoCoreBoundaryTurn, dite_eq_left hi.le, twoCoreAnchorTurn]
  field_simp [Real.pi_ne_zero]
  ring

theorem fanChart_right_angle (ρ : ℝ) (s : TwoCoreInput ρ) (rotation : Fin s.B) (k : ℕ) :
    2*Real.pi * fanChartTurn ρ s rotation (k+1) =
      s.boundary.angle ⟨(fanChartOwner s rotation k).val+1, by omega⟩ +
        2*Real.pi * (((rotation.val+k)/s.B : ℕ) : ℝ) := by
  have he := sub_eq_iff_eq_add.mp (fanChart_gap ρ s rotation k)
  rw [he, mul_add, fanChart_left_angle]
  unfold twoCoreArc
  field_simp [Real.pi_ne_zero]
  ring

private theorem circlePoint_add_turns (t : ℝ) (k : ℕ) :
    circlePoint (t + 2*Real.pi*(k : ℝ)) = circlePoint t := by
  rw [mul_comm (2*Real.pi) (k : ℝ)]
  simp [circlePoint, Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi]

theorem fanChart_left_anchor (ρ : ℝ) (s : TwoCoreInput ρ) (rotation : Fin s.B) (k : ℕ) :
    circlePoint (2*Real.pi * fanChartTurn ρ s rotation k) =
      circlePoint (s.boundary.angle ⟨(fanChartOwner s rotation k).val, by omega⟩) := by
  rw [fanChart_left_angle, circlePoint_add_turns]

theorem fanChart_right_anchor (ρ : ℝ) (s : TwoCoreInput ρ) (rotation : Fin s.B) (k : ℕ) :
    circlePoint (2*Real.pi * fanChartTurn ρ s rotation (k+1)) =
      circlePoint (s.boundary.angle ⟨(fanChartOwner s rotation k).val+1, by omega⟩) := by
  rw [fanChart_right_angle, circlePoint_add_turns]

theorem fanChart_span_cos (ρ : ℝ) (s : TwoCoreInput ρ) (rotation : Fin s.B) (i j : ℕ) :
    Real.cos (s.boundary.angle ⟨(fanChartOwner s rotation j).val+1, by omega⟩ -
      s.boundary.angle ⟨(fanChartOwner s rotation i).val, by omega⟩) =
        Real.cos (2*Real.pi*(fanChartTurn ρ s rotation (j+1) - fanChartTurn ρ s rotation i)) := by
  rw [mul_sub, fanChart_right_angle, fanChart_left_angle]
  rw [show _ + 2*Real.pi*(((rotation.val+j)/s.B : ℕ) : ℝ) -
      (_ + 2*Real.pi*(((rotation.val+i)/s.B : ℕ) : ℝ)) =
      (s.boundary.angle ⟨(fanChartOwner s rotation j).val+1, by omega⟩ -
        s.boundary.angle ⟨(fanChartOwner s rotation i).val, by omega⟩) +
        (((rotation.val+j)/s.B : ℕ) : ℝ) * (2*Real.pi) -
        (((rotation.val+i)/s.B : ℕ) : ℝ) * (2*Real.pi) by ring,
    Real.cos_sub_nat_mul_two_pi, Real.cos_add_nat_mul_two_pi]

end
end DiskCovering.N16.Lower.Classification
