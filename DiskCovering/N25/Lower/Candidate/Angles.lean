module

public import DiskCovering.N25.Lower.Candidate.Input
public import DiskCovering.Energy.Analytic.GapSimplex
public import DiskCovering.Energy.Graph.ClosedTurnGaps

@[expose] public section

/-! Exact cyclic-gap coordinates and the expanded cap simplex. The
nonnegative-gap assumption is used for rod enclosures; curvature only needs
the larger cap simplex. This distinction matches the original proof. -/

namespace DiskCovering.N25.Lower.Candidate

open scoped BigOperators
noncomputable section

def angleSequence (θ : Angle) (k : ℕ) : ℝ :=
  if h : k < 16 then θ ⟨k,h⟩ else 2*Real.pi

theorem sequence_gap (θ : Angle) (i : Anchor) :
    angleSequence θ (i.val+1)-angleSequence θ i.val = cyclicGap θ i := by
  simp only [angleSequence, dite_eq_left i.isLt, cyclicGap]

theorem sequence_zero (θ : Angle) : angleSequence θ 0 = θ 0 := by simp [angleSequence]
theorem sequence_last (θ : Angle) : angleSequence θ 16 = 2*Real.pi := by simp [angleSequence]

theorem gap_sum (θ : Angle) (hθ : θ 0 = 0) :
    ∑ i : Anchor, cyclicGap θ i = 2*Real.pi := by
  simp_rw [← sequence_gap]
  rw [Fin.sum_univ_eq_sum_range (fun j => angleSequence θ (j + 1) - angleSequence θ j) 16,
    Finset.sum_range_sub, sequence_last, sequence_zero, hθ, sub_zero]

/-- The enlarged convex domain drops only lower bounds on gaps. -/
def CapSimplex (θ : Angle) : Prop :=
  θ 0 = 0 ∧ ∀ i, cyclicGap θ i ≤ 2*Real.pi*(gapCap : ℝ)

theorem OrderedDomain.capSimplex {θ : Angle} (hθ : OrderedDomain θ) : CapSimplex θ :=
  ⟨hθ.1, fun i => (hθ.2 i).2⟩

def surplus : ℚ := 16*gapCap-1

theorem surplus_pos : (0 : ℝ) < (surplus : ℝ) := by norm_num [surplus, gapCap]

def simplexCoordinates (θ : Angle) (i : Anchor) : ℝ :=
  ((gapCap : ℝ)-cyclicGap θ i/(2*Real.pi))/(surplus : ℝ)

theorem simplexCoordinates_nonneg {θ : Angle} (hθ : CapSimplex θ) (i : Anchor) :
    0 ≤ simplexCoordinates θ i := by
  have hg : cyclicGap θ i/(2*Real.pi) ≤ (gapCap : ℝ) := by
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < 2*Real.pi)).2
    simpa only [mul_comm] using hθ.2 i
  exact div_nonneg (sub_nonneg.mpr hg) surplus_pos.le

theorem simplexCoordinates_sum {θ : Angle} (hθ : CapSimplex θ) :
    ∑ i : Anchor, simplexCoordinates θ i = 1 := by
  unfold simplexCoordinates
  rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.sum_div,
    gap_sum θ hθ.1]
  have hpi : 2*Real.pi ≠ (0 : ℝ) := by positivity
  rw [div_self hpi]
  have hs : (surplus : ℝ) = 16*(gapCap : ℝ)-1 := by norm_num [surplus]
  have hc : (∑ _ : Anchor, (gapCap : ℝ)) = 16*(gapCap : ℝ) := by simp
  rw [hc, ← hs, div_self surplus_pos.ne']

def simplexVertex (j i : Anchor) : ℝ :=
  2*Real.pi*((i.val : ℝ)*(gapCap : ℝ)-
    if j.val < i.val then (surplus : ℝ) else 0)

/-- Each original angle equals a barycentric combination of the 16 vertices.
No guessed midpoint or interval membership substitutes for this identity. -/
theorem simplex_reconstruct {θ : Angle} (hθ : CapSimplex θ) (i : Anchor) :
    θ i = ∑ j : Anchor, simplexCoordinates θ j * simplexVertex j i := by
  have hprefix : (∑ j : Anchor, if j.val < i.val then cyclicGap θ j else 0) = θ i := by
    simp_rw [← sequence_gap]
    rw [Energy.Graph.Exact.ClosedTurnGaps.prefix_nat_sum (fun j => angleSequence θ (j + 1) - angleSequence θ j) i,
      Finset.sum_range_sub, sequence_zero, hθ.1, sub_zero]
    simp only [angleSequence, dite_eq_left i.isLt]
  have hcount : (∑ j : Anchor, if j.val < i.val then (1 : ℝ) else 0) = (i.val : ℝ) := by
    have hfilter : (Finset.univ.filter fun j : Anchor => j.val < i.val) = Finset.Iio i := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio, Fin.lt_def]
    rw [← Finset.sum_filter, hfilter, Finset.sum_const, Fin.card_Iio, nsmul_eq_mul, mul_one]
  have hsum := simplexCoordinates_sum hθ
  have hs : (surplus : ℝ) ≠ 0 := surplus_pos.ne'
  have hp : (2*Real.pi : ℝ) ≠ 0 := by positivity
  have hprefixX :
      (surplus : ℝ)*(∑ j : Anchor, if j.val < i.val then simplexCoordinates θ j else 0) =
        (i.val : ℝ)*(gapCap : ℝ)-θ i/(2*Real.pi) := by
    simp only [simplexCoordinates]
    have ht (j : Anchor) :
        (if j.val < i.val then
          ((gapCap : ℝ)-cyclicGap θ j/(2*Real.pi))/(surplus : ℝ) else 0) =
        ((if j.val < i.val then (gapCap : ℝ) else 0) -
          (if j.val < i.val then cyclicGap θ j else 0)/(2*Real.pi))/(surplus : ℝ) := by
      split_ifs <;> simp
    simp_rw [ht]
    rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.sum_div, hprefix]
    have hcap : (∑ j : Anchor, if j.val < i.val then (gapCap : ℝ) else 0) =
        (i.val : ℝ)*(gapCap : ℝ) := by
      calc
        _ = (∑ j : Anchor, if j.val < i.val then (1 : ℝ) else 0)*(gapCap : ℝ) := by
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro j _
          split_ifs <;> simp
        _ = _ := by rw [hcount]
    rw [hcap]
    field_simp
  unfold simplexVertex
  have hmain :
      (∑ j : Anchor, simplexCoordinates θ j *
        (2*Real.pi*((i.val : ℝ)*(gapCap : ℝ)-
          if j.val < i.val then (surplus : ℝ) else 0))) =
      2*Real.pi*((i.val : ℝ)*(gapCap : ℝ)*∑ j, simplexCoordinates θ j -
        (surplus : ℝ)*∑ j, if j.val < i.val then simplexCoordinates θ j else 0) := by
    simp only [Finset.mul_sum, mul_sub, Finset.sum_sub_distrib]
    congr 1 <;> apply Finset.sum_congr rfl <;> intro j _ <;> (try split_ifs) <;> ring
  rw [hmain, hsum, hprefixX]
  field_simp
  ring

theorem cyclicGap_line (θ φ : Angle) (t : ℝ) (i : Anchor) :
    cyclicGap (fun j => (1-t)*θ j+t*φ j) i =
      (1-t)*cyclicGap θ i+t*cyclicGap φ i := by
  unfold cyclicGap
  split_ifs <;> ring

theorem capSimplex_segment {θ φ : Angle} (hθ : CapSimplex θ) (hφ : CapSimplex φ)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    CapSimplex (fun j => (1-t)*θ j+t*φ j) := by
  refine ⟨by simp [hθ.1,hφ.1], ?_⟩
  intro i
  rw [cyclicGap_line]
  have hl := mul_le_mul_of_nonneg_left (hθ.2 i) (sub_nonneg.mpr ht.2)
  have hr := mul_le_mul_of_nonneg_left (hφ.2 i) ht.1
  linarith

/-- An arbitrary contiguous interval of genuine gaps has its expected bounds. -/
theorem sequence_span {θ : Angle} (hθ : OrderedDomain θ) (m k : ℕ)
    (hmk : m+k ≤ 16) :
    0 ≤ angleSequence θ (m+k)-angleSequence θ m ∧
    angleSequence θ (m+k)-angleSequence θ m ≤
      (k : ℝ)*(2*Real.pi*(gapCap : ℝ)) := by
  revert hmk
  induction k with
  | zero => intro hmk; simp
  | succ k ih =>
    intro hmk
    have hprev : m+k ≤ 16 := by omega
    have hk : m+k < 16 := by omega
    have hs := hθ.2 ⟨m+k,hk⟩
    rw [← sequence_gap] at hs
    have hi := ih hprev
    simp only [Nat.cast_add, Nat.cast_one]
    constructor <;> simp only [Nat.add_succ] <;> nlinarith [hs.1,hs.2,hi.1,hi.2]

def lowerTurn (k : ℕ) : ℚ := max 0 (1-((16-k : ℕ) : ℚ)*gapCap)
def upperTurn (k : ℕ) : ℚ := min 1 (k*gapCap)

theorem separation_bounds {θ : Angle} (hθ : OrderedDomain θ) (i j : Anchor)
    (hij : i.val ≤ j.val) :
    2*Real.pi*(lowerTurn (j.val-i.val) : ℝ) ≤ θ j-θ i ∧
    θ j-θ i ≤ 2*Real.pi*(upperTurn (j.val-i.val) : ℝ) := by
  have hi := sequence_span hθ 0 i.val (by omega)
  have hj := sequence_span hθ j.val (16-j.val) (by omega)
  have hmid := sequence_span hθ i.val (j.val-i.val) (by omega)
  have htotal := sequence_span hθ 0 16 (by omega)
  have hseqI : angleSequence θ i.val = θ i := by simp [angleSequence, i.isLt]
  have hseqJ : angleSequence θ j.val = θ j := by simp [angleSequence, j.isLt]
  have hijsub : i.val+(j.val-i.val) = j.val := Nat.add_sub_of_le hij
  have hjsub : j.val+(16-j.val) = 16 := Nat.add_sub_of_le (by omega)
  simp only [Nat.zero_add, sequence_zero, hθ.1, sub_zero, hseqI] at hi
  rw [hjsub, sequence_last, hseqJ] at hj
  rw [hijsub, hseqI, hseqJ] at hmid
  have hcastDiff : ((j.val-i.val : ℕ) : ℝ) = (j.val : ℝ)-(i.val : ℝ) := by
    rw [Nat.cast_sub hij]
  have hcastTail : ((16-j.val : ℕ) : ℝ) = 16-(j.val : ℝ) := by
    rw [Nat.cast_sub (show j.val ≤ 16 by omega)]
    norm_num
  have hcastComplement : ((16-(j.val-i.val) : ℕ) : ℝ) =
      16-((j.val-i.val : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega)]
    norm_num
  have hlow : 2*Real.pi*(1-(16-((j.val-i.val : ℕ) : ℝ))*(gapCap : ℝ)) ≤
      θ j-θ i := by
    rw [hcastTail] at hj
    rw [hcastDiff]
    nlinarith [hi.2,hj.2]
  have hfull : θ j-θ i ≤ 2*Real.pi := by nlinarith [hi.1,hj.1]
  constructor
  · unfold lowerTurn
    rw [Rat.cast_max, Rat.cast_zero, Rat.cast_sub, Rat.cast_one,
      Rat.cast_mul, Rat.cast_natCast, hcastComplement, mul_max_of_nonneg]
    · exact max_le (by simpa using hmid.1) hlow
    · positivity
  · unfold upperTurn
    rw [Rat.cast_min, Rat.cast_one, Rat.cast_mul, Rat.cast_natCast,
      mul_min_of_nonneg]
    · exact le_min (by simpa using hfull) (by nlinarith [hmid.2])
    · positivity

end
end DiskCovering.N25.Lower.Candidate
