module

public import DiskCovering.N17.Lower.Candidate.Reflection
meta import DiskCovering.N17.Lower.Candidate.Reflection
public import DiskCovering.N17.Lower.Classification.RodSemantics
meta import DiskCovering.N17.Lower.Classification.RodSemantics
public import DiskCovering.N17.Configuration
meta import DiskCovering.N17.Configuration

@[expose] public section

/-! Full, nonsymmetric realizations of the actual candidate graph.

There are 49 independent planar nodes and twelve nonnegative angular gaps.
Only the actual rods, the unit anchors, the unit-disk norm bounds and the
cyclic gap bounds are imposed.  Reflection constructs another member of
this class; it does not impose a fixed-point equation on any member.
-/

namespace DiskCovering.N17.Lower.Candidate
open Geometry.Basic (length_nonneg length_sq sqNorm vsub)
open Root (sourceRoot_box sourceRoot_radius)

open scoped BigOperators

def localizationRadiusUpper : ℚ := 7463289731411/25000000000000
def gapUpper : ℚ := 193/2000

noncomputable def phase (a : Fin 12 → ℝ) (i : Fin 12) : ℝ :=
  ∑ j : Fin 12, if j.val < i.val then a j else 0

@[simp] theorem phase_zero (a : Fin 12 → ℝ) : phase a 0 = 0 := by simp [phase]

structure PhysicalRealization where
  node : Fin 49 → Point
  gap : Fin 12 → ℝ
  gap_nonneg : ∀ i, 0 ≤ gap i
  gap_upper : ∀ i, gap i ≤ (gapUpper : ℝ)
  gap_sum : ∑ i, gap i = 1
  anchor : ∀ i, node (Root.OriginalData.anchorNode i) = Geometry.Circle.CirclePhaseBall.point (phase gap i)
  rod : ∀ e, sqDist (node (Root.OriginalData.fullEdges e).1)
    (node (Root.OriginalData.fullEdges e).2) ≤ (localizationRadiusUpper : ℝ)^2
  norm : ∀ v, sqNorm (node v) ≤ 1

def gapReflection (i : Fin 12) : Fin 12 :=
  if h : i.val < 11 then ⟨10-i.val,by omega⟩ else 11

theorem gapReflection_involutive : ∀ i, gapReflection (gapReflection i) = i := by
  native_decide

noncomputable def reflectedGap (a : Fin 12 → ℝ) (i : Fin 12) : ℝ :=
  a (gapReflection i)

theorem reflectedGap_sum (a : Fin 12 → ℝ) :
    (∑ i, reflectedGap a i) = ∑ i, a i := by
  norm_num [reflectedGap,gapReflection,Fin.sum_univ_succ, Fin.succ]
  ring

theorem phase_reflected (a : Fin 12 → ℝ) (i : Fin 12) :
    phase (reflectedGap a) i = Reflection.reflectedPhase (phase a) i := by
  fin_cases i <;>
    norm_num [phase,reflectedGap,gapReflection,Reflection.reflectedPhase,
      Root.OriginalData.anchorReflection,Fin.sum_univ_succ, Fin.succ] <;> ring

noncomputable def PhysicalRealization.reflect (X : PhysicalRealization) :
    PhysicalRealization where
  node := Reflection.reflectedNodes (phase X.gap) X.node
  gap := reflectedGap X.gap
  gap_nonneg i := X.gap_nonneg (gapReflection i)
  gap_upper i := X.gap_upper (gapReflection i)
  gap_sum := (reflectedGap_sum X.gap).trans X.gap_sum
  anchor i := by
    rw [phase_reflected]
    exact Reflection.anchors_transport (phase X.gap) X.node X.anchor i
  rod := Reflection.rods_transport (phase X.gap) X.node _ X.rod
  norm := Reflection.norms_transport (phase X.gap) X.node X.norm

theorem PhysicalRealization.reflect_phase (X : PhysicalRealization) :
    phase X.reflect.gap = Reflection.reflectedPhase (phase X.gap) :=
  funext (phase_reflected X.gap)

theorem phase_monotone (a : Fin 12 → ℝ) (ha : ∀ i, 0 ≤ a i) : Monotone (phase a) := by
  intro i j hij
  apply Finset.sum_le_sum
  intro k _
  by_cases hki : k.val < i.val
  · have hkj : k.val < j.val := lt_of_lt_of_le hki hij
    simp [hki,hkj]
  · by_cases hkj : k.val < j.val
    · simpa [hki,hkj] using ha k
    · simp [hki,hkj]

theorem phase_le_one (X : PhysicalRealization) (i : Fin 12) : phase X.gap i ≤ 1 := by
  rw [← X.gap_sum]
  apply Finset.sum_le_sum
  intro j _
  by_cases h : j.val < i.val <;> simp [h,X.gap_nonneg j]

theorem phase_nonneg (X : PhysicalRealization) (i : Fin 12) : 0 ≤ phase X.gap i := by
  unfold phase
  apply Finset.sum_nonneg
  intro j _
  split_ifs
  · exact X.gap_nonneg j
  · rfl

noncomputable def PhysicalRealization.nodeNat (X : PhysicalRealization) (i : ℕ) : Point :=
  if hi : i < 49 then X.node ⟨i,hi⟩ else (0,0)

noncomputable def PhysicalRealization.turnNat (X : PhysicalRealization) (i : ℕ) : ℝ :=
  if hi : i < 12 then phase X.gap ⟨i,hi⟩ else 1

theorem PhysicalRealization.turn_step (X : PhysicalRealization) (i : Fin 12) :
    X.turnNat (i.val+1) - X.turnNat i.val = X.gap i := by
  have hs := X.gap_sum
  norm_num [Fin.sum_univ_succ, Fin.succ] at hs
  fin_cases i <;> norm_num [PhysicalRealization.turnNat,phase,Fin.sum_univ_succ, Fin.succ]
  linarith

theorem PhysicalRealization.turn_ordered (X : PhysicalRealization)
    (i j : ℕ) (hij : i ≤ j) (hj : j ≤ 12) : X.turnNat i ≤ X.turnNat j := by
  by_cases hj12 : j < 12
  · have hi12 : i < 12 := lt_of_le_of_lt hij hj12
    simp only [PhysicalRealization.turnNat,dite_eq_left hi12,dite_eq_left hj12]
    exact phase_monotone X.gap X.gap_nonneg (by exact hij)
  · have he : j = 12 := by omega
    subst j
    by_cases hi12 : i < 12
    · simpa [PhysicalRealization.turnNat,hi12] using phase_le_one X ⟨i,hi12⟩
    · have hi : i = 12 := by omega
      subst i
      rfl

private theorem candidate_rod_binding :
    ∀ e ∈ Classification.DirectCertificate.rods
      Classification.DirectCertificate.candidateFaces,
      ∃ k : Fin 84, e = Classification.DirectCertificate.sortedEdge
        (Root.OriginalData.fullEdges k).1.val (Root.OriginalData.fullEdges k).2.val := by
  native_decide

/-- The generic checked rod-path semantics uses exactly the actual graph. -/
noncomputable def PhysicalRealization.lifted (X : PhysicalRealization) :
    Classification.DirectCertificate.LiftedRealization
      Classification.DirectCertificate.candidateFaces (localizationRadiusUpper : ℝ) where
  node := X.nodeNat
  turn := X.turnNat
  anchor i hi := by
    have hi49 : i < 49 := by omega
    simpa [PhysicalRealization.nodeNat,PhysicalRealization.turnNat,hi,hi49,
      Root.OriginalData.anchorNode,Geometry.UnitDiskVoronoi.boundaryPoint,Geometry.Circle.CirclePhaseBall.point] using
      X.anchor ⟨i,hi⟩
  rod e he := by
    obtain ⟨k,hk⟩ := candidate_rod_binding e he
    rw [hk,Classification.DirectCertificate.sorted_rod_length]
    have h := X.rod k
    have hu : (Root.OriginalData.fullEdges k).1.val < 49 := (Root.OriginalData.fullEdges k).1.isLt
    have hv : (Root.OriginalData.fullEdges k).2.val < 49 := (Root.OriginalData.fullEdges k).2.isLt
    simp only [PhysicalRealization.nodeNat,dite_eq_left hu,dite_eq_left hv]
    have hsq := length_sq (vsub (X.node (Root.OriginalData.fullEdges k).1)
      (X.node (Root.OriginalData.fullEdges k).2))
    change _ = sqDist _ _ at hsq
    have hn := length_nonneg (vsub (X.node (Root.OriginalData.fullEdges k).1)
      (X.node (Root.OriginalData.fullEdges k).2))
    have hr : (0 : ℝ) ≤ (localizationRadiusUpper : ℝ) := by norm_num [localizationRadiusUpper]
    nlinarith
  period := by simp [PhysicalRealization.turnNat]
  ordered := X.turn_ordered
  arc_upper i hi := by
    rw [show X.turnNat (i+1)-X.turnNat i = X.gap ⟨i,hi⟩ from X.turn_step ⟨i,hi⟩]
    simpa [gapUpper,DiskCovering.N17.Lower.Classification.arcTurnCap] using X.gap_upper ⟨i,hi⟩

theorem radius_lt_localization_upper : radius < (localizationRadiusUpper : ℝ) := by
  have hb := (abs_le.mp (sourceRoot_box (82 : Fin 157))).2
  have hc : Root.OriginalData.center 82 + Root.OriginalData.boxRadius < localizationRadiusUpper ^ 2 := by
    native_decide
  have hcR : (Root.OriginalData.center 82 : ℝ) + (Root.OriginalData.boxRadius : ℝ) <
      (localizationRadiusUpper : ℝ) ^ 2 := by
    exact_mod_cast hc
  have hs : radius ^ 2 < (localizationRadiusUpper : ℝ) ^ 2 := by
    rw [← sourceRoot_radius]
    linarith
  have hn := Root.radius_positive
  have hu : (0 : ℝ) < (localizationRadiusUpper : ℝ) := by norm_num [localizationRadiusUpper]
  nlinarith

end DiskCovering.N17.Lower.Candidate
