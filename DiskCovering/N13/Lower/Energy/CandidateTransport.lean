module

public import DiskCovering.N13.Lower.Energy.Assignment
public import DiskCovering.N13.Lower.Energy.TreeChecked
public import DiskCovering.Geometry.Basic.OrthogonalPhase

@[expose] public section

namespace DiskCovering.N13.Lower.Energy.Metric
open Geometry.Basic (length vsub)

open Geometry.UnitDiskVoronoi Geometry.Rod.UnitDiskVoronoi Classification.Reduction

def sortedTriple (t : Triple) : Triple :=
  let a := min t.1 (min t.2.1 t.2.2)
  let c := max t.1 (max t.2.1 t.2.2)
  (a,t.1+t.2.1+t.2.2-a-c,c)

def mappedFace (f : Triple) : Triple := sortedTriple (reindex f)

def candidateCheck (old fresh : List Triple) : Bool :=
  fresh.all fun f => decide (mappedFace f ∈ old) && (vertices f).all fun v =>
    decide (perm.getD v 13 ∈ vertices (mappedFace f))

noncomputable def reflectedTurn (u : Nat → ℝ) (i : Nat) : ℝ :=
  if i ≤ 5 then u 5-u (5-i) else 1+u 5-u (15-i)

noncomputable def chart (a : ℝ) (v : Point) : Point := rotatePoint a (Geometry.Basic.OrthogonalPhase.reflect v)

theorem chart_distance (a : ℝ) (p q : Point) :
    length (vsub (chart a p) (chart a q)) = length (vsub p q) :=
  Geometry.Radial.BoundaryPhase.length_vsub_eq_of_sqDist_eq
    ((Geometry.Radial.BoundaryPhase.sqDist_rotatePoint a _ _).trans (Geometry.Basic.OrthogonalPhase.reflect_distance _ _))

theorem chart_phase (a u : ℝ) : chart a (boundaryPoint u) = boundaryPoint (a-u) := by
  have hh : Geometry.Basic.OrthogonalPhase.reflect (boundaryPoint u) = boundaryPoint (-u) := by
    simp [Geometry.Basic.OrthogonalPhase.reflect,boundaryPoint,Real.cos_neg,Real.sin_neg]
  rw [chart,hh,rotatePoint_boundaryPoint]
  congr 1
  ring

def oldAnchor (i : Nat) : Nat := (15-i)%10

theorem chart_anchor (u : Nat → ℝ) (i : Nat) (hi : i < 10) :
    chart (u 5) (boundaryPoint (u (oldAnchor i))) = boundaryPoint (reflectedTurn u i) := by
  rw [chart_phase]
  by_cases h : i ≤ 5
  · have he : oldAnchor i = 5-i := by
      unfold oldAnchor
      omega
    rw [he,reflectedTurn,ite_eq_left h]
  · have he : oldAnchor i = 15-i := by
      unfold oldAnchor
      apply Nat.mod_eq_of_lt
      omega
    rw [he,reflectedTurn,ite_eq_right h,show 1+u 5-u (15-i) = (u 5-u (15-i))+1 by ring,
      boundaryPoint_period_one]

theorem chart_gaps {fs : List Triple} (P : Physical 10 fs) (i : Nat) (hi : i < 10) :
    reflectedTurn P.turn (i+1) - reflectedTurn P.turn i ≤ (gapCapQ : ℝ) := by
  by_cases h : i < 5
  · have hh := P.gapCap (4-i) (by omega)
    rw [show 4-i+1 = 5-i by omega] at hh
    simp only [reflectedTurn,ite_eq_left (show i+1 ≤ 5 by omega),ite_eq_left h.le,
      show 5-(i+1) = 4-i by omega]
    linarith
  · by_cases he : i = 5
    · subst i
      have hh := P.gapCap 9 (by decide)
      norm_num [reflectedTurn,P.close,P.zero] at hh ⊢
      linarith
    · have hh := P.gapCap (14-i) (by omega)
      rw [show 14-i+1 = 15-i by omega] at hh
      simp only [reflectedTurn,ite_eq_right (show ¬ i+1 ≤ 5 by omega),
        ite_eq_right (show ¬ i ≤ 5 by omega),show 15-(i+1) = 14-i by omega]
      linarith

theorem chart_order {fs : List Triple} (P : Physical 10 fs) (i j : Nat) (hij : i ≤ j) (hj : j ≤ 10) :
    reflectedTurn P.turn i ≤ reflectedTurn P.turn j := by
  by_cases hi : i ≤ 5
  · by_cases h : j ≤ 5
    · have hh := P.monotone (5-j) (5-i) (by omega) (by omega)
      simp only [reflectedTurn,h,hi,ite_true]; linarith
    · have hn := P.monotone 0 (5-i) (by omega) (by omega)
      have hh := P.monotone (15-j) 10 (by omega) (by omega)
      simp only [reflectedTurn,hi,h,ite_true,ite_false]
      linarith [P.close]
  · have hh := P.monotone (15-j) (15-i) (by omega) (by omega)
    simp only [reflectedTurn,hi,show ¬ j ≤ 5 by omega,ite_false]
    linarith

/-- A reflected center index changes the following switch to the preceding switch. -/
theorem boundary_permutation :
    ∀ i : Fin 10, perm.getD i.val 13 = (oldAnchor i.val + 1)%10 ∧
      perm.getD ((i.val+1)%10) 13 = oldAnchor i.val := by decide +kernel

noncomputable def fromRepresentative {fs old : List Triple} (P : Physical 10 old)
    (h : candidateCheck old fs = true) : Physical 10 fs := by
  refine {
    rho := P.rho, small := P.small, turn := reflectedTurn P.turn,
    zero := by norm_num [reflectedTurn],
    close := by norm_num [reflectedTurn],
    monotone := chart_order P, gapCap := chart_gaps P,
    center := fun j => chart (P.turn 5) (P.center (perm.getD j 13)),
    witness := fun f => chart (P.turn 5) (P.witness (mappedFace f)),
    boundaryRod := ?_, witnessRod := ?_ }
  · intro i hi j hj
    rw [← chart_anchor P.turn i hi, chart_distance]
    have hj' := boundary_permutation ⟨i,hi⟩
    apply P.boundaryRod (oldAnchor i) (Nat.mod_lt _ (by decide))
    rcases hj with rfl | rfl
    · exact Or.inr hj'.1
    · exact Or.inl hj'.2
  · intro f hf j hj
    unfold candidateCheck at h
    have hh : (decide (mappedFace f ∈ old)) = true ∧
        (vertices f).all (fun v => decide (perm.getD v 13 ∈ vertices (mappedFace f))) = true := Bool.and_eq_true_iff.mp (List.all_eq_true.mp h f hf)
    rw [chart_distance]
    exact P.witnessRod _ (of_decide_eq_true hh.1) _ (of_decide_eq_true (List.all_eq_true.mp hh.2 j hj))

end DiskCovering.N13.Lower.Energy.Metric
