module

public import DiskCovering.N29.Lower.Classification.ShellPatch
public import DiskCovering.N29.Lower.Classification.PhysicalDiagram
public import DiskCovering.Energy.SupportCapacity.ComplexVectorAngle
public import DiskCovering.Geometry.FiniteComplex.FiniteCircularSampling

@[expose] public section

namespace DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven
open DiskCovering.N29.Lower.Classification (FaceSet PhysicalDiagram Rim ShellPatch diskEdges positiveOwners)
open Geometry.Basic (length length_nonneg length_sq sqDist_eq sqNorm vsub)
open Geometry.Radial (sqDist_swap)

open Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi Geometry.FiniteComplex.FiniteDirectedCycles Energy.SupportCapacity.AngleIncrement Geometry.Basic.AngleIncrement Energy.SupportCapacity.SupportCapacityGeometry
open scoped BigOperators
noncomputable section

/-- Follow the original shell for the given number of sides, then close
the walk with its straight chord back to the start. -/
def closedShellArc {n : ℕ} {O Q : Finset (Fin n)} {F : FaceSet n}
    (d : Fin n → Point) (P : ShellPatch O Q F) (start : Fin P.size) (steps j : ℕ) : Point :=
  d (P.vertices (if j ≤ steps then (finRotate P.size : Fin P.size → Fin P.size)^[j] start
    else start))

private theorem closed_walk_turn {z : ℕ → Point} {k : ℕ}
    (nz : ∀ j ≤ k, z j ≠ (0,0)) (closed : z k = z 0)
    (positive : 0 < ∑ j ∈ Finset.range k, signedIncrement (z j) (z (j+1))) :
    2*Real.pi ≤ ∑ j ∈ Finset.range k, signedIncrement (z j) (z (j+1)) := by
  let turn := ∑ j ∈ Finset.range k, signedIncrement (z j) (z (j+1))
  have next (i : Fin k) : z (finRotate k i).val = z (i.val+1) := by
    rw [finRotate_val]
    by_cases hi : i.val+1 < k
    · rw [Nat.mod_eq_of_lt hi]
    · have last : i.val+1 = k := by have := i.isLt; omega
      rw [last, Nat.mod_self, closed]
  have periodic : (turn : Real.Angle) = 0 := by
    have h := cycle_sum_coe_eq_zero (finRotate k) (fun i => z i.val)
      (fun i => nz _ i.isLt.le)
    change ((∑ i : Fin k, signedIncrement (z i.val) (z (finRotate k i).val) : ℝ) :
      Real.Angle) = 0 at h
    simp only [next] at h
    rwa [Fin.sum_univ_eq_sum_range (fun j => signedIncrement (z j) (z (j+1)))] at h
  obtain ⟨w,hw⟩ := Real.Angle.coe_eq_zero_iff.mp periodic
  rw [zsmul_eq_mul] at hw
  have pi2 : 0 < 2*Real.pi := by positivity
  have wpos : (0 : ℝ) < (w : ℝ) := by
    apply (mul_pos_iff_of_pos_right pi2).mp
    rw [hw]
    exact positive
  have wint : (0 : ℤ) < w := by exact_mod_cast wpos
  have wone : (1 : ℝ) ≤ (w : ℝ) := by exact_mod_cast (show (1 : ℤ) ≤ w by omega)
  have h := mul_le_mul_of_nonneg_right wone pi2.le
  simpa only [one_mul, hw] using h

/-- The two complementary arcs use the same actual chord, in opposite
directions. If the original shell makes one turn, at least one closed arc
makes a full positive turn. No ordering of the original polar angles is needed. -/
theorem complementary_chord_walks {n : ℕ} {d : Fin n → Point} {mark : Fin n → Rim} {r : ℝ}
    {Q : Finset (Fin n)}
    (D : PhysicalDiagram d mark r) (P : ShellPatch (positiveOwners d) Q D.labels.1)
    (cover : covers n d r) (radial : ∀ i, r < length (d (P.vertices i)))
    (winding : (∑ i, signedIncrement (d (P.vertices i))
      (d (P.vertices (finRotate P.size i)))) = 2*Real.pi)
    (start : Fin P.size) (steps : ℕ) (bounded : steps ≤ P.size)
    (chord : {P.vertices start,
      P.vertices ((finRotate P.size : Fin P.size → Fin P.size)^[steps] start)} ∈
      diskEdges D.labels.1) :
    let finish := (finRotate P.size : Fin P.size → Fin P.size)^[steps] start
    let a := closedShellArc d P start steps
    let b := closedShellArc d P finish (P.size-steps)
    let s := ∑ j ∈ Finset.range (steps+1), signedIncrement (a j) (a (j+1))
    let t := ∑ j ∈ Finset.range (P.size-steps+1), signedIncrement (b j) (b (j+1))
    s+t = 2*Real.pi ∧ (2*Real.pi ≤ s ∨ 2*Real.pi ≤ t) := by
  let next : Fin P.size → Fin P.size := finRotate P.size
  let x : Fin P.size → Point := fun i => d (P.vertices i)
  let finish := next^[steps] start
  let arc (u : Fin P.size) (k : ℕ) := closedShellArc d P u k
  let turn (z : ℕ → Point) (k : ℕ) := ∑ j ∈ Finset.range k, signedIncrement (z j) (z (j+1))
  let step (u : Fin P.size) (j : ℕ) := signedIncrement (x (next^[j] u)) (x (next^[j+1] u))
  change turn (arc start steps) (steps+1) + turn (arc finish (P.size-steps)) (P.size-steps+1) =
    2*Real.pi ∧ (2*Real.pi ≤ turn (arc start steps) (steps+1) ∨
      2*Real.pi ≤ turn (arc finish (P.size-steps)) (P.size-steps+1))
  obtain ⟨f,hf,hpair⟩ := Finset.mem_biUnion.mp chord
  have sub := (Finset.mem_powersetCard.mp hpair).1
  obtain ⟨w,_,rods⟩ := D.face_rods cover hf
  have leftRod : sqDist w (x start) ≤ r^2 := by
    rw [sqDist_swap]
    exact (rods _ (sub (by simp))).1
  have rightRod : sqDist w (x finish) ≤ r^2 := by
    rw [sqDist_swap]
    exact (rods _ (sub (by simp [finish, next]))).1
  have startPos : 0 < length (x start) := cover.1.trans_lt (radial start)
  have finishPos : 0 < length (x finish) := cover.1.trans_lt (radial finish)
  have spanShort : edgeLength (x start) (x finish) < length (x start) + length (x finish) := by
    linarith only [edgeLength_le_of_common_disk cover.1 leftRod rightRod, radial start, radial finish]
  have chordAngle : Geometry.Basic.VectorAngle.angle (x start) (x finish) < Real.pi := by
    refine lt_of_le_of_ne (Geometry.Basic.VectorAngle.angle_mem_Icc _ _).2 ?_
    intro opposite
    have gram := Geometry.Basic.VectorAngle.gram (x start) (x finish)
    rw [opposite, Real.cos_pi] at gram
    have distance := (sq_lt_sq₀ (length_nonneg (vsub (x start) (x finish)))
      (add_nonneg startPos.le finishPos.le)).mpr spanShort
    change edgeLength (x start) (x finish)^2 < _ at distance
    rw [show edgeLength (x start) (x finish)^2 = sqDist (x start) (x finish) from length_sq _,
      sqDist_eq, ← length_sq (x start), ← length_sq (x finish), gram] at distance
    nlinarith only [distance]
  have cancel : signedIncrement (x finish) (x start) + signedIncrement (x start) (x finish) = 0 := by
    apply angle_zero_of_abs_lt_two_pi
    · rw [Real.Angle.coe_add]
      unfold signedIncrement
      have hs := pointComplex_ne_zero_of_length_pos startPos
      have ht := pointComplex_ne_zero_of_length_pos finishPos
      rw [Complex.arg_div_coe_angle hs ht, Complex.arg_div_coe_angle ht hs]
      abel
    · calc
        _ ≤ |signedIncrement (x finish) (x start)| + |signedIncrement (x start) (x finish)| :=
          abs_add_le _ _
        _ < _ := by
          rw [abs_signedIncrement finishPos startPos, abs_signedIncrement startPos finishPos,
            Geometry.Basic.VectorAngle.angle_symm (x finish) (x start)]
          linarith only [chordAngle]
  have arc_turn (u : Fin P.size) (k : ℕ) :
      turn (arc u k) (k+1) = (∑ j ∈ Finset.range k, step u j) +
        signedIncrement (x (next^[k] u)) (x u) := by
    dsimp only [turn]
    rw [Finset.sum_range_succ]
    simp only [arc, closedShellArc, ite_eq_left le_rfl, ite_eq_right (Nat.not_succ_le_self k)]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    have jlt := Finset.mem_range.mp hj
    simp [step, next, x, jlt.le, Nat.succ_le_of_lt jlt]
  have shift (j : ℕ) : next^[steps+j] start = next^[j] finish := by
    rw [Nat.add_comm steps j, Function.iterate_add_apply]
  have period : next^[P.size] start = start := by
    apply Fin.ext
    simp [next, finRotate_iterate_val, Nat.mod_eq_of_lt start.isLt]
  have back : next^[P.size-steps] finish = start := by
    rw [← shift, Nat.add_sub_of_le bounded, period]
  have shell_sum : (∑ j ∈ Finset.range P.size, step start j) = 2*Real.pi := by
    rw [← Fin.sum_univ_eq_sum_range]
    let σ := Equiv.ofBijective (rotateAt start) (rotateAt_bijective start)
    calc
      _ = ∑ j : Fin P.size, signedIncrement (x (σ j)) (x (next (σ j))) := by
        apply Finset.sum_congr rfl
        intro j _
        simp only [step, σ, Equiv.ofBijective_apply, rotateAt, next,
          Function.iterate_succ_apply']
      _ = _ := (Equiv.sum_comp σ (fun j => signedIncrement (x j) (x (next j)))).trans winding
  have partition :
      (∑ j ∈ Finset.range steps, step start j) +
        ∑ j ∈ Finset.range (P.size-steps), step finish j = 2*Real.pi := by
    have h := Finset.sum_range_add (step start) steps (P.size-steps)
    rw [Nat.add_sub_of_le bounded, shell_sum] at h
    simpa only [step, Nat.add_assoc, shift] using h.symm
  have sum : turn (arc start steps) (steps+1) +
      turn (arc finish (P.size-steps)) (P.size-steps+1) = 2*Real.pi := by
    rw [arc_turn, arc_turn, back]
    linarith only [cancel, partition]
  have nz (u : Fin P.size) (k j : ℕ) : arc u k j ≠ (0,0) := by
    have hpos := cover.1.trans_lt (radial
      (if j ≤ k then next^[j] u else u))
    change 0 < length (arc u k j) at hpos
    intro h
    simp [h, length, sqNorm] at hpos
  have close (u : Fin P.size) (k : ℕ) : arc u k (k+1) = arc u k 0 := by
    simp [arc, closedShellArc]
  refine ⟨sum, ?_⟩
  by_cases h : 0 < turn (arc start steps) (steps+1)
  · exact Or.inl (closed_walk_turn (fun j _ => nz _ _ j) (close _ _) h)
  · exact Or.inr (closed_walk_turn (fun j _ => nz _ _ j) (close _ _)
      (by linarith [Real.pi_pos]))

end
end DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven
