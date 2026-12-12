module

public import DiskCovering.N11.Lower.Residual.Geometry

@[expose] public section

namespace DiskCovering.N11.Lower.Classification.CandidateCaseBridge11
open Root (triangleFaces)
open Geometry.Basic (length sqNorm vsub)

open DiskCovering
open Root
open DiskCovering.N11.Lower.Candidate
open Residual.ResidualGeometry

noncomputable section

/-! The fixed candidate attachment, read as a map into the actual
`candidateCase` realization. The first nine entries map candidate anchor `i`
to old boundary index `i - 3 mod 9` (equivalently, old index `j` maps to
candidate anchor `j + 3 mod 9`). The center block uses the
candidate topology's boundary order `[1,3,5,7,9,10,8,6,4]`; its two interior
labels are exchanged.  The last block uses only the nine active face
witnesses.  The two slack faces, at actual face slots 0 and 3, are omitted. -/

def candidateCoreBoundarySource11 : DiskCovering.N11.Lower.Candidate.Anchor → Fin 9 :=
  ![6, 7, 8, 0, 1, 2, 3, 4, 5]

def candidateCoreFaceSource11 : Fin 9 → Fin 11 :=
  ![8, 7, 10, 6, 9, 5, 1, 4, 2]

def candidateCoreVertexSource11 : Fin 11 → Fin 11 :=
  ![10, 6, 9, 7, 5, 8, 4, 0, 3, 1, 2]

def candidateCoreNodeSource11 : DiskCovering.N11.Lower.Candidate.Node → ℕ :=
  (fun (i : DiskCovering.N11.Lower.Candidate.Node) => match i.val with | 0 => 6 | 1 => 7 | 2 => 8 | 3 => 0 | 4 => 1 | 5 => 2 | 6 => 3 | 7 => 4 | 8 => 5 | 9 => 19 | 10 => 15 | 11 => 18 | 12 => 16 | 13 => 14 | 14 => 17 | 15 => 13 | 16 => 9 | 17 => 12 | 18 => 10 | 19 => 11 | 20 => 28 | 21 => 27 | 22 => 30 | 23 => 26 | 24 => 29 | 25 => 25 | 26 => 21 | 27 => 24 | _ => 22)

private def bridgeAngle (θ : Residual.ResidualGeometry.Angle) : DiskCovering.N11.Lower.Candidate.Angle := fun i =>
  θ ⟨(candidateCoreBoundarySource11 i).val, by omega⟩ - θ ⟨6, by omega⟩ +
    (if i.val < 3 then 0 else 2 * Real.pi)

private def rotatePoint (φ : ℝ) (p : Point) : Point :=
  (Real.cos φ * p.1 - Real.sin φ * p.2,
    Real.sin φ * p.1 + Real.cos φ * p.2)

private def bridgePoints (φ : ℝ) (z : ℕ → Point) : DiskCovering.N11.Lower.Candidate.Node → Point :=
  fun v => rotatePoint φ (z (candidateCoreNodeSource11 v))

private def bridgeEdgeSource (e : DiskCovering.N11.Lower.Candidate.Edge) : ℕ × ℕ :=
  (candidateCoreNodeSource11 (DiskCovering.N11.Lower.Candidate.edges e).1,
    candidateCoreNodeSource11 (DiskCovering.N11.Lower.Candidate.edges e).2)

private theorem rotatePoint_vsub (φ : ℝ) (p q : Point) :
    rotatePoint φ (vsub p q) = vsub (rotatePoint φ p) (rotatePoint φ q) := by
  ext <;> simp [rotatePoint, vsub] <;> ring

private theorem rotatePoint_sqNorm (φ : ℝ) (p : Point) :
    sqNorm (rotatePoint φ p) = sqNorm p := by
  dsimp [rotatePoint, sqNorm]
  calc
    (Real.cos φ * p.1 - Real.sin φ * p.2) ^ 2 +
        (Real.sin φ * p.1 + Real.cos φ * p.2) ^ 2 =
      (Real.cos φ ^ 2 + Real.sin φ ^ 2) * (p.1 ^ 2 + p.2 ^ 2) := by ring
    _ = p.1 ^ 2 + p.2 ^ 2 := by rw [Real.cos_sq_add_sin_sq]; ring

private theorem rotatePoint_length (φ : ℝ) (p : Point) :
    length (rotatePoint φ p) = length p := by
  simp only [length, rotatePoint_sqNorm]

private theorem rotatePoint_circle (φ t : ℝ) :
    rotatePoint φ (Real.cos t, Real.sin t) =
      (Real.cos (t + φ), Real.sin (t + φ)) := by
  ext <;> simp [rotatePoint, Real.cos_add, Real.sin_add] <;> ring

def faceVertices (f : ℕ × ℕ × ℕ) : Finset ℕ :=
  {f.1, f.2.1, f.2.2}

def candidateCoreFaceVertices11 (k : Fin 9) : Finset ℕ :=
  faceVertices
    (candidateCoreVertexSource11 (Root.triangleFaces k 0),
      candidateCoreVertexSource11 (Root.triangleFaces k 1),
      candidateCoreVertexSource11 (Root.triangleFaces k 2))

theorem candidateCoreFaceSource11_exact :
    candidateCoreFaceSource11 = ![8, 7, 10, 6, 9, 5, 1, 4, 2] := rfl

theorem candidateCoreBoundarySource11_exact :
    candidateCoreBoundarySource11 = ![6, 7, 8, 0, 1, 2, 3, 4, 5] := rfl

theorem candidateCoreBoundaryShift_forward (i : Fin 9) :
    candidateCoreBoundarySource11 ⟨(i.val + 3) % 9, by omega⟩ = i := by
  fin_cases i <;> rfl

theorem candidateCoreVertexSource11_exact :
    candidateCoreVertexSource11 = ![10, 6, 9, 7, 5, 8, 4, 0, 3, 1, 2] := rfl

theorem candidateCoreNodeSource11_exact :
    candidateCoreNodeSource11 = (fun (i : DiskCovering.N11.Lower.Candidate.Node) => match i.val with | 0 => 6 | 1 => 7 | 2 => 8 | 3 => 0 | 4 => 1 | 5 => 2 | 6 => 3 | 7 => 4 | 8 => 5 | 9 => 19 | 10 => 15 | 11 => 18 | 12 => 16 | 13 => 14 | 14 => 17 | 15 => 13 | 16 => 9 | 17 => 12 | 18 => 10 | 19 => 11 | 20 => 28 | 21 => 27 | 22 => 30 | 23 => 26 | 24 => 29 | 25 => 25 | 26 => 21 | 27 => 24 | _ => 22) := rfl

theorem candidateCoreFaceSlots_partition :
    Finset.univ.image candidateCoreFaceSource11 =
        ({1, 2, 4, 5, 6, 7, 8, 9, 10} : Finset (Fin 11)) ∧
      (Finset.univ : Finset (Fin 11)) \
          (Finset.univ.image candidateCoreFaceSource11) = {0, 3} := by
  decide +kernel

theorem candidateCoreSlackFaces_exact :
    Residual.ResidualGeometry.candidateCase.faces[0]? = some (0, 1, 9) ∧
      Residual.ResidualGeometry.candidateCase.faces[3]? = some (2, 3, 9) := by
  decide +kernel

theorem candidateCoreGraphFaceGroup11 (k : Fin 9) (j : Fin 3) :
    DiskCovering.N11.Lower.Candidate.edges ⟨18 + 3 * k.val + j.val, by omega⟩ =
      (⟨20 + k.val, by omega⟩,
        DiskCovering.N11.Lower.Candidate.centerNode (Root.triangleFaces k j)) := by
  fin_cases k <;> fin_cases j <;> rfl

theorem candidateCoreNodeSource11_anchor (i : DiskCovering.N11.Lower.Candidate.Anchor) :
    candidateCoreNodeSource11 (DiskCovering.N11.Lower.Candidate.anchorNode i) =
      (candidateCoreBoundarySource11 i).val := by
  fin_cases i <;> rfl

theorem candidateCoreNodeSource11_center (i : Fin 11) :
    candidateCoreNodeSource11 (DiskCovering.N11.Lower.Candidate.centerNode i) =
      9 + (candidateCoreVertexSource11 i).val := by
  fin_cases i <;> rfl

theorem candidateCoreNodeSource11_face (k : Fin 9) :
    candidateCoreNodeSource11 ⟨20 + k.val, by omega⟩ =
      20 + (candidateCoreFaceSource11 k).val := by
  fin_cases k <;> rfl

theorem candidateCoreMappedGraphFaceGroup11 (k : Fin 9) (j : Fin 3) :
    let e : DiskCovering.N11.Lower.Candidate.Edge := ⟨18 + 3 * k.val + j.val, by omega⟩
    candidateCoreNodeSource11 (DiskCovering.N11.Lower.Candidate.edges e).1 =
        20 + (candidateCoreFaceSource11 k).val ∧
      candidateCoreNodeSource11 (DiskCovering.N11.Lower.Candidate.edges e).2 =
        9 + (candidateCoreVertexSource11 (Root.triangleFaces k j)).val := by
  change candidateCoreNodeSource11
      (DiskCovering.N11.Lower.Candidate.edges ⟨18 + 3 * k.val + j.val, by omega⟩).1 = _ ∧ _
  rw [candidateCoreGraphFaceGroup11]
  exact ⟨candidateCoreNodeSource11_face k,
    candidateCoreNodeSource11_center (Root.triangleFaces k j)⟩

theorem candidateCoreFaceVertices_match_actual (k : Fin 9) :
    candidateCoreFaceVertices11 k =
      match Residual.ResidualGeometry.candidateCase.faces[
          (candidateCoreFaceSource11 k).val]? with
      | some f => faceVertices f
      | none => ∅ := by
  fin_cases k <;> decide +kernel

private theorem boundarySource10 (i : DiskCovering.N11.Lower.Candidate.Anchor) :
    (⟨(candidateCoreBoundarySource11 i).val, by omega⟩ : Fin 10).val < 9 := by
  exact (candidateCoreBoundarySource11 i).isLt

private theorem bridgeAngle_gap (θ : Residual.ResidualGeometry.Angle) (hzero : θ 0 = 0)
    (i : DiskCovering.N11.Lower.Candidate.Anchor) :
    DiskCovering.N11.Lower.Candidate.gap (bridgeAngle θ) i =
      Residual.ResidualGeometry.gap Residual.ResidualGeometry.candidateCase θ
        ⟨(candidateCoreBoundarySource11 i).val, by omega⟩ := by
  fin_cases i
  all_goals
    simp [DiskCovering.N11.Lower.Candidate.gap, DiskCovering.N11.Lower.Candidate.angleAt, bridgeAngle, candidateCoreBoundarySource11,
      Residual.ResidualGeometry.gap, Residual.ResidualGeometry.angleAt, hzero,
      Residual.ResidualGeometry.candidateCase]
  ring

private theorem bridgeAnchorNode_source (i : DiskCovering.N11.Lower.Candidate.Anchor) :
    candidateCoreNodeSource11 (DiskCovering.N11.Lower.Candidate.anchorNode i) =
      (candidateCoreBoundarySource11 i).val := by
  fin_cases i <;> rfl

private theorem bridgeEdgeSource_mem (e : DiskCovering.N11.Lower.Candidate.Edge) :
    bridgeEdgeSource e ∈ Residual.ResidualGeometry.completeEdges
      Residual.ResidualGeometry.candidateCase := by
  fin_cases e <;> decide +kernel

private theorem bridgePoints_anchor (θ : Residual.ResidualGeometry.Angle)
    (z : ℕ → Point) (ρ : ℝ) (hreal : Residual.ResidualGeometry.Realization
      Residual.ResidualGeometry.candidateCase θ z ρ) (i : DiskCovering.N11.Lower.Candidate.Anchor) :
    bridgePoints (-θ ⟨6, by omega⟩) z (DiskCovering.N11.Lower.Candidate.anchorNode i) =
      DiskCovering.N11.Lower.Candidate.circlePoint (bridgeAngle θ) i := by
  have hz := hreal.2.2.1
    (⟨(candidateCoreBoundarySource11 i).val, by omega⟩ : Fin 10)
    (boundarySource10 i)
  change rotatePoint (-θ ⟨6, by omega⟩)
      (z (candidateCoreNodeSource11 (DiskCovering.N11.Lower.Candidate.anchorNode i))) =
    (Real.cos (bridgeAngle θ i), Real.sin (bridgeAngle θ i))
  rw [bridgeAnchorNode_source]
  rw [hz]
  rw [rotatePoint_circle]
  fin_cases i <;>
    simp [bridgeAngle, candidateCoreBoundarySource11, sub_eq_add_neg]

private theorem bridgePoints_rods (θ : Residual.ResidualGeometry.Angle)
    (z : ℕ → Point) (ρ : ℝ) (hreal : Residual.ResidualGeometry.Realization
      Residual.ResidualGeometry.candidateCase θ z ρ) :
    DiskCovering.N11.Lower.Candidate.CoreRods (bridgePoints (-θ ⟨6, by omega⟩) z) ρ := by
  intro e
  have h := hreal.2.2.2 (bridgeEdgeSource e) (bridgeEdgeSource_mem e)
  change length (vsub
      (z (candidateCoreNodeSource11 (DiskCovering.N11.Lower.Candidate.edges e).1))
      (z (candidateCoreNodeSource11 (DiskCovering.N11.Lower.Candidate.edges e).2))) ≤ ρ at h
  change length (vsub
      (rotatePoint (-θ ⟨6, by omega⟩)
        (z (candidateCoreNodeSource11 (DiskCovering.N11.Lower.Candidate.edges e).1)))
      (rotatePoint (-θ ⟨6, by omega⟩)
        (z (candidateCoreNodeSource11 (DiskCovering.N11.Lower.Candidate.edges e).2)))) ≤ ρ
  rw [← rotatePoint_vsub, rotatePoint_length]
  exact h

theorem candidateCoreBridgeGoal : Residual.ResidualGeometry.CandidateCoreBridgeGoal := by
  intro θ z ρ hreal
  let θc : DiskCovering.N11.Lower.Candidate.Angle := bridgeAngle θ
  let zc : DiskCovering.N11.Lower.Candidate.Node → Point := bridgePoints (-θ ⟨6, by omega⟩) z
  refine ⟨θc, zc, ?_, ?_, ?_⟩
  · constructor
    · simp [θc, bridgeAngle, candidateCoreBoundarySource11]
    · intro i
      rw [show θc = bridgeAngle θ by rfl, bridgeAngle_gap θ hreal.2.1.1 i]
      exact hreal.2.1.2 ⟨(candidateCoreBoundarySource11 i).val, by omega⟩
        (by simp [Residual.ResidualGeometry.candidateCase])
  · intro i
    simpa [θc, zc] using bridgePoints_anchor θ z ρ hreal i
  · simpa [zc] using bridgePoints_rods θ z ρ hreal


end

end DiskCovering.N11.Lower.Classification.CandidateCaseBridge11
