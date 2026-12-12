module

public import DiskCovering.N11.Root.ImportAdapter
public import DiskCovering.Geometry.Basic.TriangleCoverage

@[expose] public section

namespace DiskCovering.N11.Root
open Geometry.Basic (sqNorm vsmul)
open Geometry.Circle (mirror sqDist_scale)
noncomputable section

/-- Unit-disk coordinates; the main scale is the small disk radius. -/
def vertices (i : ℕ) : Point :=
  if h : i < 29 then vsmul radius (candidateParameters.nodes ⟨i, h⟩) else (0, 0)

def frameCenters : Fin 11 → Point := fun i => vertices (9 + i.val)
def anchors : Fin 9 → Point := fun i => vertices i.val
def witnesses : Fin 9 → Point := fun i => vertices (20 + i.val)

theorem vertex_origin : vertices 29 = (0, 0) := by simp [vertices]

theorem frameCenters_eq_imported (i : Fin 11) : frameCenters i = candidateCenters i := by
  fin_cases i <;> simp [frameCenters, vertices, candidateCenters, Parameters.normalizedCenters,
    Parameters.nodes, Parameters.centers, ← candidate_small_radius]

theorem source_contacts (hreg : candidateParameters.Regular)
    (hclosed : candidateParameters.closure = 0) (i : Fin 45) :
    sqDist (vertices (sourceEdges i).1.val) (vertices (sourceEdges i).2.val) = radius ^ 2 := by
  have hi := Parameters.all_source_contacts candidateParameters hreg hclosed i
  have ha := (sourceEdges i).1.isLt
  have hb := (sourceEdges i).2.isLt
  simp only [vertices, dite_eq_left ha, dite_eq_left hb]
  rw [sqDist_scale, hi, mul_one]

theorem anchors_unit (hreg : candidateParameters.Regular) (i : Fin 9) :
    sqNorm (anchors i) = 1 := by
  have hi := Parameters.anchors_on_outer_circle candidateParameters hreg i
  have hn : candidateParameters.nodes ⟨i.val, by omega⟩ = candidateParameters.anchors i := by
    fin_cases i <;> rfl
  have hs (r : ℝ) (p : Point) : sqNorm (vsmul r p) = r ^ 2 * sqNorm p := by
    dsimp [sqNorm, vsmul]; ring
  simp only [anchors, vertices, dite_eq_left (show i.val < 29 by omega), hn, hs, hi]
  change radius ^ 2 * (1 / radius) ^ 2 = 1
  field_simp [radius_positive.ne']

theorem active_face_contacts (hreg : candidateParameters.Regular)
    (hclosed : candidateParameters.closure = 0) (k : Fin 9) (j : Fin 3) :
    sqDist (witnesses k) (frameCenters (triangleFaces k j)) = radius ^ 2 := by
  have hi := Parameters.witness_face_contacts candidateParameters hreg hclosed k j
  have hnw : candidateParameters.nodes ⟨20 + k.val, by omega⟩ = candidateParameters.witnesses k := by
    fin_cases k <;> rfl
  have hnc (i : Fin 11) : candidateParameters.nodes ⟨9 + i.val, by omega⟩ = candidateParameters.centers i := by
    fin_cases i <;> rfl
  simp only [witnesses, frameCenters, vertices, dite_eq_left (show 20 + k.val < 29 by omega),
    dite_eq_left (show 9 + (triangleFaces k j).val < 29 by omega), hnw, hnc, sqDist_scale, hi, mul_one]

theorem anchors_reflection (i : Fin 9) : mirror (anchors i) = anchors ⟨8 - i.val, by omega⟩ := by
  fin_cases i <;> simp [anchors, vertices, Parameters.nodes, mirror, vsmul]

end
end DiskCovering.N11.Root
