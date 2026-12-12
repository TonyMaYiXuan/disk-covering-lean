module

public import DiskCovering.N19.Lower.Classification.HexagonHalfRoles
public import DiskCovering.N19.Lower.Residual.HalfRealization
public import DiskCovering.N19.Lower.Residual.WitnessTransport

@[expose] public section

/-!
The original nine-vector half-model is realized by the actual hexagon.
The third vertex is actual vertex 2; p,q,t are its original three support
face witnesses.  The unit-circle point z is FixedChordLune.lower, whose
inside/outside inequalities are proved from actual face 1's equidistant
circumcenter and the positive orientation inherited from the true III rim.
-/

namespace DiskCovering.N19.Lower.Classification.HalfGeometryActual
open DiskCovering.Geometry.Basic (length vsmul)
open DiskCovering.Geometry.Radial (sqDist_swap)

open DiskCovering.N19.Lower.Classification.Model DiskCovering.N19.Lower.Classification.HexagonFaces DiskCovering.N19.Lower.Classification.HexagonPolar DiskCovering.N19.Lower.Classification.HexagonHalfRoles

open scoped Classical BigOperators
noncomputable section

def third {ρ : ℝ} {raw : RawCircle ρ} {hk : raw.k = 6} (role : FaceRole raw hk) : Point :=
  vertex raw hk role.start role.reverse 2

def firstWitness {ρ : ℝ} {raw : RawCircle ρ} {hk : raw.k = 6} (role : FaceRole raw hk) : Point :=
  witness raw hk role.start role.reverse 0

def secondWitness {ρ : ℝ} {raw : RawCircle ρ} {hk : raw.k = 6} (role : FaceRole raw hk) : Point :=
  witness raw hk role.start role.reverse 1

def thirdWitness {ρ : ℝ} {raw : RawCircle ρ} {hk : raw.k = 6} (role : FaceRole raw hk) : Point :=
  witness raw hk role.start role.reverse 2

theorem first_vertex {ρ : ℝ} {raw : RawCircle ρ} {hk : raw.k = 6} (role : FaceRole raw hk) :
    vertex raw hk role.start role.reverse 0 = Residual.Hexagon.HalfGeometryCertificate.u (parameters role 0) :=
  vertex_zero raw hk role.start role.reverse

theorem last_vertex {ρ : ℝ} {raw : RawCircle ρ} {hk : raw.k = 6} (role : FaceRole raw hk) :
    vertex raw hk role.start role.reverse 3 =
      Residual.Hexagon.HalfGeometryCertificate.w (parameters role 1) (parameters role 2) :=
  third_vertex_polar raw hk role.start role.reverse

theorem lune {ρ : ℝ} {raw : RawCircle ρ} {hk : raw.k = 6}
    (role : FaceRole raw hk) (hkind : role.kind ≠ .central) :
    sqDist (third role) (Residual.Hexagon.HalfGeometryCertificate.z (parameters role 0) (parameters role 1)
      (parameters role 2)) ≤ 1 ∧
    1 ≤ sqDist (third role) (DiskCovering.Geometry.Circle.FixedChordLune.upper (Residual.Hexagon.HalfGeometryCertificate.u (parameters role 0))
      (Residual.Hexagon.HalfGeometryCertificate.w (parameters role 1) (parameters role 2))) := by
  have h0 : (0 : Fin 6) ∈ DiskCovering.N19.Lower.Geometry.HexagonFourFaces.face role.kind 1 := by
    cases h : role.kind <;> simp_all [DiskCovering.N19.Lower.Geometry.HexagonFourFaces.face]
  have h2 : (2 : Fin 6) ∈ DiskCovering.N19.Lower.Geometry.HexagonFourFaces.face role.kind 1 := by
    cases h : role.kind <;> simp_all [DiskCovering.N19.Lower.Geometry.HexagonFourFaces.face]
  have h3 : (3 : Fin 6) ∈ DiskCovering.N19.Lower.Geometry.HexagonFourFaces.face role.kind 1 := by
    cases h : role.kind <;> simp_all [DiskCovering.N19.Lower.Geometry.HexagonFourFaces.face]
  have hEq02 : sqDist (vertex raw hk role.start role.reverse 0) (faceCenter role 1) =
      sqDist (vertex raw hk role.start role.reverse 2) (faceCenter role 1) := by
    simpa only [sqDist_swap] using face_vertex_equidistant role 1 h0 h2
  have hEq03 : sqDist (vertex raw hk role.start role.reverse 0) (faceCenter role 1) =
      sqDist (vertex raw hk role.start role.reverse 3) (faceCenter role 1) := by
    simpa only [sqDist_swap] using face_vertex_equidistant role 1 h0 h3
  have hcap : sqDist (vertex raw hk role.start role.reverse 0) (faceCenter role 1) ≤ 1 := by
    simpa only [sqDist_swap] using face_vertex_rods role 1 h0
  have h := DiskCovering.Geometry.Circle.FixedChordLune.lune
    (vertex_dist_pos raw hk role.start role.reverse (by decide : (3 : Fin 6) ≠ 0))
    hEq02 hEq03 hcap (half_orientation role hkind).le
  rw [first_vertex, last_vertex] at h
  exact ⟨h.2.2.1, h.2.2.2⟩

theorem sector (base : ScalarBase) {ρ : ℝ} {raw : RawCircle ρ} {hk : raw.k = 6}
    (hhex : HexagonFamily raw) (role : FaceRole raw hk) :
    ∃ theta : ℝ, 0 ≤ theta ∧ parameters role 2 - 43 / 200 ≤ theta ∧
      theta ≤ parameters role 2 ∧ theta ≤ 43 / 100 ∧
      third role = vsmul (length (third role)) (DiskCovering.Geometry.UnitDiskVoronoi.boundaryPoint theta) := by
  let theta := phase raw hk role.start role.reverse 2 / (2 * Real.pi)
  have hb := middle_phase_bounds base raw hhex role.start role.reverse
  change max 0 (parameters role 2 - 43 / 200) ≤ theta ∧
    theta ≤ min (parameters role 2) (43 / 100) at hb
  refine ⟨theta, (le_max_left _ _).trans hb.1, (le_max_right _ _).trans hb.1,
    hb.2.trans (min_le_left _ _), hb.2.trans (min_le_right _ _), ?_⟩
  have htheta : 2 * Real.pi * theta = phase raw hk role.start role.reverse 2 := by
    dsimp [theta]
    field_simp [Real.pi_ne_zero]
  change vertex raw hk role.start role.reverse 2 =
    vsmul (length (vertex raw hk role.start role.reverse 2)) (DiskCovering.Geometry.UnitDiskVoronoi.boundaryPoint theta)
  rw [vertex_length, vertex_polar]
  have htwo : (2 : Fin 6).val = 2 := by decide +kernel
  simp only [DiskCovering.Geometry.Wheel.PolarChordDistance.polarPoint, vsmul, DiskCovering.Geometry.UnitDiskVoronoi.boundaryPoint, htheta, htwo]

/-- The sole geometry provider for both actual source half roles. -/
theorem geometry (base : ScalarBase) {ρ : ℝ} {raw : RawCircle ρ} {hk : raw.k = 6}
    (hhex : HexagonFamily raw) (role : FaceRole raw hk) (hkind : role.kind ≠ .central) :
    Residual.Hexagon.HalfRealization.Geometry Residual.Hexagon.HalfCapacityData.lines
      (parameters role 0) (parameters role 1) (parameters role 2)
      (third role) (firstWitness role) (secondWitness role) (thirdWitness role)
      (capacities role) := by
  have hlune := lune role hkind
  have hchord := half_chord role hkind
  rw [first_vertex, last_vertex] at hchord
  have hr0 := edge_rods raw hk role.start role.reverse 0
  have hr1 := edge_rods raw hk role.start role.reverse 1
  have hr2 := edge_rods raw hk role.start role.reverse 2
  have hpq := witness_pair raw hk role.start role.reverse 0
  have heq := edge_equidistant raw hk role.start role.reverse 2
  have h01 : (0 : Fin 6) + 1 = 1 := by decide +kernel
  have h12 : (1 : Fin 6) + 1 = 2 := by decide +kernel
  have h23 : (2 : Fin 6) + 1 = 3 := by decide +kernel
  simp only [DiskCovering.N19.Lower.Geometry.HexagonFourFaces.next, h01, h12, h23] at hr0 hr1 hr2 hpq heq
  rw [first_vertex] at hr0
  rw [last_vertex] at hr2 heq
  refine {
    chord := by simpa only [sqDist_swap] using hchord
    cover := hlune.1
    outside := hlune.2
    lower := ?_
    sector := sector base hhex role
    up := by simpa only [firstWitness, sqDist_swap] using hr0.1
    pq := hpq
    qv := hr1.2
    vt := by simpa only [third, thirdWitness, sqDist_swap] using hr2.1
    wt := by simpa only [thirdWitness, sqDist_swap] using hr2.2
    equalDistance := by simpa only [third, thirdWitness, sqDist_swap] using heq
    supportLower := ?_
    capacity := ?_ }
  · change (3 / 5 : ℝ) ≤ length (vertex raw hk role.start role.reverse 2)
    rw [vertex_length]
    have h := radial_lower raw hk role.start role.reverse 2
    linarith
  · intro j
    have h := (Residual.Hexagon.WitnessTransport.sqNorm_bounds raw hk role.start role.reverse
      (⟨j.val, by omega⟩ : Fin 6)).1
    fin_cases j <;>
      simpa [Residual.Hexagon.HalfRealization.vectors, Residual.Hexagon.RowSemantics.sourceVectors, Residual.Hexagon.HalfRowSemantics.support,
        firstWitness, secondWitness, thirdWitness] using h
  · intro j line hline
    obtain ⟨i, hi, he⟩ := Array.mem_iff_getElem.mp hline
    let ix : Fin 45 := ⟨i, by simpa only [Residual.Hexagon.HalfCapacityData.line_count] using hi⟩
    have hix : Residual.Hexagon.HalfCapacityData.line ix = line := he
    rw [← hix]
    have h := Residual.Hexagon.WitnessTransport.line raw hk role.start role.reverse
      (⟨j.val, by omega⟩ : Fin 6) ix
    fin_cases j <;>
      simpa [capacities, Residual.Hexagon.HalfRealization.vectors, Residual.Hexagon.RowSemantics.sourceVectors,
        Residual.Hexagon.HalfRowSemantics.support, firstWitness, secondWitness, thirdWitness] using h

end
end DiskCovering.N19.Lower.Classification.HalfGeometryActual
