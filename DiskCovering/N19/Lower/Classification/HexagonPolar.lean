module

public import DiskCovering.N19.Lower.Classification.HexagonFaces
public import DiskCovering.N19.Lower.Residual.RawCapacity
public import DiskCovering.N19.Lower.Residual.AngularBounds
public import DiskCovering.Energy.SupportCapacity.PolarFrame

@[expose] public section

/-!
One actual polar frame for a classified six-cycle.  The dihedral reversal
is accompanied by a real planar reflection; scaling always uses the unique
N19 radius.  A rotation aligns the first actual point with the positive x
axis.  The remaining polar phases are the sums of the original signed edge
increments, and so are continuous real lifts through exactly one turn.
-/

namespace DiskCovering.N19.Lower.Classification.HexagonPolar
open Root (radius radius_pos)
open DiskCovering.Geometry.Radial (length_vsmul_nonneg sqDist_swap)
open DiskCovering.Geometry.Circle (mirror)
open DiskCovering.Geometry.Basic (Rotation cross length length_sq sqDist_pos vsmul vsub)
open DiskCovering.Geometry.Rod (orient)

open DiskCovering.N19.Lower.Classification.Model DiskCovering.N19.Lower.Classification.HexagonFaces DiskCovering.N19.Lower.Energy.Scalar.RawTriangleCapacity

open scoped Classical BigOperators
noncomputable section

def pre (reverse : Bool) (p : Point) : Point :=
  DiskCovering.Energy.SupportCapacity.PolarFrame.reflect reverse (vsmul (1 / radius) p)

theorem pre_length (reverse : Bool) (p : Point) : length (pre reverse p) = length p / radius := by
  rw [pre, DiskCovering.Energy.SupportCapacity.PolarFrame.reflect_length, length_vsmul_nonneg _ _ (div_nonneg (by norm_num) radius_pos.le)]
  ring

def radial {ρ : ℝ} (raw : RawCircle ρ) (hk : raw.k = 6)
    (start : Fin 6) (reverse : Bool) (j : Fin 6) : ℝ :=
  DiskCovering.N19.Lower.Energy.Scalar.RadialResource.cycleRadius raw (cycleIndex raw hk start reverse j)

theorem node_length {ρ : ℝ} (raw : RawCircle ρ) (hk : raw.k = 6)
    (start : Fin 6) (reverse : Bool) (j : Fin 6) :
    length (node raw hk start reverse j) / radius = radial raw hk start reverse j := rfl

theorem radial_pos {ρ : ℝ} (raw : RawCircle ρ) (hk : raw.k = 6)
    (start : Fin 6) (reverse : Bool) (j : Fin 6) : 0 < radial raw hk start reverse j :=
  cycle_radius_pos raw (cycleIndex raw hk start reverse j)

theorem radial_lower {ρ : ℝ} (raw : RawCircle ρ) (hk : raw.k = 6)
    (start : Fin 6) (reverse : Bool) (j : Fin 6) : 121 / 200 < radial raw hk start reverse j :=
  Residual.Hexagon.AngularBounds.radial_lower raw (cycleIndex raw hk start reverse j)

theorem pre_node_pos {ρ : ℝ} (raw : RawCircle ρ) (hk : raw.k = 6)
    (start : Fin 6) (reverse : Bool) (j : Fin 6) :
    0 < length (pre reverse (node raw hk start reverse j)) := by
  rw [pre_length, node_length]
  exact radial_pos raw hk start reverse j

def rotation {ρ : ℝ} (raw : RawCircle ρ) (hk : raw.k = 6)
    (start : Fin 6) (reverse : Bool) : Rotation :=
  DiskCovering.Geometry.Basic.Rotation.align (pre reverse (node raw hk start reverse 0)) (by
    rw [← length_sq]
    exact sq_pos_of_pos (pre_node_pos raw hk start reverse 0))

def point {ρ : ℝ} (raw : RawCircle ρ) (hk : raw.k = 6)
    (start : Fin 6) (reverse : Bool) (p : Point) : Point :=
  (rotation raw hk start reverse).apply (pre reverse p)

def vertex {ρ : ℝ} (raw : RawCircle ρ) (hk : raw.k = 6)
    (start : Fin 6) (reverse : Bool) (j : Fin 6) : Point :=
  point raw hk start reverse (node raw hk start reverse j)

def witness {ρ : ℝ} (raw : RawCircle ρ) (hk : raw.k = 6)
    (start : Fin 6) (reverse : Bool) (j : Fin 6) : Point :=
  point raw hk start reverse (edgeWitness raw hk start reverse j)

theorem point_length {ρ : ℝ} (raw : RawCircle ρ) (hk : raw.k = 6)
    (start : Fin 6) (reverse : Bool) (p : Point) :
    length (point raw hk start reverse p) = length p / radius := by
  rw [point, DiskCovering.Energy.SupportCapacity.PolarFrame.rotation_length, pre_length]

theorem point_sqDist {ρ : ℝ} (raw : RawCircle ρ) (hk : raw.k = 6)
    (start : Fin 6) (reverse : Bool) (p q : Point) :
    sqDist (point raw hk start reverse p) (point raw hk start reverse q) =
      sqDist p q / radius ^ 2 := by
  rw [point, point, DiskCovering.Geometry.Basic.Rotation.sqDist_apply, pre, pre, DiskCovering.Energy.SupportCapacity.PolarFrame.reflect_sqDist]
  exact DiskCovering.Energy.SupportCapacity.PolarFrame.normalize_distance radius_pos p q

theorem point_orient {ρ : ℝ} (raw : RawCircle ρ) (hk : raw.k = 6)
    (start : Fin 6) (reverse : Bool) (p q v : Point) :
    orient (point raw hk start reverse p) (point raw hk start reverse q)
      (point raw hk start reverse v) =
        (if reverse then -orient p q v else orient p q v) / radius ^ 2 := by
  rw [point, point, point, DiskCovering.Energy.SupportCapacity.PolarFrame.rotation_orient]
  cases reverse <;> simp only [pre, DiskCovering.Energy.SupportCapacity.PolarFrame.reflect, Bool.false_eq_true, ite_false, ite_true]
  all_goals dsimp [mirror, vsmul, orient, vsub, cross]
  all_goals field_simp [radius_pos.ne']
  ring

theorem point_rod {ρ : ℝ} (raw : RawCircle ρ) (hk : raw.k = 6)
    (start : Fin 6) (reverse : Bool) {p q : Point} (hrod : sqDist p q ≤ radius ^ 2) :
    sqDist (point raw hk start reverse p) (point raw hk start reverse q) ≤ 1 := by
  rw [point, point, DiskCovering.Geometry.Basic.Rotation.sqDist_apply, pre, pre, DiskCovering.Energy.SupportCapacity.PolarFrame.reflect_sqDist]
  exact DiskCovering.Energy.SupportCapacity.PolarFrame.normalize_rod radius_pos hrod

theorem vertex_length {ρ : ℝ} (raw : RawCircle ρ) (hk : raw.k = 6)
    (start : Fin 6) (reverse : Bool) (j : Fin 6) :
    length (vertex raw hk start reverse j) = radial raw hk start reverse j := by
  rw [vertex, point_length, node_length]

theorem vertex_dist_pos {ρ : ℝ} (raw : RawCircle ρ) (hk : raw.k = 6)
    (start : Fin 6) (reverse : Bool) {i j : Fin 6} (hij : i ≠ j) :
    0 < sqDist (vertex raw hk start reverse i) (vertex raw hk start reverse j) := by
  unfold vertex
  rw [point_sqDist]
  have hne : node raw hk start reverse i ≠ node raw hk start reverse j :=
    raw.sites_injective.ne ((roleLabel_injective raw hk start reverse).ne hij)
  exact div_pos (sqDist_pos hne) (sq_pos_of_pos radius_pos)

theorem vertex_zero {ρ : ℝ} (raw : RawCircle ρ) (hk : raw.k = 6)
    (start : Fin 6) (reverse : Bool) :
    vertex raw hk start reverse 0 = (radial raw hk start reverse 0, 0) := by
  change (DiskCovering.Geometry.Basic.Rotation.align (pre reverse (node raw hk start reverse 0)) _).apply
    (pre reverse (node raw hk start reverse 0)) = _
  rw [DiskCovering.Geometry.Basic.Rotation.align_axis]
  change (length (pre reverse (node raw hk start reverse 0)), 0) = _
  rw [pre_length, node_length]

theorem edge_rods {ρ : ℝ} (raw : RawCircle ρ) (hk : raw.k = 6)
    (start : Fin 6) (reverse : Bool) (j : Fin 6) :
    sqDist (witness raw hk start reverse j) (vertex raw hk start reverse j) ≤ 1 ∧
    sqDist (witness raw hk start reverse j)
      (vertex raw hk start reverse (DiskCovering.N19.Lower.Geometry.HexagonFourFaces.next j)) ≤ 1 := by
  have h := edgeWitness_rods raw hk start reverse j
  exact ⟨point_rod raw hk start reverse h.1, point_rod raw hk start reverse h.2⟩

theorem edge_equidistant {ρ : ℝ} (raw : RawCircle ρ) (hk : raw.k = 6)
    (start : Fin 6) (reverse : Bool) (j : Fin 6) :
    sqDist (witness raw hk start reverse j) (vertex raw hk start reverse j) =
      sqDist (witness raw hk start reverse j)
        (vertex raw hk start reverse (DiskCovering.N19.Lower.Geometry.HexagonFourFaces.next j)) := by
  unfold witness vertex
  rw [point_sqDist, point_sqDist, edgeWitness_equidistant]

theorem witness_pair {ρ : ℝ} (raw : RawCircle ρ) (hk : raw.k = 6)
    (start : Fin 6) (reverse : Bool) (j : Fin 6) :
    sqDist (witness raw hk start reverse j)
      (witness raw hk start reverse (DiskCovering.N19.Lower.Geometry.HexagonFourFaces.next j)) ≤ 4 := by
  have h₁ := (edge_rods raw hk start reverse j).2
  have h₂ := (edge_rods raw hk start reverse (DiskCovering.N19.Lower.Geometry.HexagonFourFaces.next j)).1
  have h₂' : sqDist (vertex raw hk start reverse (DiskCovering.N19.Lower.Geometry.HexagonFourFaces.next j))
      (witness raw hk start reverse (DiskCovering.N19.Lower.Geometry.HexagonFourFaces.next j)) ≤ (1 : ℝ) ^ 2 := by
    simpa only [sqDist_swap, one_pow] using h₂
  have h₁' : sqDist (witness raw hk start reverse j)
      (vertex raw hk start reverse (DiskCovering.N19.Lower.Geometry.HexagonFourFaces.next j)) ≤ (1 : ℝ) ^ 2 := by
    simpa only [one_pow] using h₁
  have h := DiskCovering.N19.Lower.Geometry.TwoRodCapacity.two_rod (by norm_num : (0 : ℝ) ≤ 1) h₂' h₁'
  norm_num at h
  exact h

def faceCenter {ρ : ℝ} {raw : RawCircle ρ} {hk : raw.k = 6}
    (role : FaceRole raw hk) (i : Fin 4) : Point :=
  point raw hk role.start role.reverse
    (raw.faceWitness (actualFace raw hk role.kind role.start role.reverse i))

theorem face_vertex_mem {ρ : ℝ} {raw : RawCircle ρ} {hk : raw.k = 6}
    (role : FaceRole raw hk) (i : Fin 4) {j : Fin 6} (hj : j ∈ DiskCovering.N19.Lower.Geometry.HexagonFourFaces.face role.kind i) :
    roleLabel raw hk role.start role.reverse j ∈
      faceVertices (actualFace raw hk role.kind role.start role.reverse i) := by
  rw [actualFace_vertices_model]
  exact Finset.mem_image.mpr ⟨j, hj, rfl⟩

theorem face_vertex_rods {ρ : ℝ} {raw : RawCircle ρ} {hk : raw.k = 6}
    (role : FaceRole raw hk) (i : Fin 4) {j : Fin 6} (hj : j ∈ DiskCovering.N19.Lower.Geometry.HexagonFourFaces.face role.kind i) :
    sqDist (faceCenter role i) (vertex raw hk role.start role.reverse j) ≤ 1 := by
  have hf := (Finset.mem_filter.mp (role.face_mem i)).1
  have he := face_witness_distance raw hf (face_vertex_mem role i hj)
  have hb := (role.true_face i).2.2.2.1
  have hrod : sqDist
      (raw.faceWitness (actualFace raw hk role.kind role.start role.reverse i))
      (node raw hk role.start role.reverse j) ≤ radius ^ 2 := by
    rw [node, he]
    exact hb.trans (DiskCovering.N19.Lower.Energy.Scalar.RawSupport.rho_sq_le raw)
  exact point_rod raw hk role.start role.reverse hrod

theorem face_vertex_equidistant {ρ : ℝ} {raw : RawCircle ρ} {hk : raw.k = 6}
    (role : FaceRole raw hk) (i : Fin 4) {j l : Fin 6}
    (hj : j ∈ DiskCovering.N19.Lower.Geometry.HexagonFourFaces.face role.kind i) (hl : l ∈ DiskCovering.N19.Lower.Geometry.HexagonFourFaces.face role.kind i) :
    sqDist (faceCenter role i) (vertex raw hk role.start role.reverse j) =
      sqDist (faceCenter role i) (vertex raw hk role.start role.reverse l) := by
  have hf := (Finset.mem_filter.mp (role.face_mem i)).1
  have he := (face_witness_distance raw hf (face_vertex_mem role i hj)).trans
    (face_witness_distance raw hf (face_vertex_mem role i hl)).symm
  unfold faceCenter vertex
  rw [point_sqDist, point_sqDist]
  exact congrArg (fun x : ℝ => x / radius ^ 2) he

theorem face_chord {ρ : ℝ} {raw : RawCircle ρ} {hk : raw.k = 6}
    (role : FaceRole raw hk) (i : Fin 4) {j l : Fin 6}
    (hj : j ∈ DiskCovering.N19.Lower.Geometry.HexagonFourFaces.face role.kind i) (hl : l ∈ DiskCovering.N19.Lower.Geometry.HexagonFourFaces.face role.kind i) :
    sqDist (vertex raw hk role.start role.reverse j)
      (vertex raw hk role.start role.reverse l) ≤ 4 := by
  have hp := face_vertex_rods role i hj
  have hq := face_vertex_rods role i hl
  have hq' : sqDist (faceCenter role i) (vertex raw hk role.start role.reverse l) ≤
      (1 : ℝ) ^ 2 := by simpa only [one_pow] using hq
  have hp' : sqDist (vertex raw hk role.start role.reverse j) (faceCenter role i) ≤
      (1 : ℝ) ^ 2 := by simpa only [sqDist_swap, one_pow] using hp
  have h := DiskCovering.N19.Lower.Geometry.TwoRodCapacity.two_rod (by norm_num : (0 : ℝ) ≤ 1) hq' hp'
  norm_num at h
  exact h

/-- The left central triangle has the positive orientation required by
the signed fixed-chord lune, including on a complementary half > 1/2. -/
theorem half_orientation {ρ : ℝ} {raw : RawCircle ρ} {hk : raw.k = 6}
    (role : FaceRole raw hk) (hkind : role.kind ≠ .central) :
    0 < orient (vertex raw hk role.start role.reverse 0)
      (vertex raw hk role.start role.reverse 2) (vertex raw hk role.start role.reverse 3) := by
  have hmodel : DiskCovering.N19.Lower.Geometry.HexagonFourFaces.face role.kind 1 = {0, 2, 3} := by
    cases h : role.kind <;> simp_all [DiskCovering.N19.Lower.Geometry.HexagonFourFaces.face]
  let e := edgeIndex raw hk role.start role.reverse 2
  have he : ({raw.cycleSiteIndex e, raw.cycleSiteIndex (raw.next e)} : Finset _) =
      {roleLabel raw hk role.start role.reverse 2, roleLabel raw hk role.start role.reverse 3} := by
    simpa [DiskCovering.N19.Lower.Geometry.HexagonFourFaces.next] using edgeIndex_endpoints raw hk role.start role.reverse 2
  have hv : faceVertices (actualFace raw hk role.kind role.start role.reverse 1) =
      {raw.cycleSiteIndex e, raw.cycleSiteIndex (raw.next e),
        roleLabel raw hk role.start role.reverse 0} := by
    rw [actualFace_vertices_model, hmodel]
    simp only [Finset.image_insert, Finset.image_singleton]
    calc
      _ = insert (roleLabel raw hk role.start role.reverse 0)
          ({raw.cycleSiteIndex e, raw.cycleSiteIndex (raw.next e)} : Finset _) := by rw [he]
      _ = _ := by ext i; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  have hp := boundary_face_positive raw e (role.face_mem 1) hv
  have ho := edge_node_ordered raw hk role.start role.reverse 2
  have heq : DiskCovering.N19.Lower.Geometry.HexagonFourFaces.next (2 : Fin 6) = 3 := by decide +kernel
  rw [heq] at ho
  change 0 < orient (raw.cycleNode e) (raw.cycleNode (raw.next e))
    (node raw hk role.start role.reverse 0) at hp
  dsimp only [e] at hp
  rw [vertex, vertex, vertex, point_orient]
  cases hr : role.reverse with
  | false =>
      simp only [hr, Bool.false_eq_true, ite_false] at ho hp ⊢
      rw [ho.1, ho.2] at hp
      rw [DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation.orient_rotate
        (node raw hk role.start false 0) (node raw hk role.start false 2)
        (node raw hk role.start false 3)] at hp
      exact div_pos hp (sq_pos_of_pos radius_pos)
  | true =>
      simp only [hr, ite_true] at ho hp ⊢
      rw [ho.1, ho.2] at hp
      have hs : orient (node raw hk role.start true 3) (node raw hk role.start true 2)
          (node raw hk role.start true 0) =
            -orient (node raw hk role.start true 0) (node raw hk role.start true 2)
              (node raw hk role.start true 3) := by
        dsimp [orient, vsub, cross]
        ring
      rw [hs] at hp
      exact div_pos hp (sq_pos_of_pos radius_pos)

theorem vertex_increment {ρ : ℝ} (raw : RawCircle ρ) (hk : raw.k = 6)
    (start : Fin 6) (reverse : Bool) (j : Fin 6) :
    DiskCovering.Geometry.Basic.AngleIncrement.signedIncrement (vertex raw hk start reverse j)
      (vertex raw hk start reverse (DiskCovering.N19.Lower.Geometry.HexagonFourFaces.next j)) =
      2 * Real.pi * signedEdge raw (edgeIndex raw hk start reverse j) := by
  have hord := edge_node_ordered raw hk start reverse j
  have hrot := DiskCovering.Energy.SupportCapacity.PolarFrame.increment_rotation (rotation raw hk start reverse)
    (pre_node_pos raw hk start reverse j)
    (pre_node_pos raw hk start reverse (DiskCovering.N19.Lower.Geometry.HexagonFourFaces.next j))
  change DiskCovering.Geometry.Basic.AngleIncrement.signedIncrement (vertex raw hk start reverse j)
    (vertex raw hk start reverse (DiskCovering.N19.Lower.Geometry.HexagonFourFaces.next j)) = _ at hrot
  rw [hrot]
  have hmul (e : Fin raw.k) : 2 * Real.pi * signedEdge raw e =
      DiskCovering.Geometry.Basic.AngleIncrement.signedIncrement (raw.cycleNode e) (raw.cycleNode (raw.next e)) := by
    unfold signedEdge
    field_simp [Real.pi_ne_zero]
  rw [hmul]
  cases reverse with
  | false =>
      simp only [Bool.false_eq_true, ite_false] at hord
      simp only [pre, DiskCovering.Energy.SupportCapacity.PolarFrame.reflect, Bool.false_eq_true, ite_false]
      rw [DiskCovering.Energy.SupportCapacity.PolarFrame.increment_scale (div_ne_zero (by norm_num) radius_pos.ne'), ← hord.1, ← hord.2]
  | true =>
      simp only [ite_true] at hord
      simp only [pre, DiskCovering.Energy.SupportCapacity.PolarFrame.reflect, ite_true]
      rw [← hord.1, ← hord.2]
      have hp : 0 < length (vsmul (1 / radius)
          (raw.cycleNode (edgeIndex raw hk start true j))) := by
        rw [length_vsmul_nonneg _ _ (div_nonneg (by norm_num) radius_pos.le)]
        exact mul_pos (div_pos (by norm_num) radius_pos) (DiskCovering.N19.Lower.Energy.Scalar.RawSupport.cycleNode_pos raw _)
      have hq : 0 < length (vsmul (1 / radius)
          (raw.cycleNode (raw.next (edgeIndex raw hk start true j)))) := by
        rw [length_vsmul_nonneg _ _ (div_nonneg (by norm_num) radius_pos.le)]
        exact mul_pos (div_pos (by norm_num) radius_pos) (DiskCovering.N19.Lower.Energy.Scalar.RawSupport.cycleNode_pos raw _)
      rw [DiskCovering.Energy.SupportCapacity.PolarFrame.increment_mirror_swap hp hq,
        DiskCovering.Energy.SupportCapacity.PolarFrame.increment_scale (div_ne_zero (by norm_num) radius_pos.ne')]

def turn {ρ : ℝ} (raw : RawCircle ρ) (hk : raw.k = 6)
    (start : Fin 6) (reverse : Bool) (j : Fin 6) : ℝ :=
  signedEdge raw (edgeIndex raw hk start reverse j)

def indexAt (n : ℕ) : Fin 6 := ⟨n % 6, Nat.mod_lt _ (by norm_num)⟩

def phase {ρ : ℝ} (raw : RawCircle ρ) (hk : raw.k = 6)
    (start : Fin 6) (reverse : Bool) (n : ℕ) : ℝ :=
  2 * Real.pi * ∑ j ∈ Finset.range n, turn raw hk start reverse (indexAt j)

theorem phase_zero {ρ : ℝ} (raw : RawCircle ρ) (hk : raw.k = 6)
    (start : Fin 6) (reverse : Bool) : phase raw hk start reverse 0 = 0 := by simp [phase]

theorem phase_succ {ρ : ℝ} (raw : RawCircle ρ) (hk : raw.k = 6)
    (start : Fin 6) (reverse : Bool) (n : ℕ) :
    phase raw hk start reverse (n + 1) = phase raw hk start reverse n +
      2 * Real.pi * turn raw hk start reverse (indexAt n) := by
  simp only [phase, Finset.sum_range_succ, mul_add]

theorem turn_sum {ρ : ℝ} (raw : RawCircle ρ) (hk : raw.k = 6)
    (start : Fin 6) (reverse : Bool) :
    (∑ j : Fin 6, turn raw hk start reverse j) = (raw.winding : ℝ) := by
  have h := Equiv.sum_comp (Equiv.ofBijective _ (edgeIndex_bijective raw hk start reverse))
    (signedEdge raw)
  exact h.trans (sum_signedEdge raw)

theorem phase_six (base : ScalarBase) {ρ : ℝ} (raw : RawCircle ρ) (hk : raw.k = 6)
    (start : Fin 6) (reverse : Bool) : phase raw hk start reverse 6 = 2 * Real.pi := by
  have he : (∑ j ∈ Finset.range 6, turn raw hk start reverse (indexAt j)) =
      ∑ j : Fin 6, turn raw hk start reverse j := by
    rw [Finset.sum_range]
    apply Finset.sum_congr rfl
    intro j _
    congr 1
    exact Fin.ext (Nat.mod_eq_of_lt j.isLt)
  rw [phase, he, turn_sum, DiskCovering.N19.Lower.Classification.HexagonTurns.winding_one base raw hk]
  norm_num

theorem phase_strictMono (base : ScalarBase) {ρ : ℝ} (raw : RawCircle ρ)
    (hhex : HexagonFamily raw) (start : Fin 6) (reverse : Bool) :
    StrictMono (phase raw hhex.2.2.1 start reverse) := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [phase_succ]
  have hp := (DiskCovering.N19.Lower.Classification.HexagonTurns.signedEdge_mem base raw hhex
    (edgeIndex raw hhex.2.2.1 start reverse (indexAt n))).1
  exact lt_add_of_pos_right _ (mul_pos (by positivity) hp)

theorem vertex_polar {ρ : ℝ} (raw : RawCircle ρ) (hk : raw.k = 6)
    (start : Fin 6) (reverse : Bool) (j : Fin 6) :
    vertex raw hk start reverse j = DiskCovering.Geometry.Wheel.PolarChordDistance.polarPoint
      (radial raw hk start reverse j) (phase raw hk start reverse j.val) := by
  have hnat : ∀ n (hn : n < 6), vertex raw hk start reverse ⟨n, hn⟩ =
      DiskCovering.Geometry.Wheel.PolarChordDistance.polarPoint (radial raw hk start reverse ⟨n, hn⟩)
        (phase raw hk start reverse n) := by
    intro n
    induction n with
    | zero =>
        intro hn
        have hj : (⟨0, hn⟩ : Fin 6) = 0 := by apply Fin.ext; rfl
        rw [hj, phase_zero, vertex_zero]
        simp [DiskCovering.Geometry.Wheel.PolarChordDistance.polarPoint]
    | succ n ih =>
        intro hn
        have hn' : n < 6 := by omega
        let i : Fin 6 := ⟨n, hn'⟩
        have hnext : DiskCovering.N19.Lower.Geometry.HexagonFourFaces.next i = (⟨n + 1, hn⟩ : Fin 6) := by
          apply Fin.ext
          change (i + (1 : Fin 6)).val = n + 1
          rw [Fin.val_add]
          norm_num [i, Nat.mod_eq_of_lt hn]
        have hre := ih hn'
        rw [← vertex_length] at hre
        have hphase := DiskCovering.Energy.SupportCapacity.AngleIncrement.second_endpoint_phase
          (p := vertex raw hk start reverse i)
          (q := vertex raw hk start reverse (DiskCovering.N19.Lower.Geometry.HexagonFourFaces.next i))
          (a := phase raw hk start reverse n)
          (by rw [vertex_length]; exact radial_pos raw hk start reverse i)
          (by rw [vertex_length]; exact radial_pos raw hk start reverse (DiskCovering.N19.Lower.Geometry.HexagonFourFaces.next i)) hre
        rw [vertex_increment, vertex_length, hnext] at hphase
        rw [phase_succ]
        have hiat : indexAt n = i := Fin.ext (Nat.mod_eq_of_lt hn')
        rw [hiat]
        exact hphase
  exact hnat j.val j.isLt

def halfTurn {ρ : ℝ} (raw : RawCircle ρ) (hk : raw.k = 6)
    (start : Fin 6) (reverse : Bool) : ℝ :=
  ∑ j ∈ ({0, 1, 2} : Finset (Fin 6)), turn raw hk start reverse j

theorem halfTurn_eq {ρ : ℝ} (raw : RawCircle ρ) (hk : raw.k = 6)
    (start : Fin 6) (reverse : Bool) :
    halfTurn raw hk start reverse = turn raw hk start reverse 0 +
      turn raw hk start reverse 1 + turn raw hk start reverse 2 := by
  unfold halfTurn
  rw [Finset.sum_insert (by decide : (0 : Fin 6) ∉ ({1, 2} : Finset (Fin 6))),
    Finset.sum_insert (by decide : (1 : Fin 6) ∉ ({2} : Finset (Fin 6))),
    Finset.sum_singleton]
  ring

theorem phase_three {ρ : ℝ} (raw : RawCircle ρ) (hk : raw.k = 6)
    (start : Fin 6) (reverse : Bool) :
    phase raw hk start reverse 3 = 2 * Real.pi * halfTurn raw hk start reverse := by
  rw [halfTurn_eq]
  norm_num [phase, Finset.sum_range_succ, indexAt]

theorem halfTurn_mem {ρ : ℝ} (raw : RawCircle ρ) (hhex : HexagonFamily raw)
    (start : Fin 6) (reverse : Bool) :
    halfTurn raw hhex.2.2.1 start reverse ∈ Set.Ioo (77 / 200 : ℝ) (123 / 200) := by
  let s : Finset (Fin 6) := {0, 1, 2}
  have hc : (s.image (edgeIndex raw hhex.2.2.1 start reverse)).card = 3 := by
    rw [Finset.card_image_of_injective _
      (edgeIndex_bijective raw hhex.2.2.1 start reverse).1]
    change ({0, 1, 2} : Finset (Fin 6)).card = 3
    decide +kernel
  have h := Residual.Hexagon.AngularBounds.sum_three_mem raw hhex _ hc
  rw [Finset.sum_image (edgeIndex_bijective raw hhex.2.2.1 start reverse).1.injOn] at h
  exact h

theorem third_vertex_polar {ρ : ℝ} (raw : RawCircle ρ) (hk : raw.k = 6)
    (start : Fin 6) (reverse : Bool) :
    vertex raw hk start reverse 3 = DiskCovering.Geometry.Wheel.PolarChordDistance.polarPoint
      (radial raw hk start reverse 3) (2 * Real.pi * halfTurn raw hk start reverse) := by
  have h := vertex_polar raw hk start reverse (3 : Fin 6)
  change vertex raw hk start reverse 3 = DiskCovering.Geometry.Wheel.PolarChordDistance.polarPoint
    (radial raw hk start reverse 3) (phase raw hk start reverse 3) at h
  rw [phase_three] at h
  exact h

/-- The half's third triangle vertex is the second point on its actual
three-edge path.  The interval uses these true consecutive increments. -/
theorem middle_phase_bounds (base : ScalarBase) {ρ : ℝ} (raw : RawCircle ρ)
    (hhex : HexagonFamily raw) (start : Fin 6) (reverse : Bool) :
    let d := halfTurn raw hhex.2.2.1 start reverse
    let a := phase raw hhex.2.2.1 start reverse 2 / (2 * Real.pi)
    max 0 (d - 43 / 200) ≤ a ∧ a ≤ min d (43 / 100) := by
  dsimp only
  have hzero := (DiskCovering.N19.Lower.Classification.HexagonTurns.signedEdge_mem base raw hhex
    (edgeIndex raw hhex.2.2.1 start reverse 0)).1
  have hone := (DiskCovering.N19.Lower.Classification.HexagonTurns.signedEdge_mem base raw hhex
    (edgeIndex raw hhex.2.2.1 start reverse 1)).1
  have htwo := (DiskCovering.N19.Lower.Classification.HexagonTurns.signedEdge_mem base raw hhex
    (edgeIndex raw hhex.2.2.1 start reverse 2)).1
  have hz := Residual.Hexagon.AngularBounds.edge_lt_dmax raw (edgeIndex raw hhex.2.2.1 start reverse 0)
  have ho := Residual.Hexagon.AngularBounds.edge_lt_dmax raw (edgeIndex raw hhex.2.2.1 start reverse 1)
  have ht := Residual.Hexagon.AngularBounds.edge_lt_dmax raw (edgeIndex raw hhex.2.2.1 start reverse 2)
  have hp : phase raw hhex.2.2.1 start reverse 2 / (2 * Real.pi) =
      turn raw hhex.2.2.1 start reverse 0 + turn raw hhex.2.2.1 start reverse 1 := by
    norm_num [phase, Finset.sum_range_succ, indexAt]
  rw [hp, halfTurn_eq]
  norm_num [turn] at *
  constructor <;> constructor <;> linarith

end
end DiskCovering.N19.Lower.Classification.HexagonPolar
