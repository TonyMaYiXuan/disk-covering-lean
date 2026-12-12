module

public import DiskCovering.Geometry.Basic.Rotation
public import DiskCovering.N19.Upper.Data
public import DiskCovering.N19.Root.Radius

@[expose] public section

namespace DiskCovering.N19.Root
open Upper (anchorData centerData fullEdges nodeData positiveEdges rationalDist rationalNorm rawCenters source_anchor0_distance source_anchor_norms source_full_contacts source_node_anchors source_node_centers source_node_witnesses source_positive_contacts witnessData)
open Geometry.Basic (Rotation sqNorm vsub)
noncomputable section

/-- The retained rational certificate chart. -/
def sourceFrame (x y : ℝ) : Point := ((6*x+y)/13, Real.sqrt 3*(2*y-x)/13)

def standardRotation : Rotation :=
  ⟨2*Real.sqrt 3*radius, radius, by
    have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
    nlinarith [radius_sq, sq_nonneg radius,
      congrArg (fun z : ℝ => z*radius^2) hs]⟩

/-- Public standard coordinates: the unrotated triangular lattice scaled by r. -/
def frame (x y : ℝ) : Point := (Real.sqrt 3*radius*x, radius*y)

def cartesian (p : ℚ × ℚ) : Point :=
  standardRotation.apply (p.1, Real.sqrt 3*(p.2 : ℝ))

/-- This is exactly normalization of source center 0, as in the public frame. -/
theorem standardRotation_direction :
    let a : Point := ((centerData 0).1, Real.sqrt 3*((centerData 0).2 : ℝ))
    a.1/Real.sqrt (sqNorm a) = standardRotation.c ∧
      -(a.2/Real.sqrt (sqNorm a)) = standardRotation.s := by
  let L := 2*Real.sqrt 3*radius
  have hL : 0 < L := by
    dsimp [L]
    exact mul_pos (mul_pos (by norm_num) (Real.sqrt_pos.mpr (by norm_num))) radius_pos
  have ha : (L*standardRotation.c, -L*standardRotation.s) =
      (((centerData 0).1 : ℝ), Real.sqrt 3*((centerData 0).2 : ℝ)) := by
    apply Prod.ext <;> norm_num [L, standardRotation, centerData]
    · have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
      nlinarith [radius_sq, congrArg (fun z : ℝ => z*radius^2) hs]
    · nlinarith [congrArg (fun z : ℝ => Real.sqrt 3*z) radius_sq]
  have h := standardRotation.direction_coefficients L hL
  dsimp only at h
  rw [ha] at h
  have hx : L*standardRotation.c = ((centerData 0).1 : ℝ) := congrArg Prod.fst ha
  have hy : -L*standardRotation.s = Real.sqrt 3*((centerData 0).2 : ℝ) := congrArg Prod.snd ha
  simpa only [hx, hy] using h

theorem frame_eq_rotation (x y : ℝ) :
    frame x y = standardRotation.apply (sourceFrame x y) := by
  apply Prod.ext
  · dsimp [frame, standardRotation, Geometry.Basic.Rotation.apply, sourceFrame]; ring
  · dsimp [frame, standardRotation, Geometry.Basic.Rotation.apply, sourceFrame]
    have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
    nlinarith [congrArg (fun z : ℝ => z*(radius*(2*y-x))) hs]

def centers : Fin 19 → Point := fun i => frame (rawCenters i).1 (rawCenters i).2
def anchors (i : Fin 12) : Point := cartesian (anchorData i)
def witnesses (i : Fin 24) : Point := cartesian (witnessData i)
def nodes (i : Fin 55) : Point := cartesian (nodeData i)

theorem frame_norm (x y : ℝ) : sqNorm (frame x y) = (3*x^2+y^2)/13 := by
  rw [frame_eq_rotation, Geometry.Basic.Rotation.sqNorm_apply]
  dsimp [sourceFrame, sqNorm]
  rw [div_pow, div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  ring

theorem frame_distance (x y u v : ℝ) :
    sqDist (frame x y) (frame u v) = (3*(x-u)^2+(y-v)^2)/13 := by
  have he : vsub (frame x y) (frame u v) = frame (x-u) (y-v) := by
    ext <;> dsimp [vsub, frame] <;> ring
  change sqNorm (vsub (frame x y) (frame u v)) = _
  rw [he, frame_norm]

def unframe (p : Point) : Point :=
  let q := standardRotation.inverse.apply p
  (2*q.1-Real.sqrt 3*q.2/3, q.1+2*Real.sqrt 3*q.2)

theorem frame_preimage (p : Point) : frame (unframe p).1 (unframe p).2 = p := by
  rw [frame_eq_rotation]
  have h (q : Point) : sourceFrame (2*q.1-Real.sqrt 3*q.2/3)
      (q.1+2*Real.sqrt 3*q.2) = q := by
    apply Prod.ext
    · dsimp [sourceFrame]; ring
    · dsimp [sourceFrame]
      have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
      nlinarith [congrArg (fun z : ℝ => z*q.2) hs]
  dsimp only [unframe]
  rw [h, Geometry.Basic.Rotation.apply_inverse]

/-- All 19 labels agree with the actual rotated rational input, in its order. -/
theorem centers_eq_source (i : Fin 19) : centers i = cartesian (centerData i) := by
  rw [centers, frame_eq_rotation]
  unfold cartesian
  congr 1
  fin_cases i <;> apply Prod.ext <;>
    norm_num [sourceFrame, rawCenters, centerData] <;> ring

theorem cartesian_norm (p : ℚ × ℚ) : sqNorm (cartesian p) = (rationalNorm p : ℝ) := by
  rw [cartesian, Geometry.Basic.Rotation.sqNorm_apply]
  dsimp [sqNorm, rationalNorm]
  push_cast
  rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

theorem cartesian_distance (p q : ℚ × ℚ) :
    sqDist (cartesian p) (cartesian q) = (rationalDist p q : ℝ) := by
  rw [cartesian, cartesian, Geometry.Basic.Rotation.sqDist_apply]
  dsimp [sqDist, rationalDist]
  push_cast
  rw [show Real.sqrt 3*(p.2 : ℝ)-Real.sqrt 3*(q.2 : ℝ) =
    Real.sqrt 3*((p.2 : ℝ)-(q.2 : ℝ)) by ring]
  rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

theorem anchors_unit (i : Fin 12) : sqNorm (anchors i) = 1 := by
  rw [anchors, cartesian_norm, source_anchor_norms]
  norm_num

theorem anchor0_distance (i : Fin 19) : radius^2 ≤ sqDist (anchors 0) (centers i) := by
  rw [centers_eq_source, anchors, cartesian_distance, radius_sq]
  have h : ((1/13 : ℚ) : ℝ) ≤ (rationalDist (anchorData 0) (centerData i) : ℝ) :=
    Rat.cast_le.mpr (source_anchor0_distance i)
  norm_num at h
  exact h

theorem nodes_anchor (i : Fin 12) : nodes ⟨i.val, by omega⟩ = anchors i := by
  rw [nodes, source_node_anchors]
  rfl

theorem nodes_center (i : Fin 19) : nodes ⟨12+i.val, by omega⟩ = centers i := by
  rw [nodes, source_node_centers, centers_eq_source]

theorem nodes_witness (i : Fin 24) : nodes ⟨31+i.val, by omega⟩ = witnesses i := by
  rw [nodes, source_node_witnesses]
  rfl

theorem full_contacts (e : Fin 96) :
    sqDist (nodes (fullEdges e).1) (nodes (fullEdges e).2) = radius^2 := by
  rw [nodes, nodes, cartesian_distance, source_full_contacts, radius_sq]
  norm_num

theorem positive_contacts (e : Fin 42) :
    sqDist (nodes (positiveEdges e).1) (nodes (positiveEdges e).2) = radius^2 := by
  rw [nodes, nodes, cartesian_distance, source_positive_contacts, radius_sq]
  norm_num

end
end DiskCovering.N19.Root
