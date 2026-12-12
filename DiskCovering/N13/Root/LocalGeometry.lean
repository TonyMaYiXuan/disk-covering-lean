module

public import DiskCovering.N13.Root.LocalEnergy
public import DiskCovering.N13.Root.Equations
meta import DiskCovering.N13.Root.LocalEnergy
meta import DiskCovering.N13.Root.AnchorMatrix
meta import DiskCovering.N13.Root.Input
meta import DiskCovering.N13.Root.Polynomial
meta import DiskCovering.N13.Root.Checker
meta import DiskCovering.N13.Root.Equations

@[expose] public section

namespace DiskCovering.N13.Root.AnchorMatrix
open Geometry.Basic (sqNorm vsub)

def anchor (a : Anchor) : Fin 32 := ⟨a.val+1, by omega⟩

private theorem extension_index (d : Coordinate → ℝ) (i : Index) :
    extension d i = if h : i.val < 62 then d ⟨i.val,h⟩ else 0 := by
  refine Fin.addCases (m := 62) (n := 57) (motive := fun i =>
    extension d i = if h : i.val < 62 then d ⟨i.val,h⟩ else 0) ?_ ?_ i
  · intro j
    simp [extension, j.isLt]
  · intro j
    have hj : ¬62+j.val < 62 := by omega
    simp [extension, hj]

private theorem rowRod0 : row (eqIndex (rodIndex 0)) =
    [.constant (1), .linear (-2) 18, .quadratic (1) 18 18, .quadratic (1) 19 19, .linear (-1) 62] := by native_decide

private theorem evalRod0 (x : Index → ℝ) :
    rowEval (row (eqIndex (rodIndex 0))) x = sqDist (nodeAt x 0) (nodeAt x 10) - x 62 := by
  rw [rowRod0]
  simp only [rowEval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Term.eval]
  change _ = (1 - x 18)^2 + (0 - x 19)^2 - x 62
  ring

private theorem curvatureRod0 (d : Coordinate → ℝ) :
    curvature (rodIndex 0) d = sqDist (vsub (nodeAt (exactRoot + extension d) 0) (sourceNode 0)) (vsub (nodeAt (exactRoot + extension d) 10) (sourceNode 10)) := by
  unfold curvature
  rw [rowRod0]
  norm_num [rowRem, Term.rem, sqDist, sqNorm, vsub, nodeAt, sourceNode,
    extension_index, Pi.add_apply, Fin.ext_iff]
  ring

private theorem rowRod1 : row (eqIndex (rodIndex 1)) =
    [.constant (1), .linear (-2) 20, .quadratic (1) 20 20, .quadratic (1) 21 21, .linear (-1) 62] := by native_decide

private theorem evalRod1 (x : Index → ℝ) :
    rowEval (row (eqIndex (rodIndex 1))) x = sqDist (nodeAt x 0) (nodeAt x 11) - x 62 := by
  rw [rowRod1]
  simp only [rowEval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Term.eval]
  change _ = (1 - x 20)^2 + (0 - x 21)^2 - x 62
  ring

private theorem curvatureRod1 (d : Coordinate → ℝ) :
    curvature (rodIndex 1) d = sqDist (vsub (nodeAt (exactRoot + extension d) 0) (sourceNode 0)) (vsub (nodeAt (exactRoot + extension d) 11) (sourceNode 11)) := by
  unfold curvature
  rw [rowRod1]
  norm_num [rowRem, Term.rem, sqDist, sqNorm, vsub, nodeAt, sourceNode,
    extension_index, Pi.add_apply, Fin.ext_iff]
  ring

private theorem rowRod2 : row (eqIndex (rodIndex 2)) =
    [.quadratic (1) 0 0, .quadratic (-2) 0 20, .quadratic (1) 1 1, .quadratic (-2) 1 21, .quadratic (1) 20 20, .quadratic (1) 21 21, .linear (-1) 62] := by native_decide

private theorem evalRod2 (x : Index → ℝ) :
    rowEval (row (eqIndex (rodIndex 2))) x = sqDist (nodeAt x 1) (nodeAt x 11) - x 62 := by
  rw [rowRod2]
  simp only [rowEval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Term.eval]
  change _ = (x 0 - x 20)^2 + (x 1 - x 21)^2 - x 62
  ring

private theorem curvatureRod2 (d : Coordinate → ℝ) :
    curvature (rodIndex 2) d = sqDist (vsub (nodeAt (exactRoot + extension d) 1) (sourceNode 1)) (vsub (nodeAt (exactRoot + extension d) 11) (sourceNode 11)) := by
  unfold curvature
  rw [rowRod2]
  norm_num [rowRem, Term.rem, sqDist, sqNorm, vsub, nodeAt, sourceNode,
    extension_index, Pi.add_apply, Fin.ext_iff]
  ring

private theorem rowRod3 : row (eqIndex (rodIndex 3)) =
    [.quadratic (1) 0 0, .quadratic (-2) 0 22, .quadratic (1) 1 1, .quadratic (-2) 1 23, .quadratic (1) 22 22, .quadratic (1) 23 23, .linear (-1) 62] := by native_decide

private theorem evalRod3 (x : Index → ℝ) :
    rowEval (row (eqIndex (rodIndex 3))) x = sqDist (nodeAt x 1) (nodeAt x 12) - x 62 := by
  rw [rowRod3]
  simp only [rowEval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Term.eval]
  change _ = (x 0 - x 22)^2 + (x 1 - x 23)^2 - x 62
  ring

private theorem curvatureRod3 (d : Coordinate → ℝ) :
    curvature (rodIndex 3) d = sqDist (vsub (nodeAt (exactRoot + extension d) 1) (sourceNode 1)) (vsub (nodeAt (exactRoot + extension d) 12) (sourceNode 12)) := by
  unfold curvature
  rw [rowRod3]
  norm_num [rowRem, Term.rem, sqDist, sqNorm, vsub, nodeAt, sourceNode,
    extension_index, Pi.add_apply, Fin.ext_iff]
  ring

private theorem rowRod4 : row (eqIndex (rodIndex 4)) =
    [.quadratic (1) 2 2, .quadratic (-2) 2 22, .quadratic (1) 3 3, .quadratic (-2) 3 23, .quadratic (1) 22 22, .quadratic (1) 23 23, .linear (-1) 62] := by native_decide

private theorem evalRod4 (x : Index → ℝ) :
    rowEval (row (eqIndex (rodIndex 4))) x = sqDist (nodeAt x 2) (nodeAt x 12) - x 62 := by
  rw [rowRod4]
  simp only [rowEval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Term.eval]
  change _ = (x 2 - x 22)^2 + (x 3 - x 23)^2 - x 62
  ring

private theorem curvatureRod4 (d : Coordinate → ℝ) :
    curvature (rodIndex 4) d = sqDist (vsub (nodeAt (exactRoot + extension d) 2) (sourceNode 2)) (vsub (nodeAt (exactRoot + extension d) 12) (sourceNode 12)) := by
  unfold curvature
  rw [rowRod4]
  norm_num [rowRem, Term.rem, sqDist, sqNorm, vsub, nodeAt, sourceNode,
    extension_index, Pi.add_apply, Fin.ext_iff]
  ring

private theorem rowRod5 : row (eqIndex (rodIndex 5)) =
    [.quadratic (1) 2 2, .quadratic (-2) 2 24, .quadratic (1) 3 3, .quadratic (-2) 3 25, .quadratic (1) 24 24, .quadratic (1) 25 25, .linear (-1) 62] := by native_decide

private theorem evalRod5 (x : Index → ℝ) :
    rowEval (row (eqIndex (rodIndex 5))) x = sqDist (nodeAt x 2) (nodeAt x 13) - x 62 := by
  rw [rowRod5]
  simp only [rowEval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Term.eval]
  change _ = (x 2 - x 24)^2 + (x 3 - x 25)^2 - x 62
  ring

private theorem curvatureRod5 (d : Coordinate → ℝ) :
    curvature (rodIndex 5) d = sqDist (vsub (nodeAt (exactRoot + extension d) 2) (sourceNode 2)) (vsub (nodeAt (exactRoot + extension d) 13) (sourceNode 13)) := by
  unfold curvature
  rw [rowRod5]
  norm_num [rowRem, Term.rem, sqDist, sqNorm, vsub, nodeAt, sourceNode,
    extension_index, Pi.add_apply, Fin.ext_iff]
  ring

private theorem rowRod6 : row (eqIndex (rodIndex 6)) =
    [.quadratic (1) 4 4, .quadratic (-2) 4 24, .quadratic (1) 5 5, .quadratic (-2) 5 25, .quadratic (1) 24 24, .quadratic (1) 25 25, .linear (-1) 62] := by native_decide

private theorem evalRod6 (x : Index → ℝ) :
    rowEval (row (eqIndex (rodIndex 6))) x = sqDist (nodeAt x 3) (nodeAt x 13) - x 62 := by
  rw [rowRod6]
  simp only [rowEval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Term.eval]
  change _ = (x 4 - x 24)^2 + (x 5 - x 25)^2 - x 62
  ring

private theorem curvatureRod6 (d : Coordinate → ℝ) :
    curvature (rodIndex 6) d = sqDist (vsub (nodeAt (exactRoot + extension d) 3) (sourceNode 3)) (vsub (nodeAt (exactRoot + extension d) 13) (sourceNode 13)) := by
  unfold curvature
  rw [rowRod6]
  norm_num [rowRem, Term.rem, sqDist, sqNorm, vsub, nodeAt, sourceNode,
    extension_index, Pi.add_apply, Fin.ext_iff]
  ring

private theorem rowRod7 : row (eqIndex (rodIndex 7)) =
    [.quadratic (1) 4 4, .quadratic (-2) 4 26, .quadratic (1) 5 5, .quadratic (-2) 5 27, .quadratic (1) 26 26, .quadratic (1) 27 27, .linear (-1) 62] := by native_decide

private theorem evalRod7 (x : Index → ℝ) :
    rowEval (row (eqIndex (rodIndex 7))) x = sqDist (nodeAt x 3) (nodeAt x 14) - x 62 := by
  rw [rowRod7]
  simp only [rowEval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Term.eval]
  change _ = (x 4 - x 26)^2 + (x 5 - x 27)^2 - x 62
  ring

private theorem curvatureRod7 (d : Coordinate → ℝ) :
    curvature (rodIndex 7) d = sqDist (vsub (nodeAt (exactRoot + extension d) 3) (sourceNode 3)) (vsub (nodeAt (exactRoot + extension d) 14) (sourceNode 14)) := by
  unfold curvature
  rw [rowRod7]
  norm_num [rowRem, Term.rem, sqDist, sqNorm, vsub, nodeAt, sourceNode,
    extension_index, Pi.add_apply, Fin.ext_iff]
  ring

private theorem rowRod8 : row (eqIndex (rodIndex 8)) =
    [.quadratic (1) 6 6, .quadratic (-2) 6 26, .quadratic (1) 7 7, .quadratic (-2) 7 27, .quadratic (1) 26 26, .quadratic (1) 27 27, .linear (-1) 62] := by native_decide

private theorem evalRod8 (x : Index → ℝ) :
    rowEval (row (eqIndex (rodIndex 8))) x = sqDist (nodeAt x 4) (nodeAt x 14) - x 62 := by
  rw [rowRod8]
  simp only [rowEval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Term.eval]
  change _ = (x 6 - x 26)^2 + (x 7 - x 27)^2 - x 62
  ring

private theorem curvatureRod8 (d : Coordinate → ℝ) :
    curvature (rodIndex 8) d = sqDist (vsub (nodeAt (exactRoot + extension d) 4) (sourceNode 4)) (vsub (nodeAt (exactRoot + extension d) 14) (sourceNode 14)) := by
  unfold curvature
  rw [rowRod8]
  norm_num [rowRem, Term.rem, sqDist, sqNorm, vsub, nodeAt, sourceNode,
    extension_index, Pi.add_apply, Fin.ext_iff]
  ring

private theorem rowRod9 : row (eqIndex (rodIndex 9)) =
    [.quadratic (1) 6 6, .quadratic (-2) 6 28, .quadratic (1) 7 7, .quadratic (-2) 7 29, .quadratic (1) 28 28, .quadratic (1) 29 29, .linear (-1) 62] := by native_decide

private theorem evalRod9 (x : Index → ℝ) :
    rowEval (row (eqIndex (rodIndex 9))) x = sqDist (nodeAt x 4) (nodeAt x 15) - x 62 := by
  rw [rowRod9]
  simp only [rowEval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Term.eval]
  change _ = (x 6 - x 28)^2 + (x 7 - x 29)^2 - x 62
  ring

private theorem curvatureRod9 (d : Coordinate → ℝ) :
    curvature (rodIndex 9) d = sqDist (vsub (nodeAt (exactRoot + extension d) 4) (sourceNode 4)) (vsub (nodeAt (exactRoot + extension d) 15) (sourceNode 15)) := by
  unfold curvature
  rw [rowRod9]
  norm_num [rowRem, Term.rem, sqDist, sqNorm, vsub, nodeAt, sourceNode,
    extension_index, Pi.add_apply, Fin.ext_iff]
  ring

private theorem rowRod10 : row (eqIndex (rodIndex 10)) =
    [.quadratic (1) 8 8, .quadratic (-2) 8 28, .quadratic (1) 9 9, .quadratic (-2) 9 29, .quadratic (1) 28 28, .quadratic (1) 29 29, .linear (-1) 62] := by native_decide

private theorem evalRod10 (x : Index → ℝ) :
    rowEval (row (eqIndex (rodIndex 10))) x = sqDist (nodeAt x 5) (nodeAt x 15) - x 62 := by
  rw [rowRod10]
  simp only [rowEval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Term.eval]
  change _ = (x 8 - x 28)^2 + (x 9 - x 29)^2 - x 62
  ring

private theorem curvatureRod10 (d : Coordinate → ℝ) :
    curvature (rodIndex 10) d = sqDist (vsub (nodeAt (exactRoot + extension d) 5) (sourceNode 5)) (vsub (nodeAt (exactRoot + extension d) 15) (sourceNode 15)) := by
  unfold curvature
  rw [rowRod10]
  norm_num [rowRem, Term.rem, sqDist, sqNorm, vsub, nodeAt, sourceNode,
    extension_index, Pi.add_apply, Fin.ext_iff]
  ring

private theorem rowRod11 : row (eqIndex (rodIndex 11)) =
    [.quadratic (1) 8 8, .quadratic (-2) 8 30, .quadratic (1) 9 9, .quadratic (-2) 9 31, .quadratic (1) 30 30, .quadratic (1) 31 31, .linear (-1) 62] := by native_decide

private theorem evalRod11 (x : Index → ℝ) :
    rowEval (row (eqIndex (rodIndex 11))) x = sqDist (nodeAt x 5) (nodeAt x 16) - x 62 := by
  rw [rowRod11]
  simp only [rowEval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Term.eval]
  change _ = (x 8 - x 30)^2 + (x 9 - x 31)^2 - x 62
  ring

private theorem curvatureRod11 (d : Coordinate → ℝ) :
    curvature (rodIndex 11) d = sqDist (vsub (nodeAt (exactRoot + extension d) 5) (sourceNode 5)) (vsub (nodeAt (exactRoot + extension d) 16) (sourceNode 16)) := by
  unfold curvature
  rw [rowRod11]
  norm_num [rowRem, Term.rem, sqDist, sqNorm, vsub, nodeAt, sourceNode,
    extension_index, Pi.add_apply, Fin.ext_iff]
  ring

private theorem rowRod12 : row (eqIndex (rodIndex 12)) =
    [.quadratic (1) 10 10, .quadratic (-2) 10 30, .quadratic (1) 11 11, .quadratic (-2) 11 31, .quadratic (1) 30 30, .quadratic (1) 31 31, .linear (-1) 62] := by native_decide

private theorem evalRod12 (x : Index → ℝ) :
    rowEval (row (eqIndex (rodIndex 12))) x = sqDist (nodeAt x 6) (nodeAt x 16) - x 62 := by
  rw [rowRod12]
  simp only [rowEval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Term.eval]
  change _ = (x 10 - x 30)^2 + (x 11 - x 31)^2 - x 62
  ring

private theorem curvatureRod12 (d : Coordinate → ℝ) :
    curvature (rodIndex 12) d = sqDist (vsub (nodeAt (exactRoot + extension d) 6) (sourceNode 6)) (vsub (nodeAt (exactRoot + extension d) 16) (sourceNode 16)) := by
  unfold curvature
  rw [rowRod12]
  norm_num [rowRem, Term.rem, sqDist, sqNorm, vsub, nodeAt, sourceNode,
    extension_index, Pi.add_apply, Fin.ext_iff]
  ring

private theorem rowRod13 : row (eqIndex (rodIndex 13)) =
    [.quadratic (1) 10 10, .quadratic (-2) 10 32, .quadratic (1) 11 11, .quadratic (-2) 11 33, .quadratic (1) 32 32, .quadratic (1) 33 33, .linear (-1) 62] := by native_decide

private theorem evalRod13 (x : Index → ℝ) :
    rowEval (row (eqIndex (rodIndex 13))) x = sqDist (nodeAt x 6) (nodeAt x 17) - x 62 := by
  rw [rowRod13]
  simp only [rowEval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Term.eval]
  change _ = (x 10 - x 32)^2 + (x 11 - x 33)^2 - x 62
  ring

private theorem curvatureRod13 (d : Coordinate → ℝ) :
    curvature (rodIndex 13) d = sqDist (vsub (nodeAt (exactRoot + extension d) 6) (sourceNode 6)) (vsub (nodeAt (exactRoot + extension d) 17) (sourceNode 17)) := by
  unfold curvature
  rw [rowRod13]
  norm_num [rowRem, Term.rem, sqDist, sqNorm, vsub, nodeAt, sourceNode,
    extension_index, Pi.add_apply, Fin.ext_iff]
  ring

private theorem rowRod14 : row (eqIndex (rodIndex 14)) =
    [.quadratic (1) 12 12, .quadratic (-2) 12 32, .quadratic (1) 13 13, .quadratic (-2) 13 33, .quadratic (1) 32 32, .quadratic (1) 33 33, .linear (-1) 62] := by native_decide

private theorem evalRod14 (x : Index → ℝ) :
    rowEval (row (eqIndex (rodIndex 14))) x = sqDist (nodeAt x 7) (nodeAt x 17) - x 62 := by
  rw [rowRod14]
  simp only [rowEval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Term.eval]
  change _ = (x 12 - x 32)^2 + (x 13 - x 33)^2 - x 62
  ring

private theorem curvatureRod14 (d : Coordinate → ℝ) :
    curvature (rodIndex 14) d = sqDist (vsub (nodeAt (exactRoot + extension d) 7) (sourceNode 7)) (vsub (nodeAt (exactRoot + extension d) 17) (sourceNode 17)) := by
  unfold curvature
  rw [rowRod14]
  norm_num [rowRem, Term.rem, sqDist, sqNorm, vsub, nodeAt, sourceNode,
    extension_index, Pi.add_apply, Fin.ext_iff]
  ring

private theorem rowRod15 : row (eqIndex (rodIndex 15)) =
    [.quadratic (1) 12 12, .quadratic (-2) 12 34, .quadratic (1) 13 13, .quadratic (-2) 13 35, .quadratic (1) 34 34, .quadratic (1) 35 35, .linear (-1) 62] := by native_decide

private theorem evalRod15 (x : Index → ℝ) :
    rowEval (row (eqIndex (rodIndex 15))) x = sqDist (nodeAt x 7) (nodeAt x 18) - x 62 := by
  rw [rowRod15]
  simp only [rowEval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Term.eval]
  change _ = (x 12 - x 34)^2 + (x 13 - x 35)^2 - x 62
  ring

private theorem curvatureRod15 (d : Coordinate → ℝ) :
    curvature (rodIndex 15) d = sqDist (vsub (nodeAt (exactRoot + extension d) 7) (sourceNode 7)) (vsub (nodeAt (exactRoot + extension d) 18) (sourceNode 18)) := by
  unfold curvature
  rw [rowRod15]
  norm_num [rowRem, Term.rem, sqDist, sqNorm, vsub, nodeAt, sourceNode,
    extension_index, Pi.add_apply, Fin.ext_iff]
  ring

private theorem rowRod16 : row (eqIndex (rodIndex 16)) =
    [.quadratic (1) 14 14, .quadratic (-2) 14 34, .quadratic (1) 15 15, .quadratic (-2) 15 35, .quadratic (1) 34 34, .quadratic (1) 35 35, .linear (-1) 62] := by native_decide

private theorem evalRod16 (x : Index → ℝ) :
    rowEval (row (eqIndex (rodIndex 16))) x = sqDist (nodeAt x 8) (nodeAt x 18) - x 62 := by
  rw [rowRod16]
  simp only [rowEval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Term.eval]
  change _ = (x 14 - x 34)^2 + (x 15 - x 35)^2 - x 62
  ring

private theorem curvatureRod16 (d : Coordinate → ℝ) :
    curvature (rodIndex 16) d = sqDist (vsub (nodeAt (exactRoot + extension d) 8) (sourceNode 8)) (vsub (nodeAt (exactRoot + extension d) 18) (sourceNode 18)) := by
  unfold curvature
  rw [rowRod16]
  norm_num [rowRem, Term.rem, sqDist, sqNorm, vsub, nodeAt, sourceNode,
    extension_index, Pi.add_apply, Fin.ext_iff]
  ring

private theorem rowRod17 : row (eqIndex (rodIndex 17)) =
    [.quadratic (1) 14 14, .quadratic (-2) 14 36, .quadratic (1) 15 15, .quadratic (-2) 15 37, .quadratic (1) 36 36, .quadratic (1) 37 37, .linear (-1) 62] := by native_decide

private theorem evalRod17 (x : Index → ℝ) :
    rowEval (row (eqIndex (rodIndex 17))) x = sqDist (nodeAt x 8) (nodeAt x 19) - x 62 := by
  rw [rowRod17]
  simp only [rowEval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Term.eval]
  change _ = (x 14 - x 36)^2 + (x 15 - x 37)^2 - x 62
  ring

private theorem curvatureRod17 (d : Coordinate → ℝ) :
    curvature (rodIndex 17) d = sqDist (vsub (nodeAt (exactRoot + extension d) 8) (sourceNode 8)) (vsub (nodeAt (exactRoot + extension d) 19) (sourceNode 19)) := by
  unfold curvature
  rw [rowRod17]
  norm_num [rowRem, Term.rem, sqDist, sqNorm, vsub, nodeAt, sourceNode,
    extension_index, Pi.add_apply, Fin.ext_iff]
  ring

private theorem rowRod18 : row (eqIndex (rodIndex 18)) =
    [.quadratic (1) 16 16, .quadratic (-2) 16 36, .quadratic (1) 17 17, .quadratic (-2) 17 37, .quadratic (1) 36 36, .quadratic (1) 37 37, .linear (-1) 62] := by native_decide

private theorem evalRod18 (x : Index → ℝ) :
    rowEval (row (eqIndex (rodIndex 18))) x = sqDist (nodeAt x 9) (nodeAt x 19) - x 62 := by
  rw [rowRod18]
  simp only [rowEval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Term.eval]
  change _ = (x 16 - x 36)^2 + (x 17 - x 37)^2 - x 62
  ring

private theorem curvatureRod18 (d : Coordinate → ℝ) :
    curvature (rodIndex 18) d = sqDist (vsub (nodeAt (exactRoot + extension d) 9) (sourceNode 9)) (vsub (nodeAt (exactRoot + extension d) 19) (sourceNode 19)) := by
  unfold curvature
  rw [rowRod18]
  norm_num [rowRem, Term.rem, sqDist, sqNorm, vsub, nodeAt, sourceNode,
    extension_index, Pi.add_apply, Fin.ext_iff]
  ring

private theorem rowRod19 : row (eqIndex (rodIndex 19)) =
    [.quadratic (1) 16 16, .quadratic (-2) 16 18, .quadratic (1) 17 17, .quadratic (-2) 17 19, .quadratic (1) 18 18, .quadratic (1) 19 19, .linear (-1) 62] := by native_decide

private theorem evalRod19 (x : Index → ℝ) :
    rowEval (row (eqIndex (rodIndex 19))) x = sqDist (nodeAt x 9) (nodeAt x 10) - x 62 := by
  rw [rowRod19]
  simp only [rowEval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Term.eval]
  change _ = (x 16 - x 18)^2 + (x 17 - x 19)^2 - x 62
  ring

private theorem curvatureRod19 (d : Coordinate → ℝ) :
    curvature (rodIndex 19) d = sqDist (vsub (nodeAt (exactRoot + extension d) 9) (sourceNode 9)) (vsub (nodeAt (exactRoot + extension d) 10) (sourceNode 10)) := by
  unfold curvature
  rw [rowRod19]
  norm_num [rowRem, Term.rem, sqDist, sqNorm, vsub, nodeAt, sourceNode,
    extension_index, Pi.add_apply, Fin.ext_iff]
  ring

private theorem rowRod20 : row (eqIndex (rodIndex 20)) =
    [.quadratic (1) 18 18, .quadratic (-2) 18 44, .quadratic (1) 19 19, .quadratic (-2) 19 45, .quadratic (1) 44 44, .quadratic (1) 45 45, .linear (-1) 62] := by native_decide

private theorem evalRod20 (x : Index → ℝ) :
    rowEval (row (eqIndex (rodIndex 20))) x = sqDist (nodeAt x 23) (nodeAt x 10) - x 62 := by
  rw [rowRod20]
  simp only [rowEval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Term.eval]
  change _ = (x 44 - x 18)^2 + (x 45 - x 19)^2 - x 62
  ring

private theorem curvatureRod20 (d : Coordinate → ℝ) :
    curvature (rodIndex 20) d = sqDist (vsub (nodeAt (exactRoot + extension d) 23) (sourceNode 23)) (vsub (nodeAt (exactRoot + extension d) 10) (sourceNode 10)) := by
  unfold curvature
  rw [rowRod20]
  norm_num [rowRem, Term.rem, sqDist, sqNorm, vsub, nodeAt, sourceNode,
    extension_index, Pi.add_apply, Fin.ext_iff]
  ring

private theorem rowRod21 : row (eqIndex (rodIndex 21)) =
    [.quadratic (1) 38 38, .quadratic (-2) 38 44, .quadratic (1) 39 39, .quadratic (-2) 39 45, .quadratic (1) 44 44, .quadratic (1) 45 45, .linear (-1) 62] := by native_decide

private theorem evalRod21 (x : Index → ℝ) :
    rowEval (row (eqIndex (rodIndex 21))) x = sqDist (nodeAt x 23) (nodeAt x 20) - x 62 := by
  rw [rowRod21]
  simp only [rowEval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Term.eval]
  change _ = (x 44 - x 38)^2 + (x 45 - x 39)^2 - x 62
  ring

private theorem curvatureRod21 (d : Coordinate → ℝ) :
    curvature (rodIndex 21) d = sqDist (vsub (nodeAt (exactRoot + extension d) 23) (sourceNode 23)) (vsub (nodeAt (exactRoot + extension d) 20) (sourceNode 20)) := by
  unfold curvature
  rw [rowRod21]
  norm_num [rowRem, Term.rem, sqDist, sqNorm, vsub, nodeAt, sourceNode,
    extension_index, Pi.add_apply, Fin.ext_iff]
  ring

private theorem rowRod22 : row (eqIndex (rodIndex 22)) =
    [.quadratic (1) 42 42, .quadratic (-2) 42 44, .quadratic (1) 43 43, .quadratic (-2) 43 45, .quadratic (1) 44 44, .quadratic (1) 45 45, .linear (-1) 62] := by native_decide

private theorem evalRod22 (x : Index → ℝ) :
    rowEval (row (eqIndex (rodIndex 22))) x = sqDist (nodeAt x 23) (nodeAt x 22) - x 62 := by
  rw [rowRod22]
  simp only [rowEval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Term.eval]
  change _ = (x 44 - x 42)^2 + (x 45 - x 43)^2 - x 62
  ring

private theorem curvatureRod22 (d : Coordinate → ℝ) :
    curvature (rodIndex 22) d = sqDist (vsub (nodeAt (exactRoot + extension d) 23) (sourceNode 23)) (vsub (nodeAt (exactRoot + extension d) 22) (sourceNode 22)) := by
  unfold curvature
  rw [rowRod22]
  norm_num [rowRem, Term.rem, sqDist, sqNorm, vsub, nodeAt, sourceNode,
    extension_index, Pi.add_apply, Fin.ext_iff]
  ring

private theorem rowRod23 : row (eqIndex (rodIndex 23)) =
    [.quadratic (1) 20 20, .quadratic (-2) 20 46, .quadratic (1) 21 21, .quadratic (-2) 21 47, .quadratic (1) 46 46, .quadratic (1) 47 47, .linear (-1) 62] := by native_decide

private theorem evalRod23 (x : Index → ℝ) :
    rowEval (row (eqIndex (rodIndex 23))) x = sqDist (nodeAt x 24) (nodeAt x 11) - x 62 := by
  rw [rowRod23]
  simp only [rowEval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Term.eval]
  change _ = (x 46 - x 20)^2 + (x 47 - x 21)^2 - x 62
  ring

private theorem curvatureRod23 (d : Coordinate → ℝ) :
    curvature (rodIndex 23) d = sqDist (vsub (nodeAt (exactRoot + extension d) 24) (sourceNode 24)) (vsub (nodeAt (exactRoot + extension d) 11) (sourceNode 11)) := by
  unfold curvature
  rw [rowRod23]
  norm_num [rowRem, Term.rem, sqDist, sqNorm, vsub, nodeAt, sourceNode,
    extension_index, Pi.add_apply, Fin.ext_iff]
  ring

private theorem rowRod24 : row (eqIndex (rodIndex 24)) =
    [.quadratic (1) 22 22, .quadratic (-2) 22 46, .quadratic (1) 23 23, .quadratic (-2) 23 47, .quadratic (1) 46 46, .quadratic (1) 47 47, .linear (-1) 62] := by native_decide

private theorem evalRod24 (x : Index → ℝ) :
    rowEval (row (eqIndex (rodIndex 24))) x = sqDist (nodeAt x 24) (nodeAt x 12) - x 62 := by
  rw [rowRod24]
  simp only [rowEval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Term.eval]
  change _ = (x 46 - x 22)^2 + (x 47 - x 23)^2 - x 62
  ring

private theorem curvatureRod24 (d : Coordinate → ℝ) :
    curvature (rodIndex 24) d = sqDist (vsub (nodeAt (exactRoot + extension d) 24) (sourceNode 24)) (vsub (nodeAt (exactRoot + extension d) 12) (sourceNode 12)) := by
  unfold curvature
  rw [rowRod24]
  norm_num [rowRem, Term.rem, sqDist, sqNorm, vsub, nodeAt, sourceNode,
    extension_index, Pi.add_apply, Fin.ext_iff]
  ring

private theorem rowRod25 : row (eqIndex (rodIndex 25)) =
    [.quadratic (1) 38 38, .quadratic (-2) 38 46, .quadratic (1) 39 39, .quadratic (-2) 39 47, .quadratic (1) 46 46, .quadratic (1) 47 47, .linear (-1) 62] := by native_decide

private theorem evalRod25 (x : Index → ℝ) :
    rowEval (row (eqIndex (rodIndex 25))) x = sqDist (nodeAt x 24) (nodeAt x 20) - x 62 := by
  rw [rowRod25]
  simp only [rowEval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Term.eval]
  change _ = (x 46 - x 38)^2 + (x 47 - x 39)^2 - x 62
  ring

private theorem curvatureRod25 (d : Coordinate → ℝ) :
    curvature (rodIndex 25) d = sqDist (vsub (nodeAt (exactRoot + extension d) 24) (sourceNode 24)) (vsub (nodeAt (exactRoot + extension d) 20) (sourceNode 20)) := by
  unfold curvature
  rw [rowRod25]
  norm_num [rowRem, Term.rem, sqDist, sqNorm, vsub, nodeAt, sourceNode,
    extension_index, Pi.add_apply, Fin.ext_iff]
  ring

private theorem rowRod26 : row (eqIndex (rodIndex 26)) =
    [.quadratic (1) 24 24, .quadratic (-2) 24 48, .quadratic (1) 25 25, .quadratic (-2) 25 49, .quadratic (1) 48 48, .quadratic (1) 49 49, .linear (-1) 62] := by native_decide

private theorem evalRod26 (x : Index → ℝ) :
    rowEval (row (eqIndex (rodIndex 26))) x = sqDist (nodeAt x 25) (nodeAt x 13) - x 62 := by
  rw [rowRod26]
  simp only [rowEval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Term.eval]
  change _ = (x 48 - x 24)^2 + (x 49 - x 25)^2 - x 62
  ring

private theorem curvatureRod26 (d : Coordinate → ℝ) :
    curvature (rodIndex 26) d = sqDist (vsub (nodeAt (exactRoot + extension d) 25) (sourceNode 25)) (vsub (nodeAt (exactRoot + extension d) 13) (sourceNode 13)) := by
  unfold curvature
  rw [rowRod26]
  norm_num [rowRem, Term.rem, sqDist, sqNorm, vsub, nodeAt, sourceNode,
    extension_index, Pi.add_apply, Fin.ext_iff]
  ring

private theorem rowRod27 : row (eqIndex (rodIndex 27)) =
    [.quadratic (1) 26 26, .quadratic (-2) 26 48, .quadratic (1) 27 27, .quadratic (-2) 27 49, .quadratic (1) 48 48, .quadratic (1) 49 49, .linear (-1) 62] := by native_decide

private theorem evalRod27 (x : Index → ℝ) :
    rowEval (row (eqIndex (rodIndex 27))) x = sqDist (nodeAt x 25) (nodeAt x 14) - x 62 := by
  rw [rowRod27]
  simp only [rowEval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Term.eval]
  change _ = (x 48 - x 26)^2 + (x 49 - x 27)^2 - x 62
  ring

private theorem curvatureRod27 (d : Coordinate → ℝ) :
    curvature (rodIndex 27) d = sqDist (vsub (nodeAt (exactRoot + extension d) 25) (sourceNode 25)) (vsub (nodeAt (exactRoot + extension d) 14) (sourceNode 14)) := by
  unfold curvature
  rw [rowRod27]
  norm_num [rowRem, Term.rem, sqDist, sqNorm, vsub, nodeAt, sourceNode,
    extension_index, Pi.add_apply, Fin.ext_iff]
  ring

private theorem rowRod28 : row (eqIndex (rodIndex 28)) =
    [.quadratic (1) 40 40, .quadratic (-2) 40 48, .quadratic (1) 41 41, .quadratic (-2) 41 49, .quadratic (1) 48 48, .quadratic (1) 49 49, .linear (-1) 62] := by native_decide

private theorem evalRod28 (x : Index → ℝ) :
    rowEval (row (eqIndex (rodIndex 28))) x = sqDist (nodeAt x 25) (nodeAt x 21) - x 62 := by
  rw [rowRod28]
  simp only [rowEval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Term.eval]
  change _ = (x 48 - x 40)^2 + (x 49 - x 41)^2 - x 62
  ring

private theorem curvatureRod28 (d : Coordinate → ℝ) :
    curvature (rodIndex 28) d = sqDist (vsub (nodeAt (exactRoot + extension d) 25) (sourceNode 25)) (vsub (nodeAt (exactRoot + extension d) 21) (sourceNode 21)) := by
  unfold curvature
  rw [rowRod28]
  norm_num [rowRem, Term.rem, sqDist, sqNorm, vsub, nodeAt, sourceNode,
    extension_index, Pi.add_apply, Fin.ext_iff]
  ring

private theorem rowRod29 : row (eqIndex (rodIndex 29)) =
    [.quadratic (1) 24 24, .quadratic (-2) 24 50, .quadratic (1) 25 25, .quadratic (-2) 25 51, .quadratic (1) 50 50, .quadratic (1) 51 51, .linear (-1) 62] := by native_decide

private theorem evalRod29 (x : Index → ℝ) :
    rowEval (row (eqIndex (rodIndex 29))) x = sqDist (nodeAt x 26) (nodeAt x 13) - x 62 := by
  rw [rowRod29]
  simp only [rowEval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Term.eval]
  change _ = (x 50 - x 24)^2 + (x 51 - x 25)^2 - x 62
  ring

private theorem curvatureRod29 (d : Coordinate → ℝ) :
    curvature (rodIndex 29) d = sqDist (vsub (nodeAt (exactRoot + extension d) 26) (sourceNode 26)) (vsub (nodeAt (exactRoot + extension d) 13) (sourceNode 13)) := by
  unfold curvature
  rw [rowRod29]
  norm_num [rowRem, Term.rem, sqDist, sqNorm, vsub, nodeAt, sourceNode,
    extension_index, Pi.add_apply, Fin.ext_iff]
  ring

private theorem rowRod30 : row (eqIndex (rodIndex 30)) =
    [.quadratic (1) 38 38, .quadratic (-2) 38 50, .quadratic (1) 39 39, .quadratic (-2) 39 51, .quadratic (1) 50 50, .quadratic (1) 51 51, .linear (-1) 62] := by native_decide

private theorem evalRod30 (x : Index → ℝ) :
    rowEval (row (eqIndex (rodIndex 30))) x = sqDist (nodeAt x 26) (nodeAt x 20) - x 62 := by
  rw [rowRod30]
  simp only [rowEval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Term.eval]
  change _ = (x 50 - x 38)^2 + (x 51 - x 39)^2 - x 62
  ring

private theorem curvatureRod30 (d : Coordinate → ℝ) :
    curvature (rodIndex 30) d = sqDist (vsub (nodeAt (exactRoot + extension d) 26) (sourceNode 26)) (vsub (nodeAt (exactRoot + extension d) 20) (sourceNode 20)) := by
  unfold curvature
  rw [rowRod30]
  norm_num [rowRem, Term.rem, sqDist, sqNorm, vsub, nodeAt, sourceNode,
    extension_index, Pi.add_apply, Fin.ext_iff]
  ring

private theorem rowRod31 : row (eqIndex (rodIndex 31)) =
    [.quadratic (1) 40 40, .quadratic (-2) 40 50, .quadratic (1) 41 41, .quadratic (-2) 41 51, .quadratic (1) 50 50, .quadratic (1) 51 51, .linear (-1) 62] := by native_decide

private theorem evalRod31 (x : Index → ℝ) :
    rowEval (row (eqIndex (rodIndex 31))) x = sqDist (nodeAt x 26) (nodeAt x 21) - x 62 := by
  rw [rowRod31]
  simp only [rowEval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Term.eval]
  change _ = (x 50 - x 40)^2 + (x 51 - x 41)^2 - x 62
  ring

private theorem curvatureRod31 (d : Coordinate → ℝ) :
    curvature (rodIndex 31) d = sqDist (vsub (nodeAt (exactRoot + extension d) 26) (sourceNode 26)) (vsub (nodeAt (exactRoot + extension d) 21) (sourceNode 21)) := by
  unfold curvature
  rw [rowRod31]
  norm_num [rowRem, Term.rem, sqDist, sqNorm, vsub, nodeAt, sourceNode,
    extension_index, Pi.add_apply, Fin.ext_iff]
  ring

private theorem rowRod32 : row (eqIndex (rodIndex 32)) =
    [.quadratic (1) 26 26, .quadratic (-2) 26 52, .quadratic (1) 27 27, .quadratic (-2) 27 53, .quadratic (1) 52 52, .quadratic (1) 53 53, .linear (-1) 62] := by native_decide

private theorem evalRod32 (x : Index → ℝ) :
    rowEval (row (eqIndex (rodIndex 32))) x = sqDist (nodeAt x 27) (nodeAt x 14) - x 62 := by
  rw [rowRod32]
  simp only [rowEval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Term.eval]
  change _ = (x 52 - x 26)^2 + (x 53 - x 27)^2 - x 62
  ring

private theorem curvatureRod32 (d : Coordinate → ℝ) :
    curvature (rodIndex 32) d = sqDist (vsub (nodeAt (exactRoot + extension d) 27) (sourceNode 27)) (vsub (nodeAt (exactRoot + extension d) 14) (sourceNode 14)) := by
  unfold curvature
  rw [rowRod32]
  norm_num [rowRem, Term.rem, sqDist, sqNorm, vsub, nodeAt, sourceNode,
    extension_index, Pi.add_apply, Fin.ext_iff]
  ring

private theorem rowRod33 : row (eqIndex (rodIndex 33)) =
    [.quadratic (1) 28 28, .quadratic (-2) 28 52, .quadratic (1) 29 29, .quadratic (-2) 29 53, .quadratic (1) 52 52, .quadratic (1) 53 53, .linear (-1) 62] := by native_decide

private theorem evalRod33 (x : Index → ℝ) :
    rowEval (row (eqIndex (rodIndex 33))) x = sqDist (nodeAt x 27) (nodeAt x 15) - x 62 := by
  rw [rowRod33]
  simp only [rowEval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Term.eval]
  change _ = (x 52 - x 28)^2 + (x 53 - x 29)^2 - x 62
  ring

private theorem curvatureRod33 (d : Coordinate → ℝ) :
    curvature (rodIndex 33) d = sqDist (vsub (nodeAt (exactRoot + extension d) 27) (sourceNode 27)) (vsub (nodeAt (exactRoot + extension d) 15) (sourceNode 15)) := by
  unfold curvature
  rw [rowRod33]
  norm_num [rowRem, Term.rem, sqDist, sqNorm, vsub, nodeAt, sourceNode,
    extension_index, Pi.add_apply, Fin.ext_iff]
  ring

private theorem rowRod34 : row (eqIndex (rodIndex 34)) =
    [.quadratic (1) 40 40, .quadratic (-2) 40 52, .quadratic (1) 41 41, .quadratic (-2) 41 53, .quadratic (1) 52 52, .quadratic (1) 53 53, .linear (-1) 62] := by native_decide

private theorem evalRod34 (x : Index → ℝ) :
    rowEval (row (eqIndex (rodIndex 34))) x = sqDist (nodeAt x 27) (nodeAt x 21) - x 62 := by
  rw [rowRod34]
  simp only [rowEval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Term.eval]
  change _ = (x 52 - x 40)^2 + (x 53 - x 41)^2 - x 62
  ring

private theorem curvatureRod34 (d : Coordinate → ℝ) :
    curvature (rodIndex 34) d = sqDist (vsub (nodeAt (exactRoot + extension d) 27) (sourceNode 27)) (vsub (nodeAt (exactRoot + extension d) 21) (sourceNode 21)) := by
  unfold curvature
  rw [rowRod34]
  norm_num [rowRem, Term.rem, sqDist, sqNorm, vsub, nodeAt, sourceNode,
    extension_index, Pi.add_apply, Fin.ext_iff]
  ring

private theorem rowRod35 : row (eqIndex (rodIndex 35)) =
    [.quadratic (1) 28 28, .quadratic (-2) 28 54, .quadratic (1) 29 29, .quadratic (-2) 29 55, .quadratic (1) 54 54, .quadratic (1) 55 55, .linear (-1) 62] := by native_decide

private theorem evalRod35 (x : Index → ℝ) :
    rowEval (row (eqIndex (rodIndex 35))) x = sqDist (nodeAt x 28) (nodeAt x 15) - x 62 := by
  rw [rowRod35]
  simp only [rowEval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Term.eval]
  change _ = (x 54 - x 28)^2 + (x 55 - x 29)^2 - x 62
  ring

private theorem curvatureRod35 (d : Coordinate → ℝ) :
    curvature (rodIndex 35) d = sqDist (vsub (nodeAt (exactRoot + extension d) 28) (sourceNode 28)) (vsub (nodeAt (exactRoot + extension d) 15) (sourceNode 15)) := by
  unfold curvature
  rw [rowRod35]
  norm_num [rowRem, Term.rem, sqDist, sqNorm, vsub, nodeAt, sourceNode,
    extension_index, Pi.add_apply, Fin.ext_iff]
  ring

private theorem rowRod36 : row (eqIndex (rodIndex 36)) =
    [.quadratic (1) 30 30, .quadratic (-2) 30 54, .quadratic (1) 31 31, .quadratic (-2) 31 55, .quadratic (1) 54 54, .quadratic (1) 55 55, .linear (-1) 62] := by native_decide

private theorem evalRod36 (x : Index → ℝ) :
    rowEval (row (eqIndex (rodIndex 36))) x = sqDist (nodeAt x 28) (nodeAt x 16) - x 62 := by
  rw [rowRod36]
  simp only [rowEval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Term.eval]
  change _ = (x 54 - x 30)^2 + (x 55 - x 31)^2 - x 62
  ring

private theorem curvatureRod36 (d : Coordinate → ℝ) :
    curvature (rodIndex 36) d = sqDist (vsub (nodeAt (exactRoot + extension d) 28) (sourceNode 28)) (vsub (nodeAt (exactRoot + extension d) 16) (sourceNode 16)) := by
  unfold curvature
  rw [rowRod36]
  norm_num [rowRem, Term.rem, sqDist, sqNorm, vsub, nodeAt, sourceNode,
    extension_index, Pi.add_apply, Fin.ext_iff]
  ring

private theorem rowRod37 : row (eqIndex (rodIndex 37)) =
    [.quadratic (1) 40 40, .quadratic (-2) 40 54, .quadratic (1) 41 41, .quadratic (-2) 41 55, .quadratic (1) 54 54, .quadratic (1) 55 55, .linear (-1) 62] := by native_decide

private theorem evalRod37 (x : Index → ℝ) :
    rowEval (row (eqIndex (rodIndex 37))) x = sqDist (nodeAt x 28) (nodeAt x 21) - x 62 := by
  rw [rowRod37]
  simp only [rowEval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Term.eval]
  change _ = (x 54 - x 40)^2 + (x 55 - x 41)^2 - x 62
  ring

private theorem curvatureRod37 (d : Coordinate → ℝ) :
    curvature (rodIndex 37) d = sqDist (vsub (nodeAt (exactRoot + extension d) 28) (sourceNode 28)) (vsub (nodeAt (exactRoot + extension d) 21) (sourceNode 21)) := by
  unfold curvature
  rw [rowRod37]
  norm_num [rowRem, Term.rem, sqDist, sqNorm, vsub, nodeAt, sourceNode,
    extension_index, Pi.add_apply, Fin.ext_iff]
  ring

private theorem rowRod38 : row (eqIndex (rodIndex 38)) =
    [.quadratic (1) 30 30, .quadratic (-2) 30 56, .quadratic (1) 31 31, .quadratic (-2) 31 57, .quadratic (1) 56 56, .quadratic (1) 57 57, .linear (-1) 62] := by native_decide

private theorem evalRod38 (x : Index → ℝ) :
    rowEval (row (eqIndex (rodIndex 38))) x = sqDist (nodeAt x 29) (nodeAt x 16) - x 62 := by
  rw [rowRod38]
  simp only [rowEval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Term.eval]
  change _ = (x 56 - x 30)^2 + (x 57 - x 31)^2 - x 62
  ring

private theorem curvatureRod38 (d : Coordinate → ℝ) :
    curvature (rodIndex 38) d = sqDist (vsub (nodeAt (exactRoot + extension d) 29) (sourceNode 29)) (vsub (nodeAt (exactRoot + extension d) 16) (sourceNode 16)) := by
  unfold curvature
  rw [rowRod38]
  norm_num [rowRem, Term.rem, sqDist, sqNorm, vsub, nodeAt, sourceNode,
    extension_index, Pi.add_apply, Fin.ext_iff]
  ring

private theorem rowRod39 : row (eqIndex (rodIndex 39)) =
    [.quadratic (1) 32 32, .quadratic (-2) 32 56, .quadratic (1) 33 33, .quadratic (-2) 33 57, .quadratic (1) 56 56, .quadratic (1) 57 57, .linear (-1) 62] := by native_decide

private theorem evalRod39 (x : Index → ℝ) :
    rowEval (row (eqIndex (rodIndex 39))) x = sqDist (nodeAt x 29) (nodeAt x 17) - x 62 := by
  rw [rowRod39]
  simp only [rowEval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Term.eval]
  change _ = (x 56 - x 32)^2 + (x 57 - x 33)^2 - x 62
  ring

private theorem curvatureRod39 (d : Coordinate → ℝ) :
    curvature (rodIndex 39) d = sqDist (vsub (nodeAt (exactRoot + extension d) 29) (sourceNode 29)) (vsub (nodeAt (exactRoot + extension d) 17) (sourceNode 17)) := by
  unfold curvature
  rw [rowRod39]
  norm_num [rowRem, Term.rem, sqDist, sqNorm, vsub, nodeAt, sourceNode,
    extension_index, Pi.add_apply, Fin.ext_iff]
  ring

private theorem rowRod40 : row (eqIndex (rodIndex 40)) =
    [.quadratic (1) 40 40, .quadratic (-2) 40 56, .quadratic (1) 41 41, .quadratic (-2) 41 57, .quadratic (1) 56 56, .quadratic (1) 57 57, .linear (-1) 62] := by native_decide

private theorem evalRod40 (x : Index → ℝ) :
    rowEval (row (eqIndex (rodIndex 40))) x = sqDist (nodeAt x 29) (nodeAt x 21) - x 62 := by
  rw [rowRod40]
  simp only [rowEval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Term.eval]
  change _ = (x 56 - x 40)^2 + (x 57 - x 41)^2 - x 62
  ring

private theorem curvatureRod40 (d : Coordinate → ℝ) :
    curvature (rodIndex 40) d = sqDist (vsub (nodeAt (exactRoot + extension d) 29) (sourceNode 29)) (vsub (nodeAt (exactRoot + extension d) 21) (sourceNode 21)) := by
  unfold curvature
  rw [rowRod40]
  norm_num [rowRem, Term.rem, sqDist, sqNorm, vsub, nodeAt, sourceNode,
    extension_index, Pi.add_apply, Fin.ext_iff]
  ring

private theorem rowRod41 : row (eqIndex (rodIndex 41)) =
    [.quadratic (1) 32 32, .quadratic (-2) 32 58, .quadratic (1) 33 33, .quadratic (-2) 33 59, .quadratic (1) 58 58, .quadratic (1) 59 59, .linear (-1) 62] := by native_decide

private theorem evalRod41 (x : Index → ℝ) :
    rowEval (row (eqIndex (rodIndex 41))) x = sqDist (nodeAt x 30) (nodeAt x 17) - x 62 := by
  rw [rowRod41]
  simp only [rowEval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Term.eval]
  change _ = (x 58 - x 32)^2 + (x 59 - x 33)^2 - x 62
  ring

private theorem curvatureRod41 (d : Coordinate → ℝ) :
    curvature (rodIndex 41) d = sqDist (vsub (nodeAt (exactRoot + extension d) 30) (sourceNode 30)) (vsub (nodeAt (exactRoot + extension d) 17) (sourceNode 17)) := by
  unfold curvature
  rw [rowRod41]
  norm_num [rowRem, Term.rem, sqDist, sqNorm, vsub, nodeAt, sourceNode,
    extension_index, Pi.add_apply, Fin.ext_iff]
  ring

private theorem rowRod42 : row (eqIndex (rodIndex 42)) =
    [.quadratic (1) 40 40, .quadratic (-2) 40 58, .quadratic (1) 41 41, .quadratic (-2) 41 59, .quadratic (1) 58 58, .quadratic (1) 59 59, .linear (-1) 62] := by native_decide

private theorem evalRod42 (x : Index → ℝ) :
    rowEval (row (eqIndex (rodIndex 42))) x = sqDist (nodeAt x 30) (nodeAt x 21) - x 62 := by
  rw [rowRod42]
  simp only [rowEval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Term.eval]
  change _ = (x 58 - x 40)^2 + (x 59 - x 41)^2 - x 62
  ring

private theorem curvatureRod42 (d : Coordinate → ℝ) :
    curvature (rodIndex 42) d = sqDist (vsub (nodeAt (exactRoot + extension d) 30) (sourceNode 30)) (vsub (nodeAt (exactRoot + extension d) 21) (sourceNode 21)) := by
  unfold curvature
  rw [rowRod42]
  norm_num [rowRem, Term.rem, sqDist, sqNorm, vsub, nodeAt, sourceNode,
    extension_index, Pi.add_apply, Fin.ext_iff]
  ring

private theorem rowRod43 : row (eqIndex (rodIndex 43)) =
    [.quadratic (1) 42 42, .quadratic (-2) 42 58, .quadratic (1) 43 43, .quadratic (-2) 43 59, .quadratic (1) 58 58, .quadratic (1) 59 59, .linear (-1) 62] := by native_decide

private theorem evalRod43 (x : Index → ℝ) :
    rowEval (row (eqIndex (rodIndex 43))) x = sqDist (nodeAt x 30) (nodeAt x 22) - x 62 := by
  rw [rowRod43]
  simp only [rowEval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Term.eval]
  change _ = (x 58 - x 42)^2 + (x 59 - x 43)^2 - x 62
  ring

private theorem curvatureRod43 (d : Coordinate → ℝ) :
    curvature (rodIndex 43) d = sqDist (vsub (nodeAt (exactRoot + extension d) 30) (sourceNode 30)) (vsub (nodeAt (exactRoot + extension d) 22) (sourceNode 22)) := by
  unfold curvature
  rw [rowRod43]
  norm_num [rowRem, Term.rem, sqDist, sqNorm, vsub, nodeAt, sourceNode,
    extension_index, Pi.add_apply, Fin.ext_iff]
  ring

private theorem rowRod44 : row (eqIndex (rodIndex 44)) =
    [.quadratic (1) 34 34, .quadratic (-2) 34 60, .quadratic (1) 35 35, .quadratic (-2) 35 61, .quadratic (1) 60 60, .quadratic (1) 61 61, .linear (-1) 62] := by native_decide

private theorem evalRod44 (x : Index → ℝ) :
    rowEval (row (eqIndex (rodIndex 44))) x = sqDist (nodeAt x 31) (nodeAt x 18) - x 62 := by
  rw [rowRod44]
  simp only [rowEval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Term.eval]
  change _ = (x 60 - x 34)^2 + (x 61 - x 35)^2 - x 62
  ring

private theorem curvatureRod44 (d : Coordinate → ℝ) :
    curvature (rodIndex 44) d = sqDist (vsub (nodeAt (exactRoot + extension d) 31) (sourceNode 31)) (vsub (nodeAt (exactRoot + extension d) 18) (sourceNode 18)) := by
  unfold curvature
  rw [rowRod44]
  norm_num [rowRem, Term.rem, sqDist, sqNorm, vsub, nodeAt, sourceNode,
    extension_index, Pi.add_apply, Fin.ext_iff]
  ring

private theorem rowRod45 : row (eqIndex (rodIndex 45)) =
    [.quadratic (1) 36 36, .quadratic (-2) 36 60, .quadratic (1) 37 37, .quadratic (-2) 37 61, .quadratic (1) 60 60, .quadratic (1) 61 61, .linear (-1) 62] := by native_decide

private theorem evalRod45 (x : Index → ℝ) :
    rowEval (row (eqIndex (rodIndex 45))) x = sqDist (nodeAt x 31) (nodeAt x 19) - x 62 := by
  rw [rowRod45]
  simp only [rowEval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Term.eval]
  change _ = (x 60 - x 36)^2 + (x 61 - x 37)^2 - x 62
  ring

private theorem curvatureRod45 (d : Coordinate → ℝ) :
    curvature (rodIndex 45) d = sqDist (vsub (nodeAt (exactRoot + extension d) 31) (sourceNode 31)) (vsub (nodeAt (exactRoot + extension d) 19) (sourceNode 19)) := by
  unfold curvature
  rw [rowRod45]
  norm_num [rowRem, Term.rem, sqDist, sqNorm, vsub, nodeAt, sourceNode,
    extension_index, Pi.add_apply, Fin.ext_iff]
  ring

private theorem rowRod46 : row (eqIndex (rodIndex 46)) =
    [.quadratic (1) 42 42, .quadratic (-2) 42 60, .quadratic (1) 43 43, .quadratic (-2) 43 61, .quadratic (1) 60 60, .quadratic (1) 61 61, .linear (-1) 62] := by native_decide

private theorem evalRod46 (x : Index → ℝ) :
    rowEval (row (eqIndex (rodIndex 46))) x = sqDist (nodeAt x 31) (nodeAt x 22) - x 62 := by
  rw [rowRod46]
  simp only [rowEval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Term.eval]
  change _ = (x 60 - x 42)^2 + (x 61 - x 43)^2 - x 62
  ring

private theorem curvatureRod46 (d : Coordinate → ℝ) :
    curvature (rodIndex 46) d = sqDist (vsub (nodeAt (exactRoot + extension d) 31) (sourceNode 31)) (vsub (nodeAt (exactRoot + extension d) 22) (sourceNode 22)) := by
  unfold curvature
  rw [rowRod46]
  norm_num [rowRem, Term.rem, sqDist, sqNorm, vsub, nodeAt, sourceNode,
    extension_index, Pi.add_apply, Fin.ext_iff]
  ring

private theorem rowAnchor0 : row (eqIndex (circleIndex 0)) =
    [.constant (-1), .quadratic (1) 0 0, .quadratic (1) 1 1] := by native_decide

private theorem evalAnchor0 (x : Index → ℝ) :
    rowEval (row (eqIndex (circleIndex 0))) x = sqNorm (nodeAt x 1) - 1 := by
  rw [rowAnchor0]
  simp only [rowEval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Term.eval]
  change _ = (x 0)^2 + (x 1)^2 - 1
  ring

private theorem curvatureAnchor0 (d : Coordinate → ℝ) :
    curvature (circleIndex 0) d = sqNorm (vsub (nodeAt (exactRoot + extension d) 1) (sourceNode 1)) := by
  unfold curvature
  rw [rowAnchor0]
  norm_num [rowRem, Term.rem, sqDist, sqNorm, vsub, nodeAt, sourceNode,
    extension_index, Pi.add_apply, Fin.ext_iff]
  ring

private theorem rowAnchor1 : row (eqIndex (circleIndex 1)) =
    [.constant (-1), .quadratic (1) 2 2, .quadratic (1) 3 3] := by native_decide

private theorem evalAnchor1 (x : Index → ℝ) :
    rowEval (row (eqIndex (circleIndex 1))) x = sqNorm (nodeAt x 2) - 1 := by
  rw [rowAnchor1]
  simp only [rowEval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Term.eval]
  change _ = (x 2)^2 + (x 3)^2 - 1
  ring

private theorem curvatureAnchor1 (d : Coordinate → ℝ) :
    curvature (circleIndex 1) d = sqNorm (vsub (nodeAt (exactRoot + extension d) 2) (sourceNode 2)) := by
  unfold curvature
  rw [rowAnchor1]
  norm_num [rowRem, Term.rem, sqDist, sqNorm, vsub, nodeAt, sourceNode,
    extension_index, Pi.add_apply, Fin.ext_iff]
  ring

private theorem rowAnchor2 : row (eqIndex (circleIndex 2)) =
    [.constant (-1), .quadratic (1) 4 4, .quadratic (1) 5 5] := by native_decide

private theorem evalAnchor2 (x : Index → ℝ) :
    rowEval (row (eqIndex (circleIndex 2))) x = sqNorm (nodeAt x 3) - 1 := by
  rw [rowAnchor2]
  simp only [rowEval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Term.eval]
  change _ = (x 4)^2 + (x 5)^2 - 1
  ring

private theorem curvatureAnchor2 (d : Coordinate → ℝ) :
    curvature (circleIndex 2) d = sqNorm (vsub (nodeAt (exactRoot + extension d) 3) (sourceNode 3)) := by
  unfold curvature
  rw [rowAnchor2]
  norm_num [rowRem, Term.rem, sqDist, sqNorm, vsub, nodeAt, sourceNode,
    extension_index, Pi.add_apply, Fin.ext_iff]
  ring

private theorem rowAnchor3 : row (eqIndex (circleIndex 3)) =
    [.constant (-1), .quadratic (1) 6 6, .quadratic (1) 7 7] := by native_decide

private theorem evalAnchor3 (x : Index → ℝ) :
    rowEval (row (eqIndex (circleIndex 3))) x = sqNorm (nodeAt x 4) - 1 := by
  rw [rowAnchor3]
  simp only [rowEval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Term.eval]
  change _ = (x 6)^2 + (x 7)^2 - 1
  ring

private theorem curvatureAnchor3 (d : Coordinate → ℝ) :
    curvature (circleIndex 3) d = sqNorm (vsub (nodeAt (exactRoot + extension d) 4) (sourceNode 4)) := by
  unfold curvature
  rw [rowAnchor3]
  norm_num [rowRem, Term.rem, sqDist, sqNorm, vsub, nodeAt, sourceNode,
    extension_index, Pi.add_apply, Fin.ext_iff]
  ring

private theorem rowAnchor4 : row (eqIndex (circleIndex 4)) =
    [.constant (-1), .quadratic (1) 8 8, .quadratic (1) 9 9] := by native_decide

private theorem evalAnchor4 (x : Index → ℝ) :
    rowEval (row (eqIndex (circleIndex 4))) x = sqNorm (nodeAt x 5) - 1 := by
  rw [rowAnchor4]
  simp only [rowEval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Term.eval]
  change _ = (x 8)^2 + (x 9)^2 - 1
  ring

private theorem curvatureAnchor4 (d : Coordinate → ℝ) :
    curvature (circleIndex 4) d = sqNorm (vsub (nodeAt (exactRoot + extension d) 5) (sourceNode 5)) := by
  unfold curvature
  rw [rowAnchor4]
  norm_num [rowRem, Term.rem, sqDist, sqNorm, vsub, nodeAt, sourceNode,
    extension_index, Pi.add_apply, Fin.ext_iff]
  ring

private theorem rowAnchor5 : row (eqIndex (circleIndex 5)) =
    [.constant (-1), .quadratic (1) 10 10, .quadratic (1) 11 11] := by native_decide

private theorem evalAnchor5 (x : Index → ℝ) :
    rowEval (row (eqIndex (circleIndex 5))) x = sqNorm (nodeAt x 6) - 1 := by
  rw [rowAnchor5]
  simp only [rowEval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Term.eval]
  change _ = (x 10)^2 + (x 11)^2 - 1
  ring

private theorem curvatureAnchor5 (d : Coordinate → ℝ) :
    curvature (circleIndex 5) d = sqNorm (vsub (nodeAt (exactRoot + extension d) 6) (sourceNode 6)) := by
  unfold curvature
  rw [rowAnchor5]
  norm_num [rowRem, Term.rem, sqDist, sqNorm, vsub, nodeAt, sourceNode,
    extension_index, Pi.add_apply, Fin.ext_iff]
  ring

private theorem rowAnchor6 : row (eqIndex (circleIndex 6)) =
    [.constant (-1), .quadratic (1) 12 12, .quadratic (1) 13 13] := by native_decide

private theorem evalAnchor6 (x : Index → ℝ) :
    rowEval (row (eqIndex (circleIndex 6))) x = sqNorm (nodeAt x 7) - 1 := by
  rw [rowAnchor6]
  simp only [rowEval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Term.eval]
  change _ = (x 12)^2 + (x 13)^2 - 1
  ring

private theorem curvatureAnchor6 (d : Coordinate → ℝ) :
    curvature (circleIndex 6) d = sqNorm (vsub (nodeAt (exactRoot + extension d) 7) (sourceNode 7)) := by
  unfold curvature
  rw [rowAnchor6]
  norm_num [rowRem, Term.rem, sqDist, sqNorm, vsub, nodeAt, sourceNode,
    extension_index, Pi.add_apply, Fin.ext_iff]
  ring

private theorem rowAnchor7 : row (eqIndex (circleIndex 7)) =
    [.constant (-1), .quadratic (1) 14 14, .quadratic (1) 15 15] := by native_decide

private theorem evalAnchor7 (x : Index → ℝ) :
    rowEval (row (eqIndex (circleIndex 7))) x = sqNorm (nodeAt x 8) - 1 := by
  rw [rowAnchor7]
  simp only [rowEval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Term.eval]
  change _ = (x 14)^2 + (x 15)^2 - 1
  ring

private theorem curvatureAnchor7 (d : Coordinate → ℝ) :
    curvature (circleIndex 7) d = sqNorm (vsub (nodeAt (exactRoot + extension d) 8) (sourceNode 8)) := by
  unfold curvature
  rw [rowAnchor7]
  norm_num [rowRem, Term.rem, sqDist, sqNorm, vsub, nodeAt, sourceNode,
    extension_index, Pi.add_apply, Fin.ext_iff]
  ring

private theorem rowAnchor8 : row (eqIndex (circleIndex 8)) =
    [.constant (-1), .quadratic (1) 16 16, .quadratic (1) 17 17] := by native_decide

private theorem evalAnchor8 (x : Index → ℝ) :
    rowEval (row (eqIndex (circleIndex 8))) x = sqNorm (nodeAt x 9) - 1 := by
  rw [rowAnchor8]
  simp only [rowEval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Term.eval]
  change _ = (x 16)^2 + (x 17)^2 - 1
  ring

private theorem curvatureAnchor8 (d : Coordinate → ℝ) :
    curvature (circleIndex 8) d = sqNorm (vsub (nodeAt (exactRoot + extension d) 9) (sourceNode 9)) := by
  unfold curvature
  rw [rowAnchor8]
  norm_num [rowRem, Term.rem, sqDist, sqNorm, vsub, nodeAt, sourceNode,
    extension_index, Pi.add_apply, Fin.ext_iff]
  ring

theorem eval_rod (e : Rod) (x : Index → ℝ) :
    rowEval (row (eqIndex (rodIndex e))) x = sqDist (nodeAt x (rod e).1) (nodeAt x (rod e).2) - x 62 := by
  fin_cases e
  · exact evalRod0 x
  · exact evalRod1 x
  · exact evalRod2 x
  · exact evalRod3 x
  · exact evalRod4 x
  · exact evalRod5 x
  · exact evalRod6 x
  · exact evalRod7 x
  · exact evalRod8 x
  · exact evalRod9 x
  · exact evalRod10 x
  · exact evalRod11 x
  · exact evalRod12 x
  · exact evalRod13 x
  · exact evalRod14 x
  · exact evalRod15 x
  · exact evalRod16 x
  · exact evalRod17 x
  · exact evalRod18 x
  · exact evalRod19 x
  · exact evalRod20 x
  · exact evalRod21 x
  · exact evalRod22 x
  · exact evalRod23 x
  · exact evalRod24 x
  · exact evalRod25 x
  · exact evalRod26 x
  · exact evalRod27 x
  · exact evalRod28 x
  · exact evalRod29 x
  · exact evalRod30 x
  · exact evalRod31 x
  · exact evalRod32 x
  · exact evalRod33 x
  · exact evalRod34 x
  · exact evalRod35 x
  · exact evalRod36 x
  · exact evalRod37 x
  · exact evalRod38 x
  · exact evalRod39 x
  · exact evalRod40 x
  · exact evalRod41 x
  · exact evalRod42 x
  · exact evalRod43 x
  · exact evalRod44 x
  · exact evalRod45 x
  · exact evalRod46 x

theorem eval_anchor (i : Anchor) (x : Index → ℝ) :
    rowEval (row (eqIndex (circleIndex i))) x = sqNorm (nodeAt x (anchor i)) - 1 := by
  fin_cases i
  · exact evalAnchor0 x
  · exact evalAnchor1 x
  · exact evalAnchor2 x
  · exact evalAnchor3 x
  · exact evalAnchor4 x
  · exact evalAnchor5 x
  · exact evalAnchor6 x
  · exact evalAnchor7 x
  · exact evalAnchor8 x

theorem curvature_rod (e : Rod) (d : Coordinate → ℝ) :
    curvature (rodIndex e) d = Energy.Graph.AnchorIsolation.rodVariation rod sourceNode (nodeAt (exactRoot+extension d)) e := by
  fin_cases e
  · exact curvatureRod0 d
  · exact curvatureRod1 d
  · exact curvatureRod2 d
  · exact curvatureRod3 d
  · exact curvatureRod4 d
  · exact curvatureRod5 d
  · exact curvatureRod6 d
  · exact curvatureRod7 d
  · exact curvatureRod8 d
  · exact curvatureRod9 d
  · exact curvatureRod10 d
  · exact curvatureRod11 d
  · exact curvatureRod12 d
  · exact curvatureRod13 d
  · exact curvatureRod14 d
  · exact curvatureRod15 d
  · exact curvatureRod16 d
  · exact curvatureRod17 d
  · exact curvatureRod18 d
  · exact curvatureRod19 d
  · exact curvatureRod20 d
  · exact curvatureRod21 d
  · exact curvatureRod22 d
  · exact curvatureRod23 d
  · exact curvatureRod24 d
  · exact curvatureRod25 d
  · exact curvatureRod26 d
  · exact curvatureRod27 d
  · exact curvatureRod28 d
  · exact curvatureRod29 d
  · exact curvatureRod30 d
  · exact curvatureRod31 d
  · exact curvatureRod32 d
  · exact curvatureRod33 d
  · exact curvatureRod34 d
  · exact curvatureRod35 d
  · exact curvatureRod36 d
  · exact curvatureRod37 d
  · exact curvatureRod38 d
  · exact curvatureRod39 d
  · exact curvatureRod40 d
  · exact curvatureRod41 d
  · exact curvatureRod42 d
  · exact curvatureRod43 d
  · exact curvatureRod44 d
  · exact curvatureRod45 d
  · exact curvatureRod46 d

theorem curvature_anchor (i : Anchor) (d : Coordinate → ℝ) :
    curvature (circleIndex i) d = Energy.Graph.AnchorIsolation.anchorVariation anchor sourceNode (nodeAt (exactRoot+extension d)) i := by
  fin_cases i
  · exact curvatureAnchor0 d
  · exact curvatureAnchor1 d
  · exact curvatureAnchor2 d
  · exact curvatureAnchor3 d
  · exact curvatureAnchor4 d
  · exact curvatureAnchor5 d
  · exact curvatureAnchor6 d
  · exact curvatureAnchor7 d
  · exact curvatureAnchor8 d

end DiskCovering.N13.Root.AnchorMatrix
