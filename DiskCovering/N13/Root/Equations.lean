module

public import DiskCovering.N13.Root.RadiusBounds
meta import DiskCovering.N13.Root.Checker
meta import DiskCovering.N13.Root.Input
meta import DiskCovering.N13.Root.Polynomial
meta import DiskCovering.N13.Root.RadiusBounds

@[expose] public section

namespace DiskCovering.N13.Root
open Geometry.Basic (sqNorm)

def rod : Fin 47 → Fin 32 × Fin 32 := (fun i => match i.val with | 0 => (0, 10) | 1 => (0, 11) | 2 => (1, 11) | 3 => (1, 12) | 4 => (2, 12) | 5 => (2, 13) | 6 => (3, 13) | 7 => (3, 14) | 8 => (4, 14) | 9 => (4, 15) | 10 => (5, 15) | 11 => (5, 16) | 12 => (6, 16) | 13 => (6, 17) | 14 => (7, 17) | 15 => (7, 18) | 16 => (8, 18) | 17 => (8, 19) | 18 => (9, 19) | 19 => (9, 10) | 20 => (23, 10) | 21 => (23, 20) | 22 => (23, 22) | 23 => (24, 11) | 24 => (24, 12) | 25 => (24, 20) | 26 => (25, 13) | 27 => (25, 14) | 28 => (25, 21) | 29 => (26, 13) | 30 => (26, 20) | 31 => (26, 21) | 32 => (27, 14) | 33 => (27, 15) | 34 => (27, 21) | 35 => (28, 15) | 36 => (28, 16) | 37 => (28, 21) | 38 => (29, 16) | 39 => (29, 17) | 40 => (29, 21) | 41 => (30, 17) | 42 => (30, 21) | 43 => (30, 22) | 44 => (31, 18) | 45 => (31, 19) | _ => (31, 22))

private theorem rodEq0 : sqDist (sourceNode 0) (sourceNode 10) = radius^2 := by
  have h := Root.exactRoot_zero 0
  have hrow : Root.row 0 = [.constant (1), .linear (-2) 18, .quadratic (1) 18 18, .quadratic (1) 19 19, .linear (-1) 62] := by native_decide
  rw [hrow] at h
  simp only [Root.rowEval, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Root.Term.eval, add_zero] at h
  rw [radius_sq]
  change (1 - Root.exactRoot 18)^2 + (0 - Root.exactRoot 19)^2 = Root.exactRoot 62
  linear_combination h

private theorem rodEq1 : sqDist (sourceNode 0) (sourceNode 11) = radius^2 := by
  have h := Root.exactRoot_zero 1
  have hrow : Root.row 1 = [.constant (1), .linear (-2) 20, .quadratic (1) 20 20, .quadratic (1) 21 21, .linear (-1) 62] := by native_decide
  rw [hrow] at h
  simp only [Root.rowEval, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Root.Term.eval, add_zero] at h
  rw [radius_sq]
  change (1 - Root.exactRoot 20)^2 + (0 - Root.exactRoot 21)^2 = Root.exactRoot 62
  linear_combination h

private theorem rodEq2 : sqDist (sourceNode 1) (sourceNode 11) = radius^2 := by
  have h := Root.exactRoot_zero 2
  have hrow : Root.row 2 = [.quadratic (1) 0 0, .quadratic (-2) 0 20, .quadratic (1) 1 1, .quadratic (-2) 1 21, .quadratic (1) 20 20, .quadratic (1) 21 21, .linear (-1) 62] := by native_decide
  rw [hrow] at h
  simp only [Root.rowEval, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Root.Term.eval, add_zero] at h
  rw [radius_sq]
  change (Root.exactRoot 0 - Root.exactRoot 20)^2 + (Root.exactRoot 1 - Root.exactRoot 21)^2 = Root.exactRoot 62
  linear_combination h

private theorem rodEq3 : sqDist (sourceNode 1) (sourceNode 12) = radius^2 := by
  have h := Root.exactRoot_zero 3
  have hrow : Root.row 3 = [.quadratic (1) 0 0, .quadratic (-2) 0 22, .quadratic (1) 1 1, .quadratic (-2) 1 23, .quadratic (1) 22 22, .quadratic (1) 23 23, .linear (-1) 62] := by native_decide
  rw [hrow] at h
  simp only [Root.rowEval, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Root.Term.eval, add_zero] at h
  rw [radius_sq]
  change (Root.exactRoot 0 - Root.exactRoot 22)^2 + (Root.exactRoot 1 - Root.exactRoot 23)^2 = Root.exactRoot 62
  linear_combination h

private theorem rodEq4 : sqDist (sourceNode 2) (sourceNode 12) = radius^2 := by
  have h := Root.exactRoot_zero 4
  have hrow : Root.row 4 = [.quadratic (1) 2 2, .quadratic (-2) 2 22, .quadratic (1) 3 3, .quadratic (-2) 3 23, .quadratic (1) 22 22, .quadratic (1) 23 23, .linear (-1) 62] := by native_decide
  rw [hrow] at h
  simp only [Root.rowEval, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Root.Term.eval, add_zero] at h
  rw [radius_sq]
  change (Root.exactRoot 2 - Root.exactRoot 22)^2 + (Root.exactRoot 3 - Root.exactRoot 23)^2 = Root.exactRoot 62
  linear_combination h

private theorem rodEq5 : sqDist (sourceNode 2) (sourceNode 13) = radius^2 := by
  have h := Root.exactRoot_zero 5
  have hrow : Root.row 5 = [.quadratic (1) 2 2, .quadratic (-2) 2 24, .quadratic (1) 3 3, .quadratic (-2) 3 25, .quadratic (1) 24 24, .quadratic (1) 25 25, .linear (-1) 62] := by native_decide
  rw [hrow] at h
  simp only [Root.rowEval, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Root.Term.eval, add_zero] at h
  rw [radius_sq]
  change (Root.exactRoot 2 - Root.exactRoot 24)^2 + (Root.exactRoot 3 - Root.exactRoot 25)^2 = Root.exactRoot 62
  linear_combination h

private theorem rodEq6 : sqDist (sourceNode 3) (sourceNode 13) = radius^2 := by
  have h := Root.exactRoot_zero 6
  have hrow : Root.row 6 = [.quadratic (1) 4 4, .quadratic (-2) 4 24, .quadratic (1) 5 5, .quadratic (-2) 5 25, .quadratic (1) 24 24, .quadratic (1) 25 25, .linear (-1) 62] := by native_decide
  rw [hrow] at h
  simp only [Root.rowEval, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Root.Term.eval, add_zero] at h
  rw [radius_sq]
  change (Root.exactRoot 4 - Root.exactRoot 24)^2 + (Root.exactRoot 5 - Root.exactRoot 25)^2 = Root.exactRoot 62
  linear_combination h

private theorem rodEq7 : sqDist (sourceNode 3) (sourceNode 14) = radius^2 := by
  have h := Root.exactRoot_zero 7
  have hrow : Root.row 7 = [.quadratic (1) 4 4, .quadratic (-2) 4 26, .quadratic (1) 5 5, .quadratic (-2) 5 27, .quadratic (1) 26 26, .quadratic (1) 27 27, .linear (-1) 62] := by native_decide
  rw [hrow] at h
  simp only [Root.rowEval, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Root.Term.eval, add_zero] at h
  rw [radius_sq]
  change (Root.exactRoot 4 - Root.exactRoot 26)^2 + (Root.exactRoot 5 - Root.exactRoot 27)^2 = Root.exactRoot 62
  linear_combination h

private theorem rodEq8 : sqDist (sourceNode 4) (sourceNode 14) = radius^2 := by
  have h := Root.exactRoot_zero 8
  have hrow : Root.row 8 = [.quadratic (1) 6 6, .quadratic (-2) 6 26, .quadratic (1) 7 7, .quadratic (-2) 7 27, .quadratic (1) 26 26, .quadratic (1) 27 27, .linear (-1) 62] := by native_decide
  rw [hrow] at h
  simp only [Root.rowEval, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Root.Term.eval, add_zero] at h
  rw [radius_sq]
  change (Root.exactRoot 6 - Root.exactRoot 26)^2 + (Root.exactRoot 7 - Root.exactRoot 27)^2 = Root.exactRoot 62
  linear_combination h

private theorem rodEq9 : sqDist (sourceNode 4) (sourceNode 15) = radius^2 := by
  have h := Root.exactRoot_zero 9
  have hrow : Root.row 9 = [.quadratic (1) 6 6, .quadratic (-2) 6 28, .quadratic (1) 7 7, .quadratic (-2) 7 29, .quadratic (1) 28 28, .quadratic (1) 29 29, .linear (-1) 62] := by native_decide
  rw [hrow] at h
  simp only [Root.rowEval, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Root.Term.eval, add_zero] at h
  rw [radius_sq]
  change (Root.exactRoot 6 - Root.exactRoot 28)^2 + (Root.exactRoot 7 - Root.exactRoot 29)^2 = Root.exactRoot 62
  linear_combination h

private theorem rodEq10 : sqDist (sourceNode 5) (sourceNode 15) = radius^2 := by
  have h := Root.exactRoot_zero 10
  have hrow : Root.row 10 = [.quadratic (1) 8 8, .quadratic (-2) 8 28, .quadratic (1) 9 9, .quadratic (-2) 9 29, .quadratic (1) 28 28, .quadratic (1) 29 29, .linear (-1) 62] := by native_decide
  rw [hrow] at h
  simp only [Root.rowEval, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Root.Term.eval, add_zero] at h
  rw [radius_sq]
  change (Root.exactRoot 8 - Root.exactRoot 28)^2 + (Root.exactRoot 9 - Root.exactRoot 29)^2 = Root.exactRoot 62
  linear_combination h

private theorem rodEq11 : sqDist (sourceNode 5) (sourceNode 16) = radius^2 := by
  have h := Root.exactRoot_zero 11
  have hrow : Root.row 11 = [.quadratic (1) 8 8, .quadratic (-2) 8 30, .quadratic (1) 9 9, .quadratic (-2) 9 31, .quadratic (1) 30 30, .quadratic (1) 31 31, .linear (-1) 62] := by native_decide
  rw [hrow] at h
  simp only [Root.rowEval, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Root.Term.eval, add_zero] at h
  rw [radius_sq]
  change (Root.exactRoot 8 - Root.exactRoot 30)^2 + (Root.exactRoot 9 - Root.exactRoot 31)^2 = Root.exactRoot 62
  linear_combination h

private theorem rodEq12 : sqDist (sourceNode 6) (sourceNode 16) = radius^2 := by
  have h := Root.exactRoot_zero 12
  have hrow : Root.row 12 = [.quadratic (1) 10 10, .quadratic (-2) 10 30, .quadratic (1) 11 11, .quadratic (-2) 11 31, .quadratic (1) 30 30, .quadratic (1) 31 31, .linear (-1) 62] := by native_decide
  rw [hrow] at h
  simp only [Root.rowEval, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Root.Term.eval, add_zero] at h
  rw [radius_sq]
  change (Root.exactRoot 10 - Root.exactRoot 30)^2 + (Root.exactRoot 11 - Root.exactRoot 31)^2 = Root.exactRoot 62
  linear_combination h

private theorem rodEq13 : sqDist (sourceNode 6) (sourceNode 17) = radius^2 := by
  have h := Root.exactRoot_zero 13
  have hrow : Root.row 13 = [.quadratic (1) 10 10, .quadratic (-2) 10 32, .quadratic (1) 11 11, .quadratic (-2) 11 33, .quadratic (1) 32 32, .quadratic (1) 33 33, .linear (-1) 62] := by native_decide
  rw [hrow] at h
  simp only [Root.rowEval, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Root.Term.eval, add_zero] at h
  rw [radius_sq]
  change (Root.exactRoot 10 - Root.exactRoot 32)^2 + (Root.exactRoot 11 - Root.exactRoot 33)^2 = Root.exactRoot 62
  linear_combination h

private theorem rodEq14 : sqDist (sourceNode 7) (sourceNode 17) = radius^2 := by
  have h := Root.exactRoot_zero 14
  have hrow : Root.row 14 = [.quadratic (1) 12 12, .quadratic (-2) 12 32, .quadratic (1) 13 13, .quadratic (-2) 13 33, .quadratic (1) 32 32, .quadratic (1) 33 33, .linear (-1) 62] := by native_decide
  rw [hrow] at h
  simp only [Root.rowEval, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Root.Term.eval, add_zero] at h
  rw [radius_sq]
  change (Root.exactRoot 12 - Root.exactRoot 32)^2 + (Root.exactRoot 13 - Root.exactRoot 33)^2 = Root.exactRoot 62
  linear_combination h

private theorem rodEq15 : sqDist (sourceNode 7) (sourceNode 18) = radius^2 := by
  have h := Root.exactRoot_zero 15
  have hrow : Root.row 15 = [.quadratic (1) 12 12, .quadratic (-2) 12 34, .quadratic (1) 13 13, .quadratic (-2) 13 35, .quadratic (1) 34 34, .quadratic (1) 35 35, .linear (-1) 62] := by native_decide
  rw [hrow] at h
  simp only [Root.rowEval, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Root.Term.eval, add_zero] at h
  rw [radius_sq]
  change (Root.exactRoot 12 - Root.exactRoot 34)^2 + (Root.exactRoot 13 - Root.exactRoot 35)^2 = Root.exactRoot 62
  linear_combination h

private theorem rodEq16 : sqDist (sourceNode 8) (sourceNode 18) = radius^2 := by
  have h := Root.exactRoot_zero 16
  have hrow : Root.row 16 = [.quadratic (1) 14 14, .quadratic (-2) 14 34, .quadratic (1) 15 15, .quadratic (-2) 15 35, .quadratic (1) 34 34, .quadratic (1) 35 35, .linear (-1) 62] := by native_decide
  rw [hrow] at h
  simp only [Root.rowEval, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Root.Term.eval, add_zero] at h
  rw [radius_sq]
  change (Root.exactRoot 14 - Root.exactRoot 34)^2 + (Root.exactRoot 15 - Root.exactRoot 35)^2 = Root.exactRoot 62
  linear_combination h

private theorem rodEq17 : sqDist (sourceNode 8) (sourceNode 19) = radius^2 := by
  have h := Root.exactRoot_zero 17
  have hrow : Root.row 17 = [.quadratic (1) 14 14, .quadratic (-2) 14 36, .quadratic (1) 15 15, .quadratic (-2) 15 37, .quadratic (1) 36 36, .quadratic (1) 37 37, .linear (-1) 62] := by native_decide
  rw [hrow] at h
  simp only [Root.rowEval, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Root.Term.eval, add_zero] at h
  rw [radius_sq]
  change (Root.exactRoot 14 - Root.exactRoot 36)^2 + (Root.exactRoot 15 - Root.exactRoot 37)^2 = Root.exactRoot 62
  linear_combination h

private theorem rodEq18 : sqDist (sourceNode 9) (sourceNode 19) = radius^2 := by
  have h := Root.exactRoot_zero 18
  have hrow : Root.row 18 = [.quadratic (1) 16 16, .quadratic (-2) 16 36, .quadratic (1) 17 17, .quadratic (-2) 17 37, .quadratic (1) 36 36, .quadratic (1) 37 37, .linear (-1) 62] := by native_decide
  rw [hrow] at h
  simp only [Root.rowEval, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Root.Term.eval, add_zero] at h
  rw [radius_sq]
  change (Root.exactRoot 16 - Root.exactRoot 36)^2 + (Root.exactRoot 17 - Root.exactRoot 37)^2 = Root.exactRoot 62
  linear_combination h

private theorem rodEq19 : sqDist (sourceNode 9) (sourceNode 10) = radius^2 := by
  have h := Root.exactRoot_zero 19
  have hrow : Root.row 19 = [.quadratic (1) 16 16, .quadratic (-2) 16 18, .quadratic (1) 17 17, .quadratic (-2) 17 19, .quadratic (1) 18 18, .quadratic (1) 19 19, .linear (-1) 62] := by native_decide
  rw [hrow] at h
  simp only [Root.rowEval, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Root.Term.eval, add_zero] at h
  rw [radius_sq]
  change (Root.exactRoot 16 - Root.exactRoot 18)^2 + (Root.exactRoot 17 - Root.exactRoot 19)^2 = Root.exactRoot 62
  linear_combination h

private theorem rodEq20 : sqDist (sourceNode 23) (sourceNode 10) = radius^2 := by
  have h := Root.exactRoot_zero 20
  have hrow : Root.row 20 = [.quadratic (1) 18 18, .quadratic (-2) 18 44, .quadratic (1) 19 19, .quadratic (-2) 19 45, .quadratic (1) 44 44, .quadratic (1) 45 45, .linear (-1) 62] := by native_decide
  rw [hrow] at h
  simp only [Root.rowEval, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Root.Term.eval, add_zero] at h
  rw [radius_sq]
  change (Root.exactRoot 44 - Root.exactRoot 18)^2 + (Root.exactRoot 45 - Root.exactRoot 19)^2 = Root.exactRoot 62
  linear_combination h

private theorem rodEq21 : sqDist (sourceNode 23) (sourceNode 20) = radius^2 := by
  have h := Root.exactRoot_zero 21
  have hrow : Root.row 21 = [.quadratic (1) 38 38, .quadratic (-2) 38 44, .quadratic (1) 39 39, .quadratic (-2) 39 45, .quadratic (1) 44 44, .quadratic (1) 45 45, .linear (-1) 62] := by native_decide
  rw [hrow] at h
  simp only [Root.rowEval, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Root.Term.eval, add_zero] at h
  rw [radius_sq]
  change (Root.exactRoot 44 - Root.exactRoot 38)^2 + (Root.exactRoot 45 - Root.exactRoot 39)^2 = Root.exactRoot 62
  linear_combination h

private theorem rodEq22 : sqDist (sourceNode 23) (sourceNode 22) = radius^2 := by
  have h := Root.exactRoot_zero 22
  have hrow : Root.row 22 = [.quadratic (1) 42 42, .quadratic (-2) 42 44, .quadratic (1) 43 43, .quadratic (-2) 43 45, .quadratic (1) 44 44, .quadratic (1) 45 45, .linear (-1) 62] := by native_decide
  rw [hrow] at h
  simp only [Root.rowEval, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Root.Term.eval, add_zero] at h
  rw [radius_sq]
  change (Root.exactRoot 44 - Root.exactRoot 42)^2 + (Root.exactRoot 45 - Root.exactRoot 43)^2 = Root.exactRoot 62
  linear_combination h

private theorem rodEq23 : sqDist (sourceNode 24) (sourceNode 11) = radius^2 := by
  have h := Root.exactRoot_zero 23
  have hrow : Root.row 23 = [.quadratic (1) 20 20, .quadratic (-2) 20 46, .quadratic (1) 21 21, .quadratic (-2) 21 47, .quadratic (1) 46 46, .quadratic (1) 47 47, .linear (-1) 62] := by native_decide
  rw [hrow] at h
  simp only [Root.rowEval, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Root.Term.eval, add_zero] at h
  rw [radius_sq]
  change (Root.exactRoot 46 - Root.exactRoot 20)^2 + (Root.exactRoot 47 - Root.exactRoot 21)^2 = Root.exactRoot 62
  linear_combination h

private theorem rodEq24 : sqDist (sourceNode 24) (sourceNode 12) = radius^2 := by
  have h := Root.exactRoot_zero 24
  have hrow : Root.row 24 = [.quadratic (1) 22 22, .quadratic (-2) 22 46, .quadratic (1) 23 23, .quadratic (-2) 23 47, .quadratic (1) 46 46, .quadratic (1) 47 47, .linear (-1) 62] := by native_decide
  rw [hrow] at h
  simp only [Root.rowEval, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Root.Term.eval, add_zero] at h
  rw [radius_sq]
  change (Root.exactRoot 46 - Root.exactRoot 22)^2 + (Root.exactRoot 47 - Root.exactRoot 23)^2 = Root.exactRoot 62
  linear_combination h

private theorem rodEq25 : sqDist (sourceNode 24) (sourceNode 20) = radius^2 := by
  have h := Root.exactRoot_zero 25
  have hrow : Root.row 25 = [.quadratic (1) 38 38, .quadratic (-2) 38 46, .quadratic (1) 39 39, .quadratic (-2) 39 47, .quadratic (1) 46 46, .quadratic (1) 47 47, .linear (-1) 62] := by native_decide
  rw [hrow] at h
  simp only [Root.rowEval, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Root.Term.eval, add_zero] at h
  rw [radius_sq]
  change (Root.exactRoot 46 - Root.exactRoot 38)^2 + (Root.exactRoot 47 - Root.exactRoot 39)^2 = Root.exactRoot 62
  linear_combination h

private theorem rodEq26 : sqDist (sourceNode 25) (sourceNode 13) = radius^2 := by
  have h := Root.exactRoot_zero 26
  have hrow : Root.row 26 = [.quadratic (1) 24 24, .quadratic (-2) 24 48, .quadratic (1) 25 25, .quadratic (-2) 25 49, .quadratic (1) 48 48, .quadratic (1) 49 49, .linear (-1) 62] := by native_decide
  rw [hrow] at h
  simp only [Root.rowEval, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Root.Term.eval, add_zero] at h
  rw [radius_sq]
  change (Root.exactRoot 48 - Root.exactRoot 24)^2 + (Root.exactRoot 49 - Root.exactRoot 25)^2 = Root.exactRoot 62
  linear_combination h

private theorem rodEq27 : sqDist (sourceNode 25) (sourceNode 14) = radius^2 := by
  have h := Root.exactRoot_zero 27
  have hrow : Root.row 27 = [.quadratic (1) 26 26, .quadratic (-2) 26 48, .quadratic (1) 27 27, .quadratic (-2) 27 49, .quadratic (1) 48 48, .quadratic (1) 49 49, .linear (-1) 62] := by native_decide
  rw [hrow] at h
  simp only [Root.rowEval, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Root.Term.eval, add_zero] at h
  rw [radius_sq]
  change (Root.exactRoot 48 - Root.exactRoot 26)^2 + (Root.exactRoot 49 - Root.exactRoot 27)^2 = Root.exactRoot 62
  linear_combination h

private theorem rodEq28 : sqDist (sourceNode 25) (sourceNode 21) = radius^2 := by
  have h := Root.exactRoot_zero 28
  have hrow : Root.row 28 = [.quadratic (1) 40 40, .quadratic (-2) 40 48, .quadratic (1) 41 41, .quadratic (-2) 41 49, .quadratic (1) 48 48, .quadratic (1) 49 49, .linear (-1) 62] := by native_decide
  rw [hrow] at h
  simp only [Root.rowEval, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Root.Term.eval, add_zero] at h
  rw [radius_sq]
  change (Root.exactRoot 48 - Root.exactRoot 40)^2 + (Root.exactRoot 49 - Root.exactRoot 41)^2 = Root.exactRoot 62
  linear_combination h

private theorem rodEq29 : sqDist (sourceNode 26) (sourceNode 13) = radius^2 := by
  have h := Root.exactRoot_zero 29
  have hrow : Root.row 29 = [.quadratic (1) 24 24, .quadratic (-2) 24 50, .quadratic (1) 25 25, .quadratic (-2) 25 51, .quadratic (1) 50 50, .quadratic (1) 51 51, .linear (-1) 62] := by native_decide
  rw [hrow] at h
  simp only [Root.rowEval, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Root.Term.eval, add_zero] at h
  rw [radius_sq]
  change (Root.exactRoot 50 - Root.exactRoot 24)^2 + (Root.exactRoot 51 - Root.exactRoot 25)^2 = Root.exactRoot 62
  linear_combination h

private theorem rodEq30 : sqDist (sourceNode 26) (sourceNode 20) = radius^2 := by
  have h := Root.exactRoot_zero 30
  have hrow : Root.row 30 = [.quadratic (1) 38 38, .quadratic (-2) 38 50, .quadratic (1) 39 39, .quadratic (-2) 39 51, .quadratic (1) 50 50, .quadratic (1) 51 51, .linear (-1) 62] := by native_decide
  rw [hrow] at h
  simp only [Root.rowEval, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Root.Term.eval, add_zero] at h
  rw [radius_sq]
  change (Root.exactRoot 50 - Root.exactRoot 38)^2 + (Root.exactRoot 51 - Root.exactRoot 39)^2 = Root.exactRoot 62
  linear_combination h

private theorem rodEq31 : sqDist (sourceNode 26) (sourceNode 21) = radius^2 := by
  have h := Root.exactRoot_zero 31
  have hrow : Root.row 31 = [.quadratic (1) 40 40, .quadratic (-2) 40 50, .quadratic (1) 41 41, .quadratic (-2) 41 51, .quadratic (1) 50 50, .quadratic (1) 51 51, .linear (-1) 62] := by native_decide
  rw [hrow] at h
  simp only [Root.rowEval, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Root.Term.eval, add_zero] at h
  rw [radius_sq]
  change (Root.exactRoot 50 - Root.exactRoot 40)^2 + (Root.exactRoot 51 - Root.exactRoot 41)^2 = Root.exactRoot 62
  linear_combination h

private theorem rodEq32 : sqDist (sourceNode 27) (sourceNode 14) = radius^2 := by
  have h := Root.exactRoot_zero 32
  have hrow : Root.row 32 = [.quadratic (1) 26 26, .quadratic (-2) 26 52, .quadratic (1) 27 27, .quadratic (-2) 27 53, .quadratic (1) 52 52, .quadratic (1) 53 53, .linear (-1) 62] := by native_decide
  rw [hrow] at h
  simp only [Root.rowEval, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Root.Term.eval, add_zero] at h
  rw [radius_sq]
  change (Root.exactRoot 52 - Root.exactRoot 26)^2 + (Root.exactRoot 53 - Root.exactRoot 27)^2 = Root.exactRoot 62
  linear_combination h

private theorem rodEq33 : sqDist (sourceNode 27) (sourceNode 15) = radius^2 := by
  have h := Root.exactRoot_zero 33
  have hrow : Root.row 33 = [.quadratic (1) 28 28, .quadratic (-2) 28 52, .quadratic (1) 29 29, .quadratic (-2) 29 53, .quadratic (1) 52 52, .quadratic (1) 53 53, .linear (-1) 62] := by native_decide
  rw [hrow] at h
  simp only [Root.rowEval, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Root.Term.eval, add_zero] at h
  rw [radius_sq]
  change (Root.exactRoot 52 - Root.exactRoot 28)^2 + (Root.exactRoot 53 - Root.exactRoot 29)^2 = Root.exactRoot 62
  linear_combination h

private theorem rodEq34 : sqDist (sourceNode 27) (sourceNode 21) = radius^2 := by
  have h := Root.exactRoot_zero 34
  have hrow : Root.row 34 = [.quadratic (1) 40 40, .quadratic (-2) 40 52, .quadratic (1) 41 41, .quadratic (-2) 41 53, .quadratic (1) 52 52, .quadratic (1) 53 53, .linear (-1) 62] := by native_decide
  rw [hrow] at h
  simp only [Root.rowEval, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Root.Term.eval, add_zero] at h
  rw [radius_sq]
  change (Root.exactRoot 52 - Root.exactRoot 40)^2 + (Root.exactRoot 53 - Root.exactRoot 41)^2 = Root.exactRoot 62
  linear_combination h

private theorem rodEq35 : sqDist (sourceNode 28) (sourceNode 15) = radius^2 := by
  have h := Root.exactRoot_zero 35
  have hrow : Root.row 35 = [.quadratic (1) 28 28, .quadratic (-2) 28 54, .quadratic (1) 29 29, .quadratic (-2) 29 55, .quadratic (1) 54 54, .quadratic (1) 55 55, .linear (-1) 62] := by native_decide
  rw [hrow] at h
  simp only [Root.rowEval, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Root.Term.eval, add_zero] at h
  rw [radius_sq]
  change (Root.exactRoot 54 - Root.exactRoot 28)^2 + (Root.exactRoot 55 - Root.exactRoot 29)^2 = Root.exactRoot 62
  linear_combination h

private theorem rodEq36 : sqDist (sourceNode 28) (sourceNode 16) = radius^2 := by
  have h := Root.exactRoot_zero 36
  have hrow : Root.row 36 = [.quadratic (1) 30 30, .quadratic (-2) 30 54, .quadratic (1) 31 31, .quadratic (-2) 31 55, .quadratic (1) 54 54, .quadratic (1) 55 55, .linear (-1) 62] := by native_decide
  rw [hrow] at h
  simp only [Root.rowEval, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Root.Term.eval, add_zero] at h
  rw [radius_sq]
  change (Root.exactRoot 54 - Root.exactRoot 30)^2 + (Root.exactRoot 55 - Root.exactRoot 31)^2 = Root.exactRoot 62
  linear_combination h

private theorem rodEq37 : sqDist (sourceNode 28) (sourceNode 21) = radius^2 := by
  have h := Root.exactRoot_zero 37
  have hrow : Root.row 37 = [.quadratic (1) 40 40, .quadratic (-2) 40 54, .quadratic (1) 41 41, .quadratic (-2) 41 55, .quadratic (1) 54 54, .quadratic (1) 55 55, .linear (-1) 62] := by native_decide
  rw [hrow] at h
  simp only [Root.rowEval, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Root.Term.eval, add_zero] at h
  rw [radius_sq]
  change (Root.exactRoot 54 - Root.exactRoot 40)^2 + (Root.exactRoot 55 - Root.exactRoot 41)^2 = Root.exactRoot 62
  linear_combination h

private theorem rodEq38 : sqDist (sourceNode 29) (sourceNode 16) = radius^2 := by
  have h := Root.exactRoot_zero 38
  have hrow : Root.row 38 = [.quadratic (1) 30 30, .quadratic (-2) 30 56, .quadratic (1) 31 31, .quadratic (-2) 31 57, .quadratic (1) 56 56, .quadratic (1) 57 57, .linear (-1) 62] := by native_decide
  rw [hrow] at h
  simp only [Root.rowEval, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Root.Term.eval, add_zero] at h
  rw [radius_sq]
  change (Root.exactRoot 56 - Root.exactRoot 30)^2 + (Root.exactRoot 57 - Root.exactRoot 31)^2 = Root.exactRoot 62
  linear_combination h

private theorem rodEq39 : sqDist (sourceNode 29) (sourceNode 17) = radius^2 := by
  have h := Root.exactRoot_zero 39
  have hrow : Root.row 39 = [.quadratic (1) 32 32, .quadratic (-2) 32 56, .quadratic (1) 33 33, .quadratic (-2) 33 57, .quadratic (1) 56 56, .quadratic (1) 57 57, .linear (-1) 62] := by native_decide
  rw [hrow] at h
  simp only [Root.rowEval, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Root.Term.eval, add_zero] at h
  rw [radius_sq]
  change (Root.exactRoot 56 - Root.exactRoot 32)^2 + (Root.exactRoot 57 - Root.exactRoot 33)^2 = Root.exactRoot 62
  linear_combination h

private theorem rodEq40 : sqDist (sourceNode 29) (sourceNode 21) = radius^2 := by
  have h := Root.exactRoot_zero 40
  have hrow : Root.row 40 = [.quadratic (1) 40 40, .quadratic (-2) 40 56, .quadratic (1) 41 41, .quadratic (-2) 41 57, .quadratic (1) 56 56, .quadratic (1) 57 57, .linear (-1) 62] := by native_decide
  rw [hrow] at h
  simp only [Root.rowEval, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Root.Term.eval, add_zero] at h
  rw [radius_sq]
  change (Root.exactRoot 56 - Root.exactRoot 40)^2 + (Root.exactRoot 57 - Root.exactRoot 41)^2 = Root.exactRoot 62
  linear_combination h

private theorem rodEq41 : sqDist (sourceNode 30) (sourceNode 17) = radius^2 := by
  have h := Root.exactRoot_zero 41
  have hrow : Root.row 41 = [.quadratic (1) 32 32, .quadratic (-2) 32 58, .quadratic (1) 33 33, .quadratic (-2) 33 59, .quadratic (1) 58 58, .quadratic (1) 59 59, .linear (-1) 62] := by native_decide
  rw [hrow] at h
  simp only [Root.rowEval, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Root.Term.eval, add_zero] at h
  rw [radius_sq]
  change (Root.exactRoot 58 - Root.exactRoot 32)^2 + (Root.exactRoot 59 - Root.exactRoot 33)^2 = Root.exactRoot 62
  linear_combination h

private theorem rodEq42 : sqDist (sourceNode 30) (sourceNode 21) = radius^2 := by
  have h := Root.exactRoot_zero 42
  have hrow : Root.row 42 = [.quadratic (1) 40 40, .quadratic (-2) 40 58, .quadratic (1) 41 41, .quadratic (-2) 41 59, .quadratic (1) 58 58, .quadratic (1) 59 59, .linear (-1) 62] := by native_decide
  rw [hrow] at h
  simp only [Root.rowEval, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Root.Term.eval, add_zero] at h
  rw [radius_sq]
  change (Root.exactRoot 58 - Root.exactRoot 40)^2 + (Root.exactRoot 59 - Root.exactRoot 41)^2 = Root.exactRoot 62
  linear_combination h

private theorem rodEq43 : sqDist (sourceNode 30) (sourceNode 22) = radius^2 := by
  have h := Root.exactRoot_zero 43
  have hrow : Root.row 43 = [.quadratic (1) 42 42, .quadratic (-2) 42 58, .quadratic (1) 43 43, .quadratic (-2) 43 59, .quadratic (1) 58 58, .quadratic (1) 59 59, .linear (-1) 62] := by native_decide
  rw [hrow] at h
  simp only [Root.rowEval, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Root.Term.eval, add_zero] at h
  rw [radius_sq]
  change (Root.exactRoot 58 - Root.exactRoot 42)^2 + (Root.exactRoot 59 - Root.exactRoot 43)^2 = Root.exactRoot 62
  linear_combination h

private theorem rodEq44 : sqDist (sourceNode 31) (sourceNode 18) = radius^2 := by
  have h := Root.exactRoot_zero 44
  have hrow : Root.row 44 = [.quadratic (1) 34 34, .quadratic (-2) 34 60, .quadratic (1) 35 35, .quadratic (-2) 35 61, .quadratic (1) 60 60, .quadratic (1) 61 61, .linear (-1) 62] := by native_decide
  rw [hrow] at h
  simp only [Root.rowEval, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Root.Term.eval, add_zero] at h
  rw [radius_sq]
  change (Root.exactRoot 60 - Root.exactRoot 34)^2 + (Root.exactRoot 61 - Root.exactRoot 35)^2 = Root.exactRoot 62
  linear_combination h

private theorem rodEq45 : sqDist (sourceNode 31) (sourceNode 19) = radius^2 := by
  have h := Root.exactRoot_zero 45
  have hrow : Root.row 45 = [.quadratic (1) 36 36, .quadratic (-2) 36 60, .quadratic (1) 37 37, .quadratic (-2) 37 61, .quadratic (1) 60 60, .quadratic (1) 61 61, .linear (-1) 62] := by native_decide
  rw [hrow] at h
  simp only [Root.rowEval, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Root.Term.eval, add_zero] at h
  rw [radius_sq]
  change (Root.exactRoot 60 - Root.exactRoot 36)^2 + (Root.exactRoot 61 - Root.exactRoot 37)^2 = Root.exactRoot 62
  linear_combination h

private theorem rodEq46 : sqDist (sourceNode 31) (sourceNode 22) = radius^2 := by
  have h := Root.exactRoot_zero 46
  have hrow : Root.row 46 = [.quadratic (1) 42 42, .quadratic (-2) 42 60, .quadratic (1) 43 43, .quadratic (-2) 43 61, .quadratic (1) 60 60, .quadratic (1) 61 61, .linear (-1) 62] := by native_decide
  rw [hrow] at h
  simp only [Root.rowEval, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Root.Term.eval, add_zero] at h
  rw [radius_sq]
  change (Root.exactRoot 60 - Root.exactRoot 42)^2 + (Root.exactRoot 61 - Root.exactRoot 43)^2 = Root.exactRoot 62
  linear_combination h

theorem rod_sqDist (e : Fin 47) :
    sqDist (sourceNode (rod e).1) (sourceNode (rod e).2) = radius^2 := by
  fin_cases e
  · exact rodEq0
  · exact rodEq1
  · exact rodEq2
  · exact rodEq3
  · exact rodEq4
  · exact rodEq5
  · exact rodEq6
  · exact rodEq7
  · exact rodEq8
  · exact rodEq9
  · exact rodEq10
  · exact rodEq11
  · exact rodEq12
  · exact rodEq13
  · exact rodEq14
  · exact rodEq15
  · exact rodEq16
  · exact rodEq17
  · exact rodEq18
  · exact rodEq19
  · exact rodEq20
  · exact rodEq21
  · exact rodEq22
  · exact rodEq23
  · exact rodEq24
  · exact rodEq25
  · exact rodEq26
  · exact rodEq27
  · exact rodEq28
  · exact rodEq29
  · exact rodEq30
  · exact rodEq31
  · exact rodEq32
  · exact rodEq33
  · exact rodEq34
  · exact rodEq35
  · exact rodEq36
  · exact rodEq37
  · exact rodEq38
  · exact rodEq39
  · exact rodEq40
  · exact rodEq41
  · exact rodEq42
  · exact rodEq43
  · exact rodEq44
  · exact rodEq45
  · exact rodEq46

private theorem anchorEq1 : sqNorm (sourceNode 1) = 1 := by
  have h := Root.exactRoot_zero 47
  have hrow : Root.row 47 = [.constant (-1), .quadratic (1) 0 0, .quadratic (1) 1 1] := by native_decide
  rw [hrow] at h
  simp only [Root.rowEval, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Root.Term.eval, add_zero] at h
  change (Root.exactRoot 0)^2 + (Root.exactRoot 1)^2 = 1
  linear_combination h

private theorem anchorEq2 : sqNorm (sourceNode 2) = 1 := by
  have h := Root.exactRoot_zero 48
  have hrow : Root.row 48 = [.constant (-1), .quadratic (1) 2 2, .quadratic (1) 3 3] := by native_decide
  rw [hrow] at h
  simp only [Root.rowEval, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Root.Term.eval, add_zero] at h
  change (Root.exactRoot 2)^2 + (Root.exactRoot 3)^2 = 1
  linear_combination h

private theorem anchorEq3 : sqNorm (sourceNode 3) = 1 := by
  have h := Root.exactRoot_zero 49
  have hrow : Root.row 49 = [.constant (-1), .quadratic (1) 4 4, .quadratic (1) 5 5] := by native_decide
  rw [hrow] at h
  simp only [Root.rowEval, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Root.Term.eval, add_zero] at h
  change (Root.exactRoot 4)^2 + (Root.exactRoot 5)^2 = 1
  linear_combination h

private theorem anchorEq4 : sqNorm (sourceNode 4) = 1 := by
  have h := Root.exactRoot_zero 50
  have hrow : Root.row 50 = [.constant (-1), .quadratic (1) 6 6, .quadratic (1) 7 7] := by native_decide
  rw [hrow] at h
  simp only [Root.rowEval, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Root.Term.eval, add_zero] at h
  change (Root.exactRoot 6)^2 + (Root.exactRoot 7)^2 = 1
  linear_combination h

private theorem anchorEq5 : sqNorm (sourceNode 5) = 1 := by
  have h := Root.exactRoot_zero 51
  have hrow : Root.row 51 = [.constant (-1), .quadratic (1) 8 8, .quadratic (1) 9 9] := by native_decide
  rw [hrow] at h
  simp only [Root.rowEval, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Root.Term.eval, add_zero] at h
  change (Root.exactRoot 8)^2 + (Root.exactRoot 9)^2 = 1
  linear_combination h

private theorem anchorEq6 : sqNorm (sourceNode 6) = 1 := by
  have h := Root.exactRoot_zero 52
  have hrow : Root.row 52 = [.constant (-1), .quadratic (1) 10 10, .quadratic (1) 11 11] := by native_decide
  rw [hrow] at h
  simp only [Root.rowEval, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Root.Term.eval, add_zero] at h
  change (Root.exactRoot 10)^2 + (Root.exactRoot 11)^2 = 1
  linear_combination h

private theorem anchorEq7 : sqNorm (sourceNode 7) = 1 := by
  have h := Root.exactRoot_zero 53
  have hrow : Root.row 53 = [.constant (-1), .quadratic (1) 12 12, .quadratic (1) 13 13] := by native_decide
  rw [hrow] at h
  simp only [Root.rowEval, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Root.Term.eval, add_zero] at h
  change (Root.exactRoot 12)^2 + (Root.exactRoot 13)^2 = 1
  linear_combination h

private theorem anchorEq8 : sqNorm (sourceNode 8) = 1 := by
  have h := Root.exactRoot_zero 54
  have hrow : Root.row 54 = [.constant (-1), .quadratic (1) 14 14, .quadratic (1) 15 15] := by native_decide
  rw [hrow] at h
  simp only [Root.rowEval, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Root.Term.eval, add_zero] at h
  change (Root.exactRoot 14)^2 + (Root.exactRoot 15)^2 = 1
  linear_combination h

private theorem anchorEq9 : sqNorm (sourceNode 9) = 1 := by
  have h := Root.exactRoot_zero 55
  have hrow : Root.row 55 = [.constant (-1), .quadratic (1) 16 16, .quadratic (1) 17 17] := by native_decide
  rw [hrow] at h
  simp only [Root.rowEval, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Root.Term.eval, add_zero] at h
  change (Root.exactRoot 16)^2 + (Root.exactRoot 17)^2 = 1
  linear_combination h

theorem anchor_sqNorm (i : Fin 10) : sqNorm (sourceNode ⟨i.val, by omega⟩) = 1 := by
  fin_cases i
  · norm_num [sourceNode, sqNorm]
  · exact anchorEq1
  · exact anchorEq2
  · exact anchorEq3
  · exact anchorEq4
  · exact anchorEq5
  · exact anchorEq6
  · exact anchorEq7
  · exact anchorEq8
  · exact anchorEq9

end DiskCovering.N13.Root
