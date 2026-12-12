module

public import DiskCovering.N25.Lower.B16.Plane.Faces
public import DiskCovering.N25.Lower.B16.Plane.Chord.Block000

@[expose] public section

namespace DiskCovering.N25.Lower.B16.Plane.Entrance.Block002

theorem actual_check : ((fun l : List (ℚ × ℚ) => l.all (fun b => decide (b.1<b.2 ∧ b.2-b.1<1/4)))) ([((-99/3125),(188/3125)), ((-1247/100000),(9471/100000)), ((5663/100000),(13613/100000)), ((2593/20000),(3969/20000)), ((9533/50000),(6651/25000)), ((5191/20000),(32963/100000)), ((16261/50000),(39869/100000)), ((4931/12500),(23177/50000)), ((46023/100000),(53173/100000)), ((52873/100000),(59691/100000)), ((59467/100000),(66483/100000)), ((33149/50000),(1821/2500)), ((72863/100000),(79617/100000)), ((79661/100000),(5379/6250)), ((86189/100000),(92603/100000)), ((92281/100000),(999/1000))]) = true := by
  decide +kernel

open DiskCovering.N25.Lower.Classification Classification.B16CandidateSource
open scoped BigOperators

variable {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    (P : CatalogPlacement C hB) (key : P.row=20) (mark : P.repeats={0})

include key mark in
private theorem profile : P.Profile [0] (some 0) := by
  refine ⟨?_,mark⟩
  intro i hi
  change DiskCovering.N25.Lower.B16.Roles.ear P.row i
  rw [key]
  fin_cases i <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hi <;> first | contradiction | (dsimp only [DiskCovering.N25.Lower.B16.Roles.ear, DiskCovering.N25.Lower.B16.Roles.faces]; decide +kernel)

include key mark in
private theorem ear_mem_0 : P.Ear 0 := (profile P key mark).1 0 (by decide)

include key mark in
private theorem sameArc_eq : P.arc 0=P.arc 7 := P.double_arc_eq 0 (profile P key mark).2

include key mark in
private theorem marked_mem : (0 : Fin 8)∈P.repeats := by rw [(profile P key mark).2]; decide

private theorem hw_sum : P.X 0 + P.Y 0 + P.X 1 + P.Y 1 + P.X 2 + P.Y 2 + P.X 3 + P.Y 3 + P.X 4 + P.Y 4 + P.X 5 + P.Y 5 + P.X 6 + P.Y 6 + P.X 7 + P.Y 7 = 1 := by
  have hw := P.xy_winding
  simp only [Fin.sum_univ_eight] at hw
  linarith only [hw]

private theorem tri_mem_0_1 : DiskCovering.N25.Lower.B16.Plane.Faces.Listed 20 false 0 1 2 := by decide +kernel
include key in
private theorem tri_0_1 : DiskCovering.Geometry.Basic.TriangleChordAngles.Constraints U (DiskCovering.N25.Lower.B16.Plane.Faces.point P 0) (DiskCovering.N25.Lower.B16.Plane.Faces.point P 1) (DiskCovering.N25.Lower.B16.Plane.Faces.point P 2) ∧ DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 1 ∈ Set.Icc (0:ℝ) 1 :=
  DiskCovering.N25.Lower.B16.Plane.Faces.triangle P (a:=0) (b:=1) (c:=2) (d:=false) (fun h => False.elim (Bool.false_ne_true h)) (by rw [key]; exact tri_mem_0_1) (by decide) (by decide) (by decide)

private theorem tri_mem_0_2 : DiskCovering.N25.Lower.B16.Plane.Faces.Listed 20 false 0 2 1 := by decide +kernel
include key in
private theorem tri_0_2 : DiskCovering.Geometry.Basic.TriangleChordAngles.Constraints U (DiskCovering.N25.Lower.B16.Plane.Faces.point P 0) (DiskCovering.N25.Lower.B16.Plane.Faces.point P 2) (DiskCovering.N25.Lower.B16.Plane.Faces.point P 1) ∧ DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2 ∈ Set.Icc (0:ℝ) 1 :=
  DiskCovering.N25.Lower.B16.Plane.Faces.triangle P (a:=0) (b:=2) (c:=1) (d:=false) (fun h => False.elim (Bool.false_ne_true h)) (by rw [key]; exact tri_mem_0_2) (by decide) (by decide) (by decide)

private theorem tri_mem_0_7 : DiskCovering.N25.Lower.B16.Plane.Faces.Listed 20 false 0 7 8 := by decide +kernel
include key in
private theorem tri_0_7 : DiskCovering.Geometry.Basic.TriangleChordAngles.Constraints U (DiskCovering.N25.Lower.B16.Plane.Faces.point P 0) (DiskCovering.N25.Lower.B16.Plane.Faces.point P 7) (DiskCovering.N25.Lower.B16.Plane.Faces.point P 8) ∧ DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 7 ∈ Set.Icc (0:ℝ) 1 :=
  DiskCovering.N25.Lower.B16.Plane.Faces.triangle P (a:=0) (b:=7) (c:=8) (d:=false) (fun h => False.elim (Bool.false_ne_true h)) (by rw [key]; exact tri_mem_0_7) (by decide) (by decide) (by decide)

private theorem tri_mem_1_2 : DiskCovering.N25.Lower.B16.Plane.Faces.Listed 20 false 1 2 0 := by decide +kernel
include key in
private theorem tri_1_2 : DiskCovering.Geometry.Basic.TriangleChordAngles.Constraints U (DiskCovering.N25.Lower.B16.Plane.Faces.point P 1) (DiskCovering.N25.Lower.B16.Plane.Faces.point P 2) (DiskCovering.N25.Lower.B16.Plane.Faces.point P 0) ∧ DiskCovering.N25.Lower.B16.Plane.Faces.chord P 1 2 ∈ Set.Icc (0:ℝ) 1 :=
  DiskCovering.N25.Lower.B16.Plane.Faces.triangle P (a:=1) (b:=2) (c:=0) (d:=false) (fun h => False.elim (Bool.false_ne_true h)) (by rw [key]; exact tri_mem_1_2) (by decide) (by decide) (by decide)

private theorem tri_mem_2_3 : DiskCovering.N25.Lower.B16.Plane.Faces.Listed 20 false 2 3 8 := by decide +kernel
include key in
private theorem tri_2_3 : DiskCovering.Geometry.Basic.TriangleChordAngles.Constraints U (DiskCovering.N25.Lower.B16.Plane.Faces.point P 2) (DiskCovering.N25.Lower.B16.Plane.Faces.point P 3) (DiskCovering.N25.Lower.B16.Plane.Faces.point P 8) ∧ DiskCovering.N25.Lower.B16.Plane.Faces.chord P 2 3 ∈ Set.Icc (0:ℝ) 1 :=
  DiskCovering.N25.Lower.B16.Plane.Faces.triangle P (a:=2) (b:=3) (c:=8) (d:=false) (fun h => False.elim (Bool.false_ne_true h)) (by rw [key]; exact tri_mem_2_3) (by decide) (by decide) (by decide)

private theorem tri_mem_3_4 : DiskCovering.N25.Lower.B16.Plane.Faces.Listed 20 false 3 4 8 := by decide +kernel
include key in
private theorem tri_3_4 : DiskCovering.Geometry.Basic.TriangleChordAngles.Constraints U (DiskCovering.N25.Lower.B16.Plane.Faces.point P 3) (DiskCovering.N25.Lower.B16.Plane.Faces.point P 4) (DiskCovering.N25.Lower.B16.Plane.Faces.point P 8) ∧ DiskCovering.N25.Lower.B16.Plane.Faces.chord P 3 4 ∈ Set.Icc (0:ℝ) 1 :=
  DiskCovering.N25.Lower.B16.Plane.Faces.triangle P (a:=3) (b:=4) (c:=8) (d:=false) (fun h => False.elim (Bool.false_ne_true h)) (by rw [key]; exact tri_mem_3_4) (by decide) (by decide) (by decide)

private theorem tri_mem_4_5 : DiskCovering.N25.Lower.B16.Plane.Faces.Listed 20 false 4 5 8 := by decide +kernel
include key in
private theorem tri_4_5 : DiskCovering.Geometry.Basic.TriangleChordAngles.Constraints U (DiskCovering.N25.Lower.B16.Plane.Faces.point P 4) (DiskCovering.N25.Lower.B16.Plane.Faces.point P 5) (DiskCovering.N25.Lower.B16.Plane.Faces.point P 8) ∧ DiskCovering.N25.Lower.B16.Plane.Faces.chord P 4 5 ∈ Set.Icc (0:ℝ) 1 :=
  DiskCovering.N25.Lower.B16.Plane.Faces.triangle P (a:=4) (b:=5) (c:=8) (d:=false) (fun h => False.elim (Bool.false_ne_true h)) (by rw [key]; exact tri_mem_4_5) (by decide) (by decide) (by decide)

private theorem tri_mem_5_6 : DiskCovering.N25.Lower.B16.Plane.Faces.Listed 20 false 5 6 8 := by decide +kernel
include key in
private theorem tri_5_6 : DiskCovering.Geometry.Basic.TriangleChordAngles.Constraints U (DiskCovering.N25.Lower.B16.Plane.Faces.point P 5) (DiskCovering.N25.Lower.B16.Plane.Faces.point P 6) (DiskCovering.N25.Lower.B16.Plane.Faces.point P 8) ∧ DiskCovering.N25.Lower.B16.Plane.Faces.chord P 5 6 ∈ Set.Icc (0:ℝ) 1 :=
  DiskCovering.N25.Lower.B16.Plane.Faces.triangle P (a:=5) (b:=6) (c:=8) (d:=false) (fun h => False.elim (Bool.false_ne_true h)) (by rw [key]; exact tri_mem_5_6) (by decide) (by decide) (by decide)

private theorem tri_mem_6_7 : DiskCovering.N25.Lower.B16.Plane.Faces.Listed 20 false 6 7 8 := by decide +kernel
include key in
private theorem tri_6_7 : DiskCovering.Geometry.Basic.TriangleChordAngles.Constraints U (DiskCovering.N25.Lower.B16.Plane.Faces.point P 6) (DiskCovering.N25.Lower.B16.Plane.Faces.point P 7) (DiskCovering.N25.Lower.B16.Plane.Faces.point P 8) ∧ DiskCovering.N25.Lower.B16.Plane.Faces.chord P 6 7 ∈ Set.Icc (0:ℝ) 1 :=
  DiskCovering.N25.Lower.B16.Plane.Faces.triangle P (a:=6) (b:=7) (c:=8) (d:=false) (fun h => False.elim (Bool.false_ne_true h)) (by rw [key]; exact tri_mem_6_7) (by decide) (by decide) (by decide)

include key in
private theorem rim_bound : DiskCovering.N25.Lower.B16.Plane.Faces.angle P 0 2+DiskCovering.N25.Lower.B16.Plane.Faces.angle P 2 3+DiskCovering.N25.Lower.B16.Plane.Faces.angle P 3 4+DiskCovering.N25.Lower.B16.Plane.Faces.angle P 4 5+DiskCovering.N25.Lower.B16.Plane.Faces.angle P 5 6+DiskCovering.N25.Lower.B16.Plane.Faces.angle P 6 7+DiskCovering.N25.Lower.B16.Plane.Faces.angle P 0 7 ≤ 2 := by
  have rim := (DiskCovering.N25.Lower.B16.Plane.Faces.row20 P key).1.rim
  simp only [Fin.sum_univ_seven] at rim
  rw [show DiskCovering.N25.Lower.B16.Plane.Faces.hub20 (finRotate 7 0) = (2 : Fin 10) by decide, show DiskCovering.N25.Lower.B16.Plane.Faces.hub20 (finRotate 7 1) = (3 : Fin 10) by decide, show DiskCovering.N25.Lower.B16.Plane.Faces.hub20 (finRotate 7 2) = (4 : Fin 10) by decide, show DiskCovering.N25.Lower.B16.Plane.Faces.hub20 (finRotate 7 3) = (5 : Fin 10) by decide, show DiskCovering.N25.Lower.B16.Plane.Faces.hub20 (finRotate 7 4) = (6 : Fin 10) by decide, show DiskCovering.N25.Lower.B16.Plane.Faces.hub20 (finRotate 7 5) = (7 : Fin 10) by decide, show DiskCovering.N25.Lower.B16.Plane.Faces.hub20 (finRotate 7 6) = (0 : Fin 10) by decide, show DiskCovering.N25.Lower.B16.Plane.Faces.hub20 0 = (0 : Fin 10) by decide, show DiskCovering.N25.Lower.B16.Plane.Faces.hub20 1 = (2 : Fin 10) by decide, show DiskCovering.N25.Lower.B16.Plane.Faces.hub20 2 = (3 : Fin 10) by decide, show DiskCovering.N25.Lower.B16.Plane.Faces.hub20 3 = (4 : Fin 10) by decide, show DiskCovering.N25.Lower.B16.Plane.Faces.hub20 4 = (5 : Fin 10) by decide, show DiskCovering.N25.Lower.B16.Plane.Faces.hub20 5 = (6 : Fin 10) by decide, show DiskCovering.N25.Lower.B16.Plane.Faces.hub20 6 = (7 : Fin 10) by decide] at rim
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.angle_swap P 7 0] at rim
  linarith only [rim]

include key mark in
private theorem q0 : (-1*P.arc 1 + -1*P.arc 2 + -1*P.arc 3 + -1*P.arc 4 + -1*P.arc 5 + -1*P.arc 6 + -1*P.arc 7) ≤ (-770479/2500000) := by
  have domain := profile P key mark
  have h : - (P.arc 1 + P.arc 2 + P.arc 3 + P.arc 4 + P.arc 5 + P.arc 6 + P.arc 7) ≤ (-770479/2500000) := by
    have original := P.double_arc_budget 0 domain.2
    simp only [Fin.sum_univ_eight] at original
    linarith only [original]
  linarith only [h]

include key mark in
private theorem q17 : (1*P.Y 0) ≤ (75789/1000000) := by
  have h : P.Y 0+((0 : ℚ) : ℝ)/2*P.arc 0 ≤ (((75789/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 0 rfl 0 false
  rw [sameArc_eq P key mark] at h
  push_cast at h
  linarith only [h]

include key mark in
private theorem q19 : (1*P.Y 0 + (1/10)*P.arc 7) ≤ (76823/1000000) := by
  have h : P.Y 0+(((1/5) : ℚ) : ℝ)/2*P.arc 0 ≤ (((76823/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 1 rfl 0 false
  rw [sameArc_eq P key mark] at h
  push_cast at h
  linarith only [h]

include key mark in
private theorem q21 : (1*P.Y 0 + (21/100)*P.arc 7) ≤ (80157/1000000) := by
  have h : P.Y 0+(((21/50) : ℚ) : ℝ)/2*P.arc 0 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 0 false
  rw [sameArc_eq P key mark] at h
  push_cast at h
  linarith only [h]

include key mark in
private theorem q23 : (1*P.Y 0 + (13/40)*P.arc 7) ≤ (171299/2000000) := by
  have h : P.Y 0+(((13/20) : ℚ) : ℝ)/2*P.arc 0 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 0 false
  rw [sameArc_eq P key mark] at h
  push_cast at h
  linarith only [h]

private theorem q35 : (1*P.X 1 + (1/10)*P.arc 1) ≤ (76823/1000000) := by
  have h : P.X 1+(((1/5) : ℚ) : ℝ)/2*P.arc 1 ≤ (((76823/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 1 rfl 1 true
  push_cast at h
  linarith only [h]

private theorem q37 : (1*P.X 1 + (21/100)*P.arc 1) ≤ (80157/1000000) := by
  have h : P.X 1+(((21/50) : ℚ) : ℝ)/2*P.arc 1 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 1 true
  push_cast at h
  linarith only [h]

private theorem q39 : (1*P.X 1 + (13/40)*P.arc 1) ≤ (171299/2000000) := by
  have h : P.X 1+(((13/20) : ℚ) : ℝ)/2*P.arc 1 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 1 true
  push_cast at h
  linarith only [h]

private theorem q41 : (1*P.X 1 + (1/2)*P.arc 1) ≤ (96421/1000000) := by
  have h : P.X 1+((1 : ℚ) : ℝ)/2*P.arc 1 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 1 true
  push_cast at h
  linarith only [h]

private theorem q43 : (1*P.X 1 + (3/4)*P.arc 1) ≤ (7123/62500) := by
  have h : P.X 1+(((3/2) : ℚ) : ℝ)/2*P.arc 1 ≤ (((7123/31250) : ℚ) : ℝ)/2 := by
    exact P.half_price 5 rfl 1 true
  push_cast at h
  linarith only [h]

private theorem q45 : (1*P.X 1 + (11/10)*P.arc 1) ≤ (69957/500000) := by
  have h : P.X 1+(((11/5) : ℚ) : ℝ)/2*P.arc 1 ≤ (((69957/250000) : ℚ) : ℝ)/2 := by
    exact P.half_price 6 rfl 1 true
  push_cast at h
  linarith only [h]

private theorem q47 : (1*P.X 1 + (8/5)*P.arc 1) ≤ (71129/400000) := by
  have h : P.X 1+(((16/5) : ℚ) : ℝ)/2*P.arc 1 ≤ (((71129/200000) : ℚ) : ℝ)/2 := by
    exact P.half_price 7 rfl 1 true
  push_cast at h
  linarith only [h]

private theorem q51 : (1*P.Y 1 + (1/10)*P.arc 1) ≤ (76823/1000000) := by
  have h : P.Y 1+(((1/5) : ℚ) : ℝ)/2*P.arc 1 ≤ (((76823/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 1 rfl 1 false
  push_cast at h
  linarith only [h]

private theorem q53 : (1*P.Y 1 + (21/100)*P.arc 1) ≤ (80157/1000000) := by
  have h : P.Y 1+(((21/50) : ℚ) : ℝ)/2*P.arc 1 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 1 false
  push_cast at h
  linarith only [h]

private theorem q55 : (1*P.Y 1 + (13/40)*P.arc 1) ≤ (171299/2000000) := by
  have h : P.Y 1+(((13/20) : ℚ) : ℝ)/2*P.arc 1 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 1 false
  push_cast at h
  linarith only [h]

private theorem q67 : (1*P.X 2 + (1/10)*P.arc 2) ≤ (76823/1000000) := by
  have h : P.X 2+(((1/5) : ℚ) : ℝ)/2*P.arc 2 ≤ (((76823/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 1 rfl 2 true
  push_cast at h
  linarith only [h]

private theorem q69 : (1*P.X 2 + (21/100)*P.arc 2) ≤ (80157/1000000) := by
  have h : P.X 2+(((21/50) : ℚ) : ℝ)/2*P.arc 2 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 2 true
  push_cast at h
  linarith only [h]

private theorem q71 : (1*P.X 2 + (13/40)*P.arc 2) ≤ (171299/2000000) := by
  have h : P.X 2+(((13/20) : ℚ) : ℝ)/2*P.arc 2 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 2 true
  push_cast at h
  linarith only [h]

private theorem q83 : (1*P.Y 2 + (1/10)*P.arc 2) ≤ (76823/1000000) := by
  have h : P.Y 2+(((1/5) : ℚ) : ℝ)/2*P.arc 2 ≤ (((76823/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 1 rfl 2 false
  push_cast at h
  linarith only [h]

private theorem q85 : (1*P.Y 2 + (21/100)*P.arc 2) ≤ (80157/1000000) := by
  have h : P.Y 2+(((21/50) : ℚ) : ℝ)/2*P.arc 2 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 2 false
  push_cast at h
  linarith only [h]

private theorem q87 : (1*P.Y 2 + (13/40)*P.arc 2) ≤ (171299/2000000) := by
  have h : P.Y 2+(((13/20) : ℚ) : ℝ)/2*P.arc 2 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 2 false
  push_cast at h
  linarith only [h]

private theorem q89 : (1*P.Y 2 + (1/2)*P.arc 2) ≤ (96421/1000000) := by
  have h : P.Y 2+((1 : ℚ) : ℝ)/2*P.arc 2 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 2 false
  push_cast at h
  linarith only [h]

private theorem q99 : (1*P.X 3 + (1/10)*P.arc 3) ≤ (76823/1000000) := by
  have h : P.X 3+(((1/5) : ℚ) : ℝ)/2*P.arc 3 ≤ (((76823/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 1 rfl 3 true
  push_cast at h
  linarith only [h]

private theorem q101 : (1*P.X 3 + (21/100)*P.arc 3) ≤ (80157/1000000) := by
  have h : P.X 3+(((21/50) : ℚ) : ℝ)/2*P.arc 3 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 3 true
  push_cast at h
  linarith only [h]

private theorem q103 : (1*P.X 3 + (13/40)*P.arc 3) ≤ (171299/2000000) := by
  have h : P.X 3+(((13/20) : ℚ) : ℝ)/2*P.arc 3 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 3 true
  push_cast at h
  linarith only [h]

private theorem q115 : (1*P.Y 3 + (1/10)*P.arc 3) ≤ (76823/1000000) := by
  have h : P.Y 3+(((1/5) : ℚ) : ℝ)/2*P.arc 3 ≤ (((76823/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 1 rfl 3 false
  push_cast at h
  linarith only [h]

private theorem q117 : (1*P.Y 3 + (21/100)*P.arc 3) ≤ (80157/1000000) := by
  have h : P.Y 3+(((21/50) : ℚ) : ℝ)/2*P.arc 3 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 3 false
  push_cast at h
  linarith only [h]

private theorem q119 : (1*P.Y 3 + (13/40)*P.arc 3) ≤ (171299/2000000) := by
  have h : P.Y 3+(((13/20) : ℚ) : ℝ)/2*P.arc 3 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 3 false
  push_cast at h
  linarith only [h]

private theorem q131 : (1*P.X 4 + (1/10)*P.arc 4) ≤ (76823/1000000) := by
  have h : P.X 4+(((1/5) : ℚ) : ℝ)/2*P.arc 4 ≤ (((76823/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 1 rfl 4 true
  push_cast at h
  linarith only [h]

private theorem q133 : (1*P.X 4 + (21/100)*P.arc 4) ≤ (80157/1000000) := by
  have h : P.X 4+(((21/50) : ℚ) : ℝ)/2*P.arc 4 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 4 true
  push_cast at h
  linarith only [h]

private theorem q135 : (1*P.X 4 + (13/40)*P.arc 4) ≤ (171299/2000000) := by
  have h : P.X 4+(((13/20) : ℚ) : ℝ)/2*P.arc 4 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 4 true
  push_cast at h
  linarith only [h]

private theorem q147 : (1*P.Y 4 + (1/10)*P.arc 4) ≤ (76823/1000000) := by
  have h : P.Y 4+(((1/5) : ℚ) : ℝ)/2*P.arc 4 ≤ (((76823/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 1 rfl 4 false
  push_cast at h
  linarith only [h]

private theorem q149 : (1*P.Y 4 + (21/100)*P.arc 4) ≤ (80157/1000000) := by
  have h : P.Y 4+(((21/50) : ℚ) : ℝ)/2*P.arc 4 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 4 false
  push_cast at h
  linarith only [h]

private theorem q151 : (1*P.Y 4 + (13/40)*P.arc 4) ≤ (171299/2000000) := by
  have h : P.Y 4+(((13/20) : ℚ) : ℝ)/2*P.arc 4 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 4 false
  push_cast at h
  linarith only [h]

private theorem q163 : (1*P.X 5 + (1/10)*P.arc 5) ≤ (76823/1000000) := by
  have h : P.X 5+(((1/5) : ℚ) : ℝ)/2*P.arc 5 ≤ (((76823/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 1 rfl 5 true
  push_cast at h
  linarith only [h]

private theorem q165 : (1*P.X 5 + (21/100)*P.arc 5) ≤ (80157/1000000) := by
  have h : P.X 5+(((21/50) : ℚ) : ℝ)/2*P.arc 5 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 5 true
  push_cast at h
  linarith only [h]

private theorem q167 : (1*P.X 5 + (13/40)*P.arc 5) ≤ (171299/2000000) := by
  have h : P.X 5+(((13/20) : ℚ) : ℝ)/2*P.arc 5 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 5 true
  push_cast at h
  linarith only [h]

private theorem q179 : (1*P.Y 5 + (1/10)*P.arc 5) ≤ (76823/1000000) := by
  have h : P.Y 5+(((1/5) : ℚ) : ℝ)/2*P.arc 5 ≤ (((76823/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 1 rfl 5 false
  push_cast at h
  linarith only [h]

private theorem q181 : (1*P.Y 5 + (21/100)*P.arc 5) ≤ (80157/1000000) := by
  have h : P.Y 5+(((21/50) : ℚ) : ℝ)/2*P.arc 5 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 5 false
  push_cast at h
  linarith only [h]

private theorem q183 : (1*P.Y 5 + (13/40)*P.arc 5) ≤ (171299/2000000) := by
  have h : P.Y 5+(((13/20) : ℚ) : ℝ)/2*P.arc 5 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 5 false
  push_cast at h
  linarith only [h]

private theorem q195 : (1*P.X 6 + (1/10)*P.arc 6) ≤ (76823/1000000) := by
  have h : P.X 6+(((1/5) : ℚ) : ℝ)/2*P.arc 6 ≤ (((76823/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 1 rfl 6 true
  push_cast at h
  linarith only [h]

private theorem q197 : (1*P.X 6 + (21/100)*P.arc 6) ≤ (80157/1000000) := by
  have h : P.X 6+(((21/50) : ℚ) : ℝ)/2*P.arc 6 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 6 true
  push_cast at h
  linarith only [h]

private theorem q199 : (1*P.X 6 + (13/40)*P.arc 6) ≤ (171299/2000000) := by
  have h : P.X 6+(((13/20) : ℚ) : ℝ)/2*P.arc 6 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 6 true
  push_cast at h
  linarith only [h]

private theorem q211 : (1*P.Y 6 + (1/10)*P.arc 6) ≤ (76823/1000000) := by
  have h : P.Y 6+(((1/5) : ℚ) : ℝ)/2*P.arc 6 ≤ (((76823/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 1 rfl 6 false
  push_cast at h
  linarith only [h]

private theorem q213 : (1*P.Y 6 + (21/100)*P.arc 6) ≤ (80157/1000000) := by
  have h : P.Y 6+(((21/50) : ℚ) : ℝ)/2*P.arc 6 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 6 false
  push_cast at h
  linarith only [h]

private theorem q215 : (1*P.Y 6 + (13/40)*P.arc 6) ≤ (171299/2000000) := by
  have h : P.Y 6+(((13/20) : ℚ) : ℝ)/2*P.arc 6 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 6 false
  push_cast at h
  linarith only [h]

private theorem q225 : (1*P.X 7) ≤ (75789/1000000) := by
  have h : P.X 7+((0 : ℚ) : ℝ)/2*P.arc 7 ≤ (((75789/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 0 rfl 7 true
  push_cast at h
  linarith only [h]

private theorem q227 : (1*P.X 7 + (1/10)*P.arc 7) ≤ (76823/1000000) := by
  have h : P.X 7+(((1/5) : ℚ) : ℝ)/2*P.arc 7 ≤ (((76823/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 1 rfl 7 true
  push_cast at h
  linarith only [h]

private theorem q229 : (1*P.X 7 + (21/100)*P.arc 7) ≤ (80157/1000000) := by
  have h : P.X 7+(((21/50) : ℚ) : ℝ)/2*P.arc 7 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 7 true
  push_cast at h
  linarith only [h]

private theorem q231 : (1*P.X 7 + (13/40)*P.arc 7) ≤ (171299/2000000) := by
  have h : P.X 7+(((13/20) : ℚ) : ℝ)/2*P.arc 7 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 7 true
  push_cast at h
  linarith only [h]

private theorem q243 : (1*P.Y 7 + (1/10)*P.arc 7) ≤ (76823/1000000) := by
  have h : P.Y 7+(((1/5) : ℚ) : ℝ)/2*P.arc 7 ≤ (((76823/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 1 rfl 7 false
  push_cast at h
  linarith only [h]

include key mark in
private theorem q257 : (1*P.X 0 + 1*P.Y 0 + 1*P.X 7 + 1*P.Y 7) ≤ (108193/500000) := by
  have domain := profile P key mark
  have marked := marked_mem P key mark
  have h : (P.X 7+P.Y 7+(P.X 0+P.Y 0))+((0 : ℚ) : ℝ)*P.arc 0 ≤ (((108193/500000) : ℚ) : ℝ) := by
    exact P.dual_price 32 0 marked true rfl
  rw [sameArc_eq P key mark] at h
  push_cast at h
  linarith only [h]

include key mark in
private theorem q259 : (1*P.X 0 + 1*P.Y 0 + 1*P.X 7 + 1*P.Y 7 + (1/5)*P.arc 7) ≤ (218313/1000000) := by
  have domain := profile P key mark
  have marked := marked_mem P key mark
  have h : (P.X 7+P.Y 7+(P.X 0+P.Y 0))+(((1/5) : ℚ) : ℝ)*P.arc 0 ≤ (((218313/1000000) : ℚ) : ℝ) := by
    exact P.dual_price 33 0 marked true rfl
  rw [sameArc_eq P key mark] at h
  push_cast at h
  linarith only [h]

include key mark in
private theorem q261 : (1*P.X 0 + 1*P.Y 0 + 1*P.X 7 + 1*P.Y 7 + (21/50)*P.arc 7) ≤ (112247/500000) := by
  have domain := profile P key mark
  have marked := marked_mem P key mark
  have h : (P.X 7+P.Y 7+(P.X 0+P.Y 0))+(((21/50) : ℚ) : ℝ)*P.arc 0 ≤ (((112247/500000) : ℚ) : ℝ) := by
    exact P.dual_price 34 0 marked true rfl
  rw [sameArc_eq P key mark] at h
  push_cast at h
  linarith only [h]

include key mark in
private theorem q263 : (1*P.X 0 + 1*P.Y 0 + 1*P.X 7 + 1*P.Y 7 + (13/20)*P.arc 7) ≤ (23469/100000) := by
  have domain := profile P key mark
  have marked := marked_mem P key mark
  have h : (P.X 7+P.Y 7+(P.X 0+P.Y 0))+(((13/20) : ℚ) : ℝ)*P.arc 0 ≤ (((23469/100000) : ℚ) : ℝ) := by
    exact P.dual_price 35 0 marked true rfl
  rw [sameArc_eq P key mark] at h
  push_cast at h
  linarith only [h]

include key mark in
private theorem q273 : (1*P.X 0 + 1*P.Y 7) ≤ (50889/500000) := by
  have domain := profile P key mark
  have marked := marked_mem P key mark
  have h : (P.Y 7+P.X 0)+((0 : ℚ) : ℝ)*P.arc 0 ≤ (((50889/500000) : ℚ) : ℝ) := by
    exact P.dual_price 24 0 marked false rfl
  rw [sameArc_eq P key mark] at h
  push_cast at h
  linarith only [h]

include key mark in
private theorem q275 : (1*P.X 0 + 1*P.Y 7 + (1/5)*P.arc 7) ≤ (53079/500000) := by
  have domain := profile P key mark
  have marked := marked_mem P key mark
  have h : (P.Y 7+P.X 0)+(((1/5) : ℚ) : ℝ)*P.arc 0 ≤ (((53079/500000) : ℚ) : ℝ) := by
    exact P.dual_price 25 0 marked false rfl
  rw [sameArc_eq P key mark] at h
  push_cast at h
  linarith only [h]

include key mark in
private theorem q343 : (1*P.X 0 + 1*P.Y 0 + 1*P.X 1 + 1*P.Y 1 + 1*P.X 2 + 1*P.Y 7 + (13/40)*P.arc 2 + (13/40)*P.arc 7) ≤ (74857/200000) := by
  have ear0 := ear_mem_0 P key mark
  have h : (P.Y 7+(P.X 0+P.Y 0+(P.X 1+P.Y 1))-(-P.X 2))+(((13/20) : ℚ) : ℝ)/2*(P.arc 7+P.arc 2) ≤ (((74857/200000) : ℚ) : ℝ) := by
    exact P.short_price 19 0 ear0 true false true rfl
  push_cast at h
  linarith only [h]

include key mark in
private theorem q345 : (1*P.X 0 + 1*P.Y 0 + 1*P.X 1 + 1*P.Y 1 + 1*P.X 2 + 1*P.Y 7 + (1/2)*P.arc 2 + (1/2)*P.arc 7) ≤ (381229/1000000) := by
  have ear0 := ear_mem_0 P key mark
  have h : (P.Y 7+(P.X 0+P.Y 0+(P.X 1+P.Y 1))-(-P.X 2))+((1 : ℚ) : ℝ)/2*(P.arc 7+P.arc 2) ≤ (((381229/1000000) : ℚ) : ℝ) := by
    exact P.short_price 20 0 ear0 true false true rfl
  push_cast at h
  linarith only [h]

include key mark in
private theorem q347 : (1*P.X 0 + 1*P.Y 0 + 1*P.X 1 + 1*P.Y 1 + 1*P.X 2 + 1*P.Y 7 + (3/4)*P.arc 2 + (3/4)*P.arc 7) ≤ (49609/125000) := by
  have ear0 := ear_mem_0 P key mark
  have h : (P.Y 7+(P.X 0+P.Y 0+(P.X 1+P.Y 1))-(-P.X 2))+(((3/2) : ℚ) : ℝ)/2*(P.arc 7+P.arc 2) ≤ (((49609/125000) : ℚ) : ℝ) := by
    exact P.short_price 21 0 ear0 true false true rfl
  push_cast at h
  linarith only [h]

include key in
private theorem q426 : ((222861/500000)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2 + -1*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 0 2) ≤ (6519/100000) := by
  have tr02 := tri_0_2 P key
  have h := DiskCovering.N25.Lower.B16.Plane.Faces.sine_price P 2 tr02.2
  change (((222861/500000) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2-((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 0 2≤(((6519/100000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

include key in
private theorem q427 : ((132629/250000)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2 + -1*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 0 2) ≤ (64623/500000) := by
  have tr02 := tri_0_2 P key
  have h := DiskCovering.N25.Lower.B16.Plane.Faces.sine_price P 3 tr02.2
  change (((132629/250000) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2-((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 0 2≤(((64623/500000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

include key in
private theorem q428 : ((145959/200000)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2 + -1*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 0 2) ≤ (30039/100000) := by
  have tr02 := tri_0_2 P key
  have h := DiskCovering.N25.Lower.B16.Plane.Faces.sine_price P 4 tr02.2
  change (((145959/200000) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2-((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 0 2≤(((30039/100000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

include key in
private theorem q429 : ((125257/125000)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2 + -1*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 0 2) ≤ (553271/1000000) := by
  have tr02 := tri_0_2 P key
  have h := DiskCovering.N25.Lower.B16.Plane.Faces.sine_price P 5 tr02.2
  change (((125257/125000) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2-((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 0 2≤(((553271/1000000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

include key in
private theorem q430 : ((55393/40000)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2 + -1*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 0 2) ≤ (7387/8000) := by
  have tr02 := tri_0_2 P key
  have h := DiskCovering.N25.Lower.B16.Plane.Faces.sine_price P 6 tr02.2
  change (((55393/40000) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2-((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 0 2≤(((7387/8000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

include key in
private theorem q431 : ((318309/1000000)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 7 + -1*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 0 7) ≤ 0 := by
  have tr07 := tri_0_7 P key
  have h := DiskCovering.N25.Lower.B16.Plane.Faces.sine_price P 0 tr07.2
  change (((318309/1000000) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 7-((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 0 7≤((0 : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

include key in
private theorem q432 : ((5743/15625)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 7 + -1*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 0 7) ≤ (1711/100000) := by
  have tr07 := tri_0_7 P key
  have h := DiskCovering.N25.Lower.B16.Plane.Faces.sine_price P 1 tr07.2
  change (((5743/15625) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 7-((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 0 7≤(((1711/100000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

include key in
private theorem q433 : ((222861/500000)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 7 + -1*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 0 7) ≤ (6519/100000) := by
  have tr07 := tri_0_7 P key
  have h := DiskCovering.N25.Lower.B16.Plane.Faces.sine_price P 2 tr07.2
  change (((222861/500000) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 7-((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 0 7≤(((6519/100000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

include key in
private theorem q434 : ((132629/250000)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 7 + -1*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 0 7) ≤ (64623/500000) := by
  have tr07 := tri_0_7 P key
  have h := DiskCovering.N25.Lower.B16.Plane.Faces.sine_price P 3 tr07.2
  change (((132629/250000) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 7-((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 0 7≤(((64623/500000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

include key in
private theorem q446 : ((5743/15625)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 2 3 + -1*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 2 3) ≤ (1711/100000) := by
  have tr23 := tri_2_3 P key
  have h := DiskCovering.N25.Lower.B16.Plane.Faces.sine_price P 1 tr23.2
  change (((5743/15625) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 2 3-((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 2 3≤(((1711/100000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

include key in
private theorem q447 : ((222861/500000)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 2 3 + -1*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 2 3) ≤ (6519/100000) := by
  have tr23 := tri_2_3 P key
  have h := DiskCovering.N25.Lower.B16.Plane.Faces.sine_price P 2 tr23.2
  change (((222861/500000) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 2 3-((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 2 3≤(((6519/100000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

include key in
private theorem q448 : ((132629/250000)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 2 3 + -1*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 2 3) ≤ (64623/500000) := by
  have tr23 := tri_2_3 P key
  have h := DiskCovering.N25.Lower.B16.Plane.Faces.sine_price P 3 tr23.2
  change (((132629/250000) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 2 3-((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 2 3≤(((64623/500000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

include key in
private theorem q453 : ((5743/15625)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 3 4 + -1*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 3 4) ≤ (1711/100000) := by
  have tr34 := tri_3_4 P key
  have h := DiskCovering.N25.Lower.B16.Plane.Faces.sine_price P 1 tr34.2
  change (((5743/15625) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 3 4-((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 3 4≤(((1711/100000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

include key in
private theorem q454 : ((222861/500000)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 3 4 + -1*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 3 4) ≤ (6519/100000) := by
  have tr34 := tri_3_4 P key
  have h := DiskCovering.N25.Lower.B16.Plane.Faces.sine_price P 2 tr34.2
  change (((222861/500000) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 3 4-((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 3 4≤(((6519/100000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

include key in
private theorem q455 : ((132629/250000)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 3 4 + -1*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 3 4) ≤ (64623/500000) := by
  have tr34 := tri_3_4 P key
  have h := DiskCovering.N25.Lower.B16.Plane.Faces.sine_price P 3 tr34.2
  change (((132629/250000) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 3 4-((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 3 4≤(((64623/500000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

include key in
private theorem q460 : ((5743/15625)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 4 5 + -1*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 4 5) ≤ (1711/100000) := by
  have tr45 := tri_4_5 P key
  have h := DiskCovering.N25.Lower.B16.Plane.Faces.sine_price P 1 tr45.2
  change (((5743/15625) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 4 5-((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 4 5≤(((1711/100000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

include key in
private theorem q461 : ((222861/500000)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 4 5 + -1*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 4 5) ≤ (6519/100000) := by
  have tr45 := tri_4_5 P key
  have h := DiskCovering.N25.Lower.B16.Plane.Faces.sine_price P 2 tr45.2
  change (((222861/500000) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 4 5-((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 4 5≤(((6519/100000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

include key in
private theorem q462 : ((132629/250000)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 4 5 + -1*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 4 5) ≤ (64623/500000) := by
  have tr45 := tri_4_5 P key
  have h := DiskCovering.N25.Lower.B16.Plane.Faces.sine_price P 3 tr45.2
  change (((132629/250000) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 4 5-((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 4 5≤(((64623/500000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

include key in
private theorem q467 : ((5743/15625)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 5 6 + -1*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 5 6) ≤ (1711/100000) := by
  have tr56 := tri_5_6 P key
  have h := DiskCovering.N25.Lower.B16.Plane.Faces.sine_price P 1 tr56.2
  change (((5743/15625) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 5 6-((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 5 6≤(((1711/100000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

include key in
private theorem q468 : ((222861/500000)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 5 6 + -1*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 5 6) ≤ (6519/100000) := by
  have tr56 := tri_5_6 P key
  have h := DiskCovering.N25.Lower.B16.Plane.Faces.sine_price P 2 tr56.2
  change (((222861/500000) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 5 6-((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 5 6≤(((6519/100000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

include key in
private theorem q469 : ((132629/250000)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 5 6 + -1*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 5 6) ≤ (64623/500000) := by
  have tr56 := tri_5_6 P key
  have h := DiskCovering.N25.Lower.B16.Plane.Faces.sine_price P 3 tr56.2
  change (((132629/250000) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 5 6-((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 5 6≤(((64623/500000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

include key in
private theorem q474 : ((5743/15625)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 6 7 + -1*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 6 7) ≤ (1711/100000) := by
  have tr67 := tri_6_7 P key
  have h := DiskCovering.N25.Lower.B16.Plane.Faces.sine_price P 1 tr67.2
  change (((5743/15625) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 6 7-((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 6 7≤(((1711/100000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

include key in
private theorem q475 : ((222861/500000)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 6 7 + -1*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 6 7) ≤ (6519/100000) := by
  have tr67 := tri_6_7 P key
  have h := DiskCovering.N25.Lower.B16.Plane.Faces.sine_price P 2 tr67.2
  change (((222861/500000) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 6 7-((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 6 7≤(((6519/100000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

include key in
private theorem q476 : ((132629/250000)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 6 7 + -1*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 6 7) ≤ (64623/500000) := by
  have tr67 := tri_6_7 P key
  have h := DiskCovering.N25.Lower.B16.Plane.Faces.sine_price P 3 tr67.2
  change (((132629/250000) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 6 7-((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 6 7≤(((64623/500000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

include key in
private theorem q481 : (1*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 0 2 + 1*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 0 7 + 1*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 2 3 + 1*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 3 4 + 1*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 4 5 + 1*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 5 6 + 1*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 6 7) ≤ 2 := by
  have rim := rim_bound P key
  linarith only [rim]

private theorem q604 : (1*P.X 2 + 1*P.Y 2 + (1/4)*P.arc 2 + (-3/100)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 2 3) ≤ (129893/1000000) := by
  have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 3 2
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
  change P.X 2+P.Y 2+(((1/4) : ℚ) : ℝ)*P.arc 2-(((3/100) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 2 3≤(((129893/1000000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

private theorem q605 : (1*P.X 2 + 1*P.Y 2 + (1/4)*P.arc 2 + (-3/50)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 2 3) ≤ (105431/1000000) := by
  have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 4 2
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
  change P.X 2+P.Y 2+(((1/4) : ℚ) : ℝ)*P.arc 2-(((3/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 2 3≤(((105431/1000000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

private theorem q606 : (1*P.X 2 + 1*P.Y 2 + (1/4)*P.arc 2 + (-1/10)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 2 3) ≤ (38031/500000) := by
  have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 5 2
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
  change P.X 2+P.Y 2+(((1/4) : ℚ) : ℝ)*P.arc 2-(((1/10) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 2 3≤(((38031/500000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

private theorem q612 : (1*P.X 2 + 1*P.Y 2 + (1/2)*P.arc 2 + (-3/100)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 2 3) ≤ (138473/1000000) := by
  have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 8 2
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
  change P.X 2+P.Y 2+(((1/2) : ℚ) : ℝ)*P.arc 2-(((3/100) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 2 3≤(((138473/1000000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

private theorem q613 : (1*P.X 2 + 1*P.Y 2 + (1/2)*P.arc 2 + (-3/50)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 2 3) ≤ (56863/500000) := by
  have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 9 2
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
  change P.X 2+P.Y 2+(((1/2) : ℚ) : ℝ)*P.arc 2-(((3/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 2 3≤(((56863/500000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

private theorem q615 : (1*P.X 2 + 1*P.Y 2 + (1/2)*P.arc 2 + (-7/50)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 2 3) ≤ (1483/25000) := by
  have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 11 2
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
  change P.X 2+P.Y 2+(((1/2) : ℚ) : ℝ)*P.arc 2-(((7/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 2 3≤(((1483/25000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

private theorem q616 : (1*P.X 2 + 1*P.Y 2 + (1/2)*P.arc 2 + (-9/50)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 2 3) ≤ (10029/250000) := by
  have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 12 2
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
  change P.X 2+P.Y 2+(((1/2) : ℚ) : ℝ)*P.arc 2-(((9/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 2 3≤(((10029/250000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

private theorem q620 : (1*P.X 2 + 1*P.Y 2 + (3/4)*P.arc 2 + (-3/100)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 2 3) ≤ (37837/250000) := by
  have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 13 2
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
  change P.X 2+P.Y 2+(((3/4) : ℚ) : ℝ)*P.arc 2-(((3/100) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 2 3≤(((37837/250000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

private theorem q621 : (1*P.X 2 + 1*P.Y 2 + (3/4)*P.arc 2 + (-3/50)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 2 3) ≤ (63141/500000) := by
  have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 14 2
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
  change P.X 2+P.Y 2+(((3/4) : ℚ) : ℝ)*P.arc 2-(((3/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 2 3≤(((63141/500000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

private theorem q629 : (1*P.X 2 + 1*P.Y 2 + 1*P.arc 2 + (-3/50)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 2 3) ≤ (141577/1000000) := by
  have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 18 2
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
  change P.X 2+P.Y 2+((1 : ℚ) : ℝ)*P.arc 2-(((3/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 2 3≤(((141577/1000000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

private theorem q630 : (1*P.X 2 + 1*P.Y 2 + 1*P.arc 2 + (-1/10)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 2 3) ≤ (111709/1000000) := by
  have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 19 2
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
  change P.X 2+P.Y 2+((1 : ℚ) : ℝ)*P.arc 2-(((1/10) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 2 3≤(((111709/1000000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

private theorem q637 : (1*P.X 2 + 1*P.Y 2 + (3/2)*P.arc 2 + (-3/50)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 2 3) ≤ (176077/1000000) := by
  have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 22 2
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
  change P.X 2+P.Y 2+(((3/2) : ℚ) : ℝ)*P.arc 2-(((3/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 2 3≤(((176077/1000000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

private theorem q638 : (1*P.X 2 + 1*P.Y 2 + (3/2)*P.arc 2 + (-1/10)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 2 3) ≤ (73129/500000) := by
  have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 23 2
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
  change P.X 2+P.Y 2+(((3/2) : ℚ) : ℝ)*P.arc 2-(((1/10) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 2 3≤(((73129/500000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

private theorem q646 : (1*P.X 2 + 1*P.Y 2 + (11/5)*P.arc 2 + (-1/10)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 2 3) ≤ (197879/1000000) := by
  have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 25 2
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
  change P.X 2+P.Y 2+(((11/5) : ℚ) : ℝ)*P.arc 2-(((1/10) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 2 3≤(((197879/1000000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

private theorem q660 : (1*P.X 3 + 1*P.Y 3 + (1/4)*P.arc 3 + (-3/100)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 3 4) ≤ (129893/1000000) := by
  have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 3 3
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
  change P.X 3+P.Y 3+(((1/4) : ℚ) : ℝ)*P.arc 3-(((3/100) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 3 4≤(((129893/1000000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

private theorem q668 : (1*P.X 3 + 1*P.Y 3 + (1/2)*P.arc 3 + (-3/100)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 3 4) ≤ (138473/1000000) := by
  have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 8 3
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
  change P.X 3+P.Y 3+(((1/2) : ℚ) : ℝ)*P.arc 3-(((3/100) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 3 4≤(((138473/1000000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

private theorem q669 : (1*P.X 3 + 1*P.Y 3 + (1/2)*P.arc 3 + (-3/50)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 3 4) ≤ (56863/500000) := by
  have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 9 3
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
  change P.X 3+P.Y 3+(((1/2) : ℚ) : ℝ)*P.arc 3-(((3/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 3 4≤(((56863/500000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

private theorem q671 : (1*P.X 3 + 1*P.Y 3 + (1/2)*P.arc 3 + (-7/50)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 3 4) ≤ (1483/25000) := by
  have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 11 3
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
  change P.X 3+P.Y 3+(((1/2) : ℚ) : ℝ)*P.arc 3-(((7/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 3 4≤(((1483/25000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

private theorem q672 : (1*P.X 3 + 1*P.Y 3 + (1/2)*P.arc 3 + (-9/50)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 3 4) ≤ (10029/250000) := by
  have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 12 3
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
  change P.X 3+P.Y 3+(((1/2) : ℚ) : ℝ)*P.arc 3-(((9/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 3 4≤(((10029/250000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

private theorem q676 : (1*P.X 3 + 1*P.Y 3 + (3/4)*P.arc 3 + (-3/100)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 3 4) ≤ (37837/250000) := by
  have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 13 3
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
  change P.X 3+P.Y 3+(((3/4) : ℚ) : ℝ)*P.arc 3-(((3/100) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 3 4≤(((37837/250000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

private theorem q677 : (1*P.X 3 + 1*P.Y 3 + (3/4)*P.arc 3 + (-3/50)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 3 4) ≤ (63141/500000) := by
  have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 14 3
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
  change P.X 3+P.Y 3+(((3/4) : ℚ) : ℝ)*P.arc 3-(((3/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 3 4≤(((63141/500000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

private theorem q685 : (1*P.X 3 + 1*P.Y 3 + 1*P.arc 3 + (-3/50)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 3 4) ≤ (141577/1000000) := by
  have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 18 3
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
  change P.X 3+P.Y 3+((1 : ℚ) : ℝ)*P.arc 3-(((3/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 3 4≤(((141577/1000000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

private theorem q686 : (1*P.X 3 + 1*P.Y 3 + 1*P.arc 3 + (-1/10)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 3 4) ≤ (111709/1000000) := by
  have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 19 3
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
  change P.X 3+P.Y 3+((1 : ℚ) : ℝ)*P.arc 3-(((1/10) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 3 4≤(((111709/1000000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

private theorem q693 : (1*P.X 3 + 1*P.Y 3 + (3/2)*P.arc 3 + (-3/50)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 3 4) ≤ (176077/1000000) := by
  have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 22 3
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
  change P.X 3+P.Y 3+(((3/2) : ℚ) : ℝ)*P.arc 3-(((3/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 3 4≤(((176077/1000000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

private theorem q702 : (1*P.X 3 + 1*P.Y 3 + (11/5)*P.arc 3 + (-1/10)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 3 4) ≤ (197879/1000000) := by
  have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 25 3
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
  change P.X 3+P.Y 3+(((11/5) : ℚ) : ℝ)*P.arc 3-(((1/10) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 3 4≤(((197879/1000000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

private theorem q716 : (1*P.X 4 + 1*P.Y 4 + (1/4)*P.arc 4 + (-3/100)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 4 5) ≤ (129893/1000000) := by
  have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 3 4
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
  change P.X 4+P.Y 4+(((1/4) : ℚ) : ℝ)*P.arc 4-(((3/100) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 4 5≤(((129893/1000000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

private theorem q724 : (1*P.X 4 + 1*P.Y 4 + (1/2)*P.arc 4 + (-3/100)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 4 5) ≤ (138473/1000000) := by
  have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 8 4
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
  change P.X 4+P.Y 4+(((1/2) : ℚ) : ℝ)*P.arc 4-(((3/100) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 4 5≤(((138473/1000000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

private theorem q725 : (1*P.X 4 + 1*P.Y 4 + (1/2)*P.arc 4 + (-3/50)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 4 5) ≤ (56863/500000) := by
  have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 9 4
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
  change P.X 4+P.Y 4+(((1/2) : ℚ) : ℝ)*P.arc 4-(((3/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 4 5≤(((56863/500000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

private theorem q727 : (1*P.X 4 + 1*P.Y 4 + (1/2)*P.arc 4 + (-7/50)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 4 5) ≤ (1483/25000) := by
  have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 11 4
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
  change P.X 4+P.Y 4+(((1/2) : ℚ) : ℝ)*P.arc 4-(((7/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 4 5≤(((1483/25000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

private theorem q728 : (1*P.X 4 + 1*P.Y 4 + (1/2)*P.arc 4 + (-9/50)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 4 5) ≤ (10029/250000) := by
  have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 12 4
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
  change P.X 4+P.Y 4+(((1/2) : ℚ) : ℝ)*P.arc 4-(((9/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 4 5≤(((10029/250000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

private theorem q732 : (1*P.X 4 + 1*P.Y 4 + (3/4)*P.arc 4 + (-3/100)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 4 5) ≤ (37837/250000) := by
  have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 13 4
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
  change P.X 4+P.Y 4+(((3/4) : ℚ) : ℝ)*P.arc 4-(((3/100) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 4 5≤(((37837/250000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

private theorem q733 : (1*P.X 4 + 1*P.Y 4 + (3/4)*P.arc 4 + (-3/50)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 4 5) ≤ (63141/500000) := by
  have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 14 4
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
  change P.X 4+P.Y 4+(((3/4) : ℚ) : ℝ)*P.arc 4-(((3/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 4 5≤(((63141/500000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

private theorem q740 : (1*P.X 4 + 1*P.Y 4 + 1*P.arc 4 + (-3/100)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 4 5) ≤ (83437/500000) := by
  have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 17 4
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
  change P.X 4+P.Y 4+((1 : ℚ) : ℝ)*P.arc 4-(((3/100) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 4 5≤(((83437/500000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

private theorem q741 : (1*P.X 4 + 1*P.Y 4 + 1*P.arc 4 + (-3/50)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 4 5) ≤ (141577/1000000) := by
  have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 18 4
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
  change P.X 4+P.Y 4+((1 : ℚ) : ℝ)*P.arc 4-(((3/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 4 5≤(((141577/1000000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

private theorem q742 : (1*P.X 4 + 1*P.Y 4 + 1*P.arc 4 + (-1/10)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 4 5) ≤ (111709/1000000) := by
  have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 19 4
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
  change P.X 4+P.Y 4+((1 : ℚ) : ℝ)*P.arc 4-(((1/10) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 4 5≤(((111709/1000000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

private theorem q749 : (1*P.X 4 + 1*P.Y 4 + (3/2)*P.arc 4 + (-3/50)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 4 5) ≤ (176077/1000000) := by
  have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 22 4
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
  change P.X 4+P.Y 4+(((3/2) : ℚ) : ℝ)*P.arc 4-(((3/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 4 5≤(((176077/1000000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

private theorem q751 : (1*P.X 4 + 1*P.Y 4 + (3/2)*P.arc 4 + (-7/50)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 4 5) ≤ (123523/1000000) := by
  have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 24 4
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
  change P.X 4+P.Y 4+(((3/2) : ℚ) : ℝ)*P.arc 4-(((7/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 4 5≤(((123523/1000000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

private theorem q758 : (1*P.X 4 + 1*P.Y 4 + (11/5)*P.arc 4 + (-1/10)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 4 5) ≤ (197879/1000000) := by
  have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 25 4
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
  change P.X 4+P.Y 4+(((11/5) : ℚ) : ℝ)*P.arc 4-(((1/10) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 4 5≤(((197879/1000000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

private theorem q759 : (1*P.X 4 + 1*P.Y 4 + (11/5)*P.arc 4 + (-7/50)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 4 5) ≤ (35213/200000) := by
  have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 26 4
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
  change P.X 4+P.Y 4+(((11/5) : ℚ) : ℝ)*P.arc 4-(((7/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 4 5≤(((35213/200000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

private theorem q772 : (1*P.X 5 + 1*P.Y 5 + (1/4)*P.arc 5 + (-3/100)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 5 6) ≤ (129893/1000000) := by
  have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 3 5
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
  change P.X 5+P.Y 5+(((1/4) : ℚ) : ℝ)*P.arc 5-(((3/100) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 5 6≤(((129893/1000000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

private theorem q780 : (1*P.X 5 + 1*P.Y 5 + (1/2)*P.arc 5 + (-3/100)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 5 6) ≤ (138473/1000000) := by
  have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 8 5
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
  change P.X 5+P.Y 5+(((1/2) : ℚ) : ℝ)*P.arc 5-(((3/100) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 5 6≤(((138473/1000000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

private theorem q781 : (1*P.X 5 + 1*P.Y 5 + (1/2)*P.arc 5 + (-3/50)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 5 6) ≤ (56863/500000) := by
  have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 9 5
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
  change P.X 5+P.Y 5+(((1/2) : ℚ) : ℝ)*P.arc 5-(((3/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 5 6≤(((56863/500000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

private theorem q783 : (1*P.X 5 + 1*P.Y 5 + (1/2)*P.arc 5 + (-7/50)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 5 6) ≤ (1483/25000) := by
  have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 11 5
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
  change P.X 5+P.Y 5+(((1/2) : ℚ) : ℝ)*P.arc 5-(((7/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 5 6≤(((1483/25000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

private theorem q784 : (1*P.X 5 + 1*P.Y 5 + (1/2)*P.arc 5 + (-9/50)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 5 6) ≤ (10029/250000) := by
  have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 12 5
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
  change P.X 5+P.Y 5+(((1/2) : ℚ) : ℝ)*P.arc 5-(((9/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 5 6≤(((10029/250000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

private theorem q788 : (1*P.X 5 + 1*P.Y 5 + (3/4)*P.arc 5 + (-3/100)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 5 6) ≤ (37837/250000) := by
  have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 13 5
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
  change P.X 5+P.Y 5+(((3/4) : ℚ) : ℝ)*P.arc 5-(((3/100) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 5 6≤(((37837/250000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

private theorem q789 : (1*P.X 5 + 1*P.Y 5 + (3/4)*P.arc 5 + (-3/50)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 5 6) ≤ (63141/500000) := by
  have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 14 5
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
  change P.X 5+P.Y 5+(((3/4) : ℚ) : ℝ)*P.arc 5-(((3/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 5 6≤(((63141/500000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

private theorem q797 : (1*P.X 5 + 1*P.Y 5 + 1*P.arc 5 + (-3/50)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 5 6) ≤ (141577/1000000) := by
  have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 18 5
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
  change P.X 5+P.Y 5+((1 : ℚ) : ℝ)*P.arc 5-(((3/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 5 6≤(((141577/1000000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

private theorem q798 : (1*P.X 5 + 1*P.Y 5 + 1*P.arc 5 + (-1/10)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 5 6) ≤ (111709/1000000) := by
  have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 19 5
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
  change P.X 5+P.Y 5+((1 : ℚ) : ℝ)*P.arc 5-(((1/10) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 5 6≤(((111709/1000000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

private theorem q805 : (1*P.X 5 + 1*P.Y 5 + (3/2)*P.arc 5 + (-3/50)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 5 6) ≤ (176077/1000000) := by
  have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 22 5
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
  change P.X 5+P.Y 5+(((3/2) : ℚ) : ℝ)*P.arc 5-(((3/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 5 6≤(((176077/1000000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

private theorem q807 : (1*P.X 5 + 1*P.Y 5 + (3/2)*P.arc 5 + (-7/50)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 5 6) ≤ (123523/1000000) := by
  have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 24 5
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
  change P.X 5+P.Y 5+(((3/2) : ℚ) : ℝ)*P.arc 5-(((7/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 5 6≤(((123523/1000000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

private theorem q814 : (1*P.X 5 + 1*P.Y 5 + (11/5)*P.arc 5 + (-1/10)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 5 6) ≤ (197879/1000000) := by
  have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 25 5
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
  change P.X 5+P.Y 5+(((11/5) : ℚ) : ℝ)*P.arc 5-(((1/10) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 5 6≤(((197879/1000000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

private theorem q815 : (1*P.X 5 + 1*P.Y 5 + (11/5)*P.arc 5 + (-7/50)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 5 6) ≤ (35213/200000) := by
  have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 26 5
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
  change P.X 5+P.Y 5+(((11/5) : ℚ) : ℝ)*P.arc 5-(((7/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 5 6≤(((35213/200000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

private theorem q828 : (1*P.X 6 + 1*P.Y 6 + (1/4)*P.arc 6 + (-3/100)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 6 7) ≤ (129893/1000000) := by
  have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 3 6
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
  change P.X 6+P.Y 6+(((1/4) : ℚ) : ℝ)*P.arc 6-(((3/100) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 6 7≤(((129893/1000000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

private theorem q836 : (1*P.X 6 + 1*P.Y 6 + (1/2)*P.arc 6 + (-3/100)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 6 7) ≤ (138473/1000000) := by
  have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 8 6
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
  change P.X 6+P.Y 6+(((1/2) : ℚ) : ℝ)*P.arc 6-(((3/100) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 6 7≤(((138473/1000000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

private theorem q837 : (1*P.X 6 + 1*P.Y 6 + (1/2)*P.arc 6 + (-3/50)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 6 7) ≤ (56863/500000) := by
  have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 9 6
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
  change P.X 6+P.Y 6+(((1/2) : ℚ) : ℝ)*P.arc 6-(((3/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 6 7≤(((56863/500000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

private theorem q839 : (1*P.X 6 + 1*P.Y 6 + (1/2)*P.arc 6 + (-7/50)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 6 7) ≤ (1483/25000) := by
  have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 11 6
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
  change P.X 6+P.Y 6+(((1/2) : ℚ) : ℝ)*P.arc 6-(((7/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 6 7≤(((1483/25000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

private theorem q840 : (1*P.X 6 + 1*P.Y 6 + (1/2)*P.arc 6 + (-9/50)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 6 7) ≤ (10029/250000) := by
  have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 12 6
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
  change P.X 6+P.Y 6+(((1/2) : ℚ) : ℝ)*P.arc 6-(((9/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 6 7≤(((10029/250000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

private theorem q844 : (1*P.X 6 + 1*P.Y 6 + (3/4)*P.arc 6 + (-3/100)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 6 7) ≤ (37837/250000) := by
  have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 13 6
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
  change P.X 6+P.Y 6+(((3/4) : ℚ) : ℝ)*P.arc 6-(((3/100) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 6 7≤(((37837/250000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

private theorem q845 : (1*P.X 6 + 1*P.Y 6 + (3/4)*P.arc 6 + (-3/50)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 6 7) ≤ (63141/500000) := by
  have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 14 6
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
  change P.X 6+P.Y 6+(((3/4) : ℚ) : ℝ)*P.arc 6-(((3/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 6 7≤(((63141/500000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

private theorem q853 : (1*P.X 6 + 1*P.Y 6 + 1*P.arc 6 + (-3/50)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 6 7) ≤ (141577/1000000) := by
  have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 18 6
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
  change P.X 6+P.Y 6+((1 : ℚ) : ℝ)*P.arc 6-(((3/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 6 7≤(((141577/1000000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

private theorem q854 : (1*P.X 6 + 1*P.Y 6 + 1*P.arc 6 + (-1/10)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 6 7) ≤ (111709/1000000) := by
  have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 19 6
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
  change P.X 6+P.Y 6+((1 : ℚ) : ℝ)*P.arc 6-(((1/10) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 6 7≤(((111709/1000000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

private theorem q861 : (1*P.X 6 + 1*P.Y 6 + (3/2)*P.arc 6 + (-3/50)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 6 7) ≤ (176077/1000000) := by
  have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 22 6
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
  change P.X 6+P.Y 6+(((3/2) : ℚ) : ℝ)*P.arc 6-(((3/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 6 7≤(((176077/1000000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

private theorem q862 : (1*P.X 6 + 1*P.Y 6 + (3/2)*P.arc 6 + (-1/10)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 6 7) ≤ (73129/500000) := by
  have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 23 6
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
  change P.X 6+P.Y 6+(((3/2) : ℚ) : ℝ)*P.arc 6-(((1/10) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 6 7≤(((73129/500000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

private theorem q863 : (1*P.X 6 + 1*P.Y 6 + (3/2)*P.arc 6 + (-7/50)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 6 7) ≤ (123523/1000000) := by
  have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 24 6
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
  change P.X 6+P.Y 6+(((3/2) : ℚ) : ℝ)*P.arc 6-(((7/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 6 7≤(((123523/1000000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

private theorem q870 : (1*P.X 6 + 1*P.Y 6 + (11/5)*P.arc 6 + (-1/10)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 6 7) ≤ (197879/1000000) := by
  have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 25 6
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
  change P.X 6+P.Y 6+(((11/5) : ℚ) : ℝ)*P.arc 6-(((1/10) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 6 7≤(((197879/1000000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

private theorem q871 : (1*P.X 6 + 1*P.Y 6 + (11/5)*P.arc 6 + (-7/50)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 6 7) ≤ (35213/200000) := by
  have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 26 6
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
  change P.X 6+P.Y 6+(((11/5) : ℚ) : ℝ)*P.arc 6-(((7/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 6 7≤(((35213/200000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

private theorem q879 : (1*P.X 7 + 1*P.Y 7 + (-7/50)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 7) ≤ (48163/1000000) := by
  have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 0 7
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
  change P.X 7+P.Y 7+((0 : ℚ) : ℝ)*P.arc 7-(((7/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 7 0≤(((48163/1000000) : ℚ) : ℝ) at h
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.chord_swap P 7 0] at h
  push_cast at h
  linarith only [h]

private theorem q880 : (1*P.X 7 + 1*P.Y 7 + (-9/50)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 7) ≤ (867/31250) := by
  have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 1 7
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
  change P.X 7+P.Y 7+((0 : ℚ) : ℝ)*P.arc 7-(((9/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 7 0≤(((867/31250) : ℚ) : ℝ) at h
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.chord_swap P 7 0] at h
  push_cast at h
  linarith only [h]

private theorem q881 : (1*P.X 7 + 1*P.Y 7 + (-11/50)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 7) ≤ (3083/250000) := by
  have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 2 7
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
  change P.X 7+P.Y 7+((0 : ℚ) : ℝ)*P.arc 7-(((11/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 7 0≤(((3083/250000) : ℚ) : ℝ) at h
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.chord_swap P 7 0] at h
  push_cast at h
  linarith only [h]

private theorem q885 : (1*P.X 7 + 1*P.Y 7 + (1/4)*P.arc 7 + (-3/50)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 7) ≤ (105431/1000000) := by
  have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 4 7
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
  change P.X 7+P.Y 7+(((1/4) : ℚ) : ℝ)*P.arc 7-(((3/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 7 0≤(((105431/1000000) : ℚ) : ℝ) at h
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.chord_swap P 7 0] at h
  push_cast at h
  linarith only [h]

private theorem q886 : (1*P.X 7 + 1*P.Y 7 + (1/4)*P.arc 7 + (-1/10)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 7) ≤ (38031/500000) := by
  have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 5 7
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
  change P.X 7+P.Y 7+(((1/4) : ℚ) : ℝ)*P.arc 7-(((1/10) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 7 0≤(((38031/500000) : ℚ) : ℝ) at h
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.chord_swap P 7 0] at h
  push_cast at h
  linarith only [h]

private theorem q887 : (1*P.X 7 + 1*P.Y 7 + (1/4)*P.arc 7 + (-7/50)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 7) ≤ (25531/500000) := by
  have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 6 7
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
  change P.X 7+P.Y 7+(((1/4) : ℚ) : ℝ)*P.arc 7-(((7/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 7 0≤(((25531/500000) : ℚ) : ℝ) at h
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.chord_swap P 7 0] at h
  push_cast at h
  linarith only [h]

private theorem q888 : (1*P.X 7 + 1*P.Y 7 + (1/4)*P.arc 7 + (-9/50)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 7) ≤ (30881/1000000) := by
  have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 7 7
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
  change P.X 7+P.Y 7+(((1/4) : ℚ) : ℝ)*P.arc 7-(((9/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 7 0≤(((30881/1000000) : ℚ) : ℝ) at h
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.chord_swap P 7 0] at h
  push_cast at h
  linarith only [h]

private theorem q894 : (1*P.X 7 + 1*P.Y 7 + (1/2)*P.arc 7 + (-1/10)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 7) ≤ (84169/1000000) := by
  have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 10 7
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
  change P.X 7+P.Y 7+(((1/2) : ℚ) : ℝ)*P.arc 7-(((1/10) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 7 0≤(((84169/1000000) : ℚ) : ℝ) at h
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.chord_swap P 7 0] at h
  push_cast at h
  linarith only [h]

private theorem q895 : (1*P.X 7 + 1*P.Y 7 + (1/2)*P.arc 7 + (-7/50)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 7) ≤ (1483/25000) := by
  have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 11 7
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
  change P.X 7+P.Y 7+(((1/2) : ℚ) : ℝ)*P.arc 7-(((7/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 7 0≤(((1483/25000) : ℚ) : ℝ) at h
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.chord_swap P 7 0] at h
  push_cast at h
  linarith only [h]

private theorem q896 : (1*P.X 7 + 1*P.Y 7 + (1/2)*P.arc 7 + (-9/50)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 7) ≤ (10029/250000) := by
  have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 12 7
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
  change P.X 7+P.Y 7+(((1/2) : ℚ) : ℝ)*P.arc 7-(((9/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 7 0≤(((10029/250000) : ℚ) : ℝ) at h
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.chord_swap P 7 0] at h
  push_cast at h
  linarith only [h]

private theorem q902 : (1*P.X 7 + 1*P.Y 7 + (3/4)*P.arc 7 + (-1/10)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 7) ≤ (3017/31250) := by
  have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 15 7
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
  change P.X 7+P.Y 7+(((3/4) : ℚ) : ℝ)*P.arc 7-(((1/10) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 7 0≤(((3017/31250) : ℚ) : ℝ) at h
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.chord_swap P 7 0] at h
  push_cast at h
  linarith only [h]

private theorem q903 : (1*P.X 7 + 1*P.Y 7 + (3/4)*P.arc 7 + (-7/50)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 7) ≤ (72139/1000000) := by
  have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 16 7
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
  change P.X 7+P.Y 7+(((3/4) : ℚ) : ℝ)*P.arc 7-(((7/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 7 0≤(((72139/1000000) : ℚ) : ℝ) at h
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.chord_swap P 7 0] at h
  push_cast at h
  linarith only [h]

include key mark in
private theorem q1015 : (1*P.X 0 + 1*P.Y 0 + 1*P.X 1 + 1*P.Y 1 + (3/2)*P.X 2 + (3/2)*P.Y 7 + (1/4)*P.arc 2 + (1/4)*P.arc 7) ≤ (433623/1000000) := by
  have ear0 := ear_mem_0 P key mark
  have h := DiskCovering.N25.Lower.B16.Plane.Endpoint.joint P (DiskCovering.N25.Lower.B16.Plane.Endpoint.Selector.four 1) 0 ear0 true false
  change (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((((1/2) : ℚ) : ℝ)*P.arc 7+((3 : ℚ) : ℝ)*P.Y 7)+((((1/2) : ℚ) : ℝ)*P.arc 2+((3 : ℚ) : ℝ)*P.X 2))/2≤(((431623/1000000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

include key mark in
private theorem q1104 : ((21/10)*P.X 0 + 1*P.Y 0 + 1*P.X 1 + 1*P.Y 1 + (11/10)*P.X 2 + (1/2)*P.arc 2 + (1/2)*P.arc 7) ≤ (197173/500000) := by
  have ear0 := ear_mem_0 P key mark
  have h := DiskCovering.N25.Lower.B16.Plane.Endpoint.joint P (DiskCovering.N25.Lower.B16.Plane.Endpoint.Selector.original 0) 0 ear0 false false
  change (P.X 0+P.Y 0+(P.X 1+P.Y 1))+((((1 : ℚ) : ℝ)*P.arc 0+(((11/5) : ℚ) : ℝ)*P.X 0)+(((1 : ℚ) : ℝ)*P.arc 2+(((11/5) : ℚ) : ℝ)*P.X 2))/2≤(((197173/500000) : ℚ) : ℝ) at h
  rw [sameArc_eq P key mark] at h
  push_cast at h
  linarith only [h]

include key mark in
private theorem q1146 : (1*P.X 0 + 1*P.Y 0 + 1*P.X 1 + (21/10)*P.Y 1 + (11/10)*P.Y 7 + (1/2)*P.arc 1 + (1/2)*P.arc 7 + (-92004917/500000000)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2) ≤ (105168083/500000000) := by
  have ear0 := ear_mem_0 P key mark
  have h := DiskCovering.N25.Lower.B16.Plane.Endpoint.coupled P (DiskCovering.N25.Lower.B16.Plane.Endpoint.Selector.original 0) 3 (105168083/500000000) (197173/500000) (by decide +kernel) (by decide +kernel) 0 ear0 true true
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.ear_eq] at h
  change (P.X 0+P.Y 0+(P.X 1+P.Y 1))+((((1 : ℚ) : ℝ)*P.arc 7+(((11/5) : ℚ) : ℝ)*P.Y 7)+(((1 : ℚ) : ℝ)*P.arc 1+(((11/5) : ℚ) : ℝ)*P.Y 1))/2+((((105168083/500000000) : ℚ) : ℝ)-(((197173/500000) : ℚ) : ℝ))*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2≤(((105168083/500000000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

include key mark in
private theorem q1147 : (1*P.X 0 + 1*P.Y 0 + 1*P.X 1 + (5/2)*P.Y 1 + (3/2)*P.Y 7 + (1/2)*P.arc 1 + (1/2)*P.arc 7 + (-18439881/100000000)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2) ≤ (25887019/100000000) := by
  have ear0 := ear_mem_0 P key mark
  have h := DiskCovering.N25.Lower.B16.Plane.Endpoint.coupled P (DiskCovering.N25.Lower.B16.Plane.Endpoint.Selector.original 1) 3 (25887019/100000000) (443269/1000000) (by decide +kernel) (by decide +kernel) 0 ear0 true true
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.ear_eq] at h
  change (P.X 0+P.Y 0+(P.X 1+P.Y 1))+((((1 : ℚ) : ℝ)*P.arc 7+((3 : ℚ) : ℝ)*P.Y 7)+(((1 : ℚ) : ℝ)*P.arc 1+((3 : ℚ) : ℝ)*P.Y 1))/2+((((25887019/100000000) : ℚ) : ℝ)-(((443269/1000000) : ℚ) : ℝ))*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2≤(((25887019/100000000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

include key mark in
private theorem q1151 : (1*P.X 0 + 1*P.Y 0 + 1*P.X 1 + (9/5)*P.Y 1 + (4/5)*P.Y 7 + (17/20)*P.arc 1 + (17/20)*P.arc 7 + (-832517/5000000)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2) ≤ (1103913/5000000) := by
  have ear0 := ear_mem_0 P key mark
  have h := DiskCovering.N25.Lower.B16.Plane.Endpoint.coupled P (DiskCovering.N25.Lower.B16.Plane.Endpoint.Selector.original 3) 5 (1103913/5000000) (193643/500000) (by decide +kernel) (by decide +kernel) 0 ear0 true true
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.ear_eq] at h
  change (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((((17/10) : ℚ) : ℝ)*P.arc 7+(((8/5) : ℚ) : ℝ)*P.Y 7)+((((17/10) : ℚ) : ℝ)*P.arc 1+(((8/5) : ℚ) : ℝ)*P.Y 1))/2+((((1103913/5000000) : ℚ) : ℝ)-(((193643/500000) : ℚ) : ℝ))*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2≤(((1103913/5000000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

include key mark in
private theorem q1152 : (1*P.X 0 + 1*P.Y 0 + 1*P.X 1 + (21/10)*P.Y 1 + (11/10)*P.Y 7 + (17/20)*P.arc 1 + (17/20)*P.arc 7 + (-8207651/50000000)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2) ≤ (12728649/50000000) := by
  have ear0 := ear_mem_0 P key mark
  have h := DiskCovering.N25.Lower.B16.Plane.Endpoint.coupled P (DiskCovering.N25.Lower.B16.Plane.Endpoint.Selector.original 4) 5 (12728649/50000000) (209363/500000) (by decide +kernel) (by decide +kernel) 0 ear0 true true
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.ear_eq] at h
  change (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((((17/10) : ℚ) : ℝ)*P.arc 7+(((11/5) : ℚ) : ℝ)*P.Y 7)+((((17/10) : ℚ) : ℝ)*P.arc 1+(((11/5) : ℚ) : ℝ)*P.Y 1))/2+((((12728649/50000000) : ℚ) : ℝ)-(((209363/500000) : ℚ) : ℝ))*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2≤(((12728649/50000000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

include key mark in
private theorem q1153 : (1*P.X 0 + 1*P.Y 0 + 1*P.X 1 + (5/2)*P.Y 1 + (3/2)*P.Y 7 + (17/20)*P.arc 1 + (17/20)*P.arc 7 + (-4081637/25000000)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2) ≤ (7615913/25000000) := by
  have ear0 := ear_mem_0 P key mark
  have h := DiskCovering.N25.Lower.B16.Plane.Endpoint.coupled P (DiskCovering.N25.Lower.B16.Plane.Endpoint.Selector.nine 1) 4 (7615913/25000000) (233951/500000) (by decide +kernel) (by decide +kernel) 0 ear0 true true
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.ear_eq] at h
  change (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((((17/10) : ℚ) : ℝ)*P.arc 7+((3 : ℚ) : ℝ)*P.Y 7)+((((17/10) : ℚ) : ℝ)*P.arc 1+((3 : ℚ) : ℝ)*P.Y 1))/2+((((7615913/25000000) : ℚ) : ℝ)-(((233951/500000) : ℚ) : ℝ))*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2≤(((7615913/25000000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

include key mark in
private theorem q1155 : (1*P.X 0 + 1*P.Y 0 + 1*P.X 1 + (5/4)*P.Y 1 + (1/4)*P.Y 7 + (5/4)*P.arc 1 + (5/4)*P.arc 7 + (-17135083/100000000)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2) ≤ (21958617/100000000) := by
  have ear0 := ear_mem_0 P key mark
  have h := DiskCovering.N25.Lower.B16.Plane.Endpoint.coupled P (DiskCovering.N25.Lower.B16.Plane.Endpoint.Selector.four 2) 7 (21958617/100000000) (390937/1000000) (by decide +kernel) (by decide +kernel) 0 ear0 true true
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.ear_eq] at h
  change (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((((5/2) : ℚ) : ℝ)*P.arc 7+(((1/2) : ℚ) : ℝ)*P.Y 7)+((((5/2) : ℚ) : ℝ)*P.arc 1+(((1/2) : ℚ) : ℝ)*P.Y 1))/2+((((21958617/100000000) : ℚ) : ℝ)-(((390937/1000000) : ℚ) : ℝ))*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2≤(((21958617/100000000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

include key mark in
private theorem q1156 : (1*P.X 0 + 1*P.Y 0 + 1*P.X 1 + (3/2)*P.Y 1 + (1/2)*P.Y 7 + (5/4)*P.arc 1 + (5/4)*P.arc 7 + (-7857933/50000000)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2) ≤ (12350167/50000000) := by
  have ear0 := ear_mem_0 P key mark
  have h := DiskCovering.N25.Lower.B16.Plane.Endpoint.coupled P (DiskCovering.N25.Lower.B16.Plane.Endpoint.Selector.original 5) 7 (12350167/50000000) (202081/500000) (by decide +kernel) (by decide +kernel) 0 ear0 true true
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.ear_eq] at h
  change (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((((5/2) : ℚ) : ℝ)*P.arc 7+((1 : ℚ) : ℝ)*P.Y 7)+((((5/2) : ℚ) : ℝ)*P.arc 1+((1 : ℚ) : ℝ)*P.Y 1))/2+((((12350167/50000000) : ℚ) : ℝ)-(((202081/500000) : ℚ) : ℝ))*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2≤(((12350167/50000000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

include key mark in
private theorem q1157 : (1*P.X 0 + 1*P.Y 0 + 1*P.X 1 + (9/5)*P.Y 1 + (4/5)*P.Y 7 + (5/4)*P.arc 1 + (5/4)*P.arc 7 + (-9313911/62500000)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2) ≤ (35093053/125000000) := by
  have ear0 := ear_mem_0 P key mark
  have h := DiskCovering.N25.Lower.B16.Plane.Endpoint.coupled P (DiskCovering.N25.Lower.B16.Plane.Endpoint.Selector.original 6) 6 (35093053/125000000) (429767/1000000) (by decide +kernel) (by decide +kernel) 0 ear0 true true
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.ear_eq] at h
  change (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((((5/2) : ℚ) : ℝ)*P.arc 7+(((8/5) : ℚ) : ℝ)*P.Y 7)+((((5/2) : ℚ) : ℝ)*P.arc 1+(((8/5) : ℚ) : ℝ)*P.Y 1))/2+((((35093053/125000000) : ℚ) : ℝ)-(((429767/1000000) : ℚ) : ℝ))*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2≤(((35093053/125000000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

include key mark in
private theorem q1158 : (1*P.X 0 + 1*P.Y 0 + 1*P.X 1 + (21/10)*P.Y 1 + (11/10)*P.Y 7 + (5/4)*P.arc 1 + (5/4)*P.arc 7 + (-18505599/125000000)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2) ≤ (19622513/62500000) := by
  have ear0 := ear_mem_0 P key mark
  have h := DiskCovering.N25.Lower.B16.Plane.Endpoint.coupled P (DiskCovering.N25.Lower.B16.Plane.Endpoint.Selector.nine 4) 6 (19622513/62500000) (92401/200000) (by decide +kernel) (by decide +kernel) 0 ear0 true true
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.ear_eq] at h
  change (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((((5/2) : ℚ) : ℝ)*P.arc 7+(((11/5) : ℚ) : ℝ)*P.Y 7)+((((5/2) : ℚ) : ℝ)*P.arc 1+(((11/5) : ℚ) : ℝ)*P.Y 1))/2+((((19622513/62500000) : ℚ) : ℝ)-(((92401/200000) : ℚ) : ℝ))*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2≤(((19622513/62500000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

include key mark in
private theorem q1183 : (1*P.X 0 + 1*P.Y 0 + 1*P.X 1 + 1*P.Y 1 + (3/2)*P.X 2 + (3/2)*P.Y 7 + (1/4)*P.arc 2 + (1/4)*P.arc 7 + (-3018/15625)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2) ≤ (240471/1000000) := by
  have ear0 := ear_mem_0 P key mark
  have h := DiskCovering.N25.Lower.B16.Plane.Endpoint.coupled P (DiskCovering.N25.Lower.B16.Plane.Endpoint.Selector.four 1) 2 (240471/1000000) (433623/1000000) (by decide +kernel) (by decide +kernel) 0 ear0 true false
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.ear_eq] at h
  change (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((((1/2) : ℚ) : ℝ)*P.arc 7+((3 : ℚ) : ℝ)*P.Y 7)+((((1/2) : ℚ) : ℝ)*P.arc 2+((3 : ℚ) : ℝ)*P.X 2))/2+((((240471/1000000) : ℚ) : ℝ)-(((433623/1000000) : ℚ) : ℝ))*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2≤(((240471/1000000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

include key mark in
private theorem q1188 : (1*P.X 0 + 1*P.Y 0 + 1*P.X 1 + 1*P.Y 1 + (11/10)*P.X 2 + (11/10)*P.Y 7 + (1/2)*P.arc 2 + (1/2)*P.arc 7 + (-92004917/500000000)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2) ≤ (105168083/500000000) := by
  have ear0 := ear_mem_0 P key mark
  have h := DiskCovering.N25.Lower.B16.Plane.Endpoint.coupled P (DiskCovering.N25.Lower.B16.Plane.Endpoint.Selector.original 0) 3 (105168083/500000000) (197173/500000) (by decide +kernel) (by decide +kernel) 0 ear0 true false
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.ear_eq] at h
  change (P.X 0+P.Y 0+(P.X 1+P.Y 1))+((((1 : ℚ) : ℝ)*P.arc 7+(((11/5) : ℚ) : ℝ)*P.Y 7)+(((1 : ℚ) : ℝ)*P.arc 2+(((11/5) : ℚ) : ℝ)*P.X 2))/2+((((105168083/500000000) : ℚ) : ℝ)-(((197173/500000) : ℚ) : ℝ))*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2≤(((105168083/500000000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

include key mark in
private theorem q1189 : (1*P.X 0 + 1*P.Y 0 + 1*P.X 1 + 1*P.Y 1 + (3/2)*P.X 2 + (3/2)*P.Y 7 + (1/2)*P.arc 2 + (1/2)*P.arc 7 + (-18439881/100000000)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2) ≤ (25887019/100000000) := by
  have ear0 := ear_mem_0 P key mark
  have h := DiskCovering.N25.Lower.B16.Plane.Endpoint.coupled P (DiskCovering.N25.Lower.B16.Plane.Endpoint.Selector.original 1) 3 (25887019/100000000) (443269/1000000) (by decide +kernel) (by decide +kernel) 0 ear0 true false
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.ear_eq] at h
  change (P.X 0+P.Y 0+(P.X 1+P.Y 1))+((((1 : ℚ) : ℝ)*P.arc 7+((3 : ℚ) : ℝ)*P.Y 7)+(((1 : ℚ) : ℝ)*P.arc 2+((3 : ℚ) : ℝ)*P.X 2))/2+((((25887019/100000000) : ℚ) : ℝ)-(((443269/1000000) : ℚ) : ℝ))*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2≤(((25887019/100000000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

include key mark in
private theorem q1193 : (1*P.X 0 + 1*P.Y 0 + 1*P.X 1 + 1*P.Y 1 + (4/5)*P.X 2 + (4/5)*P.Y 7 + (17/20)*P.arc 2 + (17/20)*P.arc 7 + (-832517/5000000)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2) ≤ (1103913/5000000) := by
  have ear0 := ear_mem_0 P key mark
  have h := DiskCovering.N25.Lower.B16.Plane.Endpoint.coupled P (DiskCovering.N25.Lower.B16.Plane.Endpoint.Selector.original 3) 5 (1103913/5000000) (193643/500000) (by decide +kernel) (by decide +kernel) 0 ear0 true false
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.ear_eq] at h
  change (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((((17/10) : ℚ) : ℝ)*P.arc 7+(((8/5) : ℚ) : ℝ)*P.Y 7)+((((17/10) : ℚ) : ℝ)*P.arc 2+(((8/5) : ℚ) : ℝ)*P.X 2))/2+((((1103913/5000000) : ℚ) : ℝ)-(((193643/500000) : ℚ) : ℝ))*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2≤(((1103913/5000000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

include key mark in
private theorem q1194 : (1*P.X 0 + 1*P.Y 0 + 1*P.X 1 + 1*P.Y 1 + (11/10)*P.X 2 + (11/10)*P.Y 7 + (17/20)*P.arc 2 + (17/20)*P.arc 7 + (-8207651/50000000)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2) ≤ (12728649/50000000) := by
  have ear0 := ear_mem_0 P key mark
  have h := DiskCovering.N25.Lower.B16.Plane.Endpoint.coupled P (DiskCovering.N25.Lower.B16.Plane.Endpoint.Selector.original 4) 5 (12728649/50000000) (209363/500000) (by decide +kernel) (by decide +kernel) 0 ear0 true false
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.ear_eq] at h
  change (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((((17/10) : ℚ) : ℝ)*P.arc 7+(((11/5) : ℚ) : ℝ)*P.Y 7)+((((17/10) : ℚ) : ℝ)*P.arc 2+(((11/5) : ℚ) : ℝ)*P.X 2))/2+((((12728649/50000000) : ℚ) : ℝ)-(((209363/500000) : ℚ) : ℝ))*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2≤(((12728649/50000000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

include key mark in
private theorem q1230 : ((21/10)*P.X 0 + 1*P.Y 0 + 1*P.X 1 + (21/10)*P.Y 1 + (1/2)*P.arc 1 + (1/2)*P.arc 7 + (-92004917/500000000)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2) ≤ (105168083/500000000) := by
  have ear0 := ear_mem_0 P key mark
  have h := DiskCovering.N25.Lower.B16.Plane.Endpoint.coupled P (DiskCovering.N25.Lower.B16.Plane.Endpoint.Selector.original 0) 3 (105168083/500000000) (197173/500000) (by decide +kernel) (by decide +kernel) 0 ear0 false true
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.ear_eq] at h
  change (P.X 0+P.Y 0+(P.X 1+P.Y 1))+((((1 : ℚ) : ℝ)*P.arc 0+(((11/5) : ℚ) : ℝ)*P.X 0)+(((1 : ℚ) : ℝ)*P.arc 1+(((11/5) : ℚ) : ℝ)*P.Y 1))/2+((((105168083/500000000) : ℚ) : ℝ)-(((197173/500000) : ℚ) : ℝ))*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2≤(((105168083/500000000) : ℚ) : ℝ) at h
  rw [sameArc_eq P key mark] at h
  push_cast at h
  linarith only [h]

include key mark in
private theorem q1235 : ((9/5)*P.X 0 + 1*P.Y 0 + 1*P.X 1 + (9/5)*P.Y 1 + (17/20)*P.arc 1 + (17/20)*P.arc 7 + (-832517/5000000)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2) ≤ (1103913/5000000) := by
  have ear0 := ear_mem_0 P key mark
  have h := DiskCovering.N25.Lower.B16.Plane.Endpoint.coupled P (DiskCovering.N25.Lower.B16.Plane.Endpoint.Selector.original 3) 5 (1103913/5000000) (193643/500000) (by decide +kernel) (by decide +kernel) 0 ear0 false true
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.ear_eq] at h
  change (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((((17/10) : ℚ) : ℝ)*P.arc 0+(((8/5) : ℚ) : ℝ)*P.X 0)+((((17/10) : ℚ) : ℝ)*P.arc 1+(((8/5) : ℚ) : ℝ)*P.Y 1))/2+((((1103913/5000000) : ℚ) : ℝ)-(((193643/500000) : ℚ) : ℝ))*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2≤(((1103913/5000000) : ℚ) : ℝ) at h
  rw [sameArc_eq P key mark] at h
  push_cast at h
  linarith only [h]

include key mark in
private theorem q1240 : ((3/2)*P.X 0 + 1*P.Y 0 + 1*P.X 1 + (3/2)*P.Y 1 + (5/4)*P.arc 1 + (5/4)*P.arc 7 + (-7857933/50000000)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2) ≤ (12350167/50000000) := by
  have ear0 := ear_mem_0 P key mark
  have h := DiskCovering.N25.Lower.B16.Plane.Endpoint.coupled P (DiskCovering.N25.Lower.B16.Plane.Endpoint.Selector.original 5) 7 (12350167/50000000) (202081/500000) (by decide +kernel) (by decide +kernel) 0 ear0 false true
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.ear_eq] at h
  change (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((((5/2) : ℚ) : ℝ)*P.arc 0+((1 : ℚ) : ℝ)*P.X 0)+((((5/2) : ℚ) : ℝ)*P.arc 1+((1 : ℚ) : ℝ)*P.Y 1))/2+((((12350167/50000000) : ℚ) : ℝ)-(((202081/500000) : ℚ) : ℝ))*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2≤(((12350167/50000000) : ℚ) : ℝ) at h
  rw [sameArc_eq P key mark] at h
  push_cast at h
  linarith only [h]

include key mark in
private theorem q1241 : ((9/5)*P.X 0 + 1*P.Y 0 + 1*P.X 1 + (9/5)*P.Y 1 + (5/4)*P.arc 1 + (5/4)*P.arc 7 + (-9313911/62500000)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2) ≤ (35093053/125000000) := by
  have ear0 := ear_mem_0 P key mark
  have h := DiskCovering.N25.Lower.B16.Plane.Endpoint.coupled P (DiskCovering.N25.Lower.B16.Plane.Endpoint.Selector.original 6) 6 (35093053/125000000) (429767/1000000) (by decide +kernel) (by decide +kernel) 0 ear0 false true
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.ear_eq] at h
  change (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((((5/2) : ℚ) : ℝ)*P.arc 0+(((8/5) : ℚ) : ℝ)*P.X 0)+((((5/2) : ℚ) : ℝ)*P.arc 1+(((8/5) : ℚ) : ℝ)*P.Y 1))/2+((((35093053/125000000) : ℚ) : ℝ)-(((429767/1000000) : ℚ) : ℝ))*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2≤(((35093053/125000000) : ℚ) : ℝ) at h
  rw [sameArc_eq P key mark] at h
  push_cast at h
  linarith only [h]

include key mark in
private theorem q1272 : ((21/10)*P.X 0 + 1*P.Y 0 + 1*P.X 1 + 1*P.Y 1 + (11/10)*P.X 2 + (1/2)*P.arc 2 + (1/2)*P.arc 7 + (-92004917/500000000)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2) ≤ (105168083/500000000) := by
  have ear0 := ear_mem_0 P key mark
  have h := DiskCovering.N25.Lower.B16.Plane.Endpoint.coupled P (DiskCovering.N25.Lower.B16.Plane.Endpoint.Selector.original 0) 3 (105168083/500000000) (197173/500000) (by decide +kernel) (by decide +kernel) 0 ear0 false false
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.ear_eq] at h
  change (P.X 0+P.Y 0+(P.X 1+P.Y 1))+((((1 : ℚ) : ℝ)*P.arc 0+(((11/5) : ℚ) : ℝ)*P.X 0)+(((1 : ℚ) : ℝ)*P.arc 2+(((11/5) : ℚ) : ℝ)*P.X 2))/2+((((105168083/500000000) : ℚ) : ℝ)-(((197173/500000) : ℚ) : ℝ))*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2≤(((105168083/500000000) : ℚ) : ℝ) at h
  rw [sameArc_eq P key mark] at h
  push_cast at h
  linarith only [h]

include key mark in
private theorem q1277 : ((9/5)*P.X 0 + 1*P.Y 0 + 1*P.X 1 + 1*P.Y 1 + (4/5)*P.X 2 + (17/20)*P.arc 2 + (17/20)*P.arc 7 + (-832517/5000000)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2) ≤ (1103913/5000000) := by
  have ear0 := ear_mem_0 P key mark
  have h := DiskCovering.N25.Lower.B16.Plane.Endpoint.coupled P (DiskCovering.N25.Lower.B16.Plane.Endpoint.Selector.original 3) 5 (1103913/5000000) (193643/500000) (by decide +kernel) (by decide +kernel) 0 ear0 false false
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.ear_eq] at h
  change (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((((17/10) : ℚ) : ℝ)*P.arc 0+(((8/5) : ℚ) : ℝ)*P.X 0)+((((17/10) : ℚ) : ℝ)*P.arc 2+(((8/5) : ℚ) : ℝ)*P.X 2))/2+((((1103913/5000000) : ℚ) : ℝ)-(((193643/500000) : ℚ) : ℝ))*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2≤(((1103913/5000000) : ℚ) : ℝ) at h
  rw [sameArc_eq P key mark] at h
  push_cast at h
  linarith only [h]

include key mark in
private theorem q1278 : ((21/10)*P.X 0 + 1*P.Y 0 + 1*P.X 1 + 1*P.Y 1 + (11/10)*P.X 2 + (17/20)*P.arc 2 + (17/20)*P.arc 7 + (-8207651/50000000)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2) ≤ (12728649/50000000) := by
  have ear0 := ear_mem_0 P key mark
  have h := DiskCovering.N25.Lower.B16.Plane.Endpoint.coupled P (DiskCovering.N25.Lower.B16.Plane.Endpoint.Selector.original 4) 5 (12728649/50000000) (209363/500000) (by decide +kernel) (by decide +kernel) 0 ear0 false false
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.ear_eq] at h
  change (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((((17/10) : ℚ) : ℝ)*P.arc 0+(((11/5) : ℚ) : ℝ)*P.X 0)+((((17/10) : ℚ) : ℝ)*P.arc 2+(((11/5) : ℚ) : ℝ)*P.X 2))/2+((((12728649/50000000) : ℚ) : ℝ)-(((209363/500000) : ℚ) : ℝ))*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2≤(((12728649/50000000) : ℚ) : ℝ) at h
  rw [sameArc_eq P key mark] at h
  push_cast at h
  linarith only [h]

include key mark in
private theorem q1279 : ((5/2)*P.X 0 + 1*P.Y 0 + 1*P.X 1 + 1*P.Y 1 + (3/2)*P.X 2 + (17/20)*P.arc 2 + (17/20)*P.arc 7 + (-4081637/25000000)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2) ≤ (7615913/25000000) := by
  have ear0 := ear_mem_0 P key mark
  have h := DiskCovering.N25.Lower.B16.Plane.Endpoint.coupled P (DiskCovering.N25.Lower.B16.Plane.Endpoint.Selector.nine 1) 4 (7615913/25000000) (233951/500000) (by decide +kernel) (by decide +kernel) 0 ear0 false false
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.ear_eq] at h
  change (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((((17/10) : ℚ) : ℝ)*P.arc 0+((3 : ℚ) : ℝ)*P.X 0)+((((17/10) : ℚ) : ℝ)*P.arc 2+((3 : ℚ) : ℝ)*P.X 2))/2+((((7615913/25000000) : ℚ) : ℝ)-(((233951/500000) : ℚ) : ℝ))*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2≤(((7615913/25000000) : ℚ) : ℝ) at h
  rw [sameArc_eq P key mark] at h
  push_cast at h
  linarith only [h]

private theorem q1300 : (-1*P.X 0 + -1*P.Y 0 + -1*P.X 1 + -1*P.Y 1 + -1*P.X 2 + -1*P.Y 2 + -1*P.X 3 + -1*P.Y 3 + -1*P.X 4 + -1*P.Y 4 + -1*P.X 5 + -1*P.Y 5 + -1*P.X 6 + -1*P.Y 6 + -1*P.X 7 + -1*P.Y 7) ≤ -1 := by
  have hw := hw_sum P
  have h : -1*(P.X 0 + P.Y 0 + P.X 1 + P.Y 1 + P.X 2 + P.Y 2 + P.X 3 + P.Y 3 + P.X 4 + P.Y 4 + P.X 5 + P.Y 5 + P.X 6 + P.Y 6 + P.X 7 + P.Y 7)≤-1 := by
    linarith only [hw]
  linarith only [h]

def marks : Finset (Fin 16) := {0,4,6,8,10,12,14}

private theorem t0 : theta P marks 0=((27/56) + (-6/7)*P.X 0 + (-6/7)*P.Y 0 + (-6/7)*P.X 1 + (-6/7)*P.Y 1 + (-5/7)*P.X 2 + (-5/7)*P.Y 2 + (-4/7)*P.X 3 + (-4/7)*P.Y 3 + (-3/7)*P.X 4 + (-3/7)*P.Y 4 + (-2/7)*P.X 5 + (-2/7)*P.Y 5 + (-1/7)*P.X 6 + (-1/7)*P.Y 6) := by
  have hcard : marks.card = 7 := by decide
  have hsum : ∀ f : Fin 16 → ℝ, ∑ j ∈ marks, f j = f 0 + f 4 + f 6 + f 8 + f 10 + f 12 + f 14 := by intro f; simp [marks, add_assoc]
  simp only [theta,meanShift,hcard,hsum,turnSum]
  norm_num [Finset.sum_range_succ,half]
  simp only [show shellSlot 0 = (0 : Fin 8) by decide, show shellSlot 1 = (0 : Fin 8) by decide, show shellSlot 2 = (1 : Fin 8) by decide, show shellSlot 3 = (1 : Fin 8) by decide, show shellSlot 4 = (2 : Fin 8) by decide, show shellSlot 5 = (2 : Fin 8) by decide, show shellSlot 6 = (3 : Fin 8) by decide, show shellSlot 7 = (3 : Fin 8) by decide, show shellSlot 8 = (4 : Fin 8) by decide, show shellSlot 9 = (4 : Fin 8) by decide, show shellSlot 10 = (5 : Fin 8) by decide, show shellSlot 11 = (5 : Fin 8) by decide, show shellSlot 12 = (6 : Fin 8) by decide, show shellSlot 13 = (6 : Fin 8) by decide]
  ring

private theorem t1 : theta P marks 1=((27/56) + (1/7)*P.X 0 + (-6/7)*P.Y 0 + (-6/7)*P.X 1 + (-6/7)*P.Y 1 + (-5/7)*P.X 2 + (-5/7)*P.Y 2 + (-4/7)*P.X 3 + (-4/7)*P.Y 3 + (-3/7)*P.X 4 + (-3/7)*P.Y 4 + (-2/7)*P.X 5 + (-2/7)*P.Y 5 + (-1/7)*P.X 6 + (-1/7)*P.Y 6) := by
  have step := theta_succ P marks 0
  have hh : half P 0=P.X 0 := by
    simp only [half]
    rw [show shellSlot 0 = (0 : Fin 8) by decide]
    norm_num
  rw [hh] at step
  linarith only [t0 P,step]

private theorem t2 : theta P marks 2=((27/56) + (1/7)*P.X 0 + (1/7)*P.Y 0 + (-6/7)*P.X 1 + (-6/7)*P.Y 1 + (-5/7)*P.X 2 + (-5/7)*P.Y 2 + (-4/7)*P.X 3 + (-4/7)*P.Y 3 + (-3/7)*P.X 4 + (-3/7)*P.Y 4 + (-2/7)*P.X 5 + (-2/7)*P.Y 5 + (-1/7)*P.X 6 + (-1/7)*P.Y 6) := by
  have step := theta_succ P marks 1
  have hh : half P 1=P.Y 0 := by
    simp only [half]
    rw [show shellSlot 1 = (0 : Fin 8) by decide]
    norm_num
  rw [hh] at step
  linarith only [t1 P,step]

private theorem t3 : theta P marks 3=((27/56) + (1/7)*P.X 0 + (1/7)*P.Y 0 + (1/7)*P.X 1 + (-6/7)*P.Y 1 + (-5/7)*P.X 2 + (-5/7)*P.Y 2 + (-4/7)*P.X 3 + (-4/7)*P.Y 3 + (-3/7)*P.X 4 + (-3/7)*P.Y 4 + (-2/7)*P.X 5 + (-2/7)*P.Y 5 + (-1/7)*P.X 6 + (-1/7)*P.Y 6) := by
  have step := theta_succ P marks 2
  have hh : half P 2=P.X 1 := by
    simp only [half]
    rw [show shellSlot 2 = (1 : Fin 8) by decide]
    norm_num
  rw [hh] at step
  linarith only [t2 P,step]

private theorem t4 : theta P marks 4=((27/56) + (1/7)*P.X 0 + (1/7)*P.Y 0 + (1/7)*P.X 1 + (1/7)*P.Y 1 + (-5/7)*P.X 2 + (-5/7)*P.Y 2 + (-4/7)*P.X 3 + (-4/7)*P.Y 3 + (-3/7)*P.X 4 + (-3/7)*P.Y 4 + (-2/7)*P.X 5 + (-2/7)*P.Y 5 + (-1/7)*P.X 6 + (-1/7)*P.Y 6) := by
  have step := theta_succ P marks 3
  have hh : half P 3=P.Y 1 := by
    simp only [half]
    rw [show shellSlot 3 = (1 : Fin 8) by decide]
    norm_num
  rw [hh] at step
  linarith only [t3 P,step]

private theorem t5 : theta P marks 5=((27/56) + (1/7)*P.X 0 + (1/7)*P.Y 0 + (1/7)*P.X 1 + (1/7)*P.Y 1 + (2/7)*P.X 2 + (-5/7)*P.Y 2 + (-4/7)*P.X 3 + (-4/7)*P.Y 3 + (-3/7)*P.X 4 + (-3/7)*P.Y 4 + (-2/7)*P.X 5 + (-2/7)*P.Y 5 + (-1/7)*P.X 6 + (-1/7)*P.Y 6) := by
  have step := theta_succ P marks 4
  have hh : half P 4=P.X 2 := by
    simp only [half]
    rw [show shellSlot 4 = (2 : Fin 8) by decide]
    norm_num
  rw [hh] at step
  linarith only [t4 P,step]

private theorem t6 : theta P marks 6=((27/56) + (1/7)*P.X 0 + (1/7)*P.Y 0 + (1/7)*P.X 1 + (1/7)*P.Y 1 + (2/7)*P.X 2 + (2/7)*P.Y 2 + (-4/7)*P.X 3 + (-4/7)*P.Y 3 + (-3/7)*P.X 4 + (-3/7)*P.Y 4 + (-2/7)*P.X 5 + (-2/7)*P.Y 5 + (-1/7)*P.X 6 + (-1/7)*P.Y 6) := by
  have step := theta_succ P marks 5
  have hh : half P 5=P.Y 2 := by
    simp only [half]
    rw [show shellSlot 5 = (2 : Fin 8) by decide]
    norm_num
  rw [hh] at step
  linarith only [t5 P,step]

private theorem t7 : theta P marks 7=((27/56) + (1/7)*P.X 0 + (1/7)*P.Y 0 + (1/7)*P.X 1 + (1/7)*P.Y 1 + (2/7)*P.X 2 + (2/7)*P.Y 2 + (3/7)*P.X 3 + (-4/7)*P.Y 3 + (-3/7)*P.X 4 + (-3/7)*P.Y 4 + (-2/7)*P.X 5 + (-2/7)*P.Y 5 + (-1/7)*P.X 6 + (-1/7)*P.Y 6) := by
  have step := theta_succ P marks 6
  have hh : half P 6=P.X 3 := by
    simp only [half]
    rw [show shellSlot 6 = (3 : Fin 8) by decide]
    norm_num
  rw [hh] at step
  linarith only [t6 P,step]

private theorem t8 : theta P marks 8=((27/56) + (1/7)*P.X 0 + (1/7)*P.Y 0 + (1/7)*P.X 1 + (1/7)*P.Y 1 + (2/7)*P.X 2 + (2/7)*P.Y 2 + (3/7)*P.X 3 + (3/7)*P.Y 3 + (-3/7)*P.X 4 + (-3/7)*P.Y 4 + (-2/7)*P.X 5 + (-2/7)*P.Y 5 + (-1/7)*P.X 6 + (-1/7)*P.Y 6) := by
  have step := theta_succ P marks 7
  have hh : half P 7=P.Y 3 := by
    simp only [half]
    rw [show shellSlot 7 = (3 : Fin 8) by decide]
    norm_num
  rw [hh] at step
  linarith only [t7 P,step]

private theorem t9 : theta P marks 9=((27/56) + (1/7)*P.X 0 + (1/7)*P.Y 0 + (1/7)*P.X 1 + (1/7)*P.Y 1 + (2/7)*P.X 2 + (2/7)*P.Y 2 + (3/7)*P.X 3 + (3/7)*P.Y 3 + (4/7)*P.X 4 + (-3/7)*P.Y 4 + (-2/7)*P.X 5 + (-2/7)*P.Y 5 + (-1/7)*P.X 6 + (-1/7)*P.Y 6) := by
  have step := theta_succ P marks 8
  have hh : half P 8=P.X 4 := by
    simp only [half]
    rw [show shellSlot 8 = (4 : Fin 8) by decide]
    norm_num
  rw [hh] at step
  linarith only [t8 P,step]

private theorem t10 : theta P marks 10=((27/56) + (1/7)*P.X 0 + (1/7)*P.Y 0 + (1/7)*P.X 1 + (1/7)*P.Y 1 + (2/7)*P.X 2 + (2/7)*P.Y 2 + (3/7)*P.X 3 + (3/7)*P.Y 3 + (4/7)*P.X 4 + (4/7)*P.Y 4 + (-2/7)*P.X 5 + (-2/7)*P.Y 5 + (-1/7)*P.X 6 + (-1/7)*P.Y 6) := by
  have step := theta_succ P marks 9
  have hh : half P 9=P.Y 4 := by
    simp only [half]
    rw [show shellSlot 9 = (4 : Fin 8) by decide]
    norm_num
  rw [hh] at step
  linarith only [t9 P,step]

private theorem t11 : theta P marks 11=((27/56) + (1/7)*P.X 0 + (1/7)*P.Y 0 + (1/7)*P.X 1 + (1/7)*P.Y 1 + (2/7)*P.X 2 + (2/7)*P.Y 2 + (3/7)*P.X 3 + (3/7)*P.Y 3 + (4/7)*P.X 4 + (4/7)*P.Y 4 + (5/7)*P.X 5 + (-2/7)*P.Y 5 + (-1/7)*P.X 6 + (-1/7)*P.Y 6) := by
  have step := theta_succ P marks 10
  have hh : half P 10=P.X 5 := by
    simp only [half]
    rw [show shellSlot 10 = (5 : Fin 8) by decide]
    norm_num
  rw [hh] at step
  linarith only [t10 P,step]

private theorem t12 : theta P marks 12=((27/56) + (1/7)*P.X 0 + (1/7)*P.Y 0 + (1/7)*P.X 1 + (1/7)*P.Y 1 + (2/7)*P.X 2 + (2/7)*P.Y 2 + (3/7)*P.X 3 + (3/7)*P.Y 3 + (4/7)*P.X 4 + (4/7)*P.Y 4 + (5/7)*P.X 5 + (5/7)*P.Y 5 + (-1/7)*P.X 6 + (-1/7)*P.Y 6) := by
  have step := theta_succ P marks 11
  have hh : half P 11=P.Y 5 := by
    simp only [half]
    rw [show shellSlot 11 = (5 : Fin 8) by decide]
    norm_num
  rw [hh] at step
  linarith only [t11 P,step]

private theorem t13 : theta P marks 13=((27/56) + (1/7)*P.X 0 + (1/7)*P.Y 0 + (1/7)*P.X 1 + (1/7)*P.Y 1 + (2/7)*P.X 2 + (2/7)*P.Y 2 + (3/7)*P.X 3 + (3/7)*P.Y 3 + (4/7)*P.X 4 + (4/7)*P.Y 4 + (5/7)*P.X 5 + (5/7)*P.Y 5 + (6/7)*P.X 6 + (-1/7)*P.Y 6) := by
  have step := theta_succ P marks 12
  have hh : half P 12=P.X 6 := by
    simp only [half]
    rw [show shellSlot 12 = (6 : Fin 8) by decide]
    norm_num
  rw [hh] at step
  linarith only [t12 P,step]

private theorem t14 : theta P marks 14=((27/56) + (1/7)*P.X 0 + (1/7)*P.Y 0 + (1/7)*P.X 1 + (1/7)*P.Y 1 + (2/7)*P.X 2 + (2/7)*P.Y 2 + (3/7)*P.X 3 + (3/7)*P.Y 3 + (4/7)*P.X 4 + (4/7)*P.Y 4 + (5/7)*P.X 5 + (5/7)*P.Y 5 + (6/7)*P.X 6 + (6/7)*P.Y 6) := by
  have step := theta_succ P marks 13
  have hh : half P 13=P.Y 6 := by
    simp only [half]
    rw [show shellSlot 13 = (6 : Fin 8) by decide]
    norm_num
  rw [hh] at step
  linarith only [t13 P,step]

private theorem t15 : theta P marks 15=((27/56) + (1/7)*P.X 0 + (1/7)*P.Y 0 + (1/7)*P.X 1 + (1/7)*P.Y 1 + (2/7)*P.X 2 + (2/7)*P.Y 2 + (3/7)*P.X 3 + (3/7)*P.Y 3 + (4/7)*P.X 4 + (4/7)*P.Y 4 + (5/7)*P.X 5 + (5/7)*P.Y 5 + (6/7)*P.X 6 + (6/7)*P.Y 6 + 1*P.X 7) := by
  have step := theta_succ P marks 14
  have hh : half P 14=P.X 7 := by
    simp only [half]
    rw [show shellSlot 14 = (7 : Fin 8) by decide]
    norm_num
  rw [hh] at step
  linarith only [t14 P,step]

private theorem lower0 : -P.X 0≤(1/12) := by linarith only [(P.half_box 0).1]

private theorem lower1 : -P.Y 0≤(1/12) := by linarith only [(P.half_box 0).2.2.1]

private theorem lower2 : -P.X 1≤(1/12) := by linarith only [(P.half_box 1).1]

private theorem lower3 : -P.Y 1≤(1/12) := by linarith only [(P.half_box 1).2.2.1]

private theorem upper4 : P.X 2≤(1/12) := by linarith only [(P.half_box 2).2.1]

private theorem upper5 : P.Y 2≤(1/12) := by linarith only [(P.half_box 2).2.2.2]

private theorem lower6 : -P.X 3≤(1/12) := by linarith only [(P.half_box 3).1]

private theorem lower7 : -P.Y 3≤(1/12) := by linarith only [(P.half_box 3).2.2.1]

private theorem lower8 : -P.X 4≤(1/12) := by linarith only [(P.half_box 4).1]

private theorem lower9 : -P.Y 4≤(1/12) := by linarith only [(P.half_box 4).2.2.1]

private theorem upper10 : P.X 5≤(1/12) := by linarith only [(P.half_box 5).2.1]

private theorem upper11 : P.Y 5≤(1/12) := by linarith only [(P.half_box 5).2.2.2]

private theorem lower12 : -P.X 6≤(1/12) := by linarith only [(P.half_box 6).1]

private theorem lower13 : -P.Y 6≤(1/12) := by linarith only [(P.half_box 6).2.2.1]

private theorem lower16 : -P.arc 1≤0 := by linarith only [(P.arc_box 1).1]

private theorem lower17 : -P.arc 2≤0 := by linarith only [(P.arc_box 2).1]

private theorem lower18 : -P.arc 3≤0 := by linarith only [(P.arc_box 3).1]

private theorem lower19 : -P.arc 4≤0 := by linarith only [(P.arc_box 4).1]

private theorem upper20 : P.arc 5≤(192169/2500000) := by linarith only [(P.arc_box 5).2]

private theorem lower21 : -P.arc 6≤0 := by linarith only [(P.arc_box 6).1]

private theorem lower22 : -P.arc 7≤0 := by linarith only [(P.arc_box 7).1]

include key in
private theorem upper25 : DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2≤1 := by linarith only [(tri_0_2 P key).2.2]

include key in
private theorem upper27 : DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 7≤1 := by linarith only [(tri_0_7 P key).2.2]

include key in
private theorem upper31 : DiskCovering.N25.Lower.B16.Plane.Faces.chord P 2 3≤1 := by linarith only [(tri_2_3 P key).2.2]

include key in
private theorem upper33 : DiskCovering.N25.Lower.B16.Plane.Faces.chord P 3 4≤1 := by linarith only [(tri_3_4 P key).2.2]

include key in
private theorem upper35 : DiskCovering.N25.Lower.B16.Plane.Faces.chord P 4 5≤1 := by linarith only [(tri_4_5 P key).2.2]

include key in
private theorem upper37 : DiskCovering.N25.Lower.B16.Plane.Faces.chord P 5 6≤1 := by linarith only [(tri_5_6 P key).2.2]

include key in
private theorem upper39 : DiskCovering.N25.Lower.B16.Plane.Faces.chord P 6 7≤1 := by linarith only [(tri_6_7 P key).2.2]

private theorem lower4 : -P.X 2≤(1/12) := by linarith only [(P.half_box 2).1]

private theorem lower5 : -P.Y 2≤(1/12) := by linarith only [(P.half_box 2).2.2.1]

private theorem lower14 : -P.X 7≤(1/12) := by linarith only [(P.half_box 7).1]

private theorem lower15 : -P.Y 7≤(1/12) := by linarith only [(P.half_box 7).2.2.1]

private theorem upper16 : P.arc 1≤(192169/2500000) := by linarith only [(P.arc_box 1).2]

private theorem lower20 : -P.arc 5≤0 := by linarith only [(P.arc_box 5).1]

include key in
private theorem lower25 : -DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2≤0 := by linarith only [(tri_0_2 P key).2.1]

include key in
private theorem lower27 : -DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 7≤0 := by linarith only [(tri_0_7 P key).2.1]

include key in
private theorem lower31 : -DiskCovering.N25.Lower.B16.Plane.Faces.chord P 2 3≤0 := by linarith only [(tri_2_3 P key).2.1]

include key in
private theorem lower33 : -DiskCovering.N25.Lower.B16.Plane.Faces.chord P 3 4≤0 := by linarith only [(tri_3_4 P key).2.1]

include key in
private theorem lower35 : -DiskCovering.N25.Lower.B16.Plane.Faces.chord P 4 5≤0 := by linarith only [(tri_4_5 P key).2.1]

include key in
private theorem lower37 : -DiskCovering.N25.Lower.B16.Plane.Faces.chord P 5 6≤0 := by linarith only [(tri_5_6 P key).2.1]

include key in
private theorem lower39 : -DiskCovering.N25.Lower.B16.Plane.Faces.chord P 6 7≤0 := by linarith only [(tri_6_7 P key).2.1]

private theorem upper6 : P.X 3≤(1/12) := by linarith only [(P.half_box 3).2.1]

private theorem upper7 : P.Y 3≤(1/12) := by linarith only [(P.half_box 3).2.2.2]

private theorem lower10 : -P.X 5≤(1/12) := by linarith only [(P.half_box 5).1]

private theorem lower11 : -P.Y 5≤(1/12) := by linarith only [(P.half_box 5).2.2.1]

private theorem upper0 : P.X 0≤(1/12) := by linarith only [(P.half_box 0).2.1]

private theorem upper1 : P.Y 0≤(1/12) := by linarith only [(P.half_box 0).2.2.2]

private theorem upper2 : P.X 1≤(1/12) := by linarith only [(P.half_box 1).2.1]

private theorem upper3 : P.Y 1≤(1/12) := by linarith only [(P.half_box 1).2.2.2]

private theorem upper8 : P.X 4≤(1/12) := by linarith only [(P.half_box 4).2.1]

private theorem upper9 : P.Y 4≤(1/12) := by linarith only [(P.half_box 4).2.2.2]

private theorem upper12 : P.X 6≤(1/12) := by linarith only [(P.half_box 6).2.1]

private theorem upper13 : P.Y 6≤(1/12) := by linarith only [(P.half_box 6).2.2.2]

private theorem upper19 : P.arc 4≤(192169/2500000) := by linarith only [(P.arc_box 4).2]

private theorem upper21 : P.arc 6≤(192169/2500000) := by linarith only [(P.arc_box 6).2]

private theorem upper22 : P.arc 7≤(192169/2500000) := by linarith only [(P.arc_box 7).2]

private theorem upper15 : P.Y 7≤(1/12) := by linarith only [(P.half_box 7).2.2.2]

private theorem upper17 : P.arc 2≤(192169/2500000) := by linarith only [(P.arc_box 2).2]

private theorem upper14 : P.X 7≤(1/12) := by linarith only [(P.half_box 7).2.1]

private theorem upper18 : P.arc 3≤(192169/2500000) := by linarith only [(P.arc_box 3).2]

private theorem lower34 : -DiskCovering.N25.Lower.B16.Plane.Faces.angle P 3 4≤0 := by linarith only [(DiskCovering.N25.Lower.B16.Plane.Faces.angle_box P 3 4).1]

private theorem lower36 : -DiskCovering.N25.Lower.B16.Plane.Faces.angle P 4 5≤0 := by linarith only [(DiskCovering.N25.Lower.B16.Plane.Faces.angle_box P 4 5).1]

private theorem upper32 : DiskCovering.N25.Lower.B16.Plane.Faces.angle P 2 3≤(1/2) := by linarith only [(DiskCovering.N25.Lower.B16.Plane.Faces.angle_box P 2 3).2]

include key mark in
private theorem cap0 : (-99/3125)≤theta P marks 0 := by
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q0 P key mark) (by norm_num : (0 : ℝ) ≤ (2997593/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (q19 P key mark) (by norm_num : (0 : ℝ) ≤ (2490967/5000000)))
      (mul_le_mul_of_nonneg_left (q37 P) (by norm_num : (0 : ℝ) ≤ (2490967/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q53 P) (by norm_num : (0 : ℝ) ≤ (1280451/10000000)))
      (mul_le_mul_of_nonneg_left (q85 P) (by norm_num : (0 : ℝ) ≤ (1280451/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q101 P) (by norm_num : (0 : ℝ) ≤ (772317/5000000)))
      (mul_le_mul_of_nonneg_left (q117 P) (by norm_num : (0 : ℝ) ≤ (772317/5000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q430 P key) (by norm_num : (0 : ℝ) ≤ (531297/10000000)))
      (mul_le_mul_of_nonneg_left (q431 P key) (by norm_num : (0 : ℝ) ≤ (531297/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q448 P key) (by norm_num : (0 : ℝ) ≤ (531297/10000000)))
      (mul_le_mul_of_nonneg_left (q455 P key) (by norm_num : (0 : ℝ) ≤ (531297/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q462 P key) (by norm_num : (0 : ℝ) ≤ (531297/10000000)))
      (mul_le_mul_of_nonneg_left (q468 P key) (by norm_num : (0 : ℝ) ≤ (531297/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q475 P key) (by norm_num : (0 : ℝ) ≤ (531297/10000000)))
      (mul_le_mul_of_nonneg_left (q481 P key) (by norm_num : (0 : ℝ) ≤ (531297/10000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q604 P) (by norm_num : (0 : ℝ) ≤ (4208497/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (q605 P) (by norm_num : (0 : ℝ) ≤ (808687/10000000)))
      (mul_le_mul_of_nonneg_left (q613 P) (by norm_num : (0 : ℝ) ≤ (892379/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q660 P) (by norm_num : (0 : ℝ) ≤ (822989/10000000)))
      (mul_le_mul_of_nonneg_left (q669 P) (by norm_num : (0 : ℝ) ≤ (21431/50000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q724 P) (by norm_num : (0 : ℝ) ≤ (527557/5000000)))
      (mul_le_mul_of_nonneg_left (q725 P) (by norm_num : (0 : ℝ) ≤ (2630267/10000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q733 P) (by norm_num : (0 : ℝ) ≤ (1539871/10000000)))
      (mul_le_mul_of_nonneg_left (q789 P) (by norm_num : (0 : ℝ) ≤ (1598173/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q797 P) (by norm_num : (0 : ℝ) ≤ (187541/5000000)))
      (mul_le_mul_of_nonneg_left (q798 P) (by norm_num : (0 : ℝ) ≤ (225251/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q854 P) (by norm_num : (0 : ℝ) ≤ (1109139/10000000)))
      (mul_le_mul_of_nonneg_left (q862 P) (by norm_num : (0 : ℝ) ≤ (125897/1000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q888 P) (by norm_num : (0 : ℝ) ≤ (939537/10000000)))
      (mul_le_mul_of_nonneg_left (q1104 P key mark) (by norm_num : (0 : ℝ) ≤ (66323/1250000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q1230 P key mark) (by norm_num : (0 : ℝ) ≤ (672997/2000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (q1272 P key mark) (by norm_num : (0 : ℝ) ≤ (633463/10000000)))
      (mul_le_mul_of_nonneg_left (q1300 P) (by norm_num : (0 : ℝ) ≤ (939537/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower0 P) (by norm_num : (0 : ℝ) ≤ (57/350000000)))
      (mul_le_mul_of_nonneg_left (lower1 P) (by norm_num : (0 : ℝ) ≤ (3/70000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower2 P) (by norm_num : (0 : ℝ) ≤ (3/70000000)))
      (mul_le_mul_of_nonneg_left (lower3 P) (by norm_num : (0 : ℝ) ≤ (13/140000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper4 P) (by norm_num : (0 : ℝ) ≤ (31/700000000)))
      (mul_le_mul_of_nonneg_left (upper5 P) (by norm_num : (0 : ℝ) ≤ (1/8750000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower6 P) (by norm_num : (0 : ℝ) ≤ (1/35000000)))
      (mul_le_mul_of_nonneg_left (lower7 P) (by norm_num : (0 : ℝ) ≤ (1/35000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower8 P) (by norm_num : (0 : ℝ) ≤ (1/14000000)))
      (mul_le_mul_of_nonneg_left (lower9 P) (by norm_num : (0 : ℝ) ≤ (1/14000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper10 P) (by norm_num : (0 : ℝ) ≤ (3/35000000)))
      (mul_le_mul_of_nonneg_left (upper11 P) (by norm_num : (0 : ℝ) ≤ (3/35000000)))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower12 P) (by norm_num : (0 : ℝ) ≤ (1/17500000)))
      (mul_le_mul_of_nonneg_left (lower13 P) (by norm_num : (0 : ℝ) ≤ (1/17500000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower16 P) (by norm_num : (0 : ℝ) ≤ (7/200000000)))
      (mul_le_mul_of_nonneg_left (lower17 P) (by norm_num : (0 : ℝ) ≤ (21/1000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower18 P) (by norm_num : (0 : ℝ) ≤ (53/1000000000)))
      (mul_le_mul_of_nonneg_left (lower19 P) (by norm_num : (0 : ℝ) ≤ (3/40000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper20 P) (by norm_num : (0 : ℝ) ≤ (1/20000000)))
      (mul_le_mul_of_nonneg_left (lower21 P) (by norm_num : (0 : ℝ) ≤ (1/10000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower22 P) (by norm_num : (0 : ℝ) ≤ (13/200000000)))
      (mul_le_mul_of_nonneg_left (upper25 P key) (by norm_num : (0 : ℝ) ≤ (48089079/1250000000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper27 P key) (by norm_num : (0 : ℝ) ≤ (43227/10000000000000)))
      (mul_le_mul_of_nonneg_left (upper31 P key) (by norm_num : (0 : ℝ) ≤ (12687/2500000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper33 P key) (by norm_num : (0 : ℝ) ≤ (27687/2500000000000)))
      (mul_le_mul_of_nonneg_left (upper35 P key) (by norm_num : (0 : ℝ) ≤ (35187/2500000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper37 P key) (by norm_num : (0 : ℝ) ≤ (9283/5000000000000)))
      (mul_le_mul_of_nonneg_left (upper39 P key) (by norm_num : (0 : ℝ) ≤ (69283/5000000000000)))))))))
  have th := t0 P
  linarith only [prices,th]

include key mark in
private theorem cap1 : theta P marks 0≤(188/3125) := by
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q0 P key mark) (by norm_num : (0 : ℝ) ≤ (2678077/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (q47 P) (by norm_num : (0 : ℝ) ≤ (38797/1000000)))
      (mul_le_mul_of_nonneg_left (q89 P) (by norm_num : (0 : ℝ) ≤ (127209/1250000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q133 P) (by norm_num : (0 : ℝ) ≤ (205463/1000000)))
      (mul_le_mul_of_nonneg_left (q149 P) (by norm_num : (0 : ℝ) ≤ (205463/1000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q165 P) (by norm_num : (0 : ℝ) ≤ (205463/1000000)))
      (mul_le_mul_of_nonneg_left (q181 P) (by norm_num : (0 : ℝ) ≤ (205463/1000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q197 P) (by norm_num : (0 : ℝ) ≤ (205463/1000000)))
      (mul_le_mul_of_nonneg_left (q213 P) (by norm_num : (0 : ℝ) ≤ (205463/1000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q227 P) (by norm_num : (0 : ℝ) ≤ (5972311/10000000)))
      (mul_le_mul_of_nonneg_left (q243 P) (by norm_num : (0 : ℝ) ≤ (4566669/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q259 P key mark) (by norm_num : (0 : ℝ) ≤ (38797/1000000)))
      (mul_le_mul_of_nonneg_left (q426 P key) (by norm_num : (0 : ℝ) ≤ (205287/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q434 P key) (by norm_num : (0 : ℝ) ≤ (205287/5000000)))
      (mul_le_mul_of_nonneg_left (q447 P key) (by norm_num : (0 : ℝ) ≤ (205287/5000000)))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q455 P key) (by norm_num : (0 : ℝ) ≤ (205287/5000000)))
      (mul_le_mul_of_nonneg_left (q462 P key) (by norm_num : (0 : ℝ) ≤ (205287/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q469 P key) (by norm_num : (0 : ℝ) ≤ (205287/5000000)))
      (mul_le_mul_of_nonneg_left (q476 P key) (by norm_num : (0 : ℝ) ≤ (205287/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q481 P key) (by norm_num : (0 : ℝ) ≤ (205287/5000000)))
      (mul_le_mul_of_nonneg_left (q630 P) (by norm_num : (0 : ℝ) ≤ (1830017/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q668 P) (by norm_num : (0 : ℝ) ≤ (129199/1000000)))
      (mul_le_mul_of_nonneg_left (q669 P) (by norm_num : (0 : ℝ) ≤ (824483/10000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q677 P) (by norm_num : (0 : ℝ) ≤ (539947/2500000)))
      (mul_le_mul_of_nonneg_left (q716 P) (by norm_num : (0 : ℝ) ≤ (39873/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q725 P) (by norm_num : (0 : ℝ) ≤ (3610329/10000000)))
      (mul_le_mul_of_nonneg_left (q772 P) (by norm_num : (0 : ℝ) ≤ (362127/1250000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q781 P) (by norm_num : (0 : ℝ) ≤ (2181757/10000000)))
      (mul_le_mul_of_nonneg_left (q828 P) (by norm_num : (0 : ℝ) ≤ (5754159/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q837 P) (by norm_num : (0 : ℝ) ≤ (376593/5000000)))
      (mul_le_mul_of_nonneg_left (q885 P) (by norm_num : (0 : ℝ) ≤ (1815133/5000000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q1152 P key mark) (by norm_num : (0 : ℝ) ≤ (3527/100000)))
      (mul_le_mul_of_nonneg_left (q1189 P key mark) (by norm_num : (0 : ℝ) ≤ (42403/625000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q1300 P) (by norm_num : (0 : ℝ) ≤ (4995273/5000000)))
      (mul_le_mul_of_nonneg_left (lower0 P) (by norm_num : (0 : ℝ) ≤ (1/17500000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower1 P) (by norm_num : (0 : ℝ) ≤ (1/17500000)))
      (mul_le_mul_of_nonneg_left (lower2 P) (by norm_num : (0 : ℝ) ≤ (1/17500000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower3 P) (by norm_num : (0 : ℝ) ≤ (1/17500000)))
      (mul_le_mul_of_nonneg_left (lower4 P) (by norm_num : (0 : ℝ) ≤ (1/70000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower5 P) (by norm_num : (0 : ℝ) ≤ (1/70000000)))
      (mul_le_mul_of_nonneg_left (lower6 P) (by norm_num : (0 : ℝ) ≤ (1/14000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower7 P) (by norm_num : (0 : ℝ) ≤ (1/14000000)))
      (mul_le_mul_of_nonneg_left (lower8 P) (by norm_num : (0 : ℝ) ≤ (1/35000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower9 P) (by norm_num : (0 : ℝ) ≤ (1/35000000)))
      (mul_le_mul_of_nonneg_left (upper10 P) (by norm_num : (0 : ℝ) ≤ (1/70000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper11 P) (by norm_num : (0 : ℝ) ≤ (1/70000000)))
      (mul_le_mul_of_nonneg_left (lower12 P) (by norm_num : (0 : ℝ) ≤ (3/70000000)))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower13 P) (by norm_num : (0 : ℝ) ≤ (3/70000000)))
      (mul_le_mul_of_nonneg_left (lower14 P) (by norm_num : (0 : ℝ) ≤ (1/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower15 P) (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (mul_le_mul_of_nonneg_left (upper16 P) (by norm_num : (0 : ℝ) ≤ (175753/1000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower18 P) (by norm_num : (0 : ℝ) ≤ (1/20000000)))
      (mul_le_mul_of_nonneg_left (lower19 P) (by norm_num : (0 : ℝ) ≤ (7/200000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower20 P) (by norm_num : (0 : ℝ) ≤ (1/100000000)))
      (mul_le_mul_of_nonneg_left (lower21 P) (by norm_num : (0 : ℝ) ≤ (7/200000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower22 P) (by norm_num : (0 : ℝ) ≤ (1/20000000)))
      (mul_le_mul_of_nonneg_left (lower25 P key) (by norm_num : (0 : ℝ) ≤ (1130339/125000000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower27 P key) (by norm_num : (0 : ℝ) ≤ (14523/1250000000000)))
      (mul_le_mul_of_nonneg_left (lower31 P key) (by norm_num : (0 : ℝ) ≤ (41107/2500000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower33 P key) (by norm_num : (0 : ℝ) ≤ (14523/1250000000000)))
      (mul_le_mul_of_nonneg_left (lower35 P key) (by norm_num : (0 : ℝ) ≤ (18273/1250000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower37 P key) (by norm_num : (0 : ℝ) ≤ (22023/1250000000000)))
      (mul_le_mul_of_nonneg_left (lower39 P key) (by norm_num : (0 : ℝ) ≤ (18273/1250000000000)))))))))
  have th := t0 P
  linarith only [prices,th]

include key mark in
private theorem cap2 : (-1247/100000)≤theta P marks 1 := by
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q0 P key mark) (by norm_num : (0 : ℝ) ≤ (395291/1000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (q21 P key mark) (by norm_num : (0 : ℝ) ≤ 1))
      (mul_le_mul_of_nonneg_left (q35 P) (by norm_num : (0 : ℝ) ≤ (2246271/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q37 P) (by norm_num : (0 : ℝ) ≤ (7753729/10000000)))
      (mul_le_mul_of_nonneg_left (q53 P) (by norm_num : (0 : ℝ) ≤ 1)))
      (add_le_add (mul_le_mul_of_nonneg_left (q69 P) (by norm_num : (0 : ℝ) ≤ (86441/625000)))
      (mul_le_mul_of_nonneg_left (q85 P) (by norm_num : (0 : ℝ) ≤ (2983207/10000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q101 P) (by norm_num : (0 : ℝ) ≤ (4267243/10000000)))
      (mul_le_mul_of_nonneg_left (q117 P) (by norm_num : (0 : ℝ) ≤ (4267243/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q229 P) (by norm_num : (0 : ℝ) ≤ (1600151/10000000)))
      (mul_le_mul_of_nonneg_left (q427 P key) (by norm_num : (0 : ℝ) ≤ (122183/2500000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q432 P key) (by norm_num : (0 : ℝ) ≤ (122183/2500000)))
      (mul_le_mul_of_nonneg_left (q448 P key) (by norm_num : (0 : ℝ) ≤ (122183/2500000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q455 P key) (by norm_num : (0 : ℝ) ≤ (122183/2500000)))
      (mul_le_mul_of_nonneg_left (q462 P key) (by norm_num : (0 : ℝ) ≤ (122183/2500000)))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q469 P key) (by norm_num : (0 : ℝ) ≤ (122183/2500000)))
      (mul_le_mul_of_nonneg_left (q475 P key) (by norm_num : (0 : ℝ) ≤ (673/1000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q476 P key) (by norm_num : (0 : ℝ) ≤ (241001/5000000)))
      (mul_le_mul_of_nonneg_left (q481 P key) (by norm_num : (0 : ℝ) ≤ (122183/2500000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q604 P) (by norm_num : (0 : ℝ) ≤ (85049/156250)))
      (mul_le_mul_of_nonneg_left (q613 P) (by norm_num : (0 : ℝ) ≤ (199971/1250000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q660 P) (by norm_num : (0 : ℝ) ≤ (17921/10000000)))
      (mul_le_mul_of_nonneg_left (q669 P) (by norm_num : (0 : ℝ) ≤ (539047/1250000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q724 P) (by norm_num : (0 : ℝ) ≤ (1139053/2000000)))
      (mul_le_mul_of_nonneg_left (q733 P) (by norm_num : (0 : ℝ) ≤ (184213/1250000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q780 P) (by norm_num : (0 : ℝ) ≤ (28191/200000)))
      (mul_le_mul_of_nonneg_left (q788 P) (by norm_num : (0 : ℝ) ≤ (1428571/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q789 P) (by norm_num : (0 : ℝ) ≤ (116091/400000)))
      (mul_le_mul_of_nonneg_left (q845 P) (by norm_num : (0 : ℝ) ≤ (717831/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q853 P) (by norm_num : (0 : ℝ) ≤ (719041/2500000)))
      (mul_le_mul_of_nonneg_left (q895 P) (by norm_num : (0 : ℝ) ≤ (1283103/10000000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q1188 P key mark) (by norm_num : (0 : ℝ) ≤ (1031867/10000000)))
      (mul_le_mul_of_nonneg_left (q1194 P key mark) (by norm_num : (0 : ℝ) ≤ (13213/312500))))
      (add_le_add (mul_le_mul_of_nonneg_left (q1300 P) (by norm_num : (0 : ℝ) ≤ (1441627/5000000)))
      (mul_le_mul_of_nonneg_left (lower0 P) (by norm_num : (0 : ℝ) ≤ (3/70000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower1 P) (by norm_num : (0 : ℝ) ≤ (3/70000000)))
      (mul_le_mul_of_nonneg_left (lower2 P) (by norm_num : (0 : ℝ) ≤ (3/70000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower3 P) (by norm_num : (0 : ℝ) ≤ (3/70000000)))
      (mul_le_mul_of_nonneg_left (lower4 P) (by norm_num : (0 : ℝ) ≤ (11/700000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper5 P) (by norm_num : (0 : ℝ) ≤ (1/70000000)))
      (mul_le_mul_of_nonneg_left (lower6 P) (by norm_num : (0 : ℝ) ≤ (1/35000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower7 P) (by norm_num : (0 : ℝ) ≤ (1/35000000)))
      (mul_le_mul_of_nonneg_left (lower8 P) (by norm_num : (0 : ℝ) ≤ (1/14000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower9 P) (by norm_num : (0 : ℝ) ≤ (1/14000000)))
      (mul_le_mul_of_nonneg_left (upper10 P) (by norm_num : (0 : ℝ) ≤ (3/35000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper11 P) (by norm_num : (0 : ℝ) ≤ (3/35000000)))
      (mul_le_mul_of_nonneg_left (lower12 P) (by norm_num : (0 : ℝ) ≤ (1/17500000)))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower13 P) (by norm_num : (0 : ℝ) ≤ (1/17500000)))
      (mul_le_mul_of_nonneg_left (lower15 P) (by norm_num : (0 : ℝ) ≤ (3/100000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower16 P) (by norm_num : (0 : ℝ) ≤ (19/1000000000)))
      (mul_le_mul_of_nonneg_left (lower17 P) (by norm_num : (0 : ℝ) ≤ (33/1000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower18 P) (by norm_num : (0 : ℝ) ≤ (31/1000000000)))
      (mul_le_mul_of_nonneg_left (lower19 P) (by norm_num : (0 : ℝ) ≤ (1/20000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper20 P) (by norm_num : (0 : ℝ) ≤ (1/20000000)))
      (mul_le_mul_of_nonneg_left (lower21 P) (by norm_num : (0 : ℝ) ≤ (1/20000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower22 P) (by norm_num : (0 : ℝ) ≤ (31/1000000000)))
      (mul_le_mul_of_nonneg_left (upper25 P key) (by norm_num : (0 : ℝ) ≤ (26486199/5000000000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower27 P key) (by norm_num : (0 : ℝ) ≤ (127/312500000000)))
      (mul_le_mul_of_nonneg_left (upper31 P key) (by norm_num : (0 : ℝ) ≤ (893/625000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper33 P key) (by norm_num : (0 : ℝ) ≤ (173/39062500000)))
      (mul_le_mul_of_nonneg_left (upper35 P key) (by norm_num : (0 : ℝ) ≤ (173/39062500000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower37 P key) (by norm_num : (0 : ℝ) ≤ (491/312500000000)))
      (mul_le_mul_of_nonneg_left (upper39 P key) (by norm_num : (0 : ℝ) ≤ (19477/2500000000000)))))))))
  have th := t1 P
  linarith only [prices,th]

include key mark in
private theorem cap3 : theta P marks 1≤(9471/100000) := by
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q0 P key mark) (by norm_num : (0 : ℝ) ≤ (2056911/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (q87 P) (by norm_num : (0 : ℝ) ≤ (225077/2000000)))
      (mul_le_mul_of_nonneg_left (q133 P) (by norm_num : (0 : ℝ) ≤ (2592799/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q149 P) (by norm_num : (0 : ℝ) ≤ (2592799/10000000)))
      (mul_le_mul_of_nonneg_left (q165 P) (by norm_num : (0 : ℝ) ≤ (2592799/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q181 P) (by norm_num : (0 : ℝ) ≤ (2592799/10000000)))
      (mul_le_mul_of_nonneg_left (q195 P) (by norm_num : (0 : ℝ) ≤ (402137/1000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q211 P) (by norm_num : (0 : ℝ) ≤ (57327/400000)))
      (mul_le_mul_of_nonneg_left (q213 P) (by norm_num : (0 : ℝ) ≤ (517639/2000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q227 P) (by norm_num : (0 : ℝ) ≤ (1774923/2000000)))
      (mul_le_mul_of_nonneg_left (q273 P key mark) (by norm_num : (0 : ℝ) ≤ (3387397/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q275 P key mark) (by norm_num : (0 : ℝ) ≤ (2099821/10000000)))
      (mul_le_mul_of_nonneg_left (q427 P key) (by norm_num : (0 : ℝ) ≤ (93567/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q428 P key) (by norm_num : (0 : ℝ) ≤ (497/156250)))
      (mul_le_mul_of_nonneg_left (q432 P key) (by norm_num : (0 : ℝ) ≤ (109471/5000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q447 P key) (by norm_num : (0 : ℝ) ≤ (109471/5000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (q455 P key) (by norm_num : (0 : ℝ) ≤ (109471/5000000)))
      (mul_le_mul_of_nonneg_left (q462 P key) (by norm_num : (0 : ℝ) ≤ (109471/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q469 P key) (by norm_num : (0 : ℝ) ≤ (109471/5000000)))
      (mul_le_mul_of_nonneg_left (q476 P key) (by norm_num : (0 : ℝ) ≤ (109471/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q481 P key) (by norm_num : (0 : ℝ) ≤ (109471/5000000)))
      (mul_le_mul_of_nonneg_left (q629 P) (by norm_num : (0 : ℝ) ≤ (7757/400000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q630 P) (by norm_num : (0 : ℝ) ≤ (859519/10000000)))
      (mul_le_mul_of_nonneg_left (q668 P) (by norm_num : (0 : ℝ) ≤ (2594553/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q676 P) (by norm_num : (0 : ℝ) ≤ (374251/5000000)))
      (mul_le_mul_of_nonneg_left (q677 P) (by norm_num : (0 : ℝ) ≤ (33043/1250000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q716 P) (by norm_num : (0 : ℝ) ≤ (1014601/10000000)))
      (mul_le_mul_of_nonneg_left (q725 P) (by norm_num : (0 : ℝ) ≤ (1428571/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q772 P) (by norm_num : (0 : ℝ) ≤ (30248/78125)))
      (mul_le_mul_of_nonneg_left (q828 P) (by norm_num : (0 : ℝ) ≤ (30248/78125))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q888 P) (by norm_num : (0 : ℝ) ≤ (44707/1000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (q1279 P key mark) (by norm_num : (0 : ℝ) ≤ (750257/10000000)))
      (mul_le_mul_of_nonneg_left (q1300 P) (by norm_num : (0 : ℝ) ≤ (1864337/2000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower0 P) (by norm_num : (0 : ℝ) ≤ (3/28000000)))
      (mul_le_mul_of_nonneg_left (lower1 P) (by norm_num : (0 : ℝ) ≤ (1/17500000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower2 P) (by norm_num : (0 : ℝ) ≤ (1/17500000)))
      (mul_le_mul_of_nonneg_left (lower3 P) (by norm_num : (0 : ℝ) ≤ (1/17500000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower4 P) (by norm_num : (0 : ℝ) ≤ (23/140000000)))
      (mul_le_mul_of_nonneg_left (lower5 P) (by norm_num : (0 : ℝ) ≤ (1/8750000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper6 P) (by norm_num : (0 : ℝ) ≤ (1/35000000)))
      (mul_le_mul_of_nonneg_left (upper7 P) (by norm_num : (0 : ℝ) ≤ (1/35000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower8 P) (by norm_num : (0 : ℝ) ≤ (1/35000000)))
      (mul_le_mul_of_nonneg_left (lower9 P) (by norm_num : (0 : ℝ) ≤ (1/35000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower10 P) (by norm_num : (0 : ℝ) ≤ (3/35000000)))
      (mul_le_mul_of_nonneg_left (lower11 P) (by norm_num : (0 : ℝ) ≤ (3/35000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower12 P) (by norm_num : (0 : ℝ) ≤ (3/70000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (lower13 P) (by norm_num : (0 : ℝ) ≤ (3/70000000)))
      (mul_le_mul_of_nonneg_left (upper16 P) (by norm_num : (0 : ℝ) ≤ (2056911/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower17 P) (by norm_num : (0 : ℝ) ≤ (63/400000000)))
      (mul_le_mul_of_nonneg_left (lower19 P) (by norm_num : (0 : ℝ) ≤ (33/1000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower20 P) (by norm_num : (0 : ℝ) ≤ (29/500000000)))
      (mul_le_mul_of_nonneg_left (lower21 P) (by norm_num : (0 : ℝ) ≤ (9/200000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower22 P) (by norm_num : (0 : ℝ) ≤ (13/200000000)))
      (mul_le_mul_of_nonneg_left (upper25 P key) (by norm_num : (0 : ℝ) ≤ (4218109/250000000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper27 P key) (by norm_num : (0 : ℝ) ≤ (469/156250000000)))
      (mul_le_mul_of_nonneg_left (upper31 P key) (by norm_num : (0 : ℝ) ≤ (33469/2500000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper33 P key) (by norm_num : (0 : ℝ) ≤ (6991/1250000000000)))
      (mul_le_mul_of_nonneg_left (upper35 P key) (by norm_num : (0 : ℝ) ≤ (6991/1250000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper37 P key) (by norm_num : (0 : ℝ) ≤ (10741/1250000000000)))
      (mul_le_mul_of_nonneg_left (upper39 P key) (by norm_num : (0 : ℝ) ≤ (10741/1250000000000)))))))))
  have th := t1 P
  linarith only [prices,th]

include key mark in
private theorem cap4 : (5663/100000)≤theta P marks 2 := by
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q0 P key mark) (by norm_num : (0 : ℝ) ≤ (825089/2000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (q35 P) (by norm_num : (0 : ℝ) ≤ (2828329/5000000)))
      (mul_le_mul_of_nonneg_left (q37 P) (by norm_num : (0 : ℝ) ≤ (2171671/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q53 P) (by norm_num : (0 : ℝ) ≤ (1128343/1250000)))
      (mul_le_mul_of_nonneg_left (q85 P) (by norm_num : (0 : ℝ) ≤ (695197/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q101 P) (by norm_num : (0 : ℝ) ≤ (3401361/10000000)))
      (mul_le_mul_of_nonneg_left (q117 P) (by norm_num : (0 : ℝ) ≤ (3401361/10000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q231 P) (by norm_num : (0 : ℝ) ≤ (47273/200000)))
      (mul_le_mul_of_nonneg_left (q427 P key) (by norm_num : (0 : ℝ) ≤ (15967/1250000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q428 P key) (by norm_num : (0 : ℝ) ≤ (482283/10000000)))
      (mul_le_mul_of_nonneg_left (q432 P key) (by norm_num : (0 : ℝ) ≤ (610019/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q448 P key) (by norm_num : (0 : ℝ) ≤ (610019/10000000)))
      (mul_le_mul_of_nonneg_left (q455 P key) (by norm_num : (0 : ℝ) ≤ (610019/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q462 P key) (by norm_num : (0 : ℝ) ≤ (610019/10000000)))
      (mul_le_mul_of_nonneg_left (q469 P key) (by norm_num : (0 : ℝ) ≤ (610019/10000000)))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q476 P key) (by norm_num : (0 : ℝ) ≤ (610019/10000000)))
      (mul_le_mul_of_nonneg_left (q481 P key) (by norm_num : (0 : ℝ) ≤ (610019/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q604 P) (by norm_num : (0 : ℝ) ≤ (1080973/1250000)))
      (mul_le_mul_of_nonneg_left (q605 P) (by norm_num : (0 : ℝ) ≤ (33433/312500)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q660 P) (by norm_num : (0 : ℝ) ≤ (1768707/10000000)))
      (mul_le_mul_of_nonneg_left (q669 P) (by norm_num : (0 : ℝ) ≤ (2254697/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q724 P) (by norm_num : (0 : ℝ) ≤ (2857143/5000000)))
      (mul_le_mul_of_nonneg_left (q725 P) (by norm_num : (0 : ℝ) ≤ (507321/2000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q780 P) (by norm_num : (0 : ℝ) ≤ (2857143/10000000)))
      (mul_le_mul_of_nonneg_left (q781 P) (by norm_num : (0 : ℝ) ≤ (554017/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q789 P) (by norm_num : (0 : ℝ) ≤ (2857143/10000000)))
      (mul_le_mul_of_nonneg_left (q845 P) (by norm_num : (0 : ℝ) ≤ (507321/1000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q853 P) (by norm_num : (0 : ℝ) ≤ (160269/5000000)))
      (mul_le_mul_of_nonneg_left (q903 P) (by norm_num : (0 : ℝ) ≤ (1601527/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q1152 P key mark) (by norm_num : (0 : ℝ) ≤ (442389/5000000)))
      (mul_le_mul_of_nonneg_left (q1193 P key mark) (by norm_num : (0 : ℝ) ≤ (355513/2500000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q1194 P key mark) (by norm_num : (0 : ℝ) ≤ (9191/400000)))
      (mul_le_mul_of_nonneg_left (q1300 P) (by norm_num : (0 : ℝ) ≤ (495647/1250000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower0 P) (by norm_num : (0 : ℝ) ≤ (3/70000000)))
      (mul_le_mul_of_nonneg_left (lower1 P) (by norm_num : (0 : ℝ) ≤ (3/70000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower2 P) (by norm_num : (0 : ℝ) ≤ (3/70000000)))
      (mul_le_mul_of_nonneg_left (lower3 P) (by norm_num : (0 : ℝ) ≤ (1/43750000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower4 P) (by norm_num : (0 : ℝ) ≤ (67/700000000)))
      (mul_le_mul_of_nonneg_left (lower5 P) (by norm_num : (0 : ℝ) ≤ (3/35000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower6 P) (by norm_num : (0 : ℝ) ≤ (1/35000000)))
      (mul_le_mul_of_nonneg_left (lower7 P) (by norm_num : (0 : ℝ) ≤ (1/35000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower8 P) (by norm_num : (0 : ℝ) ≤ (1/14000000)))
      (mul_le_mul_of_nonneg_left (lower9 P) (by norm_num : (0 : ℝ) ≤ (1/14000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower10 P) (by norm_num : (0 : ℝ) ≤ (1/8750000)))
      (mul_le_mul_of_nonneg_left (lower11 P) (by norm_num : (0 : ℝ) ≤ (1/8750000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower12 P) (by norm_num : (0 : ℝ) ≤ (1/17500000)))
      (mul_le_mul_of_nonneg_left (lower13 P) (by norm_num : (0 : ℝ) ≤ (1/17500000)))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower14 P) (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (mul_le_mul_of_nonneg_left (lower15 P) (by norm_num : (0 : ℝ) ≤ (9/100000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower16 P) (by norm_num : (0 : ℝ) ≤ (1/62500000)))
      (mul_le_mul_of_nonneg_left (lower17 P) (by norm_num : (0 : ℝ) ≤ (69/1000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower18 P) (by norm_num : (0 : ℝ) ≤ (37/1000000000)))
      (mul_le_mul_of_nonneg_left (lower19 P) (by norm_num : (0 : ℝ) ≤ (1/20000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower20 P) (by norm_num : (0 : ℝ) ≤ (3/40000000)))
      (mul_le_mul_of_nonneg_left (lower21 P) (by norm_num : (0 : ℝ) ≤ (1/20000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower22 P) (by norm_num : (0 : ℝ) ≤ (3/40000000)))
      (mul_le_mul_of_nonneg_left (upper25 P key) (by norm_num : (0 : ℝ) ≤ (1005793/500000000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper27 P key) (by norm_num : (0 : ℝ) ≤ (2391/312500000000)))
      (mul_le_mul_of_nonneg_left (upper31 P key) (by norm_num : (0 : ℝ) ≤ (10049/2500000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper33 P key) (by norm_num : (0 : ℝ) ≤ (2549/2500000000000)))
      (mul_le_mul_of_nonneg_left (upper35 P key) (by norm_num : (0 : ℝ) ≤ (10049/2500000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper37 P key) (by norm_num : (0 : ℝ) ≤ (17549/2500000000000)))
      (mul_le_mul_of_nonneg_left (upper39 P key) (by norm_num : (0 : ℝ) ≤ (10049/2500000000000)))))))))
  have th := t2 P
  linarith only [prices,th]

include key mark in
private theorem cap5 : theta P marks 2≤(13613/100000) := by
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q0 P key mark) (by norm_num : (0 : ℝ) ≤ (601519/2500000)))
      (add_le_add (mul_le_mul_of_nonneg_left (q17 P key mark) (by norm_num : (0 : ℝ) ≤ (445389/5000000)))
      (mul_le_mul_of_nonneg_left (q89 P) (by norm_num : (0 : ℝ) ≤ (445389/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q103 P) (by norm_num : (0 : ℝ) ≤ (10701/312500)))
      (mul_le_mul_of_nonneg_left (q119 P) (by norm_num : (0 : ℝ) ≤ (10701/312500))))
      (add_le_add (mul_le_mul_of_nonneg_left (q133 P) (by norm_num : (0 : ℝ) ≤ (1771003/10000000)))
      (mul_le_mul_of_nonneg_left (q149 P) (by norm_num : (0 : ℝ) ≤ (1771003/10000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q165 P) (by norm_num : (0 : ℝ) ≤ (1874939/5000000)))
      (mul_le_mul_of_nonneg_left (q181 P) (by norm_num : (0 : ℝ) ≤ (1874939/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q195 P) (by norm_num : (0 : ℝ) ≤ (838347/2500000)))
      (mul_le_mul_of_nonneg_left (q197 P) (by norm_num : (0 : ℝ) ≤ (637379/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q213 P) (by norm_num : (0 : ℝ) ≤ (2314073/5000000)))
      (mul_le_mul_of_nonneg_left (q257 P key mark) (by norm_num : (0 : ℝ) ≤ (144319/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q259 P key mark) (by norm_num : (0 : ℝ) ≤ (8964903/10000000)))
      (mul_le_mul_of_nonneg_left (q428 P key) (by norm_num : (0 : ℝ) ≤ (187997/10000000)))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q431 P key) (by norm_num : (0 : ℝ) ≤ (187997/10000000)))
      (mul_le_mul_of_nonneg_left (q447 P key) (by norm_num : (0 : ℝ) ≤ (187997/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q455 P key) (by norm_num : (0 : ℝ) ≤ (187997/10000000)))
      (mul_le_mul_of_nonneg_left (q462 P key) (by norm_num : (0 : ℝ) ≤ (187997/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q469 P key) (by norm_num : (0 : ℝ) ≤ (187997/10000000)))
      (mul_le_mul_of_nonneg_left (q476 P key) (by norm_num : (0 : ℝ) ≤ (187997/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q481 P key) (by norm_num : (0 : ℝ) ≤ (187997/10000000)))
      (mul_le_mul_of_nonneg_left (q629 P) (by norm_num : (0 : ℝ) ≤ (637061/5000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q630 P) (by norm_num : (0 : ℝ) ≤ (7347/1000000)))
      (mul_le_mul_of_nonneg_left (q668 P) (by norm_num : (0 : ℝ) ≤ (1239547/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q676 P) (by norm_num : (0 : ℝ) ≤ (2084963/10000000)))
      (mul_le_mul_of_nonneg_left (q724 P) (by norm_num : (0 : ℝ) ≤ (3324509/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q772 P) (by norm_num : (0 : ℝ) ≤ (2223903/10000000)))
      (mul_le_mul_of_nonneg_left (q781 P) (by norm_num : (0 : ℝ) ≤ (550303/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q828 P) (by norm_num : (0 : ℝ) ≤ (3324509/10000000)))
      (mul_le_mul_of_nonneg_left (q881 P) (by norm_num : (0 : ℝ) ≤ (54401/2000000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q1272 P key mark) (by norm_num : (0 : ℝ) ≤ (26869/1250000)))
      (add_le_add (mul_le_mul_of_nonneg_left (q1278 P key mark) (by norm_num : (0 : ℝ) ≤ (297423/5000000)))
      (mul_le_mul_of_nonneg_left (q1300 P) (by norm_num : (0 : ℝ) ≤ (9381227/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper0 P) (by norm_num : (0 : ℝ) ≤ (11/175000000)))
      (mul_le_mul_of_nonneg_left (upper1 P) (by norm_num : (0 : ℝ) ≤ (3/70000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper2 P) (by norm_num : (0 : ℝ) ≤ (3/70000000)))
      (mul_le_mul_of_nonneg_left (upper3 P) (by norm_num : (0 : ℝ) ≤ (3/70000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper4 P) (by norm_num : (0 : ℝ) ≤ (1/175000000)))
      (mul_le_mul_of_nonneg_left (lower5 P) (by norm_num : (0 : ℝ) ≤ (1/70000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower6 P) (by norm_num : (0 : ℝ) ≤ (1/14000000)))
      (mul_le_mul_of_nonneg_left (lower7 P) (by norm_num : (0 : ℝ) ≤ (1/14000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper8 P) (by norm_num : (0 : ℝ) ≤ (1/14000000)))
      (mul_le_mul_of_nonneg_left (upper9 P) (by norm_num : (0 : ℝ) ≤ (1/14000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper10 P) (by norm_num : (0 : ℝ) ≤ (1/70000000)))
      (mul_le_mul_of_nonneg_left (upper11 P) (by norm_num : (0 : ℝ) ≤ (1/70000000)))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper12 P) (by norm_num : (0 : ℝ) ≤ (1/17500000)))
      (mul_le_mul_of_nonneg_left (upper13 P) (by norm_num : (0 : ℝ) ≤ (1/17500000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper16 P) (by norm_num : (0 : ℝ) ≤ (601519/2500000)))
      (mul_le_mul_of_nonneg_left (lower17 P) (by norm_num : (0 : ℝ) ≤ (1/100000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower18 P) (by norm_num : (0 : ℝ) ≤ (11/200000000)))
      (mul_le_mul_of_nonneg_left (upper19 P) (by norm_num : (0 : ℝ) ≤ (3/125000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower20 P) (by norm_num : (0 : ℝ) ≤ (1/1000000000)))
      (mul_le_mul_of_nonneg_left (upper21 P) (by norm_num : (0 : ℝ) ≤ (11/1000000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper22 P) (by norm_num : (0 : ℝ) ≤ (3/100000000)))
      (mul_le_mul_of_nonneg_left (lower25 P key) (by norm_num : (0 : ℝ) ≤ (3460033/156250000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower27 P key) (by norm_num : (0 : ℝ) ≤ (37073/10000000000000)))
      (mul_le_mul_of_nonneg_left (lower31 P key) (by norm_num : (0 : ℝ) ≤ (39417/5000000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower33 P key) (by norm_num : (0 : ℝ) ≤ (29113/2500000000000)))
      (mul_le_mul_of_nonneg_left (lower35 P key) (by norm_num : (0 : ℝ) ≤ (36613/2500000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower37 P key) (by norm_num : (0 : ℝ) ≤ (36613/2500000000000)))
      (mul_le_mul_of_nonneg_left (lower39 P key) (by norm_num : (0 : ℝ) ≤ (36613/2500000000000)))))))))
  have th := t2 P
  linarith only [prices,th]

include key mark in
private theorem cap6 : (2593/20000)≤theta P marks 3 := by
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q0 P key mark) (by norm_num : (0 : ℝ) ≤ (3325291/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (q53 P) (by norm_num : (0 : ℝ) ≤ (1646079/2000000)))
      (mul_le_mul_of_nonneg_left (q69 P) (by norm_num : (0 : ℝ) ≤ (175221/1000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q85 P) (by norm_num : (0 : ℝ) ≤ (175221/1000000)))
      (mul_le_mul_of_nonneg_left (q101 P) (by norm_num : (0 : ℝ) ≤ (175221/1000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q117 P) (by norm_num : (0 : ℝ) ≤ (175221/1000000)))
      (mul_le_mul_of_nonneg_left (q133 P) (by norm_num : (0 : ℝ) ≤ (175221/1000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q149 P) (by norm_num : (0 : ℝ) ≤ (175221/1000000)))
      (mul_le_mul_of_nonneg_left (q231 P) (by norm_num : (0 : ℝ) ≤ (353921/2000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q427 P key) (by norm_num : (0 : ℝ) ≤ (585701/10000000)))
      (mul_le_mul_of_nonneg_left (q432 P key) (by norm_num : (0 : ℝ) ≤ (585701/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q448 P key) (by norm_num : (0 : ℝ) ≤ (585701/10000000)))
      (mul_le_mul_of_nonneg_left (q455 P key) (by norm_num : (0 : ℝ) ≤ (585701/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q462 P key) (by norm_num : (0 : ℝ) ≤ (585701/10000000)))
      (mul_le_mul_of_nonneg_left (q469 P key) (by norm_num : (0 : ℝ) ≤ (585701/10000000)))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q475 P key) (by norm_num : (0 : ℝ) ≤ (78343/2500000)))
      (mul_le_mul_of_nonneg_left (q476 P key) (by norm_num : (0 : ℝ) ≤ (272329/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q481 P key) (by norm_num : (0 : ℝ) ≤ (585701/10000000)))
      (mul_le_mul_of_nonneg_left (q604 P) (by norm_num : (0 : ℝ) ≤ (7038417/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q613 P) (by norm_num : (0 : ℝ) ≤ (1659517/10000000)))
      (mul_le_mul_of_nonneg_left (q660 P) (by norm_num : (0 : ℝ) ≤ (2090637/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q669 P) (by norm_num : (0 : ℝ) ≤ (3088089/10000000)))
      (mul_le_mul_of_nonneg_left (q716 P) (by norm_num : (0 : ℝ) ≤ (1324131/10000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q725 P) (by norm_num : (0 : ℝ) ≤ (225833/500000)))
      (mul_le_mul_of_nonneg_left (q780 P) (by norm_num : (0 : ℝ) ≤ (123213/625000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q781 P) (by norm_num : (0 : ℝ) ≤ (3220717/10000000)))
      (mul_le_mul_of_nonneg_left (q789 P) (by norm_num : (0 : ℝ) ≤ (194461/2000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q837 P) (by norm_num : (0 : ℝ) ≤ (906411/10000000)))
      (mul_le_mul_of_nonneg_left (q845 P) (by norm_num : (0 : ℝ) ≤ (3829447/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q903 P) (by norm_num : (0 : ℝ) ≤ (768841/5000000)))
      (mul_le_mul_of_nonneg_left (q1151 P key mark) (by norm_num : (0 : ℝ) ≤ (989939/10000000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q1152 P key mark) (by norm_num : (0 : ℝ) ≤ (111097/1250000)))
      (add_le_add (mul_le_mul_of_nonneg_left (q1300 P) (by norm_num : (0 : ℝ) ≤ (3307287/10000000)))
      (mul_le_mul_of_nonneg_left (upper0 P) (by norm_num : (0 : ℝ) ≤ (1/17500000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper1 P) (by norm_num : (0 : ℝ) ≤ (1/17500000)))
      (mul_le_mul_of_nonneg_left (upper2 P) (by norm_num : (0 : ℝ) ≤ (1/17500000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper3 P) (by norm_num : (0 : ℝ) ≤ (27/350000000)))
      (mul_le_mul_of_nonneg_left (upper4 P) (by norm_num : (0 : ℝ) ≤ (1/70000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper5 P) (by norm_num : (0 : ℝ) ≤ (1/70000000)))
      (mul_le_mul_of_nonneg_left (lower6 P) (by norm_num : (0 : ℝ) ≤ (1/35000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower7 P) (by norm_num : (0 : ℝ) ≤ (1/35000000)))
      (mul_le_mul_of_nonneg_left (upper8 P) (by norm_num : (0 : ℝ) ≤ (1/35000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper9 P) (by norm_num : (0 : ℝ) ≤ (1/35000000)))
      (mul_le_mul_of_nonneg_left (lower10 P) (by norm_num : (0 : ℝ) ≤ (1/70000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower11 P) (by norm_num : (0 : ℝ) ≤ (1/70000000)))
      (mul_le_mul_of_nonneg_left (upper12 P) (by norm_num : (0 : ℝ) ≤ (3/70000000)))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper13 P) (by norm_num : (0 : ℝ) ≤ (3/70000000)))
      (mul_le_mul_of_nonneg_left (upper15 P) (by norm_num : (0 : ℝ) ≤ (1/50000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper16 P) (by norm_num : (0 : ℝ) ≤ (3/100000000)))
      (mul_le_mul_of_nonneg_left (upper17 P) (by norm_num : (0 : ℝ) ≤ (1/200000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower18 P) (by norm_num : (0 : ℝ) ≤ (1/50000000)))
      (mul_le_mul_of_nonneg_left (upper19 P) (by norm_num : (0 : ℝ) ≤ (1/200000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower20 P) (by norm_num : (0 : ℝ) ≤ (1/40000000)))
      (mul_le_mul_of_nonneg_left (upper21 P) (by norm_num : (0 : ℝ) ≤ (1/40000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper22 P) (by norm_num : (0 : ℝ) ≤ (1/80000000)))
      (mul_le_mul_of_nonneg_left (lower25 P key) (by norm_num : (0 : ℝ) ≤ (6947997/250000000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower27 P key) (by norm_num : (0 : ℝ) ≤ (367/39062500000)))
      (mul_le_mul_of_nonneg_left (lower31 P key) (by norm_num : (0 : ℝ) ≤ (55429/2500000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower33 P key) (by norm_num : (0 : ℝ) ≤ (47929/2500000000000)))
      (mul_le_mul_of_nonneg_left (lower35 P key) (by norm_num : (0 : ℝ) ≤ (55429/2500000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower37 P key) (by norm_num : (0 : ℝ) ≤ (47929/2500000000000)))
      (mul_le_mul_of_nonneg_left (lower39 P key) (by norm_num : (0 : ℝ) ≤ (51587/2500000000000)))))))))
  have th := t3 P
  linarith only [prices,th]

include key mark in
private theorem cap7 : theta P marks 3≤(3969/20000) := by
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q0 P key mark) (by norm_num : (0 : ℝ) ≤ (2937/10000)))
      (mul_le_mul_of_nonneg_left (q19 P key mark) (by norm_num : (0 : ℝ) ≤ (862667/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q37 P) (by norm_num : (0 : ℝ) ≤ (136087/500000)))
      (mul_le_mul_of_nonneg_left (q39 P) (by norm_num : (0 : ℝ) ≤ (363913/500000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q87 P) (by norm_num : (0 : ℝ) ≤ (54639/5000000)))
      (mul_le_mul_of_nonneg_left (q89 P) (by norm_num : (0 : ℝ) ≤ (753389/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q135 P) (by norm_num : (0 : ℝ) ≤ (43019/400000)))
      (mul_le_mul_of_nonneg_left (q151 P) (by norm_num : (0 : ℝ) ≤ (43019/400000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q165 P) (by norm_num : (0 : ℝ) ≤ (278233/625000)))
      (mul_le_mul_of_nonneg_left (q181 P) (by norm_num : (0 : ℝ) ≤ (278233/625000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q197 P) (by norm_num : (0 : ℝ) ≤ (278233/625000)))
      (mul_le_mul_of_nonneg_left (q213 P) (by norm_num : (0 : ℝ) ≤ (278233/625000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q259 P key mark) (by norm_num : (0 : ℝ) ≤ (9137333/10000000)))
      (mul_le_mul_of_nonneg_left (q428 P key) (by norm_num : (0 : ℝ) ≤ (60353/2500000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q432 P key) (by norm_num : (0 : ℝ) ≤ (60353/2500000)))
      (mul_le_mul_of_nonneg_left (q447 P key) (by norm_num : (0 : ℝ) ≤ (60353/2500000)))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q455 P key) (by norm_num : (0 : ℝ) ≤ (60353/2500000)))
      (mul_le_mul_of_nonneg_left (q462 P key) (by norm_num : (0 : ℝ) ≤ (60353/2500000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q469 P key) (by norm_num : (0 : ℝ) ≤ (60353/2500000)))
      (mul_le_mul_of_nonneg_left (q476 P key) (by norm_num : (0 : ℝ) ≤ (60353/2500000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q481 P key) (by norm_num : (0 : ℝ) ≤ (60353/2500000)))
      (mul_le_mul_of_nonneg_left (q629 P) (by norm_num : (0 : ℝ) ≤ (1371839/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q630 P) (by norm_num : (0 : ℝ) ≤ (252923/10000000)))
      (mul_le_mul_of_nonneg_left (q676 P) (by norm_num : (0 : ℝ) ≤ (3562903/10000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q677 P) (by norm_num : (0 : ℝ) ≤ (353097/10000000)))
      (mul_le_mul_of_nonneg_left (q724 P) (by norm_num : (0 : ℝ) ≤ (963881/2500000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q732 P) (by norm_num : (0 : ℝ) ≤ (103393/2500000)))
      (mul_le_mul_of_nonneg_left (q772 P) (by norm_num : (0 : ℝ) ≤ (373733/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q781 P) (by norm_num : (0 : ℝ) ≤ (973841/5000000)))
      (mul_le_mul_of_nonneg_left (q828 P) (by norm_num : (0 : ℝ) ≤ (807719/2500000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q837 P) (by norm_num : (0 : ℝ) ≤ (519111/10000000)))
      (mul_le_mul_of_nonneg_left (q888 P) (by norm_num : (0 : ℝ) ≤ (61619/1250000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q1277 P key mark) (by norm_num : (0 : ℝ) ≤ (25173/250000)))
      (mul_le_mul_of_nonneg_left (q1278 P key mark) (by norm_num : (0 : ℝ) ≤ (51937/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q1300 P) (by norm_num : (0 : ℝ) ≤ (4815143/5000000)))
      (mul_le_mul_of_nonneg_left (upper0 P) (by norm_num : (0 : ℝ) ≤ (51/700000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper1 P) (by norm_num : (0 : ℝ) ≤ (3/70000000)))
      (mul_le_mul_of_nonneg_left (upper2 P) (by norm_num : (0 : ℝ) ≤ (3/70000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper3 P) (by norm_num : (0 : ℝ) ≤ (3/70000000)))
      (mul_le_mul_of_nonneg_left (upper4 P) (by norm_num : (0 : ℝ) ≤ (11/700000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower5 P) (by norm_num : (0 : ℝ) ≤ (1/70000000)))
      (mul_le_mul_of_nonneg_left (upper6 P) (by norm_num : (0 : ℝ) ≤ (1/35000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper7 P) (by norm_num : (0 : ℝ) ≤ (1/35000000)))
      (mul_le_mul_of_nonneg_left (upper8 P) (by norm_num : (0 : ℝ) ≤ (1/14000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper9 P) (by norm_num : (0 : ℝ) ≤ (1/14000000)))
      (mul_le_mul_of_nonneg_left (upper10 P) (by norm_num : (0 : ℝ) ≤ (1/70000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper11 P) (by norm_num : (0 : ℝ) ≤ (1/70000000)))
      (mul_le_mul_of_nonneg_left (lower12 P) (by norm_num : (0 : ℝ) ≤ (3/70000000)))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower13 P) (by norm_num : (0 : ℝ) ≤ (3/70000000)))
      (mul_le_mul_of_nonneg_left (upper14 P) (by norm_num : (0 : ℝ) ≤ (1/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper15 P) (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (mul_le_mul_of_nonneg_left (upper16 P) (by norm_num : (0 : ℝ) ≤ (1/100000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower17 P) (by norm_num : (0 : ℝ) ≤ (3/100000000)))
      (mul_le_mul_of_nonneg_left (upper19 P) (by norm_num : (0 : ℝ) ≤ (1/40000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower20 P) (by norm_num : (0 : ℝ) ≤ (1/1000000000)))
      (mul_le_mul_of_nonneg_left (lower21 P) (by norm_num : (0 : ℝ) ≤ (13/500000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper22 P) (by norm_num : (0 : ℝ) ≤ (1/40000000)))
      (mul_le_mul_of_nonneg_left (lower25 P key) (by norm_num : (0 : ℝ) ≤ (2580613/500000000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower27 P key) (by norm_num : (0 : ℝ) ≤ (101/9765625000)))
      (mul_le_mul_of_nonneg_left (upper31 P key) (by norm_num : (0 : ℝ) ≤ (67/1250000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower33 P key) (by norm_num : (0 : ℝ) ≤ (581/312500000000)))
      (mul_le_mul_of_nonneg_left (lower35 P key) (by norm_num : (0 : ℝ) ≤ (3037/625000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower37 P key) (by norm_num : (0 : ℝ) ≤ (581/312500000000)))
      (mul_le_mul_of_nonneg_left (upper39 P key) (by norm_num : (0 : ℝ) ≤ (713/625000000000)))))))))
  have th := t3 P
  linarith only [prices,th]

include key mark in
private theorem cap8 : (9533/50000)≤theta P marks 4 := by
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q0 P key mark) (by norm_num : (0 : ℝ) ≤ (297477/1250000)))
      (add_le_add (mul_le_mul_of_nonneg_left (q47 P) (by norm_num : (0 : ℝ) ≤ (4079/250000)))
      (mul_le_mul_of_nonneg_left (q67 P) (by norm_num : (0 : ℝ) ≤ (138141/500000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q83 P) (by norm_num : (0 : ℝ) ≤ (3349359/10000000)))
      (mul_le_mul_of_nonneg_left (q101 P) (by norm_num : (0 : ℝ) ≤ (1920787/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q117 P) (by norm_num : (0 : ℝ) ≤ (1920787/10000000)))
      (mul_le_mul_of_nonneg_left (q133 P) (by norm_num : (0 : ℝ) ≤ (1920787/10000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q149 P) (by norm_num : (0 : ℝ) ≤ (1920787/10000000)))
      (mul_le_mul_of_nonneg_left (q165 P) (by norm_num : (0 : ℝ) ≤ (1920787/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q181 P) (by norm_num : (0 : ℝ) ≤ (1920787/10000000)))
      (mul_le_mul_of_nonneg_left (q231 P) (by norm_num : (0 : ℝ) ≤ (374849/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q263 P key mark) (by norm_num : (0 : ℝ) ≤ (4079/250000)))
      (mul_le_mul_of_nonneg_left (q426 P key) (by norm_num : (0 : ℝ) ≤ (22239/625000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q433 P key) (by norm_num : (0 : ℝ) ≤ (22239/625000)))
      (mul_le_mul_of_nonneg_left (q448 P key) (by norm_num : (0 : ℝ) ≤ (22239/625000)))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q455 P key) (by norm_num : (0 : ℝ) ≤ (22239/625000)))
      (mul_le_mul_of_nonneg_left (q462 P key) (by norm_num : (0 : ℝ) ≤ (22239/625000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q469 P key) (by norm_num : (0 : ℝ) ≤ (22239/625000)))
      (mul_le_mul_of_nonneg_left (q476 P key) (by norm_num : (0 : ℝ) ≤ (22239/625000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q481 P key) (by norm_num : (0 : ℝ) ≤ (22239/625000)))
      (mul_le_mul_of_nonneg_left (q604 P) (by norm_num : (0 : ℝ) ≤ (3146171/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q660 P) (by norm_num : (0 : ℝ) ≤ (3146171/5000000)))
      (mul_le_mul_of_nonneg_left (q716 P) (by norm_num : (0 : ℝ) ≤ (3435199/10000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q725 P) (by norm_num : (0 : ℝ) ≤ (1428571/10000000)))
      (mul_le_mul_of_nonneg_left (q772 P) (by norm_num : (0 : ℝ) ≤ (72257/1250000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q781 P) (by norm_num : (0 : ℝ) ≤ (2857143/10000000)))
      (mul_le_mul_of_nonneg_left (q836 P) (by norm_num : (0 : ℝ) ≤ (195311/1250000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q837 P) (by norm_num : (0 : ℝ) ≤ (700493/10000000)))
      (mul_le_mul_of_nonneg_left (q845 P) (by norm_num : (0 : ℝ) ≤ (832217/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q902 P) (by norm_num : (0 : ℝ) ≤ (317197/2000000)))
      (mul_le_mul_of_nonneg_left (q1155 P key mark) (by norm_num : (0 : ℝ) ≤ (379533/10000000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q1156 P key mark) (by norm_num : (0 : ℝ) ≤ (68277/5000000)))
      (mul_le_mul_of_nonneg_left (q1189 P key mark) (by norm_num : (0 : ℝ) ≤ (15641/400000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q1300 P) (by norm_num : (0 : ℝ) ≤ (624711/2500000)))
      (mul_le_mul_of_nonneg_left (upper0 P) (by norm_num : (0 : ℝ) ≤ (1/17500000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper1 P) (by norm_num : (0 : ℝ) ≤ (1/17500000)))
      (mul_le_mul_of_nonneg_left (upper2 P) (by norm_num : (0 : ℝ) ≤ (1/17500000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper3 P) (by norm_num : (0 : ℝ) ≤ (9/280000000)))
      (mul_le_mul_of_nonneg_left (upper4 P) (by norm_num : (0 : ℝ) ≤ (23/140000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper5 P) (by norm_num : (0 : ℝ) ≤ (1/70000000)))
      (mul_le_mul_of_nonneg_left (upper6 P) (by norm_num : (0 : ℝ) ≤ (1/14000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper7 P) (by norm_num : (0 : ℝ) ≤ (1/14000000)))
      (mul_le_mul_of_nonneg_left (upper8 P) (by norm_num : (0 : ℝ) ≤ (9/70000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper9 P) (by norm_num : (0 : ℝ) ≤ (9/70000000)))
      (mul_le_mul_of_nonneg_left (upper10 P) (by norm_num : (0 : ℝ) ≤ (3/35000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper11 P) (by norm_num : (0 : ℝ) ≤ (3/35000000)))
      (mul_le_mul_of_nonneg_left (upper12 P) (by norm_num : (0 : ℝ) ≤ (3/70000000)))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper13 P) (by norm_num : (0 : ℝ) ≤ (3/70000000)))
      (mul_le_mul_of_nonneg_left (upper14 P) (by norm_num : (0 : ℝ) ≤ (1/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper15 P) (by norm_num : (0 : ℝ) ≤ (1/8000000)))
      (mul_le_mul_of_nonneg_left (upper16 P) (by norm_num : (0 : ℝ) ≤ (1178921/8000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper17 P) (by norm_num : (0 : ℝ) ≤ (1/100000000)))
      (mul_le_mul_of_nonneg_left (lower18 P) (by norm_num : (0 : ℝ) ≤ (1/250000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper19 P) (by norm_num : (0 : ℝ) ≤ (21/1000000000)))
      (mul_le_mul_of_nonneg_left (lower20 P) (by norm_num : (0 : ℝ) ≤ (1/250000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper22 P) (by norm_num : (0 : ℝ) ≤ (3/200000000)))
      (mul_le_mul_of_nonneg_left (lower25 P key) (by norm_num : (0 : ℝ) ≤ (2550693/250000000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower27 P key) (by norm_num : (0 : ℝ) ≤ (1327/156250000000)))
      (mul_le_mul_of_nonneg_left (lower31 P key) (by norm_num : (0 : ℝ) ≤ (2037/312500000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower33 P key) (by norm_num : (0 : ℝ) ≤ (2037/312500000000)))
      (mul_le_mul_of_nonneg_left (lower35 P key) (by norm_num : (0 : ℝ) ≤ (5949/625000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower37 P key) (by norm_num : (0 : ℝ) ≤ (2037/312500000000)))
      (mul_le_mul_of_nonneg_left (lower39 P key) (by norm_num : (0 : ℝ) ≤ (2037/312500000000)))))))))
  have th := t4 P
  linarith only [prices,th]

include key mark in
private theorem cap9 : theta P marks 4≤(6651/25000) := by
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q0 P key mark) (by norm_num : (0 : ℝ) ≤ (2773109/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (q17 P key mark) (by norm_num : (0 : ℝ) ≤ (31929/2500000)))
      (mul_le_mul_of_nonneg_left (q19 P key mark) (by norm_num : (0 : ℝ) ≤ (1065757/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q35 P) (by norm_num : (0 : ℝ) ≤ (906373/1250000)))
      (mul_le_mul_of_nonneg_left (q51 P) (by norm_num : (0 : ℝ) ≤ (15361/100000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q53 P) (by norm_num : (0 : ℝ) ≤ (8987/31250)))
      (mul_le_mul_of_nonneg_left (q197 P) (by norm_num : (0 : ℝ) ≤ (598551/2000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q213 P) (by norm_num : (0 : ℝ) ≤ (598551/2000000)))
      (mul_le_mul_of_nonneg_left (q227 P) (by norm_num : (0 : ℝ) ≤ (164557/1000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q259 P key mark) (by norm_num : (0 : ℝ) ≤ (6057511/10000000)))
      (mul_le_mul_of_nonneg_left (q430 P key) (by norm_num : (0 : ℝ) ≤ (171473/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q432 P key) (by norm_num : (0 : ℝ) ≤ (171473/5000000)))
      (mul_le_mul_of_nonneg_left (q446 P key) (by norm_num : (0 : ℝ) ≤ (171473/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q454 P key) (by norm_num : (0 : ℝ) ≤ (242867/10000000)))
      (mul_le_mul_of_nonneg_left (q455 P key) (by norm_num : (0 : ℝ) ≤ (50039/5000000)))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q462 P key) (by norm_num : (0 : ℝ) ≤ (171473/5000000)))
      (mul_le_mul_of_nonneg_left (q469 P key) (by norm_num : (0 : ℝ) ≤ (171473/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q476 P key) (by norm_num : (0 : ℝ) ≤ (171473/5000000)))
      (mul_le_mul_of_nonneg_left (q481 P key) (by norm_num : (0 : ℝ) ≤ (171473/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q646 P) (by norm_num : (0 : ℝ) ≤ (157563/1250000)))
      (mul_le_mul_of_nonneg_left (q685 P) (by norm_num : (0 : ℝ) ≤ (157563/625000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q693 P) (by norm_num : (0 : ℝ) ≤ (168067/10000000)))
      (mul_le_mul_of_nonneg_left (q724 P) (by norm_num : (0 : ℝ) ≤ (157563/1250000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q732 P) (by norm_num : (0 : ℝ) ≤ (455091/5000000)))
      (mul_le_mul_of_nonneg_left (q733 P) (by norm_num : (0 : ℝ) ≤ (1946961/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q780 P) (by norm_num : (0 : ℝ) ≤ (5027829/10000000)))
      (mul_le_mul_of_nonneg_left (q781 P) (by norm_num : (0 : ℝ) ≤ (51839/1000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q828 P) (by norm_num : (0 : ℝ) ≤ (1899461/10000000)))
      (mul_le_mul_of_nonneg_left (q837 P) (by norm_num : (0 : ℝ) ≤ (2082573/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q880 P) (by norm_num : (0 : ℝ) ≤ (17507/250000)))
      (mul_le_mul_of_nonneg_left (q1146 P key mark) (by norm_num : (0 : ℝ) ≤ (1495973/10000000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q1230 P key mark) (by norm_num : (0 : ℝ) ≤ (67811/625000)))
      (mul_le_mul_of_nonneg_left (q1300 P) (by norm_num : (0 : ℝ) ≤ (8403361/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower0 P) (by norm_num : (0 : ℝ) ≤ (41/350000000)))
      (mul_le_mul_of_nonneg_left (lower1 P) (by norm_num : (0 : ℝ) ≤ (1/17500000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower2 P) (by norm_num : (0 : ℝ) ≤ (1/17500000)))
      (mul_le_mul_of_nonneg_left (lower3 P) (by norm_num : (0 : ℝ) ≤ (33/700000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower4 P) (by norm_num : (0 : ℝ) ≤ (1/70000000)))
      (mul_le_mul_of_nonneg_left (lower5 P) (by norm_num : (0 : ℝ) ≤ (1/70000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper6 P) (by norm_num : (0 : ℝ) ≤ (1/35000000)))
      (mul_le_mul_of_nonneg_left (upper7 P) (by norm_num : (0 : ℝ) ≤ (1/35000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower8 P) (by norm_num : (0 : ℝ) ≤ (1/35000000)))
      (mul_le_mul_of_nonneg_left (lower9 P) (by norm_num : (0 : ℝ) ≤ (1/35000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower10 P) (by norm_num : (0 : ℝ) ≤ (3/35000000)))
      (mul_le_mul_of_nonneg_left (lower11 P) (by norm_num : (0 : ℝ) ≤ (3/35000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper12 P) (by norm_num : (0 : ℝ) ≤ (1/17500000)))
      (mul_le_mul_of_nonneg_left (upper13 P) (by norm_num : (0 : ℝ) ≤ (1/17500000)))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower15 P) (by norm_num : (0 : ℝ) ≤ (3/100000000)))
      (mul_le_mul_of_nonneg_left (lower16 P) (by norm_num : (0 : ℝ) ≤ (3/100000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper17 P) (by norm_num : (0 : ℝ) ≤ (1/50000000)))
      (mul_le_mul_of_nonneg_left (upper18 P) (by norm_num : (0 : ℝ) ≤ (1/20000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower19 P) (by norm_num : (0 : ℝ) ≤ (1/40000000)))
      (mul_le_mul_of_nonneg_left (lower20 P) (by norm_num : (0 : ℝ) ≤ (1/20000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper21 P) (by norm_num : (0 : ℝ) ≤ (3/200000000)))
      (mul_le_mul_of_nonneg_left (lower22 P) (by norm_num : (0 : ℝ) ≤ (1/25000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower25 P key) (by norm_num : (0 : ℝ) ≤ (98698767/5000000000000000)))
      (mul_le_mul_of_nonneg_left (lower27 P key) (by norm_num : (0 : ℝ) ≤ (689/78125000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower31 P key) (by norm_num : (0 : ℝ) ≤ (689/78125000000)))
      (mul_le_mul_of_nonneg_left (upper33 P key) (by norm_num : (0 : ℝ) ≤ (177389/5000000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower34 P) (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (mul_le_mul_of_nonneg_left (lower35 P key) (by norm_num : (0 : ℝ) ≤ (12517/1250000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower37 P key) (by norm_num : (0 : ℝ) ≤ (8767/1250000000000)))
      (mul_le_mul_of_nonneg_left (lower39 P key) (by norm_num : (0 : ℝ) ≤ (16267/1250000000000)))))))))
  have th := t4 P
  linarith only [prices,th]

include key mark in
private theorem cap10 : (5191/20000)≤theta P marks 5 := by
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q0 P key mark) (by norm_num : (0 : ℝ) ≤ (316577/1250000)))
      (add_le_add (mul_le_mul_of_nonneg_left (q45 P) (by norm_num : (0 : ℝ) ≤ (460207/5000000)))
      (mul_le_mul_of_nonneg_left (q47 P) (by norm_num : (0 : ℝ) ≤ (236203/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q85 P) (by norm_num : (0 : ℝ) ≤ (9627329/10000000)))
      (mul_le_mul_of_nonneg_left (q87 P) (by norm_num : (0 : ℝ) ≤ (372671/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q99 P) (by norm_num : (0 : ℝ) ≤ (4649/100000)))
      (mul_le_mul_of_nonneg_left (q101 P) (by norm_num : (0 : ℝ) ≤ (1817703/5000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q115 P) (by norm_num : (0 : ℝ) ≤ (2050153/5000000)))
      (mul_le_mul_of_nonneg_left (q133 P) (by norm_num : (0 : ℝ) ≤ (181541/625000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q149 P) (by norm_num : (0 : ℝ) ≤ (181541/625000)))
      (mul_le_mul_of_nonneg_left (q165 P) (by norm_num : (0 : ℝ) ≤ (181541/625000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q181 P) (by norm_num : (0 : ℝ) ≤ (181541/625000)))
      (mul_le_mul_of_nonneg_left (q229 P) (by norm_num : (0 : ℝ) ≤ (578309/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q261 P key mark) (by norm_num : (0 : ℝ) ≤ (578309/5000000)))
      (mul_le_mul_of_nonneg_left (q427 P key) (by norm_num : (0 : ℝ) ≤ (67861/2500000)))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q428 P key) (by norm_num : (0 : ℝ) ≤ (25473/10000000)))
      (mul_le_mul_of_nonneg_left (q433 P key) (by norm_num : (0 : ℝ) ≤ (296917/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q446 P key) (by norm_num : (0 : ℝ) ≤ (296917/10000000)))
      (mul_le_mul_of_nonneg_left (q455 P key) (by norm_num : (0 : ℝ) ≤ (296917/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q462 P key) (by norm_num : (0 : ℝ) ≤ (296917/10000000)))
      (mul_le_mul_of_nonneg_left (q469 P key) (by norm_num : (0 : ℝ) ≤ (296917/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q476 P key) (by norm_num : (0 : ℝ) ≤ (296917/10000000)))
      (mul_le_mul_of_nonneg_left (q481 P key) (by norm_num : (0 : ℝ) ≤ (296917/10000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q615 P) (by norm_num : (0 : ℝ) ≤ (779517/10000000)))
      (mul_le_mul_of_nonneg_left (q660 P) (by norm_num : (0 : ℝ) ≤ (65633/125000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q716 P) (by norm_num : (0 : ℝ) ≤ (1196199/2500000)))
      (mul_le_mul_of_nonneg_left (q725 P) (by norm_num : (0 : ℝ) ≤ (116461/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q772 P) (by norm_num : (0 : ℝ) ≤ (1927653/10000000)))
      (mul_le_mul_of_nonneg_left (q781 P) (by norm_num : (0 : ℝ) ≤ (830747/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q836 P) (by norm_num : (0 : ℝ) ≤ (4879823/10000000)))
      (mul_le_mul_of_nonneg_left (q837 P) (by norm_num : (0 : ℝ) ≤ (185409/10000000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q894 P) (by norm_num : (0 : ℝ) ≤ (41357/312500)))
      (mul_le_mul_of_nonneg_left (q1152 P key mark) (by norm_num : (0 : ℝ) ≤ (430261/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q1158 P key mark) (by norm_num : (0 : ℝ) ≤ (62121/1000000)))
      (mul_le_mul_of_nonneg_left (q1300 P) (by norm_num : (0 : ℝ) ≤ (181833/500000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower0 P) (by norm_num : (0 : ℝ) ≤ (3/70000000)))
      (mul_le_mul_of_nonneg_left (lower1 P) (by norm_num : (0 : ℝ) ≤ (3/70000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper2 P) (by norm_num : (0 : ℝ) ≤ (1/17500000)))
      (mul_le_mul_of_nonneg_left (lower3 P) (by norm_num : (0 : ℝ) ≤ (37/700000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper4 P) (by norm_num : (0 : ℝ) ≤ (1/70000000)))
      (mul_le_mul_of_nonneg_left (upper5 P) (by norm_num : (0 : ℝ) ≤ (1/70000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower6 P) (by norm_num : (0 : ℝ) ≤ (1/35000000)))
      (mul_le_mul_of_nonneg_left (lower7 P) (by norm_num : (0 : ℝ) ≤ (1/35000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper8 P) (by norm_num : (0 : ℝ) ≤ (1/35000000)))
      (mul_le_mul_of_nonneg_left (upper9 P) (by norm_num : (0 : ℝ) ≤ (1/35000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower10 P) (by norm_num : (0 : ℝ) ≤ (1/70000000)))
      (mul_le_mul_of_nonneg_left (lower11 P) (by norm_num : (0 : ℝ) ≤ (1/70000000)))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower12 P) (by norm_num : (0 : ℝ) ≤ (1/17500000)))
      (mul_le_mul_of_nonneg_left (lower13 P) (by norm_num : (0 : ℝ) ≤ (1/17500000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower15 P) (by norm_num : (0 : ℝ) ≤ (1/100000000)))
      (mul_le_mul_of_nonneg_left (upper16 P) (by norm_num : (0 : ℝ) ≤ (29/200000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper17 P) (by norm_num : (0 : ℝ) ≤ (67/2000000000)))
      (mul_le_mul_of_nonneg_left (upper18 P) (by norm_num : (0 : ℝ) ≤ (7/500000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper19 P) (by norm_num : (0 : ℝ) ≤ (3/62500000)))
      (mul_le_mul_of_nonneg_left (upper20 P) (by norm_num : (0 : ℝ) ≤ (23/1000000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper22 P) (by norm_num : (0 : ℝ) ≤ (31/1000000000)))
      (mul_le_mul_of_nonneg_left (upper25 P key) (by norm_num : (0 : ℝ) ≤ (4731877/500000000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower27 P key) (by norm_num : (0 : ℝ) ≤ (19537/5000000000000)))
      (mul_le_mul_of_nonneg_left (lower31 P key) (by norm_num : (0 : ℝ) ≤ (1787/312500000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower33 P key) (by norm_num : (0 : ℝ) ≤ (4793/2500000000000)))
      (mul_le_mul_of_nonneg_left (lower35 P key) (by norm_num : (0 : ℝ) ≤ (4793/2500000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper37 P key) (by norm_num : (0 : ℝ) ≤ (2707/2500000000000)))
      (mul_le_mul_of_nonneg_left (upper39 P key) (by norm_num : (0 : ℝ) ≤ (2707/2500000000000)))))))))
  have th := t5 P
  linarith only [prices,th]

include key mark in
private theorem cap11 : theta P marks 5≤(32963/100000) := by
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q0 P key mark) (by norm_num : (0 : ℝ) ≤ (712589/2500000)))
      (mul_le_mul_of_nonneg_left (q19 P key mark) (by norm_num : (0 : ℝ) ≤ (63411/625000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q37 P) (by norm_num : (0 : ℝ) ≤ (5971899/10000000)))
      (mul_le_mul_of_nonneg_left (q53 P) (by norm_num : (0 : ℝ) ≤ (4572737/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q69 P) (by norm_num : (0 : ℝ) ≤ (8166227/10000000)))
      (mul_le_mul_of_nonneg_left (q167 P) (by norm_num : (0 : ℝ) ≤ (478453/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q183 P) (by norm_num : (0 : ℝ) ≤ (478453/5000000)))
      (mul_le_mul_of_nonneg_left (q197 P) (by norm_num : (0 : ℝ) ≤ (758187/2500000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q213 P) (by norm_num : (0 : ℝ) ≤ (758187/2500000)))
      (mul_le_mul_of_nonneg_left (q227 P) (by norm_num : (0 : ℝ) ≤ (2218359/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q259 P key mark) (by norm_num : (0 : ℝ) ≤ (4957323/10000000)))
      (mul_le_mul_of_nonneg_left (q345 P key mark) (by norm_num : (0 : ℝ) ≤ (1453807/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q430 P key) (by norm_num : (0 : ℝ) ≤ (1679/78125)))
      (mul_le_mul_of_nonneg_left (q432 P key) (by norm_num : (0 : ℝ) ≤ (1679/78125))))
      (add_le_add (mul_le_mul_of_nonneg_left (q446 P key) (by norm_num : (0 : ℝ) ≤ (1679/78125)))
      (mul_le_mul_of_nonneg_left (q455 P key) (by norm_num : (0 : ℝ) ≤ (1679/78125)))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q462 P key) (by norm_num : (0 : ℝ) ≤ (1679/78125)))
      (mul_le_mul_of_nonneg_left (q469 P key) (by norm_num : (0 : ℝ) ≤ (1679/78125))))
      (add_le_add (mul_le_mul_of_nonneg_left (q476 P key) (by norm_num : (0 : ℝ) ≤ (1679/78125)))
      (mul_le_mul_of_nonneg_left (q481 P key) (by norm_num : (0 : ℝ) ≤ (1679/78125)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q615 P) (by norm_num : (0 : ℝ) ≤ (147713/10000000)))
      (mul_le_mul_of_nonneg_left (q616 P) (by norm_num : (0 : ℝ) ≤ (20247/625000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q693 P) (by norm_num : (0 : ℝ) ≤ (1900237/10000000)))
      (mul_le_mul_of_nonneg_left (q732 P) (by norm_num : (0 : ℝ) ≤ (1913811/10000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q740 P) (by norm_num : (0 : ℝ) ≤ (235833/2500000)))
      (mul_le_mul_of_nonneg_left (q741 P) (by norm_num : (0 : ℝ) ≤ (235833/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q780 P) (by norm_num : (0 : ℝ) ≤ (1243977/5000000)))
      (mul_le_mul_of_nonneg_left (q788 P) (by norm_num : (0 : ℝ) ≤ (32813/250000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q836 P) (by norm_num : (0 : ℝ) ≤ (2505933/10000000)))
      (mul_le_mul_of_nonneg_left (q837 P) (by norm_num : (0 : ℝ) ≤ (647271/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q880 P) (by norm_num : (0 : ℝ) ≤ (438841/10000000)))
      (mul_le_mul_of_nonneg_left (q1146 P key mark) (by norm_num : (0 : ℝ) ≤ (86881/1250000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q1230 P key mark) (by norm_num : (0 : ℝ) ≤ (576917/10000000)))
      (mul_le_mul_of_nonneg_left (q1272 P key mark) (by norm_num : (0 : ℝ) ≤ (21589/625000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q1300 P) (by norm_num : (0 : ℝ) ≤ (7614523/10000000)))
      (mul_le_mul_of_nonneg_left (upper0 P) (by norm_num : (0 : ℝ) ≤ (23/700000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower1 P) (by norm_num : (0 : ℝ) ≤ (1/17500000)))
      (mul_le_mul_of_nonneg_left (lower2 P) (by norm_num : (0 : ℝ) ≤ (1/17500000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower3 P) (by norm_num : (0 : ℝ) ≤ (1/140000000)))
      (mul_le_mul_of_nonneg_left (upper4 P) (by norm_num : (0 : ℝ) ≤ (1/21875000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper5 P) (by norm_num : (0 : ℝ) ≤ (3/35000000)))
      (mul_le_mul_of_nonneg_left (upper6 P) (by norm_num : (0 : ℝ) ≤ (1/35000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper7 P) (by norm_num : (0 : ℝ) ≤ (1/35000000)))
      (mul_le_mul_of_nonneg_left (lower8 P) (by norm_num : (0 : ℝ) ≤ (1/35000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower9 P) (by norm_num : (0 : ℝ) ≤ (1/35000000)))
      (mul_le_mul_of_nonneg_left (upper10 P) (by norm_num : (0 : ℝ) ≤ (1/70000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper11 P) (by norm_num : (0 : ℝ) ≤ (1/70000000)))
      (mul_le_mul_of_nonneg_left (lower12 P) (by norm_num : (0 : ℝ) ≤ (3/70000000)))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower13 P) (by norm_num : (0 : ℝ) ≤ (3/70000000)))
      (mul_le_mul_of_nonneg_left (lower15 P) (by norm_num : (0 : ℝ) ≤ (1/12500000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower16 P) (by norm_num : (0 : ℝ) ≤ (3/500000000)))
      (mul_le_mul_of_nonneg_left (upper17 P) (by norm_num : (0 : ℝ) ≤ (33/1000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper18 P) (by norm_num : (0 : ℝ) ≤ (1/20000000)))
      (mul_le_mul_of_nonneg_left (lower19 P) (by norm_num : (0 : ℝ) ≤ (1/40000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper20 P) (by norm_num : (0 : ℝ) ≤ (1/100000000)))
      (mul_le_mul_of_nonneg_left (lower21 P) (by norm_num : (0 : ℝ) ≤ (1/62500000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower22 P) (by norm_num : (0 : ℝ) ≤ (1/100000000)))
      (mul_le_mul_of_nonneg_left (lower25 P key) (by norm_num : (0 : ℝ) ≤ (14498287/5000000000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper27 P key) (by norm_num : (0 : ℝ) ≤ (1393/312500000000)))
      (mul_le_mul_of_nonneg_left (lower31 P key) (by norm_num : (0 : ℝ) ≤ (4857/312500000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower33 P key) (by norm_num : (0 : ℝ) ≤ (1081/312500000000)))
      (mul_le_mul_of_nonneg_left (lower35 P key) (by norm_num : (0 : ℝ) ≤ (287/625000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower37 P key) (by norm_num : (0 : ℝ) ≤ (1081/312500000000)))
      (mul_le_mul_of_nonneg_left (lower39 P key) (by norm_num : (0 : ℝ) ≤ (287/625000000000)))))))))
  have th := t5 P
  linarith only [prices,th]

include key mark in
private theorem cap12 : (16261/50000)≤theta P marks 6 := by
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q0 P key mark) (by norm_num : (0 : ℝ) ≤ (547473/2500000)))
      (add_le_add (mul_le_mul_of_nonneg_left (q43 P) (by norm_num : (0 : ℝ) ≤ (77271/1000000)))
      (mul_le_mul_of_nonneg_left (q45 P) (by norm_num : (0 : ℝ) ≤ (67633/1250000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q99 P) (by norm_num : (0 : ℝ) ≤ (2228507/5000000)))
      (mul_le_mul_of_nonneg_left (q115 P) (by norm_num : (0 : ℝ) ≤ (2228507/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q131 P) (by norm_num : (0 : ℝ) ≤ (3028443/10000000)))
      (mul_le_mul_of_nonneg_left (q147 P) (by norm_num : (0 : ℝ) ≤ (1347/31250))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q149 P) (by norm_num : (0 : ℝ) ≤ (2597403/10000000)))
      (mul_le_mul_of_nonneg_left (q165 P) (by norm_num : (0 : ℝ) ≤ (530597/2500000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q181 P) (by norm_num : (0 : ℝ) ≤ (530597/2500000)))
      (mul_le_mul_of_nonneg_left (q197 P) (by norm_num : (0 : ℝ) ≤ (530597/2500000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q213 P) (by norm_num : (0 : ℝ) ≤ (530597/2500000)))
      (mul_le_mul_of_nonneg_left (q229 P) (by norm_num : (0 : ℝ) ≤ (656887/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q261 P key mark) (by norm_num : (0 : ℝ) ≤ (656887/5000000)))
      (mul_le_mul_of_nonneg_left (q427 P key) (by norm_num : (0 : ℝ) ≤ (18361/2000000)))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q428 P key) (by norm_num : (0 : ℝ) ≤ (201907/10000000)))
      (mul_le_mul_of_nonneg_left (q433 P key) (by norm_num : (0 : ℝ) ≤ (18357/625000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q446 P key) (by norm_num : (0 : ℝ) ≤ (18357/625000)))
      (mul_le_mul_of_nonneg_left (q455 P key) (by norm_num : (0 : ℝ) ≤ (18357/625000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q462 P key) (by norm_num : (0 : ℝ) ≤ (18357/625000)))
      (mul_le_mul_of_nonneg_left (q469 P key) (by norm_num : (0 : ℝ) ≤ (18357/625000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q476 P key) (by norm_num : (0 : ℝ) ≤ (18357/625000)))
      (mul_le_mul_of_nonneg_left (q481 P key) (by norm_num : (0 : ℝ) ≤ (18357/625000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q638 P) (by norm_num : (0 : ℝ) ≤ (16527/625000)))
      (mul_le_mul_of_nonneg_left (q646 P) (by norm_num : (0 : ℝ) ≤ (815111/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q660 P) (by norm_num : (0 : ℝ) ≤ (2596979/5000000)))
      (mul_le_mul_of_nonneg_left (q716 P) (by norm_num : (0 : ℝ) ≤ (2596979/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q772 P) (by norm_num : (0 : ℝ) ≤ (165957/400000)))
      (mul_le_mul_of_nonneg_left (q781 P) (by norm_num : (0 : ℝ) ≤ (130629/2500000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q828 P) (by norm_num : (0 : ℝ) ≤ (645891/5000000)))
      (mul_le_mul_of_nonneg_left (q837 P) (by norm_num : (0 : ℝ) ≤ (121943/625000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q886 P) (by norm_num : (0 : ℝ) ≤ (615087/5000000)))
      (mul_le_mul_of_nonneg_left (q894 P) (by norm_num : (0 : ℝ) ≤ (19741/2500000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q1152 P key mark) (by norm_num : (0 : ℝ) ≤ (59717/500000)))
      (mul_le_mul_of_nonneg_left (q1300 P) (by norm_num : (0 : ℝ) ≤ (1968343/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper0 P) (by norm_num : (0 : ℝ) ≤ (1/17500000)))
      (mul_le_mul_of_nonneg_left (upper1 P) (by norm_num : (0 : ℝ) ≤ (1/17500000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper2 P) (by norm_num : (0 : ℝ) ≤ (1/17500000)))
      (mul_le_mul_of_nonneg_left (upper3 P) (by norm_num : (0 : ℝ) ≤ (1/17500000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper4 P) (by norm_num : (0 : ℝ) ≤ (1/70000000)))
      (mul_le_mul_of_nonneg_left (upper5 P) (by norm_num : (0 : ℝ) ≤ (1/70000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower6 P) (by norm_num : (0 : ℝ) ≤ (1/35000000)))
      (mul_le_mul_of_nonneg_left (lower7 P) (by norm_num : (0 : ℝ) ≤ (1/35000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower8 P) (by norm_num : (0 : ℝ) ≤ (1/14000000)))
      (mul_le_mul_of_nonneg_left (lower9 P) (by norm_num : (0 : ℝ) ≤ (1/14000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower10 P) (by norm_num : (0 : ℝ) ≤ (1/70000000)))
      (mul_le_mul_of_nonneg_left (lower11 P) (by norm_num : (0 : ℝ) ≤ (1/70000000)))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower12 P) (by norm_num : (0 : ℝ) ≤ (1/17500000)))
      (mul_le_mul_of_nonneg_left (lower13 P) (by norm_num : (0 : ℝ) ≤ (1/17500000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper16 P) (by norm_num : (0 : ℝ) ≤ (1/100000000)))
      (mul_le_mul_of_nonneg_left (lower17 P) (by norm_num : (0 : ℝ) ≤ (1/50000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower18 P) (by norm_num : (0 : ℝ) ≤ (3/100000000)))
      (mul_le_mul_of_nonneg_left (lower19 P) (by norm_num : (0 : ℝ) ≤ (43/1000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower20 P) (by norm_num : (0 : ℝ) ≤ (21/1000000000)))
      (mul_le_mul_of_nonneg_left (lower21 P) (by norm_num : (0 : ℝ) ≤ (23/500000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower22 P) (by norm_num : (0 : ℝ) ≤ (3/250000000)))
      (mul_le_mul_of_nonneg_left (lower25 P key) (by norm_num : (0 : ℝ) ≤ (1112691/50000000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower27 P key) (by norm_num : (0 : ℝ) ≤ (3127/312500000000)))
      (mul_le_mul_of_nonneg_left (lower31 P key) (by norm_num : (0 : ℝ) ≤ (4157/312500000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower33 P key) (by norm_num : (0 : ℝ) ≤ (5481/312500000000)))
      (mul_le_mul_of_nonneg_left (lower35 P key) (by norm_num : (0 : ℝ) ≤ (5481/312500000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower37 P key) (by norm_num : (0 : ℝ) ≤ (12837/625000000000)))
      (mul_le_mul_of_nonneg_left (lower39 P key) (by norm_num : (0 : ℝ) ≤ (5481/312500000000)))))))))
  have th := t6 P
  linarith only [prices,th]

include key mark in
private theorem cap13 : theta P marks 6≤(39869/100000) := by
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q0 P key mark) (by norm_num : (0 : ℝ) ≤ (2773109/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (q17 P key mark) (by norm_num : (0 : ℝ) ≤ (152361/2000000)))
      (mul_le_mul_of_nonneg_left (q19 P key mark) (by norm_num : (0 : ℝ) ≤ (431669/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q37 P) (by norm_num : (0 : ℝ) ≤ (989921/2000000)))
      (mul_le_mul_of_nonneg_left (q53 P) (by norm_num : (0 : ℝ) ≤ (2110561/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q67 P) (by norm_num : (0 : ℝ) ≤ (2894517/10000000)))
      (mul_le_mul_of_nonneg_left (q83 P) (by norm_num : (0 : ℝ) ≤ (2363969/10000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q85 P) (by norm_num : (0 : ℝ) ≤ (350839/2500000)))
      (mul_le_mul_of_nonneg_left (q227 P) (by norm_num : (0 : ℝ) ≤ (1259189/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q259 P key mark) (by norm_num : (0 : ℝ) ≤ (939033/2500000)))
      (mul_le_mul_of_nonneg_left (q345 P key mark) (by norm_num : (0 : ℝ) ≤ (109101/1250000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q430 P key) (by norm_num : (0 : ℝ) ≤ (171473/5000000)))
      (mul_le_mul_of_nonneg_left (q432 P key) (by norm_num : (0 : ℝ) ≤ (171473/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q448 P key) (by norm_num : (0 : ℝ) ≤ (171473/5000000)))
      (mul_le_mul_of_nonneg_left (q453 P key) (by norm_num : (0 : ℝ) ≤ (171473/5000000)))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q461 P key) (by norm_num : (0 : ℝ) ≤ (242867/10000000)))
      (mul_le_mul_of_nonneg_left (q462 P key) (by norm_num : (0 : ℝ) ≤ (50039/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q469 P key) (by norm_num : (0 : ℝ) ≤ (171473/5000000)))
      (mul_le_mul_of_nonneg_left (q476 P key) (by norm_num : (0 : ℝ) ≤ (171473/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q481 P key) (by norm_num : (0 : ℝ) ≤ (171473/5000000)))
      (mul_le_mul_of_nonneg_left (q604 P) (by norm_num : (0 : ℝ) ≤ (189519/312500))))
      (add_le_add (mul_le_mul_of_nonneg_left (q702 P) (by norm_num : (0 : ℝ) ≤ (157563/1250000)))
      (mul_le_mul_of_nonneg_left (q741 P) (by norm_num : (0 : ℝ) ≤ (157563/625000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q749 P) (by norm_num : (0 : ℝ) ≤ (168067/10000000)))
      (mul_le_mul_of_nonneg_left (q780 P) (by norm_num : (0 : ℝ) ≤ (157563/1250000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q788 P) (by norm_num : (0 : ℝ) ≤ (455091/5000000)))
      (mul_le_mul_of_nonneg_left (q789 P) (by norm_num : (0 : ℝ) ≤ (1946961/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q836 P) (by norm_num : (0 : ℝ) ≤ (5027829/10000000)))
      (mul_le_mul_of_nonneg_left (q837 P) (by norm_num : (0 : ℝ) ≤ (51839/1000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q880 P) (by norm_num : (0 : ℝ) ≤ (17507/250000)))
      (mul_le_mul_of_nonneg_left (q1146 P key mark) (by norm_num : (0 : ℝ) ≤ (1495973/10000000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q1230 P key mark) (by norm_num : (0 : ℝ) ≤ (67811/625000)))
      (mul_le_mul_of_nonneg_left (q1300 P) (by norm_num : (0 : ℝ) ≤ (697479/1000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower0 P) (by norm_num : (0 : ℝ) ≤ (41/350000000)))
      (mul_le_mul_of_nonneg_left (lower1 P) (by norm_num : (0 : ℝ) ≤ (11/70000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower2 P) (by norm_num : (0 : ℝ) ≤ (1/17500000)))
      (mul_le_mul_of_nonneg_left (lower3 P) (by norm_num : (0 : ℝ) ≤ (33/700000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower4 P) (by norm_num : (0 : ℝ) ≤ (1/70000000)))
      (mul_le_mul_of_nonneg_left (lower5 P) (by norm_num : (0 : ℝ) ≤ (1/70000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper6 P) (by norm_num : (0 : ℝ) ≤ (1/35000000)))
      (mul_le_mul_of_nonneg_left (upper7 P) (by norm_num : (0 : ℝ) ≤ (1/35000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper8 P) (by norm_num : (0 : ℝ) ≤ (1/14000000)))
      (mul_le_mul_of_nonneg_left (upper9 P) (by norm_num : (0 : ℝ) ≤ (1/14000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper10 P) (by norm_num : (0 : ℝ) ≤ (1/70000000)))
      (mul_le_mul_of_nonneg_left (upper11 P) (by norm_num : (0 : ℝ) ≤ (1/70000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower12 P) (by norm_num : (0 : ℝ) ≤ (3/70000000)))
      (mul_le_mul_of_nonneg_left (lower13 P) (by norm_num : (0 : ℝ) ≤ (3/70000000)))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower15 P) (by norm_num : (0 : ℝ) ≤ (3/100000000)))
      (mul_le_mul_of_nonneg_left (lower16 P) (by norm_num : (0 : ℝ) ≤ (9/250000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower17 P) (by norm_num : (0 : ℝ) ≤ (9/250000000)))
      (mul_le_mul_of_nonneg_left (upper18 P) (by norm_num : (0 : ℝ) ≤ (1/50000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper19 P) (by norm_num : (0 : ℝ) ≤ (1/20000000)))
      (mul_le_mul_of_nonneg_left (lower20 P) (by norm_num : (0 : ℝ) ≤ (1/40000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower21 P) (by norm_num : (0 : ℝ) ≤ (1/20000000)))
      (mul_le_mul_of_nonneg_left (lower22 P) (by norm_num : (0 : ℝ) ≤ (3/50000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower25 P key) (by norm_num : (0 : ℝ) ≤ (98698767/5000000000000000)))
      (mul_le_mul_of_nonneg_left (lower27 P key) (by norm_num : (0 : ℝ) ≤ (689/78125000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower31 P key) (by norm_num : (0 : ℝ) ≤ (12517/1250000000000)))
      (mul_le_mul_of_nonneg_left (lower33 P key) (by norm_num : (0 : ℝ) ≤ (689/78125000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper35 P key) (by norm_num : (0 : ℝ) ≤ (177389/5000000000000)))
      (mul_le_mul_of_nonneg_left (lower36 P) (by norm_num : (0 : ℝ) ≤ (1/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower37 P key) (by norm_num : (0 : ℝ) ≤ (12517/1250000000000)))
      (mul_le_mul_of_nonneg_left (lower39 P key) (by norm_num : (0 : ℝ) ≤ (8767/1250000000000)))))))))
  have th := t6 P
  linarith only [prices,th]

include key mark in
private theorem cap14 : (4931/12500)≤theta P marks 7 := by
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q0 P key mark) (by norm_num : (0 : ℝ) ≤ (2470271/10000000)))
      (mul_le_mul_of_nonneg_left (q41 P) (by norm_num : (0 : ℝ) ≤ (1597243/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q43 P) (by norm_num : (0 : ℝ) ≤ (143629/5000000)))
      (mul_le_mul_of_nonneg_left (q117 P) (by norm_num : (0 : ℝ) ≤ 1))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q131 P) (by norm_num : (0 : ℝ) ≤ (2161931/5000000)))
      (mul_le_mul_of_nonneg_left (q147 P) (by norm_num : (0 : ℝ) ≤ (1065031/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q149 P) (by norm_num : (0 : ℝ) ≤ (325883/1000000)))
      (mul_le_mul_of_nonneg_left (q165 P) (by norm_num : (0 : ℝ) ≤ (582497/2000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q181 P) (by norm_num : (0 : ℝ) ≤ (582497/2000000)))
      (mul_le_mul_of_nonneg_left (q197 P) (by norm_num : (0 : ℝ) ≤ (582497/2000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q213 P) (by norm_num : (0 : ℝ) ≤ (582497/2000000)))
      (mul_le_mul_of_nonneg_left (q227 P) (by norm_num : (0 : ℝ) ≤ (1884501/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q259 P key mark) (by norm_num : (0 : ℝ) ≤ (254717/2000000)))
      (mul_le_mul_of_nonneg_left (q261 P key mark) (by norm_num : (0 : ℝ) ≤ (152729/2500000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q428 P key) (by norm_num : (0 : ℝ) ≤ (5241/10000000)))
      (mul_le_mul_of_nonneg_left (q429 P key) (by norm_num : (0 : ℝ) ≤ (27683/1000000)))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q433 P key) (by norm_num : (0 : ℝ) ≤ (282071/10000000)))
      (mul_le_mul_of_nonneg_left (q447 P key) (by norm_num : (0 : ℝ) ≤ (28741/1250000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q448 P key) (by norm_num : (0 : ℝ) ≤ (3259/625000)))
      (mul_le_mul_of_nonneg_left (q453 P key) (by norm_num : (0 : ℝ) ≤ (282071/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q462 P key) (by norm_num : (0 : ℝ) ≤ (282071/10000000)))
      (mul_le_mul_of_nonneg_left (q469 P key) (by norm_num : (0 : ℝ) ≤ (282071/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q476 P key) (by norm_num : (0 : ℝ) ≤ (282071/10000000)))
      (mul_le_mul_of_nonneg_left (q481 P key) (by norm_num : (0 : ℝ) ≤ (282071/10000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q629 P) (by norm_num : (0 : ℝ) ≤ (1566797/10000000)))
      (mul_le_mul_of_nonneg_left (q637 P) (by norm_num : (0 : ℝ) ≤ (150579/2500000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q671 P) (by norm_num : (0 : ℝ) ≤ (370271/5000000)))
      (mul_le_mul_of_nonneg_left (q716 P) (by norm_num : (0 : ℝ) ≤ (1247027/2500000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q772 P) (by norm_num : (0 : ℝ) ≤ (4953719/10000000)))
      (mul_le_mul_of_nonneg_left (q781 P) (by norm_num : (0 : ℝ) ≤ (3439/2000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q828 P) (by norm_num : (0 : ℝ) ≤ (32759/156250)))
      (mul_le_mul_of_nonneg_left (q837 P) (by norm_num : (0 : ℝ) ≤ (722883/5000000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q886 P) (by norm_num : (0 : ℝ) ≤ (1257253/10000000)))
      (mul_le_mul_of_nonneg_left (q1152 P key mark) (by norm_num : (0 : ℝ) ≤ (1713183/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q1300 P) (by norm_num : (0 : ℝ) ≤ (314141/625000)))
      (mul_le_mul_of_nonneg_left (upper0 P) (by norm_num : (0 : ℝ) ≤ (1/17500000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper1 P) (by norm_num : (0 : ℝ) ≤ (1/17500000)))
      (mul_le_mul_of_nonneg_left (upper2 P) (by norm_num : (0 : ℝ) ≤ (1/17500000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper3 P) (by norm_num : (0 : ℝ) ≤ (19/700000000)))
      (mul_le_mul_of_nonneg_left (upper4 P) (by norm_num : (0 : ℝ) ≤ (1/70000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper5 P) (by norm_num : (0 : ℝ) ≤ (1/70000000)))
      (mul_le_mul_of_nonneg_left (lower6 P) (by norm_num : (0 : ℝ) ≤ (1/35000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower7 P) (by norm_num : (0 : ℝ) ≤ (1/35000000)))
      (mul_le_mul_of_nonneg_left (upper8 P) (by norm_num : (0 : ℝ) ≤ (1/35000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper9 P) (by norm_num : (0 : ℝ) ≤ (9/70000000)))
      (mul_le_mul_of_nonneg_left (lower10 P) (by norm_num : (0 : ℝ) ≤ (1/70000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower11 P) (by norm_num : (0 : ℝ) ≤ (1/70000000)))
      (mul_le_mul_of_nonneg_left (upper12 P) (by norm_num : (0 : ℝ) ≤ (3/70000000)))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper13 P) (by norm_num : (0 : ℝ) ≤ (3/70000000)))
      (mul_le_mul_of_nonneg_left (upper14 P) (by norm_num : (0 : ℝ) ≤ (1/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper15 P) (by norm_num : (0 : ℝ) ≤ (7/100000000)))
      (mul_le_mul_of_nonneg_left (upper16 P) (by norm_num : (0 : ℝ) ≤ (9/200000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper19 P) (by norm_num : (0 : ℝ) ≤ (1/25000000)))
      (mul_le_mul_of_nonneg_left (upper20 P) (by norm_num : (0 : ℝ) ≤ (1/200000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper21 P) (by norm_num : (0 : ℝ) ≤ (3/100000000)))
      (mul_le_mul_of_nonneg_left (upper22 P) (by norm_num : (0 : ℝ) ≤ (19/500000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper25 P key) (by norm_num : (0 : ℝ) ≤ (7259383/500000000000000)))
      (mul_le_mul_of_nonneg_left (upper27 P key) (by norm_num : (0 : ℝ) ≤ (24869/5000000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower31 P key) (by norm_num : (0 : ℝ) ≤ (5179/125000000000)))
      (mul_le_mul_of_nonneg_left (upper32 P) (by norm_num : (0 : ℝ) ≤ (1/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper33 P key) (by norm_num : (0 : ℝ) ≤ (117/9765625000)))
      (mul_le_mul_of_nonneg_left (upper35 P key) (by norm_num : (0 : ℝ) ≤ (15341/2500000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper37 P key) (by norm_num : (0 : ℝ) ≤ (22841/2500000000000)))
      (mul_le_mul_of_nonneg_left (upper39 P key) (by norm_num : (0 : ℝ) ≤ (15341/2500000000000)))))))))
  have th := t7 P
  linarith only [prices,th]

include key mark in
private theorem cap15 : theta P marks 7≤(23177/50000) := by
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q0 P key mark) (by norm_num : (0 : ℝ) ≤ (249421/1000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (q19 P key mark) (by norm_num : (0 : ℝ) ≤ (1007831/10000000)))
      (mul_le_mul_of_nonneg_left (q37 P) (by norm_num : (0 : ℝ) ≤ (4925963/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q53 P) (by norm_num : (0 : ℝ) ≤ (3186797/10000000)))
      (mul_le_mul_of_nonneg_left (q67 P) (by norm_num : (0 : ℝ) ≤ (867747/2500000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q69 P) (by norm_num : (0 : ℝ) ≤ (93687/1250000)))
      (mul_le_mul_of_nonneg_left (q83 P) (by norm_num : (0 : ℝ) ≤ (2642651/5000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q101 P) (by norm_num : (0 : ℝ) ≤ (2109309/2500000)))
      (mul_le_mul_of_nonneg_left (q103 P) (by norm_num : (0 : ℝ) ≤ (390691/2500000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q199 P) (by norm_num : (0 : ℝ) ≤ (249897/2500000)))
      (mul_le_mul_of_nonneg_left (q213 P) (by norm_num : (0 : ℝ) ≤ (113717/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q215 P) (by norm_num : (0 : ℝ) ≤ (88587/1000000)))
      (mul_le_mul_of_nonneg_left (q227 P) (by norm_num : (0 : ℝ) ≤ (1796153/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q259 P key mark) (by norm_num : (0 : ℝ) ≤ (3918133/10000000)))
      (mul_le_mul_of_nonneg_left (q345 P key mark) (by norm_num : (0 : ℝ) ≤ (532409/5000000)))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q430 P key) (by norm_num : (0 : ℝ) ≤ (42017/2000000)))
      (mul_le_mul_of_nonneg_left (q432 P key) (by norm_num : (0 : ℝ) ≤ (42017/2000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q448 P key) (by norm_num : (0 : ℝ) ≤ (42017/2000000)))
      (mul_le_mul_of_nonneg_left (q453 P key) (by norm_num : (0 : ℝ) ≤ (42017/2000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q462 P key) (by norm_num : (0 : ℝ) ≤ (42017/2000000)))
      (mul_le_mul_of_nonneg_left (q469 P key) (by norm_num : (0 : ℝ) ≤ (42017/2000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q476 P key) (by norm_num : (0 : ℝ) ≤ (42017/2000000)))
      (mul_le_mul_of_nonneg_left (q481 P key) (by norm_num : (0 : ℝ) ≤ (42017/2000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q604 P) (by norm_num : (0 : ℝ) ≤ (371511/1000000)))
      (mul_le_mul_of_nonneg_left (q672 P) (by norm_num : (0 : ℝ) ≤ (53623/1250000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q741 P) (by norm_num : (0 : ℝ) ≤ (292123/5000000)))
      (mul_le_mul_of_nonneg_left (q749 P) (by norm_num : (0 : ℝ) ≤ (1273309/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q788 P) (by norm_num : (0 : ℝ) ≤ (2857143/10000000)))
      (mul_le_mul_of_nonneg_left (q789 P) (by norm_num : (0 : ℝ) ≤ (12421/400000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q797 P) (by norm_num : (0 : ℝ) ≤ (118459/10000000)))
      (mul_le_mul_of_nonneg_left (q836 P) (by norm_num : (0 : ℝ) ≤ (371511/1000000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q888 P) (by norm_num : (0 : ℝ) ≤ (53623/1250000)))
      (mul_le_mul_of_nonneg_left (q1146 P key mark) (by norm_num : (0 : ℝ) ≤ (13297/200000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q1230 P key mark) (by norm_num : (0 : ℝ) ≤ (91621/1000000)))
      (mul_le_mul_of_nonneg_left (q1300 P) (by norm_num : (0 : ℝ) ≤ (6143269/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower0 P) (by norm_num : (0 : ℝ) ≤ (11/70000000)))
      (mul_le_mul_of_nonneg_left (lower1 P) (by norm_num : (0 : ℝ) ≤ (11/70000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower2 P) (by norm_num : (0 : ℝ) ≤ (1/17500000)))
      (mul_le_mul_of_nonneg_left (lower3 P) (by norm_num : (0 : ℝ) ≤ (1/17500000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower4 P) (by norm_num : (0 : ℝ) ≤ (1/70000000)))
      (mul_le_mul_of_nonneg_left (lower5 P) (by norm_num : (0 : ℝ) ≤ (1/70000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower6 P) (by norm_num : (0 : ℝ) ≤ (1/14000000)))
      (mul_le_mul_of_nonneg_left (lower7 P) (by norm_num : (0 : ℝ) ≤ (1/14000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower8 P) (by norm_num : (0 : ℝ) ≤ (1/35000000)))
      (mul_le_mul_of_nonneg_left (lower9 P) (by norm_num : (0 : ℝ) ≤ (1/35000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower10 P) (by norm_num : (0 : ℝ) ≤ (3/35000000)))
      (mul_le_mul_of_nonneg_left (lower11 P) (by norm_num : (0 : ℝ) ≤ (3/35000000)))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower12 P) (by norm_num : (0 : ℝ) ≤ (3/70000000)))
      (mul_le_mul_of_nonneg_left (upper13 P) (by norm_num : (0 : ℝ) ≤ (1/17500000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower14 P) (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (mul_le_mul_of_nonneg_left (lower15 P) (by norm_num : (0 : ℝ) ≤ (1/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper16 P) (by norm_num : (0 : ℝ) ≤ (1/25000000)))
      (mul_le_mul_of_nonneg_left (upper17 P) (by norm_num : (0 : ℝ) ≤ (17/500000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper18 P) (by norm_num : (0 : ℝ) ≤ (7/500000000)))
      (mul_le_mul_of_nonneg_left (upper19 P) (by norm_num : (0 : ℝ) ≤ (1/20000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper21 P) (by norm_num : (0 : ℝ) ≤ (29/500000000)))
      (mul_le_mul_of_nonneg_left (lower25 P key) (by norm_num : (0 : ℝ) ≤ (2324881/62500000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower27 P key) (by norm_num : (0 : ℝ) ≤ (131/31250000000)))
      (mul_le_mul_of_nonneg_left (lower31 P key) (by norm_num : (0 : ℝ) ≤ (7693/500000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower33 P key) (by norm_num : (0 : ℝ) ≤ (131/31250000000)))
      (mul_le_mul_of_nonneg_left (lower35 P key) (by norm_num : (0 : ℝ) ≤ (7693/500000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower37 P key) (by norm_num : (0 : ℝ) ≤ (6193/500000000000)))
      (mul_le_mul_of_nonneg_left (lower39 P key) (by norm_num : (0 : ℝ) ≤ (7693/500000000000)))))))))
  have th := t7 P
  linarith only [prices,th]

include key mark in
private theorem cap16 : (46023/100000)≤theta P marks 8 := by
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q0 P key mark) (by norm_num : (0 : ℝ) ≤ (5081/20000)))
      (add_le_add (mul_le_mul_of_nonneg_left (q39 P) (by norm_num : (0 : ℝ) ≤ (665927/10000000)))
      (mul_le_mul_of_nonneg_left (q41 P) (by norm_num : (0 : ℝ) ≤ (721793/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q131 P) (by norm_num : (0 : ℝ) ≤ (321063/2500000)))
      (mul_le_mul_of_nonneg_left (q133 P) (by norm_num : (0 : ℝ) ≤ (1443021/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q147 P) (by norm_num : (0 : ℝ) ≤ (2085147/5000000)))
      (mul_le_mul_of_nonneg_left (q165 P) (by norm_num : (0 : ℝ) ≤ (1370861/5000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q181 P) (by norm_num : (0 : ℝ) ≤ (1370861/5000000)))
      (mul_le_mul_of_nonneg_left (q197 P) (by norm_num : (0 : ℝ) ≤ (1370861/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q213 P) (by norm_num : (0 : ℝ) ≤ (1370861/5000000)))
      (mul_le_mul_of_nonneg_left (q227 P) (by norm_num : (0 : ℝ) ≤ (2109513/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q259 P key mark) (by norm_num : (0 : ℝ) ≤ (2109513/10000000)))
      (mul_le_mul_of_nonneg_left (q428 P key) (by norm_num : (0 : ℝ) ≤ (3097/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q429 P key) (by norm_num : (0 : ℝ) ≤ (61597/2000000)))
      (mul_le_mul_of_nonneg_left (q433 P key) (by norm_num : (0 : ℝ) ≤ (314179/10000000)))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q447 P key) (by norm_num : (0 : ℝ) ≤ (27541/2000000)))
      (mul_le_mul_of_nonneg_left (q448 P key) (by norm_num : (0 : ℝ) ≤ (88237/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q453 P key) (by norm_num : (0 : ℝ) ≤ (314179/10000000)))
      (mul_le_mul_of_nonneg_left (q462 P key) (by norm_num : (0 : ℝ) ≤ (314179/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q469 P key) (by norm_num : (0 : ℝ) ≤ (314179/10000000)))
      (mul_le_mul_of_nonneg_left (q476 P key) (by norm_num : (0 : ℝ) ≤ (314179/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q481 P key) (by norm_num : (0 : ℝ) ≤ (314179/10000000)))
      (mul_le_mul_of_nonneg_left (q621 P) (by norm_num : (0 : ℝ) ≤ (10711/625000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q629 P) (by norm_num : (0 : ℝ) ≤ (37687/156250)))
      (mul_le_mul_of_nonneg_left (q702 P) (by norm_num : (0 : ℝ) ≤ (1154773/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q716 P) (by norm_num : (0 : ℝ) ≤ (1388977/2500000)))
      (mul_le_mul_of_nonneg_left (q772 P) (by norm_num : (0 : ℝ) ≤ (1388977/2500000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q828 P) (by norm_num : (0 : ℝ) ≤ (539753/2000000)))
      (mul_le_mul_of_nonneg_left (q837 P) (by norm_num : (0 : ℝ) ≤ (1428571/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q886 P) (by norm_num : (0 : ℝ) ≤ (774197/10000000)))
      (mul_le_mul_of_nonneg_left (q887 P) (by norm_num : (0 : ℝ) ≤ (13977/312500))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q1147 P key mark) (by norm_num : (0 : ℝ) ≤ (1687/400000)))
      (add_le_add (mul_le_mul_of_nonneg_left (q1152 P key mark) (by norm_num : (0 : ℝ) ≤ (465057/2500000)))
      (mul_le_mul_of_nonneg_left (q1300 P) (by norm_num : (0 : ℝ) ≤ (5440487/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower0 P) (by norm_num : (0 : ℝ) ≤ (3/70000000)))
      (mul_le_mul_of_nonneg_left (lower1 P) (by norm_num : (0 : ℝ) ≤ (3/70000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower2 P) (by norm_num : (0 : ℝ) ≤ (3/70000000)))
      (mul_le_mul_of_nonneg_left (lower3 P) (by norm_num : (0 : ℝ) ≤ (51/700000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper4 P) (by norm_num : (0 : ℝ) ≤ (1/70000000)))
      (mul_le_mul_of_nonneg_left (upper5 P) (by norm_num : (0 : ℝ) ≤ (1/70000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower6 P) (by norm_num : (0 : ℝ) ≤ (1/35000000)))
      (mul_le_mul_of_nonneg_left (lower7 P) (by norm_num : (0 : ℝ) ≤ (1/35000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower8 P) (by norm_num : (0 : ℝ) ≤ (1/14000000)))
      (mul_le_mul_of_nonneg_left (lower9 P) (by norm_num : (0 : ℝ) ≤ (1/14000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower10 P) (by norm_num : (0 : ℝ) ≤ (1/70000000)))
      (mul_le_mul_of_nonneg_left (lower11 P) (by norm_num : (0 : ℝ) ≤ (1/70000000)))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper12 P) (by norm_num : (0 : ℝ) ≤ (3/70000000)))
      (mul_le_mul_of_nonneg_left (upper13 P) (by norm_num : (0 : ℝ) ≤ (3/70000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower15 P) (by norm_num : (0 : ℝ) ≤ (3/100000000)))
      (mul_le_mul_of_nonneg_left (lower16 P) (by norm_num : (0 : ℝ) ≤ (23/400000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower18 P) (by norm_num : (0 : ℝ) ≤ (3/50000000)))
      (mul_le_mul_of_nonneg_left (lower19 P) (by norm_num : (0 : ℝ) ≤ (21/500000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower20 P) (by norm_num : (0 : ℝ) ≤ (3/125000000)))
      (mul_le_mul_of_nonneg_left (upper21 P) (by norm_num : (0 : ℝ) ≤ (1/1000000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower22 P) (by norm_num : (0 : ℝ) ≤ (9/200000000)))
      (mul_le_mul_of_nonneg_left (upper25 P key) (by norm_num : (0 : ℝ) ≤ (49651031/1000000000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper27 P key) (by norm_num : (0 : ℝ) ≤ (83881/5000000000000)))
      (mul_le_mul_of_nonneg_left (upper31 P key) (by norm_num : (0 : ℝ) ≤ (105703/5000000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper33 P key) (by norm_num : (0 : ℝ) ≤ (5631/312500000000)))
      (mul_le_mul_of_nonneg_left (upper35 P key) (by norm_num : (0 : ℝ) ≤ (63409/2500000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper37 P key) (by norm_num : (0 : ℝ) ≤ (63409/2500000000000)))
      (mul_le_mul_of_nonneg_left (upper39 P key) (by norm_num : (0 : ℝ) ≤ (55909/2500000000000)))))))))
  have th := t8 P
  linarith only [prices,th]

include key mark in
private theorem cap17 : theta P marks 8≤(53173/100000) := by
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q0 P key mark) (by norm_num : (0 : ℝ) ≤ (97041/400000)))
      (mul_le_mul_of_nonneg_left (q19 P key mark) (by norm_num : (0 : ℝ) ≤ (1207801/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q37 P) (by norm_num : (0 : ℝ) ≤ (1018447/2500000)))
      (mul_le_mul_of_nonneg_left (q53 P) (by norm_num : (0 : ℝ) ≤ (574929/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q69 P) (by norm_num : (0 : ℝ) ≤ (95727/500000)))
      (mul_le_mul_of_nonneg_left (q85 P) (by norm_num : (0 : ℝ) ≤ (999829/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q99 P) (by norm_num : (0 : ℝ) ≤ (360383/2000000)))
      (mul_le_mul_of_nonneg_left (q101 P) (by norm_num : (0 : ℝ) ≤ (813157/5000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q115 P) (by norm_num : (0 : ℝ) ≤ (3428229/10000000)))
      (mul_le_mul_of_nonneg_left (q227 P) (by norm_num : (0 : ℝ) ≤ (1801247/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q259 P key mark) (by norm_num : (0 : ℝ) ≤ (2865987/10000000)))
      (mul_le_mul_of_nonneg_left (q345 P key mark) (by norm_num : (0 : ℝ) ≤ (42559/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q430 P key) (by norm_num : (0 : ℝ) ≤ (883/25000)))
      (mul_le_mul_of_nonneg_left (q432 P key) (by norm_num : (0 : ℝ) ≤ (883/25000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q448 P key) (by norm_num : (0 : ℝ) ≤ (883/25000)))
      (mul_le_mul_of_nonneg_left (q455 P key) (by norm_num : (0 : ℝ) ≤ (883/25000)))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q460 P key) (by norm_num : (0 : ℝ) ≤ (883/25000)))
      (mul_le_mul_of_nonneg_left (q468 P key) (by norm_num : (0 : ℝ) ≤ (883/25000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q476 P key) (by norm_num : (0 : ℝ) ≤ (883/25000)))
      (mul_le_mul_of_nonneg_left (q481 P key) (by norm_num : (0 : ℝ) ≤ (883/25000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q604 P) (by norm_num : (0 : ℝ) ≤ (3122969/5000000)))
      (mul_le_mul_of_nonneg_left (q660 P) (by norm_num : (0 : ℝ) ≤ (3122969/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q758 P) (by norm_num : (0 : ℝ) ≤ (614103/10000000)))
      (mul_le_mul_of_nonneg_left (q759 P) (by norm_num : (0 : ℝ) ≤ (122159/2500000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q789 P) (by norm_num : (0 : ℝ) ≤ (421141/10000000)))
      (mul_le_mul_of_nonneg_left (q797 P) (by norm_num : (0 : ℝ) ≤ (492853/2500000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q798 P) (by norm_num : (0 : ℝ) ≤ (69379/5000000)))
      (mul_le_mul_of_nonneg_left (q836 P) (by norm_num : (0 : ℝ) ≤ (66953/400000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q837 P) (by norm_num : (0 : ℝ) ≤ (12543/250000)))
      (mul_le_mul_of_nonneg_left (q845 P) (by norm_num : (0 : ℝ) ≤ (1784337/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q888 P) (by norm_num : (0 : ℝ) ≤ (360609/5000000)))
      (mul_le_mul_of_nonneg_left (q1146 P key mark) (by norm_num : (0 : ℝ) ≤ (780059/5000000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q1230 P key mark) (by norm_num : (0 : ℝ) ≤ (1098001/10000000)))
      (mul_le_mul_of_nonneg_left (q1300 P) (by norm_num : (0 : ℝ) ≤ (5388453/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower0 P) (by norm_num : (0 : ℝ) ≤ (47/700000000)))
      (mul_le_mul_of_nonneg_left (lower1 P) (by norm_num : (0 : ℝ) ≤ (1/17500000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower2 P) (by norm_num : (0 : ℝ) ≤ (1/17500000)))
      (mul_le_mul_of_nonneg_left (lower3 P) (by norm_num : (0 : ℝ) ≤ (103/700000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower4 P) (by norm_num : (0 : ℝ) ≤ (1/70000000)))
      (mul_le_mul_of_nonneg_left (lower5 P) (by norm_num : (0 : ℝ) ≤ (1/70000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper6 P) (by norm_num : (0 : ℝ) ≤ (1/35000000)))
      (mul_le_mul_of_nonneg_left (upper7 P) (by norm_num : (0 : ℝ) ≤ (1/35000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower8 P) (by norm_num : (0 : ℝ) ≤ (1/35000000)))
      (mul_le_mul_of_nonneg_left (lower9 P) (by norm_num : (0 : ℝ) ≤ (1/35000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower10 P) (by norm_num : (0 : ℝ) ≤ (3/35000000)))
      (mul_le_mul_of_nonneg_left (lower11 P) (by norm_num : (0 : ℝ) ≤ (3/35000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower12 P) (by norm_num : (0 : ℝ) ≤ (3/70000000)))
      (mul_le_mul_of_nonneg_left (lower13 P) (by norm_num : (0 : ℝ) ≤ (3/70000000)))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper14 P) (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (mul_le_mul_of_nonneg_left (upper15 P) (by norm_num : (0 : ℝ) ≤ (1/50000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower16 P) (by norm_num : (0 : ℝ) ≤ (1/62500000)))
      (mul_le_mul_of_nonneg_left (lower17 P) (by norm_num : (0 : ℝ) ≤ (1/125000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper18 P) (by norm_num : (0 : ℝ) ≤ (1/62500000)))
      (mul_le_mul_of_nonneg_left (lower19 P) (by norm_num : (0 : ℝ) ≤ (1/12500000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower20 P) (by norm_num : (0 : ℝ) ≤ (3/40000000)))
      (mul_le_mul_of_nonneg_left (lower21 P) (by norm_num : (0 : ℝ) ≤ (1/40000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower22 P) (by norm_num : (0 : ℝ) ≤ (1/50000000)))
      (mul_le_mul_of_nonneg_left (lower25 P key) (by norm_num : (0 : ℝ) ≤ (77028877/5000000000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower27 P key) (by norm_num : (0 : ℝ) ≤ (79/6250000000)))
      (mul_le_mul_of_nonneg_left (lower31 P key) (by norm_num : (0 : ℝ) ≤ (139/12500000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower33 P key) (by norm_num : (0 : ℝ) ≤ (139/12500000000)))
      (mul_le_mul_of_nonneg_left (lower35 P key) (by norm_num : (0 : ℝ) ≤ (33/12500000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower37 P key) (by norm_num : (0 : ℝ) ≤ (19/6250000000)))
      (mul_le_mul_of_nonneg_left (lower39 P key) (by norm_num : (0 : ℝ) ≤ (203/25000000000)))))))))
  have th := t8 P
  linarith only [prices,th]

include key mark in
private theorem cap18 : (52873/100000)≤theta P marks 9 := by
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q0 P key mark) (by norm_num : (0 : ℝ) ≤ (520321/2000000)))
      (mul_le_mul_of_nonneg_left (q39 P) (by norm_num : (0 : ℝ) ≤ (2950271/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q55 P) (by norm_num : (0 : ℝ) ≤ (186257/10000000)))
      (mul_le_mul_of_nonneg_left (q149 P) (by norm_num : (0 : ℝ) ≤ (66381/80000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q151 P) (by norm_num : (0 : ℝ) ≤ (13619/80000)))
      (mul_le_mul_of_nonneg_left (q165 P) (by norm_num : (0 : ℝ) ≤ (158221/312500))))
      (add_le_add (mul_le_mul_of_nonneg_left (q179 P) (by norm_num : (0 : ℝ) ≤ (2522229/5000000)))
      (mul_le_mul_of_nonneg_left (q181 P) (by norm_num : (0 : ℝ) ≤ (3723/2000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q197 P) (by norm_num : (0 : ℝ) ≤ (748381/2000000)))
      (mul_le_mul_of_nonneg_left (q213 P) (by norm_num : (0 : ℝ) ≤ (748381/2000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q227 P) (by norm_num : (0 : ℝ) ≤ (1382007/5000000)))
      (mul_le_mul_of_nonneg_left (q259 P key mark) (by norm_num : (0 : ℝ) ≤ (2950271/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q430 P key) (by norm_num : (0 : ℝ) ≤ (116491/5000000)))
      (mul_le_mul_of_nonneg_left (q432 P key) (by norm_num : (0 : ℝ) ≤ (116491/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q448 P key) (by norm_num : (0 : ℝ) ≤ (116491/5000000)))
      (mul_le_mul_of_nonneg_left (q454 P key) (by norm_num : (0 : ℝ) ≤ (13993/10000000)))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q455 P key) (by norm_num : (0 : ℝ) ≤ (218989/10000000)))
      (mul_le_mul_of_nonneg_left (q460 P key) (by norm_num : (0 : ℝ) ≤ (116491/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q469 P key) (by norm_num : (0 : ℝ) ≤ (116491/5000000)))
      (mul_le_mul_of_nonneg_left (q476 P key) (by norm_num : (0 : ℝ) ≤ (116491/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q481 P key) (by norm_num : (0 : ℝ) ≤ (116491/5000000)))
      (mul_le_mul_of_nonneg_left (q620 P) (by norm_num : (0 : ℝ) ≤ (1408797/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q621 P) (by norm_num : (0 : ℝ) ≤ (651213/10000000)))
      (mul_le_mul_of_nonneg_left (q685 P) (by norm_num : (0 : ℝ) ≤ (114687/1250000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q693 P) (by norm_num : (0 : ℝ) ≤ (1122739/10000000)))
      (mul_le_mul_of_nonneg_left (q727 P) (by norm_num : (0 : ℝ) ≤ (38229/625000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q772 P) (by norm_num : (0 : ℝ) ≤ (206001/500000)))
      (mul_le_mul_of_nonneg_left (q828 P) (by norm_num : (0 : ℝ) ≤ (976303/2500000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q837 P) (by norm_num : (0 : ℝ) ≤ (26851/2500000)))
      (mul_le_mul_of_nonneg_left (q887 P) (by norm_num : (0 : ℝ) ≤ (38229/625000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q1147 P key mark) (by norm_num : (0 : ℝ) ≤ (208021/10000000)))
      (mul_le_mul_of_nonneg_left (q1152 P key mark) (by norm_num : (0 : ℝ) ≤ (78323/2000000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q1153 P key mark) (by norm_num : (0 : ℝ) ≤ (1347471/10000000)))
      (mul_le_mul_of_nonneg_left (q1300 P) (by norm_num : (0 : ℝ) ≤ (126519/200000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper0 P) (by norm_num : (0 : ℝ) ≤ (1/17500000)))
      (mul_le_mul_of_nonneg_left (upper1 P) (by norm_num : (0 : ℝ) ≤ (1/17500000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper2 P) (by norm_num : (0 : ℝ) ≤ (1/17500000)))
      (mul_le_mul_of_nonneg_left (upper3 P) (by norm_num : (0 : ℝ) ≤ (1/140000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper4 P) (by norm_num : (0 : ℝ) ≤ (1/70000000)))
      (mul_le_mul_of_nonneg_left (upper5 P) (by norm_num : (0 : ℝ) ≤ (1/70000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper6 P) (by norm_num : (0 : ℝ) ≤ (1/14000000)))
      (mul_le_mul_of_nonneg_left (upper7 P) (by norm_num : (0 : ℝ) ≤ (1/14000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper8 P) (by norm_num : (0 : ℝ) ≤ (1/35000000)))
      (mul_le_mul_of_nonneg_left (upper9 P) (by norm_num : (0 : ℝ) ≤ (1/35000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper10 P) (by norm_num : (0 : ℝ) ≤ (3/35000000)))
      (mul_le_mul_of_nonneg_left (lower11 P) (by norm_num : (0 : ℝ) ≤ (1/70000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper12 P) (by norm_num : (0 : ℝ) ≤ (3/70000000)))
      (mul_le_mul_of_nonneg_left (upper13 P) (by norm_num : (0 : ℝ) ≤ (3/70000000)))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper14 P) (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (mul_le_mul_of_nonneg_left (upper15 P) (by norm_num : (0 : ℝ) ≤ (1/20000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower16 P) (by norm_num : (0 : ℝ) ≤ (1/50000000)))
      (mul_le_mul_of_nonneg_left (lower17 P) (by norm_num : (0 : ℝ) ≤ (1/40000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper18 P) (by norm_num : (0 : ℝ) ≤ (1/20000000)))
      (mul_le_mul_of_nonneg_left (lower19 P) (by norm_num : (0 : ℝ) ≤ (1/80000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower20 P) (by norm_num : (0 : ℝ) ≤ (7/1000000000)))
      (mul_le_mul_of_nonneg_left (lower21 P) (by norm_num : (0 : ℝ) ≤ (1/100000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower22 P) (by norm_num : (0 : ℝ) ≤ (1/50000000)))
      (mul_le_mul_of_nonneg_left (lower25 P key) (by norm_num : (0 : ℝ) ≤ (18876661/1000000000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower27 P key) (by norm_num : (0 : ℝ) ≤ (313/78125000000)))
      (mul_le_mul_of_nonneg_left (lower31 P key) (by norm_num : (0 : ℝ) ≤ (9839/1250000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower33 P key) (by norm_num : (0 : ℝ) ≤ (5627/1000000000000)))
      (mul_le_mul_of_nonneg_left (lower35 P key) (by norm_num : (0 : ℝ) ≤ (313/78125000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower37 P key) (by norm_num : (0 : ℝ) ≤ (9839/1250000000000)))
      (mul_le_mul_of_nonneg_left (lower39 P key) (by norm_num : (0 : ℝ) ≤ (9839/1250000000000)))))))))
  have th := t9 P
  linarith only [prices,th]

include key mark in
private theorem cap19 : theta P marks 9≤(59691/100000) := by
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q0 P key mark) (by norm_num : (0 : ℝ) ≤ (637151/2500000)))
      (mul_le_mul_of_nonneg_left (q19 P key mark) (by norm_num : (0 : ℝ) ≤ (927171/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q37 P) (by norm_num : (0 : ℝ) ≤ (860957/2500000)))
      (mul_le_mul_of_nonneg_left (q53 P) (by norm_num : (0 : ℝ) ≤ (747601/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q69 P) (by norm_num : (0 : ℝ) ≤ (3856731/10000000)))
      (mul_le_mul_of_nonneg_left (q85 P) (by norm_num : (0 : ℝ) ≤ (3856731/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q99 P) (by norm_num : (0 : ℝ) ≤ (169243/10000000)))
      (mul_le_mul_of_nonneg_left (q101 P) (by norm_num : (0 : ℝ) ≤ (5116059/10000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q115 P) (by norm_num : (0 : ℝ) ≤ (2642651/5000000)))
      (mul_le_mul_of_nonneg_left (q133 P) (by norm_num : (0 : ℝ) ≤ (3982119/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q135 P) (by norm_num : (0 : ℝ) ≤ (1017881/5000000)))
      (mul_le_mul_of_nonneg_left (q227 P) (by norm_num : (0 : ℝ) ≤ (1769057/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q259 P key mark) (by norm_num : (0 : ℝ) ≤ (1258329/5000000)))
      (mul_le_mul_of_nonneg_left (q430 P key) (by norm_num : (0 : ℝ) ≤ (42017/2000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q432 P key) (by norm_num : (0 : ℝ) ≤ (42017/2000000)))
      (mul_le_mul_of_nonneg_left (q448 P key) (by norm_num : (0 : ℝ) ≤ (42017/2000000)))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q455 P key) (by norm_num : (0 : ℝ) ≤ (42017/2000000)))
      (mul_le_mul_of_nonneg_left (q460 P key) (by norm_num : (0 : ℝ) ≤ (42017/2000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q469 P key) (by norm_num : (0 : ℝ) ≤ (42017/2000000)))
      (mul_le_mul_of_nonneg_left (q476 P key) (by norm_num : (0 : ℝ) ≤ (42017/2000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q481 P key) (by norm_num : (0 : ℝ) ≤ (42017/2000000)))
      (mul_le_mul_of_nonneg_left (q604 P) (by norm_num : (0 : ℝ) ≤ (371511/1000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q660 P) (by norm_num : (0 : ℝ) ≤ (371511/1000000)))
      (mul_le_mul_of_nonneg_left (q728 P) (by norm_num : (0 : ℝ) ≤ (53623/1250000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q797 P) (by norm_num : (0 : ℝ) ≤ (7429/156250)))
      (mul_le_mul_of_nonneg_left (q805 P) (by norm_num : (0 : ℝ) ≤ (1382099/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q844 P) (by norm_num : (0 : ℝ) ≤ (2857143/10000000)))
      (mul_le_mul_of_nonneg_left (q845 P) (by norm_num : (0 : ℝ) ≤ (46473/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q853 P) (by norm_num : (0 : ℝ) ≤ (168019/5000000)))
      (mul_le_mul_of_nonneg_left (q888 P) (by norm_num : (0 : ℝ) ≤ (53623/1250000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q1146 P key mark) (by norm_num : (0 : ℝ) ≤ (946033/10000000)))
      (mul_le_mul_of_nonneg_left (q1151 P key mark) (by norm_num : (0 : ℝ) ≤ (36421/400000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q1230 P key mark) (by norm_num : (0 : ℝ) ≤ (842883/10000000)))
      (mul_le_mul_of_nonneg_left (q1300 P) (by norm_num : (0 : ℝ) ≤ (2357349/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower0 P) (by norm_num : (0 : ℝ) ≤ (61/700000000)))
      (mul_le_mul_of_nonneg_left (lower1 P) (by norm_num : (0 : ℝ) ≤ (1/17500000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper2 P) (by norm_num : (0 : ℝ) ≤ (3/70000000)))
      (mul_le_mul_of_nonneg_left (lower3 P) (by norm_num : (0 : ℝ) ≤ (3/175000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower4 P) (by norm_num : (0 : ℝ) ≤ (1/70000000)))
      (mul_le_mul_of_nonneg_left (lower5 P) (by norm_num : (0 : ℝ) ≤ (1/70000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper6 P) (by norm_num : (0 : ℝ) ≤ (1/35000000)))
      (mul_le_mul_of_nonneg_left (upper7 P) (by norm_num : (0 : ℝ) ≤ (1/35000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower8 P) (by norm_num : (0 : ℝ) ≤ (1/35000000)))
      (mul_le_mul_of_nonneg_left (lower9 P) (by norm_num : (0 : ℝ) ≤ (1/35000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper10 P) (by norm_num : (0 : ℝ) ≤ (1/70000000)))
      (mul_le_mul_of_nonneg_left (upper11 P) (by norm_num : (0 : ℝ) ≤ (1/70000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower12 P) (by norm_num : (0 : ℝ) ≤ (3/70000000)))
      (mul_le_mul_of_nonneg_left (lower13 P) (by norm_num : (0 : ℝ) ≤ (3/70000000)))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower14 P) (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (mul_le_mul_of_nonneg_left (lower15 P) (by norm_num : (0 : ℝ) ≤ (3/100000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower16 P) (by norm_num : (0 : ℝ) ≤ (17/500000000)))
      (mul_le_mul_of_nonneg_left (lower17 P) (by norm_num : (0 : ℝ) ≤ (13/250000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower18 P) (by norm_num : (0 : ℝ) ≤ (39/1000000000)))
      (mul_le_mul_of_nonneg_left (lower19 P) (by norm_num : (0 : ℝ) ≤ (63/1000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower20 P) (by norm_num : (0 : ℝ) ≤ (1/20000000)))
      (mul_le_mul_of_nonneg_left (lower21 P) (by norm_num : (0 : ℝ) ≤ (3/40000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower22 P) (by norm_num : (0 : ℝ) ≤ (13/200000000)))
      (mul_le_mul_of_nonneg_left (upper25 P key) (by norm_num : (0 : ℝ) ≤ (23731585544993/1250000000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower27 P key) (by norm_num : (0 : ℝ) ≤ (131/31250000000)))
      (mul_le_mul_of_nonneg_left (lower31 P key) (by norm_num : (0 : ℝ) ≤ (7693/500000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower33 P key) (by norm_num : (0 : ℝ) ≤ (7693/500000000000)))
      (mul_le_mul_of_nonneg_left (lower35 P key) (by norm_num : (0 : ℝ) ≤ (131/31250000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower37 P key) (by norm_num : (0 : ℝ) ≤ (7693/500000000000)))
      (mul_le_mul_of_nonneg_left (lower39 P key) (by norm_num : (0 : ℝ) ≤ (6193/500000000000)))))))))
  have th := t9 P
  linarith only [prices,th]

include key mark in
private theorem cap20 : (59467/100000)≤theta P marks 10 := by
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q0 P key mark) (by norm_num : (0 : ℝ) ≤ (463227/2000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (q39 P) (by norm_num : (0 : ℝ) ≤ (3098801/10000000)))
      (mul_le_mul_of_nonneg_left (q55 P) (by norm_num : (0 : ℝ) ≤ (148131/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q163 P) (by norm_num : (0 : ℝ) ≤ (2727273/10000000)))
      (mul_le_mul_of_nonneg_left (q179 P) (by norm_num : (0 : ℝ) ≤ (2727273/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q197 P) (by norm_num : (0 : ℝ) ≤ (1298701/10000000)))
      (mul_le_mul_of_nonneg_left (q213 P) (by norm_num : (0 : ℝ) ≤ (1298701/10000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q227 P) (by norm_num : (0 : ℝ) ≤ (140127/500000)))
      (mul_le_mul_of_nonneg_left (q259 P key mark) (by norm_num : (0 : ℝ) ≤ (3098801/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q429 P key) (by norm_num : (0 : ℝ) ≤ (70673/2500000)))
      (mul_le_mul_of_nonneg_left (q430 P key) (by norm_num : (0 : ℝ) ≤ (117827/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q432 P key) (by norm_num : (0 : ℝ) ≤ (400519/10000000)))
      (mul_le_mul_of_nonneg_left (q448 P key) (by norm_num : (0 : ℝ) ≤ (400519/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q454 P key) (by norm_num : (0 : ℝ) ≤ (400519/10000000)))
      (mul_le_mul_of_nonneg_left (q460 P key) (by norm_num : (0 : ℝ) ≤ (400519/10000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q469 P key) (by norm_num : (0 : ℝ) ≤ (400519/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (q476 P key) (by norm_num : (0 : ℝ) ≤ (400519/10000000)))
      (mul_le_mul_of_nonneg_left (q481 P key) (by norm_num : (0 : ℝ) ≤ (400519/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q612 P) (by norm_num : (0 : ℝ) ≤ (138587/1250000)))
      (mul_le_mul_of_nonneg_left (q613 P) (by norm_num : (0 : ℝ) ≤ (1913891/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q621 P) (by norm_num : (0 : ℝ) ≤ (536561/5000000)))
      (mul_le_mul_of_nonneg_left (q677 P) (by norm_num : (0 : ℝ) ≤ (140401/1000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q685 P) (by norm_num : (0 : ℝ) ≤ (12513/156250)))
      (mul_le_mul_of_nonneg_left (q686 P) (by norm_num : (0 : ℝ) ≤ (92459/2000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q751 P) (by norm_num : (0 : ℝ) ≤ (9123/156250)))
      (mul_le_mul_of_nonneg_left (q758 P) (by norm_num : (0 : ℝ) ≤ (327347/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q772 P) (by norm_num : (0 : ℝ) ≤ (3541361/5000000)))
      (mul_le_mul_of_nonneg_left (q828 P) (by norm_num : (0 : ℝ) ≤ (3541361/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q879 P) (by norm_num : (0 : ℝ) ≤ (118993/5000000)))
      (mul_le_mul_of_nonneg_left (q887 P) (by norm_num : (0 : ℝ) ≤ (32541/400000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q1146 P key mark) (by norm_num : (0 : ℝ) ≤ (2089197/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (q1147 P key mark) (by norm_num : (0 : ℝ) ≤ (168141/5000000)))
      (mul_le_mul_of_nonneg_left (q1300 P) (by norm_num : (0 : ℝ) ≤ (1738213/2500000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper0 P) (by norm_num : (0 : ℝ) ≤ (1/17500000)))
      (mul_le_mul_of_nonneg_left (upper1 P) (by norm_num : (0 : ℝ) ≤ (1/17500000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper2 P) (by norm_num : (0 : ℝ) ≤ (1/17500000)))
      (mul_le_mul_of_nonneg_left (lower3 P) (by norm_num : (0 : ℝ) ≤ (9/700000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper4 P) (by norm_num : (0 : ℝ) ≤ (1/70000000)))
      (mul_le_mul_of_nonneg_left (upper5 P) (by norm_num : (0 : ℝ) ≤ (1/70000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper6 P) (by norm_num : (0 : ℝ) ≤ (1/14000000)))
      (mul_le_mul_of_nonneg_left (upper7 P) (by norm_num : (0 : ℝ) ≤ (1/14000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper8 P) (by norm_num : (0 : ℝ) ≤ (1/35000000)))
      (mul_le_mul_of_nonneg_left (upper9 P) (by norm_num : (0 : ℝ) ≤ (1/35000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower10 P) (by norm_num : (0 : ℝ) ≤ (1/70000000)))
      (mul_le_mul_of_nonneg_left (lower11 P) (by norm_num : (0 : ℝ) ≤ (1/70000000)))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper12 P) (by norm_num : (0 : ℝ) ≤ (3/70000000)))
      (mul_le_mul_of_nonneg_left (upper13 P) (by norm_num : (0 : ℝ) ≤ (3/70000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper15 P) (by norm_num : (0 : ℝ) ≤ (3/100000000)))
      (mul_le_mul_of_nonneg_left (upper16 P) (by norm_num : (0 : ℝ) ≤ (1/400000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper18 P) (by norm_num : (0 : ℝ) ≤ (1/20000000)))
      (mul_le_mul_of_nonneg_left (upper19 P) (by norm_num : (0 : ℝ) ≤ (1/50000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower20 P) (by norm_num : (0 : ℝ) ≤ (1/100000000)))
      (mul_le_mul_of_nonneg_left (upper21 P) (by norm_num : (0 : ℝ) ≤ (1/125000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper22 P) (by norm_num : (0 : ℝ) ≤ (1/200000000)))
      (mul_le_mul_of_nonneg_left (lower25 P key) (by norm_num : (0 : ℝ) ≤ (98119641/5000000000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower27 P key) (by norm_num : (0 : ℝ) ≤ (609/312500000000)))
      (mul_le_mul_of_nonneg_left (lower31 P key) (by norm_num : (0 : ℝ) ≤ (19451/2500000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower33 P key) (by norm_num : (0 : ℝ) ≤ (54859/5000000000000)))
      (mul_le_mul_of_nonneg_left (lower35 P key) (by norm_num : (0 : ℝ) ≤ (621/78125000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower37 P key) (by norm_num : (0 : ℝ) ≤ (19451/2500000000000)))
      (mul_le_mul_of_nonneg_left (lower39 P key) (by norm_num : (0 : ℝ) ≤ (19451/2500000000000)))))))))
  have th := t10 P
  linarith only [prices,th]

include key mark in
private theorem cap21 : theta P marks 10≤(66483/100000) := by
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q0 P key mark) (by norm_num : (0 : ℝ) ≤ (319087/1250000)))
      (add_le_add (mul_le_mul_of_nonneg_left (q19 P key mark) (by norm_num : (0 : ℝ) ≤ (917347/10000000)))
      (mul_le_mul_of_nonneg_left (q37 P) (by norm_num : (0 : ℝ) ≤ (2852017/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q39 P) (by norm_num : (0 : ℝ) ≤ (109207/10000000)))
      (mul_le_mul_of_nonneg_left (q53 P) (by norm_num : (0 : ℝ) ≤ (731001/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q69 P) (by norm_num : (0 : ℝ) ≤ (714633/2500000)))
      (mul_le_mul_of_nonneg_left (q85 P) (by norm_num : (0 : ℝ) ≤ (714633/2500000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q101 P) (by norm_num : (0 : ℝ) ≤ (714633/2500000)))
      (mul_le_mul_of_nonneg_left (q117 P) (by norm_num : (0 : ℝ) ≤ (714633/2500000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q131 P) (by norm_num : (0 : ℝ) ≤ (4287103/10000000)))
      (mul_le_mul_of_nonneg_left (q147 P) (by norm_num : (0 : ℝ) ≤ (583721/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q149 P) (by norm_num : (0 : ℝ) ≤ (3119661/10000000)))
      (mul_le_mul_of_nonneg_left (q227 P) (by norm_num : (0 : ℝ) ≤ (328219/2500000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q259 P key mark) (by norm_num : (0 : ℝ) ≤ (2043877/10000000)))
      (mul_le_mul_of_nonneg_left (q430 P key) (by norm_num : (0 : ℝ) ≤ (305841/10000000)))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q432 P key) (by norm_num : (0 : ℝ) ≤ (305841/10000000)))
      (mul_le_mul_of_nonneg_left (q448 P key) (by norm_num : (0 : ℝ) ≤ (305841/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q455 P key) (by norm_num : (0 : ℝ) ≤ (305841/10000000)))
      (mul_le_mul_of_nonneg_left (q462 P key) (by norm_num : (0 : ℝ) ≤ (305841/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q467 P key) (by norm_num : (0 : ℝ) ≤ (305841/10000000)))
      (mul_le_mul_of_nonneg_left (q475 P key) (by norm_num : (0 : ℝ) ≤ (53611/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q476 P key) (by norm_num : (0 : ℝ) ≤ (198619/10000000)))
      (mul_le_mul_of_nonneg_left (q481 P key) (by norm_num : (0 : ℝ) ≤ (305841/10000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q604 P) (by norm_num : (0 : ℝ) ≤ (2551307/10000000)))
      (mul_le_mul_of_nonneg_left (q613 P) (by norm_num : (0 : ℝ) ≤ (1428571/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q660 P) (by norm_num : (0 : ℝ) ≤ (108169/200000)))
      (mul_le_mul_of_nonneg_left (q716 P) (by norm_num : (0 : ℝ) ≤ (108169/200000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q814 P) (by norm_num : (0 : ℝ) ≤ (281031/2500000)))
      (mul_le_mul_of_nonneg_left (q853 P) (by norm_num : (0 : ℝ) ≤ (319087/1250000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q888 P) (by norm_num : (0 : ℝ) ≤ (312257/5000000)))
      (mul_le_mul_of_nonneg_left (q1146 P key mark) (by norm_num : (0 : ℝ) ≤ (14097/2000000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q1151 P key mark) (by norm_num : (0 : ℝ) ≤ (772089/5000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (q1230 P key mark) (by norm_num : (0 : ℝ) ≤ (833951/10000000)))
      (mul_le_mul_of_nonneg_left (q1300 P) (by norm_num : (0 : ℝ) ≤ (3981267/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper0 P) (by norm_num : (0 : ℝ) ≤ (93/700000000)))
      (mul_le_mul_of_nonneg_left (upper1 P) (by norm_num : (0 : ℝ) ≤ (3/70000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper2 P) (by norm_num : (0 : ℝ) ≤ (3/70000000)))
      (mul_le_mul_of_nonneg_left (upper3 P) (by norm_num : (0 : ℝ) ≤ (1/7000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower4 P) (by norm_num : (0 : ℝ) ≤ (1/70000000)))
      (mul_le_mul_of_nonneg_left (lower5 P) (by norm_num : (0 : ℝ) ≤ (1/70000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower6 P) (by norm_num : (0 : ℝ) ≤ (1/14000000)))
      (mul_le_mul_of_nonneg_left (lower7 P) (by norm_num : (0 : ℝ) ≤ (1/14000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower8 P) (by norm_num : (0 : ℝ) ≤ (1/35000000)))
      (mul_le_mul_of_nonneg_left (lower9 P) (by norm_num : (0 : ℝ) ≤ (1/35000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper10 P) (by norm_num : (0 : ℝ) ≤ (1/70000000)))
      (mul_le_mul_of_nonneg_left (upper11 P) (by norm_num : (0 : ℝ) ≤ (1/70000000)))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower12 P) (by norm_num : (0 : ℝ) ≤ (3/70000000)))
      (mul_le_mul_of_nonneg_left (lower13 P) (by norm_num : (0 : ℝ) ≤ (3/70000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper15 P) (by norm_num : (0 : ℝ) ≤ (1/100000000)))
      (mul_le_mul_of_nonneg_left (upper16 P) (by norm_num : (0 : ℝ) ≤ (129/2000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper17 P) (by norm_num : (0 : ℝ) ≤ (31/1000000000)))
      (mul_le_mul_of_nonneg_left (upper18 P) (by norm_num : (0 : ℝ) ≤ (3/500000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper19 P) (by norm_num : (0 : ℝ) ≤ (19/1000000000)))
      (mul_le_mul_of_nonneg_left (upper20 P) (by norm_num : (0 : ℝ) ≤ (99529/12500000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper22 P) (by norm_num : (0 : ℝ) ≤ (1/20000000)))
      (mul_le_mul_of_nonneg_left (lower25 P key) (by norm_num : (0 : ℝ) ≤ (16087261/625000000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper27 P key) (by norm_num : (0 : ℝ) ≤ (381/78125000000)))
      (mul_le_mul_of_nonneg_left (lower31 P key) (by norm_num : (0 : ℝ) ≤ (18489/2500000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower33 P key) (by norm_num : (0 : ℝ) ≤ (10989/2500000000000)))
      (mul_le_mul_of_nonneg_left (lower35 P key) (by norm_num : (0 : ℝ) ≤ (10989/2500000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower37 P key) (by norm_num : (0 : ℝ) ≤ (1113/156250000000)))
      (mul_le_mul_of_nonneg_left (lower39 P key) (by norm_num : (0 : ℝ) ≤ (211/1250000000000)))))))))
  have th := t10 P
  linarith only [prices,th]

include key mark in
private theorem cap22 : (33149/50000)≤theta P marks 11 := by
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q0 P key mark) (by norm_num : (0 : ℝ) ≤ (175819/625000)))
      (add_le_add (mul_le_mul_of_nonneg_left (q39 P) (by norm_num : (0 : ℝ) ≤ (3688747/10000000)))
      (mul_le_mul_of_nonneg_left (q53 P) (by norm_num : (0 : ℝ) ≤ (3781/250000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q55 P) (by norm_num : (0 : ℝ) ≤ (83397/10000000)))
      (mul_le_mul_of_nonneg_left (q181 P) (by norm_num : (0 : ℝ) ≤ (2129399/2500000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q183 P) (by norm_num : (0 : ℝ) ≤ (370601/2500000)))
      (mul_le_mul_of_nonneg_left (q197 P) (by norm_num : (0 : ℝ) ≤ (1173333/5000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q213 P) (by norm_num : (0 : ℝ) ≤ (1173333/5000000)))
      (mul_le_mul_of_nonneg_left (q227 P) (by norm_num : (0 : ℝ) ≤ (345411/1000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q259 P key mark) (by norm_num : (0 : ℝ) ≤ (3688747/10000000)))
      (mul_le_mul_of_nonneg_left (q430 P key) (by norm_num : (0 : ℝ) ≤ (103343/2500000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q432 P key) (by norm_num : (0 : ℝ) ≤ (103343/2500000)))
      (mul_le_mul_of_nonneg_left (q448 P key) (by norm_num : (0 : ℝ) ≤ (103343/2500000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q455 P key) (by norm_num : (0 : ℝ) ≤ (103343/2500000)))
      (mul_le_mul_of_nonneg_left (q461 P key) (by norm_num : (0 : ℝ) ≤ (103343/2500000)))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q467 P key) (by norm_num : (0 : ℝ) ≤ (103343/2500000)))
      (mul_le_mul_of_nonneg_left (q476 P key) (by norm_num : (0 : ℝ) ≤ (103343/2500000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q481 P key) (by norm_num : (0 : ℝ) ≤ (103343/2500000)))
      (mul_le_mul_of_nonneg_left (q612 P) (by norm_num : (0 : ℝ) ≤ (3431921/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q613 P) (by norm_num : (0 : ℝ) ≤ (1428571/10000000)))
      (mul_le_mul_of_nonneg_left (q621 P) (by norm_num : (0 : ℝ) ≤ (510477/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q668 P) (by norm_num : (0 : ℝ) ≤ (287389/5000000)))
      (mul_le_mul_of_nonneg_left (q677 P) (by norm_num : (0 : ℝ) ≤ (168381/500000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q741 P) (by norm_num : (0 : ℝ) ≤ (539893/5000000)))
      (mul_le_mul_of_nonneg_left (q742 P) (by norm_num : (0 : ℝ) ≤ (417743/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q749 P) (by norm_num : (0 : ℝ) ≤ (119711/2000000)))
      (mul_le_mul_of_nonneg_left (q783 P) (by norm_num : (0 : ℝ) ≤ (217051/2000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q828 P) (by norm_num : (0 : ℝ) ≤ (3655009/5000000)))
      (mul_le_mul_of_nonneg_left (q879 P) (by norm_num : (0 : ℝ) ≤ (387069/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q887 P) (by norm_num : (0 : ℝ) ≤ (349093/5000000)))
      (mul_le_mul_of_nonneg_left (q1146 P key mark) (by norm_num : (0 : ℝ) ≤ (3030203/10000000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q1147 P key mark) (by norm_num : (0 : ℝ) ≤ (80591/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (q1300 P) (by norm_num : (0 : ℝ) ≤ (8228113/10000000)))
      (mul_le_mul_of_nonneg_left (upper0 P) (by norm_num : (0 : ℝ) ≤ (1/17500000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper1 P) (by norm_num : (0 : ℝ) ≤ (1/17500000)))
      (mul_le_mul_of_nonneg_left (upper2 P) (by norm_num : (0 : ℝ) ≤ (1/17500000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper3 P) (by norm_num : (0 : ℝ) ≤ (27/350000000)))
      (mul_le_mul_of_nonneg_left (upper4 P) (by norm_num : (0 : ℝ) ≤ (1/8750000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper5 P) (by norm_num : (0 : ℝ) ≤ (1/8750000)))
      (mul_le_mul_of_nonneg_left (upper6 P) (by norm_num : (0 : ℝ) ≤ (1/14000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper7 P) (by norm_num : (0 : ℝ) ≤ (1/14000000)))
      (mul_le_mul_of_nonneg_left (upper8 P) (by norm_num : (0 : ℝ) ≤ (1/35000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper9 P) (by norm_num : (0 : ℝ) ≤ (1/35000000)))
      (mul_le_mul_of_nonneg_left (upper10 P) (by norm_num : (0 : ℝ) ≤ (3/35000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper11 P) (by norm_num : (0 : ℝ) ≤ (3/35000000)))
      (mul_le_mul_of_nonneg_left (upper12 P) (by norm_num : (0 : ℝ) ≤ (3/70000000)))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper13 P) (by norm_num : (0 : ℝ) ≤ (3/70000000)))
      (mul_le_mul_of_nonneg_left (upper14 P) (by norm_num : (0 : ℝ) ≤ (1/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper15 P) (by norm_num : (0 : ℝ) ≤ (3/25000000)))
      (mul_le_mul_of_nonneg_left (lower16 P) (by norm_num : (0 : ℝ) ≤ (1/50000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper17 P) (by norm_num : (0 : ℝ) ≤ (1/40000000)))
      (mul_le_mul_of_nonneg_left (lower19 P) (by norm_num : (0 : ℝ) ≤ (1/20000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper20 P) (by norm_num : (0 : ℝ) ≤ (1/250000000)))
      (mul_le_mul_of_nonneg_left (lower21 P) (by norm_num : (0 : ℝ) ≤ (11/500000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper22 P) (by norm_num : (0 : ℝ) ≤ (1/100000000)))
      (mul_le_mul_of_nonneg_left (upper25 P key) (by norm_num : (0 : ℝ) ≤ (38903253/2500000000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower27 P key) (by norm_num : (0 : ℝ) ≤ (167/312500000000)))
      (mul_le_mul_of_nonneg_left (upper31 P key) (by norm_num : (0 : ℝ) ≤ (391/78125000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper33 P key) (by norm_num : (0 : ℝ) ≤ (5003/625000000000)))
      (mul_le_mul_of_nonneg_left (upper35 P key) (by norm_num : (0 : ℝ) ≤ (8177/1250000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower37 P key) (by norm_num : (0 : ℝ) ≤ (167/312500000000)))
      (mul_le_mul_of_nonneg_left (upper39 P key) (by norm_num : (0 : ℝ) ≤ (5003/625000000000)))))))))
  have th := t11 P
  linarith only [prices,th]

include key mark in
private theorem cap23 : theta P marks 11≤(1821/2500) := by
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q0 P key mark) (by norm_num : (0 : ℝ) ≤ (2960877/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (q19 P key mark) (by norm_num : (0 : ℝ) ≤ (168867/2500000)))
      (mul_le_mul_of_nonneg_left (q39 P) (by norm_num : (0 : ℝ) ≤ (1066983/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q69 P) (by norm_num : (0 : ℝ) ≤ (1141079/5000000)))
      (mul_le_mul_of_nonneg_left (q85 P) (by norm_num : (0 : ℝ) ≤ (577949/2500000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q101 P) (by norm_num : (0 : ℝ) ≤ (939961/2000000)))
      (mul_le_mul_of_nonneg_left (q117 P) (by norm_num : (0 : ℝ) ≤ (939961/2000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q133 P) (by norm_num : (0 : ℝ) ≤ (5168939/10000000)))
      (mul_le_mul_of_nonneg_left (q147 P) (by norm_num : (0 : ℝ) ≤ (895619/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q149 P) (by norm_num : (0 : ℝ) ≤ (3377701/10000000)))
      (mul_le_mul_of_nonneg_left (q165 P) (by norm_num : (0 : ℝ) ≤ (4885183/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q167 P) (by norm_num : (0 : ℝ) ≤ (5114817/10000000)))
      (mul_le_mul_of_nonneg_left (q227 P) (by norm_num : (0 : ℝ) ≤ (186017/1250000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q259 P key mark) (by norm_num : (0 : ℝ) ≤ (123447/1000000)))
      (mul_le_mul_of_nonneg_left (q261 P key mark) (by norm_num : (0 : ℝ) ≤ (224027/10000000)))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q347 P key mark) (by norm_num : (0 : ℝ) ≤ (14819/5000000)))
      (mul_le_mul_of_nonneg_left (q430 P key) (by norm_num : (0 : ℝ) ≤ (44649/2000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q432 P key) (by norm_num : (0 : ℝ) ≤ (44649/2000000)))
      (mul_le_mul_of_nonneg_left (q448 P key) (by norm_num : (0 : ℝ) ≤ (44649/2000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q455 P key) (by norm_num : (0 : ℝ) ≤ (44649/2000000)))
      (mul_le_mul_of_nonneg_left (q462 P key) (by norm_num : (0 : ℝ) ≤ (44649/2000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q467 P key) (by norm_num : (0 : ℝ) ≤ (44649/2000000)))
      (mul_le_mul_of_nonneg_left (q476 P key) (by norm_num : (0 : ℝ) ≤ (44649/2000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q481 P key) (by norm_num : (0 : ℝ) ≤ (44649/2000000)))
      (mul_le_mul_of_nonneg_left (q612 P) (by norm_num : (0 : ℝ) ≤ (986959/2500000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q660 P) (by norm_num : (0 : ℝ) ≤ (2028961/10000000)))
      (mul_le_mul_of_nonneg_left (q669 P) (by norm_num : (0 : ℝ) ≤ (479719/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q716 P) (by norm_num : (0 : ℝ) ≤ (986959/2500000)))
      (mul_le_mul_of_nonneg_left (q783 P) (by norm_num : (0 : ℝ) ≤ (201353/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q784 P) (by norm_num : (0 : ℝ) ≤ (142641/10000000)))
      (mul_le_mul_of_nonneg_left (q861 P) (by norm_num : (0 : ℝ) ≤ (986959/5000000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q888 P) (by norm_num : (0 : ℝ) ≤ (455857/10000000)))
      (mul_le_mul_of_nonneg_left (q1151 P key mark) (by norm_num : (0 : ℝ) ≤ (911561/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q1235 P key mark) (by norm_num : (0 : ℝ) ≤ (168867/2000000)))
      (mul_le_mul_of_nonneg_left (q1300 P) (by norm_num : (0 : ℝ) ≤ (340249/1000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper0 P) (by norm_num : (0 : ℝ) ≤ (1/7000000)))
      (mul_le_mul_of_nonneg_left (upper1 P) (by norm_num : (0 : ℝ) ≤ (1/7000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper2 P) (by norm_num : (0 : ℝ) ≤ (3/70000000)))
      (mul_le_mul_of_nonneg_left (upper3 P) (by norm_num : (0 : ℝ) ≤ (29/350000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper4 P) (by norm_num : (0 : ℝ) ≤ (3/35000000)))
      (mul_le_mul_of_nonneg_left (upper5 P) (by norm_num : (0 : ℝ) ≤ (3/35000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper6 P) (by norm_num : (0 : ℝ) ≤ (1/35000000)))
      (mul_le_mul_of_nonneg_left (upper7 P) (by norm_num : (0 : ℝ) ≤ (1/35000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper8 P) (by norm_num : (0 : ℝ) ≤ (1/14000000)))
      (mul_le_mul_of_nonneg_left (upper9 P) (by norm_num : (0 : ℝ) ≤ (1/14000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper10 P) (by norm_num : (0 : ℝ) ≤ (1/70000000)))
      (mul_le_mul_of_nonneg_left (upper11 P) (by norm_num : (0 : ℝ) ≤ (1/70000000)))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper12 P) (by norm_num : (0 : ℝ) ≤ (1/17500000)))
      (mul_le_mul_of_nonneg_left (upper13 P) (by norm_num : (0 : ℝ) ≤ (1/17500000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper15 P) (by norm_num : (0 : ℝ) ≤ (1/25000000)))
      (mul_le_mul_of_nonneg_left (lower16 P) (by norm_num : (0 : ℝ) ≤ (1/25000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper17 P) (by norm_num : (0 : ℝ) ≤ (1/62500000)))
      (mul_le_mul_of_nonneg_left (lower18 P) (by norm_num : (0 : ℝ) ≤ (7/200000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower19 P) (by norm_num : (0 : ℝ) ≤ (1/50000000)))
      (mul_le_mul_of_nonneg_left (lower20 P) (by norm_num : (0 : ℝ) ≤ (91/2000000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper22 P) (by norm_num : (0 : ℝ) ≤ (3/500000000)))
      (mul_le_mul_of_nonneg_left (upper25 P key) (by norm_num : (0 : ℝ) ≤ (168731753411/12500000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper27 P key) (by norm_num : (0 : ℝ) ≤ (711/62500000000)))
      (mul_le_mul_of_nonneg_left (upper31 P key) (by norm_num : (0 : ℝ) ≤ (1779/500000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper33 P key) (by norm_num : (0 : ℝ) ≤ (3279/500000000000)))
      (mul_le_mul_of_nonneg_left (upper35 P key) (by norm_num : (0 : ℝ) ≤ (1779/500000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper37 P key) (by norm_num : (0 : ℝ) ≤ (461/62500000000)))
      (mul_le_mul_of_nonneg_left (upper39 P key) (by norm_num : (0 : ℝ) ≤ (1779/500000000000)))))))))
  have th := t11 P
  linarith only [prices,th]

include key mark in
private theorem cap24 : (72863/100000)≤theta P marks 12 := by
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q0 P key mark) (by norm_num : (0 : ℝ) ≤ (238573/1000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (q37 P) (by norm_num : (0 : ℝ) ≤ (728367/2000000)))
      (mul_le_mul_of_nonneg_left (q53 P) (by norm_num : (0 : ℝ) ≤ (140813/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q69 P) (by norm_num : (0 : ℝ) ≤ (307177/2500000)))
      (mul_le_mul_of_nonneg_left (q85 P) (by norm_num : (0 : ℝ) ≤ (307177/2500000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q195 P) (by norm_num : (0 : ℝ) ≤ (440607/2000000)))
      (mul_le_mul_of_nonneg_left (q211 P) (by norm_num : (0 : ℝ) ≤ (379281/2500000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q213 P) (by norm_num : (0 : ℝ) ≤ (685911/10000000)))
      (mul_le_mul_of_nonneg_left (q225 P) (by norm_num : (0 : ℝ) ≤ (2841131/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q227 P) (by norm_num : (0 : ℝ) ≤ (659891/10000000)))
      (mul_le_mul_of_nonneg_left (q259 P key mark) (by norm_num : (0 : ℝ) ≤ (728367/2000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q430 P key) (by norm_num : (0 : ℝ) ≤ (42291/1000000)))
      (mul_le_mul_of_nonneg_left (q432 P key) (by norm_num : (0 : ℝ) ≤ (42291/1000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q448 P key) (by norm_num : (0 : ℝ) ≤ (42291/1000000)))
      (mul_le_mul_of_nonneg_left (q455 P key) (by norm_num : (0 : ℝ) ≤ (42291/1000000)))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q461 P key) (by norm_num : (0 : ℝ) ≤ (42291/1000000)))
      (mul_le_mul_of_nonneg_left (q467 P key) (by norm_num : (0 : ℝ) ≤ (42291/1000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q476 P key) (by norm_num : (0 : ℝ) ≤ (42291/1000000)))
      (mul_le_mul_of_nonneg_left (q481 P key) (by norm_num : (0 : ℝ) ≤ (42291/1000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q604 P) (by norm_num : (0 : ℝ) ≤ (213979/2500000)))
      (mul_le_mul_of_nonneg_left (q613 P) (by norm_num : (0 : ℝ) ≤ (3311387/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q668 P) (by norm_num : (0 : ℝ) ≤ (456189/10000000)))
      (mul_le_mul_of_nonneg_left (q669 P) (by norm_num : (0 : ℝ) ≤ (190321/1000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q677 P) (by norm_num : (0 : ℝ) ≤ (40201/250000)))
      (mul_le_mul_of_nonneg_left (q733 P) (by norm_num : (0 : ℝ) ≤ (612553/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q741 P) (by norm_num : (0 : ℝ) ≤ (511053/5000000)))
      (mul_le_mul_of_nonneg_left (q742 P) (by norm_num : (0 : ℝ) ≤ (904209/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q807 P) (by norm_num : (0 : ℝ) ≤ (81319/10000000)))
      (mul_le_mul_of_nonneg_left (q815 P) (by norm_num : (0 : ℝ) ≤ (514489/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q828 P) (by norm_num : (0 : ℝ) ≤ (747869/1000000)))
      (mul_le_mul_of_nonneg_left (q879 P) (by norm_num : (0 : ℝ) ≤ (1110297/10000000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q1146 P key mark) (by norm_num : (0 : ℝ) ≤ (3182747/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (q1300 P) (by norm_num : (0 : ℝ) ≤ (4126577/5000000)))
      (mul_le_mul_of_nonneg_left (upper0 P) (by norm_num : (0 : ℝ) ≤ (1/17500000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper1 P) (by norm_num : (0 : ℝ) ≤ (1/17500000)))
      (mul_le_mul_of_nonneg_left (upper2 P) (by norm_num : (0 : ℝ) ≤ (1/17500000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper3 P) (by norm_num : (0 : ℝ) ≤ (61/700000000)))
      (mul_le_mul_of_nonneg_left (upper4 P) (by norm_num : (0 : ℝ) ≤ (1/70000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper5 P) (by norm_num : (0 : ℝ) ≤ (1/70000000)))
      (mul_le_mul_of_nonneg_left (upper6 P) (by norm_num : (0 : ℝ) ≤ (1/14000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper7 P) (by norm_num : (0 : ℝ) ≤ (1/14000000)))
      (mul_le_mul_of_nonneg_left (upper8 P) (by norm_num : (0 : ℝ) ≤ (1/35000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper9 P) (by norm_num : (0 : ℝ) ≤ (1/35000000)))
      (mul_le_mul_of_nonneg_left (lower10 P) (by norm_num : (0 : ℝ) ≤ (1/70000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower11 P) (by norm_num : (0 : ℝ) ≤ (1/70000000)))
      (mul_le_mul_of_nonneg_left (upper12 P) (by norm_num : (0 : ℝ) ≤ (3/70000000)))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper13 P) (by norm_num : (0 : ℝ) ≤ (3/70000000)))
      (mul_le_mul_of_nonneg_left (upper15 P) (by norm_num : (0 : ℝ) ≤ (3/100000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper16 P) (by norm_num : (0 : ℝ) ≤ (21/500000000)))
      (mul_le_mul_of_nonneg_left (upper17 P) (by norm_num : (0 : ℝ) ≤ (7/500000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper18 P) (by norm_num : (0 : ℝ) ≤ (1/20000000)))
      (mul_le_mul_of_nonneg_left (upper19 P) (by norm_num : (0 : ℝ) ≤ (1/40000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower20 P) (by norm_num : (0 : ℝ) ≤ (1/100000000)))
      (mul_le_mul_of_nonneg_left (upper21 P) (by norm_num : (0 : ℝ) ≤ (29/1000000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper22 P) (by norm_num : (0 : ℝ) ≤ (1/25000000)))
      (mul_le_mul_of_nonneg_left (upper25 P key) (by norm_num : (0 : ℝ) ≤ (203191999/5000000000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper27 P key) (by norm_num : (0 : ℝ) ≤ (1023/62500000000)))
      (mul_le_mul_of_nonneg_left (upper31 P key) (by norm_num : (0 : ℝ) ≤ (4461/250000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper33 P key) (by norm_num : (0 : ℝ) ≤ (3711/250000000000)))
      (mul_le_mul_of_nonneg_left (upper35 P key) (by norm_num : (0 : ℝ) ≤ (7449/500000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper37 P key) (by norm_num : (0 : ℝ) ≤ (1023/62500000000)))
      (mul_le_mul_of_nonneg_left (upper39 P key) (by norm_num : (0 : ℝ) ≤ (4461/250000000000)))))))))
  have th := t12 P
  linarith only [prices,th]

include key mark in
private theorem cap25 : theta P marks 12≤(79617/100000) := by
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q0 P key mark) (by norm_num : (0 : ℝ) ≤ (1240551/5000000)))
      (mul_le_mul_of_nonneg_left (q21 P key mark) (by norm_num : (0 : ℝ) ≤ (794103/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q41 P) (by norm_num : (0 : ℝ) ≤ (317581/2000000)))
      (mul_le_mul_of_nonneg_left (q69 P) (by norm_num : (0 : ℝ) ≤ (48943/2000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q85 P) (by norm_num : (0 : ℝ) ≤ (48943/2000000)))
      (mul_le_mul_of_nonneg_left (q101 P) (by norm_num : (0 : ℝ) ≤ (1519049/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q117 P) (by norm_num : (0 : ℝ) ≤ (1519049/5000000)))
      (mul_le_mul_of_nonneg_left (q133 P) (by norm_num : (0 : ℝ) ≤ (1519049/5000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q149 P) (by norm_num : (0 : ℝ) ≤ (1519049/5000000)))
      (mul_le_mul_of_nonneg_left (q163 P) (by norm_num : (0 : ℝ) ≤ (246969/2500000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q165 P) (by norm_num : (0 : ℝ) ≤ (3478793/10000000)))
      (mul_le_mul_of_nonneg_left (q179 P) (by norm_num : (0 : ℝ) ≤ (4466669/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q227 P) (by norm_num : (0 : ℝ) ≤ (109611/10000000)))
      (mul_le_mul_of_nonneg_left (q229 P) (by norm_num : (0 : ℝ) ≤ (684191/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q261 P key mark) (by norm_num : (0 : ℝ) ≤ (396901/5000000)))
      (mul_le_mul_of_nonneg_left (q429 P key) (by norm_num : (0 : ℝ) ≤ (122781/10000000)))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q430 P key) (by norm_num : (0 : ℝ) ≤ (149807/10000000)))
      (mul_le_mul_of_nonneg_left (q432 P key) (by norm_num : (0 : ℝ) ≤ (68147/2500000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q448 P key) (by norm_num : (0 : ℝ) ≤ (68147/2500000)))
      (mul_le_mul_of_nonneg_left (q455 P key) (by norm_num : (0 : ℝ) ≤ (68147/2500000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q462 P key) (by norm_num : (0 : ℝ) ≤ (68147/2500000)))
      (mul_le_mul_of_nonneg_left (q469 P key) (by norm_num : (0 : ℝ) ≤ (68147/2500000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q474 P key) (by norm_num : (0 : ℝ) ≤ (68147/2500000)))
      (mul_le_mul_of_nonneg_left (q481 P key) (by norm_num : (0 : ℝ) ≤ (68147/2500000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q612 P) (by norm_num : (0 : ℝ) ≤ (4692883/10000000)))
      (mul_le_mul_of_nonneg_left (q613 P) (by norm_num : (0 : ℝ) ≤ (797/125000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q660 P) (by norm_num : (0 : ℝ) ≤ (98163/500000)))
      (mul_le_mul_of_nonneg_left (q669 P) (by norm_num : (0 : ℝ) ≤ (1428571/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q716 P) (by norm_num : (0 : ℝ) ≤ (4820403/10000000)))
      (mul_le_mul_of_nonneg_left (q772 P) (by norm_num : (0 : ℝ) ≤ (4820403/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q871 P) (by norm_num : (0 : ℝ) ≤ (178911/2500000)))
      (mul_le_mul_of_nonneg_left (q888 P) (by norm_num : (0 : ℝ) ≤ (139153/2500000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q1151 P key mark) (by norm_num : (0 : ℝ) ≤ (248063/2500000)))
      (mul_le_mul_of_nonneg_left (q1235 P key mark) (by norm_num : (0 : ℝ) ≤ (992629/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q1300 P) (by norm_num : (0 : ℝ) ≤ (428843/2000000)))
      (mul_le_mul_of_nonneg_left (upper0 P) (by norm_num : (0 : ℝ) ≤ (1/43750000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper1 P) (by norm_num : (0 : ℝ) ≤ (3/70000000)))
      (mul_le_mul_of_nonneg_left (upper2 P) (by norm_num : (0 : ℝ) ≤ (3/70000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper3 P) (by norm_num : (0 : ℝ) ≤ (11/175000000)))
      (mul_le_mul_of_nonneg_left (lower4 P) (by norm_num : (0 : ℝ) ≤ (1/70000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower5 P) (by norm_num : (0 : ℝ) ≤ (1/70000000)))
      (mul_le_mul_of_nonneg_left (upper6 P) (by norm_num : (0 : ℝ) ≤ (1/35000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper7 P) (by norm_num : (0 : ℝ) ≤ (1/35000000)))
      (mul_le_mul_of_nonneg_left (lower8 P) (by norm_num : (0 : ℝ) ≤ (1/35000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower9 P) (by norm_num : (0 : ℝ) ≤ (1/35000000)))
      (mul_le_mul_of_nonneg_left (upper10 P) (by norm_num : (0 : ℝ) ≤ (1/70000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper11 P) (by norm_num : (0 : ℝ) ≤ (1/70000000)))
      (mul_le_mul_of_nonneg_left (lower12 P) (by norm_num : (0 : ℝ) ≤ (3/70000000)))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower13 P) (by norm_num : (0 : ℝ) ≤ (3/70000000)))
      (mul_le_mul_of_nonneg_left (lower14 P) (by norm_num : (0 : ℝ) ≤ (1/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower15 P) (by norm_num : (0 : ℝ) ≤ (3/50000000)))
      (mul_le_mul_of_nonneg_left (upper16 P) (by norm_num : (0 : ℝ) ≤ (13/200000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper17 P) (by norm_num : (0 : ℝ) ≤ (1/50000000)))
      (mul_le_mul_of_nonneg_left (upper18 P) (by norm_num : (0 : ℝ) ≤ (17/500000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper19 P) (by norm_num : (0 : ℝ) ≤ (9/1000000000)))
      (mul_le_mul_of_nonneg_left (upper20 P) (by norm_num : (0 : ℝ) ≤ (11/500000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper21 P) (by norm_num : (0 : ℝ) ≤ (2266713/25000000)))
      (mul_le_mul_of_nonneg_left (upper22 P) (by norm_num : (0 : ℝ) ≤ (47/1000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower25 P key) (by norm_num : (0 : ℝ) ≤ (1203539/25000000000000)))
      (mul_le_mul_of_nonneg_left (lower27 P key) (by norm_num : (0 : ℝ) ≤ (817/78125000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower31 P key) (by norm_num : (0 : ℝ) ≤ (6419/312500000000)))
      (mul_le_mul_of_nonneg_left (lower33 P key) (by norm_num : (0 : ℝ) ≤ (14713/625000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower35 P key) (by norm_num : (0 : ℝ) ≤ (6419/312500000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (lower37 P key) (by norm_num : (0 : ℝ) ≤ (6419/312500000000)))
      (mul_le_mul_of_nonneg_left (lower39 P key) (by norm_num : (0 : ℝ) ≤ (817/78125000000))))))))))
  have th := t12 P
  linarith only [prices,th]

include key mark in
private theorem cap26 : (79661/100000)≤theta P marks 13 := by
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q0 P key mark) (by norm_num : (0 : ℝ) ≤ (148779/500000)))
      (add_le_add (mul_le_mul_of_nonneg_left (q37 P) (by norm_num : (0 : ℝ) ≤ (31539/62500)))
      (mul_le_mul_of_nonneg_left (q53 P) (by norm_num : (0 : ℝ) ≤ (772609/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q69 P) (by norm_num : (0 : ℝ) ≤ (2592259/10000000)))
      (mul_le_mul_of_nonneg_left (q85 P) (by norm_num : (0 : ℝ) ≤ (1308213/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q213 P) (by norm_num : (0 : ℝ) ≤ (7213641/10000000)))
      (mul_le_mul_of_nonneg_left (q215 P) (by norm_num : (0 : ℝ) ≤ (2786359/10000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q227 P) (by norm_num : (0 : ℝ) ≤ (3525189/10000000)))
      (mul_le_mul_of_nonneg_left (q259 P key mark) (by norm_num : (0 : ℝ) ≤ (31539/62500))))
      (add_le_add (mul_le_mul_of_nonneg_left (q345 P key mark) (by norm_num : (0 : ℝ) ≤ (24167/10000000)))
      (mul_le_mul_of_nonneg_left (q430 P key) (by norm_num : (0 : ℝ) ≤ (42291/1000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q432 P key) (by norm_num : (0 : ℝ) ≤ (42291/1000000)))
      (mul_le_mul_of_nonneg_left (q448 P key) (by norm_num : (0 : ℝ) ≤ (42291/1000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q455 P key) (by norm_num : (0 : ℝ) ≤ (42291/1000000)))
      (mul_le_mul_of_nonneg_left (q462 P key) (by norm_num : (0 : ℝ) ≤ (42291/1000000)))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q468 P key) (by norm_num : (0 : ℝ) ≤ (42291/1000000)))
      (mul_le_mul_of_nonneg_left (q474 P key) (by norm_num : (0 : ℝ) ≤ (42291/1000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q481 P key) (by norm_num : (0 : ℝ) ≤ (42291/1000000)))
      (mul_le_mul_of_nonneg_left (q604 P) (by norm_num : (0 : ℝ) ≤ (117203/1250000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q613 P) (by norm_num : (0 : ℝ) ≤ (3270533/10000000)))
      (mul_le_mul_of_nonneg_left (q668 P) (by norm_num : (0 : ℝ) ≤ (828333/2500000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q669 P) (by norm_num : (0 : ℝ) ≤ (486191/5000000)))
      (mul_le_mul_of_nonneg_left (q677 P) (by norm_num : (0 : ℝ) ≤ (1110297/10000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q732 P) (by norm_num : (0 : ℝ) ≤ (456189/10000000)))
      (mul_le_mul_of_nonneg_left (q733 P) (by norm_num : (0 : ℝ) ≤ (2809/8000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q797 P) (by norm_num : (0 : ℝ) ≤ (190309/2500000)))
      (mul_le_mul_of_nonneg_left (q798 P) (by norm_num : (0 : ℝ) ≤ (904209/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q805 P) (by norm_num : (0 : ℝ) ≤ (873423/10000000)))
      (mul_le_mul_of_nonneg_left (q839 P) (by norm_num : (0 : ℝ) ≤ (1110297/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q879 P) (by norm_num : (0 : ℝ) ≤ (534437/5000000)))
      (mul_le_mul_of_nonneg_left (q887 P) (by norm_num : (0 : ℝ) ≤ (41423/10000000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q1146 P key mark) (by norm_num : (0 : ℝ) ≤ (3182747/10000000)))
      (mul_le_mul_of_nonneg_left (q1300 P) (by norm_num : (0 : ℝ) ≤ (387269/400000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower0 P) (by norm_num : (0 : ℝ) ≤ (3/70000000)))
      (mul_le_mul_of_nonneg_left (lower1 P) (by norm_num : (0 : ℝ) ≤ (3/70000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower2 P) (by norm_num : (0 : ℝ) ≤ (3/70000000)))
      (mul_le_mul_of_nonneg_left (lower3 P) (by norm_num : (0 : ℝ) ≤ (9/700000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower4 P) (by norm_num : (0 : ℝ) ≤ (3/35000000)))
      (mul_le_mul_of_nonneg_left (lower5 P) (by norm_num : (0 : ℝ) ≤ (3/35000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower6 P) (by norm_num : (0 : ℝ) ≤ (1/35000000)))
      (mul_le_mul_of_nonneg_left (lower7 P) (by norm_num : (0 : ℝ) ≤ (1/35000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper8 P) (by norm_num : (0 : ℝ) ≤ (1/35000000)))
      (mul_le_mul_of_nonneg_left (upper9 P) (by norm_num : (0 : ℝ) ≤ (1/35000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower10 P) (by norm_num : (0 : ℝ) ≤ (1/70000000)))
      (mul_le_mul_of_nonneg_left (lower11 P) (by norm_num : (0 : ℝ) ≤ (1/70000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower12 P) (by norm_num : (0 : ℝ) ≤ (1/17500000)))
      (mul_le_mul_of_nonneg_left (lower13 P) (by norm_num : (0 : ℝ) ≤ (1/17500000)))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower14 P) (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (mul_le_mul_of_nonneg_left (lower15 P) (by norm_num : (0 : ℝ) ≤ (7/100000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper16 P) (by norm_num : (0 : ℝ) ≤ (1/31250000)))
      (mul_le_mul_of_nonneg_left (upper17 P) (by norm_num : (0 : ℝ) ≤ (3/200000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper18 P) (by norm_num : (0 : ℝ) ≤ (1/40000000)))
      (mul_le_mul_of_nonneg_left (upper19 P) (by norm_num : (0 : ℝ) ≤ (3/40000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper20 P) (by norm_num : (0 : ℝ) ≤ (1/20000000)))
      (mul_le_mul_of_nonneg_left (upper21 P) (by norm_num : (0 : ℝ) ≤ (43/2000000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper22 P) (by norm_num : (0 : ℝ) ≤ (7/200000000)))
      (mul_le_mul_of_nonneg_left (upper25 P key) (by norm_num : (0 : ℝ) ≤ (203191999/5000000000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper27 P key) (by norm_num : (0 : ℝ) ≤ (1023/62500000000)))
      (mul_le_mul_of_nonneg_left (upper31 P key) (by norm_num : (0 : ℝ) ≤ (4461/250000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper33 P key) (by norm_num : (0 : ℝ) ≤ (4461/250000000000)))
      (mul_le_mul_of_nonneg_left (upper35 P key) (by norm_num : (0 : ℝ) ≤ (3711/250000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper37 P key) (by norm_num : (0 : ℝ) ≤ (7449/500000000000)))
      (mul_le_mul_of_nonneg_left (upper39 P key) (by norm_num : (0 : ℝ) ≤ (1023/62500000000)))))))))
  have th := t13 P
  linarith only [prices,th]

include key mark in
private theorem cap27 : theta P marks 13≤(5379/6250) := by
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q0 P key mark) (by norm_num : (0 : ℝ) ≤ (1426737/5000000)))
      (mul_le_mul_of_nonneg_left (q21 P key mark) (by norm_num : (0 : ℝ) ≤ (368333/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q41 P) (by norm_num : (0 : ℝ) ≤ (181369/1250000)))
      (mul_le_mul_of_nonneg_left (q71 P) (by norm_num : (0 : ℝ) ≤ (1164161/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q87 P) (by norm_num : (0 : ℝ) ≤ (1164161/10000000)))
      (mul_le_mul_of_nonneg_left (q101 P) (by norm_num : (0 : ℝ) ≤ (2592733/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q117 P) (by norm_num : (0 : ℝ) ≤ (2592733/10000000)))
      (mul_le_mul_of_nonneg_left (q133 P) (by norm_num : (0 : ℝ) ≤ (4693359/10000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q149 P) (by norm_num : (0 : ℝ) ≤ (4693359/10000000)))
      (mul_le_mul_of_nonneg_left (q165 P) (by norm_num : (0 : ℝ) ≤ (43599/80000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q179 P) (by norm_num : (0 : ℝ) ≤ (722129/2500000)))
      (mul_le_mul_of_nonneg_left (q181 P) (by norm_num : (0 : ℝ) ≤ (2561359/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q197 P) (by norm_num : (0 : ℝ) ≤ (5219789/10000000)))
      (mul_le_mul_of_nonneg_left (q199 P) (by norm_num : (0 : ℝ) ≤ (4780211/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q229 P) (by norm_num : (0 : ℝ) ≤ (357143/5000000)))
      (mul_le_mul_of_nonneg_left (q261 P key mark) (by norm_num : (0 : ℝ) ≤ (357143/5000000)))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q430 P key) (by norm_num : (0 : ℝ) ≤ (199563/10000000)))
      (mul_le_mul_of_nonneg_left (q432 P key) (by norm_num : (0 : ℝ) ≤ (199563/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q448 P key) (by norm_num : (0 : ℝ) ≤ (199563/10000000)))
      (mul_le_mul_of_nonneg_left (q455 P key) (by norm_num : (0 : ℝ) ≤ (199563/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q462 P key) (by norm_num : (0 : ℝ) ≤ (199563/10000000)))
      (mul_le_mul_of_nonneg_left (q469 P key) (by norm_num : (0 : ℝ) ≤ (199563/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q474 P key) (by norm_num : (0 : ℝ) ≤ (199563/10000000)))
      (mul_le_mul_of_nonneg_left (q481 P key) (by norm_num : (0 : ℝ) ≤ (199563/10000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q612 P) (by norm_num : (0 : ℝ) ≤ (2200081/10000000)))
      (mul_le_mul_of_nonneg_left (q620 P) (by norm_num : (0 : ℝ) ≤ (332243/2500000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q668 P) (by norm_num : (0 : ℝ) ≤ (3529053/10000000)))
      (mul_le_mul_of_nonneg_left (q716 P) (by norm_num : (0 : ℝ) ≤ (1092471/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q725 P) (by norm_num : (0 : ℝ) ≤ (134411/2000000)))
      (mul_le_mul_of_nonneg_left (q772 P) (by norm_num : (0 : ℝ) ≤ (3529053/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q840 P) (by norm_num : (0 : ℝ) ≤ (163/4000)))
      (add_le_add (mul_le_mul_of_nonneg_left (q888 P) (by norm_num : (0 : ℝ) ≤ (66379/2000000)))
      (mul_le_mul_of_nonneg_left (q896 P) (by norm_num : (0 : ℝ) ≤ (15121/2000000)))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q1157 P key mark) (by norm_num : (0 : ℝ) ≤ (892857/10000000)))
      (mul_le_mul_of_nonneg_left (q1235 P key mark) (by norm_num : (0 : ℝ) ≤ (347787/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q1241 P key mark) (by norm_num : (0 : ℝ) ≤ (286523/5000000)))
      (mul_le_mul_of_nonneg_left (q1300 P) (by norm_num : (0 : ℝ) ≤ (1836071/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper0 P) (by norm_num : (0 : ℝ) ≤ (1/350000000)))
      (mul_le_mul_of_nonneg_left (upper1 P) (by norm_num : (0 : ℝ) ≤ (3/70000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper2 P) (by norm_num : (0 : ℝ) ≤ (3/70000000)))
      (mul_le_mul_of_nonneg_left (upper3 P) (by norm_num : (0 : ℝ) ≤ (3/70000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower4 P) (by norm_num : (0 : ℝ) ≤ (1/70000000)))
      (mul_le_mul_of_nonneg_left (lower5 P) (by norm_num : (0 : ℝ) ≤ (1/70000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower6 P) (by norm_num : (0 : ℝ) ≤ (1/14000000)))
      (mul_le_mul_of_nonneg_left (lower7 P) (by norm_num : (0 : ℝ) ≤ (1/14000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper8 P) (by norm_num : (0 : ℝ) ≤ (1/14000000)))
      (mul_le_mul_of_nonneg_left (upper9 P) (by norm_num : (0 : ℝ) ≤ (1/14000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper10 P) (by norm_num : (0 : ℝ) ≤ (1/70000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (upper11 P) (by norm_num : (0 : ℝ) ≤ (1/70000000)))
      (mul_le_mul_of_nonneg_left (lower12 P) (by norm_num : (0 : ℝ) ≤ (3/70000000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower13 P) (by norm_num : (0 : ℝ) ≤ (3/70000000)))
      (mul_le_mul_of_nonneg_left (lower14 P) (by norm_num : (0 : ℝ) ≤ (1/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower15 P) (by norm_num : (0 : ℝ) ≤ (3/50000000)))
      (mul_le_mul_of_nonneg_left (upper16 P) (by norm_num : (0 : ℝ) ≤ (3/100000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower17 P) (by norm_num : (0 : ℝ) ≤ (3/200000000)))
      (mul_le_mul_of_nonneg_left (lower18 P) (by norm_num : (0 : ℝ) ≤ (9/250000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper19 P) (by norm_num : (0 : ℝ) ≤ (11/500000000)))
      (mul_le_mul_of_nonneg_left (upper20 P) (by norm_num : (0 : ℝ) ≤ (1/1000000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower21 P) (by norm_num : (0 : ℝ) ≤ (53/2000000000)))
      (mul_le_mul_of_nonneg_left (upper22 P) (by norm_num : (0 : ℝ) ≤ (1/1000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper25 P key) (by norm_num : (0 : ℝ) ≤ (32982933/625000000000000)))
      (mul_le_mul_of_nonneg_left (upper27 P key) (by norm_num : (0 : ℝ) ≤ (3441/156250000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper31 P key) (by norm_num : (0 : ℝ) ≤ (56373/2500000000000)))
      (mul_le_mul_of_nonneg_left (upper33 P key) (by norm_num : (0 : ℝ) ≤ (56373/2500000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper35 P key) (by norm_num : (0 : ℝ) ≤ (48873/2500000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (upper37 P key) (by norm_num : (0 : ℝ) ≤ (56373/2500000000000)))
      (mul_le_mul_of_nonneg_left (upper39 P key) (by norm_num : (0 : ℝ) ≤ (3441/156250000000))))))))))
  have th := t13 P
  linarith only [prices,th]

include key mark in
private theorem cap28 : (86189/100000)≤theta P marks 14 := by
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q0 P key mark) (by norm_num : (0 : ℝ) ≤ (2857143/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (q37 P) (by norm_num : (0 : ℝ) ≤ (4715173/10000000)))
      (mul_le_mul_of_nonneg_left (q53 P) (by norm_num : (0 : ℝ) ≤ (564933/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q69 P) (by norm_num : (0 : ℝ) ≤ (1234929/10000000)))
      (mul_le_mul_of_nonneg_left (q85 P) (by norm_num : (0 : ℝ) ≤ (366363/2000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q225 P) (by norm_num : (0 : ℝ) ≤ (4182193/10000000)))
      (mul_le_mul_of_nonneg_left (q257 P key mark) (by norm_num : (0 : ℝ) ≤ (35049/5000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q259 P key mark) (by norm_num : (0 : ℝ) ≤ (2322537/5000000)))
      (mul_le_mul_of_nonneg_left (q345 P key mark) (by norm_num : (0 : ℝ) ≤ (596887/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q430 P key) (by norm_num : (0 : ℝ) ≤ (108273/2500000)))
      (mul_le_mul_of_nonneg_left (q432 P key) (by norm_num : (0 : ℝ) ≤ (108273/2500000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q448 P key) (by norm_num : (0 : ℝ) ≤ (108273/2500000)))
      (mul_le_mul_of_nonneg_left (q455 P key) (by norm_num : (0 : ℝ) ≤ (108273/2500000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q462 P key) (by norm_num : (0 : ℝ) ≤ (108273/2500000)))
      (mul_le_mul_of_nonneg_left (q468 P key) (by norm_num : (0 : ℝ) ≤ (108273/2500000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q474 P key) (by norm_num : (0 : ℝ) ≤ (108273/2500000)))
      (add_le_add (mul_le_mul_of_nonneg_left (q481 P key) (by norm_num : (0 : ℝ) ≤ (108273/2500000)))
      (mul_le_mul_of_nonneg_left (q604 P) (by norm_num : (0 : ℝ) ≤ (59267/200000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q613 P) (by norm_num : (0 : ℝ) ≤ (586923/2500000)))
      (mul_le_mul_of_nonneg_left (q668 P) (by norm_num : (0 : ℝ) ≤ (1884919/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q669 P) (by norm_num : (0 : ℝ) ≤ (15191/78125)))
      (mul_le_mul_of_nonneg_left (q724 P) (by norm_num : (0 : ℝ) ≤ (182539/2000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q725 P) (by norm_num : (0 : ℝ) ≤ (128969/2500000)))
      (mul_le_mul_of_nonneg_left (q733 P) (by norm_num : (0 : ℝ) ≤ (2857143/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q797 P) (by norm_num : (0 : ℝ) ≤ (72403/312500)))
      (mul_le_mul_of_nonneg_left (q798 P) (by norm_num : (0 : ℝ) ≤ (540247/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q863 P) (by norm_num : (0 : ℝ) ≤ (408163/10000000)))
      (mul_le_mul_of_nonneg_left (q870 P) (by norm_num : (0 : ℝ) ≤ (127551/1250000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q879 P) (by norm_num : (0 : ℝ) ≤ (982263/10000000)))
      (mul_le_mul_of_nonneg_left (q880 P) (by norm_num : (0 : ℝ) ≤ (120371/10000000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q1146 P key mark) (by norm_num : (0 : ℝ) ≤ (3259369/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (q1300 P) (by norm_num : (0 : ℝ) ≤ 1))
      (mul_le_mul_of_nonneg_left (upper0 P) (by norm_num : (0 : ℝ) ≤ (1/17500000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper1 P) (by norm_num : (0 : ℝ) ≤ (1/17500000)))
      (mul_le_mul_of_nonneg_left (lower2 P) (by norm_num : (0 : ℝ) ≤ (3/70000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper3 P) (by norm_num : (0 : ℝ) ≤ (47/700000000)))
      (mul_le_mul_of_nonneg_left (lower4 P) (by norm_num : (0 : ℝ) ≤ (3/35000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper5 P) (by norm_num : (0 : ℝ) ≤ (1/70000000)))
      (mul_le_mul_of_nonneg_left (lower6 P) (by norm_num : (0 : ℝ) ≤ (1/35000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower7 P) (by norm_num : (0 : ℝ) ≤ (1/35000000)))
      (mul_le_mul_of_nonneg_left (upper8 P) (by norm_num : (0 : ℝ) ≤ (1/35000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper9 P) (by norm_num : (0 : ℝ) ≤ (1/35000000)))
      (mul_le_mul_of_nonneg_left (lower10 P) (by norm_num : (0 : ℝ) ≤ (1/70000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower11 P) (by norm_num : (0 : ℝ) ≤ (1/70000000)))
      (mul_le_mul_of_nonneg_left (upper12 P) (by norm_num : (0 : ℝ) ≤ (3/70000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper13 P) (by norm_num : (0 : ℝ) ≤ (3/70000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (upper14 P) (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (mul_le_mul_of_nonneg_left (upper15 P) (by norm_num : (0 : ℝ) ≤ (11/100000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper16 P) (by norm_num : (0 : ℝ) ≤ (31/1000000000)))
      (mul_le_mul_of_nonneg_left (lower17 P) (by norm_num : (0 : ℝ) ≤ (3/125000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper19 P) (by norm_num : (0 : ℝ) ≤ (1/40000000)))
      (mul_le_mul_of_nonneg_left (upper21 P) (by norm_num : (0 : ℝ) ≤ (9/100000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper22 P) (by norm_num : (0 : ℝ) ≤ (1/50000000)))
      (mul_le_mul_of_nonneg_left (lower25 P key) (by norm_num : (0 : ℝ) ≤ (340132627/5000000000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower27 P key) (by norm_num : (0 : ℝ) ≤ (1803/78125000000)))
      (mul_le_mul_of_nonneg_left (lower31 P key) (by norm_num : (0 : ℝ) ≤ (13467/625000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower33 P key) (by norm_num : (0 : ℝ) ≤ (13467/625000000000)))
      (mul_le_mul_of_nonneg_left (lower35 P key) (by norm_num : (0 : ℝ) ≤ (7671/312500000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower37 P key) (by norm_num : (0 : ℝ) ≤ (21553/1250000000000)))
      (mul_le_mul_of_nonneg_left (lower39 P key) (by norm_num : (0 : ℝ) ≤ (6587/312500000000)))))))))
  have th := t14 P
  linarith only [prices,th]

include key mark in
private theorem cap29 : theta P marks 14≤(92603/100000) := by
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q0 P key mark) (by norm_num : (0 : ℝ) ≤ (1150907/5000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (q23 P key mark) (by norm_num : (0 : ℝ) ≤ (174341/2500000)))
      (mul_le_mul_of_nonneg_left (q43 P) (by norm_num : (0 : ℝ) ≤ (149069/2500000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q45 P) (by norm_num : (0 : ℝ) ≤ (3159/312500)))
      (mul_le_mul_of_nonneg_left (q101 P) (by norm_num : (0 : ℝ) ≤ (412023/2000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q117 P) (by norm_num : (0 : ℝ) ≤ (412023/2000000)))
      (mul_le_mul_of_nonneg_left (q133 P) (by norm_num : (0 : ℝ) ≤ (412023/2000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q149 P) (by norm_num : (0 : ℝ) ≤ (412023/2000000)))
      (mul_le_mul_of_nonneg_left (q165 P) (by norm_num : (0 : ℝ) ≤ (412023/2000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q181 P) (by norm_num : (0 : ℝ) ≤ (412023/2000000)))
      (mul_le_mul_of_nonneg_left (q195 P) (by norm_num : (0 : ℝ) ≤ (1744343/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q211 P) (by norm_num : (0 : ℝ) ≤ (1965859/10000000)))
      (mul_le_mul_of_nonneg_left (q213 P) (by norm_num : (0 : ℝ) ≤ (1522827/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q427 P key) (by norm_num : (0 : ℝ) ≤ (90069/10000000)))
      (mul_le_mul_of_nonneg_left (q428 P key) (by norm_num : (0 : ℝ) ≤ (1879/80000)))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q432 P key) (by norm_num : (0 : ℝ) ≤ (20309/625000)))
      (mul_le_mul_of_nonneg_left (q448 P key) (by norm_num : (0 : ℝ) ≤ (20309/625000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q455 P key) (by norm_num : (0 : ℝ) ≤ (20309/625000)))
      (mul_le_mul_of_nonneg_left (q462 P key) (by norm_num : (0 : ℝ) ≤ (20309/625000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q469 P key) (by norm_num : (0 : ℝ) ≤ (20309/625000)))
      (mul_le_mul_of_nonneg_left (q476 P key) (by norm_num : (0 : ℝ) ≤ (20309/625000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q481 P key) (by norm_num : (0 : ℝ) ≤ (20309/625000)))
      (mul_le_mul_of_nonneg_left (q612 P) (by norm_num : (0 : ℝ) ≤ (161883/1250000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q613 P) (by norm_num : (0 : ℝ) ≤ (59671/10000000)))
      (mul_le_mul_of_nonneg_left (q621 P) (by norm_num : (0 : ℝ) ≤ (2165929/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q660 P) (by norm_num : (0 : ℝ) ≤ (15989/5000000)))
      (mul_le_mul_of_nonneg_left (q669 P) (by norm_num : (0 : ℝ) ≤ (2857143/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q716 P) (by norm_num : (0 : ℝ) ≤ (18057/62500)))
      (mul_le_mul_of_nonneg_left (q725 P) (by norm_num : (0 : ℝ) ≤ (1428571/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q772 P) (by norm_num : (0 : ℝ) ≤ (5746263/10000000)))
      (mul_le_mul_of_nonneg_left (q828 P) (by norm_num : (0 : ℝ) ≤ (5746263/10000000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q896 P) (by norm_num : (0 : ℝ) ≤ (663521/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (q1240 P key mark) (by norm_num : (0 : ℝ) ≤ (174341/1250000)))
      (mul_le_mul_of_nonneg_left (q1300 P) (by norm_num : (0 : ℝ) ≤ (663521/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper0 P) (by norm_num : (0 : ℝ) ≤ (3/70000000)))
      (mul_le_mul_of_nonneg_left (upper1 P) (by norm_num : (0 : ℝ) ≤ (3/70000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper2 P) (by norm_num : (0 : ℝ) ≤ (3/70000000)))
      (mul_le_mul_of_nonneg_left (upper3 P) (by norm_num : (0 : ℝ) ≤ (3/70000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower4 P) (by norm_num : (0 : ℝ) ≤ (1/70000000)))
      (mul_le_mul_of_nonneg_left (lower5 P) (by norm_num : (0 : ℝ) ≤ (1/70000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower6 P) (by norm_num : (0 : ℝ) ≤ (1/14000000)))
      (mul_le_mul_of_nonneg_left (lower7 P) (by norm_num : (0 : ℝ) ≤ (1/14000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper8 P) (by norm_num : (0 : ℝ) ≤ (1/14000000)))
      (mul_le_mul_of_nonneg_left (upper9 P) (by norm_num : (0 : ℝ) ≤ (1/14000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper10 P) (by norm_num : (0 : ℝ) ≤ (1/70000000)))
      (mul_le_mul_of_nonneg_left (upper11 P) (by norm_num : (0 : ℝ) ≤ (1/70000000)))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper12 P) (by norm_num : (0 : ℝ) ≤ (1/17500000)))
      (mul_le_mul_of_nonneg_left (upper13 P) (by norm_num : (0 : ℝ) ≤ (1/17500000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper16 P) (by norm_num : (0 : ℝ) ≤ (1/50000000)))
      (mul_le_mul_of_nonneg_left (lower17 P) (by norm_num : (0 : ℝ) ≤ (1/40000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower18 P) (by norm_num : (0 : ℝ) ≤ (3/100000000)))
      (mul_le_mul_of_nonneg_left (upper19 P) (by norm_num : (0 : ℝ) ≤ (1/50000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower20 P) (by norm_num : (0 : ℝ) ≤ (1/200000000)))
      (mul_le_mul_of_nonneg_left (upper21 P) (by norm_num : (0 : ℝ) ≤ (1/125000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper22 P) (by norm_num : (0 : ℝ) ≤ (1/50000000)))
      (mul_le_mul_of_nonneg_left (lower25 P key) (by norm_num : (0 : ℝ) ≤ (1567113/250000000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower27 P key) (by norm_num : (0 : ℝ) ≤ (1159/312500000000)))
      (mul_le_mul_of_nonneg_left (lower31 P key) (by norm_num : (0 : ℝ) ≤ (1111/156250000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower33 P key) (by norm_num : (0 : ℝ) ≤ (1111/156250000000)))
      (mul_le_mul_of_nonneg_left (lower35 P key) (by norm_num : (0 : ℝ) ≤ (4097/312500000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower37 P key) (by norm_num : (0 : ℝ) ≤ (6319/625000000000)))
      (mul_le_mul_of_nonneg_left (lower39 P key) (by norm_num : (0 : ℝ) ≤ (6319/625000000000)))))))))
  have th := t14 P
  linarith only [prices,th]

include key mark in
private theorem cap30 : (92281/100000)≤theta P marks 15 := by
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q0 P key mark) (by norm_num : (0 : ℝ) ≤ (2562111/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (q17 P key mark) (by norm_num : (0 : ℝ) ≤ (2563163/10000000)))
      (mul_le_mul_of_nonneg_left (q41 P) (by norm_num : (0 : ℝ) ≤ (2563163/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q83 P) (by norm_num : (0 : ℝ) ≤ (4090813/10000000)))
      (mul_le_mul_of_nonneg_left (q85 P) (by norm_num : (0 : ℝ) ≤ (39143/500000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q101 P) (by norm_num : (0 : ℝ) ≤ (2033421/10000000)))
      (mul_le_mul_of_nonneg_left (q117 P) (by norm_num : (0 : ℝ) ≤ (2033421/10000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q273 P key mark) (by norm_num : (0 : ℝ) ≤ (2563163/10000000)))
      (mul_le_mul_of_nonneg_left (q343 P key mark) (by norm_num : (0 : ℝ) ≤ (1482009/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q430 P key) (by norm_num : (0 : ℝ) ≤ (193179/5000000)))
      (mul_le_mul_of_nonneg_left (q431 P key) (by norm_num : (0 : ℝ) ≤ (193179/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q447 P key) (by norm_num : (0 : ℝ) ≤ (193179/5000000)))
      (mul_le_mul_of_nonneg_left (q455 P key) (by norm_num : (0 : ℝ) ≤ (193179/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q462 P key) (by norm_num : (0 : ℝ) ≤ (193179/5000000)))
      (mul_le_mul_of_nonneg_left (q469 P key) (by norm_num : (0 : ℝ) ≤ (193179/5000000)))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q475 P key) (by norm_num : (0 : ℝ) ≤ (193179/5000000)))
      (mul_le_mul_of_nonneg_left (q481 P key) (by norm_num : (0 : ℝ) ≤ (193179/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q605 P) (by norm_num : (0 : ℝ) ≤ (2765271/10000000)))
      (mul_le_mul_of_nonneg_left (q606 P) (by norm_num : (0 : ℝ) ≤ (31459/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q660 P) (by norm_num : (0 : ℝ) ≤ (1647443/10000000)))
      (mul_le_mul_of_nonneg_left (q669 P) (by norm_num : (0 : ℝ) ≤ (1296213/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q724 P) (by norm_num : (0 : ℝ) ≤ (2857143/10000000)))
      (mul_le_mul_of_nonneg_left (q725 P) (by norm_num : (0 : ℝ) ≤ (1428571/10000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q733 P) (by norm_num : (0 : ℝ) ≤ (111801/2000000)))
      (mul_le_mul_of_nonneg_left (q789 P) (by norm_num : (0 : ℝ) ≤ (854037/2500000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q854 P) (by norm_num : (0 : ℝ) ≤ (838507/10000000)))
      (mul_le_mul_of_nonneg_left (q861 P) (by norm_num : (0 : ℝ) ≤ (663739/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q862 P) (by norm_num : (0 : ℝ) ≤ (48533/1000000)))
      (mul_le_mul_of_nonneg_left (q881 P) (by norm_num : (0 : ℝ) ≤ (111801/2000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q1015 P key mark) (by norm_num : (0 : ℝ) ≤ (86127/1250000)))
      (mul_le_mul_of_nonneg_left (q1146 P key mark) (by norm_num : (0 : ℝ) ≤ (1000139/5000000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q1152 P key mark) (by norm_num : (0 : ℝ) ≤ (329871/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (q1183 P key mark) (by norm_num : (0 : ℝ) ≤ (584087/10000000)))
      (mul_le_mul_of_nonneg_left (q1300 P) (by norm_num : (0 : ℝ) ≤ (2111801/2000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper0 P) (by norm_num : (0 : ℝ) ≤ (1/17500000)))
      (mul_le_mul_of_nonneg_left (upper1 P) (by norm_num : (0 : ℝ) ≤ (1/17500000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper2 P) (by norm_num : (0 : ℝ) ≤ (1/17500000)))
      (mul_le_mul_of_nonneg_left (lower3 P) (by norm_num : (0 : ℝ) ≤ (23/700000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper4 P) (by norm_num : (0 : ℝ) ≤ (9/140000000)))
      (mul_le_mul_of_nonneg_left (upper5 P) (by norm_num : (0 : ℝ) ≤ (1/70000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper6 P) (by norm_num : (0 : ℝ) ≤ (1/14000000)))
      (mul_le_mul_of_nonneg_left (upper7 P) (by norm_num : (0 : ℝ) ≤ (1/14000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper8 P) (by norm_num : (0 : ℝ) ≤ (1/35000000)))
      (mul_le_mul_of_nonneg_left (upper9 P) (by norm_num : (0 : ℝ) ≤ (1/35000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower10 P) (by norm_num : (0 : ℝ) ≤ (1/70000000)))
      (mul_le_mul_of_nonneg_left (lower11 P) (by norm_num : (0 : ℝ) ≤ (1/70000000)))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper12 P) (by norm_num : (0 : ℝ) ≤ (3/70000000)))
      (mul_le_mul_of_nonneg_left (upper13 P) (by norm_num : (0 : ℝ) ≤ (3/70000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper15 P) (by norm_num : (0 : ℝ) ≤ (3/50000000)))
      (mul_le_mul_of_nonneg_left (upper16 P) (by norm_num : (0 : ℝ) ≤ (3/200000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper17 P) (by norm_num : (0 : ℝ) ≤ (1/40000000)))
      (mul_le_mul_of_nonneg_left (upper18 P) (by norm_num : (0 : ℝ) ≤ (43/1000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper19 P) (by norm_num : (0 : ℝ) ≤ (1/40000000)))
      (mul_le_mul_of_nonneg_left (upper21 P) (by norm_num : (0 : ℝ) ≤ (1/20000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper22 P) (by norm_num : (0 : ℝ) ≤ (1/200000000)))
      (mul_le_mul_of_nonneg_left (lower25 P key) (by norm_num : (0 : ℝ) ≤ (31345733/625000000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower27 P key) (by norm_num : (0 : ℝ) ≤ (64311/5000000000000)))
      (mul_le_mul_of_nonneg_left (lower31 P key) (by norm_num : (0 : ℝ) ≤ (50119/2500000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower33 P key) (by norm_num : (0 : ℝ) ≤ (31341/1250000000000)))
      (mul_le_mul_of_nonneg_left (lower35 P key) (by norm_num : (0 : ℝ) ≤ (31341/1250000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower37 P key) (by norm_num : (0 : ℝ) ≤ (27591/1250000000000)))
      (mul_le_mul_of_nonneg_left (lower39 P key) (by norm_num : (0 : ℝ) ≤ (55119/2500000000000)))))))))
  have th := t15 P
  linarith only [prices,th]

include key mark in
private theorem cap31 : theta P marks 15≤(999/1000) := by
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q0 P key mark) (by norm_num : (0 : ℝ) ≤ (7503/31250)))
      (add_le_add (mul_le_mul_of_nonneg_left (q19 P key mark) (by norm_num : (0 : ℝ) ≤ (644357/10000000)))
      (mul_le_mul_of_nonneg_left (q47 P) (by norm_num : (0 : ℝ) ≤ (644357/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q103 P) (by norm_num : (0 : ℝ) ≤ (28819/1250000)))
      (mul_le_mul_of_nonneg_left (q119 P) (by norm_num : (0 : ℝ) ≤ (28819/1250000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q133 P) (by norm_num : (0 : ℝ) ≤ (1543847/5000000)))
      (mul_le_mul_of_nonneg_left (q149 P) (by norm_num : (0 : ℝ) ≤ (1543847/5000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q165 P) (by norm_num : (0 : ℝ) ≤ (1543847/5000000)))
      (mul_le_mul_of_nonneg_left (q181 P) (by norm_num : (0 : ℝ) ≤ (1543847/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q195 P) (by norm_num : (0 : ℝ) ≤ (2258133/5000000)))
      (mul_le_mul_of_nonneg_left (q211 P) (by norm_num : (0 : ℝ) ≤ (23457/250000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q213 P) (by norm_num : (0 : ℝ) ≤ (1788993/5000000)))
      (mul_le_mul_of_nonneg_left (q227 P) (by norm_num : (0 : ℝ) ≤ 1)))
      (add_le_add (mul_le_mul_of_nonneg_left (q428 P key) (by norm_num : (0 : ℝ) ≤ (62437/2500000)))
      (mul_le_mul_of_nonneg_left (q431 P key) (by norm_num : (0 : ℝ) ≤ (62437/2500000)))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q448 P key) (by norm_num : (0 : ℝ) ≤ (62437/2500000)))
      (mul_le_mul_of_nonneg_left (q455 P key) (by norm_num : (0 : ℝ) ≤ (62437/2500000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q462 P key) (by norm_num : (0 : ℝ) ≤ (62437/2500000)))
      (mul_le_mul_of_nonneg_left (q469 P key) (by norm_num : (0 : ℝ) ≤ (62437/2500000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q476 P key) (by norm_num : (0 : ℝ) ≤ (62437/2500000)))
      (mul_le_mul_of_nonneg_left (q481 P key) (by norm_num : (0 : ℝ) ≤ (62437/2500000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q612 P) (by norm_num : (0 : ℝ) ≤ (1291/250000)))
      (mul_le_mul_of_nonneg_left (q620 P) (by norm_num : (0 : ℝ) ≤ (1968833/10000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q621 P) (by norm_num : (0 : ℝ) ≤ (59901/500000)))
      (mul_le_mul_of_nonneg_left (q668 P) (by norm_num : (0 : ℝ) ≤ (2122567/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q676 P) (by norm_num : (0 : ℝ) ≤ (171379/10000000)))
      (mul_le_mul_of_nonneg_left (q716 P) (by norm_num : (0 : ℝ) ≤ (155937/1000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q725 P) (by norm_num : (0 : ℝ) ≤ (1428571/10000000)))
      (mul_le_mul_of_nonneg_left (q772 P) (by norm_num : (0 : ℝ) ≤ (4416513/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q828 P) (by norm_num : (0 : ℝ) ≤ (4416513/10000000)))
      (mul_le_mul_of_nonneg_left (q881 P) (by norm_num : (0 : ℝ) ≤ (7227/200000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q1235 P key mark) (by norm_num : (0 : ℝ) ≤ (11929/500000)))
      (add_le_add (mul_le_mul_of_nonneg_left (q1240 P key mark) (by norm_num : (0 : ℝ) ≤ (181397/2000000)))
      (mul_le_mul_of_nonneg_left (q1300 P) (by norm_num : (0 : ℝ) ≤ (7227/200000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower0 P) (by norm_num : (0 : ℝ) ≤ (1/140000000)))
      (mul_le_mul_of_nonneg_left (lower1 P) (by norm_num : (0 : ℝ) ≤ (1/17500000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower2 P) (by norm_num : (0 : ℝ) ≤ (1/17500000)))
      (mul_le_mul_of_nonneg_left (lower3 P) (by norm_num : (0 : ℝ) ≤ (1/140000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower4 P) (by norm_num : (0 : ℝ) ≤ (1/70000000)))
      (mul_le_mul_of_nonneg_left (lower5 P) (by norm_num : (0 : ℝ) ≤ (1/70000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower6 P) (by norm_num : (0 : ℝ) ≤ (1/14000000)))
      (mul_le_mul_of_nonneg_left (lower7 P) (by norm_num : (0 : ℝ) ≤ (1/14000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper8 P) (by norm_num : (0 : ℝ) ≤ (1/14000000)))
      (mul_le_mul_of_nonneg_left (upper9 P) (by norm_num : (0 : ℝ) ≤ (1/14000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper10 P) (by norm_num : (0 : ℝ) ≤ (1/70000000)))
      (mul_le_mul_of_nonneg_left (upper11 P) (by norm_num : (0 : ℝ) ≤ (1/70000000)))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower12 P) (by norm_num : (0 : ℝ) ≤ (3/70000000)))
      (mul_le_mul_of_nonneg_left (lower13 P) (by norm_num : (0 : ℝ) ≤ (3/70000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper16 P) (by norm_num : (0 : ℝ) ≤ (669291/200000000)))
      (mul_le_mul_of_nonneg_left (upper17 P) (by norm_num : (0 : ℝ) ≤ (1/40000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower18 P) (by norm_num : (0 : ℝ) ≤ (1/200000000)))
      (mul_le_mul_of_nonneg_left (upper19 P) (by norm_num : (0 : ℝ) ≤ (13/250000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper20 P) (by norm_num : (0 : ℝ) ≤ (27/1000000000)))
      (mul_le_mul_of_nonneg_left (upper21 P) (by norm_num : (0 : ℝ) ≤ (9/1000000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper22 P) (by norm_num : (0 : ℝ) ≤ (1/200000000)))
      (mul_le_mul_of_nonneg_left (upper25 P key) (by norm_num : (0 : ℝ) ≤ (867521/100000000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower27 P key) (by norm_num : (0 : ℝ) ≤ (9033/2500000000000)))
      (mul_le_mul_of_nonneg_left (upper31 P key) (by norm_num : (0 : ℝ) ≤ (2501/312500000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper33 P key) (by norm_num : (0 : ℝ) ≤ (2501/312500000000)))
      (mul_le_mul_of_nonneg_left (upper35 P key) (by norm_num : (0 : ℝ) ≤ (3127/625000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper37 P key) (by norm_num : (0 : ℝ) ≤ (2501/312500000000)))
      (mul_le_mul_of_nonneg_left (upper39 P key) (by norm_num : (0 : ℝ) ≤ (2501/312500000000)))))))))
  have th := t15 P
  linarith only [prices,th]

include key mark in
theorem bounds :
    (-99/3125)≤theta P marks 0 ∧ theta P marks 0≤(188/3125) ∧
    (-1247/100000)≤theta P marks 1 ∧ theta P marks 1≤(9471/100000) ∧
    (5663/100000)≤theta P marks 2 ∧ theta P marks 2≤(13613/100000) ∧
    (2593/20000)≤theta P marks 3 ∧ theta P marks 3≤(3969/20000) ∧
    (9533/50000)≤theta P marks 4 ∧ theta P marks 4≤(6651/25000) ∧
    (5191/20000)≤theta P marks 5 ∧ theta P marks 5≤(32963/100000) ∧
    (16261/50000)≤theta P marks 6 ∧ theta P marks 6≤(39869/100000) ∧
    (4931/12500)≤theta P marks 7 ∧ theta P marks 7≤(23177/50000) ∧
    (46023/100000)≤theta P marks 8 ∧ theta P marks 8≤(53173/100000) ∧
    (52873/100000)≤theta P marks 9 ∧ theta P marks 9≤(59691/100000) ∧
    (59467/100000)≤theta P marks 10 ∧ theta P marks 10≤(66483/100000) ∧
    (33149/50000)≤theta P marks 11 ∧ theta P marks 11≤(1821/2500) ∧
    (72863/100000)≤theta P marks 12 ∧ theta P marks 12≤(79617/100000) ∧
    (79661/100000)≤theta P marks 13 ∧ theta P marks 13≤(5379/6250) ∧
    (86189/100000)≤theta P marks 14 ∧ theta P marks 14≤(92603/100000) ∧
    (92281/100000)≤theta P marks 15 ∧ theta P marks 15≤(999/1000) :=
  ⟨cap0 P key mark, cap1 P key mark, cap2 P key mark, cap3 P key mark, cap4 P key mark, cap5 P key mark, cap6 P key mark, cap7 P key mark, cap8 P key mark, cap9 P key mark, cap10 P key mark, cap11 P key mark, cap12 P key mark, cap13 P key mark, cap14 P key mark, cap15 P key mark, cap16 P key mark, cap17 P key mark, cap18 P key mark, cap19 P key mark, cap20 P key mark, cap21 P key mark, cap22 P key mark, cap23 P key mark, cap24 P key mark, cap25 P key mark, cap26 P key mark, cap27 P key mark, cap28 P key mark, cap29 P key mark, cap30 P key mark, cap31 P key mark⟩

def window : Fin 16 → ℚ × ℚ := (fun k => match k.val with
  | 0 => ((-99/3125),(188/3125))
  | 1 => ((-1247/100000),(9471/100000))
  | 2 => ((5663/100000),(13613/100000))
  | 3 => ((2593/20000),(3969/20000))
  | 4 => ((9533/50000),(6651/25000))
  | 5 => ((5191/20000),(32963/100000))
  | 6 => ((16261/50000),(39869/100000))
  | 7 => ((4931/12500),(23177/50000))
  | 8 => ((46023/100000),(53173/100000))
  | 9 => ((52873/100000),(59691/100000))
  | 10 => ((59467/100000),(66483/100000))
  | 11 => ((33149/50000),(1821/2500))
  | 12 => ((72863/100000),(79617/100000))
  | 13 => ((79661/100000),(5379/6250))
  | 14 => ((86189/100000),(92603/100000))
  | _ => ((92281/100000),(999/1000)))

include key mark in
theorem physical (h : Fin 16) :
    theta P marks h.val∈Set.Icc ((window h).1:ℝ) ((window h).2:ℝ) := by
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31⟩ := bounds P key mark
  fin_cases h
  · change theta P marks 0∈Set.Icc (((-99/3125) : ℚ) : ℝ) (((188/3125) : ℚ) : ℝ)
    push_cast
    exact ⟨a0,a1⟩
  · change theta P marks 1∈Set.Icc (((-1247/100000) : ℚ) : ℝ) (((9471/100000) : ℚ) : ℝ)
    push_cast
    exact ⟨a2,a3⟩
  · change theta P marks 2∈Set.Icc (((5663/100000) : ℚ) : ℝ) (((13613/100000) : ℚ) : ℝ)
    push_cast
    exact ⟨a4,a5⟩
  · change theta P marks 3∈Set.Icc (((2593/20000) : ℚ) : ℝ) (((3969/20000) : ℚ) : ℝ)
    push_cast
    exact ⟨a6,a7⟩
  · change theta P marks 4∈Set.Icc (((9533/50000) : ℚ) : ℝ) (((6651/25000) : ℚ) : ℝ)
    push_cast
    exact ⟨a8,a9⟩
  · change theta P marks 5∈Set.Icc (((5191/20000) : ℚ) : ℝ) (((32963/100000) : ℚ) : ℝ)
    push_cast
    exact ⟨a10,a11⟩
  · change theta P marks 6∈Set.Icc (((16261/50000) : ℚ) : ℝ) (((39869/100000) : ℚ) : ℝ)
    push_cast
    exact ⟨a12,a13⟩
  · change theta P marks 7∈Set.Icc (((4931/12500) : ℚ) : ℝ) (((23177/50000) : ℚ) : ℝ)
    push_cast
    exact ⟨a14,a15⟩
  · change theta P marks 8∈Set.Icc (((46023/100000) : ℚ) : ℝ) (((53173/100000) : ℚ) : ℝ)
    push_cast
    exact ⟨a16,a17⟩
  · change theta P marks 9∈Set.Icc (((52873/100000) : ℚ) : ℝ) (((59691/100000) : ℚ) : ℝ)
    push_cast
    exact ⟨a18,a19⟩
  · change theta P marks 10∈Set.Icc (((59467/100000) : ℚ) : ℝ) (((66483/100000) : ℚ) : ℝ)
    push_cast
    exact ⟨a20,a21⟩
  · change theta P marks 11∈Set.Icc (((33149/50000) : ℚ) : ℝ) (((1821/2500) : ℚ) : ℝ)
    push_cast
    exact ⟨a22,a23⟩
  · change theta P marks 12∈Set.Icc (((72863/100000) : ℚ) : ℝ) (((79617/100000) : ℚ) : ℝ)
    push_cast
    exact ⟨a24,a25⟩
  · change theta P marks 13∈Set.Icc (((79661/100000) : ℚ) : ℝ) (((5379/6250) : ℚ) : ℝ)
    push_cast
    exact ⟨a26,a27⟩
  · change theta P marks 14∈Set.Icc (((86189/100000) : ℚ) : ℝ) (((92603/100000) : ℚ) : ℝ)
    push_cast
    exact ⟨a28,a29⟩
  · change theta P marks 15∈Set.Icc (((92281/100000) : ℚ) : ℝ) (((999/1000) : ℚ) : ℝ)
    push_cast
    exact ⟨a30,a31⟩

end DiskCovering.N25.Lower.B16.Plane.Entrance.Block002
