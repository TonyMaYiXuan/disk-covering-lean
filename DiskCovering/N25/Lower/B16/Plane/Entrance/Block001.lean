module

public import DiskCovering.N25.Lower.B16.Plane.Faces
public import DiskCovering.N25.Lower.B16.Plane.Chord.Block000

@[expose] public section

namespace DiskCovering.N25.Lower.B16.Plane.Entrance.Block001

theorem actual_check : ((fun l : List (ℚ × ℚ) => l.all (fun b => decide (b.1<b.2 ∧ b.2-b.1<1/4)))) ([((-59/3125),(173/3125)), ((-201/100000),(2407/20000)), ((5663/100000),(19337/100000)), ((2593/20000),(25201/100000)), ((2433/12500),(3361/12500)), ((26091/100000),(15911/50000)), ((32747/100000),(243/625)), ((9887/25000),(11357/25000)), ((46117/100000),(2089/4000)), ((52899/100000),(58761/100000)), ((59411/100000),(65589/100000)), ((66239/100000),(72101/100000)), ((2911/4000),(78883/100000)), ((19893/25000),(21363/25000)), ((2153/2500),(92253/100000)), ((46589/50000),(98909/100000))]) = true := by
  decide +kernel

open DiskCovering.N25.Lower.Classification Classification.B16CandidateSource
open scoped BigOperators

variable {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    (P : CatalogPlacement C hB) (key : P.row=20) (mark : P.repeats=∅)

include key mark in
private theorem profile : P.Profile [0] none := by
  refine ⟨?_,mark⟩
  intro i hi
  change DiskCovering.N25.Lower.B16.Roles.ear P.row i
  rw [key]
  fin_cases i <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hi <;> first | contradiction | (dsimp only [DiskCovering.N25.Lower.B16.Roles.ear, DiskCovering.N25.Lower.B16.Roles.faces]; decide +kernel)

include key mark in
private theorem ear_mem_0 : P.Ear 0 := (profile P key mark).1 0 (by decide)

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
private theorem q0 : (-1*P.arc 0 + -1*P.arc 1 + -1*P.arc 2 + -1*P.arc 3 + -1*P.arc 4 + -1*P.arc 5 + -1*P.arc 6 + -1*P.arc 7) ≤ (-120331/312500) := by
  have domain := profile P key mark
  have h : - (P.arc 0 + P.arc 1 + P.arc 2 + P.arc 3 + P.arc 4 + P.arc 5 + P.arc 6 + P.arc 7) ≤ (-120331/312500) := by
    have original := P.all_arc_budget domain.2
    simp only [Fin.sum_univ_eight] at original
    linarith only [original]
  linarith only [h]

private theorem q5 : (1*P.X 0 + (21/100)*P.arc 0) ≤ (80157/1000000) := by
  have h : P.X 0+(((21/50) : ℚ) : ℝ)/2*P.arc 0 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 0 true
  push_cast at h
  linarith only [h]

private theorem q19 : (1*P.Y 0 + (1/10)*P.arc 0) ≤ (76823/1000000) := by
  have h : P.Y 0+(((1/5) : ℚ) : ℝ)/2*P.arc 0 ≤ (((76823/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 1 rfl 0 false
  push_cast at h
  linarith only [h]

private theorem q21 : (1*P.Y 0 + (21/100)*P.arc 0) ≤ (80157/1000000) := by
  have h : P.Y 0+(((21/50) : ℚ) : ℝ)/2*P.arc 0 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 0 false
  push_cast at h
  linarith only [h]

private theorem q23 : (1*P.Y 0 + (13/40)*P.arc 0) ≤ (171299/2000000) := by
  have h : P.Y 0+(((13/20) : ℚ) : ℝ)/2*P.arc 0 ≤ (((171299/1000000) : ℚ) : ℝ)/2 := by
    exact P.half_price 3 rfl 0 false
  push_cast at h
  linarith only [h]

private theorem q25 : (1*P.Y 0 + (1/2)*P.arc 0) ≤ (96421/1000000) := by
  have h : P.Y 0+((1 : ℚ) : ℝ)/2*P.arc 0 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 0 false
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

private theorem q69 : (1*P.X 2 + (21/100)*P.arc 2) ≤ (80157/1000000) := by
  have h : P.X 2+(((21/50) : ℚ) : ℝ)/2*P.arc 2 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 2 true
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

private theorem q233 : (1*P.X 7 + (1/2)*P.arc 7) ≤ (96421/1000000) := by
  have h : P.X 7+((1 : ℚ) : ℝ)/2*P.arc 7 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 7 true
  push_cast at h
  linarith only [h]

private theorem q235 : (1*P.X 7 + (3/4)*P.arc 7) ≤ (7123/62500) := by
  have h : P.X 7+(((3/2) : ℚ) : ℝ)/2*P.arc 7 ≤ (((7123/31250) : ℚ) : ℝ)/2 := by
    exact P.half_price 5 rfl 7 true
  push_cast at h
  linarith only [h]

private theorem q245 : (1*P.Y 7 + (21/100)*P.arc 7) ≤ (80157/1000000) := by
  have h : P.Y 7+(((21/50) : ℚ) : ℝ)/2*P.arc 7 ≤ (((80157/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 2 rfl 7 false
  push_cast at h
  linarith only [h]

include key mark in
private theorem q315 : (1*P.X 0 + 1*P.Y 0 + 1*P.X 1 + 1*P.Y 1 + 1*P.X 2 + 1*P.Y 7 + (3/4)*P.arc 2 + (3/4)*P.arc 7) ≤ (49609/125000) := by
  have ear0 := ear_mem_0 P key mark
  have h : (P.Y 7+(P.X 0+P.Y 0+(P.X 1+P.Y 1))-(-P.X 2))+(((3/2) : ℚ) : ℝ)/2*(P.arc 7+P.arc 2) ≤ (((49609/125000) : ℚ) : ℝ) := by
    exact P.short_price 21 0 ear0 true false true rfl
  push_cast at h
  linarith only [h]

include key in
private theorem q395 : ((132629/250000)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2 + -1*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 0 2) ≤ (64623/500000) := by
  have tr02 := tri_0_2 P key
  have h := DiskCovering.N25.Lower.B16.Plane.Faces.sine_price P 3 tr02.2
  change (((132629/250000) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2-((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 0 2≤(((64623/500000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

include key in
private theorem q396 : ((145959/200000)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2 + -1*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 0 2) ≤ (30039/100000) := by
  have tr02 := tri_0_2 P key
  have h := DiskCovering.N25.Lower.B16.Plane.Faces.sine_price P 4 tr02.2
  change (((145959/200000) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2-((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 0 2≤(((30039/100000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

include key in
private theorem q397 : ((125257/125000)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2 + -1*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 0 2) ≤ (553271/1000000) := by
  have tr02 := tri_0_2 P key
  have h := DiskCovering.N25.Lower.B16.Plane.Faces.sine_price P 5 tr02.2
  change (((125257/125000) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2-((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 0 2≤(((553271/1000000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

include key in
private theorem q398 : ((55393/40000)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2 + -1*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 0 2) ≤ (7387/8000) := by
  have tr02 := tri_0_2 P key
  have h := DiskCovering.N25.Lower.B16.Plane.Faces.sine_price P 6 tr02.2
  change (((55393/40000) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2-((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 0 2≤(((7387/8000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

include key in
private theorem q400 : ((5743/15625)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 7 + -1*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 0 7) ≤ (1711/100000) := by
  have tr07 := tri_0_7 P key
  have h := DiskCovering.N25.Lower.B16.Plane.Faces.sine_price P 1 tr07.2
  change (((5743/15625) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 7-((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 0 7≤(((1711/100000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

include key in
private theorem q401 : ((222861/500000)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 7 + -1*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 0 7) ≤ (6519/100000) := by
  have tr07 := tri_0_7 P key
  have h := DiskCovering.N25.Lower.B16.Plane.Faces.sine_price P 2 tr07.2
  change (((222861/500000) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 7-((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 0 7≤(((6519/100000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

include key in
private theorem q402 : ((132629/250000)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 7 + -1*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 0 7) ≤ (64623/500000) := by
  have tr07 := tri_0_7 P key
  have h := DiskCovering.N25.Lower.B16.Plane.Faces.sine_price P 3 tr07.2
  change (((132629/250000) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 7-((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 0 7≤(((64623/500000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

include key in
private theorem q414 : ((5743/15625)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 2 3 + -1*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 2 3) ≤ (1711/100000) := by
  have tr23 := tri_2_3 P key
  have h := DiskCovering.N25.Lower.B16.Plane.Faces.sine_price P 1 tr23.2
  change (((5743/15625) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 2 3-((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 2 3≤(((1711/100000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

include key in
private theorem q415 : ((222861/500000)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 2 3 + -1*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 2 3) ≤ (6519/100000) := by
  have tr23 := tri_2_3 P key
  have h := DiskCovering.N25.Lower.B16.Plane.Faces.sine_price P 2 tr23.2
  change (((222861/500000) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 2 3-((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 2 3≤(((6519/100000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

include key in
private theorem q416 : ((132629/250000)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 2 3 + -1*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 2 3) ≤ (64623/500000) := by
  have tr23 := tri_2_3 P key
  have h := DiskCovering.N25.Lower.B16.Plane.Faces.sine_price P 3 tr23.2
  change (((132629/250000) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 2 3-((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 2 3≤(((64623/500000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

include key in
private theorem q421 : ((5743/15625)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 3 4 + -1*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 3 4) ≤ (1711/100000) := by
  have tr34 := tri_3_4 P key
  have h := DiskCovering.N25.Lower.B16.Plane.Faces.sine_price P 1 tr34.2
  change (((5743/15625) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 3 4-((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 3 4≤(((1711/100000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

include key in
private theorem q422 : ((222861/500000)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 3 4 + -1*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 3 4) ≤ (6519/100000) := by
  have tr34 := tri_3_4 P key
  have h := DiskCovering.N25.Lower.B16.Plane.Faces.sine_price P 2 tr34.2
  change (((222861/500000) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 3 4-((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 3 4≤(((6519/100000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

include key in
private theorem q423 : ((132629/250000)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 3 4 + -1*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 3 4) ≤ (64623/500000) := by
  have tr34 := tri_3_4 P key
  have h := DiskCovering.N25.Lower.B16.Plane.Faces.sine_price P 3 tr34.2
  change (((132629/250000) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 3 4-((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 3 4≤(((64623/500000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

include key in
private theorem q428 : ((5743/15625)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 4 5 + -1*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 4 5) ≤ (1711/100000) := by
  have tr45 := tri_4_5 P key
  have h := DiskCovering.N25.Lower.B16.Plane.Faces.sine_price P 1 tr45.2
  change (((5743/15625) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 4 5-((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 4 5≤(((1711/100000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

include key in
private theorem q429 : ((222861/500000)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 4 5 + -1*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 4 5) ≤ (6519/100000) := by
  have tr45 := tri_4_5 P key
  have h := DiskCovering.N25.Lower.B16.Plane.Faces.sine_price P 2 tr45.2
  change (((222861/500000) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 4 5-((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 4 5≤(((6519/100000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

include key in
private theorem q430 : ((132629/250000)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 4 5 + -1*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 4 5) ≤ (64623/500000) := by
  have tr45 := tri_4_5 P key
  have h := DiskCovering.N25.Lower.B16.Plane.Faces.sine_price P 3 tr45.2
  change (((132629/250000) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 4 5-((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 4 5≤(((64623/500000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

include key in
private theorem q435 : ((5743/15625)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 5 6 + -1*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 5 6) ≤ (1711/100000) := by
  have tr56 := tri_5_6 P key
  have h := DiskCovering.N25.Lower.B16.Plane.Faces.sine_price P 1 tr56.2
  change (((5743/15625) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 5 6-((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 5 6≤(((1711/100000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

include key in
private theorem q436 : ((222861/500000)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 5 6 + -1*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 5 6) ≤ (6519/100000) := by
  have tr56 := tri_5_6 P key
  have h := DiskCovering.N25.Lower.B16.Plane.Faces.sine_price P 2 tr56.2
  change (((222861/500000) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 5 6-((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 5 6≤(((6519/100000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

include key in
private theorem q437 : ((132629/250000)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 5 6 + -1*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 5 6) ≤ (64623/500000) := by
  have tr56 := tri_5_6 P key
  have h := DiskCovering.N25.Lower.B16.Plane.Faces.sine_price P 3 tr56.2
  change (((132629/250000) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 5 6-((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 5 6≤(((64623/500000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

include key in
private theorem q442 : ((5743/15625)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 6 7 + -1*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 6 7) ≤ (1711/100000) := by
  have tr67 := tri_6_7 P key
  have h := DiskCovering.N25.Lower.B16.Plane.Faces.sine_price P 1 tr67.2
  change (((5743/15625) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 6 7-((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 6 7≤(((1711/100000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

include key in
private theorem q443 : ((222861/500000)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 6 7 + -1*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 6 7) ≤ (6519/100000) := by
  have tr67 := tri_6_7 P key
  have h := DiskCovering.N25.Lower.B16.Plane.Faces.sine_price P 2 tr67.2
  change (((222861/500000) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 6 7-((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 6 7≤(((6519/100000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

include key in
private theorem q444 : ((132629/250000)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 6 7 + -1*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 6 7) ≤ (64623/500000) := by
  have tr67 := tri_6_7 P key
  have h := DiskCovering.N25.Lower.B16.Plane.Faces.sine_price P 3 tr67.2
  change (((132629/250000) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 6 7-((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 6 7≤(((64623/500000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

include key in
private theorem q449 : (1*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 0 2 + 1*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 0 7 + 1*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 2 3 + 1*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 3 4 + 1*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 4 5 + 1*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 5 6 + 1*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 6 7) ≤ 2 := by
  have rim := rim_bound P key
  linarith only [rim]

private theorem q572 : (1*P.X 2 + 1*P.Y 2 + (1/4)*P.arc 2 + (-3/100)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 2 3) ≤ (129893/1000000) := by
  have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 3 2
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
  change P.X 2+P.Y 2+(((1/4) : ℚ) : ℝ)*P.arc 2-(((3/100) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 2 3≤(((129893/1000000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

private theorem q573 : (1*P.X 2 + 1*P.Y 2 + (1/4)*P.arc 2 + (-3/50)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 2 3) ≤ (105431/1000000) := by
  have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 4 2
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
  change P.X 2+P.Y 2+(((1/4) : ℚ) : ℝ)*P.arc 2-(((3/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 2 3≤(((105431/1000000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

private theorem q574 : (1*P.X 2 + 1*P.Y 2 + (1/4)*P.arc 2 + (-1/10)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 2 3) ≤ (38031/500000) := by
  have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 5 2
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
  change P.X 2+P.Y 2+(((1/4) : ℚ) : ℝ)*P.arc 2-(((1/10) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 2 3≤(((38031/500000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

private theorem q575 : (1*P.X 2 + 1*P.Y 2 + (1/4)*P.arc 2 + (-7/50)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 2 3) ≤ (25531/500000) := by
  have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 6 2
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
  change P.X 2+P.Y 2+(((1/4) : ℚ) : ℝ)*P.arc 2-(((7/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 2 3≤(((25531/500000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

private theorem q581 : (1*P.X 2 + 1*P.Y 2 + (1/2)*P.arc 2 + (-3/50)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 2 3) ≤ (56863/500000) := by
  have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 9 2
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
  change P.X 2+P.Y 2+(((1/2) : ℚ) : ℝ)*P.arc 2-(((3/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 2 3≤(((56863/500000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

private theorem q582 : (1*P.X 2 + 1*P.Y 2 + (1/2)*P.arc 2 + (-1/10)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 2 3) ≤ (84169/1000000) := by
  have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 10 2
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
  change P.X 2+P.Y 2+(((1/2) : ℚ) : ℝ)*P.arc 2-(((1/10) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 2 3≤(((84169/1000000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

private theorem q583 : (1*P.X 2 + 1*P.Y 2 + (1/2)*P.arc 2 + (-7/50)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 2 3) ≤ (1483/25000) := by
  have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 11 2
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
  change P.X 2+P.Y 2+(((1/2) : ℚ) : ℝ)*P.arc 2-(((7/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 2 3≤(((1483/25000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

private theorem q584 : (1*P.X 2 + 1*P.Y 2 + (1/2)*P.arc 2 + (-9/50)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 2 3) ≤ (10029/250000) := by
  have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 12 2
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
  change P.X 2+P.Y 2+(((1/2) : ℚ) : ℝ)*P.arc 2-(((9/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 2 3≤(((10029/250000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

private theorem q589 : (1*P.X 2 + 1*P.Y 2 + (3/4)*P.arc 2 + (-3/50)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 2 3) ≤ (63141/500000) := by
  have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 14 2
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
  change P.X 2+P.Y 2+(((3/4) : ℚ) : ℝ)*P.arc 2-(((3/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 2 3≤(((63141/500000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

private theorem q590 : (1*P.X 2 + 1*P.Y 2 + (3/4)*P.arc 2 + (-1/10)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 2 3) ≤ (3017/31250) := by
  have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 15 2
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
  change P.X 2+P.Y 2+(((3/4) : ℚ) : ℝ)*P.arc 2-(((1/10) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 2 3≤(((3017/31250) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

private theorem q591 : (1*P.X 2 + 1*P.Y 2 + (3/4)*P.arc 2 + (-7/50)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 2 3) ≤ (72139/1000000) := by
  have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 16 2
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
  change P.X 2+P.Y 2+(((3/4) : ℚ) : ℝ)*P.arc 2-(((7/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 2 3≤(((72139/1000000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

private theorem q598 : (1*P.X 2 + 1*P.Y 2 + 1*P.arc 2 + (-1/10)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 2 3) ≤ (111709/1000000) := by
  have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 19 2
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
  change P.X 2+P.Y 2+((1 : ℚ) : ℝ)*P.arc 2-(((1/10) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 2 3≤(((111709/1000000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

private theorem q599 : (1*P.X 2 + 1*P.Y 2 + 1*P.arc 2 + (-7/50)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 2 3) ≤ (87879/1000000) := by
  have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 20 2
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
  change P.X 2+P.Y 2+((1 : ℚ) : ℝ)*P.arc 2-(((7/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 2 3≤(((87879/1000000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

private theorem q606 : (1*P.X 2 + 1*P.Y 2 + (3/2)*P.arc 2 + (-1/10)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 2 3) ≤ (73129/500000) := by
  have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 23 2
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
  change P.X 2+P.Y 2+(((3/2) : ℚ) : ℝ)*P.arc 2-(((1/10) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 2 3≤(((73129/500000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

private theorem q628 : (1*P.X 3 + 1*P.Y 3 + (1/4)*P.arc 3 + (-3/100)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 3 4) ≤ (129893/1000000) := by
  have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 3 3
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
  change P.X 3+P.Y 3+(((1/4) : ℚ) : ℝ)*P.arc 3-(((3/100) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 3 4≤(((129893/1000000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

private theorem q636 : (1*P.X 3 + 1*P.Y 3 + (1/2)*P.arc 3 + (-3/100)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 3 4) ≤ (138473/1000000) := by
  have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 8 3
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
  change P.X 3+P.Y 3+(((1/2) : ℚ) : ℝ)*P.arc 3-(((3/100) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 3 4≤(((138473/1000000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

private theorem q637 : (1*P.X 3 + 1*P.Y 3 + (1/2)*P.arc 3 + (-3/50)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 3 4) ≤ (56863/500000) := by
  have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 9 3
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
  change P.X 3+P.Y 3+(((1/2) : ℚ) : ℝ)*P.arc 3-(((3/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 3 4≤(((56863/500000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

private theorem q639 : (1*P.X 3 + 1*P.Y 3 + (1/2)*P.arc 3 + (-7/50)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 3 4) ≤ (1483/25000) := by
  have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 11 3
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
  change P.X 3+P.Y 3+(((1/2) : ℚ) : ℝ)*P.arc 3-(((7/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 3 4≤(((1483/25000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

private theorem q645 : (1*P.X 3 + 1*P.Y 3 + (3/4)*P.arc 3 + (-3/50)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 3 4) ≤ (63141/500000) := by
  have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 14 3
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
  change P.X 3+P.Y 3+(((3/4) : ℚ) : ℝ)*P.arc 3-(((3/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 3 4≤(((63141/500000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

private theorem q646 : (1*P.X 3 + 1*P.Y 3 + (3/4)*P.arc 3 + (-1/10)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 3 4) ≤ (3017/31250) := by
  have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 15 3
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
  change P.X 3+P.Y 3+(((3/4) : ℚ) : ℝ)*P.arc 3-(((1/10) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 3 4≤(((3017/31250) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

private theorem q653 : (1*P.X 3 + 1*P.Y 3 + 1*P.arc 3 + (-3/50)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 3 4) ≤ (141577/1000000) := by
  have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 18 3
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
  change P.X 3+P.Y 3+((1 : ℚ) : ℝ)*P.arc 3-(((3/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 3 4≤(((141577/1000000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

private theorem q654 : (1*P.X 3 + 1*P.Y 3 + 1*P.arc 3 + (-1/10)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 3 4) ≤ (111709/1000000) := by
  have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 19 3
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
  change P.X 3+P.Y 3+((1 : ℚ) : ℝ)*P.arc 3-(((1/10) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 3 4≤(((111709/1000000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

private theorem q655 : (1*P.X 3 + 1*P.Y 3 + 1*P.arc 3 + (-7/50)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 3 4) ≤ (87879/1000000) := by
  have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 20 3
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
  change P.X 3+P.Y 3+((1 : ℚ) : ℝ)*P.arc 3-(((7/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 3 4≤(((87879/1000000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

private theorem q661 : (1*P.X 3 + 1*P.Y 3 + (3/2)*P.arc 3 + (-3/50)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 3 4) ≤ (176077/1000000) := by
  have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 22 3
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
  change P.X 3+P.Y 3+(((3/2) : ℚ) : ℝ)*P.arc 3-(((3/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 3 4≤(((176077/1000000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

private theorem q662 : (1*P.X 3 + 1*P.Y 3 + (3/2)*P.arc 3 + (-1/10)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 3 4) ≤ (73129/500000) := by
  have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 23 3
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
  change P.X 3+P.Y 3+(((3/2) : ℚ) : ℝ)*P.arc 3-(((1/10) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 3 4≤(((73129/500000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

private theorem q684 : (1*P.X 4 + 1*P.Y 4 + (1/4)*P.arc 4 + (-3/100)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 4 5) ≤ (129893/1000000) := by
  have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 3 4
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
  change P.X 4+P.Y 4+(((1/4) : ℚ) : ℝ)*P.arc 4-(((3/100) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 4 5≤(((129893/1000000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

private theorem q692 : (1*P.X 4 + 1*P.Y 4 + (1/2)*P.arc 4 + (-3/100)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 4 5) ≤ (138473/1000000) := by
  have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 8 4
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
  change P.X 4+P.Y 4+(((1/2) : ℚ) : ℝ)*P.arc 4-(((3/100) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 4 5≤(((138473/1000000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

private theorem q693 : (1*P.X 4 + 1*P.Y 4 + (1/2)*P.arc 4 + (-3/50)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 4 5) ≤ (56863/500000) := by
  have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 9 4
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
  change P.X 4+P.Y 4+(((1/2) : ℚ) : ℝ)*P.arc 4-(((3/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 4 5≤(((56863/500000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

private theorem q695 : (1*P.X 4 + 1*P.Y 4 + (1/2)*P.arc 4 + (-7/50)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 4 5) ≤ (1483/25000) := by
  have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 11 4
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
  change P.X 4+P.Y 4+(((1/2) : ℚ) : ℝ)*P.arc 4-(((7/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 4 5≤(((1483/25000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

private theorem q701 : (1*P.X 4 + 1*P.Y 4 + (3/4)*P.arc 4 + (-3/50)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 4 5) ≤ (63141/500000) := by
  have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 14 4
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
  change P.X 4+P.Y 4+(((3/4) : ℚ) : ℝ)*P.arc 4-(((3/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 4 5≤(((63141/500000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

private theorem q702 : (1*P.X 4 + 1*P.Y 4 + (3/4)*P.arc 4 + (-1/10)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 4 5) ≤ (3017/31250) := by
  have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 15 4
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
  change P.X 4+P.Y 4+(((3/4) : ℚ) : ℝ)*P.arc 4-(((1/10) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 4 5≤(((3017/31250) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

private theorem q709 : (1*P.X 4 + 1*P.Y 4 + 1*P.arc 4 + (-3/50)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 4 5) ≤ (141577/1000000) := by
  have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 18 4
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
  change P.X 4+P.Y 4+((1 : ℚ) : ℝ)*P.arc 4-(((3/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 4 5≤(((141577/1000000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

private theorem q710 : (1*P.X 4 + 1*P.Y 4 + 1*P.arc 4 + (-1/10)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 4 5) ≤ (111709/1000000) := by
  have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 19 4
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
  change P.X 4+P.Y 4+((1 : ℚ) : ℝ)*P.arc 4-(((1/10) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 4 5≤(((111709/1000000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

private theorem q717 : (1*P.X 4 + 1*P.Y 4 + (3/2)*P.arc 4 + (-3/50)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 4 5) ≤ (176077/1000000) := by
  have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 22 4
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
  change P.X 4+P.Y 4+(((3/2) : ℚ) : ℝ)*P.arc 4-(((3/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 4 5≤(((176077/1000000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

private theorem q718 : (1*P.X 4 + 1*P.Y 4 + (3/2)*P.arc 4 + (-1/10)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 4 5) ≤ (73129/500000) := by
  have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 23 4
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
  change P.X 4+P.Y 4+(((3/2) : ℚ) : ℝ)*P.arc 4-(((1/10) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 4 5≤(((73129/500000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

private theorem q726 : (1*P.X 4 + 1*P.Y 4 + (11/5)*P.arc 4 + (-1/10)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 4 5) ≤ (197879/1000000) := by
  have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 25 4
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
  change P.X 4+P.Y 4+(((11/5) : ℚ) : ℝ)*P.arc 4-(((1/10) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 4 5≤(((197879/1000000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

private theorem q740 : (1*P.X 5 + 1*P.Y 5 + (1/4)*P.arc 5 + (-3/100)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 5 6) ≤ (129893/1000000) := by
  have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 3 5
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
  change P.X 5+P.Y 5+(((1/4) : ℚ) : ℝ)*P.arc 5-(((3/100) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 5 6≤(((129893/1000000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

private theorem q748 : (1*P.X 5 + 1*P.Y 5 + (1/2)*P.arc 5 + (-3/100)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 5 6) ≤ (138473/1000000) := by
  have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 8 5
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
  change P.X 5+P.Y 5+(((1/2) : ℚ) : ℝ)*P.arc 5-(((3/100) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 5 6≤(((138473/1000000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

private theorem q749 : (1*P.X 5 + 1*P.Y 5 + (1/2)*P.arc 5 + (-3/50)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 5 6) ≤ (56863/500000) := by
  have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 9 5
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
  change P.X 5+P.Y 5+(((1/2) : ℚ) : ℝ)*P.arc 5-(((3/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 5 6≤(((56863/500000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

private theorem q751 : (1*P.X 5 + 1*P.Y 5 + (1/2)*P.arc 5 + (-7/50)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 5 6) ≤ (1483/25000) := by
  have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 11 5
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
  change P.X 5+P.Y 5+(((1/2) : ℚ) : ℝ)*P.arc 5-(((7/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 5 6≤(((1483/25000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

private theorem q757 : (1*P.X 5 + 1*P.Y 5 + (3/4)*P.arc 5 + (-3/50)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 5 6) ≤ (63141/500000) := by
  have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 14 5
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
  change P.X 5+P.Y 5+(((3/4) : ℚ) : ℝ)*P.arc 5-(((3/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 5 6≤(((63141/500000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

private theorem q758 : (1*P.X 5 + 1*P.Y 5 + (3/4)*P.arc 5 + (-1/10)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 5 6) ≤ (3017/31250) := by
  have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 15 5
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
  change P.X 5+P.Y 5+(((3/4) : ℚ) : ℝ)*P.arc 5-(((1/10) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 5 6≤(((3017/31250) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

private theorem q765 : (1*P.X 5 + 1*P.Y 5 + 1*P.arc 5 + (-3/50)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 5 6) ≤ (141577/1000000) := by
  have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 18 5
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
  change P.X 5+P.Y 5+((1 : ℚ) : ℝ)*P.arc 5-(((3/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 5 6≤(((141577/1000000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

private theorem q766 : (1*P.X 5 + 1*P.Y 5 + 1*P.arc 5 + (-1/10)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 5 6) ≤ (111709/1000000) := by
  have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 19 5
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
  change P.X 5+P.Y 5+((1 : ℚ) : ℝ)*P.arc 5-(((1/10) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 5 6≤(((111709/1000000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

private theorem q773 : (1*P.X 5 + 1*P.Y 5 + (3/2)*P.arc 5 + (-3/50)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 5 6) ≤ (176077/1000000) := by
  have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 22 5
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
  change P.X 5+P.Y 5+(((3/2) : ℚ) : ℝ)*P.arc 5-(((3/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 5 6≤(((176077/1000000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

private theorem q774 : (1*P.X 5 + 1*P.Y 5 + (3/2)*P.arc 5 + (-1/10)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 5 6) ≤ (73129/500000) := by
  have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 23 5
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
  change P.X 5+P.Y 5+(((3/2) : ℚ) : ℝ)*P.arc 5-(((1/10) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 5 6≤(((73129/500000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

private theorem q782 : (1*P.X 5 + 1*P.Y 5 + (11/5)*P.arc 5 + (-1/10)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 5 6) ≤ (197879/1000000) := by
  have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 25 5
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
  change P.X 5+P.Y 5+(((11/5) : ℚ) : ℝ)*P.arc 5-(((1/10) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 5 6≤(((197879/1000000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

private theorem q796 : (1*P.X 6 + 1*P.Y 6 + (1/4)*P.arc 6 + (-3/100)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 6 7) ≤ (129893/1000000) := by
  have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 3 6
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
  change P.X 6+P.Y 6+(((1/4) : ℚ) : ℝ)*P.arc 6-(((3/100) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 6 7≤(((129893/1000000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

private theorem q804 : (1*P.X 6 + 1*P.Y 6 + (1/2)*P.arc 6 + (-3/100)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 6 7) ≤ (138473/1000000) := by
  have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 8 6
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
  change P.X 6+P.Y 6+(((1/2) : ℚ) : ℝ)*P.arc 6-(((3/100) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 6 7≤(((138473/1000000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

private theorem q805 : (1*P.X 6 + 1*P.Y 6 + (1/2)*P.arc 6 + (-3/50)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 6 7) ≤ (56863/500000) := by
  have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 9 6
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
  change P.X 6+P.Y 6+(((1/2) : ℚ) : ℝ)*P.arc 6-(((3/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 6 7≤(((56863/500000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

private theorem q807 : (1*P.X 6 + 1*P.Y 6 + (1/2)*P.arc 6 + (-7/50)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 6 7) ≤ (1483/25000) := by
  have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 11 6
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
  change P.X 6+P.Y 6+(((1/2) : ℚ) : ℝ)*P.arc 6-(((7/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 6 7≤(((1483/25000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

private theorem q813 : (1*P.X 6 + 1*P.Y 6 + (3/4)*P.arc 6 + (-3/50)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 6 7) ≤ (63141/500000) := by
  have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 14 6
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
  change P.X 6+P.Y 6+(((3/4) : ℚ) : ℝ)*P.arc 6-(((3/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 6 7≤(((63141/500000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

private theorem q814 : (1*P.X 6 + 1*P.Y 6 + (3/4)*P.arc 6 + (-1/10)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 6 7) ≤ (3017/31250) := by
  have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 15 6
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
  change P.X 6+P.Y 6+(((3/4) : ℚ) : ℝ)*P.arc 6-(((1/10) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 6 7≤(((3017/31250) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

private theorem q821 : (1*P.X 6 + 1*P.Y 6 + 1*P.arc 6 + (-3/50)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 6 7) ≤ (141577/1000000) := by
  have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 18 6
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
  change P.X 6+P.Y 6+((1 : ℚ) : ℝ)*P.arc 6-(((3/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 6 7≤(((141577/1000000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

private theorem q822 : (1*P.X 6 + 1*P.Y 6 + 1*P.arc 6 + (-1/10)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 6 7) ≤ (111709/1000000) := by
  have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 19 6
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
  change P.X 6+P.Y 6+((1 : ℚ) : ℝ)*P.arc 6-(((1/10) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 6 7≤(((111709/1000000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

private theorem q823 : (1*P.X 6 + 1*P.Y 6 + 1*P.arc 6 + (-7/50)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 6 7) ≤ (87879/1000000) := by
  have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 20 6
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
  change P.X 6+P.Y 6+((1 : ℚ) : ℝ)*P.arc 6-(((7/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 6 7≤(((87879/1000000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

private theorem q829 : (1*P.X 6 + 1*P.Y 6 + (3/2)*P.arc 6 + (-3/50)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 6 7) ≤ (176077/1000000) := by
  have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 22 6
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
  change P.X 6+P.Y 6+(((3/2) : ℚ) : ℝ)*P.arc 6-(((3/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 6 7≤(((176077/1000000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

private theorem q830 : (1*P.X 6 + 1*P.Y 6 + (3/2)*P.arc 6 + (-1/10)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 6 7) ≤ (73129/500000) := by
  have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 23 6
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
  change P.X 6+P.Y 6+(((3/2) : ℚ) : ℝ)*P.arc 6-(((1/10) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 6 7≤(((73129/500000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

private theorem q852 : (1*P.X 7 + 1*P.Y 7 + (1/4)*P.arc 7 + (-3/100)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 7) ≤ (129893/1000000) := by
  have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 3 7
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
  change P.X 7+P.Y 7+(((1/4) : ℚ) : ℝ)*P.arc 7-(((3/100) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 7 0≤(((129893/1000000) : ℚ) : ℝ) at h
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.chord_swap P 7 0] at h
  push_cast at h
  linarith only [h]

private theorem q853 : (1*P.X 7 + 1*P.Y 7 + (1/4)*P.arc 7 + (-3/50)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 7) ≤ (105431/1000000) := by
  have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 4 7
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
  change P.X 7+P.Y 7+(((1/4) : ℚ) : ℝ)*P.arc 7-(((3/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 7 0≤(((105431/1000000) : ℚ) : ℝ) at h
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.chord_swap P 7 0] at h
  push_cast at h
  linarith only [h]

private theorem q854 : (1*P.X 7 + 1*P.Y 7 + (1/4)*P.arc 7 + (-1/10)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 7) ≤ (38031/500000) := by
  have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 5 7
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
  change P.X 7+P.Y 7+(((1/4) : ℚ) : ℝ)*P.arc 7-(((1/10) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 7 0≤(((38031/500000) : ℚ) : ℝ) at h
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.chord_swap P 7 0] at h
  push_cast at h
  linarith only [h]

private theorem q855 : (1*P.X 7 + 1*P.Y 7 + (1/4)*P.arc 7 + (-7/50)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 7) ≤ (25531/500000) := by
  have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 6 7
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
  change P.X 7+P.Y 7+(((1/4) : ℚ) : ℝ)*P.arc 7-(((7/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 7 0≤(((25531/500000) : ℚ) : ℝ) at h
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.chord_swap P 7 0] at h
  push_cast at h
  linarith only [h]

private theorem q861 : (1*P.X 7 + 1*P.Y 7 + (1/2)*P.arc 7 + (-3/50)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 7) ≤ (56863/500000) := by
  have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 9 7
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
  change P.X 7+P.Y 7+(((1/2) : ℚ) : ℝ)*P.arc 7-(((3/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 7 0≤(((56863/500000) : ℚ) : ℝ) at h
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.chord_swap P 7 0] at h
  push_cast at h
  linarith only [h]

private theorem q862 : (1*P.X 7 + 1*P.Y 7 + (1/2)*P.arc 7 + (-1/10)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 7) ≤ (84169/1000000) := by
  have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 10 7
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
  change P.X 7+P.Y 7+(((1/2) : ℚ) : ℝ)*P.arc 7-(((1/10) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 7 0≤(((84169/1000000) : ℚ) : ℝ) at h
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.chord_swap P 7 0] at h
  push_cast at h
  linarith only [h]

private theorem q863 : (1*P.X 7 + 1*P.Y 7 + (1/2)*P.arc 7 + (-7/50)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 7) ≤ (1483/25000) := by
  have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 11 7
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
  change P.X 7+P.Y 7+(((1/2) : ℚ) : ℝ)*P.arc 7-(((7/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 7 0≤(((1483/25000) : ℚ) : ℝ) at h
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.chord_swap P 7 0] at h
  push_cast at h
  linarith only [h]

private theorem q864 : (1*P.X 7 + 1*P.Y 7 + (1/2)*P.arc 7 + (-9/50)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 7) ≤ (10029/250000) := by
  have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 12 7
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
  change P.X 7+P.Y 7+(((1/2) : ℚ) : ℝ)*P.arc 7-(((9/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 7 0≤(((10029/250000) : ℚ) : ℝ) at h
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.chord_swap P 7 0] at h
  push_cast at h
  linarith only [h]

private theorem q869 : (1*P.X 7 + 1*P.Y 7 + (3/4)*P.arc 7 + (-3/50)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 7) ≤ (63141/500000) := by
  have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 14 7
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
  change P.X 7+P.Y 7+(((3/4) : ℚ) : ℝ)*P.arc 7-(((3/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 7 0≤(((63141/500000) : ℚ) : ℝ) at h
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.chord_swap P 7 0] at h
  push_cast at h
  linarith only [h]

private theorem q870 : (1*P.X 7 + 1*P.Y 7 + (3/4)*P.arc 7 + (-1/10)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 7) ≤ (3017/31250) := by
  have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 15 7
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
  change P.X 7+P.Y 7+(((3/4) : ℚ) : ℝ)*P.arc 7-(((1/10) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 7 0≤(((3017/31250) : ℚ) : ℝ) at h
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.chord_swap P 7 0] at h
  push_cast at h
  linarith only [h]

private theorem q871 : (1*P.X 7 + 1*P.Y 7 + (3/4)*P.arc 7 + (-7/50)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 7) ≤ (72139/1000000) := by
  have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 16 7
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
  change P.X 7+P.Y 7+(((3/4) : ℚ) : ℝ)*P.arc 7-(((7/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 7 0≤(((72139/1000000) : ℚ) : ℝ) at h
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.chord_swap P 7 0] at h
  push_cast at h
  linarith only [h]

private theorem q878 : (1*P.X 7 + 1*P.Y 7 + 1*P.arc 7 + (-1/10)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 7) ≤ (111709/1000000) := by
  have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 19 7
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
  change P.X 7+P.Y 7+((1 : ℚ) : ℝ)*P.arc 7-(((1/10) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 7 0≤(((111709/1000000) : ℚ) : ℝ) at h
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.chord_swap P 7 0] at h
  push_cast at h
  linarith only [h]

private theorem q879 : (1*P.X 7 + 1*P.Y 7 + 1*P.arc 7 + (-7/50)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 7) ≤ (87879/1000000) := by
  have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 20 7
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
  change P.X 7+P.Y 7+((1 : ℚ) : ℝ)*P.arc 7-(((7/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 7 0≤(((87879/1000000) : ℚ) : ℝ) at h
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.chord_swap P 7 0] at h
  push_cast at h
  linarith only [h]

private theorem q886 : (1*P.X 7 + 1*P.Y 7 + (3/2)*P.arc 7 + (-1/10)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 7) ≤ (73129/500000) := by
  have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 23 7
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
  change P.X 7+P.Y 7+(((3/2) : ℚ) : ℝ)*P.arc 7-(((1/10) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 7 0≤(((73129/500000) : ℚ) : ℝ) at h
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.chord_swap P 7 0] at h
  push_cast at h
  linarith only [h]

include key mark in
private theorem q1035 : ((9/5)*P.X 0 + 1*P.Y 0 + 1*P.X 1 + (9/5)*P.Y 1 + (17/20)*P.arc 0 + (17/20)*P.arc 1) ≤ (193643/500000) := by
  have ear0 := ear_mem_0 P key mark
  have h := DiskCovering.N25.Lower.B16.Plane.Endpoint.joint P (DiskCovering.N25.Lower.B16.Plane.Endpoint.Selector.original 3) 0 ear0 false true
  change (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((((17/10) : ℚ) : ℝ)*P.arc 0+(((8/5) : ℚ) : ℝ)*P.X 0)+((((17/10) : ℚ) : ℝ)*P.arc 1+(((8/5) : ℚ) : ℝ)*P.Y 1))/2≤(((193643/500000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

include key mark in
private theorem q1041 : ((9/5)*P.X 0 + 1*P.Y 0 + 1*P.X 1 + (9/5)*P.Y 1 + (5/4)*P.arc 0 + (5/4)*P.arc 1) ≤ (429767/1000000) := by
  have ear0 := ear_mem_0 P key mark
  have h := DiskCovering.N25.Lower.B16.Plane.Endpoint.joint P (DiskCovering.N25.Lower.B16.Plane.Endpoint.Selector.original 6) 0 ear0 false true
  change (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((((5/2) : ℚ) : ℝ)*P.arc 0+(((8/5) : ℚ) : ℝ)*P.X 0)+((((5/2) : ℚ) : ℝ)*P.arc 1+(((8/5) : ℚ) : ℝ)*P.Y 1))/2≤(((429767/1000000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

include key mark in
private theorem q1119 : (1*P.X 0 + 1*P.Y 0 + 1*P.X 1 + (9/5)*P.Y 1 + (4/5)*P.Y 7 + (17/20)*P.arc 1 + (17/20)*P.arc 7 + (-832517/5000000)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2) ≤ (1103913/5000000) := by
  have ear0 := ear_mem_0 P key mark
  have h := DiskCovering.N25.Lower.B16.Plane.Endpoint.coupled P (DiskCovering.N25.Lower.B16.Plane.Endpoint.Selector.original 3) 5 (1103913/5000000) (193643/500000) (by decide +kernel) (by decide +kernel) 0 ear0 true true
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.ear_eq] at h
  change (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((((17/10) : ℚ) : ℝ)*P.arc 7+(((8/5) : ℚ) : ℝ)*P.Y 7)+((((17/10) : ℚ) : ℝ)*P.arc 1+(((8/5) : ℚ) : ℝ)*P.Y 1))/2+((((1103913/5000000) : ℚ) : ℝ)-(((193643/500000) : ℚ) : ℝ))*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2≤(((1103913/5000000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

include key mark in
private theorem q1120 : (1*P.X 0 + 1*P.Y 0 + 1*P.X 1 + (21/10)*P.Y 1 + (11/10)*P.Y 7 + (17/20)*P.arc 1 + (17/20)*P.arc 7 + (-8207651/50000000)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2) ≤ (12728649/50000000) := by
  have ear0 := ear_mem_0 P key mark
  have h := DiskCovering.N25.Lower.B16.Plane.Endpoint.coupled P (DiskCovering.N25.Lower.B16.Plane.Endpoint.Selector.original 4) 5 (12728649/50000000) (209363/500000) (by decide +kernel) (by decide +kernel) 0 ear0 true true
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.ear_eq] at h
  change (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((((17/10) : ℚ) : ℝ)*P.arc 7+(((11/5) : ℚ) : ℝ)*P.Y 7)+((((17/10) : ℚ) : ℝ)*P.arc 1+(((11/5) : ℚ) : ℝ)*P.Y 1))/2+((((12728649/50000000) : ℚ) : ℝ)-(((209363/500000) : ℚ) : ℝ))*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2≤(((12728649/50000000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

include key mark in
private theorem q1124 : (1*P.X 0 + 1*P.Y 0 + 1*P.X 1 + (3/2)*P.Y 1 + (1/2)*P.Y 7 + (5/4)*P.arc 1 + (5/4)*P.arc 7 + (-7857933/50000000)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2) ≤ (12350167/50000000) := by
  have ear0 := ear_mem_0 P key mark
  have h := DiskCovering.N25.Lower.B16.Plane.Endpoint.coupled P (DiskCovering.N25.Lower.B16.Plane.Endpoint.Selector.original 5) 7 (12350167/50000000) (202081/500000) (by decide +kernel) (by decide +kernel) 0 ear0 true true
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.ear_eq] at h
  change (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((((5/2) : ℚ) : ℝ)*P.arc 7+((1 : ℚ) : ℝ)*P.Y 7)+((((5/2) : ℚ) : ℝ)*P.arc 1+((1 : ℚ) : ℝ)*P.Y 1))/2+((((12350167/50000000) : ℚ) : ℝ)-(((202081/500000) : ℚ) : ℝ))*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2≤(((12350167/50000000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

include key mark in
private theorem q1125 : (1*P.X 0 + 1*P.Y 0 + 1*P.X 1 + (9/5)*P.Y 1 + (4/5)*P.Y 7 + (5/4)*P.arc 1 + (5/4)*P.arc 7 + (-9313911/62500000)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2) ≤ (35093053/125000000) := by
  have ear0 := ear_mem_0 P key mark
  have h := DiskCovering.N25.Lower.B16.Plane.Endpoint.coupled P (DiskCovering.N25.Lower.B16.Plane.Endpoint.Selector.original 6) 6 (35093053/125000000) (429767/1000000) (by decide +kernel) (by decide +kernel) 0 ear0 true true
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.ear_eq] at h
  change (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((((5/2) : ℚ) : ℝ)*P.arc 7+(((8/5) : ℚ) : ℝ)*P.Y 7)+((((5/2) : ℚ) : ℝ)*P.arc 1+(((8/5) : ℚ) : ℝ)*P.Y 1))/2+((((35093053/125000000) : ℚ) : ℝ)-(((429767/1000000) : ℚ) : ℝ))*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2≤(((35093053/125000000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

include key mark in
private theorem q1157 : (1*P.X 0 + 1*P.Y 0 + 1*P.X 1 + 1*P.Y 1 + (3/2)*P.X 2 + (3/2)*P.Y 7 + (1/2)*P.arc 2 + (1/2)*P.arc 7 + (-18439881/100000000)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2) ≤ (25887019/100000000) := by
  have ear0 := ear_mem_0 P key mark
  have h := DiskCovering.N25.Lower.B16.Plane.Endpoint.coupled P (DiskCovering.N25.Lower.B16.Plane.Endpoint.Selector.original 1) 3 (25887019/100000000) (443269/1000000) (by decide +kernel) (by decide +kernel) 0 ear0 true false
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.ear_eq] at h
  change (P.X 0+P.Y 0+(P.X 1+P.Y 1))+((((1 : ℚ) : ℝ)*P.arc 7+((3 : ℚ) : ℝ)*P.Y 7)+(((1 : ℚ) : ℝ)*P.arc 2+((3 : ℚ) : ℝ)*P.X 2))/2+((((25887019/100000000) : ℚ) : ℝ)-(((443269/1000000) : ℚ) : ℝ))*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2≤(((25887019/100000000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

include key mark in
private theorem q1161 : (1*P.X 0 + 1*P.Y 0 + 1*P.X 1 + 1*P.Y 1 + (4/5)*P.X 2 + (4/5)*P.Y 7 + (17/20)*P.arc 2 + (17/20)*P.arc 7 + (-832517/5000000)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2) ≤ (1103913/5000000) := by
  have ear0 := ear_mem_0 P key mark
  have h := DiskCovering.N25.Lower.B16.Plane.Endpoint.coupled P (DiskCovering.N25.Lower.B16.Plane.Endpoint.Selector.original 3) 5 (1103913/5000000) (193643/500000) (by decide +kernel) (by decide +kernel) 0 ear0 true false
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.ear_eq] at h
  change (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((((17/10) : ℚ) : ℝ)*P.arc 7+(((8/5) : ℚ) : ℝ)*P.Y 7)+((((17/10) : ℚ) : ℝ)*P.arc 2+(((8/5) : ℚ) : ℝ)*P.X 2))/2+((((1103913/5000000) : ℚ) : ℝ)-(((193643/500000) : ℚ) : ℝ))*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2≤(((1103913/5000000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

include key mark in
private theorem q1162 : (1*P.X 0 + 1*P.Y 0 + 1*P.X 1 + 1*P.Y 1 + (11/10)*P.X 2 + (11/10)*P.Y 7 + (17/20)*P.arc 2 + (17/20)*P.arc 7 + (-8207651/50000000)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2) ≤ (12728649/50000000) := by
  have ear0 := ear_mem_0 P key mark
  have h := DiskCovering.N25.Lower.B16.Plane.Endpoint.coupled P (DiskCovering.N25.Lower.B16.Plane.Endpoint.Selector.original 4) 5 (12728649/50000000) (209363/500000) (by decide +kernel) (by decide +kernel) 0 ear0 true false
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.ear_eq] at h
  change (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((((17/10) : ℚ) : ℝ)*P.arc 7+(((11/5) : ℚ) : ℝ)*P.Y 7)+((((17/10) : ℚ) : ℝ)*P.arc 2+(((11/5) : ℚ) : ℝ)*P.X 2))/2+((((12728649/50000000) : ℚ) : ℝ)-(((209363/500000) : ℚ) : ℝ))*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2≤(((12728649/50000000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

include key mark in
private theorem q1163 : (1*P.X 0 + 1*P.Y 0 + 1*P.X 1 + 1*P.Y 1 + (3/2)*P.X 2 + (3/2)*P.Y 7 + (17/20)*P.arc 2 + (17/20)*P.arc 7 + (-4081637/25000000)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2) ≤ (7615913/25000000) := by
  have ear0 := ear_mem_0 P key mark
  have h := DiskCovering.N25.Lower.B16.Plane.Endpoint.coupled P (DiskCovering.N25.Lower.B16.Plane.Endpoint.Selector.nine 1) 4 (7615913/25000000) (233951/500000) (by decide +kernel) (by decide +kernel) 0 ear0 true false
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.ear_eq] at h
  change (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((((17/10) : ℚ) : ℝ)*P.arc 7+((3 : ℚ) : ℝ)*P.Y 7)+((((17/10) : ℚ) : ℝ)*P.arc 2+((3 : ℚ) : ℝ)*P.X 2))/2+((((7615913/25000000) : ℚ) : ℝ)-(((233951/500000) : ℚ) : ℝ))*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2≤(((7615913/25000000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

include key mark in
private theorem q1167 : (1*P.X 0 + 1*P.Y 0 + 1*P.X 1 + 1*P.Y 1 + (4/5)*P.X 2 + (4/5)*P.Y 7 + (5/4)*P.arc 2 + (5/4)*P.arc 7 + (-9313911/62500000)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2) ≤ (35093053/125000000) := by
  have ear0 := ear_mem_0 P key mark
  have h := DiskCovering.N25.Lower.B16.Plane.Endpoint.coupled P (DiskCovering.N25.Lower.B16.Plane.Endpoint.Selector.original 6) 6 (35093053/125000000) (429767/1000000) (by decide +kernel) (by decide +kernel) 0 ear0 true false
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.ear_eq] at h
  change (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((((5/2) : ℚ) : ℝ)*P.arc 7+(((8/5) : ℚ) : ℝ)*P.Y 7)+((((5/2) : ℚ) : ℝ)*P.arc 2+(((8/5) : ℚ) : ℝ)*P.X 2))/2+((((35093053/125000000) : ℚ) : ℝ)-(((429767/1000000) : ℚ) : ℝ))*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2≤(((35093053/125000000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

include key mark in
private theorem q1203 : ((9/5)*P.X 0 + 1*P.Y 0 + 1*P.X 1 + (9/5)*P.Y 1 + (17/20)*P.arc 0 + (17/20)*P.arc 1 + (-832517/5000000)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2) ≤ (1103913/5000000) := by
  have ear0 := ear_mem_0 P key mark
  have h := DiskCovering.N25.Lower.B16.Plane.Endpoint.coupled P (DiskCovering.N25.Lower.B16.Plane.Endpoint.Selector.original 3) 5 (1103913/5000000) (193643/500000) (by decide +kernel) (by decide +kernel) 0 ear0 false true
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.ear_eq] at h
  change (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((((17/10) : ℚ) : ℝ)*P.arc 0+(((8/5) : ℚ) : ℝ)*P.X 0)+((((17/10) : ℚ) : ℝ)*P.arc 1+(((8/5) : ℚ) : ℝ)*P.Y 1))/2+((((1103913/5000000) : ℚ) : ℝ)-(((193643/500000) : ℚ) : ℝ))*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2≤(((1103913/5000000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

include key mark in
private theorem q1207 : ((5/4)*P.X 0 + 1*P.Y 0 + 1*P.X 1 + (5/4)*P.Y 1 + (5/4)*P.arc 0 + (5/4)*P.arc 1 + (-17135083/100000000)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2) ≤ (21958617/100000000) := by
  have ear0 := ear_mem_0 P key mark
  have h := DiskCovering.N25.Lower.B16.Plane.Endpoint.coupled P (DiskCovering.N25.Lower.B16.Plane.Endpoint.Selector.four 2) 7 (21958617/100000000) (390937/1000000) (by decide +kernel) (by decide +kernel) 0 ear0 false true
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.ear_eq] at h
  change (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((((5/2) : ℚ) : ℝ)*P.arc 0+(((1/2) : ℚ) : ℝ)*P.X 0)+((((5/2) : ℚ) : ℝ)*P.arc 1+(((1/2) : ℚ) : ℝ)*P.Y 1))/2+((((21958617/100000000) : ℚ) : ℝ)-(((390937/1000000) : ℚ) : ℝ))*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2≤(((21958617/100000000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

include key mark in
private theorem q1208 : ((3/2)*P.X 0 + 1*P.Y 0 + 1*P.X 1 + (3/2)*P.Y 1 + (5/4)*P.arc 0 + (5/4)*P.arc 1 + (-7857933/50000000)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2) ≤ (12350167/50000000) := by
  have ear0 := ear_mem_0 P key mark
  have h := DiskCovering.N25.Lower.B16.Plane.Endpoint.coupled P (DiskCovering.N25.Lower.B16.Plane.Endpoint.Selector.original 5) 7 (12350167/50000000) (202081/500000) (by decide +kernel) (by decide +kernel) 0 ear0 false true
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.ear_eq] at h
  change (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((((5/2) : ℚ) : ℝ)*P.arc 0+((1 : ℚ) : ℝ)*P.X 0)+((((5/2) : ℚ) : ℝ)*P.arc 1+((1 : ℚ) : ℝ)*P.Y 1))/2+((((12350167/50000000) : ℚ) : ℝ)-(((202081/500000) : ℚ) : ℝ))*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2≤(((12350167/50000000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

include key mark in
private theorem q1209 : ((9/5)*P.X 0 + 1*P.Y 0 + 1*P.X 1 + (9/5)*P.Y 1 + (5/4)*P.arc 0 + (5/4)*P.arc 1 + (-9313911/62500000)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2) ≤ (35093053/125000000) := by
  have ear0 := ear_mem_0 P key mark
  have h := DiskCovering.N25.Lower.B16.Plane.Endpoint.coupled P (DiskCovering.N25.Lower.B16.Plane.Endpoint.Selector.original 6) 6 (35093053/125000000) (429767/1000000) (by decide +kernel) (by decide +kernel) 0 ear0 false true
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.ear_eq] at h
  change (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((((5/2) : ℚ) : ℝ)*P.arc 0+(((8/5) : ℚ) : ℝ)*P.X 0)+((((5/2) : ℚ) : ℝ)*P.arc 1+(((8/5) : ℚ) : ℝ)*P.Y 1))/2+((((35093053/125000000) : ℚ) : ℝ)-(((429767/1000000) : ℚ) : ℝ))*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2≤(((35093053/125000000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

include key mark in
private theorem q1213 : ((5/4)*P.X 0 + 1*P.Y 0 + 1*P.X 1 + (5/4)*P.Y 1 + (33/20)*P.arc 0 + (33/20)*P.arc 1 + (-643907/4000000)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2) ≤ (1124321/4000000) := by
  have ear0 := ear_mem_0 P key mark
  have h := DiskCovering.N25.Lower.B16.Plane.Endpoint.coupled P (DiskCovering.N25.Lower.B16.Plane.Endpoint.Selector.four 3) 7 (1124321/4000000) (442057/1000000) (by decide +kernel) (by decide +kernel) 0 ear0 false true
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.ear_eq] at h
  change (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((((33/10) : ℚ) : ℝ)*P.arc 0+(((1/2) : ℚ) : ℝ)*P.X 0)+((((33/10) : ℚ) : ℝ)*P.arc 1+(((1/2) : ℚ) : ℝ)*P.Y 1))/2+((((1124321/4000000) : ℚ) : ℝ)-(((442057/1000000) : ℚ) : ℝ))*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2≤(((1124321/4000000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

include key mark in
private theorem q1245 : ((9/5)*P.X 0 + 1*P.Y 0 + 1*P.X 1 + 1*P.Y 1 + (4/5)*P.X 2 + (17/20)*P.arc 0 + (17/20)*P.arc 2 + (-832517/5000000)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2) ≤ (1103913/5000000) := by
  have ear0 := ear_mem_0 P key mark
  have h := DiskCovering.N25.Lower.B16.Plane.Endpoint.coupled P (DiskCovering.N25.Lower.B16.Plane.Endpoint.Selector.original 3) 5 (1103913/5000000) (193643/500000) (by decide +kernel) (by decide +kernel) 0 ear0 false false
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.ear_eq] at h
  change (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((((17/10) : ℚ) : ℝ)*P.arc 0+(((8/5) : ℚ) : ℝ)*P.X 0)+((((17/10) : ℚ) : ℝ)*P.arc 2+(((8/5) : ℚ) : ℝ)*P.X 2))/2+((((1103913/5000000) : ℚ) : ℝ)-(((193643/500000) : ℚ) : ℝ))*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2≤(((1103913/5000000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

include key mark in
private theorem q1246 : ((21/10)*P.X 0 + 1*P.Y 0 + 1*P.X 1 + 1*P.Y 1 + (11/10)*P.X 2 + (17/20)*P.arc 0 + (17/20)*P.arc 2 + (-8207651/50000000)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2) ≤ (12728649/50000000) := by
  have ear0 := ear_mem_0 P key mark
  have h := DiskCovering.N25.Lower.B16.Plane.Endpoint.coupled P (DiskCovering.N25.Lower.B16.Plane.Endpoint.Selector.original 4) 5 (12728649/50000000) (209363/500000) (by decide +kernel) (by decide +kernel) 0 ear0 false false
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.ear_eq] at h
  change (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((((17/10) : ℚ) : ℝ)*P.arc 0+(((11/5) : ℚ) : ℝ)*P.X 0)+((((17/10) : ℚ) : ℝ)*P.arc 2+(((11/5) : ℚ) : ℝ)*P.X 2))/2+((((12728649/50000000) : ℚ) : ℝ)-(((209363/500000) : ℚ) : ℝ))*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2≤(((12728649/50000000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

include key mark in
private theorem q1250 : ((3/2)*P.X 0 + 1*P.Y 0 + 1*P.X 1 + 1*P.Y 1 + (1/2)*P.X 2 + (5/4)*P.arc 0 + (5/4)*P.arc 2 + (-7857933/50000000)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2) ≤ (12350167/50000000) := by
  have ear0 := ear_mem_0 P key mark
  have h := DiskCovering.N25.Lower.B16.Plane.Endpoint.coupled P (DiskCovering.N25.Lower.B16.Plane.Endpoint.Selector.original 5) 7 (12350167/50000000) (202081/500000) (by decide +kernel) (by decide +kernel) 0 ear0 false false
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.ear_eq] at h
  change (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((((5/2) : ℚ) : ℝ)*P.arc 0+((1 : ℚ) : ℝ)*P.X 0)+((((5/2) : ℚ) : ℝ)*P.arc 2+((1 : ℚ) : ℝ)*P.X 2))/2+((((12350167/50000000) : ℚ) : ℝ)-(((202081/500000) : ℚ) : ℝ))*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2≤(((12350167/50000000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

include key mark in
private theorem q1251 : ((9/5)*P.X 0 + 1*P.Y 0 + 1*P.X 1 + 1*P.Y 1 + (4/5)*P.X 2 + (5/4)*P.arc 0 + (5/4)*P.arc 2 + (-9313911/62500000)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2) ≤ (35093053/125000000) := by
  have ear0 := ear_mem_0 P key mark
  have h := DiskCovering.N25.Lower.B16.Plane.Endpoint.coupled P (DiskCovering.N25.Lower.B16.Plane.Endpoint.Selector.original 6) 6 (35093053/125000000) (429767/1000000) (by decide +kernel) (by decide +kernel) 0 ear0 false false
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.ear_eq] at h
  change (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((((5/2) : ℚ) : ℝ)*P.arc 0+(((8/5) : ℚ) : ℝ)*P.X 0)+((((5/2) : ℚ) : ℝ)*P.arc 2+(((8/5) : ℚ) : ℝ)*P.X 2))/2+((((35093053/125000000) : ℚ) : ℝ)-(((429767/1000000) : ℚ) : ℝ))*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2≤(((35093053/125000000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

private theorem q1268 : (-1*P.X 0 + -1*P.Y 0 + -1*P.X 1 + -1*P.Y 1 + -1*P.X 2 + -1*P.Y 2 + -1*P.X 3 + -1*P.Y 3 + -1*P.X 4 + -1*P.Y 4 + -1*P.X 5 + -1*P.Y 5 + -1*P.X 6 + -1*P.Y 6 + -1*P.X 7 + -1*P.Y 7) ≤ -1 := by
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

private theorem upper0 : P.X 0≤(1/12) := by linarith only [(P.half_box 0).2.1]

private theorem upper1 : P.Y 0≤(1/12) := by linarith only [(P.half_box 0).2.2.2]

private theorem upper2 : P.X 1≤(1/12) := by linarith only [(P.half_box 1).2.1]

private theorem upper3 : P.Y 1≤(1/12) := by linarith only [(P.half_box 1).2.2.2]

private theorem upper4 : P.X 2≤(1/12) := by linarith only [(P.half_box 2).2.1]

private theorem upper5 : P.Y 2≤(1/12) := by linarith only [(P.half_box 2).2.2.2]

private theorem lower6 : -P.X 3≤(1/12) := by linarith only [(P.half_box 3).1]

private theorem lower7 : -P.Y 3≤(1/12) := by linarith only [(P.half_box 3).2.2.1]

private theorem upper8 : P.X 4≤(1/12) := by linarith only [(P.half_box 4).2.1]

private theorem upper9 : P.Y 4≤(1/12) := by linarith only [(P.half_box 4).2.2.2]

private theorem upper10 : P.X 5≤(1/12) := by linarith only [(P.half_box 5).2.1]

private theorem upper11 : P.Y 5≤(1/12) := by linarith only [(P.half_box 5).2.2.2]

private theorem upper12 : P.X 6≤(1/12) := by linarith only [(P.half_box 6).2.1]

private theorem upper13 : P.Y 6≤(1/12) := by linarith only [(P.half_box 6).2.2.2]

private theorem upper14 : P.X 7≤(1/12) := by linarith only [(P.half_box 7).2.1]

private theorem upper15 : P.Y 7≤(1/12) := by linarith only [(P.half_box 7).2.2.2]

private theorem upper16 : P.arc 0≤(192169/2500000) := by linarith only [(P.arc_box 0).2]

private theorem upper17 : P.arc 1≤(192169/2500000) := by linarith only [(P.arc_box 1).2]

private theorem upper18 : P.arc 2≤(192169/2500000) := by linarith only [(P.arc_box 2).2]

private theorem lower19 : -P.arc 3≤0 := by linarith only [(P.arc_box 3).1]

private theorem upper20 : P.arc 4≤(192169/2500000) := by linarith only [(P.arc_box 4).2]

private theorem upper21 : P.arc 5≤(192169/2500000) := by linarith only [(P.arc_box 5).2]

private theorem upper22 : P.arc 6≤(192169/2500000) := by linarith only [(P.arc_box 6).2]

private theorem upper23 : P.arc 7≤(192169/2500000) := by linarith only [(P.arc_box 7).2]

include key in
private theorem upper26 : DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2≤1 := by linarith only [(tri_0_2 P key).2.2]

include key in
private theorem upper28 : DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 7≤1 := by linarith only [(tri_0_7 P key).2.2]

include key in
private theorem lower32 : -DiskCovering.N25.Lower.B16.Plane.Faces.chord P 2 3≤0 := by linarith only [(tri_2_3 P key).2.1]

private theorem upper33 : DiskCovering.N25.Lower.B16.Plane.Faces.angle P 2 3≤(1/2) := by linarith only [(DiskCovering.N25.Lower.B16.Plane.Faces.angle_box P 2 3).2]

include key in
private theorem upper34 : DiskCovering.N25.Lower.B16.Plane.Faces.chord P 3 4≤1 := by linarith only [(tri_3_4 P key).2.2]

include key in
private theorem upper36 : DiskCovering.N25.Lower.B16.Plane.Faces.chord P 4 5≤1 := by linarith only [(tri_4_5 P key).2.2]

include key in
private theorem upper38 : DiskCovering.N25.Lower.B16.Plane.Faces.chord P 5 6≤1 := by linarith only [(tri_5_6 P key).2.2]

include key in
private theorem upper40 : DiskCovering.N25.Lower.B16.Plane.Faces.chord P 6 7≤1 := by linarith only [(tri_6_7 P key).2.2]

private theorem upper6 : P.X 3≤(1/12) := by linarith only [(P.half_box 3).2.1]

private theorem upper7 : P.Y 3≤(1/12) := by linarith only [(P.half_box 3).2.2.2]

private theorem lower8 : -P.X 4≤(1/12) := by linarith only [(P.half_box 4).1]

private theorem lower9 : -P.Y 4≤(1/12) := by linarith only [(P.half_box 4).2.2.1]

private theorem lower16 : -P.arc 0≤0 := by linarith only [(P.arc_box 0).1]

private theorem lower17 : -P.arc 1≤0 := by linarith only [(P.arc_box 1).1]

private theorem upper19 : P.arc 3≤(192169/2500000) := by linarith only [(P.arc_box 3).2]

include key in
private theorem upper32 : DiskCovering.N25.Lower.B16.Plane.Faces.chord P 2 3≤1 := by linarith only [(tri_2_3 P key).2.2]

private theorem lower0 : -P.X 0≤(1/12) := by linarith only [(P.half_box 0).1]

private theorem lower1 : -P.Y 0≤(1/12) := by linarith only [(P.half_box 0).2.2.1]

private theorem lower2 : -P.X 1≤(1/12) := by linarith only [(P.half_box 1).1]

private theorem lower3 : -P.Y 1≤(1/12) := by linarith only [(P.half_box 1).2.2.1]

private theorem lower4 : -P.X 2≤(1/12) := by linarith only [(P.half_box 2).1]

private theorem lower5 : -P.Y 2≤(1/12) := by linarith only [(P.half_box 2).2.2.1]

private theorem lower10 : -P.X 5≤(1/12) := by linarith only [(P.half_box 5).1]

private theorem lower11 : -P.Y 5≤(1/12) := by linarith only [(P.half_box 5).2.2.1]

private theorem lower12 : -P.X 6≤(1/12) := by linarith only [(P.half_box 6).1]

private theorem lower13 : -P.Y 6≤(1/12) := by linarith only [(P.half_box 6).2.2.1]

private theorem lower15 : -P.Y 7≤(1/12) := by linarith only [(P.half_box 7).2.2.1]

private theorem lower20 : -P.arc 4≤0 := by linarith only [(P.arc_box 4).1]

include key in
private theorem lower26 : -DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2≤0 := by linarith only [(tri_0_2 P key).2.1]

include key in
private theorem lower28 : -DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 7≤0 := by linarith only [(tri_0_7 P key).2.1]

include key in
private theorem lower34 : -DiskCovering.N25.Lower.B16.Plane.Faces.chord P 3 4≤0 := by linarith only [(tri_3_4 P key).2.1]

include key in
private theorem lower36 : -DiskCovering.N25.Lower.B16.Plane.Faces.chord P 4 5≤0 := by linarith only [(tri_4_5 P key).2.1]

include key in
private theorem lower38 : -DiskCovering.N25.Lower.B16.Plane.Faces.chord P 5 6≤0 := by linarith only [(tri_5_6 P key).2.1]

include key in
private theorem lower40 : -DiskCovering.N25.Lower.B16.Plane.Faces.chord P 6 7≤0 := by linarith only [(tri_6_7 P key).2.1]

private theorem lower22 : -P.arc 6≤0 := by linarith only [(P.arc_box 6).1]

private theorem lower14 : -P.X 7≤(1/12) := by linarith only [(P.half_box 7).1]

private theorem lower18 : -P.arc 2≤0 := by linarith only [(P.arc_box 2).1]

private theorem lower21 : -P.arc 5≤0 := by linarith only [(P.arc_box 5).1]

private theorem lower23 : -P.arc 7≤0 := by linarith only [(P.arc_box 7).1]

private theorem upper29 : DiskCovering.N25.Lower.B16.Plane.Faces.angle P 0 7≤(1/2) := by linarith only [(DiskCovering.N25.Lower.B16.Plane.Faces.angle_box P 0 7).2]

private theorem lower33 : -DiskCovering.N25.Lower.B16.Plane.Faces.angle P 2 3≤0 := by linarith only [(DiskCovering.N25.Lower.B16.Plane.Faces.angle_box P 2 3).1]

private theorem lower27 : -DiskCovering.N25.Lower.B16.Plane.Faces.angle P 0 2≤0 := by linarith only [(DiskCovering.N25.Lower.B16.Plane.Faces.angle_box P 0 2).1]

private theorem lower29 : -DiskCovering.N25.Lower.B16.Plane.Faces.angle P 0 7≤0 := by linarith only [(DiskCovering.N25.Lower.B16.Plane.Faces.angle_box P 0 7).1]

include key mark in
private theorem cap0 : (-59/3125)≤theta P marks 0 := by
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q0 P key mark) (by norm_num : (0 : ℝ) ≤ (237867/400000)))
      (mul_le_mul_of_nonneg_left (q21 P) (by norm_num : (0 : ℝ) ≤ (2336611/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q37 P) (by norm_num : (0 : ℝ) ≤ (2336611/5000000)))
      (mul_le_mul_of_nonneg_left (q83 P) (by norm_num : (0 : ℝ) ≤ (1500053/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q231 P) (by norm_num : (0 : ℝ) ≤ (1500053/5000000)))
      (mul_le_mul_of_nonneg_left (q398 P key) (by norm_num : (0 : ℝ) ≤ (564309/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q400 P key) (by norm_num : (0 : ℝ) ≤ (564309/5000000)))
      (mul_le_mul_of_nonneg_left (q415 P key) (by norm_num : (0 : ℝ) ≤ (101161/10000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q416 P key) (by norm_num : (0 : ℝ) ≤ (513729/5000000)))
      (mul_le_mul_of_nonneg_left (q423 P key) (by norm_num : (0 : ℝ) ≤ (564309/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q430 P key) (by norm_num : (0 : ℝ) ≤ (564309/5000000)))
      (mul_le_mul_of_nonneg_left (q436 P key) (by norm_num : (0 : ℝ) ≤ (1010853/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q437 P key) (by norm_num : (0 : ℝ) ≤ (23553/2000000)))
      (mul_le_mul_of_nonneg_left (q443 P key) (by norm_num : (0 : ℝ) ≤ (564309/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q449 P key) (by norm_num : (0 : ℝ) ≤ (564309/5000000)))
      (mul_le_mul_of_nonneg_left (q573 P) (by norm_num : (0 : ℝ) ≤ (2459051/2500000)))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q636 P) (by norm_num : (0 : ℝ) ≤ (2857143/10000000)))
      (mul_le_mul_of_nonneg_left (q637 P) (by norm_num : (0 : ℝ) ≤ (473711/625000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q645 P) (by norm_num : (0 : ℝ) ≤ (971221/10000000)))
      (mul_le_mul_of_nonneg_left (q693 P) (by norm_num : (0 : ℝ) ≤ (1537701/2500000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q701 P) (by norm_num : (0 : ℝ) ≤ (3828363/10000000)))
      (mul_le_mul_of_nonneg_left (q749 P) (by norm_num : (0 : ℝ) ≤ (186509/1000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q757 P) (by norm_num : (0 : ℝ) ≤ (3342753/5000000)))
      (mul_le_mul_of_nonneg_left (q813 P) (by norm_num : (0 : ℝ) ≤ (4701401/10000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q821 P) (by norm_num : (0 : ℝ) ≤ (527411/10000000)))
      (mul_le_mul_of_nonneg_left (q822 P) (by norm_num : (0 : ℝ) ≤ (1893213/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q864 P) (by norm_num : (0 : ℝ) ≤ (943933/10000000)))
      (mul_le_mul_of_nonneg_left (q871 P) (by norm_num : (0 : ℝ) ≤ (874707/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q1035 P key mark) (by norm_num : (0 : ℝ) ≤ (6401/312500)))
      (mul_le_mul_of_nonneg_left (q1119 P key mark) (by norm_num : (0 : ℝ) ≤ (3750133/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q1203 P key mark) (by norm_num : (0 : ℝ) ≤ (943281/5000000)))
      (mul_le_mul_of_nonneg_left (q1245 P key mark) (by norm_num : (0 : ℝ) ≤ (3750133/10000000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q1268 P) (by norm_num : (0 : ℝ) ≤ (2846727/5000000)))
      (mul_le_mul_of_nonneg_left (upper0 P) (by norm_num : (0 : ℝ) ≤ (17/175000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper1 P) (by norm_num : (0 : ℝ) ≤ (1/17500000)))
      (mul_le_mul_of_nonneg_left (upper2 P) (by norm_num : (0 : ℝ) ≤ (1/17500000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper3 P) (by norm_num : (0 : ℝ) ≤ (17/175000000)))
      (mul_le_mul_of_nonneg_left (upper4 P) (by norm_num : (0 : ℝ) ≤ (13/175000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper5 P) (by norm_num : (0 : ℝ) ≤ (1/8750000)))
      (mul_le_mul_of_nonneg_left (lower6 P) (by norm_num : (0 : ℝ) ≤ (1/35000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower7 P) (by norm_num : (0 : ℝ) ≤ (1/35000000)))
      (mul_le_mul_of_nonneg_left (upper8 P) (by norm_num : (0 : ℝ) ≤ (9/70000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper9 P) (by norm_num : (0 : ℝ) ≤ (9/70000000)))
      (mul_le_mul_of_nonneg_left (upper10 P) (by norm_num : (0 : ℝ) ≤ (3/35000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper11 P) (by norm_num : (0 : ℝ) ≤ (3/35000000)))
      (mul_le_mul_of_nonneg_left (upper12 P) (by norm_num : (0 : ℝ) ≤ (3/70000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper13 P) (by norm_num : (0 : ℝ) ≤ (3/70000000)))
      (mul_le_mul_of_nonneg_left (upper14 P) (by norm_num : (0 : ℝ) ≤ (1/10000000)))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper15 P) (by norm_num : (0 : ℝ) ≤ (3/50000000)))
      (mul_le_mul_of_nonneg_left (upper16 P) (by norm_num : (0 : ℝ) ≤ (43/1000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper17 P) (by norm_num : (0 : ℝ) ≤ (43/1000000000)))
      (mul_le_mul_of_nonneg_left (upper18 P) (by norm_num : (0 : ℝ) ≤ (7/200000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower19 P) (by norm_num : (0 : ℝ) ≤ (1/40000000)))
      (mul_le_mul_of_nonneg_left (upper20 P) (by norm_num : (0 : ℝ) ≤ (3/40000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper21 P) (by norm_num : (0 : ℝ) ≤ (1/20000000)))
      (mul_le_mul_of_nonneg_left (upper22 P) (by norm_num : (0 : ℝ) ≤ (1/40000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper23 P) (by norm_num : (0 : ℝ) ≤ (1/20000000)))
      (mul_le_mul_of_nonneg_left (upper26 P key) (by norm_num : (0 : ℝ) ≤ (888413/25000000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper28 P key) (by norm_num : (0 : ℝ) ≤ (3027/312500000000)))
      (mul_le_mul_of_nonneg_left (lower32 P key) (by norm_num : (0 : ℝ) ≤ (35157/1000000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper33 P) (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (mul_le_mul_of_nonneg_left (upper34 P key) (by norm_num : (0 : ℝ) ≤ (25389/1250000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper36 P key) (by norm_num : (0 : ℝ) ≤ (14139/1250000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (upper38 P key) (by norm_num : (0 : ℝ) ≤ (61197/5000000000000)))
      (mul_le_mul_of_nonneg_left (upper40 P key) (by norm_num : (0 : ℝ) ≤ (36951/2500000000000))))))))))
  have th := t0 P
  linarith only [prices,th]

include key mark in
private theorem cap1 : theta P marks 0≤(173/3125) := by
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q0 P key mark) (by norm_num : (0 : ℝ) ≤ (226767/625000)))
      (add_le_add (mul_le_mul_of_nonneg_left (q25 P) (by norm_num : (0 : ℝ) ≤ (31939/625000)))
      (mul_le_mul_of_nonneg_left (q41 P) (by norm_num : (0 : ℝ) ≤ (31939/625000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q87 P) (by norm_num : (0 : ℝ) ≤ (977003/10000000)))
      (mul_le_mul_of_nonneg_left (q229 P) (by norm_num : (0 : ℝ) ≤ (977003/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q395 P key) (by norm_num : (0 : ℝ) ≤ (102587/1250000)))
      (mul_le_mul_of_nonneg_left (q402 P key) (by norm_num : (0 : ℝ) ≤ (102587/1250000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q415 P key) (by norm_num : (0 : ℝ) ≤ (102587/1250000)))
      (add_le_add (mul_le_mul_of_nonneg_left (q422 P key) (by norm_num : (0 : ℝ) ≤ (102587/1250000)))
      (mul_le_mul_of_nonneg_left (q430 P key) (by norm_num : (0 : ℝ) ≤ (102587/1250000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q437 P key) (by norm_num : (0 : ℝ) ≤ (102587/1250000)))
      (mul_le_mul_of_nonneg_left (q444 P key) (by norm_num : (0 : ℝ) ≤ (102587/1250000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q449 P key) (by norm_num : (0 : ℝ) ≤ (102587/1250000)))
      (mul_le_mul_of_nonneg_left (q590 P) (by norm_num : (0 : ℝ) ≤ (720731/2000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q598 P) (by norm_num : (0 : ℝ) ≤ (54369/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (q637 P) (by norm_num : (0 : ℝ) ≤ (367771/1000000)))
      (mul_le_mul_of_nonneg_left (q645 P) (by norm_num : (0 : ℝ) ≤ (1168113/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q646 P) (by norm_num : (0 : ℝ) ≤ (49663/10000000)))
      (mul_le_mul_of_nonneg_left (q684 P) (by norm_num : (0 : ℝ) ≤ (235627/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q693 P) (by norm_num : (0 : ℝ) ≤ (7020917/10000000)))
      (mul_le_mul_of_nonneg_left (q740 P) (by norm_num : (0 : ℝ) ≤ (3328397/10000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q749 P) (by norm_num : (0 : ℝ) ≤ (1118469/2000000)))
      (mul_le_mul_of_nonneg_left (q796 P) (by norm_num : (0 : ℝ) ≤ (6185539/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q805 P) (by norm_num : (0 : ℝ) ≤ (2081887/5000000)))
      (mul_le_mul_of_nonneg_left (q852 P) (by norm_num : (0 : ℝ) ≤ (7088677/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q853 P) (by norm_num : (0 : ℝ) ≤ (1517611/5000000)))
      (mul_le_mul_of_nonneg_left (q861 P) (by norm_num : (0 : ℝ) ≤ (676983/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q1163 P key mark) (by norm_num : (0 : ℝ) ≤ (130267/2000000)))
      (mul_le_mul_of_nonneg_left (q1213 P key mark) (by norm_num : (0 : ℝ) ≤ (2044097/10000000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q1268 P) (by norm_num : (0 : ℝ) ≤ (2355577/2000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (upper0 P) (by norm_num : (0 : ℝ) ≤ (1/56000000)))
      (mul_le_mul_of_nonneg_left (upper1 P) (by norm_num : (0 : ℝ) ≤ (3/70000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper2 P) (by norm_num : (0 : ℝ) ≤ (3/70000000)))
      (mul_le_mul_of_nonneg_left (upper3 P) (by norm_num : (0 : ℝ) ≤ (1/56000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper4 P) (by norm_num : (0 : ℝ) ≤ (19/140000000)))
      (mul_le_mul_of_nonneg_left (upper5 P) (by norm_num : (0 : ℝ) ≤ (3/35000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper6 P) (by norm_num : (0 : ℝ) ≤ (1/35000000)))
      (mul_le_mul_of_nonneg_left (upper7 P) (by norm_num : (0 : ℝ) ≤ (1/35000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower8 P) (by norm_num : (0 : ℝ) ≤ (1/35000000)))
      (mul_le_mul_of_nonneg_left (lower9 P) (by norm_num : (0 : ℝ) ≤ (1/35000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper10 P) (by norm_num : (0 : ℝ) ≤ (1/70000000)))
      (mul_le_mul_of_nonneg_left (upper11 P) (by norm_num : (0 : ℝ) ≤ (1/70000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper12 P) (by norm_num : (0 : ℝ) ≤ (1/17500000)))
      (mul_le_mul_of_nonneg_left (upper13 P) (by norm_num : (0 : ℝ) ≤ (1/17500000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper15 P) (by norm_num : (0 : ℝ) ≤ (1/20000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (lower16 P) (by norm_num : (0 : ℝ) ≤ (1/200000000)))
      (mul_le_mul_of_nonneg_left (lower17 P) (by norm_num : (0 : ℝ) ≤ (1/200000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper18 P) (by norm_num : (0 : ℝ) ≤ (41/400000000)))
      (mul_le_mul_of_nonneg_left (upper19 P) (by norm_num : (0 : ℝ) ≤ (1/40000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper21 P) (by norm_num : (0 : ℝ) ≤ (1/40000000)))
      (mul_le_mul_of_nonneg_left (upper22 P) (by norm_num : (0 : ℝ) ≤ (1/40000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper23 P) (by norm_num : (0 : ℝ) ≤ (37/1000000000)))
      (mul_le_mul_of_nonneg_left (upper26 P key) (by norm_num : (0 : ℝ) ≤ (5080491/200000000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper28 P key) (by norm_num : (0 : ℝ) ≤ (15679/625000000000)))
      (mul_le_mul_of_nonneg_left (upper32 P key) (by norm_num : (0 : ℝ) ≤ (8593/625000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper34 P key) (by norm_num : (0 : ℝ) ≤ (12343/625000000000)))
      (mul_le_mul_of_nonneg_left (upper36 P key) (by norm_num : (0 : ℝ) ≤ (8777/312500000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper38 P key) (by norm_num : (0 : ℝ) ≤ (15679/625000000000)))
      (mul_le_mul_of_nonneg_left (upper40 P key) (by norm_num : (0 : ℝ) ≤ (15679/625000000000)))))))))
  have th := t0 P
  linarith only [prices,th]

include key mark in
private theorem cap2 : (-201/100000)≤theta P marks 1 := by
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q0 P key mark) (by norm_num : (0 : ℝ) ≤ (1/2)))
      (add_le_add (mul_le_mul_of_nonneg_left (q25 P) (by norm_num : (0 : ℝ) ≤ 1))
      (mul_le_mul_of_nonneg_left (q37 P) (by norm_num : (0 : ℝ) ≤ 1))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q53 P) (by norm_num : (0 : ℝ) ≤ (8853653/10000000)))
      (mul_le_mul_of_nonneg_left (q85 P) (by norm_num : (0 : ℝ) ≤ (389959/2500000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q101 P) (by norm_num : (0 : ℝ) ≤ (990763/5000000)))
      (mul_le_mul_of_nonneg_left (q117 P) (by norm_num : (0 : ℝ) ≤ (990763/5000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q231 P) (by norm_num : (0 : ℝ) ≤ (2706183/10000000)))
      (mul_le_mul_of_nonneg_left (q396 P key) (by norm_num : (0 : ℝ) ≤ (722403/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q400 P key) (by norm_num : (0 : ℝ) ≤ (722403/10000000)))
      (mul_le_mul_of_nonneg_left (q416 P key) (by norm_num : (0 : ℝ) ≤ (722403/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q423 P key) (by norm_num : (0 : ℝ) ≤ (722403/10000000)))
      (mul_le_mul_of_nonneg_left (q430 P key) (by norm_num : (0 : ℝ) ≤ (722403/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q437 P key) (by norm_num : (0 : ℝ) ≤ (722403/10000000)))
      (mul_le_mul_of_nonneg_left (q443 P key) (by norm_num : (0 : ℝ) ≤ (12599/500000)))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q444 P key) (by norm_num : (0 : ℝ) ≤ (470423/10000000)))
      (mul_le_mul_of_nonneg_left (q449 P key) (by norm_num : (0 : ℝ) ≤ (722403/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q572 P) (by norm_num : (0 : ℝ) ≤ (3798343/5000000)))
      (mul_le_mul_of_nonneg_left (q573 P) (by norm_num : (0 : ℝ) ≤ (17861/250000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q581 P) (by norm_num : (0 : ℝ) ≤ (937327/5000000)))
      (mul_le_mul_of_nonneg_left (q636 P) (by norm_num : (0 : ℝ) ≤ (974041/2500000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q637 P) (by norm_num : (0 : ℝ) ≤ (887871/2000000)))
      (mul_le_mul_of_nonneg_left (q692 P) (by norm_num : (0 : ℝ) ≤ (5002073/10000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q693 P) (by norm_num : (0 : ℝ) ≤ (332669/2000000)))
      (mul_le_mul_of_nonneg_left (q701 P) (by norm_num : (0 : ℝ) ≤ (444611/2000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q748 P) (by norm_num : (0 : ℝ) ≤ (214493/1000000)))
      (mul_le_mul_of_nonneg_left (q749 P) (by norm_num : (0 : ℝ) ≤ (117387/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q757 P) (by norm_num : (0 : ℝ) ≤ (5080197/10000000)))
      (mul_le_mul_of_nonneg_left (q813 P) (by norm_num : (0 : ℝ) ≤ (103133/250000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q821 P) (by norm_num : (0 : ℝ) ≤ (190601/1000000)))
      (mul_le_mul_of_nonneg_left (q871 P) (by norm_num : (0 : ℝ) ≤ (75863/400000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q1119 P key mark) (by norm_num : (0 : ℝ) ≤ (16707/250000)))
      (mul_le_mul_of_nonneg_left (q1120 P key mark) (by norm_num : (0 : ℝ) ≤ (34757/625000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q1161 P key mark) (by norm_num : (0 : ℝ) ≤ (389959/2000000)))
      (mul_le_mul_of_nonneg_left (q1268 P) (by norm_num : (0 : ℝ) ≤ (2301379/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower0 P) (by norm_num : (0 : ℝ) ≤ (3/70000000)))
      (mul_le_mul_of_nonneg_left (lower1 P) (by norm_num : (0 : ℝ) ≤ (3/70000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower2 P) (by norm_num : (0 : ℝ) ≤ (3/70000000)))
      (mul_le_mul_of_nonneg_left (lower3 P) (by norm_num : (0 : ℝ) ≤ (11/175000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower4 P) (by norm_num : (0 : ℝ) ≤ (3/35000000)))
      (mul_le_mul_of_nonneg_left (lower5 P) (by norm_num : (0 : ℝ) ≤ (3/35000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower6 P) (by norm_num : (0 : ℝ) ≤ (9/70000000)))
      (mul_le_mul_of_nonneg_left (lower7 P) (by norm_num : (0 : ℝ) ≤ (9/70000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower8 P) (by norm_num : (0 : ℝ) ≤ (1/14000000)))
      (mul_le_mul_of_nonneg_left (lower9 P) (by norm_num : (0 : ℝ) ≤ (1/14000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower10 P) (by norm_num : (0 : ℝ) ≤ (1/70000000)))
      (mul_le_mul_of_nonneg_left (lower11 P) (by norm_num : (0 : ℝ) ≤ (1/70000000)))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower12 P) (by norm_num : (0 : ℝ) ≤ (1/17500000)))
      (mul_le_mul_of_nonneg_left (lower13 P) (by norm_num : (0 : ℝ) ≤ (1/17500000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower15 P) (by norm_num : (0 : ℝ) ≤ (1/50000000)))
      (mul_le_mul_of_nonneg_left (lower17 P) (by norm_num : (0 : ℝ) ≤ (33/1000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper18 P) (by norm_num : (0 : ℝ) ≤ (19/1000000000)))
      (mul_le_mul_of_nonneg_left (lower19 P) (by norm_num : (0 : ℝ) ≤ (21/500000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower20 P) (by norm_num : (0 : ℝ) ≤ (1/40000000)))
      (mul_le_mul_of_nonneg_left (upper21 P) (by norm_num : (0 : ℝ) ≤ (1/40000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper23 P) (by norm_num : (0 : ℝ) ≤ (13/400000000)))
      (mul_le_mul_of_nonneg_left (lower26 P key) (by norm_num : (0 : ℝ) ≤ (3052147/125000000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower28 P key) (by norm_num : (0 : ℝ) ≤ (5233/312500000000)))
      (mul_le_mul_of_nonneg_left (lower32 P key) (by norm_num : (0 : ℝ) ≤ (32487/2500000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower34 P key) (by norm_num : (0 : ℝ) ≤ (32487/2500000000000)))
      (mul_le_mul_of_nonneg_left (lower36 P key) (by norm_num : (0 : ℝ) ≤ (39987/2500000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower38 P key) (by norm_num : (0 : ℝ) ≤ (47487/2500000000000)))
      (mul_le_mul_of_nonneg_left (lower40 P key) (by norm_num : (0 : ℝ) ≤ (39457/2500000000000)))))))))
  have th := t1 P
  linarith only [prices,th]

include key mark in
private theorem cap3 : theta P marks 1≤(2407/20000) := by
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q0 P key mark) (by norm_num : (0 : ℝ) ≤ (3325291/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (q5 P) (by norm_num : (0 : ℝ) ≤ (1646079/2000000)))
      (mul_le_mul_of_nonneg_left (q87 P) (by norm_num : (0 : ℝ) ≤ (353921/2000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q165 P) (by norm_num : (0 : ℝ) ≤ (175221/1000000)))
      (mul_le_mul_of_nonneg_left (q181 P) (by norm_num : (0 : ℝ) ≤ (175221/1000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q197 P) (by norm_num : (0 : ℝ) ≤ (175221/1000000)))
      (mul_le_mul_of_nonneg_left (q213 P) (by norm_num : (0 : ℝ) ≤ (175221/1000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q229 P) (by norm_num : (0 : ℝ) ≤ (175221/1000000)))
      (mul_le_mul_of_nonneg_left (q245 P) (by norm_num : (0 : ℝ) ≤ (175221/1000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q395 P key) (by norm_num : (0 : ℝ) ≤ (585701/10000000)))
      (mul_le_mul_of_nonneg_left (q402 P key) (by norm_num : (0 : ℝ) ≤ (585701/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q414 P key) (by norm_num : (0 : ℝ) ≤ (585701/10000000)))
      (mul_le_mul_of_nonneg_left (q422 P key) (by norm_num : (0 : ℝ) ≤ (78343/2500000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q423 P key) (by norm_num : (0 : ℝ) ≤ (272329/10000000)))
      (mul_le_mul_of_nonneg_left (q430 P key) (by norm_num : (0 : ℝ) ≤ (585701/10000000)))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q437 P key) (by norm_num : (0 : ℝ) ≤ (585701/10000000)))
      (mul_le_mul_of_nonneg_left (q444 P key) (by norm_num : (0 : ℝ) ≤ (585701/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q449 P key) (by norm_num : (0 : ℝ) ≤ (585701/10000000)))
      (mul_le_mul_of_nonneg_left (q591 P) (by norm_num : (0 : ℝ) ≤ (768841/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q637 P) (by norm_num : (0 : ℝ) ≤ (906411/10000000)))
      (mul_le_mul_of_nonneg_left (q645 P) (by norm_num : (0 : ℝ) ≤ (3829447/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q692 P) (by norm_num : (0 : ℝ) ≤ (123213/625000)))
      (mul_le_mul_of_nonneg_left (q693 P) (by norm_num : (0 : ℝ) ≤ (3220717/10000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q701 P) (by norm_num : (0 : ℝ) ≤ (194461/2000000)))
      (mul_le_mul_of_nonneg_left (q740 P) (by norm_num : (0 : ℝ) ≤ (1324131/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q749 P) (by norm_num : (0 : ℝ) ≤ (225833/500000)))
      (mul_le_mul_of_nonneg_left (q796 P) (by norm_num : (0 : ℝ) ≤ (2090637/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q805 P) (by norm_num : (0 : ℝ) ≤ (3088089/10000000)))
      (mul_le_mul_of_nonneg_left (q852 P) (by norm_num : (0 : ℝ) ≤ (7038417/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q861 P) (by norm_num : (0 : ℝ) ≤ (1659517/10000000)))
      (mul_le_mul_of_nonneg_left (q1245 P key mark) (by norm_num : (0 : ℝ) ≤ (989939/10000000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q1246 P key mark) (by norm_num : (0 : ℝ) ≤ (111097/1250000)))
      (add_le_add (mul_le_mul_of_nonneg_left (q1268 P) (by norm_num : (0 : ℝ) ≤ (326567/312500)))
      (mul_le_mul_of_nonneg_left (upper0 P) (by norm_num : (0 : ℝ) ≤ (11/175000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper1 P) (by norm_num : (0 : ℝ) ≤ (3/70000000)))
      (mul_le_mul_of_nonneg_left (upper2 P) (by norm_num : (0 : ℝ) ≤ (3/70000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper3 P) (by norm_num : (0 : ℝ) ≤ (3/70000000)))
      (mul_le_mul_of_nonneg_left (upper4 P) (by norm_num : (0 : ℝ) ≤ (1/175000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower5 P) (by norm_num : (0 : ℝ) ≤ (1/70000000)))
      (mul_le_mul_of_nonneg_left (upper6 P) (by norm_num : (0 : ℝ) ≤ (1/35000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper7 P) (by norm_num : (0 : ℝ) ≤ (1/35000000)))
      (mul_le_mul_of_nonneg_left (lower8 P) (by norm_num : (0 : ℝ) ≤ (1/35000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower9 P) (by norm_num : (0 : ℝ) ≤ (1/35000000)))
      (mul_le_mul_of_nonneg_left (upper10 P) (by norm_num : (0 : ℝ) ≤ (1/70000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper11 P) (by norm_num : (0 : ℝ) ≤ (1/70000000)))
      (mul_le_mul_of_nonneg_left (lower12 P) (by norm_num : (0 : ℝ) ≤ (3/70000000)))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower13 P) (by norm_num : (0 : ℝ) ≤ (3/70000000)))
      (mul_le_mul_of_nonneg_left (upper16 P) (by norm_num : (0 : ℝ) ≤ (3/100000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper17 P) (by norm_num : (0 : ℝ) ≤ (3325291/10000000)))
      (mul_le_mul_of_nonneg_left (upper18 P) (by norm_num : (0 : ℝ) ≤ (1/80000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper19 P) (by norm_num : (0 : ℝ) ≤ (1/40000000)))
      (mul_le_mul_of_nonneg_left (lower20 P) (by norm_num : (0 : ℝ) ≤ (1/40000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper21 P) (by norm_num : (0 : ℝ) ≤ (1/200000000)))
      (mul_le_mul_of_nonneg_left (lower22 P) (by norm_num : (0 : ℝ) ≤ (1/50000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper23 P) (by norm_num : (0 : ℝ) ≤ (1/200000000)))
      (mul_le_mul_of_nonneg_left (lower26 P key) (by norm_num : (0 : ℝ) ≤ (6947997/250000000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower28 P key) (by norm_num : (0 : ℝ) ≤ (55429/2500000000000)))
      (mul_le_mul_of_nonneg_left (lower32 P key) (by norm_num : (0 : ℝ) ≤ (367/39062500000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower34 P key) (by norm_num : (0 : ℝ) ≤ (51587/2500000000000)))
      (mul_le_mul_of_nonneg_left (lower36 P key) (by norm_num : (0 : ℝ) ≤ (47929/2500000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower38 P key) (by norm_num : (0 : ℝ) ≤ (55429/2500000000000)))
      (mul_le_mul_of_nonneg_left (lower40 P key) (by norm_num : (0 : ℝ) ≤ (47929/2500000000000)))))))))
  have th := t1 P
  linarith only [prices,th]

include key mark in
private theorem cap4 : (5663/100000)≤theta P marks 2 := by
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q0 P key mark) (by norm_num : (0 : ℝ) ≤ (825089/2000000)))
      (mul_le_mul_of_nonneg_left (q37 P) (by norm_num : (0 : ℝ) ≤ 1)))
      (add_le_add (mul_le_mul_of_nonneg_left (q51 P) (by norm_num : (0 : ℝ) ≤ (2828329/5000000)))
      (mul_le_mul_of_nonneg_left (q53 P) (by norm_num : (0 : ℝ) ≤ (1685043/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q85 P) (by norm_num : (0 : ℝ) ≤ (695197/5000000)))
      (mul_le_mul_of_nonneg_left (q101 P) (by norm_num : (0 : ℝ) ≤ (3401361/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q117 P) (by norm_num : (0 : ℝ) ≤ (3401361/10000000)))
      (mul_le_mul_of_nonneg_left (q231 P) (by norm_num : (0 : ℝ) ≤ (47273/200000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q395 P key) (by norm_num : (0 : ℝ) ≤ (15967/1250000)))
      (mul_le_mul_of_nonneg_left (q396 P key) (by norm_num : (0 : ℝ) ≤ (482283/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q400 P key) (by norm_num : (0 : ℝ) ≤ (610019/10000000)))
      (mul_le_mul_of_nonneg_left (q416 P key) (by norm_num : (0 : ℝ) ≤ (610019/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q423 P key) (by norm_num : (0 : ℝ) ≤ (610019/10000000)))
      (mul_le_mul_of_nonneg_left (q430 P key) (by norm_num : (0 : ℝ) ≤ (610019/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q437 P key) (by norm_num : (0 : ℝ) ≤ (610019/10000000)))
      (mul_le_mul_of_nonneg_left (q444 P key) (by norm_num : (0 : ℝ) ≤ (610019/10000000)))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q449 P key) (by norm_num : (0 : ℝ) ≤ (610019/10000000)))
      (mul_le_mul_of_nonneg_left (q572 P) (by norm_num : (0 : ℝ) ≤ (1080973/1250000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q573 P) (by norm_num : (0 : ℝ) ≤ (33433/312500)))
      (mul_le_mul_of_nonneg_left (q628 P) (by norm_num : (0 : ℝ) ≤ (1768707/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q637 P) (by norm_num : (0 : ℝ) ≤ (2254697/5000000)))
      (mul_le_mul_of_nonneg_left (q692 P) (by norm_num : (0 : ℝ) ≤ (2857143/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q693 P) (by norm_num : (0 : ℝ) ≤ (507321/2000000)))
      (mul_le_mul_of_nonneg_left (q748 P) (by norm_num : (0 : ℝ) ≤ (2857143/10000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q749 P) (by norm_num : (0 : ℝ) ≤ (554017/5000000)))
      (mul_le_mul_of_nonneg_left (q757 P) (by norm_num : (0 : ℝ) ≤ (2857143/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q813 P) (by norm_num : (0 : ℝ) ≤ (507321/1000000)))
      (mul_le_mul_of_nonneg_left (q821 P) (by norm_num : (0 : ℝ) ≤ (160269/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q871 P) (by norm_num : (0 : ℝ) ≤ (1601527/10000000)))
      (mul_le_mul_of_nonneg_left (q1120 P key mark) (by norm_num : (0 : ℝ) ≤ (442389/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q1161 P key mark) (by norm_num : (0 : ℝ) ≤ (355513/2500000)))
      (mul_le_mul_of_nonneg_left (q1162 P key mark) (by norm_num : (0 : ℝ) ≤ (9191/400000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q1268 P) (by norm_num : (0 : ℝ) ≤ (495647/1250000)))
      (mul_le_mul_of_nonneg_left (lower0 P) (by norm_num : (0 : ℝ) ≤ (3/70000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower1 P) (by norm_num : (0 : ℝ) ≤ (3/70000000)))
      (mul_le_mul_of_nonneg_left (lower2 P) (by norm_num : (0 : ℝ) ≤ (3/70000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower3 P) (by norm_num : (0 : ℝ) ≤ (1/43750000)))
      (mul_le_mul_of_nonneg_left (lower4 P) (by norm_num : (0 : ℝ) ≤ (67/700000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower5 P) (by norm_num : (0 : ℝ) ≤ (3/35000000)))
      (mul_le_mul_of_nonneg_left (lower6 P) (by norm_num : (0 : ℝ) ≤ (1/35000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower7 P) (by norm_num : (0 : ℝ) ≤ (1/35000000)))
      (mul_le_mul_of_nonneg_left (lower8 P) (by norm_num : (0 : ℝ) ≤ (1/14000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower9 P) (by norm_num : (0 : ℝ) ≤ (1/14000000)))
      (mul_le_mul_of_nonneg_left (lower10 P) (by norm_num : (0 : ℝ) ≤ (1/8750000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower11 P) (by norm_num : (0 : ℝ) ≤ (1/8750000)))
      (mul_le_mul_of_nonneg_left (lower12 P) (by norm_num : (0 : ℝ) ≤ (1/17500000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower13 P) (by norm_num : (0 : ℝ) ≤ (1/17500000)))
      (mul_le_mul_of_nonneg_left (lower14 P) (by norm_num : (0 : ℝ) ≤ (1/10000000)))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower15 P) (by norm_num : (0 : ℝ) ≤ (9/100000000)))
      (mul_le_mul_of_nonneg_left (upper16 P) (by norm_num : (0 : ℝ) ≤ (825089/2000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower17 P) (by norm_num : (0 : ℝ) ≤ (1/62500000)))
      (mul_le_mul_of_nonneg_left (lower18 P) (by norm_num : (0 : ℝ) ≤ (69/1000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower19 P) (by norm_num : (0 : ℝ) ≤ (37/1000000000)))
      (mul_le_mul_of_nonneg_left (lower20 P) (by norm_num : (0 : ℝ) ≤ (1/20000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower21 P) (by norm_num : (0 : ℝ) ≤ (3/40000000)))
      (mul_le_mul_of_nonneg_left (lower22 P) (by norm_num : (0 : ℝ) ≤ (1/20000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower23 P) (by norm_num : (0 : ℝ) ≤ (3/40000000)))
      (mul_le_mul_of_nonneg_left (upper26 P key) (by norm_num : (0 : ℝ) ≤ (1005793/500000000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper28 P key) (by norm_num : (0 : ℝ) ≤ (2391/312500000000)))
      (mul_le_mul_of_nonneg_left (upper32 P key) (by norm_num : (0 : ℝ) ≤ (10049/2500000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper34 P key) (by norm_num : (0 : ℝ) ≤ (2549/2500000000000)))
      (mul_le_mul_of_nonneg_left (upper36 P key) (by norm_num : (0 : ℝ) ≤ (10049/2500000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper38 P key) (by norm_num : (0 : ℝ) ≤ (17549/2500000000000)))
      (mul_le_mul_of_nonneg_left (upper40 P key) (by norm_num : (0 : ℝ) ≤ (10049/2500000000000)))))))))
  have th := t2 P
  linarith only [prices,th]

include key mark in
private theorem cap5 : theta P marks 2≤(19337/100000) := by
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q0 P key mark) (by norm_num : (0 : ℝ) ≤ (825089/2000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (q5 P) (by norm_num : (0 : ℝ) ≤ (1128343/1250000)))
      (mul_le_mul_of_nonneg_left (q19 P) (by norm_num : (0 : ℝ) ≤ (2828329/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q21 P) (by norm_num : (0 : ℝ) ≤ (2171671/5000000)))
      (mul_le_mul_of_nonneg_left (q87 P) (by norm_num : (0 : ℝ) ≤ (47273/200000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q197 P) (by norm_num : (0 : ℝ) ≤ (3401361/10000000)))
      (mul_le_mul_of_nonneg_left (q213 P) (by norm_num : (0 : ℝ) ≤ (3401361/10000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q229 P) (by norm_num : (0 : ℝ) ≤ (695197/5000000)))
      (mul_le_mul_of_nonneg_left (q395 P key) (by norm_num : (0 : ℝ) ≤ (15967/1250000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q396 P key) (by norm_num : (0 : ℝ) ≤ (482283/10000000)))
      (mul_le_mul_of_nonneg_left (q402 P key) (by norm_num : (0 : ℝ) ≤ (610019/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q414 P key) (by norm_num : (0 : ℝ) ≤ (610019/10000000)))
      (mul_le_mul_of_nonneg_left (q423 P key) (by norm_num : (0 : ℝ) ≤ (610019/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q430 P key) (by norm_num : (0 : ℝ) ≤ (610019/10000000)))
      (mul_le_mul_of_nonneg_left (q437 P key) (by norm_num : (0 : ℝ) ≤ (610019/10000000)))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q444 P key) (by norm_num : (0 : ℝ) ≤ (610019/10000000)))
      (mul_le_mul_of_nonneg_left (q449 P key) (by norm_num : (0 : ℝ) ≤ (610019/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q591 P) (by norm_num : (0 : ℝ) ≤ (1601527/10000000)))
      (mul_le_mul_of_nonneg_left (q645 P) (by norm_num : (0 : ℝ) ≤ (507321/1000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q653 P) (by norm_num : (0 : ℝ) ≤ (160269/5000000)))
      (mul_le_mul_of_nonneg_left (q692 P) (by norm_num : (0 : ℝ) ≤ (2857143/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q693 P) (by norm_num : (0 : ℝ) ≤ (554017/5000000)))
      (mul_le_mul_of_nonneg_left (q701 P) (by norm_num : (0 : ℝ) ≤ (2857143/10000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q748 P) (by norm_num : (0 : ℝ) ≤ (2857143/5000000)))
      (mul_le_mul_of_nonneg_left (q749 P) (by norm_num : (0 : ℝ) ≤ (507321/2000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q796 P) (by norm_num : (0 : ℝ) ≤ (1768707/10000000)))
      (mul_le_mul_of_nonneg_left (q805 P) (by norm_num : (0 : ℝ) ≤ (2254697/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q852 P) (by norm_num : (0 : ℝ) ≤ (1080973/1250000)))
      (mul_le_mul_of_nonneg_left (q853 P) (by norm_num : (0 : ℝ) ≤ (33433/312500))))
      (add_le_add (mul_le_mul_of_nonneg_left (q1161 P key mark) (by norm_num : (0 : ℝ) ≤ (355513/2500000)))
      (mul_le_mul_of_nonneg_left (q1162 P key mark) (by norm_num : (0 : ℝ) ≤ (9191/400000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q1246 P key mark) (by norm_num : (0 : ℝ) ≤ (442389/5000000)))
      (mul_le_mul_of_nonneg_left (q1268 P) (by norm_num : (0 : ℝ) ≤ (5554017/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper0 P) (by norm_num : (0 : ℝ) ≤ (11/175000000)))
      (mul_le_mul_of_nonneg_left (upper1 P) (by norm_num : (0 : ℝ) ≤ (3/70000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper2 P) (by norm_num : (0 : ℝ) ≤ (3/70000000)))
      (mul_le_mul_of_nonneg_left (upper3 P) (by norm_num : (0 : ℝ) ≤ (3/70000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower4 P) (by norm_num : (0 : ℝ) ≤ (3/700000000)))
      (mul_le_mul_of_nonneg_left (lower5 P) (by norm_num : (0 : ℝ) ≤ (1/70000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper6 P) (by norm_num : (0 : ℝ) ≤ (1/35000000)))
      (mul_le_mul_of_nonneg_left (upper7 P) (by norm_num : (0 : ℝ) ≤ (1/35000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower8 P) (by norm_num : (0 : ℝ) ≤ (1/35000000)))
      (mul_le_mul_of_nonneg_left (lower9 P) (by norm_num : (0 : ℝ) ≤ (1/35000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper10 P) (by norm_num : (0 : ℝ) ≤ (1/70000000)))
      (mul_le_mul_of_nonneg_left (upper11 P) (by norm_num : (0 : ℝ) ≤ (1/70000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper12 P) (by norm_num : (0 : ℝ) ≤ (1/17500000)))
      (mul_le_mul_of_nonneg_left (upper13 P) (by norm_num : (0 : ℝ) ≤ (1/17500000)))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower15 P) (by norm_num : (0 : ℝ) ≤ (1/100000000)))
      (mul_le_mul_of_nonneg_left (lower16 P) (by norm_num : (0 : ℝ) ≤ (1/62500000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper17 P) (by norm_num : (0 : ℝ) ≤ (825089/2000000)))
      (mul_le_mul_of_nonneg_left (lower18 P) (by norm_num : (0 : ℝ) ≤ (3/40000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower19 P) (by norm_num : (0 : ℝ) ≤ (1/20000000)))
      (mul_le_mul_of_nonneg_left (lower20 P) (by norm_num : (0 : ℝ) ≤ (3/40000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower21 P) (by norm_num : (0 : ℝ) ≤ (1/20000000)))
      (mul_le_mul_of_nonneg_left (lower22 P) (by norm_num : (0 : ℝ) ≤ (37/1000000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower23 P) (by norm_num : (0 : ℝ) ≤ (69/1000000000)))
      (mul_le_mul_of_nonneg_left (upper26 P key) (by norm_num : (0 : ℝ) ≤ (1005793/500000000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper28 P key) (by norm_num : (0 : ℝ) ≤ (10049/2500000000000)))
      (mul_le_mul_of_nonneg_left (upper32 P key) (by norm_num : (0 : ℝ) ≤ (2391/312500000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper34 P key) (by norm_num : (0 : ℝ) ≤ (10049/2500000000000)))
      (mul_le_mul_of_nonneg_left (upper36 P key) (by norm_num : (0 : ℝ) ≤ (17549/2500000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper38 P key) (by norm_num : (0 : ℝ) ≤ (10049/2500000000000)))
      (mul_le_mul_of_nonneg_left (upper40 P key) (by norm_num : (0 : ℝ) ≤ (2549/2500000000000)))))))))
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
      (add_le_add (mul_le_mul_of_nonneg_left (q395 P key) (by norm_num : (0 : ℝ) ≤ (585701/10000000)))
      (mul_le_mul_of_nonneg_left (q400 P key) (by norm_num : (0 : ℝ) ≤ (585701/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q416 P key) (by norm_num : (0 : ℝ) ≤ (585701/10000000)))
      (mul_le_mul_of_nonneg_left (q423 P key) (by norm_num : (0 : ℝ) ≤ (585701/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q430 P key) (by norm_num : (0 : ℝ) ≤ (585701/10000000)))
      (mul_le_mul_of_nonneg_left (q437 P key) (by norm_num : (0 : ℝ) ≤ (585701/10000000)))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q443 P key) (by norm_num : (0 : ℝ) ≤ (78343/2500000)))
      (mul_le_mul_of_nonneg_left (q444 P key) (by norm_num : (0 : ℝ) ≤ (272329/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q449 P key) (by norm_num : (0 : ℝ) ≤ (585701/10000000)))
      (mul_le_mul_of_nonneg_left (q572 P) (by norm_num : (0 : ℝ) ≤ (7038417/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q581 P) (by norm_num : (0 : ℝ) ≤ (1659517/10000000)))
      (mul_le_mul_of_nonneg_left (q628 P) (by norm_num : (0 : ℝ) ≤ (2090637/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q637 P) (by norm_num : (0 : ℝ) ≤ (3088089/10000000)))
      (mul_le_mul_of_nonneg_left (q684 P) (by norm_num : (0 : ℝ) ≤ (1324131/10000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q693 P) (by norm_num : (0 : ℝ) ≤ (225833/500000)))
      (mul_le_mul_of_nonneg_left (q748 P) (by norm_num : (0 : ℝ) ≤ (123213/625000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q749 P) (by norm_num : (0 : ℝ) ≤ (3220717/10000000)))
      (mul_le_mul_of_nonneg_left (q757 P) (by norm_num : (0 : ℝ) ≤ (194461/2000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q805 P) (by norm_num : (0 : ℝ) ≤ (906411/10000000)))
      (mul_le_mul_of_nonneg_left (q813 P) (by norm_num : (0 : ℝ) ≤ (3829447/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q871 P) (by norm_num : (0 : ℝ) ≤ (768841/5000000)))
      (mul_le_mul_of_nonneg_left (q1119 P key mark) (by norm_num : (0 : ℝ) ≤ (989939/10000000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q1120 P key mark) (by norm_num : (0 : ℝ) ≤ (111097/1250000)))
      (mul_le_mul_of_nonneg_left (q1268 P) (by norm_num : (0 : ℝ) ≤ (3307287/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper0 P) (by norm_num : (0 : ℝ) ≤ (1/17500000)))
      (mul_le_mul_of_nonneg_left (upper1 P) (by norm_num : (0 : ℝ) ≤ (1/17500000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper2 P) (by norm_num : (0 : ℝ) ≤ (1/17500000)))
      (mul_le_mul_of_nonneg_left (upper3 P) (by norm_num : (0 : ℝ) ≤ (27/350000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper4 P) (by norm_num : (0 : ℝ) ≤ (1/70000000)))
      (mul_le_mul_of_nonneg_left (upper5 P) (by norm_num : (0 : ℝ) ≤ (1/70000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower6 P) (by norm_num : (0 : ℝ) ≤ (1/35000000)))
      (mul_le_mul_of_nonneg_left (lower7 P) (by norm_num : (0 : ℝ) ≤ (1/35000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper8 P) (by norm_num : (0 : ℝ) ≤ (1/35000000)))
      (mul_le_mul_of_nonneg_left (upper9 P) (by norm_num : (0 : ℝ) ≤ (1/35000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower10 P) (by norm_num : (0 : ℝ) ≤ (1/70000000)))
      (mul_le_mul_of_nonneg_left (lower11 P) (by norm_num : (0 : ℝ) ≤ (1/70000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper12 P) (by norm_num : (0 : ℝ) ≤ (3/70000000)))
      (mul_le_mul_of_nonneg_left (upper13 P) (by norm_num : (0 : ℝ) ≤ (3/70000000)))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper15 P) (by norm_num : (0 : ℝ) ≤ (1/50000000)))
      (mul_le_mul_of_nonneg_left (upper16 P) (by norm_num : (0 : ℝ) ≤ (3325291/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper17 P) (by norm_num : (0 : ℝ) ≤ (3/100000000)))
      (mul_le_mul_of_nonneg_left (upper18 P) (by norm_num : (0 : ℝ) ≤ (1/200000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower19 P) (by norm_num : (0 : ℝ) ≤ (1/50000000)))
      (mul_le_mul_of_nonneg_left (upper20 P) (by norm_num : (0 : ℝ) ≤ (1/200000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower21 P) (by norm_num : (0 : ℝ) ≤ (1/40000000)))
      (mul_le_mul_of_nonneg_left (upper22 P) (by norm_num : (0 : ℝ) ≤ (1/40000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper23 P) (by norm_num : (0 : ℝ) ≤ (1/80000000)))
      (mul_le_mul_of_nonneg_left (lower26 P key) (by norm_num : (0 : ℝ) ≤ (6947997/250000000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower28 P key) (by norm_num : (0 : ℝ) ≤ (367/39062500000)))
      (mul_le_mul_of_nonneg_left (lower32 P key) (by norm_num : (0 : ℝ) ≤ (55429/2500000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower34 P key) (by norm_num : (0 : ℝ) ≤ (47929/2500000000000)))
      (mul_le_mul_of_nonneg_left (lower36 P key) (by norm_num : (0 : ℝ) ≤ (55429/2500000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower38 P key) (by norm_num : (0 : ℝ) ≤ (47929/2500000000000)))
      (mul_le_mul_of_nonneg_left (lower40 P key) (by norm_num : (0 : ℝ) ≤ (51587/2500000000000)))))))))
  have th := t3 P
  linarith only [prices,th]

include key mark in
private theorem cap7 : theta P marks 3≤(25201/100000) := by
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q0 P key mark) (by norm_num : (0 : ℝ) ≤ (1/2)))
      (add_le_add (mul_le_mul_of_nonneg_left (q5 P) (by norm_num : (0 : ℝ) ≤ (8853653/10000000)))
      (mul_le_mul_of_nonneg_left (q21 P) (by norm_num : (0 : ℝ) ≤ 1))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q41 P) (by norm_num : (0 : ℝ) ≤ 1))
      (mul_le_mul_of_nonneg_left (q87 P) (by norm_num : (0 : ℝ) ≤ (2706183/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q197 P) (by norm_num : (0 : ℝ) ≤ (990763/5000000)))
      (mul_le_mul_of_nonneg_left (q213 P) (by norm_num : (0 : ℝ) ≤ (990763/5000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q229 P) (by norm_num : (0 : ℝ) ≤ (389959/2500000)))
      (mul_le_mul_of_nonneg_left (q396 P key) (by norm_num : (0 : ℝ) ≤ (722403/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q402 P key) (by norm_num : (0 : ℝ) ≤ (722403/10000000)))
      (mul_le_mul_of_nonneg_left (q414 P key) (by norm_num : (0 : ℝ) ≤ (722403/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q422 P key) (by norm_num : (0 : ℝ) ≤ (12599/500000)))
      (mul_le_mul_of_nonneg_left (q423 P key) (by norm_num : (0 : ℝ) ≤ (470423/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q430 P key) (by norm_num : (0 : ℝ) ≤ (722403/10000000)))
      (mul_le_mul_of_nonneg_left (q437 P key) (by norm_num : (0 : ℝ) ≤ (722403/10000000)))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q444 P key) (by norm_num : (0 : ℝ) ≤ (722403/10000000)))
      (mul_le_mul_of_nonneg_left (q449 P key) (by norm_num : (0 : ℝ) ≤ (722403/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q591 P) (by norm_num : (0 : ℝ) ≤ (75863/400000)))
      (mul_le_mul_of_nonneg_left (q645 P) (by norm_num : (0 : ℝ) ≤ (103133/250000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q653 P) (by norm_num : (0 : ℝ) ≤ (190601/1000000)))
      (mul_le_mul_of_nonneg_left (q692 P) (by norm_num : (0 : ℝ) ≤ (214493/1000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q693 P) (by norm_num : (0 : ℝ) ≤ (117387/5000000)))
      (mul_le_mul_of_nonneg_left (q701 P) (by norm_num : (0 : ℝ) ≤ (5080197/10000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q748 P) (by norm_num : (0 : ℝ) ≤ (5002073/10000000)))
      (mul_le_mul_of_nonneg_left (q749 P) (by norm_num : (0 : ℝ) ≤ (332669/2000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q757 P) (by norm_num : (0 : ℝ) ≤ (444611/2000000)))
      (mul_le_mul_of_nonneg_left (q804 P) (by norm_num : (0 : ℝ) ≤ (974041/2500000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q805 P) (by norm_num : (0 : ℝ) ≤ (887871/2000000)))
      (mul_le_mul_of_nonneg_left (q852 P) (by norm_num : (0 : ℝ) ≤ (3798343/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q853 P) (by norm_num : (0 : ℝ) ≤ (17861/250000)))
      (mul_le_mul_of_nonneg_left (q861 P) (by norm_num : (0 : ℝ) ≤ (937327/5000000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q1161 P key mark) (by norm_num : (0 : ℝ) ≤ (389959/2000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (q1245 P key mark) (by norm_num : (0 : ℝ) ≤ (16707/250000)))
      (mul_le_mul_of_nonneg_left (q1246 P key mark) (by norm_num : (0 : ℝ) ≤ (34757/625000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q1268 P) (by norm_num : (0 : ℝ) ≤ (734101/625000)))
      (mul_le_mul_of_nonneg_left (upper0 P) (by norm_num : (0 : ℝ) ≤ (1/43750000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper1 P) (by norm_num : (0 : ℝ) ≤ (3/70000000)))
      (mul_le_mul_of_nonneg_left (upper2 P) (by norm_num : (0 : ℝ) ≤ (3/70000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper3 P) (by norm_num : (0 : ℝ) ≤ (3/70000000)))
      (mul_le_mul_of_nonneg_left (upper4 P) (by norm_num : (0 : ℝ) ≤ (23/350000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper5 P) (by norm_num : (0 : ℝ) ≤ (3/35000000)))
      (mul_le_mul_of_nonneg_left (upper6 P) (by norm_num : (0 : ℝ) ≤ (1/35000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper7 P) (by norm_num : (0 : ℝ) ≤ (1/35000000)))
      (mul_le_mul_of_nonneg_left (upper8 P) (by norm_num : (0 : ℝ) ≤ (1/14000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper9 P) (by norm_num : (0 : ℝ) ≤ (1/14000000)))
      (mul_le_mul_of_nonneg_left (upper10 P) (by norm_num : (0 : ℝ) ≤ (1/70000000)))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper11 P) (by norm_num : (0 : ℝ) ≤ (1/70000000)))
      (mul_le_mul_of_nonneg_left (lower12 P) (by norm_num : (0 : ℝ) ≤ (3/70000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower13 P) (by norm_num : (0 : ℝ) ≤ (3/70000000)))
      (mul_le_mul_of_nonneg_left (lower16 P) (by norm_num : (0 : ℝ) ≤ (33/1000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper18 P) (by norm_num : (0 : ℝ) ≤ (13/400000000)))
      (mul_le_mul_of_nonneg_left (upper20 P) (by norm_num : (0 : ℝ) ≤ (1/40000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower21 P) (by norm_num : (0 : ℝ) ≤ (1/40000000)))
      (mul_le_mul_of_nonneg_left (lower22 P) (by norm_num : (0 : ℝ) ≤ (21/500000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper23 P) (by norm_num : (0 : ℝ) ≤ (19/1000000000)))
      (mul_le_mul_of_nonneg_left (lower26 P key) (by norm_num : (0 : ℝ) ≤ (3052147/125000000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower28 P key) (by norm_num : (0 : ℝ) ≤ (32487/2500000000000)))
      (mul_le_mul_of_nonneg_left (lower32 P key) (by norm_num : (0 : ℝ) ≤ (5233/312500000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower34 P key) (by norm_num : (0 : ℝ) ≤ (39457/2500000000000)))
      (mul_le_mul_of_nonneg_left (lower36 P key) (by norm_num : (0 : ℝ) ≤ (47487/2500000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower38 P key) (by norm_num : (0 : ℝ) ≤ (39987/2500000000000)))
      (mul_le_mul_of_nonneg_left (lower40 P key) (by norm_num : (0 : ℝ) ≤ (32487/2500000000000)))))))))
  have th := t3 P
  linarith only [prices,th]

include key mark in
private theorem cap8 : (2433/12500)≤theta P marks 4 := by
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q0 P key mark) (by norm_num : (0 : ℝ) ≤ (226767/625000)))
      (add_le_add (mul_le_mul_of_nonneg_left (q25 P) (by norm_num : (0 : ℝ) ≤ (31939/625000)))
      (mul_le_mul_of_nonneg_left (q41 P) (by norm_num : (0 : ℝ) ≤ (31939/625000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q85 P) (by norm_num : (0 : ℝ) ≤ (977003/10000000)))
      (mul_le_mul_of_nonneg_left (q231 P) (by norm_num : (0 : ℝ) ≤ (977003/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q395 P key) (by norm_num : (0 : ℝ) ≤ (102587/1250000)))
      (mul_le_mul_of_nonneg_left (q401 P key) (by norm_num : (0 : ℝ) ≤ (102587/1250000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q416 P key) (by norm_num : (0 : ℝ) ≤ (102587/1250000)))
      (mul_le_mul_of_nonneg_left (q423 P key) (by norm_num : (0 : ℝ) ≤ (102587/1250000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q430 P key) (by norm_num : (0 : ℝ) ≤ (102587/1250000)))
      (mul_le_mul_of_nonneg_left (q437 P key) (by norm_num : (0 : ℝ) ≤ (102587/1250000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q443 P key) (by norm_num : (0 : ℝ) ≤ (102587/1250000)))
      (mul_le_mul_of_nonneg_left (q449 P key) (by norm_num : (0 : ℝ) ≤ (102587/1250000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q572 P) (by norm_num : (0 : ℝ) ≤ (7088677/10000000)))
      (mul_le_mul_of_nonneg_left (q573 P) (by norm_num : (0 : ℝ) ≤ (1517611/5000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q581 P) (by norm_num : (0 : ℝ) ≤ (676983/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (q628 P) (by norm_num : (0 : ℝ) ≤ (6185539/10000000)))
      (mul_le_mul_of_nonneg_left (q637 P) (by norm_num : (0 : ℝ) ≤ (2081887/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q684 P) (by norm_num : (0 : ℝ) ≤ (3328397/10000000)))
      (mul_le_mul_of_nonneg_left (q693 P) (by norm_num : (0 : ℝ) ≤ (1118469/2000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q740 P) (by norm_num : (0 : ℝ) ≤ (235627/5000000)))
      (mul_le_mul_of_nonneg_left (q749 P) (by norm_num : (0 : ℝ) ≤ (7020917/10000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q805 P) (by norm_num : (0 : ℝ) ≤ (367771/1000000)))
      (mul_le_mul_of_nonneg_left (q813 P) (by norm_num : (0 : ℝ) ≤ (1168113/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q814 P) (by norm_num : (0 : ℝ) ≤ (49663/10000000)))
      (mul_le_mul_of_nonneg_left (q870 P) (by norm_num : (0 : ℝ) ≤ (720731/2000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q878 P) (by norm_num : (0 : ℝ) ≤ (54369/10000000)))
      (mul_le_mul_of_nonneg_left (q1163 P key mark) (by norm_num : (0 : ℝ) ≤ (130267/2000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q1213 P key mark) (by norm_num : (0 : ℝ) ≤ (2044097/10000000)))
      (mul_le_mul_of_nonneg_left (q1268 P) (by norm_num : (0 : ℝ) ≤ (1158757/2500000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper0 P) (by norm_num : (0 : ℝ) ≤ (9/280000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (upper1 P) (by norm_num : (0 : ℝ) ≤ (1/17500000)))
      (mul_le_mul_of_nonneg_left (upper2 P) (by norm_num : (0 : ℝ) ≤ (1/17500000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper3 P) (by norm_num : (0 : ℝ) ≤ (9/280000000)))
      (mul_le_mul_of_nonneg_left (upper4 P) (by norm_num : (0 : ℝ) ≤ (9/140000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper5 P) (by norm_num : (0 : ℝ) ≤ (1/70000000)))
      (mul_le_mul_of_nonneg_left (upper6 P) (by norm_num : (0 : ℝ) ≤ (1/14000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper7 P) (by norm_num : (0 : ℝ) ≤ (1/14000000)))
      (mul_le_mul_of_nonneg_left (upper8 P) (by norm_num : (0 : ℝ) ≤ (1/35000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper9 P) (by norm_num : (0 : ℝ) ≤ (1/35000000)))
      (mul_le_mul_of_nonneg_left (lower10 P) (by norm_num : (0 : ℝ) ≤ (1/70000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower11 P) (by norm_num : (0 : ℝ) ≤ (1/70000000)))
      (mul_le_mul_of_nonneg_left (upper12 P) (by norm_num : (0 : ℝ) ≤ (3/70000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper13 P) (by norm_num : (0 : ℝ) ≤ (3/70000000)))
      (mul_le_mul_of_nonneg_left (upper14 P) (by norm_num : (0 : ℝ) ≤ (1/10000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper15 P) (by norm_num : (0 : ℝ) ≤ (3/20000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (lower16 P) (by norm_num : (0 : ℝ) ≤ (1/200000000)))
      (mul_le_mul_of_nonneg_left (lower17 P) (by norm_num : (0 : ℝ) ≤ (1/200000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper18 P) (by norm_num : (0 : ℝ) ≤ (37/1000000000)))
      (mul_le_mul_of_nonneg_left (upper19 P) (by norm_num : (0 : ℝ) ≤ (1/40000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper20 P) (by norm_num : (0 : ℝ) ≤ (1/40000000)))
      (mul_le_mul_of_nonneg_left (upper22 P) (by norm_num : (0 : ℝ) ≤ (1/40000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper23 P) (by norm_num : (0 : ℝ) ≤ (41/400000000)))
      (mul_le_mul_of_nonneg_left (upper26 P key) (by norm_num : (0 : ℝ) ≤ (5080491/200000000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper28 P key) (by norm_num : (0 : ℝ) ≤ (8593/625000000000)))
      (mul_le_mul_of_nonneg_left (upper32 P key) (by norm_num : (0 : ℝ) ≤ (15679/625000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper34 P key) (by norm_num : (0 : ℝ) ≤ (15679/625000000000)))
      (mul_le_mul_of_nonneg_left (upper36 P key) (by norm_num : (0 : ℝ) ≤ (15679/625000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper38 P key) (by norm_num : (0 : ℝ) ≤ (8777/312500000000)))
      (mul_le_mul_of_nonneg_left (upper40 P key) (by norm_num : (0 : ℝ) ≤ (12343/625000000000)))))))))
  have th := t4 P
  linarith only [prices,th]

include key mark in
private theorem cap9 : theta P marks 4≤(3361/12500) := by
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q0 P key mark) (by norm_num : (0 : ℝ) ≤ (237867/400000)))
      (mul_le_mul_of_nonneg_left (q21 P) (by norm_num : (0 : ℝ) ≤ (2336611/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q37 P) (by norm_num : (0 : ℝ) ≤ (2336611/5000000)))
      (mul_le_mul_of_nonneg_left (q87 P) (by norm_num : (0 : ℝ) ≤ (1500053/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q227 P) (by norm_num : (0 : ℝ) ≤ (1500053/5000000)))
      (mul_le_mul_of_nonneg_left (q398 P key) (by norm_num : (0 : ℝ) ≤ (564309/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q401 P key) (by norm_num : (0 : ℝ) ≤ (101161/10000000)))
      (mul_le_mul_of_nonneg_left (q402 P key) (by norm_num : (0 : ℝ) ≤ (513729/5000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q414 P key) (by norm_num : (0 : ℝ) ≤ (564309/5000000)))
      (mul_le_mul_of_nonneg_left (q422 P key) (by norm_num : (0 : ℝ) ≤ (564309/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q429 P key) (by norm_num : (0 : ℝ) ≤ (1010853/10000000)))
      (mul_le_mul_of_nonneg_left (q430 P key) (by norm_num : (0 : ℝ) ≤ (23553/2000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q437 P key) (by norm_num : (0 : ℝ) ≤ (564309/5000000)))
      (mul_le_mul_of_nonneg_left (q444 P key) (by norm_num : (0 : ℝ) ≤ (564309/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q449 P key) (by norm_num : (0 : ℝ) ≤ (564309/5000000)))
      (mul_le_mul_of_nonneg_left (q584 P) (by norm_num : (0 : ℝ) ≤ (943933/10000000)))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q591 P) (by norm_num : (0 : ℝ) ≤ (874707/5000000)))
      (mul_le_mul_of_nonneg_left (q645 P) (by norm_num : (0 : ℝ) ≤ (4701401/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q653 P) (by norm_num : (0 : ℝ) ≤ (527411/10000000)))
      (mul_le_mul_of_nonneg_left (q654 P) (by norm_num : (0 : ℝ) ≤ (1893213/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q693 P) (by norm_num : (0 : ℝ) ≤ (186509/1000000)))
      (mul_le_mul_of_nonneg_left (q701 P) (by norm_num : (0 : ℝ) ≤ (3342753/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q749 P) (by norm_num : (0 : ℝ) ≤ (1537701/2500000)))
      (mul_le_mul_of_nonneg_left (q757 P) (by norm_num : (0 : ℝ) ≤ (3828363/10000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q804 P) (by norm_num : (0 : ℝ) ≤ (2857143/10000000)))
      (mul_le_mul_of_nonneg_left (q805 P) (by norm_num : (0 : ℝ) ≤ (473711/625000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q813 P) (by norm_num : (0 : ℝ) ≤ (971221/10000000)))
      (mul_le_mul_of_nonneg_left (q853 P) (by norm_num : (0 : ℝ) ≤ (2459051/2500000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q1035 P key mark) (by norm_num : (0 : ℝ) ≤ (6401/312500)))
      (mul_le_mul_of_nonneg_left (q1119 P key mark) (by norm_num : (0 : ℝ) ≤ (3750133/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q1203 P key mark) (by norm_num : (0 : ℝ) ≤ (943281/5000000)))
      (mul_le_mul_of_nonneg_left (q1245 P key mark) (by norm_num : (0 : ℝ) ≤ (3750133/10000000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q1268 P) (by norm_num : (0 : ℝ) ≤ (12836311/10000000)))
      (mul_le_mul_of_nonneg_left (upper0 P) (by norm_num : (0 : ℝ) ≤ (29/350000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper1 P) (by norm_num : (0 : ℝ) ≤ (3/70000000)))
      (mul_le_mul_of_nonneg_left (upper2 P) (by norm_num : (0 : ℝ) ≤ (3/70000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper3 P) (by norm_num : (0 : ℝ) ≤ (29/350000000)))
      (mul_le_mul_of_nonneg_left (upper4 P) (by norm_num : (0 : ℝ) ≤ (1/21875000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper5 P) (by norm_num : (0 : ℝ) ≤ (3/35000000)))
      (mul_le_mul_of_nonneg_left (upper6 P) (by norm_num : (0 : ℝ) ≤ (1/35000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper7 P) (by norm_num : (0 : ℝ) ≤ (1/35000000)))
      (mul_le_mul_of_nonneg_left (upper8 P) (by norm_num : (0 : ℝ) ≤ (1/14000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper9 P) (by norm_num : (0 : ℝ) ≤ (1/14000000)))
      (mul_le_mul_of_nonneg_left (upper10 P) (by norm_num : (0 : ℝ) ≤ (1/8750000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper11 P) (by norm_num : (0 : ℝ) ≤ (1/8750000)))
      (mul_le_mul_of_nonneg_left (lower12 P) (by norm_num : (0 : ℝ) ≤ (3/70000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower13 P) (by norm_num : (0 : ℝ) ≤ (3/70000000)))
      (mul_le_mul_of_nonneg_left (upper14 P) (by norm_num : (0 : ℝ) ≤ (1/10000000)))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper15 P) (by norm_num : (0 : ℝ) ≤ (3/50000000)))
      (mul_le_mul_of_nonneg_left (upper16 P) (by norm_num : (0 : ℝ) ≤ (43/1000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper17 P) (by norm_num : (0 : ℝ) ≤ (43/1000000000)))
      (mul_le_mul_of_nonneg_left (upper18 P) (by norm_num : (0 : ℝ) ≤ (1/20000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper19 P) (by norm_num : (0 : ℝ) ≤ (1/40000000)))
      (mul_le_mul_of_nonneg_left (upper20 P) (by norm_num : (0 : ℝ) ≤ (1/20000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper21 P) (by norm_num : (0 : ℝ) ≤ (3/40000000)))
      (mul_le_mul_of_nonneg_left (lower22 P) (by norm_num : (0 : ℝ) ≤ (1/40000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper23 P) (by norm_num : (0 : ℝ) ≤ (7/200000000)))
      (mul_le_mul_of_nonneg_left (upper26 P key) (by norm_num : (0 : ℝ) ≤ (888413/25000000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower28 P key) (by norm_num : (0 : ℝ) ≤ (35157/1000000000000)))
      (mul_le_mul_of_nonneg_left (upper29 P) (by norm_num : (0 : ℝ) ≤ (1/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper32 P key) (by norm_num : (0 : ℝ) ≤ (3027/312500000000)))
      (mul_le_mul_of_nonneg_left (upper34 P key) (by norm_num : (0 : ℝ) ≤ (36951/2500000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper36 P key) (by norm_num : (0 : ℝ) ≤ (61197/5000000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (upper38 P key) (by norm_num : (0 : ℝ) ≤ (14139/1250000000000)))
      (mul_le_mul_of_nonneg_left (upper40 P key) (by norm_num : (0 : ℝ) ≤ (25389/1250000000000))))))))))
  have th := t4 P
  linarith only [prices,th]

include key mark in
private theorem cap10 : (26091/100000)≤theta P marks 5 := by
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q0 P key mark) (by norm_num : (0 : ℝ) ≤ (1523913/5000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (q25 P) (by norm_num : (0 : ℝ) ≤ (305451/5000000)))
      (mul_le_mul_of_nonneg_left (q41 P) (by norm_num : (0 : ℝ) ≤ (305451/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q85 P) (by norm_num : (0 : ℝ) ≤ (7004231/10000000)))
      (mul_le_mul_of_nonneg_left (q87 P) (by norm_num : (0 : ℝ) ≤ (2995769/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q101 P) (by norm_num : (0 : ℝ) ≤ (241891/1000000)))
      (mul_le_mul_of_nonneg_left (q117 P) (by norm_num : (0 : ℝ) ≤ (241891/1000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q133 P) (by norm_num : (0 : ℝ) ≤ (241891/1000000)))
      (mul_le_mul_of_nonneg_left (q149 P) (by norm_num : (0 : ℝ) ≤ (241891/1000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q165 P) (by norm_num : (0 : ℝ) ≤ (241891/1000000)))
      (mul_le_mul_of_nonneg_left (q181 P) (by norm_num : (0 : ℝ) ≤ (241891/1000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q396 P key) (by norm_num : (0 : ℝ) ≤ (229801/5000000)))
      (mul_le_mul_of_nonneg_left (q402 P key) (by norm_num : (0 : ℝ) ≤ (229801/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q414 P key) (by norm_num : (0 : ℝ) ≤ (229801/5000000)))
      (mul_le_mul_of_nonneg_left (q423 P key) (by norm_num : (0 : ℝ) ≤ (229801/5000000)))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q430 P key) (by norm_num : (0 : ℝ) ≤ (229801/5000000)))
      (mul_le_mul_of_nonneg_left (q437 P key) (by norm_num : (0 : ℝ) ≤ (229801/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q444 P key) (by norm_num : (0 : ℝ) ≤ (229801/5000000)))
      (mul_le_mul_of_nonneg_left (q449 P key) (by norm_num : (0 : ℝ) ≤ (229801/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q583 P) (by norm_num : (0 : ℝ) ≤ (9653/80000)))
      (mul_le_mul_of_nonneg_left (q628 P) (by norm_num : (0 : ℝ) ≤ (205961/312500))))
      (add_le_add (mul_le_mul_of_nonneg_left (q637 P) (by norm_num : (0 : ℝ) ≤ (96049/1250000)))
      (mul_le_mul_of_nonneg_left (q684 P) (by norm_num : (0 : ℝ) ≤ (3733609/10000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q693 P) (by norm_num : (0 : ℝ) ≤ (549241/2500000)))
      (mul_le_mul_of_nonneg_left (q740 P) (by norm_num : (0 : ℝ) ≤ (438233/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q749 P) (by norm_num : (0 : ℝ) ≤ (725107/2000000)))
      (mul_le_mul_of_nonneg_left (q804 P) (by norm_num : (0 : ℝ) ≤ (2857143/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q805 P) (by norm_num : (0 : ℝ) ≤ (1428571/10000000)))
      (mul_le_mul_of_nonneg_left (q813 P) (by norm_num : (0 : ℝ) ≤ (9653/80000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q869 P) (by norm_num : (0 : ℝ) ≤ (507971/1250000)))
      (mul_le_mul_of_nonneg_left (q1207 P key mark) (by norm_num : (0 : ℝ) ≤ (1074961/10000000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q1208 P key mark) (by norm_num : (0 : ℝ) ≤ (83863/2000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (q1213 P key mark) (by norm_num : (0 : ℝ) ≤ (265009/5000000)))
      (mul_le_mul_of_nonneg_left (q1268 P) (by norm_num : (0 : ℝ) ≤ (507971/1250000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper0 P) (by norm_num : (0 : ℝ) ≤ (9/280000000)))
      (mul_le_mul_of_nonneg_left (upper1 P) (by norm_num : (0 : ℝ) ≤ (1/17500000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper2 P) (by norm_num : (0 : ℝ) ≤ (1/17500000)))
      (mul_le_mul_of_nonneg_left (upper3 P) (by norm_num : (0 : ℝ) ≤ (9/280000000))))))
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
      (add_le_add (mul_le_mul_of_nonneg_left (upper16 P) (by norm_num : (0 : ℝ) ≤ (3/100000000)))
      (mul_le_mul_of_nonneg_left (upper17 P) (by norm_num : (0 : ℝ) ≤ (3/100000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper18 P) (by norm_num : (0 : ℝ) ≤ (13/2000000000)))
      (mul_le_mul_of_nonneg_left (lower19 P) (by norm_num : (0 : ℝ) ≤ (1/50000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower20 P) (by norm_num : (0 : ℝ) ≤ (9/200000000)))
      (mul_le_mul_of_nonneg_left (lower21 P) (by norm_num : (0 : ℝ) ≤ (1/50000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper22 P) (by norm_num : (0 : ℝ) ≤ (1/40000000)))
      (mul_le_mul_of_nonneg_left (lower26 P key) (by norm_num : (0 : ℝ) ≤ (22342297/1000000000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower28 P key) (by norm_num : (0 : ℝ) ≤ (16829/1250000000000)))
      (mul_le_mul_of_nonneg_left (lower32 P key) (by norm_num : (0 : ℝ) ≤ (4197/312500000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower34 P key) (by norm_num : (0 : ℝ) ≤ (16829/1250000000000)))
      (mul_le_mul_of_nonneg_left (lower36 P key) (by norm_num : (0 : ℝ) ≤ (13079/1250000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower38 P key) (by norm_num : (0 : ℝ) ≤ (16829/1250000000000)))
      (mul_le_mul_of_nonneg_left (lower40 P key) (by norm_num : (0 : ℝ) ≤ (20579/1250000000000)))))))))
  have th := t5 P
  linarith only [prices,th]

include key mark in
private theorem cap11 : theta P marks 5≤(15911/50000) := by
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q0 P key mark) (by norm_num : (0 : ℝ) ≤ (1823913/5000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (q23 P) (by norm_num : (0 : ℝ) ≤ (1230973/5000000)))
      (mul_le_mul_of_nonneg_left (q39 P) (by norm_num : (0 : ℝ) ≤ (1230973/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q69 P) (by norm_num : (0 : ℝ) ≤ (2857143/10000000)))
      (mul_le_mul_of_nonneg_left (q197 P) (by norm_num : (0 : ℝ) ≤ (1428571/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q213 P) (by norm_num : (0 : ℝ) ≤ (1428571/10000000)))
      (mul_le_mul_of_nonneg_left (q227 P) (by norm_num : (0 : ℝ) ≤ (7142857/10000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q315 P key mark) (by norm_num : (0 : ℝ) ≤ (240249/10000000)))
      (mul_le_mul_of_nonneg_left (q398 P key) (by norm_num : (0 : ℝ) ≤ (689403/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q400 P key) (by norm_num : (0 : ℝ) ≤ (689403/10000000)))
      (mul_le_mul_of_nonneg_left (q414 P key) (by norm_num : (0 : ℝ) ≤ (689403/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q422 P key) (by norm_num : (0 : ℝ) ≤ (689403/10000000)))
      (mul_le_mul_of_nonneg_left (q429 P key) (by norm_num : (0 : ℝ) ≤ (689403/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q437 P key) (by norm_num : (0 : ℝ) ≤ (689403/10000000)))
      (mul_le_mul_of_nonneg_left (q444 P key) (by norm_num : (0 : ℝ) ≤ (689403/10000000)))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q449 P key) (by norm_num : (0 : ℝ) ≤ (689403/10000000)))
      (mul_le_mul_of_nonneg_left (q575 P) (by norm_num : (0 : ℝ) ≤ (270559/2000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q583 P) (by norm_num : (0 : ℝ) ≤ (457143/10000000)))
      (mul_le_mul_of_nonneg_left (q654 P) (by norm_num : (0 : ℝ) ≤ (604969/2500000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q661 P) (by norm_num : (0 : ℝ) ≤ (16569/400000)))
      (mul_le_mul_of_nonneg_left (q662 P) (by norm_num : (0 : ℝ) ≤ (50551/1250000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q701 P) (by norm_num : (0 : ℝ) ≤ (1992827/5000000)))
      (mul_le_mul_of_nonneg_left (q702 P) (by norm_num : (0 : ℝ) ≤ (18273/2000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q710 P) (by norm_num : (0 : ℝ) ≤ (295031/5000000)))
      (mul_le_mul_of_nonneg_left (q749 P) (by norm_num : (0 : ℝ) ≤ (923913/2500000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q757 P) (by norm_num : (0 : ℝ) ≤ (6/25)))
      (mul_le_mul_of_nonneg_left (q805 P) (by norm_num : (0 : ℝ) ≤ (1523913/2500000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q855 P) (by norm_num : (0 : ℝ) ≤ (904969/5000000)))
      (mul_le_mul_of_nonneg_left (q1035 P key mark) (by norm_num : (0 : ℝ) ≤ (2379067/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q1157 P key mark) (by norm_num : (0 : ℝ) ≤ (4601739/10000000)))
      (mul_le_mul_of_nonneg_left (q1203 P key mark) (by norm_num : (0 : ℝ) ≤ (29669/2500000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q1209 P key mark) (by norm_num : (0 : ℝ) ≤ (579689/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (q1268 P) (by norm_num : (0 : ℝ) ≤ (1790559/2000000)))
      (mul_le_mul_of_nonneg_left (upper0 P) (by norm_num : (0 : ℝ) ≤ (29/350000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper1 P) (by norm_num : (0 : ℝ) ≤ (3/70000000)))
      (mul_le_mul_of_nonneg_left (upper2 P) (by norm_num : (0 : ℝ) ≤ (3/70000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper3 P) (by norm_num : (0 : ℝ) ≤ (29/350000000)))
      (mul_le_mul_of_nonneg_left (lower4 P) (by norm_num : (0 : ℝ) ≤ (9/140000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower5 P) (by norm_num : (0 : ℝ) ≤ (1/70000000)))
      (mul_le_mul_of_nonneg_left (upper6 P) (by norm_num : (0 : ℝ) ≤ (1/35000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper7 P) (by norm_num : (0 : ℝ) ≤ (1/35000000)))
      (mul_le_mul_of_nonneg_left (lower8 P) (by norm_num : (0 : ℝ) ≤ (1/35000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower9 P) (by norm_num : (0 : ℝ) ≤ (1/35000000)))
      (mul_le_mul_of_nonneg_left (upper10 P) (by norm_num : (0 : ℝ) ≤ (1/70000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper11 P) (by norm_num : (0 : ℝ) ≤ (1/70000000)))
      (mul_le_mul_of_nonneg_left (upper12 P) (by norm_num : (0 : ℝ) ≤ (1/17500000)))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper13 P) (by norm_num : (0 : ℝ) ≤ (1/17500000)))
      (mul_le_mul_of_nonneg_left (lower15 P) (by norm_num : (0 : ℝ) ≤ (1/20000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper16 P) (by norm_num : (0 : ℝ) ≤ (3/40000000)))
      (mul_le_mul_of_nonneg_left (upper17 P) (by norm_num : (0 : ℝ) ≤ (3/40000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower18 P) (by norm_num : (0 : ℝ) ≤ (53/1000000000)))
      (mul_le_mul_of_nonneg_left (upper19 P) (by norm_num : (0 : ℝ) ≤ (1/20000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower20 P) (by norm_num : (0 : ℝ) ≤ (1/40000000)))
      (mul_le_mul_of_nonneg_left (upper22 P) (by norm_num : (0 : ℝ) ≤ (9/500000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower23 P) (by norm_num : (0 : ℝ) ≤ (9/200000000)))
      (mul_le_mul_of_nonneg_left (lower26 P key) (by norm_num : (0 : ℝ) ≤ (304193573/5000000000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower28 P key) (by norm_num : (0 : ℝ) ≤ (1027/78125000000)))
      (mul_le_mul_of_nonneg_left (lower32 P key) (by norm_num : (0 : ℝ) ≤ (1027/78125000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower34 P key) (by norm_num : (0 : ℝ) ≤ (91983/5000000000000)))
      (mul_le_mul_of_nonneg_left (lower36 P key) (by norm_num : (0 : ℝ) ≤ (71983/5000000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower38 P key) (by norm_num : (0 : ℝ) ≤ (50487/2500000000000)))
      (mul_le_mul_of_nonneg_left (lower40 P key) (by norm_num : (0 : ℝ) ≤ (50487/2500000000000)))))))))
  have th := t5 P
  linarith only [prices,th]

include key mark in
private theorem cap12 : (32747/100000)≤theta P marks 6 := by
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q0 P key mark) (by norm_num : (0 : ℝ) ≤ (1723509/5000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (q23 P) (by norm_num : (0 : ℝ) ≤ (780571/10000000)))
      (mul_le_mul_of_nonneg_left (q41 P) (by norm_num : (0 : ℝ) ≤ (357813/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q43 P) (by norm_num : (0 : ℝ) ≤ (422757/10000000)))
      (mul_le_mul_of_nonneg_left (q89 P) (by norm_num : (0 : ℝ) ≤ (22453/400000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q229 P) (by norm_num : (0 : ℝ) ≤ (22453/400000)))
      (mul_le_mul_of_nonneg_left (q395 P key) (by norm_num : (0 : ℝ) ≤ (21809/1250000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q396 P key) (by norm_num : (0 : ℝ) ≤ (302613/5000000)))
      (mul_le_mul_of_nonneg_left (q401 P key) (by norm_num : (0 : ℝ) ≤ (389849/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q414 P key) (by norm_num : (0 : ℝ) ≤ (389849/5000000)))
      (mul_le_mul_of_nonneg_left (q423 P key) (by norm_num : (0 : ℝ) ≤ (389849/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q430 P key) (by norm_num : (0 : ℝ) ≤ (389849/5000000)))
      (mul_le_mul_of_nonneg_left (q437 P key) (by norm_num : (0 : ℝ) ≤ (389849/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q444 P key) (by norm_num : (0 : ℝ) ≤ (389849/5000000)))
      (mul_le_mul_of_nonneg_left (q449 P key) (by norm_num : (0 : ℝ) ≤ (389849/5000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q599 P) (by norm_num : (0 : ℝ) ≤ (511749/2500000)))
      (add_le_add (mul_le_mul_of_nonneg_left (q628 P) (by norm_num : (0 : ℝ) ≤ (8571429/10000000)))
      (mul_le_mul_of_nonneg_left (q637 P) (by norm_num : (0 : ℝ) ≤ (2608321/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q684 P) (by norm_num : (0 : ℝ) ≤ (2857143/5000000)))
      (mul_le_mul_of_nonneg_left (q693 P) (by norm_num : (0 : ℝ) ≤ (1009223/2500000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q740 P) (by norm_num : (0 : ℝ) ≤ (2857143/10000000)))
      (mul_le_mul_of_nonneg_left (q749 P) (by norm_num : (0 : ℝ) ≤ (683183/1250000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q805 P) (by norm_num : (0 : ℝ) ≤ (1378807/2000000)))
      (mul_le_mul_of_nonneg_left (q861 P) (by norm_num : (0 : ℝ) ≤ (3572137/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q862 P) (by norm_num : (0 : ℝ) ≤ (666001/5000000)))
      (mul_le_mul_of_nonneg_left (q1125 P key mark) (by norm_num : (0 : ℝ) ≤ (80763/2500000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q1167 P key mark) (by norm_num : (0 : ℝ) ≤ (94651/2500000)))
      (mul_le_mul_of_nonneg_left (q1207 P key mark) (by norm_num : (0 : ℝ) ≤ (1987049/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q1208 P key mark) (by norm_num : (0 : ℝ) ≤ (50733/10000000)))
      (mul_le_mul_of_nonneg_left (q1250 P key mark) (by norm_num : (0 : ℝ) ≤ (129221/2500000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q1268 P) (by norm_num : (0 : ℝ) ≤ (683183/1250000)))
      (add_le_add (mul_le_mul_of_nonneg_left (lower0 P) (by norm_num : (0 : ℝ) ≤ (1/56000000)))
      (mul_le_mul_of_nonneg_left (lower1 P) (by norm_num : (0 : ℝ) ≤ (3/70000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper2 P) (by norm_num : (0 : ℝ) ≤ (1/17500000)))
      (mul_le_mul_of_nonneg_left (upper3 P) (by norm_num : (0 : ℝ) ≤ (31/1400000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower4 P) (by norm_num : (0 : ℝ) ≤ (1/175000000)))
      (mul_le_mul_of_nonneg_left (upper5 P) (by norm_num : (0 : ℝ) ≤ (1/70000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower6 P) (by norm_num : (0 : ℝ) ≤ (1/35000000)))
      (mul_le_mul_of_nonneg_left (lower7 P) (by norm_num : (0 : ℝ) ≤ (1/35000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper8 P) (by norm_num : (0 : ℝ) ≤ (1/35000000)))
      (mul_le_mul_of_nonneg_left (upper9 P) (by norm_num : (0 : ℝ) ≤ (1/35000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower10 P) (by norm_num : (0 : ℝ) ≤ (1/70000000)))
      (mul_le_mul_of_nonneg_left (lower11 P) (by norm_num : (0 : ℝ) ≤ (1/70000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper12 P) (by norm_num : (0 : ℝ) ≤ (3/70000000)))
      (mul_le_mul_of_nonneg_left (upper13 P) (by norm_num : (0 : ℝ) ≤ (3/70000000)))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper15 P) (by norm_num : (0 : ℝ) ≤ (1/50000000)))
      (mul_le_mul_of_nonneg_left (lower16 P) (by norm_num : (0 : ℝ) ≤ (3/400000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper17 P) (by norm_num : (0 : ℝ) ≤ (1/8000000)))
      (mul_le_mul_of_nonneg_left (lower18 P) (by norm_num : (0 : ℝ) ≤ (1/20000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper19 P) (by norm_num : (0 : ℝ) ≤ (1/40000000)))
      (mul_le_mul_of_nonneg_left (upper20 P) (by norm_num : (0 : ℝ) ≤ (1/20000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper21 P) (by norm_num : (0 : ℝ) ≤ (1/40000000)))
      (mul_le_mul_of_nonneg_left (upper22 P) (by norm_num : (0 : ℝ) ≤ (1/20000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper23 P) (by norm_num : (0 : ℝ) ≤ (1/40000000)))
      (mul_le_mul_of_nonneg_left (lower26 P key) (by norm_num : (0 : ℝ) ≤ (44561127/5000000000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower28 P key) (by norm_num : (0 : ℝ) ≤ (32989/2500000000000)))
      (mul_le_mul_of_nonneg_left (lower32 P key) (by norm_num : (0 : ℝ) ≤ (233/19531250000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower34 P key) (by norm_num : (0 : ℝ) ≤ (16771/1250000000000)))
      (mul_le_mul_of_nonneg_left (lower36 P key) (by norm_num : (0 : ℝ) ≤ (20521/1250000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower38 P key) (by norm_num : (0 : ℝ) ≤ (16771/1250000000000)))
      (mul_le_mul_of_nonneg_left (lower40 P key) (by norm_num : (0 : ℝ) ≤ (20521/1250000000000)))))))))
  have th := t6 P
  linarith only [prices,th]

include key mark in
private theorem cap13 : theta P marks 6≤(243/625) := by
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q0 P key mark) (by norm_num : (0 : ℝ) ≤ (1873789/5000000)))
      (mul_le_mul_of_nonneg_left (q23 P) (by norm_num : (0 : ℝ) ≤ (2700957/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q39 P) (by norm_num : (0 : ℝ) ≤ (2700957/10000000)))
      (mul_le_mul_of_nonneg_left (q83 P) (by norm_num : (0 : ℝ) ≤ (2673067/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q229 P) (by norm_num : (0 : ℝ) ≤ (2673067/5000000)))
      (mul_le_mul_of_nonneg_left (q398 P key) (by norm_num : (0 : ℝ) ≤ (679737/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q401 P key) (by norm_num : (0 : ℝ) ≤ (679737/10000000)))
      (mul_le_mul_of_nonneg_left (q415 P key) (by norm_num : (0 : ℝ) ≤ (20273/1000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q416 P key) (by norm_num : (0 : ℝ) ≤ (238503/5000000)))
      (mul_le_mul_of_nonneg_left (q421 P key) (by norm_num : (0 : ℝ) ≤ (679737/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q429 P key) (by norm_num : (0 : ℝ) ≤ (679737/10000000)))
      (mul_le_mul_of_nonneg_left (q436 P key) (by norm_num : (0 : ℝ) ≤ (231617/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q437 P key) (by norm_num : (0 : ℝ) ≤ (216503/10000000)))
      (mul_le_mul_of_nonneg_left (q444 P key) (by norm_num : (0 : ℝ) ≤ (679737/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q449 P key) (by norm_num : (0 : ℝ) ≤ (679737/10000000)))
      (mul_le_mul_of_nonneg_left (q573 P) (by norm_num : (0 : ℝ) ≤ (35773/62500)))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q662 P) (by norm_num : (0 : ℝ) ≤ (499677/2000000)))
      (mul_le_mul_of_nonneg_left (q701 P) (by norm_num : (0 : ℝ) ≤ (143503/2000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q709 P) (by norm_num : (0 : ℝ) ≤ (762769/5000000)))
      (mul_le_mul_of_nonneg_left (q710 P) (by norm_num : (0 : ℝ) ≤ (1683903/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q749 P) (by norm_num : (0 : ℝ) ≤ (1076273/10000000)))
      (mul_le_mul_of_nonneg_left (q757 P) (by norm_num : (0 : ℝ) ≤ (855851/2000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q804 P) (by norm_num : (0 : ℝ) ≤ (1547829/10000000)))
      (mul_le_mul_of_nonneg_left (q805 P) (by norm_num : (0 : ℝ) ≤ (1907079/5000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q813 P) (by norm_num : (0 : ℝ) ≤ (1422113/10000000)))
      (mul_le_mul_of_nonneg_left (q854 P) (by norm_num : (0 : ℝ) ≤ (1953699/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q855 P) (by norm_num : (0 : ℝ) ≤ (81599/2000000)))
      (mul_le_mul_of_nonneg_left (q862 P) (by norm_num : (0 : ℝ) ≤ (126211/2500000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q1035 P key mark) (by norm_num : (0 : ℝ) ≤ (166991/1000000)))
      (mul_le_mul_of_nonneg_left (q1157 P key mark) (by norm_num : (0 : ℝ) ≤ (3564089/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q1203 P key mark) (by norm_num : (0 : ℝ) ≤ (853143/5000000)))
      (mul_le_mul_of_nonneg_left (q1268 P) (by norm_num : (0 : ℝ) ≤ (8212671/10000000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper0 P) (by norm_num : (0 : ℝ) ≤ (11/175000000)))
      (mul_le_mul_of_nonneg_left (upper1 P) (by norm_num : (0 : ℝ) ≤ (3/70000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper2 P) (by norm_num : (0 : ℝ) ≤ (3/70000000)))
      (mul_le_mul_of_nonneg_left (upper3 P) (by norm_num : (0 : ℝ) ≤ (11/175000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper4 P) (by norm_num : (0 : ℝ) ≤ (1/28000000)))
      (mul_le_mul_of_nonneg_left (lower5 P) (by norm_num : (0 : ℝ) ≤ (1/70000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper6 P) (by norm_num : (0 : ℝ) ≤ (1/35000000)))
      (mul_le_mul_of_nonneg_left (upper7 P) (by norm_num : (0 : ℝ) ≤ (1/35000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper8 P) (by norm_num : (0 : ℝ) ≤ (1/14000000)))
      (mul_le_mul_of_nonneg_left (upper9 P) (by norm_num : (0 : ℝ) ≤ (1/14000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper10 P) (by norm_num : (0 : ℝ) ≤ (1/70000000)))
      (mul_le_mul_of_nonneg_left (upper11 P) (by norm_num : (0 : ℝ) ≤ (1/70000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower12 P) (by norm_num : (0 : ℝ) ≤ (3/70000000)))
      (mul_le_mul_of_nonneg_left (lower13 P) (by norm_num : (0 : ℝ) ≤ (3/70000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower14 P) (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (mul_le_mul_of_nonneg_left (lower15 P) (by norm_num : (0 : ℝ) ≤ (1/20000000)))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper16 P) (by norm_num : (0 : ℝ) ≤ (3/80000000)))
      (mul_le_mul_of_nonneg_left (upper17 P) (by norm_num : (0 : ℝ) ≤ (3/80000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper18 P) (by norm_num : (0 : ℝ) ≤ (1/100000000)))
      (mul_le_mul_of_nonneg_left (upper19 P) (by norm_num : (0 : ℝ) ≤ (1/20000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper20 P) (by norm_num : (0 : ℝ) ≤ (3/40000000)))
      (mul_le_mul_of_nonneg_left (upper21 P) (by norm_num : (0 : ℝ) ≤ (1/40000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower22 P) (by norm_num : (0 : ℝ) ≤ (1/40000000)))
      (mul_le_mul_of_nonneg_left (lower23 P) (by norm_num : (0 : ℝ) ≤ (7/500000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower26 P key) (by norm_num : (0 : ℝ) ≤ (60031851/1000000000000000)))
      (mul_le_mul_of_nonneg_left (lower28 P key) (by norm_num : (0 : ℝ) ≤ (67557/5000000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper32 P key) (by norm_num : (0 : ℝ) ≤ (65961/2500000000000)))
      (mul_le_mul_of_nonneg_left (lower33 P) (by norm_num : (0 : ℝ) ≤ (1/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower34 P key) (by norm_num : (0 : ℝ) ≤ (6057/312500000000)))
      (mul_le_mul_of_nonneg_left (lower36 P key) (by norm_num : (0 : ℝ) ≤ (127557/5000000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower38 P key) (by norm_num : (0 : ℝ) ≤ (3289/156250000000)))
      (mul_le_mul_of_nonneg_left (lower40 P key) (by norm_num : (0 : ℝ) ≤ (56073/2500000000000)))))))))
  have th := t6 P
  linarith only [prices,th]

include key mark in
private theorem cap14 : (9887/25000)≤theta P marks 7 := by
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q0 P key mark) (by norm_num : (0 : ℝ) ≤ (415269/1250000)))
      (mul_le_mul_of_nonneg_left (q25 P) (by norm_num : (0 : ℝ) ≤ (138423/1250000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q41 P) (by norm_num : (0 : ℝ) ≤ (138423/1250000)))
      (mul_le_mul_of_nonneg_left (q89 P) (by norm_num : (0 : ℝ) ≤ (505077/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q117 P) (by norm_num : (0 : ℝ) ≤ (5387077/10000000)))
      (mul_le_mul_of_nonneg_left (q119 P) (by norm_num : (0 : ℝ) ≤ (4612923/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q133 P) (by norm_num : (0 : ℝ) ≤ (1181793/5000000)))
      (mul_le_mul_of_nonneg_left (q149 P) (by norm_num : (0 : ℝ) ≤ (1181793/5000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q165 P) (by norm_num : (0 : ℝ) ≤ (1181793/5000000)))
      (mul_le_mul_of_nonneg_left (q181 P) (by norm_num : (0 : ℝ) ≤ (1181793/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q197 P) (by norm_num : (0 : ℝ) ≤ (1181793/5000000)))
      (mul_le_mul_of_nonneg_left (q213 P) (by norm_num : (0 : ℝ) ≤ (1181793/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q229 P) (by norm_num : (0 : ℝ) ≤ (505077/5000000)))
      (mul_le_mul_of_nonneg_left (q396 P key) (by norm_num : (0 : ℝ) ≤ (26791/2500000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q397 P key) (by norm_num : (0 : ℝ) ≤ (13117/312500)))
      (mul_le_mul_of_nonneg_left (q402 P key) (by norm_num : (0 : ℝ) ≤ (526909/10000000)))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q414 P key) (by norm_num : (0 : ℝ) ≤ (526909/10000000)))
      (mul_le_mul_of_nonneg_left (q421 P key) (by norm_num : (0 : ℝ) ≤ (526909/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q430 P key) (by norm_num : (0 : ℝ) ≤ (526909/10000000)))
      (mul_le_mul_of_nonneg_left (q437 P key) (by norm_num : (0 : ℝ) ≤ (526909/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q444 P key) (by norm_num : (0 : ℝ) ≤ (526909/10000000)))
      (mul_le_mul_of_nonneg_left (q449 P key) (by norm_num : (0 : ℝ) ≤ (526909/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q598 P) (by norm_num : (0 : ℝ) ≤ (198991/2000000)))
      (mul_le_mul_of_nonneg_left (q599 P) (by norm_num : (0 : ℝ) ≤ (42161/1250000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q606 P) (by norm_num : (0 : ℝ) ≤ (93901/2000000)))
      (mul_le_mul_of_nonneg_left (q639 P) (by norm_num : (0 : ℝ) ≤ (1383331/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q684 P) (by norm_num : (0 : ℝ) ≤ (1172913/2000000)))
      (mul_le_mul_of_nonneg_left (q693 P) (by norm_num : (0 : ℝ) ≤ (107913/625000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q740 P) (by norm_num : (0 : ℝ) ≤ (1503711/5000000)))
      (mul_le_mul_of_nonneg_left (q749 P) (by norm_num : (0 : ℝ) ≤ (157759/500000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q796 P) (by norm_num : (0 : ℝ) ≤ (150279/10000000)))
      (mul_le_mul_of_nonneg_left (q805 P) (by norm_num : (0 : ℝ) ≤ (4583751/10000000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q861 P) (by norm_num : (0 : ℝ) ≤ (4658891/10000000)))
      (mul_le_mul_of_nonneg_left (q1162 P key mark) (by norm_num : (0 : ℝ) ≤ (459161/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q1208 P key mark) (by norm_num : (0 : ℝ) ≤ (138423/625000)))
      (mul_le_mul_of_nonneg_left (q1268 P) (by norm_num : (0 : ℝ) ≤ (1133809/2000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower0 P) (by norm_num : (0 : ℝ) ≤ (3/70000000)))
      (mul_le_mul_of_nonneg_left (lower1 P) (by norm_num : (0 : ℝ) ≤ (3/70000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower2 P) (by norm_num : (0 : ℝ) ≤ (3/70000000)))
      (mul_le_mul_of_nonneg_left (lower3 P) (by norm_num : (0 : ℝ) ≤ (3/70000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower4 P) (by norm_num : (0 : ℝ) ≤ (1/175000000)))
      (mul_le_mul_of_nonneg_left (upper5 P) (by norm_num : (0 : ℝ) ≤ (1/70000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower6 P) (by norm_num : (0 : ℝ) ≤ (1/35000000)))
      (mul_le_mul_of_nonneg_left (lower7 P) (by norm_num : (0 : ℝ) ≤ (1/35000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper8 P) (by norm_num : (0 : ℝ) ≤ (1/35000000)))
      (mul_le_mul_of_nonneg_left (upper9 P) (by norm_num : (0 : ℝ) ≤ (1/35000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower10 P) (by norm_num : (0 : ℝ) ≤ (1/70000000)))
      (mul_le_mul_of_nonneg_left (lower11 P) (by norm_num : (0 : ℝ) ≤ (1/70000000)))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper12 P) (by norm_num : (0 : ℝ) ≤ (3/70000000)))
      (mul_le_mul_of_nonneg_left (upper13 P) (by norm_num : (0 : ℝ) ≤ (3/70000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower15 P) (by norm_num : (0 : ℝ) ≤ (1/50000000)))
      (mul_le_mul_of_nonneg_left (upper18 P) (by norm_num : (0 : ℝ) ≤ (1/12500000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper19 P) (by norm_num : (0 : ℝ) ≤ (71/2000000000)))
      (mul_le_mul_of_nonneg_left (upper20 P) (by norm_num : (0 : ℝ) ≤ (63/1000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper21 P) (by norm_num : (0 : ℝ) ≤ (19/500000000)))
      (mul_le_mul_of_nonneg_left (upper22 P) (by norm_num : (0 : ℝ) ≤ (63/1000000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper23 P) (by norm_num : (0 : ℝ) ≤ (23/500000000)))
      (mul_le_mul_of_nonneg_left (upper26 P key) (by norm_num : (0 : ℝ) ≤ (13891983/250000000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower27 P) (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (mul_le_mul_of_nonneg_left (lower28 P key) (by norm_num : (0 : ℝ) ≤ (48761/2500000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower32 P key) (by norm_num : (0 : ℝ) ≤ (2137/156250000000)))
      (mul_le_mul_of_nonneg_left (lower34 P key) (by norm_num : (0 : ℝ) ≤ (3649/312500000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower36 P key) (by norm_num : (0 : ℝ) ≤ (56261/2500000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (lower38 P key) (by norm_num : (0 : ℝ) ≤ (48761/2500000000000)))
      (mul_le_mul_of_nonneg_left (lower40 P key) (by norm_num : (0 : ℝ) ≤ (56261/2500000000000))))))))))
  have th := t7 P
  linarith only [prices,th]

include key mark in
private theorem cap15 : theta P marks 7≤(11357/25000) := by
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q0 P key mark) (by norm_num : (0 : ℝ) ≤ (871139/2500000)))
      (add_le_add (mul_le_mul_of_nonneg_left (q23 P) (by norm_num : (0 : ℝ) ≤ (1032461/5000000)))
      (mul_le_mul_of_nonneg_left (q39 P) (by norm_num : (0 : ℝ) ≤ (1032461/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q83 P) (by norm_num : (0 : ℝ) ≤ (5616841/10000000)))
      (mul_le_mul_of_nonneg_left (q101 P) (by norm_num : (0 : ℝ) ≤ (1692753/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q103 P) (by norm_num : (0 : ℝ) ≤ (3307247/5000000)))
      (mul_le_mul_of_nonneg_left (q229 P) (by norm_num : (0 : ℝ) ≤ (5616841/10000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q398 P key) (by norm_num : (0 : ℝ) ≤ (475277/10000000)))
      (mul_le_mul_of_nonneg_left (q400 P key) (by norm_num : (0 : ℝ) ≤ (300757/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q401 P key) (by norm_num : (0 : ℝ) ≤ (4363/250000)))
      (mul_le_mul_of_nonneg_left (q416 P key) (by norm_num : (0 : ℝ) ≤ (475277/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q421 P key) (by norm_num : (0 : ℝ) ≤ (475277/10000000)))
      (mul_le_mul_of_nonneg_left (q429 P key) (by norm_num : (0 : ℝ) ≤ (475277/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q436 P key) (by norm_num : (0 : ℝ) ≤ (8619/1250000)))
      (mul_le_mul_of_nonneg_left (q437 P key) (by norm_num : (0 : ℝ) ≤ (16253/400000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q444 P key) (by norm_num : (0 : ℝ) ≤ (475277/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (q449 P key) (by norm_num : (0 : ℝ) ≤ (475277/10000000)))
      (mul_le_mul_of_nonneg_left (q573 P) (by norm_num : (0 : ℝ) ≤ (2101183/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q639 P) (by norm_num : (0 : ℝ) ≤ (623889/5000000)))
      (mul_le_mul_of_nonneg_left (q710 P) (by norm_num : (0 : ℝ) ≤ (1059937/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q717 P) (by norm_num : (0 : ℝ) ≤ (1394841/10000000)))
      (mul_le_mul_of_nonneg_left (q718 P) (by norm_num : (0 : ℝ) ≤ (55393/2500000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q757 P) (by norm_num : (0 : ℝ) ≤ (124073/500000)))
      (mul_le_mul_of_nonneg_left (q765 P) (by norm_num : (0 : ℝ) ≤ (1623461/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q804 P) (by norm_num : (0 : ℝ) ≤ (1331127/5000000)))
      (mul_le_mul_of_nonneg_left (q813 P) (by norm_num : (0 : ℝ) ≤ (2871239/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q855 P) (by norm_num : (0 : ℝ) ≤ (95949/1000000)))
      (mul_le_mul_of_nonneg_left (q863 P) (by norm_num : (0 : ℝ) ≤ (385733/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q1035 P key mark) (by norm_num : (0 : ℝ) ≤ (1032461/10000000)))
      (mul_le_mul_of_nonneg_left (q1041 P key mark) (by norm_num : (0 : ℝ) ≤ (1548691/10000000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q1157 P key mark) (by norm_num : (0 : ℝ) ≤ (3744561/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (q1268 P) (by norm_num : (0 : ℝ) ≤ (435129/625000)))
      (mul_le_mul_of_nonneg_left (upper0 P) (by norm_num : (0 : ℝ) ≤ (29/350000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper1 P) (by norm_num : (0 : ℝ) ≤ (3/70000000)))
      (mul_le_mul_of_nonneg_left (upper2 P) (by norm_num : (0 : ℝ) ≤ (3/70000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper3 P) (by norm_num : (0 : ℝ) ≤ (29/350000000)))
      (mul_le_mul_of_nonneg_left (lower4 P) (by norm_num : (0 : ℝ) ≤ (9/140000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower5 P) (by norm_num : (0 : ℝ) ≤ (1/70000000)))
      (mul_le_mul_of_nonneg_left (upper6 P) (by norm_num : (0 : ℝ) ≤ (1/35000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper7 P) (by norm_num : (0 : ℝ) ≤ (1/35000000)))
      (mul_le_mul_of_nonneg_left (lower8 P) (by norm_num : (0 : ℝ) ≤ (1/35000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower9 P) (by norm_num : (0 : ℝ) ≤ (1/35000000)))
      (mul_le_mul_of_nonneg_left (upper10 P) (by norm_num : (0 : ℝ) ≤ (1/70000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper11 P) (by norm_num : (0 : ℝ) ≤ (1/70000000)))
      (mul_le_mul_of_nonneg_left (lower12 P) (by norm_num : (0 : ℝ) ≤ (3/70000000)))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower13 P) (by norm_num : (0 : ℝ) ≤ (3/70000000)))
      (mul_le_mul_of_nonneg_left (lower15 P) (by norm_num : (0 : ℝ) ≤ (1/20000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper16 P) (by norm_num : (0 : ℝ) ≤ (3/40000000)))
      (mul_le_mul_of_nonneg_left (upper17 P) (by norm_num : (0 : ℝ) ≤ (3/40000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower18 P) (by norm_num : (0 : ℝ) ≤ (1/100000000)))
      (mul_le_mul_of_nonneg_left (upper19 P) (by norm_num : (0 : ℝ) ≤ (19/1000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower20 P) (by norm_num : (0 : ℝ) ≤ (1/20000000)))
      (mul_le_mul_of_nonneg_left (lower22 P) (by norm_num : (0 : ℝ) ≤ (1/40000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower23 P) (by norm_num : (0 : ℝ) ≤ (11/1000000000)))
      (mul_le_mul_of_nonneg_left (upper26 P key) (by norm_num : (0 : ℝ) ≤ (3231712084741/1000000000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower28 P key) (by norm_num : (0 : ℝ) ≤ (1269/625000000000)))
      (mul_le_mul_of_nonneg_left (lower32 P key) (by norm_num : (0 : ℝ) ≤ (23233/2500000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower34 P key) (by norm_num : (0 : ℝ) ≤ (359/39062500000)))
      (mul_le_mul_of_nonneg_left (lower36 P key) (by norm_num : (0 : ℝ) ≤ (27497/5000000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower38 P key) (by norm_num : (0 : ℝ) ≤ (19261/2500000000000)))
      (mul_le_mul_of_nonneg_left (lower40 P key) (by norm_num : (0 : ℝ) ≤ (23233/2500000000000)))))))))
  have th := t7 P
  linarith only [prices,th]

include key mark in
private theorem cap16 : (46117/100000)≤theta P marks 8 := by
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q0 P key mark) (by norm_num : (0 : ℝ) ≤ (3372997/10000000)))
      (mul_le_mul_of_nonneg_left (q23 P) (by norm_num : (0 : ℝ) ≤ (1193981/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q39 P) (by norm_num : (0 : ℝ) ≤ (1193981/10000000)))
      (mul_le_mul_of_nonneg_left (q87 P) (by norm_num : (0 : ℝ) ≤ (853759/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q133 P) (by norm_num : (0 : ℝ) ≤ (141203/1000000)))
      (mul_le_mul_of_nonneg_left (q149 P) (by norm_num : (0 : ℝ) ≤ (141203/1000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q165 P) (by norm_num : (0 : ℝ) ≤ (141203/1000000)))
      (mul_le_mul_of_nonneg_left (q181 P) (by norm_num : (0 : ℝ) ≤ (141203/1000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q197 P) (by norm_num : (0 : ℝ) ≤ (141203/1000000)))
      (mul_le_mul_of_nonneg_left (q213 P) (by norm_num : (0 : ℝ) ≤ (141203/1000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q229 P) (by norm_num : (0 : ℝ) ≤ (853759/5000000)))
      (mul_le_mul_of_nonneg_left (q397 P key) (by norm_num : (0 : ℝ) ≤ (628809/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q401 P key) (by norm_num : (0 : ℝ) ≤ (19943/400000)))
      (mul_le_mul_of_nonneg_left (q402 P key) (by norm_num : (0 : ℝ) ≤ (65117/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q414 P key) (by norm_num : (0 : ℝ) ≤ (628809/10000000)))
      (mul_le_mul_of_nonneg_left (q421 P key) (by norm_num : (0 : ℝ) ≤ (628809/10000000)))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q430 P key) (by norm_num : (0 : ℝ) ≤ (628809/10000000)))
      (mul_le_mul_of_nonneg_left (q437 P key) (by norm_num : (0 : ℝ) ≤ (628809/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q444 P key) (by norm_num : (0 : ℝ) ≤ (628809/10000000)))
      (mul_le_mul_of_nonneg_left (q449 P key) (by norm_num : (0 : ℝ) ≤ (628809/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q590 P) (by norm_num : (0 : ℝ) ≤ (1215499/10000000)))
      (mul_le_mul_of_nonneg_left (q591 P) (by norm_num : (0 : ℝ) ≤ (195661/2500000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q655 P) (by norm_num : (0 : ℝ) ≤ (21319/2500000)))
      (mul_le_mul_of_nonneg_left (q662 P) (by norm_num : (0 : ℝ) ≤ (1095907/5000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q684 P) (by norm_num : (0 : ℝ) ≤ (7753201/10000000)))
      (mul_le_mul_of_nonneg_left (q693 P) (by norm_num : (0 : ℝ) ≤ (210411/1250000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q740 P) (by norm_num : (0 : ℝ) ≤ (2448029/5000000)))
      (mul_le_mul_of_nonneg_left (q749 P) (by norm_num : (0 : ℝ) ≤ (3111859/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q796 P) (by norm_num : (0 : ℝ) ≤ (407783/2000000)))
      (mul_le_mul_of_nonneg_left (q805 P) (by norm_num : (0 : ℝ) ≤ (4540431/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q853 P) (by norm_num : (0 : ℝ) ≤ (732671/2500000)))
      (mul_le_mul_of_nonneg_left (q861 P) (by norm_num : (0 : ℝ) ≤ (962301/5000000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q1162 P key mark) (by norm_num : (0 : ℝ) ≤ (1552289/10000000)))
      (mul_le_mul_of_nonneg_left (q1208 P key mark) (by norm_num : (0 : ℝ) ≤ (1193981/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q1268 P) (by norm_num : (0 : ℝ) ≤ (1640701/2500000)))
      (mul_le_mul_of_nonneg_left (upper0 P) (by norm_num : (0 : ℝ) ≤ (1/17500000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper1 P) (by norm_num : (0 : ℝ) ≤ (1/17500000)))
      (mul_le_mul_of_nonneg_left (upper2 P) (by norm_num : (0 : ℝ) ≤ (1/17500000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper3 P) (by norm_num : (0 : ℝ) ≤ (1/17500000)))
      (mul_le_mul_of_nonneg_left (upper4 P) (by norm_num : (0 : ℝ) ≤ (17/700000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper5 P) (by norm_num : (0 : ℝ) ≤ (1/70000000)))
      (mul_le_mul_of_nonneg_left (lower6 P) (by norm_num : (0 : ℝ) ≤ (1/35000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower7 P) (by norm_num : (0 : ℝ) ≤ (1/35000000)))
      (mul_le_mul_of_nonneg_left (lower8 P) (by norm_num : (0 : ℝ) ≤ (1/14000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower9 P) (by norm_num : (0 : ℝ) ≤ (1/14000000)))
      (mul_le_mul_of_nonneg_left (lower10 P) (by norm_num : (0 : ℝ) ≤ (1/70000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower11 P) (by norm_num : (0 : ℝ) ≤ (1/70000000)))
      (mul_le_mul_of_nonneg_left (lower12 P) (by norm_num : (0 : ℝ) ≤ (1/17500000)))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower13 P) (by norm_num : (0 : ℝ) ≤ (1/17500000)))
      (mul_le_mul_of_nonneg_left (upper15 P) (by norm_num : (0 : ℝ) ≤ (1/100000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper16 P) (by norm_num : (0 : ℝ) ≤ (27/400000000)))
      (mul_le_mul_of_nonneg_left (upper17 P) (by norm_num : (0 : ℝ) ≤ (27/400000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper18 P) (by norm_num : (0 : ℝ) ≤ (3/40000000)))
      (mul_le_mul_of_nonneg_left (upper20 P) (by norm_num : (0 : ℝ) ≤ (3/200000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper21 P) (by norm_num : (0 : ℝ) ≤ (1/25000000)))
      (mul_le_mul_of_nonneg_left (upper22 P) (by norm_num : (0 : ℝ) ≤ (3/200000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper23 P) (by norm_num : (0 : ℝ) ≤ (57/1000000000)))
      (mul_le_mul_of_nonneg_left (upper26 P key) (by norm_num : (0 : ℝ) ≤ (40097/100000000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper28 P key) (by norm_num : (0 : ℝ) ≤ (46553/5000000000000)))
      (mul_le_mul_of_nonneg_left (upper32 P key) (by norm_num : (0 : ℝ) ≤ (1701/312500000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper34 P key) (by norm_num : (0 : ℝ) ≤ (269/78125000000)))
      (mul_le_mul_of_nonneg_left (upper36 P key) (by norm_num : (0 : ℝ) ≤ (18639/2500000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper38 P key) (by norm_num : (0 : ℝ) ≤ (11139/2500000000000)))
      (mul_le_mul_of_nonneg_left (upper40 P key) (by norm_num : (0 : ℝ) ≤ (18639/2500000000000)))))))))
  have th := t8 P
  linarith only [prices,th]

include key mark in
private theorem cap17 : theta P marks 8≤(2089/4000) := by
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q0 P key mark) (by norm_num : (0 : ℝ) ≤ (1593031/5000000)))
      (mul_le_mul_of_nonneg_left (q23 P) (by norm_num : (0 : ℝ) ≤ (2001163/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q39 P) (by norm_num : (0 : ℝ) ≤ (2001163/10000000)))
      (mul_le_mul_of_nonneg_left (q83 P) (by norm_num : (0 : ℝ) ≤ (486647/1000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q101 P) (by norm_num : (0 : ℝ) ≤ (352937/2000000)))
      (mul_le_mul_of_nonneg_left (q117 P) (by norm_num : (0 : ℝ) ≤ (352937/2000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q229 P) (by norm_num : (0 : ℝ) ≤ (486647/1000000)))
      (mul_le_mul_of_nonneg_left (q398 P key) (by norm_num : (0 : ℝ) ≤ (553023/10000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q400 P key) (by norm_num : (0 : ℝ) ≤ (553023/10000000)))
      (mul_le_mul_of_nonneg_left (q415 P key) (by norm_num : (0 : ℝ) ≤ (410941/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q416 P key) (by norm_num : (0 : ℝ) ≤ (142081/10000000)))
      (mul_le_mul_of_nonneg_left (q423 P key) (by norm_num : (0 : ℝ) ≤ (553023/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q428 P key) (by norm_num : (0 : ℝ) ≤ (553023/10000000)))
      (mul_le_mul_of_nonneg_left (q436 P key) (by norm_num : (0 : ℝ) ≤ (553023/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q444 P key) (by norm_num : (0 : ℝ) ≤ (553023/10000000)))
      (mul_le_mul_of_nonneg_left (q449 P key) (by norm_num : (0 : ℝ) ≤ (553023/10000000)))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q573 P) (by norm_num : (0 : ℝ) ≤ (538629/1250000)))
      (mul_le_mul_of_nonneg_left (q628 P) (by norm_num : (0 : ℝ) ≤ (7899201/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q637 P) (by norm_num : (0 : ℝ) ≤ (940187/10000000)))
      (mul_le_mul_of_nonneg_left (q718 P) (by norm_num : (0 : ℝ) ≤ (1836797/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q726 P) (by norm_num : (0 : ℝ) ≤ (24481/1250000)))
      (mul_le_mul_of_nonneg_left (q757 P) (by norm_num : (0 : ℝ) ≤ (55031/500000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q765 P) (by norm_num : (0 : ℝ) ≤ (278013/2000000)))
      (mul_le_mul_of_nonneg_left (q766 P) (by norm_num : (0 : ℝ) ≤ (242633/2500000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q805 P) (by norm_num : (0 : ℝ) ≤ (1925117/10000000)))
      (mul_le_mul_of_nonneg_left (q813 P) (by norm_num : (0 : ℝ) ≤ (2964671/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q855 P) (by norm_num : (0 : ℝ) ≤ (735993/10000000)))
      (mul_le_mul_of_nonneg_left (q863 P) (by norm_num : (0 : ℝ) ≤ (89487/1250000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q1035 P key mark) (by norm_num : (0 : ℝ) ≤ (235649/5000000)))
      (mul_le_mul_of_nonneg_left (q1041 P key mark) (by norm_num : (0 : ℝ) ≤ (1023619/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q1157 P key mark) (by norm_num : (0 : ℝ) ≤ (3244313/10000000)))
      (mul_le_mul_of_nonneg_left (q1203 P key mark) (by norm_num : (0 : ℝ) ≤ (1006537/10000000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q1268 P) (by norm_num : (0 : ℝ) ≤ (157959/250000)))
      (mul_le_mul_of_nonneg_left (upper0 P) (by norm_num : (0 : ℝ) ≤ (43/350000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper1 P) (by norm_num : (0 : ℝ) ≤ (1/7000000)))
      (mul_le_mul_of_nonneg_left (upper2 P) (by norm_num : (0 : ℝ) ≤ (1/7000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper3 P) (by norm_num : (0 : ℝ) ≤ (43/350000000)))
      (mul_le_mul_of_nonneg_left (upper4 P) (by norm_num : (0 : ℝ) ≤ (19/140000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper5 P) (by norm_num : (0 : ℝ) ≤ (3/35000000)))
      (mul_le_mul_of_nonneg_left (upper6 P) (by norm_num : (0 : ℝ) ≤ (9/70000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper7 P) (by norm_num : (0 : ℝ) ≤ (9/70000000)))
      (mul_le_mul_of_nonneg_left (upper8 P) (by norm_num : (0 : ℝ) ≤ (1/14000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper9 P) (by norm_num : (0 : ℝ) ≤ (1/14000000)))
      (mul_le_mul_of_nonneg_left (upper10 P) (by norm_num : (0 : ℝ) ≤ (1/70000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper11 P) (by norm_num : (0 : ℝ) ≤ (1/70000000)))
      (mul_le_mul_of_nonneg_left (upper12 P) (by norm_num : (0 : ℝ) ≤ (1/17500000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper13 P) (by norm_num : (0 : ℝ) ≤ (1/17500000)))
      (mul_le_mul_of_nonneg_left (upper14 P) (by norm_num : (0 : ℝ) ≤ (1/10000000)))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper15 P) (by norm_num : (0 : ℝ) ≤ (3/20000000)))
      (mul_le_mul_of_nonneg_left (upper16 P) (by norm_num : (0 : ℝ) ≤ (21/400000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper17 P) (by norm_num : (0 : ℝ) ≤ (21/400000000)))
      (mul_le_mul_of_nonneg_left (upper18 P) (by norm_num : (0 : ℝ) ≤ (1/20000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper19 P) (by norm_num : (0 : ℝ) ≤ (11/200000000)))
      (mul_le_mul_of_nonneg_left (upper20 P) (by norm_num : (0 : ℝ) ≤ (9/100000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper22 P) (by norm_num : (0 : ℝ) ≤ (1/40000000)))
      (mul_le_mul_of_nonneg_left (upper23 P) (by norm_num : (0 : ℝ) ≤ (11/200000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower26 P key) (by norm_num : (0 : ℝ) ≤ (78678167/1000000000000000)))
      (mul_le_mul_of_nonneg_left (lower28 P key) (by norm_num : (0 : ℝ) ≤ (7803/312500000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper32 P key) (by norm_num : (0 : ℝ) ≤ (115901/5000000000000)))
      (mul_le_mul_of_nonneg_left (lower33 P) (by norm_num : (0 : ℝ) ≤ (1/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower34 P key) (by norm_num : (0 : ℝ) ≤ (74967/2500000000000)))
      (mul_le_mul_of_nonneg_left (lower36 P key) (by norm_num : (0 : ℝ) ≤ (6553/312500000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower38 P key) (by norm_num : (0 : ℝ) ≤ (108803/5000000000000)))
      (mul_le_mul_of_nonneg_left (lower40 P key) (by norm_num : (0 : ℝ) ≤ (67467/2500000000000)))))))))
  have th := t8 P
  linarith only [prices,th]

include key mark in
private theorem cap18 : (52899/100000)≤theta P marks 9 := by
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q0 P key mark) (by norm_num : (0 : ℝ) ≤ (1695269/5000000)))
      (mul_le_mul_of_nonneg_left (q23 P) (by norm_num : (0 : ℝ) ≤ (1200191/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q39 P) (by norm_num : (0 : ℝ) ≤ (1200191/10000000)))
      (mul_le_mul_of_nonneg_left (q87 P) (by norm_num : (0 : ℝ) ≤ (2526961/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q149 P) (by norm_num : (0 : ℝ) ≤ (2315197/5000000)))
      (mul_le_mul_of_nonneg_left (q151 P) (by norm_num : (0 : ℝ) ≤ (2684803/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q165 P) (by norm_num : (0 : ℝ) ≤ (535163/2000000)))
      (mul_le_mul_of_nonneg_left (q181 P) (by norm_num : (0 : ℝ) ≤ (535163/2000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q197 P) (by norm_num : (0 : ℝ) ≤ (535163/2000000)))
      (mul_le_mul_of_nonneg_left (q213 P) (by norm_num : (0 : ℝ) ≤ (535163/2000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q229 P) (by norm_num : (0 : ℝ) ≤ (2526961/10000000)))
      (mul_le_mul_of_nonneg_left (q398 P key) (by norm_num : (0 : ℝ) ≤ (102543/2000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q402 P key) (by norm_num : (0 : ℝ) ≤ (102543/2000000)))
      (mul_le_mul_of_nonneg_left (q415 P key) (by norm_num : (0 : ℝ) ≤ (102543/2000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q422 P key) (by norm_num : (0 : ℝ) ≤ (102543/2000000)))
      (mul_le_mul_of_nonneg_left (q428 P key) (by norm_num : (0 : ℝ) ≤ (102543/2000000)))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q437 P key) (by norm_num : (0 : ℝ) ≤ (102543/2000000)))
      (mul_le_mul_of_nonneg_left (q444 P key) (by norm_num : (0 : ℝ) ≤ (102543/2000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q449 P key) (by norm_num : (0 : ℝ) ≤ (102543/2000000)))
      (mul_le_mul_of_nonneg_left (q582 P) (by norm_num : (0 : ℝ) ≤ (135173/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q583 P) (by norm_num : (0 : ℝ) ≤ (761293/5000000)))
      (mul_le_mul_of_nonneg_left (q590 P) (by norm_num : (0 : ℝ) ≤ (18491/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q654 P) (by norm_num : (0 : ℝ) ≤ (38571/250000)))
      (mul_le_mul_of_nonneg_left (q661 P) (by norm_num : (0 : ℝ) ≤ (305847/2500000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q662 P) (by norm_num : (0 : ℝ) ≤ (8411/10000000)))
      (mul_le_mul_of_nonneg_left (q695 P) (by norm_num : (0 : ℝ) ≤ (1346067/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q740 P) (by norm_num : (0 : ℝ) ≤ (2708289/5000000)))
      (mul_le_mul_of_nonneg_left (q749 P) (by norm_num : (0 : ℝ) ≤ (114069/625000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q796 P) (by norm_num : (0 : ℝ) ≤ (511887/2000000)))
      (mul_le_mul_of_nonneg_left (q805 P) (by norm_num : (0 : ℝ) ≤ (130147/400000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q853 P) (by norm_num : (0 : ℝ) ≤ (283337/625000)))
      (mul_le_mul_of_nonneg_left (q1162 P key mark) (by norm_num : (0 : ℝ) ≤ (324909/2500000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q1163 P key mark) (by norm_num : (0 : ℝ) ≤ (365787/5000000)))
      (mul_le_mul_of_nonneg_left (q1208 P key mark) (by norm_num : (0 : ℝ) ≤ (2400381/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q1268 P) (by norm_num : (0 : ℝ) ≤ (7060353/10000000)))
      (mul_le_mul_of_nonneg_left (upper0 P) (by norm_num : (0 : ℝ) ≤ (1/140000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower1 P) (by norm_num : (0 : ℝ) ≤ (3/70000000)))
      (mul_le_mul_of_nonneg_left (lower2 P) (by norm_num : (0 : ℝ) ≤ (3/70000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper3 P) (by norm_num : (0 : ℝ) ≤ (1/140000000)))
      (mul_le_mul_of_nonneg_left (lower4 P) (by norm_num : (0 : ℝ) ≤ (1/21875000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower5 P) (by norm_num : (0 : ℝ) ≤ (3/35000000)))
      (mul_le_mul_of_nonneg_left (lower6 P) (by norm_num : (0 : ℝ) ≤ (1/35000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower7 P) (by norm_num : (0 : ℝ) ≤ (1/35000000)))
      (mul_le_mul_of_nonneg_left (upper8 P) (by norm_num : (0 : ℝ) ≤ (1/35000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper9 P) (by norm_num : (0 : ℝ) ≤ (1/35000000)))
      (mul_le_mul_of_nonneg_left (lower10 P) (by norm_num : (0 : ℝ) ≤ (1/8750000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower11 P) (by norm_num : (0 : ℝ) ≤ (1/8750000)))
      (mul_le_mul_of_nonneg_left (lower12 P) (by norm_num : (0 : ℝ) ≤ (1/17500000)))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower13 P) (by norm_num : (0 : ℝ) ≤ (1/17500000)))
      (mul_le_mul_of_nonneg_left (upper15 P) (by norm_num : (0 : ℝ) ≤ (1/25000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower16 P) (by norm_num : (0 : ℝ) ≤ (13/400000000)))
      (mul_le_mul_of_nonneg_left (lower17 P) (by norm_num : (0 : ℝ) ≤ (13/400000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower18 P) (by norm_num : (0 : ℝ) ≤ (23/400000000)))
      (mul_le_mul_of_nonneg_left (lower19 P) (by norm_num : (0 : ℝ) ≤ (1/20000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower20 P) (by norm_num : (0 : ℝ) ≤ (19/1000000000)))
      (mul_le_mul_of_nonneg_left (lower21 P) (by norm_num : (0 : ℝ) ≤ (1/12500000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower22 P) (by norm_num : (0 : ℝ) ≤ (11/200000000)))
      (mul_le_mul_of_nonneg_left (lower23 P) (by norm_num : (0 : ℝ) ≤ (31/1000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper26 P key) (by norm_num : (0 : ℝ) ≤ (661407/100000000000000)))
      (mul_le_mul_of_nonneg_left (upper28 P key) (by norm_num : (0 : ℝ) ≤ (453/500000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper32 P key) (by norm_num : (0 : ℝ) ≤ (8477/1000000000000)))
      (mul_le_mul_of_nonneg_left (upper34 P key) (by norm_num : (0 : ℝ) ≤ (2477/1000000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower36 P key) (by norm_num : (0 : ℝ) ≤ (273/62500000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (upper38 P key) (by norm_num : (0 : ℝ) ≤ (3453/500000000000)))
      (mul_le_mul_of_nonneg_left (upper40 P key) (by norm_num : (0 : ℝ) ≤ (1953/500000000000))))))))))
  have th := t9 P
  linarith only [prices,th]

include key mark in
private theorem cap19 : theta P marks 9≤(58761/100000) := by
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q0 P key mark) (by norm_num : (0 : ℝ) ≤ (1608711/5000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (q23 P) (by norm_num : (0 : ℝ) ≤ (340919/2000000)))
      (mul_le_mul_of_nonneg_left (q39 P) (by norm_num : (0 : ℝ) ≤ (340919/2000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q83 P) (by norm_num : (0 : ℝ) ≤ (468897/1250000)))
      (mul_le_mul_of_nonneg_left (q85 P) (by norm_num : (0 : ℝ) ≤ (267269/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q101 P) (by norm_num : (0 : ℝ) ≤ (282271/1000000)))
      (mul_le_mul_of_nonneg_left (q117 P) (by norm_num : (0 : ℝ) ≤ (282271/1000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q133 P) (by norm_num : (0 : ℝ) ≤ (2764741/5000000)))
      (mul_le_mul_of_nonneg_left (q135 P) (by norm_num : (0 : ℝ) ≤ (2235259/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q229 P) (by norm_num : (0 : ℝ) ≤ (2142857/5000000)))
      (mul_le_mul_of_nonneg_left (q315 P key mark) (by norm_num : (0 : ℝ) ≤ (685291/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q398 P key) (by norm_num : (0 : ℝ) ≤ (229801/5000000)))
      (mul_le_mul_of_nonneg_left (q400 P key) (by norm_num : (0 : ℝ) ≤ (229801/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q416 P key) (by norm_num : (0 : ℝ) ≤ (229801/5000000)))
      (mul_le_mul_of_nonneg_left (q423 P key) (by norm_num : (0 : ℝ) ≤ (229801/5000000)))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q428 P key) (by norm_num : (0 : ℝ) ≤ (229801/5000000)))
      (mul_le_mul_of_nonneg_left (q436 P key) (by norm_num : (0 : ℝ) ≤ (229801/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q444 P key) (by norm_num : (0 : ℝ) ≤ (229801/5000000)))
      (mul_le_mul_of_nonneg_left (q449 P key) (by norm_num : (0 : ℝ) ≤ (229801/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q573 P) (by norm_num : (0 : ℝ) ≤ (507971/1250000)))
      (mul_le_mul_of_nonneg_left (q628 P) (by norm_num : (0 : ℝ) ≤ (361447/625000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q637 P) (by norm_num : (0 : ℝ) ≤ (36631/312500)))
      (mul_le_mul_of_nonneg_left (q695 P) (by norm_num : (0 : ℝ) ≤ (9653/80000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q765 P) (by norm_num : (0 : ℝ) ≤ (9443/312500)))
      (mul_le_mul_of_nonneg_left (q766 P) (by norm_num : (0 : ℝ) ≤ (116857/1000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q773 P) (by norm_num : (0 : ℝ) ≤ (1164451/10000000)))
      (mul_le_mul_of_nonneg_left (q813 P) (by norm_num : (0 : ℝ) ≤ (423173/1250000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q821 P) (by norm_num : (0 : ℝ) ≤ (42399/625000)))
      (mul_le_mul_of_nonneg_left (q863 P) (by norm_num : (0 : ℝ) ≤ (9653/80000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q1041 P key mark) (by norm_num : (0 : ℝ) ≤ (414937/5000000)))
      (mul_le_mul_of_nonneg_left (q1157 P key mark) (by norm_num : (0 : ℝ) ≤ (1200141/5000000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q1209 P key mark) (by norm_num : (0 : ℝ) ≤ (1300869/10000000)))
      (mul_le_mul_of_nonneg_left (q1268 P) (by norm_num : (0 : ℝ) ≤ (274617/500000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper0 P) (by norm_num : (0 : ℝ) ≤ (9/87500000)))
      (mul_le_mul_of_nonneg_left (upper1 P) (by norm_num : (0 : ℝ) ≤ (3/70000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper2 P) (by norm_num : (0 : ℝ) ≤ (3/70000000)))
      (mul_le_mul_of_nonneg_left (upper3 P) (by norm_num : (0 : ℝ) ≤ (9/87500000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper4 P) (by norm_num : (0 : ℝ) ≤ (3/35000000)))
      (mul_le_mul_of_nonneg_left (upper5 P) (by norm_num : (0 : ℝ) ≤ (3/35000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper6 P) (by norm_num : (0 : ℝ) ≤ (1/35000000)))
      (mul_le_mul_of_nonneg_left (upper7 P) (by norm_num : (0 : ℝ) ≤ (1/35000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper8 P) (by norm_num : (0 : ℝ) ≤ (1/14000000)))
      (mul_le_mul_of_nonneg_left (upper9 P) (by norm_num : (0 : ℝ) ≤ (1/14000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper10 P) (by norm_num : (0 : ℝ) ≤ (1/70000000)))
      (mul_le_mul_of_nonneg_left (upper11 P) (by norm_num : (0 : ℝ) ≤ (1/70000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper12 P) (by norm_num : (0 : ℝ) ≤ (1/17500000)))
      (mul_le_mul_of_nonneg_left (upper13 P) (by norm_num : (0 : ℝ) ≤ (1/17500000)))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper14 P) (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (mul_le_mul_of_nonneg_left (upper15 P) (by norm_num : (0 : ℝ) ≤ (1/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower16 P) (by norm_num : (0 : ℝ) ≤ (1/80000000)))
      (mul_le_mul_of_nonneg_left (lower17 P) (by norm_num : (0 : ℝ) ≤ (1/80000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper18 P) (by norm_num : (0 : ℝ) ≤ (17/1000000000)))
      (mul_le_mul_of_nonneg_left (lower19 P) (by norm_num : (0 : ℝ) ≤ (1/50000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower20 P) (by norm_num : (0 : ℝ) ≤ (7/1000000000)))
      (mul_le_mul_of_nonneg_left (lower21 P) (by norm_num : (0 : ℝ) ≤ (1/20000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper23 P) (by norm_num : (0 : ℝ) ≤ (31/1000000000)))
      (mul_le_mul_of_nonneg_left (lower26 P key) (by norm_num : (0 : ℝ) ≤ (86441759/2500000000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower28 P key) (by norm_num : (0 : ℝ) ≤ (4197/312500000000)))
      (mul_le_mul_of_nonneg_left (lower32 P key) (by norm_num : (0 : ℝ) ≤ (16829/1250000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower34 P key) (by norm_num : (0 : ℝ) ≤ (16829/1250000000000)))
      (mul_le_mul_of_nonneg_left (lower36 P key) (by norm_num : (0 : ℝ) ≤ (4197/312500000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower38 P key) (by norm_num : (0 : ℝ) ≤ (25661/2500000000000)))
      (mul_le_mul_of_nonneg_left (lower40 P key) (by norm_num : (0 : ℝ) ≤ (16829/1250000000000)))))))))
  have th := t9 P
  linarith only [prices,th]

include key mark in
private theorem cap20 : (59411/100000)≤theta P marks 10 := by
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q0 P key mark) (by norm_num : (0 : ℝ) ≤ (920983/2500000)))
      (mul_le_mul_of_nonneg_left (q23 P) (by norm_num : (0 : ℝ) ≤ (1304047/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q39 P) (by norm_num : (0 : ℝ) ≤ (1304047/10000000)))
      (mul_le_mul_of_nonneg_left (q85 P) (by norm_num : (0 : ℝ) ≤ (1580787/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q165 P) (by norm_num : (0 : ℝ) ≤ (2255339/10000000)))
      (mul_le_mul_of_nonneg_left (q181 P) (by norm_num : (0 : ℝ) ≤ (2255339/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q197 P) (by norm_num : (0 : ℝ) ≤ (2255339/10000000)))
      (mul_le_mul_of_nonneg_left (q213 P) (by norm_num : (0 : ℝ) ≤ (2255339/10000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q227 P) (by norm_num : (0 : ℝ) ≤ (2014397/10000000)))
      (mul_le_mul_of_nonneg_left (q229 P) (by norm_num : (0 : ℝ) ≤ (1147177/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q398 P key) (by norm_num : (0 : ℝ) ≤ (24761/400000)))
      (mul_le_mul_of_nonneg_left (q401 P key) (by norm_num : (0 : ℝ) ≤ (456703/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q402 P key) (by norm_num : (0 : ℝ) ≤ (81161/5000000)))
      (mul_le_mul_of_nonneg_left (q415 P key) (by norm_num : (0 : ℝ) ≤ (24761/400000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q422 P key) (by norm_num : (0 : ℝ) ≤ (24761/400000)))
      (mul_le_mul_of_nonneg_left (q428 P key) (by norm_num : (0 : ℝ) ≤ (24761/400000)))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q437 P key) (by norm_num : (0 : ℝ) ≤ (24761/400000)))
      (mul_le_mul_of_nonneg_left (q444 P key) (by norm_num : (0 : ℝ) ≤ (24761/400000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q449 P key) (by norm_num : (0 : ℝ) ≤ (24761/400000)))
      (mul_le_mul_of_nonneg_left (q583 P) (by norm_num : (0 : ℝ) ≤ (246351/1250000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q645 P) (by norm_num : (0 : ℝ) ≤ (15903/2000000)))
      (mul_le_mul_of_nonneg_left (q653 P) (by norm_num : (0 : ℝ) ≤ (2282183/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q654 P) (by norm_num : (0 : ℝ) ≤ (41941/312500)))
      (mul_le_mul_of_nonneg_left (q718 P) (by norm_num : (0 : ℝ) ≤ (235999/1250000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q726 P) (by norm_num : (0 : ℝ) ≤ (387247/10000000)))
      (mul_le_mul_of_nonneg_left (q740 P) (by norm_num : (0 : ℝ) ≤ (62359/100000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q749 P) (by norm_num : (0 : ℝ) ≤ (2355429/10000000)))
      (mul_le_mul_of_nonneg_left (q796 P) (by norm_num : (0 : ℝ) ≤ (3378757/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q805 P) (by norm_num : (0 : ℝ) ≤ (473/1250)))
      (mul_le_mul_of_nonneg_left (q853 P) (by norm_num : (0 : ℝ) ≤ (4827951/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q1157 P key mark) (by norm_num : (0 : ℝ) ≤ (309849/5000000)))
      (mul_le_mul_of_nonneg_left (q1162 P key mark) (by norm_num : (0 : ℝ) ≤ (507279/2500000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q1208 P key mark) (by norm_num : (0 : ℝ) ≤ (2608093/10000000)))
      (mul_le_mul_of_nonneg_left (q1268 P) (by norm_num : (0 : ℝ) ≤ (319581/400000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper0 P) (by norm_num : (0 : ℝ) ≤ (1/140000000)))
      (mul_le_mul_of_nonneg_left (lower1 P) (by norm_num : (0 : ℝ) ≤ (3/70000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower2 P) (by norm_num : (0 : ℝ) ≤ (3/70000000)))
      (mul_le_mul_of_nonneg_left (upper3 P) (by norm_num : (0 : ℝ) ≤ (1/140000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower4 P) (by norm_num : (0 : ℝ) ≤ (1/21875000)))
      (mul_le_mul_of_nonneg_left (upper5 P) (by norm_num : (0 : ℝ) ≤ (1/70000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper6 P) (by norm_num : (0 : ℝ) ≤ (1/14000000)))
      (mul_le_mul_of_nonneg_left (upper7 P) (by norm_num : (0 : ℝ) ≤ (1/14000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper8 P) (by norm_num : (0 : ℝ) ≤ (1/35000000)))
      (mul_le_mul_of_nonneg_left (upper9 P) (by norm_num : (0 : ℝ) ≤ (1/35000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower10 P) (by norm_num : (0 : ℝ) ≤ (1/70000000)))
      (mul_le_mul_of_nonneg_left (lower11 P) (by norm_num : (0 : ℝ) ≤ (1/70000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper12 P) (by norm_num : (0 : ℝ) ≤ (3/70000000)))
      (mul_le_mul_of_nonneg_left (upper13 P) (by norm_num : (0 : ℝ) ≤ (3/70000000)))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower15 P) (by norm_num : (0 : ℝ) ≤ (3/50000000)))
      (mul_le_mul_of_nonneg_left (upper16 P) (by norm_num : (0 : ℝ) ≤ (19/400000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper17 P) (by norm_num : (0 : ℝ) ≤ (19/400000000)))
      (mul_le_mul_of_nonneg_left (lower18 P) (by norm_num : (0 : ℝ) ≤ (7/500000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper19 P) (by norm_num : (0 : ℝ) ≤ (3/40000000)))
      (mul_le_mul_of_nonneg_left (upper20 P) (by norm_num : (0 : ℝ) ≤ (3/50000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper21 P) (by norm_num : (0 : ℝ) ≤ (3/250000000)))
      (mul_le_mul_of_nonneg_left (upper22 P) (by norm_num : (0 : ℝ) ≤ (37/1000000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower23 P) (by norm_num : (0 : ℝ) ≤ (11/500000000)))
      (mul_le_mul_of_nonneg_left (upper26 P key) (by norm_num : (0 : ℝ) ≤ (2481251/125000000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper28 P key) (by norm_num : (0 : ℝ) ≤ (33641/5000000000000)))
      (mul_le_mul_of_nonneg_left (upper32 P key) (by norm_num : (0 : ℝ) ≤ (1179/200000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper34 P key) (by norm_num : (0 : ℝ) ≤ (379/200000000000)))
      (mul_le_mul_of_nonneg_left (upper36 P key) (by norm_num : (0 : ℝ) ≤ (29/12500000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper38 P key) (by norm_num : (0 : ℝ) ≤ (731/100000000000)))
      (mul_le_mul_of_nonneg_left (upper40 P key) (by norm_num : (0 : ℝ) ≤ (431/100000000000)))))))))
  have th := t10 P
  linarith only [prices,th]

include key mark in
private theorem cap21 : theta P marks 10≤(65589/100000) := by
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q0 P key mark) (by norm_num : (0 : ℝ) ≤ (920983/2500000)))
      (mul_le_mul_of_nonneg_left (q23 P) (by norm_num : (0 : ℝ) ≤ (1304047/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q39 P) (by norm_num : (0 : ℝ) ≤ (1304047/10000000)))
      (mul_le_mul_of_nonneg_left (q83 P) (by norm_num : (0 : ℝ) ≤ (2014397/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q85 P) (by norm_num : (0 : ℝ) ≤ (1147177/10000000)))
      (mul_le_mul_of_nonneg_left (q101 P) (by norm_num : (0 : ℝ) ≤ (2255339/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q117 P) (by norm_num : (0 : ℝ) ≤ (2255339/10000000)))
      (mul_le_mul_of_nonneg_left (q133 P) (by norm_num : (0 : ℝ) ≤ (2255339/10000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q149 P) (by norm_num : (0 : ℝ) ≤ (2255339/10000000)))
      (mul_le_mul_of_nonneg_left (q229 P) (by norm_num : (0 : ℝ) ≤ (1580787/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q398 P key) (by norm_num : (0 : ℝ) ≤ (24761/400000)))
      (mul_le_mul_of_nonneg_left (q401 P key) (by norm_num : (0 : ℝ) ≤ (24761/400000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q415 P key) (by norm_num : (0 : ℝ) ≤ (456703/10000000)))
      (mul_le_mul_of_nonneg_left (q416 P key) (by norm_num : (0 : ℝ) ≤ (81161/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q423 P key) (by norm_num : (0 : ℝ) ≤ (24761/400000)))
      (mul_le_mul_of_nonneg_left (q430 P key) (by norm_num : (0 : ℝ) ≤ (24761/400000)))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q435 P key) (by norm_num : (0 : ℝ) ≤ (24761/400000)))
      (mul_le_mul_of_nonneg_left (q443 P key) (by norm_num : (0 : ℝ) ≤ (24761/400000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q449 P key) (by norm_num : (0 : ℝ) ≤ (24761/400000)))
      (mul_le_mul_of_nonneg_left (q573 P) (by norm_num : (0 : ℝ) ≤ (4827951/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q628 P) (by norm_num : (0 : ℝ) ≤ (3378757/10000000)))
      (mul_le_mul_of_nonneg_left (q637 P) (by norm_num : (0 : ℝ) ≤ (473/1250))))
      (add_le_add (mul_le_mul_of_nonneg_left (q684 P) (by norm_num : (0 : ℝ) ≤ (62359/100000)))
      (mul_le_mul_of_nonneg_left (q693 P) (by norm_num : (0 : ℝ) ≤ (2355429/10000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q774 P) (by norm_num : (0 : ℝ) ≤ (235999/1250000)))
      (mul_le_mul_of_nonneg_left (q782 P) (by norm_num : (0 : ℝ) ≤ (387247/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q813 P) (by norm_num : (0 : ℝ) ≤ (15903/2000000)))
      (mul_le_mul_of_nonneg_left (q821 P) (by norm_num : (0 : ℝ) ≤ (2282183/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q822 P) (by norm_num : (0 : ℝ) ≤ (41941/312500)))
      (mul_le_mul_of_nonneg_left (q863 P) (by norm_num : (0 : ℝ) ≤ (246351/1250000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q1157 P key mark) (by norm_num : (0 : ℝ) ≤ (309849/5000000)))
      (mul_le_mul_of_nonneg_left (q1162 P key mark) (by norm_num : (0 : ℝ) ≤ (507279/2500000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q1208 P key mark) (by norm_num : (0 : ℝ) ≤ (2608093/10000000)))
      (mul_le_mul_of_nonneg_left (q1268 P) (by norm_num : (0 : ℝ) ≤ (2566191/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower0 P) (by norm_num : (0 : ℝ) ≤ (1/140000000)))
      (mul_le_mul_of_nonneg_left (lower1 P) (by norm_num : (0 : ℝ) ≤ (1/17500000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower2 P) (by norm_num : (0 : ℝ) ≤ (1/17500000)))
      (mul_le_mul_of_nonneg_left (lower3 P) (by norm_num : (0 : ℝ) ≤ (1/140000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower4 P) (by norm_num : (0 : ℝ) ≤ (13/175000000)))
      (mul_le_mul_of_nonneg_left (lower5 P) (by norm_num : (0 : ℝ) ≤ (1/70000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper6 P) (by norm_num : (0 : ℝ) ≤ (1/35000000)))
      (mul_le_mul_of_nonneg_left (upper7 P) (by norm_num : (0 : ℝ) ≤ (1/35000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower8 P) (by norm_num : (0 : ℝ) ≤ (1/35000000)))
      (mul_le_mul_of_nonneg_left (lower9 P) (by norm_num : (0 : ℝ) ≤ (1/35000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper10 P) (by norm_num : (0 : ℝ) ≤ (1/70000000)))
      (mul_le_mul_of_nonneg_left (upper11 P) (by norm_num : (0 : ℝ) ≤ (1/70000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper12 P) (by norm_num : (0 : ℝ) ≤ (1/17500000)))
      (mul_le_mul_of_nonneg_left (upper13 P) (by norm_num : (0 : ℝ) ≤ (1/17500000)))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower15 P) (by norm_num : (0 : ℝ) ≤ (3/50000000)))
      (mul_le_mul_of_nonneg_left (upper16 P) (by norm_num : (0 : ℝ) ≤ (19/400000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper17 P) (by norm_num : (0 : ℝ) ≤ (19/400000000)))
      (mul_le_mul_of_nonneg_left (lower18 P) (by norm_num : (0 : ℝ) ≤ (11/500000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper19 P) (by norm_num : (0 : ℝ) ≤ (37/1000000000)))
      (mul_le_mul_of_nonneg_left (upper20 P) (by norm_num : (0 : ℝ) ≤ (3/250000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper21 P) (by norm_num : (0 : ℝ) ≤ (3/50000000)))
      (mul_le_mul_of_nonneg_left (upper22 P) (by norm_num : (0 : ℝ) ≤ (3/40000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower23 P) (by norm_num : (0 : ℝ) ≤ (7/500000000)))
      (mul_le_mul_of_nonneg_left (upper26 P key) (by norm_num : (0 : ℝ) ≤ (2481251/125000000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper28 P key) (by norm_num : (0 : ℝ) ≤ (1179/200000000000)))
      (mul_le_mul_of_nonneg_left (upper32 P key) (by norm_num : (0 : ℝ) ≤ (33641/5000000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper34 P key) (by norm_num : (0 : ℝ) ≤ (431/100000000000)))
      (mul_le_mul_of_nonneg_left (upper36 P key) (by norm_num : (0 : ℝ) ≤ (731/100000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper38 P key) (by norm_num : (0 : ℝ) ≤ (29/12500000000)))
      (mul_le_mul_of_nonneg_left (upper40 P key) (by norm_num : (0 : ℝ) ≤ (379/200000000000)))))))))
  have th := t10 P
  linarith only [prices,th]

include key mark in
private theorem cap22 : (66239/100000)≤theta P marks 11 := by
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q0 P key mark) (by norm_num : (0 : ℝ) ≤ (1608711/5000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (q23 P) (by norm_num : (0 : ℝ) ≤ (340919/2000000)))
      (mul_le_mul_of_nonneg_left (q39 P) (by norm_num : (0 : ℝ) ≤ (340919/2000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q85 P) (by norm_num : (0 : ℝ) ≤ (2142857/5000000)))
      (mul_le_mul_of_nonneg_left (q181 P) (by norm_num : (0 : ℝ) ≤ (2764741/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q183 P) (by norm_num : (0 : ℝ) ≤ (2235259/5000000)))
      (mul_le_mul_of_nonneg_left (q197 P) (by norm_num : (0 : ℝ) ≤ (282271/1000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q213 P) (by norm_num : (0 : ℝ) ≤ (282271/1000000)))
      (mul_le_mul_of_nonneg_left (q227 P) (by norm_num : (0 : ℝ) ≤ (468897/1250000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q229 P) (by norm_num : (0 : ℝ) ≤ (267269/5000000)))
      (mul_le_mul_of_nonneg_left (q315 P key mark) (by norm_num : (0 : ℝ) ≤ (685291/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q398 P key) (by norm_num : (0 : ℝ) ≤ (229801/5000000)))
      (mul_le_mul_of_nonneg_left (q402 P key) (by norm_num : (0 : ℝ) ≤ (229801/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q414 P key) (by norm_num : (0 : ℝ) ≤ (229801/5000000)))
      (mul_le_mul_of_nonneg_left (q423 P key) (by norm_num : (0 : ℝ) ≤ (229801/5000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q429 P key) (by norm_num : (0 : ℝ) ≤ (229801/5000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (q435 P key) (by norm_num : (0 : ℝ) ≤ (229801/5000000)))
      (mul_le_mul_of_nonneg_left (q444 P key) (by norm_num : (0 : ℝ) ≤ (229801/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q449 P key) (by norm_num : (0 : ℝ) ≤ (229801/5000000)))
      (mul_le_mul_of_nonneg_left (q583 P) (by norm_num : (0 : ℝ) ≤ (9653/80000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q645 P) (by norm_num : (0 : ℝ) ≤ (423173/1250000)))
      (mul_le_mul_of_nonneg_left (q653 P) (by norm_num : (0 : ℝ) ≤ (42399/625000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q709 P) (by norm_num : (0 : ℝ) ≤ (9443/312500)))
      (mul_le_mul_of_nonneg_left (q710 P) (by norm_num : (0 : ℝ) ≤ (116857/1000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q717 P) (by norm_num : (0 : ℝ) ≤ (1164451/10000000)))
      (mul_le_mul_of_nonneg_left (q751 P) (by norm_num : (0 : ℝ) ≤ (9653/80000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q796 P) (by norm_num : (0 : ℝ) ≤ (361447/625000)))
      (mul_le_mul_of_nonneg_left (q805 P) (by norm_num : (0 : ℝ) ≤ (36631/312500))))
      (add_le_add (mul_le_mul_of_nonneg_left (q853 P) (by norm_num : (0 : ℝ) ≤ (507971/1250000)))
      (mul_le_mul_of_nonneg_left (q1157 P key mark) (by norm_num : (0 : ℝ) ≤ (1200141/5000000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q1209 P key mark) (by norm_num : (0 : ℝ) ≤ (2130743/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (q1268 P) (by norm_num : (0 : ℝ) ≤ (4174741/5000000)))
      (mul_le_mul_of_nonneg_left (upper0 P) (by norm_num : (0 : ℝ) ≤ (3/175000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower1 P) (by norm_num : (0 : ℝ) ≤ (3/70000000)))
      (mul_le_mul_of_nonneg_left (lower2 P) (by norm_num : (0 : ℝ) ≤ (3/70000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper3 P) (by norm_num : (0 : ℝ) ≤ (3/175000000)))
      (mul_le_mul_of_nonneg_left (upper4 P) (by norm_num : (0 : ℝ) ≤ (1/70000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper5 P) (by norm_num : (0 : ℝ) ≤ (1/70000000)))
      (mul_le_mul_of_nonneg_left (lower6 P) (by norm_num : (0 : ℝ) ≤ (1/35000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower7 P) (by norm_num : (0 : ℝ) ≤ (1/35000000)))
      (mul_le_mul_of_nonneg_left (lower8 P) (by norm_num : (0 : ℝ) ≤ (1/14000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower9 P) (by norm_num : (0 : ℝ) ≤ (1/14000000)))
      (mul_le_mul_of_nonneg_left (lower10 P) (by norm_num : (0 : ℝ) ≤ (1/70000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower11 P) (by norm_num : (0 : ℝ) ≤ (1/70000000)))
      (mul_le_mul_of_nonneg_left (lower12 P) (by norm_num : (0 : ℝ) ≤ (1/17500000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower13 P) (by norm_num : (0 : ℝ) ≤ (1/17500000)))
      (add_le_add (mul_le_mul_of_nonneg_left (lower16 P) (by norm_num : (0 : ℝ) ≤ (1/80000000)))
      (mul_le_mul_of_nonneg_left (lower17 P) (by norm_num : (0 : ℝ) ≤ (1/80000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper18 P) (by norm_num : (0 : ℝ) ≤ (31/1000000000)))
      (mul_le_mul_of_nonneg_left (lower20 P) (by norm_num : (0 : ℝ) ≤ (1/20000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower21 P) (by norm_num : (0 : ℝ) ≤ (7/1000000000)))
      (mul_le_mul_of_nonneg_left (lower22 P) (by norm_num : (0 : ℝ) ≤ (1/50000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper23 P) (by norm_num : (0 : ℝ) ≤ (17/1000000000)))
      (mul_le_mul_of_nonneg_left (upper26 P key) (by norm_num : (0 : ℝ) ≤ (30917403867097/2500000000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower28 P key) (by norm_num : (0 : ℝ) ≤ (16829/1250000000000)))
      (mul_le_mul_of_nonneg_left (lower32 P key) (by norm_num : (0 : ℝ) ≤ (4197/312500000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower34 P key) (by norm_num : (0 : ℝ) ≤ (16829/1250000000000)))
      (mul_le_mul_of_nonneg_left (lower36 P key) (by norm_num : (0 : ℝ) ≤ (25661/2500000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower38 P key) (by norm_num : (0 : ℝ) ≤ (4197/312500000000)))
      (mul_le_mul_of_nonneg_left (lower40 P key) (by norm_num : (0 : ℝ) ≤ (16829/1250000000000)))))))))
  have th := t11 P
  linarith only [prices,th]

include key mark in
private theorem cap23 : theta P marks 11≤(72101/100000) := by
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q0 P key mark) (by norm_num : (0 : ℝ) ≤ (1695269/5000000)))
      (mul_le_mul_of_nonneg_left (q23 P) (by norm_num : (0 : ℝ) ≤ (1200191/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q39 P) (by norm_num : (0 : ℝ) ≤ (1200191/10000000)))
      (mul_le_mul_of_nonneg_left (q85 P) (by norm_num : (0 : ℝ) ≤ (2526961/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q101 P) (by norm_num : (0 : ℝ) ≤ (535163/2000000)))
      (mul_le_mul_of_nonneg_left (q117 P) (by norm_num : (0 : ℝ) ≤ (535163/2000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q133 P) (by norm_num : (0 : ℝ) ≤ (535163/2000000)))
      (mul_le_mul_of_nonneg_left (q149 P) (by norm_num : (0 : ℝ) ≤ (535163/2000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q165 P) (by norm_num : (0 : ℝ) ≤ (2315197/5000000)))
      (mul_le_mul_of_nonneg_left (q167 P) (by norm_num : (0 : ℝ) ≤ (2684803/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q231 P) (by norm_num : (0 : ℝ) ≤ (2526961/10000000)))
      (mul_le_mul_of_nonneg_left (q398 P key) (by norm_num : (0 : ℝ) ≤ (102543/2000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q401 P key) (by norm_num : (0 : ℝ) ≤ (102543/2000000)))
      (mul_le_mul_of_nonneg_left (q416 P key) (by norm_num : (0 : ℝ) ≤ (102543/2000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q423 P key) (by norm_num : (0 : ℝ) ≤ (102543/2000000)))
      (mul_le_mul_of_nonneg_left (q430 P key) (by norm_num : (0 : ℝ) ≤ (102543/2000000)))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q435 P key) (by norm_num : (0 : ℝ) ≤ (102543/2000000)))
      (mul_le_mul_of_nonneg_left (q443 P key) (by norm_num : (0 : ℝ) ≤ (102543/2000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q449 P key) (by norm_num : (0 : ℝ) ≤ (102543/2000000)))
      (mul_le_mul_of_nonneg_left (q573 P) (by norm_num : (0 : ℝ) ≤ (283337/625000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q628 P) (by norm_num : (0 : ℝ) ≤ (511887/2000000)))
      (mul_le_mul_of_nonneg_left (q637 P) (by norm_num : (0 : ℝ) ≤ (130147/400000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q684 P) (by norm_num : (0 : ℝ) ≤ (2708289/5000000)))
      (mul_le_mul_of_nonneg_left (q693 P) (by norm_num : (0 : ℝ) ≤ (114069/625000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q751 P) (by norm_num : (0 : ℝ) ≤ (1346067/10000000)))
      (mul_le_mul_of_nonneg_left (q822 P) (by norm_num : (0 : ℝ) ≤ (38571/250000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q829 P) (by norm_num : (0 : ℝ) ≤ (305847/2500000)))
      (mul_le_mul_of_nonneg_left (q830 P) (by norm_num : (0 : ℝ) ≤ (8411/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q862 P) (by norm_num : (0 : ℝ) ≤ (135173/10000000)))
      (mul_le_mul_of_nonneg_left (q863 P) (by norm_num : (0 : ℝ) ≤ (761293/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q870 P) (by norm_num : (0 : ℝ) ≤ (18491/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (q1162 P key mark) (by norm_num : (0 : ℝ) ≤ (324909/2500000)))
      (mul_le_mul_of_nonneg_left (q1163 P key mark) (by norm_num : (0 : ℝ) ≤ (365787/5000000)))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q1208 P key mark) (by norm_num : (0 : ℝ) ≤ (2400381/10000000)))
      (mul_le_mul_of_nonneg_left (q1268 P) (by norm_num : (0 : ℝ) ≤ (420321/1000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower0 P) (by norm_num : (0 : ℝ) ≤ (1/140000000)))
      (mul_le_mul_of_nonneg_left (lower1 P) (by norm_num : (0 : ℝ) ≤ (1/17500000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower2 P) (by norm_num : (0 : ℝ) ≤ (1/17500000)))
      (mul_le_mul_of_nonneg_left (lower3 P) (by norm_num : (0 : ℝ) ≤ (1/140000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper4 P) (by norm_num : (0 : ℝ) ≤ (9/350000000)))
      (mul_le_mul_of_nonneg_left (lower5 P) (by norm_num : (0 : ℝ) ≤ (1/70000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower6 P) (by norm_num : (0 : ℝ) ≤ (1/14000000)))
      (mul_le_mul_of_nonneg_left (lower7 P) (by norm_num : (0 : ℝ) ≤ (1/14000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower8 P) (by norm_num : (0 : ℝ) ≤ (9/70000000)))
      (mul_le_mul_of_nonneg_left (lower9 P) (by norm_num : (0 : ℝ) ≤ (9/70000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper10 P) (by norm_num : (0 : ℝ) ≤ (1/70000000)))
      (mul_le_mul_of_nonneg_left (upper11 P) (by norm_num : (0 : ℝ) ≤ (1/70000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower12 P) (by norm_num : (0 : ℝ) ≤ (3/70000000)))
      (mul_le_mul_of_nonneg_left (lower13 P) (by norm_num : (0 : ℝ) ≤ (3/70000000)))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower14 P) (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (mul_le_mul_of_nonneg_left (lower15 P) (by norm_num : (0 : ℝ) ≤ (3/50000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower16 P) (by norm_num : (0 : ℝ) ≤ (13/400000000)))
      (mul_le_mul_of_nonneg_left (lower17 P) (by norm_num : (0 : ℝ) ≤ (13/400000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower18 P) (by norm_num : (0 : ℝ) ≤ (31/1000000000)))
      (mul_le_mul_of_nonneg_left (lower19 P) (by norm_num : (0 : ℝ) ≤ (11/200000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower20 P) (by norm_num : (0 : ℝ) ≤ (1/12500000)))
      (mul_le_mul_of_nonneg_left (lower21 P) (by norm_num : (0 : ℝ) ≤ (19/1000000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower22 P) (by norm_num : (0 : ℝ) ≤ (1/20000000)))
      (mul_le_mul_of_nonneg_left (lower23 P) (by norm_num : (0 : ℝ) ≤ (23/400000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper26 P key) (by norm_num : (0 : ℝ) ≤ (661407/100000000000000)))
      (mul_le_mul_of_nonneg_left (upper28 P key) (by norm_num : (0 : ℝ) ≤ (8477/1000000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper32 P key) (by norm_num : (0 : ℝ) ≤ (453/500000000000)))
      (mul_le_mul_of_nonneg_left (upper34 P key) (by norm_num : (0 : ℝ) ≤ (1953/500000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper36 P key) (by norm_num : (0 : ℝ) ≤ (3453/500000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (lower38 P key) (by norm_num : (0 : ℝ) ≤ (273/62500000000)))
      (mul_le_mul_of_nonneg_left (upper40 P key) (by norm_num : (0 : ℝ) ≤ (2477/1000000000000))))))))))
  have th := t11 P
  linarith only [prices,th]

include key mark in
private theorem cap24 : (2911/4000)≤theta P marks 12 := by
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q0 P key mark) (by norm_num : (0 : ℝ) ≤ (1593031/5000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (q23 P) (by norm_num : (0 : ℝ) ≤ (2001163/10000000)))
      (mul_le_mul_of_nonneg_left (q39 P) (by norm_num : (0 : ℝ) ≤ (2001163/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q85 P) (by norm_num : (0 : ℝ) ≤ (486647/1000000)))
      (mul_le_mul_of_nonneg_left (q197 P) (by norm_num : (0 : ℝ) ≤ (352937/2000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q213 P) (by norm_num : (0 : ℝ) ≤ (352937/2000000)))
      (mul_le_mul_of_nonneg_left (q227 P) (by norm_num : (0 : ℝ) ≤ (486647/1000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q398 P key) (by norm_num : (0 : ℝ) ≤ (553023/10000000)))
      (mul_le_mul_of_nonneg_left (q401 P key) (by norm_num : (0 : ℝ) ≤ (410941/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q402 P key) (by norm_num : (0 : ℝ) ≤ (142081/10000000)))
      (mul_le_mul_of_nonneg_left (q414 P key) (by norm_num : (0 : ℝ) ≤ (553023/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q423 P key) (by norm_num : (0 : ℝ) ≤ (553023/10000000)))
      (mul_le_mul_of_nonneg_left (q429 P key) (by norm_num : (0 : ℝ) ≤ (553023/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q435 P key) (by norm_num : (0 : ℝ) ≤ (553023/10000000)))
      (mul_le_mul_of_nonneg_left (q444 P key) (by norm_num : (0 : ℝ) ≤ (553023/10000000)))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q449 P key) (by norm_num : (0 : ℝ) ≤ (553023/10000000)))
      (mul_le_mul_of_nonneg_left (q575 P) (by norm_num : (0 : ℝ) ≤ (735993/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q583 P) (by norm_num : (0 : ℝ) ≤ (89487/1250000)))
      (mul_le_mul_of_nonneg_left (q637 P) (by norm_num : (0 : ℝ) ≤ (1925117/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q645 P) (by norm_num : (0 : ℝ) ≤ (2964671/10000000)))
      (mul_le_mul_of_nonneg_left (q701 P) (by norm_num : (0 : ℝ) ≤ (55031/500000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q709 P) (by norm_num : (0 : ℝ) ≤ (278013/2000000)))
      (mul_le_mul_of_nonneg_left (q710 P) (by norm_num : (0 : ℝ) ≤ (242633/2500000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q774 P) (by norm_num : (0 : ℝ) ≤ (1836797/10000000)))
      (mul_le_mul_of_nonneg_left (q782 P) (by norm_num : (0 : ℝ) ≤ (24481/1250000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q796 P) (by norm_num : (0 : ℝ) ≤ (7899201/10000000)))
      (mul_le_mul_of_nonneg_left (q805 P) (by norm_num : (0 : ℝ) ≤ (940187/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q853 P) (by norm_num : (0 : ℝ) ≤ (538629/1250000)))
      (mul_le_mul_of_nonneg_left (q1035 P key mark) (by norm_num : (0 : ℝ) ≤ (27749/200000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q1157 P key mark) (by norm_num : (0 : ℝ) ≤ (3244313/10000000)))
      (mul_le_mul_of_nonneg_left (q1203 P key mark) (by norm_num : (0 : ℝ) ≤ (45193/5000000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q1209 P key mark) (by norm_num : (0 : ℝ) ≤ (1023619/10000000)))
      (mul_le_mul_of_nonneg_left (q1268 P) (by norm_num : (0 : ℝ) ≤ (4587751/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower0 P) (by norm_num : (0 : ℝ) ≤ (1/7000000)))
      (mul_le_mul_of_nonneg_left (lower1 P) (by norm_num : (0 : ℝ) ≤ (3/70000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower2 P) (by norm_num : (0 : ℝ) ≤ (3/70000000)))
      (mul_le_mul_of_nonneg_left (lower3 P) (by norm_num : (0 : ℝ) ≤ (1/7000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper4 P) (by norm_num : (0 : ℝ) ≤ (9/140000000)))
      (mul_le_mul_of_nonneg_left (upper5 P) (by norm_num : (0 : ℝ) ≤ (1/70000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower6 P) (by norm_num : (0 : ℝ) ≤ (1/35000000)))
      (mul_le_mul_of_nonneg_left (lower7 P) (by norm_num : (0 : ℝ) ≤ (1/35000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower8 P) (by norm_num : (0 : ℝ) ≤ (1/14000000)))
      (mul_le_mul_of_nonneg_left (lower9 P) (by norm_num : (0 : ℝ) ≤ (1/14000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower10 P) (by norm_num : (0 : ℝ) ≤ (1/70000000)))
      (mul_le_mul_of_nonneg_left (lower11 P) (by norm_num : (0 : ℝ) ≤ (1/70000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper12 P) (by norm_num : (0 : ℝ) ≤ (3/70000000)))
      (mul_le_mul_of_nonneg_left (upper13 P) (by norm_num : (0 : ℝ) ≤ (3/70000000)))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper15 P) (by norm_num : (0 : ℝ) ≤ (1/20000000)))
      (mul_le_mul_of_nonneg_left (lower16 P) (by norm_num : (0 : ℝ) ≤ (13/400000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower17 P) (by norm_num : (0 : ℝ) ≤ (13/400000000)))
      (mul_le_mul_of_nonneg_left (upper18 P) (by norm_num : (0 : ℝ) ≤ (11/200000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper19 P) (by norm_num : (0 : ℝ) ≤ (1/40000000)))
      (mul_le_mul_of_nonneg_left (upper21 P) (by norm_num : (0 : ℝ) ≤ (9/100000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper22 P) (by norm_num : (0 : ℝ) ≤ (11/200000000)))
      (mul_le_mul_of_nonneg_left (upper23 P) (by norm_num : (0 : ℝ) ≤ (1/20000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower26 P key) (by norm_num : (0 : ℝ) ≤ (351486263/5000000000000000)))
      (mul_le_mul_of_nonneg_left (upper28 P key) (by norm_num : (0 : ℝ) ≤ (115901/5000000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower29 P) (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (mul_le_mul_of_nonneg_left (lower32 P key) (by norm_num : (0 : ℝ) ≤ (7803/312500000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower34 P key) (by norm_num : (0 : ℝ) ≤ (67467/2500000000000)))
      (mul_le_mul_of_nonneg_left (lower36 P key) (by norm_num : (0 : ℝ) ≤ (108803/5000000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower38 P key) (by norm_num : (0 : ℝ) ≤ (6553/312500000000)))
      (mul_le_mul_of_nonneg_left (lower40 P key) (by norm_num : (0 : ℝ) ≤ (74967/2500000000000)))))))))
  have th := t12 P
  linarith only [prices,th]

include key mark in
private theorem cap25 : theta P marks 12≤(78883/100000) := by
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q0 P key mark) (by norm_num : (0 : ℝ) ≤ (3372997/10000000)))
      (mul_le_mul_of_nonneg_left (q23 P) (by norm_num : (0 : ℝ) ≤ (1193981/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q39 P) (by norm_num : (0 : ℝ) ≤ (1193981/10000000)))
      (mul_le_mul_of_nonneg_left (q85 P) (by norm_num : (0 : ℝ) ≤ (853759/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q101 P) (by norm_num : (0 : ℝ) ≤ (141203/1000000)))
      (mul_le_mul_of_nonneg_left (q117 P) (by norm_num : (0 : ℝ) ≤ (141203/1000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q133 P) (by norm_num : (0 : ℝ) ≤ (141203/1000000)))
      (mul_le_mul_of_nonneg_left (q149 P) (by norm_num : (0 : ℝ) ≤ (141203/1000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q165 P) (by norm_num : (0 : ℝ) ≤ (141203/1000000)))
      (mul_le_mul_of_nonneg_left (q181 P) (by norm_num : (0 : ℝ) ≤ (141203/1000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q231 P) (by norm_num : (0 : ℝ) ≤ (853759/5000000)))
      (mul_le_mul_of_nonneg_left (q397 P key) (by norm_num : (0 : ℝ) ≤ (628809/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q400 P key) (by norm_num : (0 : ℝ) ≤ (628809/10000000)))
      (mul_le_mul_of_nonneg_left (q415 P key) (by norm_num : (0 : ℝ) ≤ (19943/400000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q416 P key) (by norm_num : (0 : ℝ) ≤ (65117/5000000)))
      (mul_le_mul_of_nonneg_left (q423 P key) (by norm_num : (0 : ℝ) ≤ (628809/10000000)))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q430 P key) (by norm_num : (0 : ℝ) ≤ (628809/10000000)))
      (mul_le_mul_of_nonneg_left (q437 P key) (by norm_num : (0 : ℝ) ≤ (628809/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q442 P key) (by norm_num : (0 : ℝ) ≤ (628809/10000000)))
      (mul_le_mul_of_nonneg_left (q449 P key) (by norm_num : (0 : ℝ) ≤ (628809/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q573 P) (by norm_num : (0 : ℝ) ≤ (732671/2500000)))
      (mul_le_mul_of_nonneg_left (q581 P) (by norm_num : (0 : ℝ) ≤ (962301/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q628 P) (by norm_num : (0 : ℝ) ≤ (407783/2000000)))
      (mul_le_mul_of_nonneg_left (q637 P) (by norm_num : (0 : ℝ) ≤ (4540431/10000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q684 P) (by norm_num : (0 : ℝ) ≤ (2448029/5000000)))
      (mul_le_mul_of_nonneg_left (q693 P) (by norm_num : (0 : ℝ) ≤ (3111859/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q740 P) (by norm_num : (0 : ℝ) ≤ (7753201/10000000)))
      (mul_le_mul_of_nonneg_left (q749 P) (by norm_num : (0 : ℝ) ≤ (210411/1250000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q823 P) (by norm_num : (0 : ℝ) ≤ (21319/2500000)))
      (mul_le_mul_of_nonneg_left (q830 P) (by norm_num : (0 : ℝ) ≤ (1095907/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q870 P) (by norm_num : (0 : ℝ) ≤ (1215499/10000000)))
      (mul_le_mul_of_nonneg_left (q871 P) (by norm_num : (0 : ℝ) ≤ (195661/2500000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q1162 P key mark) (by norm_num : (0 : ℝ) ≤ (1552289/10000000)))
      (mul_le_mul_of_nonneg_left (q1208 P key mark) (by norm_num : (0 : ℝ) ≤ (1193981/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q1268 P) (by norm_num : (0 : ℝ) ≤ (3705661/10000000)))
      (mul_le_mul_of_nonneg_left (upper0 P) (by norm_num : (0 : ℝ) ≤ (3/70000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper1 P) (by norm_num : (0 : ℝ) ≤ (3/70000000)))
      (mul_le_mul_of_nonneg_left (upper2 P) (by norm_num : (0 : ℝ) ≤ (3/70000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper3 P) (by norm_num : (0 : ℝ) ≤ (3/70000000)))
      (mul_le_mul_of_nonneg_left (lower4 P) (by norm_num : (0 : ℝ) ≤ (3/700000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower5 P) (by norm_num : (0 : ℝ) ≤ (1/70000000)))
      (mul_le_mul_of_nonneg_left (lower6 P) (by norm_num : (0 : ℝ) ≤ (1/14000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower7 P) (by norm_num : (0 : ℝ) ≤ (1/14000000)))
      (mul_le_mul_of_nonneg_left (lower8 P) (by norm_num : (0 : ℝ) ≤ (1/35000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower9 P) (by norm_num : (0 : ℝ) ≤ (1/35000000)))
      (mul_le_mul_of_nonneg_left (lower10 P) (by norm_num : (0 : ℝ) ≤ (3/35000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower11 P) (by norm_num : (0 : ℝ) ≤ (3/35000000)))
      (mul_le_mul_of_nonneg_left (lower12 P) (by norm_num : (0 : ℝ) ≤ (3/70000000)))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower13 P) (by norm_num : (0 : ℝ) ≤ (3/70000000)))
      (mul_le_mul_of_nonneg_left (upper15 P) (by norm_num : (0 : ℝ) ≤ (1/100000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper16 P) (by norm_num : (0 : ℝ) ≤ (27/400000000)))
      (mul_le_mul_of_nonneg_left (upper17 P) (by norm_num : (0 : ℝ) ≤ (27/400000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper18 P) (by norm_num : (0 : ℝ) ≤ (57/1000000000)))
      (mul_le_mul_of_nonneg_left (upper19 P) (by norm_num : (0 : ℝ) ≤ (3/200000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper20 P) (by norm_num : (0 : ℝ) ≤ (1/25000000)))
      (mul_le_mul_of_nonneg_left (upper21 P) (by norm_num : (0 : ℝ) ≤ (3/200000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper23 P) (by norm_num : (0 : ℝ) ≤ (3/40000000)))
      (mul_le_mul_of_nonneg_left (upper26 P key) (by norm_num : (0 : ℝ) ≤ (40097/100000000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper28 P key) (by norm_num : (0 : ℝ) ≤ (1701/312500000000)))
      (mul_le_mul_of_nonneg_left (upper32 P key) (by norm_num : (0 : ℝ) ≤ (46553/5000000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper34 P key) (by norm_num : (0 : ℝ) ≤ (18639/2500000000000)))
      (mul_le_mul_of_nonneg_left (upper36 P key) (by norm_num : (0 : ℝ) ≤ (11139/2500000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper38 P key) (by norm_num : (0 : ℝ) ≤ (18639/2500000000000)))
      (mul_le_mul_of_nonneg_left (upper40 P key) (by norm_num : (0 : ℝ) ≤ (269/78125000000)))))))))
  have th := t12 P
  linarith only [prices,th]

include key mark in
private theorem cap26 : (19893/25000)≤theta P marks 13 := by
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q0 P key mark) (by norm_num : (0 : ℝ) ≤ (871139/2500000)))
      (add_le_add (mul_le_mul_of_nonneg_left (q23 P) (by norm_num : (0 : ℝ) ≤ (1032461/5000000)))
      (mul_le_mul_of_nonneg_left (q39 P) (by norm_num : (0 : ℝ) ≤ (1032461/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q85 P) (by norm_num : (0 : ℝ) ≤ (5616841/10000000)))
      (mul_le_mul_of_nonneg_left (q213 P) (by norm_num : (0 : ℝ) ≤ (1692753/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q215 P) (by norm_num : (0 : ℝ) ≤ (3307247/5000000)))
      (mul_le_mul_of_nonneg_left (q227 P) (by norm_num : (0 : ℝ) ≤ (5616841/10000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q398 P key) (by norm_num : (0 : ℝ) ≤ (475277/10000000)))
      (mul_le_mul_of_nonneg_left (q402 P key) (by norm_num : (0 : ℝ) ≤ (475277/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q414 P key) (by norm_num : (0 : ℝ) ≤ (300757/10000000)))
      (mul_le_mul_of_nonneg_left (q415 P key) (by norm_num : (0 : ℝ) ≤ (4363/250000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q423 P key) (by norm_num : (0 : ℝ) ≤ (475277/10000000)))
      (mul_le_mul_of_nonneg_left (q429 P key) (by norm_num : (0 : ℝ) ≤ (8619/1250000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q430 P key) (by norm_num : (0 : ℝ) ≤ (16253/400000)))
      (mul_le_mul_of_nonneg_left (q436 P key) (by norm_num : (0 : ℝ) ≤ (475277/10000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q442 P key) (by norm_num : (0 : ℝ) ≤ (475277/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (q449 P key) (by norm_num : (0 : ℝ) ≤ (475277/10000000)))
      (mul_le_mul_of_nonneg_left (q575 P) (by norm_num : (0 : ℝ) ≤ (95949/1000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q583 P) (by norm_num : (0 : ℝ) ≤ (385733/10000000)))
      (mul_le_mul_of_nonneg_left (q636 P) (by norm_num : (0 : ℝ) ≤ (1331127/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q645 P) (by norm_num : (0 : ℝ) ≤ (2871239/10000000)))
      (mul_le_mul_of_nonneg_left (q701 P) (by norm_num : (0 : ℝ) ≤ (124073/500000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q709 P) (by norm_num : (0 : ℝ) ≤ (1623461/10000000)))
      (mul_le_mul_of_nonneg_left (q766 P) (by norm_num : (0 : ℝ) ≤ (1059937/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q773 P) (by norm_num : (0 : ℝ) ≤ (1394841/10000000)))
      (mul_le_mul_of_nonneg_left (q774 P) (by norm_num : (0 : ℝ) ≤ (55393/2500000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q807 P) (by norm_num : (0 : ℝ) ≤ (623889/5000000)))
      (mul_le_mul_of_nonneg_left (q853 P) (by norm_num : (0 : ℝ) ≤ (2101183/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q1035 P key mark) (by norm_num : (0 : ℝ) ≤ (1032461/10000000)))
      (mul_le_mul_of_nonneg_left (q1157 P key mark) (by norm_num : (0 : ℝ) ≤ (3744561/10000000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q1209 P key mark) (by norm_num : (0 : ℝ) ≤ (1548691/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (q1268 P) (by norm_num : (0 : ℝ) ≤ (9819207/10000000)))
      (mul_le_mul_of_nonneg_left (upper0 P) (by norm_num : (0 : ℝ) ≤ (17/175000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper1 P) (by norm_num : (0 : ℝ) ≤ (1/17500000)))
      (mul_le_mul_of_nonneg_left (upper2 P) (by norm_num : (0 : ℝ) ≤ (1/17500000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper3 P) (by norm_num : (0 : ℝ) ≤ (17/175000000)))
      (mul_le_mul_of_nonneg_left (lower4 P) (by norm_num : (0 : ℝ) ≤ (1/28000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper5 P) (by norm_num : (0 : ℝ) ≤ (1/70000000)))
      (mul_le_mul_of_nonneg_left (lower6 P) (by norm_num : (0 : ℝ) ≤ (1/35000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower7 P) (by norm_num : (0 : ℝ) ≤ (1/35000000)))
      (mul_le_mul_of_nonneg_left (upper8 P) (by norm_num : (0 : ℝ) ≤ (1/35000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper9 P) (by norm_num : (0 : ℝ) ≤ (1/35000000)))
      (mul_le_mul_of_nonneg_left (lower10 P) (by norm_num : (0 : ℝ) ≤ (1/70000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower11 P) (by norm_num : (0 : ℝ) ≤ (1/70000000)))
      (mul_le_mul_of_nonneg_left (upper12 P) (by norm_num : (0 : ℝ) ≤ (3/70000000)))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper13 P) (by norm_num : (0 : ℝ) ≤ (3/70000000)))
      (mul_le_mul_of_nonneg_left (lower15 P) (by norm_num : (0 : ℝ) ≤ (1/20000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper16 P) (by norm_num : (0 : ℝ) ≤ (3/40000000)))
      (mul_le_mul_of_nonneg_left (upper17 P) (by norm_num : (0 : ℝ) ≤ (3/40000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower18 P) (by norm_num : (0 : ℝ) ≤ (11/1000000000)))
      (mul_le_mul_of_nonneg_left (lower19 P) (by norm_num : (0 : ℝ) ≤ (1/40000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower21 P) (by norm_num : (0 : ℝ) ≤ (1/20000000)))
      (mul_le_mul_of_nonneg_left (upper22 P) (by norm_num : (0 : ℝ) ≤ (19/1000000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower23 P) (by norm_num : (0 : ℝ) ≤ (1/100000000)))
      (mul_le_mul_of_nonneg_left (upper26 P key) (by norm_num : (0 : ℝ) ≤ (131553521547713/5000000000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower28 P key) (by norm_num : (0 : ℝ) ≤ (23233/2500000000000)))
      (mul_le_mul_of_nonneg_left (lower32 P key) (by norm_num : (0 : ℝ) ≤ (1269/625000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower34 P key) (by norm_num : (0 : ℝ) ≤ (23233/2500000000000)))
      (mul_le_mul_of_nonneg_left (lower36 P key) (by norm_num : (0 : ℝ) ≤ (19261/2500000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower38 P key) (by norm_num : (0 : ℝ) ≤ (27497/5000000000000)))
      (mul_le_mul_of_nonneg_left (lower40 P key) (by norm_num : (0 : ℝ) ≤ (359/39062500000)))))))))
  have th := t13 P
  linarith only [prices,th]

include key mark in
private theorem cap27 : theta P marks 13≤(21363/25000) := by
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q0 P key mark) (by norm_num : (0 : ℝ) ≤ (415269/1250000)))
      (mul_le_mul_of_nonneg_left (q25 P) (by norm_num : (0 : ℝ) ≤ (138423/1250000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q41 P) (by norm_num : (0 : ℝ) ≤ (138423/1250000)))
      (mul_le_mul_of_nonneg_left (q85 P) (by norm_num : (0 : ℝ) ≤ (505077/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q101 P) (by norm_num : (0 : ℝ) ≤ (1181793/5000000)))
      (mul_le_mul_of_nonneg_left (q117 P) (by norm_num : (0 : ℝ) ≤ (1181793/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q133 P) (by norm_num : (0 : ℝ) ≤ (1181793/5000000)))
      (mul_le_mul_of_nonneg_left (q149 P) (by norm_num : (0 : ℝ) ≤ (1181793/5000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q165 P) (by norm_num : (0 : ℝ) ≤ (1181793/5000000)))
      (mul_le_mul_of_nonneg_left (q181 P) (by norm_num : (0 : ℝ) ≤ (1181793/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q197 P) (by norm_num : (0 : ℝ) ≤ (5387077/10000000)))
      (mul_le_mul_of_nonneg_left (q199 P) (by norm_num : (0 : ℝ) ≤ (4612923/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q233 P) (by norm_num : (0 : ℝ) ≤ (505077/5000000)))
      (mul_le_mul_of_nonneg_left (q396 P key) (by norm_num : (0 : ℝ) ≤ (26791/2500000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q397 P key) (by norm_num : (0 : ℝ) ≤ (13117/312500)))
      (mul_le_mul_of_nonneg_left (q400 P key) (by norm_num : (0 : ℝ) ≤ (526909/10000000)))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q416 P key) (by norm_num : (0 : ℝ) ≤ (526909/10000000)))
      (mul_le_mul_of_nonneg_left (q423 P key) (by norm_num : (0 : ℝ) ≤ (526909/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q430 P key) (by norm_num : (0 : ℝ) ≤ (526909/10000000)))
      (mul_le_mul_of_nonneg_left (q437 P key) (by norm_num : (0 : ℝ) ≤ (526909/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q442 P key) (by norm_num : (0 : ℝ) ≤ (526909/10000000)))
      (mul_le_mul_of_nonneg_left (q449 P key) (by norm_num : (0 : ℝ) ≤ (526909/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q581 P) (by norm_num : (0 : ℝ) ≤ (4658891/10000000)))
      (mul_le_mul_of_nonneg_left (q628 P) (by norm_num : (0 : ℝ) ≤ (150279/10000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q637 P) (by norm_num : (0 : ℝ) ≤ (4583751/10000000)))
      (mul_le_mul_of_nonneg_left (q684 P) (by norm_num : (0 : ℝ) ≤ (1503711/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q693 P) (by norm_num : (0 : ℝ) ≤ (157759/500000)))
      (mul_le_mul_of_nonneg_left (q740 P) (by norm_num : (0 : ℝ) ≤ (1172913/2000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q749 P) (by norm_num : (0 : ℝ) ≤ (107913/625000)))
      (mul_le_mul_of_nonneg_left (q807 P) (by norm_num : (0 : ℝ) ≤ (1383331/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q878 P) (by norm_num : (0 : ℝ) ≤ (198991/2000000)))
      (mul_le_mul_of_nonneg_left (q879 P) (by norm_num : (0 : ℝ) ≤ (42161/1250000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q886 P) (by norm_num : (0 : ℝ) ≤ (93901/2000000)))
      (mul_le_mul_of_nonneg_left (q1162 P key mark) (by norm_num : (0 : ℝ) ≤ (459161/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q1208 P key mark) (by norm_num : (0 : ℝ) ≤ (138423/625000)))
      (mul_le_mul_of_nonneg_left (q1268 P) (by norm_num : (0 : ℝ) ≤ (1405951/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower0 P) (by norm_num : (0 : ℝ) ≤ (1/17500000)))
      (mul_le_mul_of_nonneg_left (lower1 P) (by norm_num : (0 : ℝ) ≤ (1/17500000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower2 P) (by norm_num : (0 : ℝ) ≤ (1/17500000)))
      (mul_le_mul_of_nonneg_left (lower3 P) (by norm_num : (0 : ℝ) ≤ (1/17500000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower4 P) (by norm_num : (0 : ℝ) ≤ (3/87500000)))
      (mul_le_mul_of_nonneg_left (lower5 P) (by norm_num : (0 : ℝ) ≤ (1/70000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper6 P) (by norm_num : (0 : ℝ) ≤ (1/35000000)))
      (mul_le_mul_of_nonneg_left (upper7 P) (by norm_num : (0 : ℝ) ≤ (1/35000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower8 P) (by norm_num : (0 : ℝ) ≤ (1/35000000)))
      (mul_le_mul_of_nonneg_left (lower9 P) (by norm_num : (0 : ℝ) ≤ (1/35000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper10 P) (by norm_num : (0 : ℝ) ≤ (1/70000000)))
      (mul_le_mul_of_nonneg_left (upper11 P) (by norm_num : (0 : ℝ) ≤ (1/70000000)))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower12 P) (by norm_num : (0 : ℝ) ≤ (3/70000000)))
      (mul_le_mul_of_nonneg_left (lower13 P) (by norm_num : (0 : ℝ) ≤ (3/70000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower15 P) (by norm_num : (0 : ℝ) ≤ (1/50000000)))
      (mul_le_mul_of_nonneg_left (upper18 P) (by norm_num : (0 : ℝ) ≤ (23/500000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper19 P) (by norm_num : (0 : ℝ) ≤ (63/1000000000)))
      (mul_le_mul_of_nonneg_left (upper20 P) (by norm_num : (0 : ℝ) ≤ (19/500000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper21 P) (by norm_num : (0 : ℝ) ≤ (63/1000000000)))
      (mul_le_mul_of_nonneg_left (upper22 P) (by norm_num : (0 : ℝ) ≤ (71/2000000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper23 P) (by norm_num : (0 : ℝ) ≤ (1/12500000)))
      (mul_le_mul_of_nonneg_left (upper26 P key) (by norm_num : (0 : ℝ) ≤ (13891983/250000000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower27 P) (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (mul_le_mul_of_nonneg_left (lower28 P key) (by norm_num : (0 : ℝ) ≤ (2137/156250000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower32 P key) (by norm_num : (0 : ℝ) ≤ (48761/2500000000000)))
      (mul_le_mul_of_nonneg_left (lower34 P key) (by norm_num : (0 : ℝ) ≤ (56261/2500000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower36 P key) (by norm_num : (0 : ℝ) ≤ (48761/2500000000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (lower38 P key) (by norm_num : (0 : ℝ) ≤ (56261/2500000000000)))
      (mul_le_mul_of_nonneg_left (lower40 P key) (by norm_num : (0 : ℝ) ≤ (3649/312500000000))))))))))
  have th := t13 P
  linarith only [prices,th]

include key mark in
private theorem cap28 : (2153/2500)≤theta P marks 14 := by
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q0 P key mark) (by norm_num : (0 : ℝ) ≤ (1873789/5000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (q23 P) (by norm_num : (0 : ℝ) ≤ (2700957/10000000)))
      (mul_le_mul_of_nonneg_left (q39 P) (by norm_num : (0 : ℝ) ≤ (2700957/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q85 P) (by norm_num : (0 : ℝ) ≤ (2673067/5000000)))
      (mul_le_mul_of_nonneg_left (q227 P) (by norm_num : (0 : ℝ) ≤ (2673067/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q398 P key) (by norm_num : (0 : ℝ) ≤ (679737/10000000)))
      (mul_le_mul_of_nonneg_left (q401 P key) (by norm_num : (0 : ℝ) ≤ (20273/1000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q402 P key) (by norm_num : (0 : ℝ) ≤ (238503/5000000)))
      (mul_le_mul_of_nonneg_left (q415 P key) (by norm_num : (0 : ℝ) ≤ (679737/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q423 P key) (by norm_num : (0 : ℝ) ≤ (679737/10000000)))
      (mul_le_mul_of_nonneg_left (q429 P key) (by norm_num : (0 : ℝ) ≤ (231617/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q430 P key) (by norm_num : (0 : ℝ) ≤ (216503/10000000)))
      (mul_le_mul_of_nonneg_left (q436 P key) (by norm_num : (0 : ℝ) ≤ (679737/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q442 P key) (by norm_num : (0 : ℝ) ≤ (679737/10000000)))
      (mul_le_mul_of_nonneg_left (q449 P key) (by norm_num : (0 : ℝ) ≤ (679737/10000000)))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q574 P) (by norm_num : (0 : ℝ) ≤ (1953699/10000000)))
      (mul_le_mul_of_nonneg_left (q575 P) (by norm_num : (0 : ℝ) ≤ (81599/2000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q582 P) (by norm_num : (0 : ℝ) ≤ (126211/2500000)))
      (mul_le_mul_of_nonneg_left (q636 P) (by norm_num : (0 : ℝ) ≤ (1547829/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q637 P) (by norm_num : (0 : ℝ) ≤ (1907079/5000000)))
      (mul_le_mul_of_nonneg_left (q645 P) (by norm_num : (0 : ℝ) ≤ (1422113/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q693 P) (by norm_num : (0 : ℝ) ≤ (1076273/10000000)))
      (mul_le_mul_of_nonneg_left (q701 P) (by norm_num : (0 : ℝ) ≤ (855851/2000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q757 P) (by norm_num : (0 : ℝ) ≤ (143503/2000000)))
      (mul_le_mul_of_nonneg_left (q765 P) (by norm_num : (0 : ℝ) ≤ (762769/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q766 P) (by norm_num : (0 : ℝ) ≤ (1683903/10000000)))
      (mul_le_mul_of_nonneg_left (q830 P) (by norm_num : (0 : ℝ) ≤ (499677/2000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q853 P) (by norm_num : (0 : ℝ) ≤ (35773/62500)))
      (mul_le_mul_of_nonneg_left (q1035 P key mark) (by norm_num : (0 : ℝ) ≤ (166991/1000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q1157 P key mark) (by norm_num : (0 : ℝ) ≤ (3564089/10000000)))
      (mul_le_mul_of_nonneg_left (q1203 P key mark) (by norm_num : (0 : ℝ) ≤ (853143/5000000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q1268 P) (by norm_num : (0 : ℝ) ≤ (5534907/5000000)))
      (mul_le_mul_of_nonneg_left (upper0 P) (by norm_num : (0 : ℝ) ≤ (27/350000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper1 P) (by norm_num : (0 : ℝ) ≤ (1/17500000)))
      (mul_le_mul_of_nonneg_left (upper2 P) (by norm_num : (0 : ℝ) ≤ (1/17500000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper3 P) (by norm_num : (0 : ℝ) ≤ (27/350000000)))
      (mul_le_mul_of_nonneg_left (lower4 P) (by norm_num : (0 : ℝ) ≤ (1/28000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower5 P) (by norm_num : (0 : ℝ) ≤ (3/35000000)))
      (mul_le_mul_of_nonneg_left (lower6 P) (by norm_num : (0 : ℝ) ≤ (1/35000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower7 P) (by norm_num : (0 : ℝ) ≤ (1/35000000)))
      (mul_le_mul_of_nonneg_left (upper8 P) (by norm_num : (0 : ℝ) ≤ (1/35000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper9 P) (by norm_num : (0 : ℝ) ≤ (1/35000000)))
      (mul_le_mul_of_nonneg_left (upper10 P) (by norm_num : (0 : ℝ) ≤ (3/35000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper11 P) (by norm_num : (0 : ℝ) ≤ (3/35000000)))
      (mul_le_mul_of_nonneg_left (upper12 P) (by norm_num : (0 : ℝ) ≤ (3/70000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper13 P) (by norm_num : (0 : ℝ) ≤ (3/70000000)))
      (mul_le_mul_of_nonneg_left (upper15 P) (by norm_num : (0 : ℝ) ≤ (1/20000000)))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper16 P) (by norm_num : (0 : ℝ) ≤ (3/80000000)))
      (mul_le_mul_of_nonneg_left (upper17 P) (by norm_num : (0 : ℝ) ≤ (3/80000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower18 P) (by norm_num : (0 : ℝ) ≤ (7/500000000)))
      (mul_le_mul_of_nonneg_left (lower19 P) (by norm_num : (0 : ℝ) ≤ (1/40000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper20 P) (by norm_num : (0 : ℝ) ≤ (1/40000000)))
      (mul_le_mul_of_nonneg_left (upper21 P) (by norm_num : (0 : ℝ) ≤ (3/40000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper22 P) (by norm_num : (0 : ℝ) ≤ (1/20000000)))
      (mul_le_mul_of_nonneg_left (upper23 P) (by norm_num : (0 : ℝ) ≤ (1/100000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower26 P key) (by norm_num : (0 : ℝ) ≤ (60031851/1000000000000000)))
      (mul_le_mul_of_nonneg_left (upper28 P key) (by norm_num : (0 : ℝ) ≤ (65961/2500000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower29 P) (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (mul_le_mul_of_nonneg_left (lower32 P key) (by norm_num : (0 : ℝ) ≤ (67557/5000000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower34 P key) (by norm_num : (0 : ℝ) ≤ (56073/2500000000000)))
      (mul_le_mul_of_nonneg_left (lower36 P key) (by norm_num : (0 : ℝ) ≤ (3289/156250000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower38 P key) (by norm_num : (0 : ℝ) ≤ (127557/5000000000000)))
      (mul_le_mul_of_nonneg_left (lower40 P key) (by norm_num : (0 : ℝ) ≤ (6057/312500000000)))))))))
  have th := t14 P
  linarith only [prices,th]

include key mark in
private theorem cap29 : theta P marks 14≤(92253/100000) := by
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q0 P key mark) (by norm_num : (0 : ℝ) ≤ (1723509/5000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (q25 P) (by norm_num : (0 : ℝ) ≤ (780571/10000000)))
      (mul_le_mul_of_nonneg_left (q39 P) (by norm_num : (0 : ℝ) ≤ (780571/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q85 P) (by norm_num : (0 : ℝ) ≤ (22453/400000)))
      (mul_le_mul_of_nonneg_left (q233 P) (by norm_num : (0 : ℝ) ≤ (138567/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q235 P) (by norm_num : (0 : ℝ) ≤ (422757/10000000)))
      (mul_le_mul_of_nonneg_left (q395 P key) (by norm_num : (0 : ℝ) ≤ (21809/1250000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q396 P key) (by norm_num : (0 : ℝ) ≤ (302613/5000000)))
      (mul_le_mul_of_nonneg_left (q400 P key) (by norm_num : (0 : ℝ) ≤ (389849/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q415 P key) (by norm_num : (0 : ℝ) ≤ (389849/5000000)))
      (mul_le_mul_of_nonneg_left (q423 P key) (by norm_num : (0 : ℝ) ≤ (389849/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q430 P key) (by norm_num : (0 : ℝ) ≤ (389849/5000000)))
      (mul_le_mul_of_nonneg_left (q437 P key) (by norm_num : (0 : ℝ) ≤ (389849/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q444 P key) (by norm_num : (0 : ℝ) ≤ (389849/5000000)))
      (mul_le_mul_of_nonneg_left (q449 P key) (by norm_num : (0 : ℝ) ≤ (389849/5000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q581 P) (by norm_num : (0 : ℝ) ≤ (3572137/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (q582 P) (by norm_num : (0 : ℝ) ≤ (666001/5000000)))
      (mul_le_mul_of_nonneg_left (q637 P) (by norm_num : (0 : ℝ) ≤ (1378807/2000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q684 P) (by norm_num : (0 : ℝ) ≤ (2857143/10000000)))
      (mul_le_mul_of_nonneg_left (q693 P) (by norm_num : (0 : ℝ) ≤ (683183/1250000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q740 P) (by norm_num : (0 : ℝ) ≤ (2857143/5000000)))
      (mul_le_mul_of_nonneg_left (q749 P) (by norm_num : (0 : ℝ) ≤ (1009223/2500000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q796 P) (by norm_num : (0 : ℝ) ≤ (8571429/10000000)))
      (mul_le_mul_of_nonneg_left (q805 P) (by norm_num : (0 : ℝ) ≤ (2608321/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q879 P) (by norm_num : (0 : ℝ) ≤ (511749/2500000)))
      (mul_le_mul_of_nonneg_left (q1124 P key mark) (by norm_num : (0 : ℝ) ≤ (291413/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q1167 P key mark) (by norm_num : (0 : ℝ) ≤ (519523/10000000)))
      (mul_le_mul_of_nonneg_left (q1207 P key mark) (by norm_num : (0 : ℝ) ≤ (1987049/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q1208 P key mark) (by norm_num : (0 : ℝ) ≤ (69051/2500000)))
      (mul_le_mul_of_nonneg_left (q1251 P key mark) (by norm_num : (0 : ℝ) ≤ (182133/10000000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q1268 P) (by norm_num : (0 : ℝ) ≤ (2608321/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (lower0 P) (by norm_num : (0 : ℝ) ≤ (31/1400000000)))
      (mul_le_mul_of_nonneg_left (lower1 P) (by norm_num : (0 : ℝ) ≤ (1/17500000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower2 P) (by norm_num : (0 : ℝ) ≤ (1/17500000)))
      (mul_le_mul_of_nonneg_left (lower3 P) (by norm_num : (0 : ℝ) ≤ (9/280000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper4 P) (by norm_num : (0 : ℝ) ≤ (1/175000000)))
      (mul_le_mul_of_nonneg_left (lower5 P) (by norm_num : (0 : ℝ) ≤ (1/70000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper6 P) (by norm_num : (0 : ℝ) ≤ (1/35000000)))
      (mul_le_mul_of_nonneg_left (upper7 P) (by norm_num : (0 : ℝ) ≤ (1/35000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower8 P) (by norm_num : (0 : ℝ) ≤ (1/35000000)))
      (mul_le_mul_of_nonneg_left (lower9 P) (by norm_num : (0 : ℝ) ≤ (1/35000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper10 P) (by norm_num : (0 : ℝ) ≤ (1/70000000)))
      (mul_le_mul_of_nonneg_left (upper11 P) (by norm_num : (0 : ℝ) ≤ (1/70000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower12 P) (by norm_num : (0 : ℝ) ≤ (3/70000000)))
      (mul_le_mul_of_nonneg_left (lower13 P) (by norm_num : (0 : ℝ) ≤ (3/70000000)))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper14 P) (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (mul_le_mul_of_nonneg_left (upper15 P) (by norm_num : (0 : ℝ) ≤ (1/100000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower17 P) (by norm_num : (0 : ℝ) ≤ (3/400000000)))
      (mul_le_mul_of_nonneg_left (upper18 P) (by norm_num : (0 : ℝ) ≤ (1/40000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper19 P) (by norm_num : (0 : ℝ) ≤ (1/20000000)))
      (mul_le_mul_of_nonneg_left (upper20 P) (by norm_num : (0 : ℝ) ≤ (1/40000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper21 P) (by norm_num : (0 : ℝ) ≤ (1/20000000)))
      (mul_le_mul_of_nonneg_left (upper22 P) (by norm_num : (0 : ℝ) ≤ (1/40000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper23 P) (by norm_num : (0 : ℝ) ≤ (3/40000000)))
      (mul_le_mul_of_nonneg_left (lower26 P key) (by norm_num : (0 : ℝ) ≤ (44561127/5000000000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower28 P key) (by norm_num : (0 : ℝ) ≤ (233/19531250000)))
      (mul_le_mul_of_nonneg_left (lower32 P key) (by norm_num : (0 : ℝ) ≤ (32989/2500000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower34 P key) (by norm_num : (0 : ℝ) ≤ (20521/1250000000000)))
      (mul_le_mul_of_nonneg_left (lower36 P key) (by norm_num : (0 : ℝ) ≤ (16771/1250000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower38 P key) (by norm_num : (0 : ℝ) ≤ (20521/1250000000000)))
      (mul_le_mul_of_nonneg_left (lower40 P key) (by norm_num : (0 : ℝ) ≤ (16771/1250000000000)))))))))
  have th := t14 P
  linarith only [prices,th]

include key mark in
private theorem cap30 : (46589/50000)≤theta P marks 15 := by
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q0 P key mark) (by norm_num : (0 : ℝ) ≤ (1823913/5000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (q23 P) (by norm_num : (0 : ℝ) ≤ (1230973/5000000)))
      (mul_le_mul_of_nonneg_left (q39 P) (by norm_num : (0 : ℝ) ≤ (1230973/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q83 P) (by norm_num : (0 : ℝ) ≤ (7142857/10000000)))
      (mul_le_mul_of_nonneg_left (q101 P) (by norm_num : (0 : ℝ) ≤ (1428571/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q117 P) (by norm_num : (0 : ℝ) ≤ (1428571/10000000)))
      (mul_le_mul_of_nonneg_left (q245 P) (by norm_num : (0 : ℝ) ≤ (2857143/10000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q315 P key mark) (by norm_num : (0 : ℝ) ≤ (240249/10000000)))
      (mul_le_mul_of_nonneg_left (q398 P key) (by norm_num : (0 : ℝ) ≤ (689403/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q400 P key) (by norm_num : (0 : ℝ) ≤ (689403/10000000)))
      (mul_le_mul_of_nonneg_left (q414 P key) (by norm_num : (0 : ℝ) ≤ (689403/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q423 P key) (by norm_num : (0 : ℝ) ≤ (689403/10000000)))
      (mul_le_mul_of_nonneg_left (q430 P key) (by norm_num : (0 : ℝ) ≤ (689403/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q436 P key) (by norm_num : (0 : ℝ) ≤ (689403/10000000)))
      (mul_le_mul_of_nonneg_left (q443 P key) (by norm_num : (0 : ℝ) ≤ (689403/10000000)))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q449 P key) (by norm_num : (0 : ℝ) ≤ (689403/10000000)))
      (mul_le_mul_of_nonneg_left (q575 P) (by norm_num : (0 : ℝ) ≤ (904969/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q637 P) (by norm_num : (0 : ℝ) ≤ (1523913/2500000)))
      (mul_le_mul_of_nonneg_left (q693 P) (by norm_num : (0 : ℝ) ≤ (923913/2500000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q701 P) (by norm_num : (0 : ℝ) ≤ (6/25)))
      (mul_le_mul_of_nonneg_left (q757 P) (by norm_num : (0 : ℝ) ≤ (1992827/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q758 P) (by norm_num : (0 : ℝ) ≤ (18273/2000000)))
      (mul_le_mul_of_nonneg_left (q766 P) (by norm_num : (0 : ℝ) ≤ (295031/5000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q822 P) (by norm_num : (0 : ℝ) ≤ (604969/2500000)))
      (mul_le_mul_of_nonneg_left (q829 P) (by norm_num : (0 : ℝ) ≤ (16569/400000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q830 P) (by norm_num : (0 : ℝ) ≤ (50551/1250000)))
      (mul_le_mul_of_nonneg_left (q855 P) (by norm_num : (0 : ℝ) ≤ (270559/2000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q863 P) (by norm_num : (0 : ℝ) ≤ (457143/10000000)))
      (mul_le_mul_of_nonneg_left (q1035 P key mark) (by norm_num : (0 : ℝ) ≤ (2379067/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q1157 P key mark) (by norm_num : (0 : ℝ) ≤ (4601739/10000000)))
      (mul_le_mul_of_nonneg_left (q1203 P key mark) (by norm_num : (0 : ℝ) ≤ (29669/2500000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q1209 P key mark) (by norm_num : (0 : ℝ) ≤ (579689/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (q1268 P) (by norm_num : (0 : ℝ) ≤ (5904969/5000000)))
      (mul_le_mul_of_nonneg_left (upper0 P) (by norm_num : (0 : ℝ) ≤ (17/175000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper1 P) (by norm_num : (0 : ℝ) ≤ (1/17500000)))
      (mul_le_mul_of_nonneg_left (upper2 P) (by norm_num : (0 : ℝ) ≤ (1/17500000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper3 P) (by norm_num : (0 : ℝ) ≤ (17/175000000)))
      (mul_le_mul_of_nonneg_left (lower4 P) (by norm_num : (0 : ℝ) ≤ (1/28000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper5 P) (by norm_num : (0 : ℝ) ≤ (1/70000000)))
      (mul_le_mul_of_nonneg_left (upper6 P) (by norm_num : (0 : ℝ) ≤ (1/14000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper7 P) (by norm_num : (0 : ℝ) ≤ (1/14000000)))
      (mul_le_mul_of_nonneg_left (upper8 P) (by norm_num : (0 : ℝ) ≤ (1/35000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper9 P) (by norm_num : (0 : ℝ) ≤ (1/35000000)))
      (mul_le_mul_of_nonneg_left (lower10 P) (by norm_num : (0 : ℝ) ≤ (1/70000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower11 P) (by norm_num : (0 : ℝ) ≤ (1/70000000)))
      (mul_le_mul_of_nonneg_left (upper12 P) (by norm_num : (0 : ℝ) ≤ (3/70000000)))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper13 P) (by norm_num : (0 : ℝ) ≤ (3/70000000)))
      (mul_le_mul_of_nonneg_left (lower15 P) (by norm_num : (0 : ℝ) ≤ (1/20000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper16 P) (by norm_num : (0 : ℝ) ≤ (3/40000000)))
      (mul_le_mul_of_nonneg_left (upper17 P) (by norm_num : (0 : ℝ) ≤ (3/40000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower18 P) (by norm_num : (0 : ℝ) ≤ (9/200000000)))
      (mul_le_mul_of_nonneg_left (upper19 P) (by norm_num : (0 : ℝ) ≤ (9/500000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower21 P) (by norm_num : (0 : ℝ) ≤ (1/40000000)))
      (mul_le_mul_of_nonneg_left (upper22 P) (by norm_num : (0 : ℝ) ≤ (1/20000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower23 P) (by norm_num : (0 : ℝ) ≤ (53/1000000000)))
      (mul_le_mul_of_nonneg_left (lower26 P key) (by norm_num : (0 : ℝ) ≤ (304193573/5000000000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower28 P key) (by norm_num : (0 : ℝ) ≤ (1027/78125000000)))
      (mul_le_mul_of_nonneg_left (lower32 P key) (by norm_num : (0 : ℝ) ≤ (1027/78125000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower34 P key) (by norm_num : (0 : ℝ) ≤ (50487/2500000000000)))
      (mul_le_mul_of_nonneg_left (lower36 P key) (by norm_num : (0 : ℝ) ≤ (50487/2500000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower38 P key) (by norm_num : (0 : ℝ) ≤ (71983/5000000000000)))
      (mul_le_mul_of_nonneg_left (lower40 P key) (by norm_num : (0 : ℝ) ≤ (91983/5000000000000)))))))))
  have th := t15 P
  linarith only [prices,th]

include key mark in
private theorem cap31 : theta P marks 15≤(98909/100000) := by
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q0 P key mark) (by norm_num : (0 : ℝ) ≤ (1523913/5000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (q25 P) (by norm_num : (0 : ℝ) ≤ (305451/5000000)))
      (mul_le_mul_of_nonneg_left (q41 P) (by norm_num : (0 : ℝ) ≤ (305451/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q133 P) (by norm_num : (0 : ℝ) ≤ (241891/1000000)))
      (mul_le_mul_of_nonneg_left (q149 P) (by norm_num : (0 : ℝ) ≤ (241891/1000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q165 P) (by norm_num : (0 : ℝ) ≤ (241891/1000000)))
      (mul_le_mul_of_nonneg_left (q181 P) (by norm_num : (0 : ℝ) ≤ (241891/1000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q197 P) (by norm_num : (0 : ℝ) ≤ (241891/1000000)))
      (mul_le_mul_of_nonneg_left (q213 P) (by norm_num : (0 : ℝ) ≤ (241891/1000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q229 P) (by norm_num : (0 : ℝ) ≤ (7004231/10000000)))
      (mul_le_mul_of_nonneg_left (q231 P) (by norm_num : (0 : ℝ) ≤ (2995769/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q396 P key) (by norm_num : (0 : ℝ) ≤ (229801/5000000)))
      (mul_le_mul_of_nonneg_left (q400 P key) (by norm_num : (0 : ℝ) ≤ (229801/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q416 P key) (by norm_num : (0 : ℝ) ≤ (229801/5000000)))
      (mul_le_mul_of_nonneg_left (q423 P key) (by norm_num : (0 : ℝ) ≤ (229801/5000000)))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q430 P key) (by norm_num : (0 : ℝ) ≤ (229801/5000000)))
      (mul_le_mul_of_nonneg_left (q437 P key) (by norm_num : (0 : ℝ) ≤ (229801/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q444 P key) (by norm_num : (0 : ℝ) ≤ (229801/5000000)))
      (mul_le_mul_of_nonneg_left (q449 P key) (by norm_num : (0 : ℝ) ≤ (229801/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q589 P) (by norm_num : (0 : ℝ) ≤ (507971/1250000)))
      (mul_le_mul_of_nonneg_left (q636 P) (by norm_num : (0 : ℝ) ≤ (2857143/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q637 P) (by norm_num : (0 : ℝ) ≤ (1428571/10000000)))
      (mul_le_mul_of_nonneg_left (q645 P) (by norm_num : (0 : ℝ) ≤ (9653/80000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q684 P) (by norm_num : (0 : ℝ) ≤ (438233/5000000)))
      (mul_le_mul_of_nonneg_left (q693 P) (by norm_num : (0 : ℝ) ≤ (725107/2000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q740 P) (by norm_num : (0 : ℝ) ≤ (3733609/10000000)))
      (mul_le_mul_of_nonneg_left (q749 P) (by norm_num : (0 : ℝ) ≤ (549241/2500000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q796 P) (by norm_num : (0 : ℝ) ≤ (205961/312500)))
      (mul_le_mul_of_nonneg_left (q805 P) (by norm_num : (0 : ℝ) ≤ (96049/1250000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q863 P) (by norm_num : (0 : ℝ) ≤ (9653/80000)))
      (mul_le_mul_of_nonneg_left (q1207 P key mark) (by norm_num : (0 : ℝ) ≤ (1074961/10000000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q1208 P key mark) (by norm_num : (0 : ℝ) ≤ (83863/2000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (q1213 P key mark) (by norm_num : (0 : ℝ) ≤ (265009/5000000)))
      (mul_le_mul_of_nonneg_left (q1268 P) (by norm_num : (0 : ℝ) ≤ (9653/80000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper0 P) (by norm_num : (0 : ℝ) ≤ (1/56000000)))
      (mul_le_mul_of_nonneg_left (upper1 P) (by norm_num : (0 : ℝ) ≤ (3/70000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper2 P) (by norm_num : (0 : ℝ) ≤ (3/70000000)))
      (mul_le_mul_of_nonneg_left (upper3 P) (by norm_num : (0 : ℝ) ≤ (1/56000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower4 P) (by norm_num : (0 : ℝ) ≤ (1/70000000)))
      (mul_le_mul_of_nonneg_left (lower5 P) (by norm_num : (0 : ℝ) ≤ (1/70000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper6 P) (by norm_num : (0 : ℝ) ≤ (1/35000000)))
      (mul_le_mul_of_nonneg_left (upper7 P) (by norm_num : (0 : ℝ) ≤ (1/35000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower8 P) (by norm_num : (0 : ℝ) ≤ (1/35000000)))
      (mul_le_mul_of_nonneg_left (lower9 P) (by norm_num : (0 : ℝ) ≤ (1/35000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower10 P) (by norm_num : (0 : ℝ) ≤ (3/35000000)))
      (mul_le_mul_of_nonneg_left (lower11 P) (by norm_num : (0 : ℝ) ≤ (3/35000000)))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower12 P) (by norm_num : (0 : ℝ) ≤ (3/70000000)))
      (mul_le_mul_of_nonneg_left (lower13 P) (by norm_num : (0 : ℝ) ≤ (3/70000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper16 P) (by norm_num : (0 : ℝ) ≤ (3/100000000)))
      (mul_le_mul_of_nonneg_left (upper17 P) (by norm_num : (0 : ℝ) ≤ (3/100000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper19 P) (by norm_num : (0 : ℝ) ≤ (1/40000000)))
      (mul_le_mul_of_nonneg_left (lower20 P) (by norm_num : (0 : ℝ) ≤ (1/50000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower21 P) (by norm_num : (0 : ℝ) ≤ (9/200000000)))
      (mul_le_mul_of_nonneg_left (lower22 P) (by norm_num : (0 : ℝ) ≤ (1/50000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper23 P) (by norm_num : (0 : ℝ) ≤ (13/2000000000)))
      (mul_le_mul_of_nonneg_left (lower26 P key) (by norm_num : (0 : ℝ) ≤ (22342297/1000000000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower28 P key) (by norm_num : (0 : ℝ) ≤ (4197/312500000000)))
      (mul_le_mul_of_nonneg_left (lower32 P key) (by norm_num : (0 : ℝ) ≤ (16829/1250000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower34 P key) (by norm_num : (0 : ℝ) ≤ (20579/1250000000000)))
      (mul_le_mul_of_nonneg_left (lower36 P key) (by norm_num : (0 : ℝ) ≤ (16829/1250000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower38 P key) (by norm_num : (0 : ℝ) ≤ (13079/1250000000000)))
      (mul_le_mul_of_nonneg_left (lower40 P key) (by norm_num : (0 : ℝ) ≤ (16829/1250000000000)))))))))
  have th := t15 P
  linarith only [prices,th]

include key mark in
theorem bounds :
    (-59/3125)≤theta P marks 0 ∧ theta P marks 0≤(173/3125) ∧
    (-201/100000)≤theta P marks 1 ∧ theta P marks 1≤(2407/20000) ∧
    (5663/100000)≤theta P marks 2 ∧ theta P marks 2≤(19337/100000) ∧
    (2593/20000)≤theta P marks 3 ∧ theta P marks 3≤(25201/100000) ∧
    (2433/12500)≤theta P marks 4 ∧ theta P marks 4≤(3361/12500) ∧
    (26091/100000)≤theta P marks 5 ∧ theta P marks 5≤(15911/50000) ∧
    (32747/100000)≤theta P marks 6 ∧ theta P marks 6≤(243/625) ∧
    (9887/25000)≤theta P marks 7 ∧ theta P marks 7≤(11357/25000) ∧
    (46117/100000)≤theta P marks 8 ∧ theta P marks 8≤(2089/4000) ∧
    (52899/100000)≤theta P marks 9 ∧ theta P marks 9≤(58761/100000) ∧
    (59411/100000)≤theta P marks 10 ∧ theta P marks 10≤(65589/100000) ∧
    (66239/100000)≤theta P marks 11 ∧ theta P marks 11≤(72101/100000) ∧
    (2911/4000)≤theta P marks 12 ∧ theta P marks 12≤(78883/100000) ∧
    (19893/25000)≤theta P marks 13 ∧ theta P marks 13≤(21363/25000) ∧
    (2153/2500)≤theta P marks 14 ∧ theta P marks 14≤(92253/100000) ∧
    (46589/50000)≤theta P marks 15 ∧ theta P marks 15≤(98909/100000) :=
  ⟨cap0 P key mark, cap1 P key mark, cap2 P key mark, cap3 P key mark, cap4 P key mark, cap5 P key mark, cap6 P key mark, cap7 P key mark, cap8 P key mark, cap9 P key mark, cap10 P key mark, cap11 P key mark, cap12 P key mark, cap13 P key mark, cap14 P key mark, cap15 P key mark, cap16 P key mark, cap17 P key mark, cap18 P key mark, cap19 P key mark, cap20 P key mark, cap21 P key mark, cap22 P key mark, cap23 P key mark, cap24 P key mark, cap25 P key mark, cap26 P key mark, cap27 P key mark, cap28 P key mark, cap29 P key mark, cap30 P key mark, cap31 P key mark⟩

def window : Fin 16 → ℚ × ℚ := (fun k => match k.val with
  | 0 => ((-59/3125),(173/3125))
  | 1 => ((-201/100000),(2407/20000))
  | 2 => ((5663/100000),(19337/100000))
  | 3 => ((2593/20000),(25201/100000))
  | 4 => ((2433/12500),(3361/12500))
  | 5 => ((26091/100000),(15911/50000))
  | 6 => ((32747/100000),(243/625))
  | 7 => ((9887/25000),(11357/25000))
  | 8 => ((46117/100000),(2089/4000))
  | 9 => ((52899/100000),(58761/100000))
  | 10 => ((59411/100000),(65589/100000))
  | 11 => ((66239/100000),(72101/100000))
  | 12 => ((2911/4000),(78883/100000))
  | 13 => ((19893/25000),(21363/25000))
  | 14 => ((2153/2500),(92253/100000))
  | _ => ((46589/50000),(98909/100000)))

include key mark in
theorem physical (h : Fin 16) :
    theta P marks h.val∈Set.Icc ((window h).1:ℝ) ((window h).2:ℝ) := by
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31⟩ := bounds P key mark
  fin_cases h
  · change theta P marks 0∈Set.Icc (((-59/3125) : ℚ) : ℝ) (((173/3125) : ℚ) : ℝ)
    push_cast
    exact ⟨a0,a1⟩
  · change theta P marks 1∈Set.Icc (((-201/100000) : ℚ) : ℝ) (((2407/20000) : ℚ) : ℝ)
    push_cast
    exact ⟨a2,a3⟩
  · change theta P marks 2∈Set.Icc (((5663/100000) : ℚ) : ℝ) (((19337/100000) : ℚ) : ℝ)
    push_cast
    exact ⟨a4,a5⟩
  · change theta P marks 3∈Set.Icc (((2593/20000) : ℚ) : ℝ) (((25201/100000) : ℚ) : ℝ)
    push_cast
    exact ⟨a6,a7⟩
  · change theta P marks 4∈Set.Icc (((2433/12500) : ℚ) : ℝ) (((3361/12500) : ℚ) : ℝ)
    push_cast
    exact ⟨a8,a9⟩
  · change theta P marks 5∈Set.Icc (((26091/100000) : ℚ) : ℝ) (((15911/50000) : ℚ) : ℝ)
    push_cast
    exact ⟨a10,a11⟩
  · change theta P marks 6∈Set.Icc (((32747/100000) : ℚ) : ℝ) (((243/625) : ℚ) : ℝ)
    push_cast
    exact ⟨a12,a13⟩
  · change theta P marks 7∈Set.Icc (((9887/25000) : ℚ) : ℝ) (((11357/25000) : ℚ) : ℝ)
    push_cast
    exact ⟨a14,a15⟩
  · change theta P marks 8∈Set.Icc (((46117/100000) : ℚ) : ℝ) (((2089/4000) : ℚ) : ℝ)
    push_cast
    exact ⟨a16,a17⟩
  · change theta P marks 9∈Set.Icc (((52899/100000) : ℚ) : ℝ) (((58761/100000) : ℚ) : ℝ)
    push_cast
    exact ⟨a18,a19⟩
  · change theta P marks 10∈Set.Icc (((59411/100000) : ℚ) : ℝ) (((65589/100000) : ℚ) : ℝ)
    push_cast
    exact ⟨a20,a21⟩
  · change theta P marks 11∈Set.Icc (((66239/100000) : ℚ) : ℝ) (((72101/100000) : ℚ) : ℝ)
    push_cast
    exact ⟨a22,a23⟩
  · change theta P marks 12∈Set.Icc (((2911/4000) : ℚ) : ℝ) (((78883/100000) : ℚ) : ℝ)
    push_cast
    exact ⟨a24,a25⟩
  · change theta P marks 13∈Set.Icc (((19893/25000) : ℚ) : ℝ) (((21363/25000) : ℚ) : ℝ)
    push_cast
    exact ⟨a26,a27⟩
  · change theta P marks 14∈Set.Icc (((2153/2500) : ℚ) : ℝ) (((92253/100000) : ℚ) : ℝ)
    push_cast
    exact ⟨a28,a29⟩
  · change theta P marks 15∈Set.Icc (((46589/50000) : ℚ) : ℝ) (((98909/100000) : ℚ) : ℝ)
    push_cast
    exact ⟨a30,a31⟩

end DiskCovering.N25.Lower.B16.Plane.Entrance.Block001
