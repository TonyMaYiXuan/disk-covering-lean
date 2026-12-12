module

public import DiskCovering.N25.Lower.B16.Plane.Faces
public import DiskCovering.N25.Lower.B16.Plane.Chord.Block000

@[expose] public section

namespace DiskCovering.N25.Lower.B16.Plane.Entrance.Block000

theorem actual_check : ((fun l : List (ℚ × ℚ) => l.all (fun b => decide (b.1<b.2 ∧ b.2-b.1<1/4)))) ([((-3387/100000),(3387/100000)), ((-931/100000),(3871/50000)), ((6261/100000),(14271/100000)), ((341/2500),(4083/20000)), ((10083/50000),(13543/50000)), ((5407/20000),(267/800)), ((33451/100000),(40193/100000)), ((40223/100000),(9319/20000)), ((4669/10000),(5331/10000)), ((10681/20000),(59777/100000)), ((59807/100000),(66549/100000)), ((533/800),(14593/20000)), ((36457/50000),(39917/50000)), ((15917/20000),(2159/2500)), ((85729/100000),(93739/100000)), ((46129/50000),(100931/100000))]) = true := by
  decide +kernel

open DiskCovering.N25.Lower.Classification Classification.B16CandidateSource
open scoped BigOperators

variable {ρ : ℝ} {C : Prepared25 ρ} {hB : C.boundary.count=16}
    (P : CatalogPlacement C hB) (key : P.row=17) (mark : P.repeats={0})

include key mark in
private theorem profile : P.Profile [0, 6] (some 0) := by
  refine ⟨?_,mark⟩
  intro i hi
  change DiskCovering.N25.Lower.B16.Roles.ear P.row i
  rw [key]
  fin_cases i <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hi <;> first | contradiction | (dsimp only [DiskCovering.N25.Lower.B16.Roles.ear, DiskCovering.N25.Lower.B16.Roles.faces]; decide +kernel)

include key mark in
private theorem ear_mem_0 : P.Ear 0 := (profile P key mark).1 0 (by decide)

include key mark in
private theorem ear_mem_6 : P.Ear 6 := (profile P key mark).1 6 (by decide)

include key mark in
private theorem sameArc_eq : P.arc 0=P.arc 7 := P.double_arc_eq 0 (profile P key mark).2

include key mark in
private theorem marked_mem : (0 : Fin 8)∈P.repeats := by rw [(profile P key mark).2]; decide

private theorem hw_sum : P.X 0 + P.Y 0 + P.X 1 + P.Y 1 + P.X 2 + P.Y 2 + P.X 3 + P.Y 3 + P.X 4 + P.Y 4 + P.X 5 + P.Y 5 + P.X 6 + P.Y 6 + P.X 7 + P.Y 7 = 1 := by
  have hw := P.xy_winding
  simp only [Fin.sum_univ_eight] at hw
  linarith only [hw]

private theorem tri_mem_0_1 : DiskCovering.N25.Lower.B16.Plane.Faces.Listed 17 false 0 1 2 := by decide +kernel
include key in
private theorem tri_0_1 : DiskCovering.Geometry.Basic.TriangleChordAngles.Constraints U (DiskCovering.N25.Lower.B16.Plane.Faces.point P 0) (DiskCovering.N25.Lower.B16.Plane.Faces.point P 1) (DiskCovering.N25.Lower.B16.Plane.Faces.point P 2) ∧ DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 1 ∈ Set.Icc (0:ℝ) 1 :=
  DiskCovering.N25.Lower.B16.Plane.Faces.triangle P (a:=0) (b:=1) (c:=2) (d:=false) (fun h => False.elim (Bool.false_ne_true h)) (by rw [key]; exact tri_mem_0_1) (by decide) (by decide) (by decide)

private theorem tri_mem_0_2 : DiskCovering.N25.Lower.B16.Plane.Faces.Listed 17 false 0 2 1 := by decide +kernel
include key in
private theorem tri_0_2 : DiskCovering.Geometry.Basic.TriangleChordAngles.Constraints U (DiskCovering.N25.Lower.B16.Plane.Faces.point P 0) (DiskCovering.N25.Lower.B16.Plane.Faces.point P 2) (DiskCovering.N25.Lower.B16.Plane.Faces.point P 1) ∧ DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2 ∈ Set.Icc (0:ℝ) 1 :=
  DiskCovering.N25.Lower.B16.Plane.Faces.triangle P (a:=0) (b:=2) (c:=1) (d:=false) (fun h => False.elim (Bool.false_ne_true h)) (by rw [key]; exact tri_mem_0_2) (by decide) (by decide) (by decide)

private theorem tri_mem_0_6 : DiskCovering.N25.Lower.B16.Plane.Faces.Listed 17 false 0 6 7 := by decide +kernel
include key in
private theorem tri_0_6 : DiskCovering.Geometry.Basic.TriangleChordAngles.Constraints U (DiskCovering.N25.Lower.B16.Plane.Faces.point P 0) (DiskCovering.N25.Lower.B16.Plane.Faces.point P 6) (DiskCovering.N25.Lower.B16.Plane.Faces.point P 7) ∧ DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 6 ∈ Set.Icc (0:ℝ) 1 :=
  DiskCovering.N25.Lower.B16.Plane.Faces.triangle P (a:=0) (b:=6) (c:=7) (d:=false) (fun h => False.elim (Bool.false_ne_true h)) (by rw [key]; exact tri_mem_0_6) (by decide) (by decide) (by decide)

private theorem tri_mem_0_7 : DiskCovering.N25.Lower.B16.Plane.Faces.Listed 17 false 0 7 6 := by decide +kernel
include key in
private theorem tri_0_7 : DiskCovering.Geometry.Basic.TriangleChordAngles.Constraints U (DiskCovering.N25.Lower.B16.Plane.Faces.point P 0) (DiskCovering.N25.Lower.B16.Plane.Faces.point P 7) (DiskCovering.N25.Lower.B16.Plane.Faces.point P 6) ∧ DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 7 ∈ Set.Icc (0:ℝ) 1 :=
  DiskCovering.N25.Lower.B16.Plane.Faces.triangle P (a:=0) (b:=7) (c:=6) (d:=false) (fun h => False.elim (Bool.false_ne_true h)) (by rw [key]; exact tri_mem_0_7) (by decide) (by decide) (by decide)

private theorem tri_mem_1_2 : DiskCovering.N25.Lower.B16.Plane.Faces.Listed 17 false 1 2 0 := by decide +kernel
include key in
private theorem tri_1_2 : DiskCovering.Geometry.Basic.TriangleChordAngles.Constraints U (DiskCovering.N25.Lower.B16.Plane.Faces.point P 1) (DiskCovering.N25.Lower.B16.Plane.Faces.point P 2) (DiskCovering.N25.Lower.B16.Plane.Faces.point P 0) ∧ DiskCovering.N25.Lower.B16.Plane.Faces.chord P 1 2 ∈ Set.Icc (0:ℝ) 1 :=
  DiskCovering.N25.Lower.B16.Plane.Faces.triangle P (a:=1) (b:=2) (c:=0) (d:=false) (fun h => False.elim (Bool.false_ne_true h)) (by rw [key]; exact tri_mem_1_2) (by decide) (by decide) (by decide)

private theorem tri_mem_2_3 : DiskCovering.N25.Lower.B16.Plane.Faces.Listed 17 false 2 3 8 := by decide +kernel
include key in
private theorem tri_2_3 : DiskCovering.Geometry.Basic.TriangleChordAngles.Constraints U (DiskCovering.N25.Lower.B16.Plane.Faces.point P 2) (DiskCovering.N25.Lower.B16.Plane.Faces.point P 3) (DiskCovering.N25.Lower.B16.Plane.Faces.point P 8) ∧ DiskCovering.N25.Lower.B16.Plane.Faces.chord P 2 3 ∈ Set.Icc (0:ℝ) 1 :=
  DiskCovering.N25.Lower.B16.Plane.Faces.triangle P (a:=2) (b:=3) (c:=8) (d:=false) (fun h => False.elim (Bool.false_ne_true h)) (by rw [key]; exact tri_mem_2_3) (by decide) (by decide) (by decide)

private theorem tri_mem_3_4 : DiskCovering.N25.Lower.B16.Plane.Faces.Listed 17 false 3 4 8 := by decide +kernel
include key in
private theorem tri_3_4 : DiskCovering.Geometry.Basic.TriangleChordAngles.Constraints U (DiskCovering.N25.Lower.B16.Plane.Faces.point P 3) (DiskCovering.N25.Lower.B16.Plane.Faces.point P 4) (DiskCovering.N25.Lower.B16.Plane.Faces.point P 8) ∧ DiskCovering.N25.Lower.B16.Plane.Faces.chord P 3 4 ∈ Set.Icc (0:ℝ) 1 :=
  DiskCovering.N25.Lower.B16.Plane.Faces.triangle P (a:=3) (b:=4) (c:=8) (d:=false) (fun h => False.elim (Bool.false_ne_true h)) (by rw [key]; exact tri_mem_3_4) (by decide) (by decide) (by decide)

private theorem tri_mem_4_5 : DiskCovering.N25.Lower.B16.Plane.Faces.Listed 17 false 4 5 8 := by decide +kernel
include key in
private theorem tri_4_5 : DiskCovering.Geometry.Basic.TriangleChordAngles.Constraints U (DiskCovering.N25.Lower.B16.Plane.Faces.point P 4) (DiskCovering.N25.Lower.B16.Plane.Faces.point P 5) (DiskCovering.N25.Lower.B16.Plane.Faces.point P 8) ∧ DiskCovering.N25.Lower.B16.Plane.Faces.chord P 4 5 ∈ Set.Icc (0:ℝ) 1 :=
  DiskCovering.N25.Lower.B16.Plane.Faces.triangle P (a:=4) (b:=5) (c:=8) (d:=false) (fun h => False.elim (Bool.false_ne_true h)) (by rw [key]; exact tri_mem_4_5) (by decide) (by decide) (by decide)

private theorem tri_mem_5_6 : DiskCovering.N25.Lower.B16.Plane.Faces.Listed 17 false 5 6 8 := by decide +kernel
include key in
private theorem tri_5_6 : DiskCovering.Geometry.Basic.TriangleChordAngles.Constraints U (DiskCovering.N25.Lower.B16.Plane.Faces.point P 5) (DiskCovering.N25.Lower.B16.Plane.Faces.point P 6) (DiskCovering.N25.Lower.B16.Plane.Faces.point P 8) ∧ DiskCovering.N25.Lower.B16.Plane.Faces.chord P 5 6 ∈ Set.Icc (0:ℝ) 1 :=
  DiskCovering.N25.Lower.B16.Plane.Faces.triangle P (a:=5) (b:=6) (c:=8) (d:=false) (fun h => False.elim (Bool.false_ne_true h)) (by rw [key]; exact tri_mem_5_6) (by decide) (by decide) (by decide)

private theorem tri_mem_6_7 : DiskCovering.N25.Lower.B16.Plane.Faces.Listed 17 false 6 7 0 := by decide +kernel
include key in
private theorem tri_6_7 : DiskCovering.Geometry.Basic.TriangleChordAngles.Constraints U (DiskCovering.N25.Lower.B16.Plane.Faces.point P 6) (DiskCovering.N25.Lower.B16.Plane.Faces.point P 7) (DiskCovering.N25.Lower.B16.Plane.Faces.point P 0) ∧ DiskCovering.N25.Lower.B16.Plane.Faces.chord P 6 7 ∈ Set.Icc (0:ℝ) 1 :=
  DiskCovering.N25.Lower.B16.Plane.Faces.triangle P (a:=6) (b:=7) (c:=0) (d:=false) (fun h => False.elim (Bool.false_ne_true h)) (by rw [key]; exact tri_mem_6_7) (by decide) (by decide) (by decide)

include key mark in
private theorem rim_bound : DiskCovering.N25.Lower.B16.Plane.Faces.angle P 0 2+DiskCovering.N25.Lower.B16.Plane.Faces.angle P 2 3+DiskCovering.N25.Lower.B16.Plane.Faces.angle P 3 4+DiskCovering.N25.Lower.B16.Plane.Faces.angle P 4 5+DiskCovering.N25.Lower.B16.Plane.Faces.angle P 5 6+DiskCovering.N25.Lower.B16.Plane.Faces.angle P 0 6 ≤ 2 := by
  have rim := (DiskCovering.N25.Lower.B16.Plane.Faces.row17 P key mark).1.rim
  simp only [Fin.sum_univ_six] at rim
  rw [show DiskCovering.N25.Lower.B16.Plane.Faces.hub17 (finRotate 6 0) = (2 : Fin 10) by decide, show DiskCovering.N25.Lower.B16.Plane.Faces.hub17 (finRotate 6 1) = (3 : Fin 10) by decide, show DiskCovering.N25.Lower.B16.Plane.Faces.hub17 (finRotate 6 2) = (4 : Fin 10) by decide, show DiskCovering.N25.Lower.B16.Plane.Faces.hub17 (finRotate 6 3) = (5 : Fin 10) by decide, show DiskCovering.N25.Lower.B16.Plane.Faces.hub17 (finRotate 6 4) = (6 : Fin 10) by decide, show DiskCovering.N25.Lower.B16.Plane.Faces.hub17 (finRotate 6 5) = (0 : Fin 10) by decide, show DiskCovering.N25.Lower.B16.Plane.Faces.hub17 0 = (0 : Fin 10) by decide, show DiskCovering.N25.Lower.B16.Plane.Faces.hub17 1 = (2 : Fin 10) by decide, show DiskCovering.N25.Lower.B16.Plane.Faces.hub17 2 = (3 : Fin 10) by decide, show DiskCovering.N25.Lower.B16.Plane.Faces.hub17 3 = (4 : Fin 10) by decide, show DiskCovering.N25.Lower.B16.Plane.Faces.hub17 4 = (5 : Fin 10) by decide, show DiskCovering.N25.Lower.B16.Plane.Faces.hub17 5 = (6 : Fin 10) by decide] at rim
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.angle_swap P 6 0] at rim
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

private theorem q57 : (1*P.Y 1 + (1/2)*P.arc 1) ≤ (96421/1000000) := by
  have h : P.Y 1+((1 : ℚ) : ℝ)/2*P.arc 1 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 1 false
  push_cast at h
  linarith only [h]

private theorem q59 : (1*P.Y 1 + (3/4)*P.arc 1) ≤ (7123/62500) := by
  have h : P.Y 1+(((3/2) : ℚ) : ℝ)/2*P.arc 1 ≤ (((7123/31250) : ℚ) : ℝ)/2 := by
    exact P.half_price 5 rfl 1 false
  push_cast at h
  linarith only [h]

private theorem q61 : (1*P.Y 1 + (11/10)*P.arc 1) ≤ (69957/500000) := by
  have h : P.Y 1+(((11/5) : ℚ) : ℝ)/2*P.arc 1 ≤ (((69957/250000) : ℚ) : ℝ)/2 := by
    exact P.half_price 6 rfl 1 false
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

private theorem q73 : (1*P.X 2 + (1/2)*P.arc 2) ≤ (96421/1000000) := by
  have h : P.X 2+((1 : ℚ) : ℝ)/2*P.arc 2 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 2 true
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

private theorem q91 : (1*P.Y 2 + (3/4)*P.arc 2) ≤ (7123/62500) := by
  have h : P.Y 2+(((3/2) : ℚ) : ℝ)/2*P.arc 2 ≤ (((7123/31250) : ℚ) : ℝ)/2 := by
    exact P.half_price 5 rfl 2 false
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

private theorem q169 : (1*P.X 5 + (1/2)*P.arc 5) ≤ (96421/1000000) := by
  have h : P.X 5+((1 : ℚ) : ℝ)/2*P.arc 5 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 5 true
  push_cast at h
  linarith only [h]

private theorem q171 : (1*P.X 5 + (3/4)*P.arc 5) ≤ (7123/62500) := by
  have h : P.X 5+(((3/2) : ℚ) : ℝ)/2*P.arc 5 ≤ (((7123/31250) : ℚ) : ℝ)/2 := by
    exact P.half_price 5 rfl 5 true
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

private theorem q185 : (1*P.Y 5 + (1/2)*P.arc 5) ≤ (96421/1000000) := by
  have h : P.Y 5+((1 : ℚ) : ℝ)/2*P.arc 5 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 5 false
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

private theorem q201 : (1*P.X 6 + (1/2)*P.arc 6) ≤ (96421/1000000) := by
  have h : P.X 6+((1 : ℚ) : ℝ)/2*P.arc 6 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 6 true
  push_cast at h
  linarith only [h]

private theorem q203 : (1*P.X 6 + (3/4)*P.arc 6) ≤ (7123/62500) := by
  have h : P.X 6+(((3/2) : ℚ) : ℝ)/2*P.arc 6 ≤ (((7123/31250) : ℚ) : ℝ)/2 := by
    exact P.half_price 5 rfl 6 true
  push_cast at h
  linarith only [h]

private theorem q205 : (1*P.X 6 + (11/10)*P.arc 6) ≤ (69957/500000) := by
  have h : P.X 6+(((11/5) : ℚ) : ℝ)/2*P.arc 6 ≤ (((69957/250000) : ℚ) : ℝ)/2 := by
    exact P.half_price 6 rfl 6 true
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

private theorem q217 : (1*P.Y 6 + (1/2)*P.arc 6) ≤ (96421/1000000) := by
  have h : P.Y 6+((1 : ℚ) : ℝ)/2*P.arc 6 ≤ (((96421/500000) : ℚ) : ℝ)/2 := by
    exact P.half_price 4 rfl 6 false
  push_cast at h
  linarith only [h]

private theorem q219 : (1*P.Y 6 + (3/4)*P.arc 6) ≤ (7123/62500) := by
  have h : P.Y 6+(((3/2) : ℚ) : ℝ)/2*P.arc 6 ≤ (((7123/31250) : ℚ) : ℝ)/2 := by
    exact P.half_price 5 rfl 6 false
  push_cast at h
  linarith only [h]

private theorem q221 : (1*P.Y 6 + (11/10)*P.arc 6) ≤ (69957/500000) := by
  have h : P.Y 6+(((11/5) : ℚ) : ℝ)/2*P.arc 6 ≤ (((69957/250000) : ℚ) : ℝ)/2 := by
    exact P.half_price 6 rfl 6 false
  push_cast at h
  linarith only [h]

private theorem q223 : (1*P.Y 6 + (8/5)*P.arc 6) ≤ (71129/400000) := by
  have h : P.Y 6+(((16/5) : ℚ) : ℝ)/2*P.arc 6 ≤ (((71129/200000) : ℚ) : ℝ)/2 := by
    exact P.half_price 7 rfl 6 false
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
private theorem q273 : (1*P.X 0 + 1*P.Y 7) ≤ (50889/500000) := by
  have domain := profile P key mark
  have marked := marked_mem P key mark
  have h : (P.Y 7+P.X 0)+((0 : ℚ) : ℝ)*P.arc 0 ≤ (((50889/500000) : ℚ) : ℝ) := by
    exact P.dual_price 24 0 marked false rfl
  rw [sameArc_eq P key mark] at h
  push_cast at h
  linarith only [h]

include key mark in
private theorem q341 : (1*P.X 0 + 1*P.Y 0 + 1*P.X 1 + 1*P.Y 1 + 1*P.X 2 + 1*P.Y 7 + (21/100)*P.arc 2 + (21/100)*P.arc 7) ≤ (371369/1000000) := by
  have ear0 := ear_mem_0 P key mark
  have h : (P.Y 7+(P.X 0+P.Y 0+(P.X 1+P.Y 1))-(-P.X 2))+(((21/50) : ℚ) : ℝ)/2*(P.arc 7+P.arc 2) ≤ (((371369/1000000) : ℚ) : ℝ) := by
    exact P.short_price 18 0 ear0 true false true rfl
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

include key mark in
private theorem q469 : (1*P.X 0 + 1*P.Y 5 + 1*P.X 6 + 1*P.Y 6 + 1*P.X 7 + 1*P.Y 7 + (21/100)*P.arc 5 + (21/100)*P.arc 7) ≤ (371369/1000000) := by
  have ear6 := ear_mem_6 P key mark
  have h : (P.Y 5+(P.X 6+P.Y 6+(P.X 7+P.Y 7))-(-P.X 0))+(((21/50) : ℚ) : ℝ)/2*(P.arc 5+P.arc 0) ≤ (((371369/1000000) : ℚ) : ℝ) := by
    exact P.short_price 18 6 ear6 true false true rfl
  rw [sameArc_eq P key mark] at h
  push_cast at h
  linarith only [h]

include key mark in
private theorem q471 : (1*P.X 0 + 1*P.Y 5 + 1*P.X 6 + 1*P.Y 6 + 1*P.X 7 + 1*P.Y 7 + (13/40)*P.arc 5 + (13/40)*P.arc 7) ≤ (74857/200000) := by
  have ear6 := ear_mem_6 P key mark
  have h : (P.Y 5+(P.X 6+P.Y 6+(P.X 7+P.Y 7))-(-P.X 0))+(((13/20) : ℚ) : ℝ)/2*(P.arc 5+P.arc 0) ≤ (((74857/200000) : ℚ) : ℝ) := by
    exact P.short_price 19 6 ear6 true false true rfl
  rw [sameArc_eq P key mark] at h
  push_cast at h
  linarith only [h]

include key mark in
private theorem q473 : (1*P.X 0 + 1*P.Y 5 + 1*P.X 6 + 1*P.Y 6 + 1*P.X 7 + 1*P.Y 7 + (1/2)*P.arc 5 + (1/2)*P.arc 7) ≤ (381229/1000000) := by
  have ear6 := ear_mem_6 P key mark
  have h : (P.Y 5+(P.X 6+P.Y 6+(P.X 7+P.Y 7))-(-P.X 0))+((1 : ℚ) : ℝ)/2*(P.arc 5+P.arc 0) ≤ (((381229/1000000) : ℚ) : ℝ) := by
    exact P.short_price 20 6 ear6 true false true rfl
  rw [sameArc_eq P key mark] at h
  push_cast at h
  linarith only [h]

include key mark in
private theorem q475 : (1*P.X 0 + 1*P.Y 5 + 1*P.X 6 + 1*P.Y 6 + 1*P.X 7 + 1*P.Y 7 + (3/4)*P.arc 5 + (3/4)*P.arc 7) ≤ (49609/125000) := by
  have ear6 := ear_mem_6 P key mark
  have h : (P.Y 5+(P.X 6+P.Y 6+(P.X 7+P.Y 7))-(-P.X 0))+(((3/2) : ℚ) : ℝ)/2*(P.arc 5+P.arc 0) ≤ (((49609/125000) : ℚ) : ℝ) := by
    exact P.short_price 21 6 ear6 true false true rfl
  rw [sameArc_eq P key mark] at h
  push_cast at h
  linarith only [h]

include key in
private theorem q554 : ((222861/500000)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2 + -1*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 0 2) ≤ (6519/100000) := by
  have tr02 := tri_0_2 P key
  have h := DiskCovering.N25.Lower.B16.Plane.Faces.sine_price P 2 tr02.2
  change (((222861/500000) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2-((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 0 2≤(((6519/100000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

include key in
private theorem q555 : ((132629/250000)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2 + -1*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 0 2) ≤ (64623/500000) := by
  have tr02 := tri_0_2 P key
  have h := DiskCovering.N25.Lower.B16.Plane.Faces.sine_price P 3 tr02.2
  change (((132629/250000) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2-((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 0 2≤(((64623/500000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

include key in
private theorem q556 : ((145959/200000)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2 + -1*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 0 2) ≤ (30039/100000) := by
  have tr02 := tri_0_2 P key
  have h := DiskCovering.N25.Lower.B16.Plane.Faces.sine_price P 4 tr02.2
  change (((145959/200000) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2-((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 0 2≤(((30039/100000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

include key in
private theorem q557 : ((125257/125000)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2 + -1*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 0 2) ≤ (553271/1000000) := by
  have tr02 := tri_0_2 P key
  have h := DiskCovering.N25.Lower.B16.Plane.Faces.sine_price P 5 tr02.2
  change (((125257/125000) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2-((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 0 2≤(((553271/1000000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

include key in
private theorem q558 : ((55393/40000)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2 + -1*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 0 2) ≤ (7387/8000) := by
  have tr02 := tri_0_2 P key
  have h := DiskCovering.N25.Lower.B16.Plane.Faces.sine_price P 6 tr02.2
  change (((55393/40000) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2-((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 0 2≤(((7387/8000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

include key in
private theorem q561 : ((222861/500000)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 6 + -1*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 0 6) ≤ (6519/100000) := by
  have tr06 := tri_0_6 P key
  have h := DiskCovering.N25.Lower.B16.Plane.Faces.sine_price P 2 tr06.2
  change (((222861/500000) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 6-((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 0 6≤(((6519/100000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

include key in
private theorem q562 : ((132629/250000)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 6 + -1*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 0 6) ≤ (64623/500000) := by
  have tr06 := tri_0_6 P key
  have h := DiskCovering.N25.Lower.B16.Plane.Faces.sine_price P 3 tr06.2
  change (((132629/250000) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 6-((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 0 6≤(((64623/500000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

include key in
private theorem q563 : ((145959/200000)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 6 + -1*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 0 6) ≤ (30039/100000) := by
  have tr06 := tri_0_6 P key
  have h := DiskCovering.N25.Lower.B16.Plane.Faces.sine_price P 4 tr06.2
  change (((145959/200000) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 6-((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 0 6≤(((30039/100000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

include key in
private theorem q564 : ((125257/125000)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 6 + -1*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 0 6) ≤ (553271/1000000) := by
  have tr06 := tri_0_6 P key
  have h := DiskCovering.N25.Lower.B16.Plane.Faces.sine_price P 5 tr06.2
  change (((125257/125000) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 6-((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 0 6≤(((553271/1000000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

include key in
private theorem q565 : ((55393/40000)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 6 + -1*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 0 6) ≤ (7387/8000) := by
  have tr06 := tri_0_6 P key
  have h := DiskCovering.N25.Lower.B16.Plane.Faces.sine_price P 6 tr06.2
  change (((55393/40000) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 6-((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 0 6≤(((7387/8000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

include key in
private theorem q581 : ((5743/15625)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 2 3 + -1*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 2 3) ≤ (1711/100000) := by
  have tr23 := tri_2_3 P key
  have h := DiskCovering.N25.Lower.B16.Plane.Faces.sine_price P 1 tr23.2
  change (((5743/15625) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 2 3-((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 2 3≤(((1711/100000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

include key in
private theorem q582 : ((222861/500000)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 2 3 + -1*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 2 3) ≤ (6519/100000) := by
  have tr23 := tri_2_3 P key
  have h := DiskCovering.N25.Lower.B16.Plane.Faces.sine_price P 2 tr23.2
  change (((222861/500000) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 2 3-((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 2 3≤(((6519/100000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

include key in
private theorem q583 : ((132629/250000)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 2 3 + -1*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 2 3) ≤ (64623/500000) := by
  have tr23 := tri_2_3 P key
  have h := DiskCovering.N25.Lower.B16.Plane.Faces.sine_price P 3 tr23.2
  change (((132629/250000) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 2 3-((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 2 3≤(((64623/500000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

include key in
private theorem q584 : ((145959/200000)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 2 3 + -1*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 2 3) ≤ (30039/100000) := by
  have tr23 := tri_2_3 P key
  have h := DiskCovering.N25.Lower.B16.Plane.Faces.sine_price P 4 tr23.2
  change (((145959/200000) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 2 3-((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 2 3≤(((30039/100000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

include key in
private theorem q588 : ((5743/15625)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 3 4 + -1*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 3 4) ≤ (1711/100000) := by
  have tr34 := tri_3_4 P key
  have h := DiskCovering.N25.Lower.B16.Plane.Faces.sine_price P 1 tr34.2
  change (((5743/15625) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 3 4-((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 3 4≤(((1711/100000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

include key in
private theorem q590 : ((132629/250000)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 3 4 + -1*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 3 4) ≤ (64623/500000) := by
  have tr34 := tri_3_4 P key
  have h := DiskCovering.N25.Lower.B16.Plane.Faces.sine_price P 3 tr34.2
  change (((132629/250000) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 3 4-((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 3 4≤(((64623/500000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

include key in
private theorem q591 : ((145959/200000)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 3 4 + -1*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 3 4) ≤ (30039/100000) := by
  have tr34 := tri_3_4 P key
  have h := DiskCovering.N25.Lower.B16.Plane.Faces.sine_price P 4 tr34.2
  change (((145959/200000) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 3 4-((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 3 4≤(((30039/100000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

include key in
private theorem q595 : ((5743/15625)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 4 5 + -1*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 4 5) ≤ (1711/100000) := by
  have tr45 := tri_4_5 P key
  have h := DiskCovering.N25.Lower.B16.Plane.Faces.sine_price P 1 tr45.2
  change (((5743/15625) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 4 5-((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 4 5≤(((1711/100000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

include key in
private theorem q597 : ((132629/250000)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 4 5 + -1*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 4 5) ≤ (64623/500000) := by
  have tr45 := tri_4_5 P key
  have h := DiskCovering.N25.Lower.B16.Plane.Faces.sine_price P 3 tr45.2
  change (((132629/250000) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 4 5-((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 4 5≤(((64623/500000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

include key in
private theorem q598 : ((145959/200000)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 4 5 + -1*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 4 5) ≤ (30039/100000) := by
  have tr45 := tri_4_5 P key
  have h := DiskCovering.N25.Lower.B16.Plane.Faces.sine_price P 4 tr45.2
  change (((145959/200000) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 4 5-((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 4 5≤(((30039/100000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

include key in
private theorem q602 : ((5743/15625)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 5 6 + -1*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 5 6) ≤ (1711/100000) := by
  have tr56 := tri_5_6 P key
  have h := DiskCovering.N25.Lower.B16.Plane.Faces.sine_price P 1 tr56.2
  change (((5743/15625) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 5 6-((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 5 6≤(((1711/100000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

include key in
private theorem q603 : ((222861/500000)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 5 6 + -1*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 5 6) ≤ (6519/100000) := by
  have tr56 := tri_5_6 P key
  have h := DiskCovering.N25.Lower.B16.Plane.Faces.sine_price P 2 tr56.2
  change (((222861/500000) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 5 6-((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 5 6≤(((6519/100000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

include key in
private theorem q604 : ((132629/250000)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 5 6 + -1*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 5 6) ≤ (64623/500000) := by
  have tr56 := tri_5_6 P key
  have h := DiskCovering.N25.Lower.B16.Plane.Faces.sine_price P 3 tr56.2
  change (((132629/250000) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 5 6-((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 5 6≤(((64623/500000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

include key in
private theorem q605 : ((145959/200000)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 5 6 + -1*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 5 6) ≤ (30039/100000) := by
  have tr56 := tri_5_6 P key
  have h := DiskCovering.N25.Lower.B16.Plane.Faces.sine_price P 4 tr56.2
  change (((145959/200000) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 5 6-((1 : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 5 6≤(((30039/100000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

include key mark in
private theorem q617 : (1*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 0 2 + 1*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 0 6 + 1*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 2 3 + 1*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 3 4 + 1*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 4 5 + 1*DiskCovering.N25.Lower.B16.Plane.Faces.angle P 5 6) ≤ 2 := by
  have rim := rim_bound P key mark
  linarith only [rim]

private theorem q740 : (1*P.X 2 + 1*P.Y 2 + (1/4)*P.arc 2 + (-3/100)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 2 3) ≤ (129893/1000000) := by
  have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 3 2
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
  change P.X 2+P.Y 2+(((1/4) : ℚ) : ℝ)*P.arc 2-(((3/100) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 2 3≤(((129893/1000000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

private theorem q741 : (1*P.X 2 + 1*P.Y 2 + (1/4)*P.arc 2 + (-3/50)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 2 3) ≤ (105431/1000000) := by
  have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 4 2
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
  change P.X 2+P.Y 2+(((1/4) : ℚ) : ℝ)*P.arc 2-(((3/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 2 3≤(((105431/1000000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

private theorem q744 : (1*P.X 2 + 1*P.Y 2 + (1/4)*P.arc 2 + (-9/50)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 2 3) ≤ (30881/1000000) := by
  have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 7 2
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
  change P.X 2+P.Y 2+(((1/4) : ℚ) : ℝ)*P.arc 2-(((9/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 2 3≤(((30881/1000000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

private theorem q748 : (1*P.X 2 + 1*P.Y 2 + (1/2)*P.arc 2 + (-3/100)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 2 3) ≤ (138473/1000000) := by
  have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 8 2
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
  change P.X 2+P.Y 2+(((1/2) : ℚ) : ℝ)*P.arc 2-(((3/100) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 2 3≤(((138473/1000000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

private theorem q749 : (1*P.X 2 + 1*P.Y 2 + (1/2)*P.arc 2 + (-3/50)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 2 3) ≤ (56863/500000) := by
  have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 9 2
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
  change P.X 2+P.Y 2+(((1/2) : ℚ) : ℝ)*P.arc 2-(((3/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 2 3≤(((56863/500000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

private theorem q752 : (1*P.X 2 + 1*P.Y 2 + (1/2)*P.arc 2 + (-9/50)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 2 3) ≤ (10029/250000) := by
  have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 12 2
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
  change P.X 2+P.Y 2+(((1/2) : ℚ) : ℝ)*P.arc 2-(((9/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 2 3≤(((10029/250000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

private theorem q756 : (1*P.X 2 + 1*P.Y 2 + (3/4)*P.arc 2 + (-3/100)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 2 3) ≤ (37837/250000) := by
  have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 13 2
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
  change P.X 2+P.Y 2+(((3/4) : ℚ) : ℝ)*P.arc 2-(((3/100) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 2 3≤(((37837/250000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

private theorem q757 : (1*P.X 2 + 1*P.Y 2 + (3/4)*P.arc 2 + (-3/50)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 2 3) ≤ (63141/500000) := by
  have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 14 2
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
  change P.X 2+P.Y 2+(((3/4) : ℚ) : ℝ)*P.arc 2-(((3/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 2 3≤(((63141/500000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

private theorem q764 : (1*P.X 2 + 1*P.Y 2 + 1*P.arc 2 + (-3/100)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 2 3) ≤ (83437/500000) := by
  have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 17 2
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
  change P.X 2+P.Y 2+((1 : ℚ) : ℝ)*P.arc 2-(((3/100) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 2 3≤(((83437/500000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

private theorem q765 : (1*P.X 2 + 1*P.Y 2 + 1*P.arc 2 + (-3/50)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 2 3) ≤ (141577/1000000) := by
  have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 18 2
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
  change P.X 2+P.Y 2+((1 : ℚ) : ℝ)*P.arc 2-(((3/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 2 3≤(((141577/1000000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

private theorem q772 : (1*P.X 2 + 1*P.Y 2 + (3/2)*P.arc 2 + (-3/100)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 2 3) ≤ (201627/1000000) := by
  have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 21 2
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
  change P.X 2+P.Y 2+(((3/2) : ℚ) : ℝ)*P.arc 2-(((3/100) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 2 3≤(((201627/1000000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

private theorem q773 : (1*P.X 2 + 1*P.Y 2 + (3/2)*P.arc 2 + (-3/50)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 2 3) ≤ (176077/1000000) := by
  have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 22 2
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
  change P.X 2+P.Y 2+(((3/2) : ℚ) : ℝ)*P.arc 2-(((3/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 2 3≤(((176077/1000000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

private theorem q782 : (1*P.X 2 + 1*P.Y 2 + (11/5)*P.arc 2 + (-1/10)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 2 3) ≤ (197879/1000000) := by
  have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 25 2
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
  change P.X 2+P.Y 2+(((11/5) : ℚ) : ℝ)*P.arc 2-(((1/10) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 2 3≤(((197879/1000000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

private theorem q783 : (1*P.X 2 + 1*P.Y 2 + (11/5)*P.arc 2 + (-7/50)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 2 3) ≤ (35213/200000) := by
  have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 26 2
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
  change P.X 2+P.Y 2+(((11/5) : ℚ) : ℝ)*P.arc 2-(((7/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 2 3≤(((35213/200000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

private theorem q796 : (1*P.X 3 + 1*P.Y 3 + (1/4)*P.arc 3 + (-3/100)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 3 4) ≤ (129893/1000000) := by
  have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 3 3
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
  change P.X 3+P.Y 3+(((1/4) : ℚ) : ℝ)*P.arc 3-(((3/100) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 3 4≤(((129893/1000000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

private theorem q804 : (1*P.X 3 + 1*P.Y 3 + (1/2)*P.arc 3 + (-3/100)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 3 4) ≤ (138473/1000000) := by
  have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 8 3
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
  change P.X 3+P.Y 3+(((1/2) : ℚ) : ℝ)*P.arc 3-(((3/100) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 3 4≤(((138473/1000000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

private theorem q805 : (1*P.X 3 + 1*P.Y 3 + (1/2)*P.arc 3 + (-3/50)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 3 4) ≤ (56863/500000) := by
  have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 9 3
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
  change P.X 3+P.Y 3+(((1/2) : ℚ) : ℝ)*P.arc 3-(((3/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 3 4≤(((56863/500000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

private theorem q808 : (1*P.X 3 + 1*P.Y 3 + (1/2)*P.arc 3 + (-9/50)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 3 4) ≤ (10029/250000) := by
  have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 12 3
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
  change P.X 3+P.Y 3+(((1/2) : ℚ) : ℝ)*P.arc 3-(((9/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 3 4≤(((10029/250000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

private theorem q812 : (1*P.X 3 + 1*P.Y 3 + (3/4)*P.arc 3 + (-3/100)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 3 4) ≤ (37837/250000) := by
  have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 13 3
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
  change P.X 3+P.Y 3+(((3/4) : ℚ) : ℝ)*P.arc 3-(((3/100) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 3 4≤(((37837/250000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

private theorem q813 : (1*P.X 3 + 1*P.Y 3 + (3/4)*P.arc 3 + (-3/50)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 3 4) ≤ (63141/500000) := by
  have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 14 3
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
  change P.X 3+P.Y 3+(((3/4) : ℚ) : ℝ)*P.arc 3-(((3/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 3 4≤(((63141/500000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

private theorem q820 : (1*P.X 3 + 1*P.Y 3 + 1*P.arc 3 + (-3/100)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 3 4) ≤ (83437/500000) := by
  have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 17 3
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
  change P.X 3+P.Y 3+((1 : ℚ) : ℝ)*P.arc 3-(((3/100) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 3 4≤(((83437/500000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

private theorem q821 : (1*P.X 3 + 1*P.Y 3 + 1*P.arc 3 + (-3/50)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 3 4) ≤ (141577/1000000) := by
  have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 18 3
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
  change P.X 3+P.Y 3+((1 : ℚ) : ℝ)*P.arc 3-(((3/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 3 4≤(((141577/1000000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

private theorem q828 : (1*P.X 3 + 1*P.Y 3 + (3/2)*P.arc 3 + (-3/100)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 3 4) ≤ (201627/1000000) := by
  have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 21 3
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
  change P.X 3+P.Y 3+(((3/2) : ℚ) : ℝ)*P.arc 3-(((3/100) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 3 4≤(((201627/1000000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

private theorem q829 : (1*P.X 3 + 1*P.Y 3 + (3/2)*P.arc 3 + (-3/50)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 3 4) ≤ (176077/1000000) := by
  have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 22 3
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
  change P.X 3+P.Y 3+(((3/2) : ℚ) : ℝ)*P.arc 3-(((3/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 3 4≤(((176077/1000000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

private theorem q839 : (1*P.X 3 + 1*P.Y 3 + (11/5)*P.arc 3 + (-7/50)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 3 4) ≤ (35213/200000) := by
  have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 26 3
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
  change P.X 3+P.Y 3+(((11/5) : ℚ) : ℝ)*P.arc 3-(((7/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 3 4≤(((35213/200000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

private theorem q852 : (1*P.X 4 + 1*P.Y 4 + (1/4)*P.arc 4 + (-3/100)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 4 5) ≤ (129893/1000000) := by
  have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 3 4
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
  change P.X 4+P.Y 4+(((1/4) : ℚ) : ℝ)*P.arc 4-(((3/100) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 4 5≤(((129893/1000000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

private theorem q860 : (1*P.X 4 + 1*P.Y 4 + (1/2)*P.arc 4 + (-3/100)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 4 5) ≤ (138473/1000000) := by
  have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 8 4
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
  change P.X 4+P.Y 4+(((1/2) : ℚ) : ℝ)*P.arc 4-(((3/100) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 4 5≤(((138473/1000000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

private theorem q861 : (1*P.X 4 + 1*P.Y 4 + (1/2)*P.arc 4 + (-3/50)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 4 5) ≤ (56863/500000) := by
  have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 9 4
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
  change P.X 4+P.Y 4+(((1/2) : ℚ) : ℝ)*P.arc 4-(((3/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 4 5≤(((56863/500000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

private theorem q864 : (1*P.X 4 + 1*P.Y 4 + (1/2)*P.arc 4 + (-9/50)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 4 5) ≤ (10029/250000) := by
  have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 12 4
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
  change P.X 4+P.Y 4+(((1/2) : ℚ) : ℝ)*P.arc 4-(((9/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 4 5≤(((10029/250000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

private theorem q868 : (1*P.X 4 + 1*P.Y 4 + (3/4)*P.arc 4 + (-3/100)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 4 5) ≤ (37837/250000) := by
  have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 13 4
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
  change P.X 4+P.Y 4+(((3/4) : ℚ) : ℝ)*P.arc 4-(((3/100) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 4 5≤(((37837/250000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

private theorem q869 : (1*P.X 4 + 1*P.Y 4 + (3/4)*P.arc 4 + (-3/50)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 4 5) ≤ (63141/500000) := by
  have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 14 4
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
  change P.X 4+P.Y 4+(((3/4) : ℚ) : ℝ)*P.arc 4-(((3/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 4 5≤(((63141/500000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

private theorem q876 : (1*P.X 4 + 1*P.Y 4 + 1*P.arc 4 + (-3/100)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 4 5) ≤ (83437/500000) := by
  have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 17 4
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
  change P.X 4+P.Y 4+((1 : ℚ) : ℝ)*P.arc 4-(((3/100) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 4 5≤(((83437/500000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

private theorem q877 : (1*P.X 4 + 1*P.Y 4 + 1*P.arc 4 + (-3/50)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 4 5) ≤ (141577/1000000) := by
  have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 18 4
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
  change P.X 4+P.Y 4+((1 : ℚ) : ℝ)*P.arc 4-(((3/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 4 5≤(((141577/1000000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

private theorem q884 : (1*P.X 4 + 1*P.Y 4 + (3/2)*P.arc 4 + (-3/100)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 4 5) ≤ (201627/1000000) := by
  have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 21 4
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
  change P.X 4+P.Y 4+(((3/2) : ℚ) : ℝ)*P.arc 4-(((3/100) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 4 5≤(((201627/1000000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

private theorem q885 : (1*P.X 4 + 1*P.Y 4 + (3/2)*P.arc 4 + (-3/50)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 4 5) ≤ (176077/1000000) := by
  have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 22 4
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
  change P.X 4+P.Y 4+(((3/2) : ℚ) : ℝ)*P.arc 4-(((3/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 4 5≤(((176077/1000000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

private theorem q895 : (1*P.X 4 + 1*P.Y 4 + (11/5)*P.arc 4 + (-7/50)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 4 5) ≤ (35213/200000) := by
  have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 26 4
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
  change P.X 4+P.Y 4+(((11/5) : ℚ) : ℝ)*P.arc 4-(((7/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 4 5≤(((35213/200000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

private theorem q908 : (1*P.X 5 + 1*P.Y 5 + (1/4)*P.arc 5 + (-3/100)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 5 6) ≤ (129893/1000000) := by
  have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 3 5
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
  change P.X 5+P.Y 5+(((1/4) : ℚ) : ℝ)*P.arc 5-(((3/100) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 5 6≤(((129893/1000000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

private theorem q909 : (1*P.X 5 + 1*P.Y 5 + (1/4)*P.arc 5 + (-3/50)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 5 6) ≤ (105431/1000000) := by
  have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 4 5
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
  change P.X 5+P.Y 5+(((1/4) : ℚ) : ℝ)*P.arc 5-(((3/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 5 6≤(((105431/1000000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

private theorem q912 : (1*P.X 5 + 1*P.Y 5 + (1/4)*P.arc 5 + (-9/50)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 5 6) ≤ (30881/1000000) := by
  have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 7 5
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
  change P.X 5+P.Y 5+(((1/4) : ℚ) : ℝ)*P.arc 5-(((9/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 5 6≤(((30881/1000000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

private theorem q916 : (1*P.X 5 + 1*P.Y 5 + (1/2)*P.arc 5 + (-3/100)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 5 6) ≤ (138473/1000000) := by
  have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 8 5
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
  change P.X 5+P.Y 5+(((1/2) : ℚ) : ℝ)*P.arc 5-(((3/100) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 5 6≤(((138473/1000000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

private theorem q917 : (1*P.X 5 + 1*P.Y 5 + (1/2)*P.arc 5 + (-3/50)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 5 6) ≤ (56863/500000) := by
  have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 9 5
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
  change P.X 5+P.Y 5+(((1/2) : ℚ) : ℝ)*P.arc 5-(((3/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 5 6≤(((56863/500000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

private theorem q920 : (1*P.X 5 + 1*P.Y 5 + (1/2)*P.arc 5 + (-9/50)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 5 6) ≤ (10029/250000) := by
  have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 12 5
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
  change P.X 5+P.Y 5+(((1/2) : ℚ) : ℝ)*P.arc 5-(((9/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 5 6≤(((10029/250000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

private theorem q924 : (1*P.X 5 + 1*P.Y 5 + (3/4)*P.arc 5 + (-3/100)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 5 6) ≤ (37837/250000) := by
  have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 13 5
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
  change P.X 5+P.Y 5+(((3/4) : ℚ) : ℝ)*P.arc 5-(((3/100) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 5 6≤(((37837/250000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

private theorem q925 : (1*P.X 5 + 1*P.Y 5 + (3/4)*P.arc 5 + (-3/50)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 5 6) ≤ (63141/500000) := by
  have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 14 5
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
  change P.X 5+P.Y 5+(((3/4) : ℚ) : ℝ)*P.arc 5-(((3/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 5 6≤(((63141/500000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

private theorem q932 : (1*P.X 5 + 1*P.Y 5 + 1*P.arc 5 + (-3/100)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 5 6) ≤ (83437/500000) := by
  have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 17 5
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
  change P.X 5+P.Y 5+((1 : ℚ) : ℝ)*P.arc 5-(((3/100) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 5 6≤(((83437/500000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

private theorem q933 : (1*P.X 5 + 1*P.Y 5 + 1*P.arc 5 + (-3/50)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 5 6) ≤ (141577/1000000) := by
  have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 18 5
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
  change P.X 5+P.Y 5+((1 : ℚ) : ℝ)*P.arc 5-(((3/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 5 6≤(((141577/1000000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

private theorem q940 : (1*P.X 5 + 1*P.Y 5 + (3/2)*P.arc 5 + (-3/100)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 5 6) ≤ (201627/1000000) := by
  have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 21 5
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
  change P.X 5+P.Y 5+(((3/2) : ℚ) : ℝ)*P.arc 5-(((3/100) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 5 6≤(((201627/1000000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

private theorem q941 : (1*P.X 5 + 1*P.Y 5 + (3/2)*P.arc 5 + (-3/50)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 5 6) ≤ (176077/1000000) := by
  have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 22 5
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
  change P.X 5+P.Y 5+(((3/2) : ℚ) : ℝ)*P.arc 5-(((3/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 5 6≤(((176077/1000000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

private theorem q950 : (1*P.X 5 + 1*P.Y 5 + (11/5)*P.arc 5 + (-1/10)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 5 6) ≤ (197879/1000000) := by
  have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 25 5
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
  change P.X 5+P.Y 5+(((11/5) : ℚ) : ℝ)*P.arc 5-(((1/10) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 5 6≤(((197879/1000000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

private theorem q951 : (1*P.X 5 + 1*P.Y 5 + (11/5)*P.arc 5 + (-7/50)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 5 6) ≤ (35213/200000) := by
  have h := DiskCovering.N25.Lower.B16.EdgeEnvelope.price P 26 5
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.rim_eq] at h
  change P.X 5+P.Y 5+(((11/5) : ℚ) : ℝ)*P.arc 5-(((7/50) : ℚ) : ℝ)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 5 6≤(((35213/200000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

include key mark in
private theorem q1146 : (1*P.X 0 + 1*P.Y 0 + 1*P.X 1 + (21/10)*P.Y 1 + (11/10)*P.Y 7 + (1/2)*P.arc 1 + (1/2)*P.arc 7) ≤ (197173/500000) := by
  have ear0 := ear_mem_0 P key mark
  have h := DiskCovering.N25.Lower.B16.Plane.Endpoint.joint P (DiskCovering.N25.Lower.B16.Plane.Endpoint.Selector.original 0) 0 ear0 true true
  change (P.X 0+P.Y 0+(P.X 1+P.Y 1))+((((1 : ℚ) : ℝ)*P.arc 7+(((11/5) : ℚ) : ℝ)*P.Y 7)+(((1 : ℚ) : ℝ)*P.arc 1+(((11/5) : ℚ) : ℝ)*P.Y 1))/2≤(((197173/500000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

include key mark in
private theorem q1151 : (1*P.X 0 + 1*P.Y 0 + 1*P.X 1 + (9/5)*P.Y 1 + (4/5)*P.Y 7 + (17/20)*P.arc 1 + (17/20)*P.arc 7) ≤ (193643/500000) := by
  have ear0 := ear_mem_0 P key mark
  have h := DiskCovering.N25.Lower.B16.Plane.Endpoint.joint P (DiskCovering.N25.Lower.B16.Plane.Endpoint.Selector.original 3) 0 ear0 true true
  change (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((((17/10) : ℚ) : ℝ)*P.arc 7+(((8/5) : ℚ) : ℝ)*P.Y 7)+((((17/10) : ℚ) : ℝ)*P.arc 1+(((8/5) : ℚ) : ℝ)*P.Y 1))/2≤(((193643/500000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

include key mark in
private theorem q1183 : (1*P.X 0 + 1*P.Y 0 + 1*P.X 1 + 1*P.Y 1 + (3/2)*P.X 2 + (3/2)*P.Y 7 + (1/4)*P.arc 2 + (1/4)*P.arc 7) ≤ (433623/1000000) := by
  have ear0 := ear_mem_0 P key mark
  have h := DiskCovering.N25.Lower.B16.Plane.Endpoint.joint P (DiskCovering.N25.Lower.B16.Plane.Endpoint.Selector.four 1) 0 ear0 true false
  change (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((((1/2) : ℚ) : ℝ)*P.arc 7+((3 : ℚ) : ℝ)*P.Y 7)+((((1/2) : ℚ) : ℝ)*P.arc 2+((3 : ℚ) : ℝ)*P.X 2))/2≤(((431623/1000000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

include key mark in
private theorem q1230 : ((21/10)*P.X 0 + 1*P.Y 0 + 1*P.X 1 + (21/10)*P.Y 1 + (1/2)*P.arc 1 + (1/2)*P.arc 7) ≤ (197173/500000) := by
  have ear0 := ear_mem_0 P key mark
  have h := DiskCovering.N25.Lower.B16.Plane.Endpoint.joint P (DiskCovering.N25.Lower.B16.Plane.Endpoint.Selector.original 0) 0 ear0 false true
  change (P.X 0+P.Y 0+(P.X 1+P.Y 1))+((((1 : ℚ) : ℝ)*P.arc 0+(((11/5) : ℚ) : ℝ)*P.X 0)+(((1 : ℚ) : ℝ)*P.arc 1+(((11/5) : ℚ) : ℝ)*P.Y 1))/2≤(((197173/500000) : ℚ) : ℝ) at h
  rw [sameArc_eq P key mark] at h
  push_cast at h
  linarith only [h]

include key mark in
private theorem q1235 : ((9/5)*P.X 0 + 1*P.Y 0 + 1*P.X 1 + (9/5)*P.Y 1 + (17/20)*P.arc 1 + (17/20)*P.arc 7) ≤ (193643/500000) := by
  have ear0 := ear_mem_0 P key mark
  have h := DiskCovering.N25.Lower.B16.Plane.Endpoint.joint P (DiskCovering.N25.Lower.B16.Plane.Endpoint.Selector.original 3) 0 ear0 false true
  change (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((((17/10) : ℚ) : ℝ)*P.arc 0+(((8/5) : ℚ) : ℝ)*P.X 0)+((((17/10) : ℚ) : ℝ)*P.arc 1+(((8/5) : ℚ) : ℝ)*P.Y 1))/2≤(((193643/500000) : ℚ) : ℝ) at h
  rw [sameArc_eq P key mark] at h
  push_cast at h
  linarith only [h]

include key mark in
private theorem q1241 : ((9/5)*P.X 0 + 1*P.Y 0 + 1*P.X 1 + (9/5)*P.Y 1 + (5/4)*P.arc 1 + (5/4)*P.arc 7) ≤ (429767/1000000) := by
  have ear0 := ear_mem_0 P key mark
  have h := DiskCovering.N25.Lower.B16.Plane.Endpoint.joint P (DiskCovering.N25.Lower.B16.Plane.Endpoint.Selector.original 6) 0 ear0 false true
  change (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((((5/2) : ℚ) : ℝ)*P.arc 0+(((8/5) : ℚ) : ℝ)*P.X 0)+((((5/2) : ℚ) : ℝ)*P.arc 1+(((8/5) : ℚ) : ℝ)*P.Y 1))/2≤(((429767/1000000) : ℚ) : ℝ) at h
  rw [sameArc_eq P key mark] at h
  push_cast at h
  linarith only [h]

include key mark in
private theorem q1267 : ((5/2)*P.X 0 + 1*P.Y 0 + 1*P.X 1 + 1*P.Y 1 + (3/2)*P.X 2 + (1/4)*P.arc 2 + (1/4)*P.arc 7) ≤ (433623/1000000) := by
  have ear0 := ear_mem_0 P key mark
  have h := DiskCovering.N25.Lower.B16.Plane.Endpoint.joint P (DiskCovering.N25.Lower.B16.Plane.Endpoint.Selector.four 1) 0 ear0 false false
  change (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((((1/2) : ℚ) : ℝ)*P.arc 0+((3 : ℚ) : ℝ)*P.X 0)+((((1/2) : ℚ) : ℝ)*P.arc 2+((3 : ℚ) : ℝ)*P.X 2))/2≤(((431623/1000000) : ℚ) : ℝ) at h
  rw [sameArc_eq P key mark] at h
  push_cast at h
  linarith only [h]

include key mark in
private theorem q1272 : ((21/10)*P.X 0 + 1*P.Y 0 + 1*P.X 1 + 1*P.Y 1 + (11/10)*P.X 2 + (1/2)*P.arc 2 + (1/2)*P.arc 7) ≤ (197173/500000) := by
  have ear0 := ear_mem_0 P key mark
  have h := DiskCovering.N25.Lower.B16.Plane.Endpoint.joint P (DiskCovering.N25.Lower.B16.Plane.Endpoint.Selector.original 0) 0 ear0 false false
  change (P.X 0+P.Y 0+(P.X 1+P.Y 1))+((((1 : ℚ) : ℝ)*P.arc 0+(((11/5) : ℚ) : ℝ)*P.X 0)+(((1 : ℚ) : ℝ)*P.arc 2+(((11/5) : ℚ) : ℝ)*P.X 2))/2≤(((197173/500000) : ℚ) : ℝ) at h
  rw [sameArc_eq P key mark] at h
  push_cast at h
  linarith only [h]

include key mark in
private theorem q1314 : ((11/10)*P.Y 5 + 1*P.X 6 + 1*P.Y 6 + 1*P.X 7 + (21/10)*P.Y 7 + (1/2)*P.arc 5 + (1/2)*P.arc 7) ≤ (197173/500000) := by
  have ear6 := ear_mem_6 P key mark
  have h := DiskCovering.N25.Lower.B16.Plane.Endpoint.joint P (DiskCovering.N25.Lower.B16.Plane.Endpoint.Selector.original 0) 6 ear6 true true
  change (P.X 6+P.Y 6+(P.X 7+P.Y 7))+((((1 : ℚ) : ℝ)*P.arc 5+(((11/5) : ℚ) : ℝ)*P.Y 5)+(((1 : ℚ) : ℝ)*P.arc 7+(((11/5) : ℚ) : ℝ)*P.Y 7))/2≤(((197173/500000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

include key mark in
private theorem q1351 : ((3/2)*P.X 0 + (3/2)*P.Y 5 + 1*P.X 6 + 1*P.Y 6 + 1*P.X 7 + 1*P.Y 7 + (1/4)*P.arc 5 + (1/4)*P.arc 7) ≤ (433623/1000000) := by
  have ear6 := ear_mem_6 P key mark
  have h := DiskCovering.N25.Lower.B16.Plane.Endpoint.joint P (DiskCovering.N25.Lower.B16.Plane.Endpoint.Selector.four 1) 6 ear6 true false
  change (P.X 6+P.Y 6+(P.X 7+P.Y 7))+(((((1/2) : ℚ) : ℝ)*P.arc 5+((3 : ℚ) : ℝ)*P.Y 5)+((((1/2) : ℚ) : ℝ)*P.arc 0+((3 : ℚ) : ℝ)*P.X 0))/2≤(((431623/1000000) : ℚ) : ℝ) at h
  rw [sameArc_eq P key mark] at h
  push_cast at h
  linarith only [h]

include key mark in
private theorem q1398 : ((21/10)*P.X 6 + 1*P.Y 6 + 1*P.X 7 + (21/10)*P.Y 7 + (1/2)*P.arc 6 + (1/2)*P.arc 7) ≤ (197173/500000) := by
  have ear6 := ear_mem_6 P key mark
  have h := DiskCovering.N25.Lower.B16.Plane.Endpoint.joint P (DiskCovering.N25.Lower.B16.Plane.Endpoint.Selector.original 0) 6 ear6 false true
  change (P.X 6+P.Y 6+(P.X 7+P.Y 7))+((((1 : ℚ) : ℝ)*P.arc 6+(((11/5) : ℚ) : ℝ)*P.X 6)+(((1 : ℚ) : ℝ)*P.arc 7+(((11/5) : ℚ) : ℝ)*P.Y 7))/2≤(((197173/500000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

include key mark in
private theorem q1403 : ((9/5)*P.X 6 + 1*P.Y 6 + 1*P.X 7 + (9/5)*P.Y 7 + (17/20)*P.arc 6 + (17/20)*P.arc 7) ≤ (193643/500000) := by
  have ear6 := ear_mem_6 P key mark
  have h := DiskCovering.N25.Lower.B16.Plane.Endpoint.joint P (DiskCovering.N25.Lower.B16.Plane.Endpoint.Selector.original 3) 6 ear6 false true
  change (P.X 6+P.Y 6+(P.X 7+P.Y 7))+(((((17/10) : ℚ) : ℝ)*P.arc 6+(((8/5) : ℚ) : ℝ)*P.X 6)+((((17/10) : ℚ) : ℝ)*P.arc 7+(((8/5) : ℚ) : ℝ)*P.Y 7))/2≤(((193643/500000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

include key mark in
private theorem q1440 : ((11/10)*P.X 0 + (21/10)*P.X 6 + 1*P.Y 6 + 1*P.X 7 + 1*P.Y 7 + (1/2)*P.arc 6 + (1/2)*P.arc 7) ≤ (197173/500000) := by
  have ear6 := ear_mem_6 P key mark
  have h := DiskCovering.N25.Lower.B16.Plane.Endpoint.joint P (DiskCovering.N25.Lower.B16.Plane.Endpoint.Selector.original 0) 6 ear6 false false
  change (P.X 6+P.Y 6+(P.X 7+P.Y 7))+((((1 : ℚ) : ℝ)*P.arc 6+(((11/5) : ℚ) : ℝ)*P.X 6)+(((1 : ℚ) : ℝ)*P.arc 0+(((11/5) : ℚ) : ℝ)*P.X 0))/2≤(((197173/500000) : ℚ) : ℝ) at h
  rw [sameArc_eq P key mark] at h
  push_cast at h
  linarith only [h]

include key mark in
private theorem q1482 : (1*P.X 0 + 1*P.Y 0 + 1*P.X 1 + (21/10)*P.Y 1 + (11/10)*P.Y 7 + (1/2)*P.arc 1 + (1/2)*P.arc 7 + (-92004917/500000000)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2) ≤ (105168083/500000000) := by
  have ear0 := ear_mem_0 P key mark
  have h := DiskCovering.N25.Lower.B16.Plane.Endpoint.coupled P (DiskCovering.N25.Lower.B16.Plane.Endpoint.Selector.original 0) 3 (105168083/500000000) (197173/500000) (by decide +kernel) (by decide +kernel) 0 ear0 true true
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.ear_eq] at h
  change (P.X 0+P.Y 0+(P.X 1+P.Y 1))+((((1 : ℚ) : ℝ)*P.arc 7+(((11/5) : ℚ) : ℝ)*P.Y 7)+(((1 : ℚ) : ℝ)*P.arc 1+(((11/5) : ℚ) : ℝ)*P.Y 1))/2+((((105168083/500000000) : ℚ) : ℝ)-(((197173/500000) : ℚ) : ℝ))*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2≤(((105168083/500000000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

include key mark in
private theorem q1483 : (1*P.X 0 + 1*P.Y 0 + 1*P.X 1 + (5/2)*P.Y 1 + (3/2)*P.Y 7 + (1/2)*P.arc 1 + (1/2)*P.arc 7 + (-18439881/100000000)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2) ≤ (25887019/100000000) := by
  have ear0 := ear_mem_0 P key mark
  have h := DiskCovering.N25.Lower.B16.Plane.Endpoint.coupled P (DiskCovering.N25.Lower.B16.Plane.Endpoint.Selector.original 1) 3 (25887019/100000000) (443269/1000000) (by decide +kernel) (by decide +kernel) 0 ear0 true true
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.ear_eq] at h
  change (P.X 0+P.Y 0+(P.X 1+P.Y 1))+((((1 : ℚ) : ℝ)*P.arc 7+((3 : ℚ) : ℝ)*P.Y 7)+(((1 : ℚ) : ℝ)*P.arc 1+((3 : ℚ) : ℝ)*P.Y 1))/2+((((25887019/100000000) : ℚ) : ℝ)-(((443269/1000000) : ℚ) : ℝ))*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2≤(((25887019/100000000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

include key mark in
private theorem q1487 : (1*P.X 0 + 1*P.Y 0 + 1*P.X 1 + (9/5)*P.Y 1 + (4/5)*P.Y 7 + (17/20)*P.arc 1 + (17/20)*P.arc 7 + (-832517/5000000)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2) ≤ (1103913/5000000) := by
  have ear0 := ear_mem_0 P key mark
  have h := DiskCovering.N25.Lower.B16.Plane.Endpoint.coupled P (DiskCovering.N25.Lower.B16.Plane.Endpoint.Selector.original 3) 5 (1103913/5000000) (193643/500000) (by decide +kernel) (by decide +kernel) 0 ear0 true true
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.ear_eq] at h
  change (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((((17/10) : ℚ) : ℝ)*P.arc 7+(((8/5) : ℚ) : ℝ)*P.Y 7)+((((17/10) : ℚ) : ℝ)*P.arc 1+(((8/5) : ℚ) : ℝ)*P.Y 1))/2+((((1103913/5000000) : ℚ) : ℝ)-(((193643/500000) : ℚ) : ℝ))*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2≤(((1103913/5000000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

include key mark in
private theorem q1491 : (1*P.X 0 + 1*P.Y 0 + 1*P.X 1 + (5/4)*P.Y 1 + (1/4)*P.Y 7 + (5/4)*P.arc 1 + (5/4)*P.arc 7 + (-17135083/100000000)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2) ≤ (21958617/100000000) := by
  have ear0 := ear_mem_0 P key mark
  have h := DiskCovering.N25.Lower.B16.Plane.Endpoint.coupled P (DiskCovering.N25.Lower.B16.Plane.Endpoint.Selector.four 2) 7 (21958617/100000000) (390937/1000000) (by decide +kernel) (by decide +kernel) 0 ear0 true true
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.ear_eq] at h
  change (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((((5/2) : ℚ) : ℝ)*P.arc 7+(((1/2) : ℚ) : ℝ)*P.Y 7)+((((5/2) : ℚ) : ℝ)*P.arc 1+(((1/2) : ℚ) : ℝ)*P.Y 1))/2+((((21958617/100000000) : ℚ) : ℝ)-(((390937/1000000) : ℚ) : ℝ))*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2≤(((21958617/100000000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

include key mark in
private theorem q1493 : (1*P.X 0 + 1*P.Y 0 + 1*P.X 1 + (9/5)*P.Y 1 + (4/5)*P.Y 7 + (5/4)*P.arc 1 + (5/4)*P.arc 7 + (-9313911/62500000)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2) ≤ (35093053/125000000) := by
  have ear0 := ear_mem_0 P key mark
  have h := DiskCovering.N25.Lower.B16.Plane.Endpoint.coupled P (DiskCovering.N25.Lower.B16.Plane.Endpoint.Selector.original 6) 6 (35093053/125000000) (429767/1000000) (by decide +kernel) (by decide +kernel) 0 ear0 true true
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.ear_eq] at h
  change (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((((5/2) : ℚ) : ℝ)*P.arc 7+(((8/5) : ℚ) : ℝ)*P.Y 7)+((((5/2) : ℚ) : ℝ)*P.arc 1+(((8/5) : ℚ) : ℝ)*P.Y 1))/2+((((35093053/125000000) : ℚ) : ℝ)-(((429767/1000000) : ℚ) : ℝ))*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2≤(((35093053/125000000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

include key mark in
private theorem q1519 : (1*P.X 0 + 1*P.Y 0 + 1*P.X 1 + 1*P.Y 1 + (3/2)*P.X 2 + (3/2)*P.Y 7 + (1/4)*P.arc 2 + (1/4)*P.arc 7 + (-3018/15625)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2) ≤ (240471/1000000) := by
  have ear0 := ear_mem_0 P key mark
  have h := DiskCovering.N25.Lower.B16.Plane.Endpoint.coupled P (DiskCovering.N25.Lower.B16.Plane.Endpoint.Selector.four 1) 2 (240471/1000000) (433623/1000000) (by decide +kernel) (by decide +kernel) 0 ear0 true false
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.ear_eq] at h
  change (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((((1/2) : ℚ) : ℝ)*P.arc 7+((3 : ℚ) : ℝ)*P.Y 7)+((((1/2) : ℚ) : ℝ)*P.arc 2+((3 : ℚ) : ℝ)*P.X 2))/2+((((240471/1000000) : ℚ) : ℝ)-(((433623/1000000) : ℚ) : ℝ))*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2≤(((240471/1000000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

include key mark in
private theorem q1523 : (1*P.X 0 + 1*P.Y 0 + 1*P.X 1 + 1*P.Y 1 + (4/5)*P.X 2 + (4/5)*P.Y 7 + (1/2)*P.arc 2 + (1/2)*P.arc 7 + (-2438661/12500000)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2) ≤ (2120589/12500000) := by
  have ear0 := ear_mem_0 P key mark
  have h := DiskCovering.N25.Lower.B16.Plane.Endpoint.coupled P (DiskCovering.N25.Lower.B16.Plane.Endpoint.Selector.nine 6) 4 (2120589/12500000) (18237/50000) (by decide +kernel) (by decide +kernel) 0 ear0 true false
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.ear_eq] at h
  change (P.X 0+P.Y 0+(P.X 1+P.Y 1))+((((1 : ℚ) : ℝ)*P.arc 7+(((8/5) : ℚ) : ℝ)*P.Y 7)+(((1 : ℚ) : ℝ)*P.arc 2+(((8/5) : ℚ) : ℝ)*P.X 2))/2+((((2120589/12500000) : ℚ) : ℝ)-(((18237/50000) : ℚ) : ℝ))*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2≤(((2120589/12500000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

include key mark in
private theorem q1524 : (1*P.X 0 + 1*P.Y 0 + 1*P.X 1 + 1*P.Y 1 + (11/10)*P.X 2 + (11/10)*P.Y 7 + (1/2)*P.arc 2 + (1/2)*P.arc 7 + (-92004917/500000000)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2) ≤ (105168083/500000000) := by
  have ear0 := ear_mem_0 P key mark
  have h := DiskCovering.N25.Lower.B16.Plane.Endpoint.coupled P (DiskCovering.N25.Lower.B16.Plane.Endpoint.Selector.original 0) 3 (105168083/500000000) (197173/500000) (by decide +kernel) (by decide +kernel) 0 ear0 true false
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.ear_eq] at h
  change (P.X 0+P.Y 0+(P.X 1+P.Y 1))+((((1 : ℚ) : ℝ)*P.arc 7+(((11/5) : ℚ) : ℝ)*P.Y 7)+(((1 : ℚ) : ℝ)*P.arc 2+(((11/5) : ℚ) : ℝ)*P.X 2))/2+((((105168083/500000000) : ℚ) : ℝ)-(((197173/500000) : ℚ) : ℝ))*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2≤(((105168083/500000000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

include key mark in
private theorem q1529 : (1*P.X 0 + 1*P.Y 0 + 1*P.X 1 + 1*P.Y 1 + (4/5)*P.X 2 + (4/5)*P.Y 7 + (17/20)*P.arc 2 + (17/20)*P.arc 7 + (-832517/5000000)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2) ≤ (1103913/5000000) := by
  have ear0 := ear_mem_0 P key mark
  have h := DiskCovering.N25.Lower.B16.Plane.Endpoint.coupled P (DiskCovering.N25.Lower.B16.Plane.Endpoint.Selector.original 3) 5 (1103913/5000000) (193643/500000) (by decide +kernel) (by decide +kernel) 0 ear0 true false
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.ear_eq] at h
  change (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((((17/10) : ℚ) : ℝ)*P.arc 7+(((8/5) : ℚ) : ℝ)*P.Y 7)+((((17/10) : ℚ) : ℝ)*P.arc 2+(((8/5) : ℚ) : ℝ)*P.X 2))/2+((((1103913/5000000) : ℚ) : ℝ)-(((193643/500000) : ℚ) : ℝ))*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2≤(((1103913/5000000) : ℚ) : ℝ) at h
  push_cast at h
  linarith only [h]

include key mark in
private theorem q1566 : ((21/10)*P.X 0 + 1*P.Y 0 + 1*P.X 1 + (21/10)*P.Y 1 + (1/2)*P.arc 1 + (1/2)*P.arc 7 + (-92004917/500000000)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2) ≤ (105168083/500000000) := by
  have ear0 := ear_mem_0 P key mark
  have h := DiskCovering.N25.Lower.B16.Plane.Endpoint.coupled P (DiskCovering.N25.Lower.B16.Plane.Endpoint.Selector.original 0) 3 (105168083/500000000) (197173/500000) (by decide +kernel) (by decide +kernel) 0 ear0 false true
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.ear_eq] at h
  change (P.X 0+P.Y 0+(P.X 1+P.Y 1))+((((1 : ℚ) : ℝ)*P.arc 0+(((11/5) : ℚ) : ℝ)*P.X 0)+(((1 : ℚ) : ℝ)*P.arc 1+(((11/5) : ℚ) : ℝ)*P.Y 1))/2+((((105168083/500000000) : ℚ) : ℝ)-(((197173/500000) : ℚ) : ℝ))*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2≤(((105168083/500000000) : ℚ) : ℝ) at h
  rw [sameArc_eq P key mark] at h
  push_cast at h
  linarith only [h]

include key mark in
private theorem q1571 : ((9/5)*P.X 0 + 1*P.Y 0 + 1*P.X 1 + (9/5)*P.Y 1 + (17/20)*P.arc 1 + (17/20)*P.arc 7 + (-832517/5000000)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2) ≤ (1103913/5000000) := by
  have ear0 := ear_mem_0 P key mark
  have h := DiskCovering.N25.Lower.B16.Plane.Endpoint.coupled P (DiskCovering.N25.Lower.B16.Plane.Endpoint.Selector.original 3) 5 (1103913/5000000) (193643/500000) (by decide +kernel) (by decide +kernel) 0 ear0 false true
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.ear_eq] at h
  change (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((((17/10) : ℚ) : ℝ)*P.arc 0+(((8/5) : ℚ) : ℝ)*P.X 0)+((((17/10) : ℚ) : ℝ)*P.arc 1+(((8/5) : ℚ) : ℝ)*P.Y 1))/2+((((1103913/5000000) : ℚ) : ℝ)-(((193643/500000) : ℚ) : ℝ))*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2≤(((1103913/5000000) : ℚ) : ℝ) at h
  rw [sameArc_eq P key mark] at h
  push_cast at h
  linarith only [h]

include key mark in
private theorem q1576 : ((3/2)*P.X 0 + 1*P.Y 0 + 1*P.X 1 + (3/2)*P.Y 1 + (5/4)*P.arc 1 + (5/4)*P.arc 7 + (-7857933/50000000)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2) ≤ (12350167/50000000) := by
  have ear0 := ear_mem_0 P key mark
  have h := DiskCovering.N25.Lower.B16.Plane.Endpoint.coupled P (DiskCovering.N25.Lower.B16.Plane.Endpoint.Selector.original 5) 7 (12350167/50000000) (202081/500000) (by decide +kernel) (by decide +kernel) 0 ear0 false true
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.ear_eq] at h
  change (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((((5/2) : ℚ) : ℝ)*P.arc 0+((1 : ℚ) : ℝ)*P.X 0)+((((5/2) : ℚ) : ℝ)*P.arc 1+((1 : ℚ) : ℝ)*P.Y 1))/2+((((12350167/50000000) : ℚ) : ℝ)-(((202081/500000) : ℚ) : ℝ))*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2≤(((12350167/50000000) : ℚ) : ℝ) at h
  rw [sameArc_eq P key mark] at h
  push_cast at h
  linarith only [h]

include key mark in
private theorem q1577 : ((9/5)*P.X 0 + 1*P.Y 0 + 1*P.X 1 + (9/5)*P.Y 1 + (5/4)*P.arc 1 + (5/4)*P.arc 7 + (-9313911/62500000)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2) ≤ (35093053/125000000) := by
  have ear0 := ear_mem_0 P key mark
  have h := DiskCovering.N25.Lower.B16.Plane.Endpoint.coupled P (DiskCovering.N25.Lower.B16.Plane.Endpoint.Selector.original 6) 6 (35093053/125000000) (429767/1000000) (by decide +kernel) (by decide +kernel) 0 ear0 false true
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.ear_eq] at h
  change (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((((5/2) : ℚ) : ℝ)*P.arc 0+(((8/5) : ℚ) : ℝ)*P.X 0)+((((5/2) : ℚ) : ℝ)*P.arc 1+(((8/5) : ℚ) : ℝ)*P.Y 1))/2+((((35093053/125000000) : ℚ) : ℝ)-(((429767/1000000) : ℚ) : ℝ))*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2≤(((35093053/125000000) : ℚ) : ℝ) at h
  rw [sameArc_eq P key mark] at h
  push_cast at h
  linarith only [h]

include key mark in
private theorem q1608 : ((21/10)*P.X 0 + 1*P.Y 0 + 1*P.X 1 + 1*P.Y 1 + (11/10)*P.X 2 + (1/2)*P.arc 2 + (1/2)*P.arc 7 + (-92004917/500000000)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2) ≤ (105168083/500000000) := by
  have ear0 := ear_mem_0 P key mark
  have h := DiskCovering.N25.Lower.B16.Plane.Endpoint.coupled P (DiskCovering.N25.Lower.B16.Plane.Endpoint.Selector.original 0) 3 (105168083/500000000) (197173/500000) (by decide +kernel) (by decide +kernel) 0 ear0 false false
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.ear_eq] at h
  change (P.X 0+P.Y 0+(P.X 1+P.Y 1))+((((1 : ℚ) : ℝ)*P.arc 0+(((11/5) : ℚ) : ℝ)*P.X 0)+(((1 : ℚ) : ℝ)*P.arc 2+(((11/5) : ℚ) : ℝ)*P.X 2))/2+((((105168083/500000000) : ℚ) : ℝ)-(((197173/500000) : ℚ) : ℝ))*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2≤(((105168083/500000000) : ℚ) : ℝ) at h
  rw [sameArc_eq P key mark] at h
  push_cast at h
  linarith only [h]

include key mark in
private theorem q1613 : ((9/5)*P.X 0 + 1*P.Y 0 + 1*P.X 1 + 1*P.Y 1 + (4/5)*P.X 2 + (17/20)*P.arc 2 + (17/20)*P.arc 7 + (-832517/5000000)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2) ≤ (1103913/5000000) := by
  have ear0 := ear_mem_0 P key mark
  have h := DiskCovering.N25.Lower.B16.Plane.Endpoint.coupled P (DiskCovering.N25.Lower.B16.Plane.Endpoint.Selector.original 3) 5 (1103913/5000000) (193643/500000) (by decide +kernel) (by decide +kernel) 0 ear0 false false
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.ear_eq] at h
  change (P.X 0+P.Y 0+(P.X 1+P.Y 1))+(((((17/10) : ℚ) : ℝ)*P.arc 0+(((8/5) : ℚ) : ℝ)*P.X 0)+((((17/10) : ℚ) : ℝ)*P.arc 2+(((8/5) : ℚ) : ℝ)*P.X 2))/2+((((1103913/5000000) : ℚ) : ℝ)-(((193643/500000) : ℚ) : ℝ))*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2≤(((1103913/5000000) : ℚ) : ℝ) at h
  rw [sameArc_eq P key mark] at h
  push_cast at h
  linarith only [h]

include key mark in
private theorem q1645 : ((3/2)*P.Y 5 + 1*P.X 6 + 1*P.Y 6 + 1*P.X 7 + (5/2)*P.Y 7 + (1/4)*P.arc 5 + (1/4)*P.arc 7 + (-3018/15625)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 6) ≤ (240471/1000000) := by
  have ear6 := ear_mem_6 P key mark
  have h := DiskCovering.N25.Lower.B16.Plane.Endpoint.coupled P (DiskCovering.N25.Lower.B16.Plane.Endpoint.Selector.four 1) 2 (240471/1000000) (433623/1000000) (by decide +kernel) (by decide +kernel) 6 ear6 true true
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.ear_eq] at h
  change (P.X 6+P.Y 6+(P.X 7+P.Y 7))+(((((1/2) : ℚ) : ℝ)*P.arc 5+((3 : ℚ) : ℝ)*P.Y 5)+((((1/2) : ℚ) : ℝ)*P.arc 7+((3 : ℚ) : ℝ)*P.Y 7))/2+((((240471/1000000) : ℚ) : ℝ)-(((433623/1000000) : ℚ) : ℝ))*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 6 0≤(((240471/1000000) : ℚ) : ℝ) at h
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.chord_swap P 6 0] at h
  push_cast at h
  linarith only [h]

include key mark in
private theorem q1650 : ((11/10)*P.Y 5 + 1*P.X 6 + 1*P.Y 6 + 1*P.X 7 + (21/10)*P.Y 7 + (1/2)*P.arc 5 + (1/2)*P.arc 7 + (-92004917/500000000)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 6) ≤ (105168083/500000000) := by
  have ear6 := ear_mem_6 P key mark
  have h := DiskCovering.N25.Lower.B16.Plane.Endpoint.coupled P (DiskCovering.N25.Lower.B16.Plane.Endpoint.Selector.original 0) 3 (105168083/500000000) (197173/500000) (by decide +kernel) (by decide +kernel) 6 ear6 true true
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.ear_eq] at h
  change (P.X 6+P.Y 6+(P.X 7+P.Y 7))+((((1 : ℚ) : ℝ)*P.arc 5+(((11/5) : ℚ) : ℝ)*P.Y 5)+(((1 : ℚ) : ℝ)*P.arc 7+(((11/5) : ℚ) : ℝ)*P.Y 7))/2+((((105168083/500000000) : ℚ) : ℝ)-(((197173/500000) : ℚ) : ℝ))*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 6 0≤(((105168083/500000000) : ℚ) : ℝ) at h
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.chord_swap P 6 0] at h
  push_cast at h
  linarith only [h]

include key mark in
private theorem q1655 : ((4/5)*P.Y 5 + 1*P.X 6 + 1*P.Y 6 + 1*P.X 7 + (9/5)*P.Y 7 + (17/20)*P.arc 5 + (17/20)*P.arc 7 + (-832517/5000000)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 6) ≤ (1103913/5000000) := by
  have ear6 := ear_mem_6 P key mark
  have h := DiskCovering.N25.Lower.B16.Plane.Endpoint.coupled P (DiskCovering.N25.Lower.B16.Plane.Endpoint.Selector.original 3) 5 (1103913/5000000) (193643/500000) (by decide +kernel) (by decide +kernel) 6 ear6 true true
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.ear_eq] at h
  change (P.X 6+P.Y 6+(P.X 7+P.Y 7))+(((((17/10) : ℚ) : ℝ)*P.arc 5+(((8/5) : ℚ) : ℝ)*P.Y 5)+((((17/10) : ℚ) : ℝ)*P.arc 7+(((8/5) : ℚ) : ℝ)*P.Y 7))/2+((((1103913/5000000) : ℚ) : ℝ)-(((193643/500000) : ℚ) : ℝ))*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 6 0≤(((1103913/5000000) : ℚ) : ℝ) at h
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.chord_swap P 6 0] at h
  push_cast at h
  linarith only [h]

include key mark in
private theorem q1687 : ((3/2)*P.X 0 + (3/2)*P.Y 5 + 1*P.X 6 + 1*P.Y 6 + 1*P.X 7 + 1*P.Y 7 + (1/4)*P.arc 5 + (1/4)*P.arc 7 + (-3018/15625)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 6) ≤ (240471/1000000) := by
  have ear6 := ear_mem_6 P key mark
  have h := DiskCovering.N25.Lower.B16.Plane.Endpoint.coupled P (DiskCovering.N25.Lower.B16.Plane.Endpoint.Selector.four 1) 2 (240471/1000000) (433623/1000000) (by decide +kernel) (by decide +kernel) 6 ear6 true false
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.ear_eq] at h
  change (P.X 6+P.Y 6+(P.X 7+P.Y 7))+(((((1/2) : ℚ) : ℝ)*P.arc 5+((3 : ℚ) : ℝ)*P.Y 5)+((((1/2) : ℚ) : ℝ)*P.arc 0+((3 : ℚ) : ℝ)*P.X 0))/2+((((240471/1000000) : ℚ) : ℝ)-(((433623/1000000) : ℚ) : ℝ))*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 6 0≤(((240471/1000000) : ℚ) : ℝ) at h
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.chord_swap P 6 0] at h
  rw [sameArc_eq P key mark] at h
  push_cast at h
  linarith only [h]

include key mark in
private theorem q1691 : ((4/5)*P.X 0 + (4/5)*P.Y 5 + 1*P.X 6 + 1*P.Y 6 + 1*P.X 7 + 1*P.Y 7 + (1/2)*P.arc 5 + (1/2)*P.arc 7 + (-2438661/12500000)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 6) ≤ (2120589/12500000) := by
  have ear6 := ear_mem_6 P key mark
  have h := DiskCovering.N25.Lower.B16.Plane.Endpoint.coupled P (DiskCovering.N25.Lower.B16.Plane.Endpoint.Selector.nine 6) 4 (2120589/12500000) (18237/50000) (by decide +kernel) (by decide +kernel) 6 ear6 true false
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.ear_eq] at h
  change (P.X 6+P.Y 6+(P.X 7+P.Y 7))+((((1 : ℚ) : ℝ)*P.arc 5+(((8/5) : ℚ) : ℝ)*P.Y 5)+(((1 : ℚ) : ℝ)*P.arc 0+(((8/5) : ℚ) : ℝ)*P.X 0))/2+((((2120589/12500000) : ℚ) : ℝ)-(((18237/50000) : ℚ) : ℝ))*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 6 0≤(((2120589/12500000) : ℚ) : ℝ) at h
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.chord_swap P 6 0] at h
  rw [sameArc_eq P key mark] at h
  push_cast at h
  linarith only [h]

include key mark in
private theorem q1692 : ((11/10)*P.X 0 + (11/10)*P.Y 5 + 1*P.X 6 + 1*P.Y 6 + 1*P.X 7 + 1*P.Y 7 + (1/2)*P.arc 5 + (1/2)*P.arc 7 + (-92004917/500000000)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 6) ≤ (105168083/500000000) := by
  have ear6 := ear_mem_6 P key mark
  have h := DiskCovering.N25.Lower.B16.Plane.Endpoint.coupled P (DiskCovering.N25.Lower.B16.Plane.Endpoint.Selector.original 0) 3 (105168083/500000000) (197173/500000) (by decide +kernel) (by decide +kernel) 6 ear6 true false
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.ear_eq] at h
  change (P.X 6+P.Y 6+(P.X 7+P.Y 7))+((((1 : ℚ) : ℝ)*P.arc 5+(((11/5) : ℚ) : ℝ)*P.Y 5)+(((1 : ℚ) : ℝ)*P.arc 0+(((11/5) : ℚ) : ℝ)*P.X 0))/2+((((105168083/500000000) : ℚ) : ℝ)-(((197173/500000) : ℚ) : ℝ))*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 6 0≤(((105168083/500000000) : ℚ) : ℝ) at h
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.chord_swap P 6 0] at h
  rw [sameArc_eq P key mark] at h
  push_cast at h
  linarith only [h]

include key mark in
private theorem q1697 : ((4/5)*P.X 0 + (4/5)*P.Y 5 + 1*P.X 6 + 1*P.Y 6 + 1*P.X 7 + 1*P.Y 7 + (17/20)*P.arc 5 + (17/20)*P.arc 7 + (-832517/5000000)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 6) ≤ (1103913/5000000) := by
  have ear6 := ear_mem_6 P key mark
  have h := DiskCovering.N25.Lower.B16.Plane.Endpoint.coupled P (DiskCovering.N25.Lower.B16.Plane.Endpoint.Selector.original 3) 5 (1103913/5000000) (193643/500000) (by decide +kernel) (by decide +kernel) 6 ear6 true false
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.ear_eq] at h
  change (P.X 6+P.Y 6+(P.X 7+P.Y 7))+(((((17/10) : ℚ) : ℝ)*P.arc 5+(((8/5) : ℚ) : ℝ)*P.Y 5)+((((17/10) : ℚ) : ℝ)*P.arc 0+(((8/5) : ℚ) : ℝ)*P.X 0))/2+((((1103913/5000000) : ℚ) : ℝ)-(((193643/500000) : ℚ) : ℝ))*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 6 0≤(((1103913/5000000) : ℚ) : ℝ) at h
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.chord_swap P 6 0] at h
  rw [sameArc_eq P key mark] at h
  push_cast at h
  linarith only [h]

include key mark in
private theorem q1734 : ((21/10)*P.X 6 + 1*P.Y 6 + 1*P.X 7 + (21/10)*P.Y 7 + (1/2)*P.arc 6 + (1/2)*P.arc 7 + (-92004917/500000000)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 6) ≤ (105168083/500000000) := by
  have ear6 := ear_mem_6 P key mark
  have h := DiskCovering.N25.Lower.B16.Plane.Endpoint.coupled P (DiskCovering.N25.Lower.B16.Plane.Endpoint.Selector.original 0) 3 (105168083/500000000) (197173/500000) (by decide +kernel) (by decide +kernel) 6 ear6 false true
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.ear_eq] at h
  change (P.X 6+P.Y 6+(P.X 7+P.Y 7))+((((1 : ℚ) : ℝ)*P.arc 6+(((11/5) : ℚ) : ℝ)*P.X 6)+(((1 : ℚ) : ℝ)*P.arc 7+(((11/5) : ℚ) : ℝ)*P.Y 7))/2+((((105168083/500000000) : ℚ) : ℝ)-(((197173/500000) : ℚ) : ℝ))*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 6 0≤(((105168083/500000000) : ℚ) : ℝ) at h
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.chord_swap P 6 0] at h
  push_cast at h
  linarith only [h]

include key mark in
private theorem q1739 : ((9/5)*P.X 6 + 1*P.Y 6 + 1*P.X 7 + (9/5)*P.Y 7 + (17/20)*P.arc 6 + (17/20)*P.arc 7 + (-832517/5000000)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 6) ≤ (1103913/5000000) := by
  have ear6 := ear_mem_6 P key mark
  have h := DiskCovering.N25.Lower.B16.Plane.Endpoint.coupled P (DiskCovering.N25.Lower.B16.Plane.Endpoint.Selector.original 3) 5 (1103913/5000000) (193643/500000) (by decide +kernel) (by decide +kernel) 6 ear6 false true
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.ear_eq] at h
  change (P.X 6+P.Y 6+(P.X 7+P.Y 7))+(((((17/10) : ℚ) : ℝ)*P.arc 6+(((8/5) : ℚ) : ℝ)*P.X 6)+((((17/10) : ℚ) : ℝ)*P.arc 7+(((8/5) : ℚ) : ℝ)*P.Y 7))/2+((((1103913/5000000) : ℚ) : ℝ)-(((193643/500000) : ℚ) : ℝ))*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 6 0≤(((1103913/5000000) : ℚ) : ℝ) at h
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.chord_swap P 6 0] at h
  push_cast at h
  linarith only [h]

include key mark in
private theorem q1744 : ((3/2)*P.X 6 + 1*P.Y 6 + 1*P.X 7 + (3/2)*P.Y 7 + (5/4)*P.arc 6 + (5/4)*P.arc 7 + (-7857933/50000000)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 6) ≤ (12350167/50000000) := by
  have ear6 := ear_mem_6 P key mark
  have h := DiskCovering.N25.Lower.B16.Plane.Endpoint.coupled P (DiskCovering.N25.Lower.B16.Plane.Endpoint.Selector.original 5) 7 (12350167/50000000) (202081/500000) (by decide +kernel) (by decide +kernel) 6 ear6 false true
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.ear_eq] at h
  change (P.X 6+P.Y 6+(P.X 7+P.Y 7))+(((((5/2) : ℚ) : ℝ)*P.arc 6+((1 : ℚ) : ℝ)*P.X 6)+((((5/2) : ℚ) : ℝ)*P.arc 7+((1 : ℚ) : ℝ)*P.Y 7))/2+((((12350167/50000000) : ℚ) : ℝ)-(((202081/500000) : ℚ) : ℝ))*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 6 0≤(((12350167/50000000) : ℚ) : ℝ) at h
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.chord_swap P 6 0] at h
  push_cast at h
  linarith only [h]

include key mark in
private theorem q1745 : ((9/5)*P.X 6 + 1*P.Y 6 + 1*P.X 7 + (9/5)*P.Y 7 + (5/4)*P.arc 6 + (5/4)*P.arc 7 + (-9313911/62500000)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 6) ≤ (35093053/125000000) := by
  have ear6 := ear_mem_6 P key mark
  have h := DiskCovering.N25.Lower.B16.Plane.Endpoint.coupled P (DiskCovering.N25.Lower.B16.Plane.Endpoint.Selector.original 6) 6 (35093053/125000000) (429767/1000000) (by decide +kernel) (by decide +kernel) 6 ear6 false true
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.ear_eq] at h
  change (P.X 6+P.Y 6+(P.X 7+P.Y 7))+(((((5/2) : ℚ) : ℝ)*P.arc 6+(((8/5) : ℚ) : ℝ)*P.X 6)+((((5/2) : ℚ) : ℝ)*P.arc 7+(((8/5) : ℚ) : ℝ)*P.Y 7))/2+((((35093053/125000000) : ℚ) : ℝ)-(((429767/1000000) : ℚ) : ℝ))*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 6 0≤(((35093053/125000000) : ℚ) : ℝ) at h
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.chord_swap P 6 0] at h
  push_cast at h
  linarith only [h]

include key mark in
private theorem q1776 : ((11/10)*P.X 0 + (21/10)*P.X 6 + 1*P.Y 6 + 1*P.X 7 + 1*P.Y 7 + (1/2)*P.arc 6 + (1/2)*P.arc 7 + (-92004917/500000000)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 6) ≤ (105168083/500000000) := by
  have ear6 := ear_mem_6 P key mark
  have h := DiskCovering.N25.Lower.B16.Plane.Endpoint.coupled P (DiskCovering.N25.Lower.B16.Plane.Endpoint.Selector.original 0) 3 (105168083/500000000) (197173/500000) (by decide +kernel) (by decide +kernel) 6 ear6 false false
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.ear_eq] at h
  change (P.X 6+P.Y 6+(P.X 7+P.Y 7))+((((1 : ℚ) : ℝ)*P.arc 6+(((11/5) : ℚ) : ℝ)*P.X 6)+(((1 : ℚ) : ℝ)*P.arc 0+(((11/5) : ℚ) : ℝ)*P.X 0))/2+((((105168083/500000000) : ℚ) : ℝ)-(((197173/500000) : ℚ) : ℝ))*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 6 0≤(((105168083/500000000) : ℚ) : ℝ) at h
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.chord_swap P 6 0] at h
  rw [sameArc_eq P key mark] at h
  push_cast at h
  linarith only [h]

include key mark in
private theorem q1777 : ((3/2)*P.X 0 + (5/2)*P.X 6 + 1*P.Y 6 + 1*P.X 7 + 1*P.Y 7 + (1/2)*P.arc 6 + (1/2)*P.arc 7 + (-18439881/100000000)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 6) ≤ (25887019/100000000) := by
  have ear6 := ear_mem_6 P key mark
  have h := DiskCovering.N25.Lower.B16.Plane.Endpoint.coupled P (DiskCovering.N25.Lower.B16.Plane.Endpoint.Selector.original 1) 3 (25887019/100000000) (443269/1000000) (by decide +kernel) (by decide +kernel) 6 ear6 false false
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.ear_eq] at h
  change (P.X 6+P.Y 6+(P.X 7+P.Y 7))+((((1 : ℚ) : ℝ)*P.arc 6+((3 : ℚ) : ℝ)*P.X 6)+(((1 : ℚ) : ℝ)*P.arc 0+((3 : ℚ) : ℝ)*P.X 0))/2+((((25887019/100000000) : ℚ) : ℝ)-(((443269/1000000) : ℚ) : ℝ))*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 6 0≤(((25887019/100000000) : ℚ) : ℝ) at h
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.chord_swap P 6 0] at h
  rw [sameArc_eq P key mark] at h
  push_cast at h
  linarith only [h]

include key mark in
private theorem q1781 : ((4/5)*P.X 0 + (9/5)*P.X 6 + 1*P.Y 6 + 1*P.X 7 + 1*P.Y 7 + (17/20)*P.arc 6 + (17/20)*P.arc 7 + (-832517/5000000)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 6) ≤ (1103913/5000000) := by
  have ear6 := ear_mem_6 P key mark
  have h := DiskCovering.N25.Lower.B16.Plane.Endpoint.coupled P (DiskCovering.N25.Lower.B16.Plane.Endpoint.Selector.original 3) 5 (1103913/5000000) (193643/500000) (by decide +kernel) (by decide +kernel) 6 ear6 false false
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.ear_eq] at h
  change (P.X 6+P.Y 6+(P.X 7+P.Y 7))+(((((17/10) : ℚ) : ℝ)*P.arc 6+(((8/5) : ℚ) : ℝ)*P.X 6)+((((17/10) : ℚ) : ℝ)*P.arc 0+(((8/5) : ℚ) : ℝ)*P.X 0))/2+((((1103913/5000000) : ℚ) : ℝ)-(((193643/500000) : ℚ) : ℝ))*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 6 0≤(((1103913/5000000) : ℚ) : ℝ) at h
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.chord_swap P 6 0] at h
  rw [sameArc_eq P key mark] at h
  push_cast at h
  linarith only [h]

include key mark in
private theorem q1785 : ((1/4)*P.X 0 + (5/4)*P.X 6 + 1*P.Y 6 + 1*P.X 7 + 1*P.Y 7 + (5/4)*P.arc 6 + (5/4)*P.arc 7 + (-17135083/100000000)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 6) ≤ (21958617/100000000) := by
  have ear6 := ear_mem_6 P key mark
  have h := DiskCovering.N25.Lower.B16.Plane.Endpoint.coupled P (DiskCovering.N25.Lower.B16.Plane.Endpoint.Selector.four 2) 7 (21958617/100000000) (390937/1000000) (by decide +kernel) (by decide +kernel) 6 ear6 false false
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.ear_eq] at h
  change (P.X 6+P.Y 6+(P.X 7+P.Y 7))+(((((5/2) : ℚ) : ℝ)*P.arc 6+(((1/2) : ℚ) : ℝ)*P.X 6)+((((5/2) : ℚ) : ℝ)*P.arc 0+(((1/2) : ℚ) : ℝ)*P.X 0))/2+((((21958617/100000000) : ℚ) : ℝ)-(((390937/1000000) : ℚ) : ℝ))*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 6 0≤(((21958617/100000000) : ℚ) : ℝ) at h
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.chord_swap P 6 0] at h
  rw [sameArc_eq P key mark] at h
  push_cast at h
  linarith only [h]

include key mark in
private theorem q1787 : ((4/5)*P.X 0 + (9/5)*P.X 6 + 1*P.Y 6 + 1*P.X 7 + 1*P.Y 7 + (5/4)*P.arc 6 + (5/4)*P.arc 7 + (-9313911/62500000)*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 6) ≤ (35093053/125000000) := by
  have ear6 := ear_mem_6 P key mark
  have h := DiskCovering.N25.Lower.B16.Plane.Endpoint.coupled P (DiskCovering.N25.Lower.B16.Plane.Endpoint.Selector.original 6) 6 (35093053/125000000) (429767/1000000) (by decide +kernel) (by decide +kernel) 6 ear6 false false
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.ear_eq] at h
  change (P.X 6+P.Y 6+(P.X 7+P.Y 7))+(((((5/2) : ℚ) : ℝ)*P.arc 6+(((8/5) : ℚ) : ℝ)*P.X 6)+((((5/2) : ℚ) : ℝ)*P.arc 0+(((8/5) : ℚ) : ℝ)*P.X 0))/2+((((35093053/125000000) : ℚ) : ℝ)-(((429767/1000000) : ℚ) : ℝ))*DiskCovering.N25.Lower.B16.Plane.Faces.chord P 6 0≤(((35093053/125000000) : ℚ) : ℝ) at h
  rw [DiskCovering.N25.Lower.B16.Plane.Faces.chord_swap P 6 0] at h
  rw [sameArc_eq P key mark] at h
  push_cast at h
  linarith only [h]

private theorem q1804 : (-1*P.X 0 + -1*P.Y 0 + -1*P.X 1 + -1*P.Y 1 + -1*P.X 2 + -1*P.Y 2 + -1*P.X 3 + -1*P.Y 3 + -1*P.X 4 + -1*P.Y 4 + -1*P.X 5 + -1*P.Y 5 + -1*P.X 6 + -1*P.Y 6 + -1*P.X 7 + -1*P.Y 7) ≤ -1 := by
  have hw := hw_sum P
  have h : -1*(P.X 0 + P.Y 0 + P.X 1 + P.Y 1 + P.X 2 + P.Y 2 + P.X 3 + P.Y 3 + P.X 4 + P.Y 4 + P.X 5 + P.Y 5 + P.X 6 + P.Y 6 + P.X 7 + P.Y 7)≤-1 := by
    linarith only [hw]
  linarith only [h]

def marks : Finset (Fin 16) := {0,4,6,8,10,12}

private theorem t0 : theta P marks 0=((5/12) + (-5/6)*P.X 0 + (-5/6)*P.Y 0 + (-5/6)*P.X 1 + (-5/6)*P.Y 1 + (-2/3)*P.X 2 + (-2/3)*P.Y 2 + (-1/2)*P.X 3 + (-1/2)*P.Y 3 + (-1/3)*P.X 4 + (-1/3)*P.Y 4 + (-1/6)*P.X 5 + (-1/6)*P.Y 5) := by
  have hcard : marks.card = 6 := by decide
  have hsum : ∀ f : Fin 16 → ℝ, ∑ j ∈ marks, f j = f 0 + f 4 + f 6 + f 8 + f 10 + f 12 := by intro f; simp [marks, add_assoc]
  simp only [theta,meanShift,hcard,hsum,turnSum]
  norm_num [Finset.sum_range_succ,half]
  simp only [show shellSlot 0 = (0 : Fin 8) by decide, show shellSlot 1 = (0 : Fin 8) by decide, show shellSlot 2 = (1 : Fin 8) by decide, show shellSlot 3 = (1 : Fin 8) by decide, show shellSlot 4 = (2 : Fin 8) by decide, show shellSlot 5 = (2 : Fin 8) by decide, show shellSlot 6 = (3 : Fin 8) by decide, show shellSlot 7 = (3 : Fin 8) by decide, show shellSlot 8 = (4 : Fin 8) by decide, show shellSlot 9 = (4 : Fin 8) by decide, show shellSlot 10 = (5 : Fin 8) by decide, show shellSlot 11 = (5 : Fin 8) by decide]
  ring

private theorem t1 : theta P marks 1=((5/12) + (1/6)*P.X 0 + (-5/6)*P.Y 0 + (-5/6)*P.X 1 + (-5/6)*P.Y 1 + (-2/3)*P.X 2 + (-2/3)*P.Y 2 + (-1/2)*P.X 3 + (-1/2)*P.Y 3 + (-1/3)*P.X 4 + (-1/3)*P.Y 4 + (-1/6)*P.X 5 + (-1/6)*P.Y 5) := by
  have step := theta_succ P marks 0
  have hh : half P 0=P.X 0 := by
    simp only [half]
    rw [show shellSlot 0 = (0 : Fin 8) by decide]
    norm_num
  rw [hh] at step
  linarith only [t0 P,step]

private theorem t2 : theta P marks 2=((5/12) + (1/6)*P.X 0 + (1/6)*P.Y 0 + (-5/6)*P.X 1 + (-5/6)*P.Y 1 + (-2/3)*P.X 2 + (-2/3)*P.Y 2 + (-1/2)*P.X 3 + (-1/2)*P.Y 3 + (-1/3)*P.X 4 + (-1/3)*P.Y 4 + (-1/6)*P.X 5 + (-1/6)*P.Y 5) := by
  have step := theta_succ P marks 1
  have hh : half P 1=P.Y 0 := by
    simp only [half]
    rw [show shellSlot 1 = (0 : Fin 8) by decide]
    norm_num
  rw [hh] at step
  linarith only [t1 P,step]

private theorem t3 : theta P marks 3=((5/12) + (1/6)*P.X 0 + (1/6)*P.Y 0 + (1/6)*P.X 1 + (-5/6)*P.Y 1 + (-2/3)*P.X 2 + (-2/3)*P.Y 2 + (-1/2)*P.X 3 + (-1/2)*P.Y 3 + (-1/3)*P.X 4 + (-1/3)*P.Y 4 + (-1/6)*P.X 5 + (-1/6)*P.Y 5) := by
  have step := theta_succ P marks 2
  have hh : half P 2=P.X 1 := by
    simp only [half]
    rw [show shellSlot 2 = (1 : Fin 8) by decide]
    norm_num
  rw [hh] at step
  linarith only [t2 P,step]

private theorem t4 : theta P marks 4=((5/12) + (1/6)*P.X 0 + (1/6)*P.Y 0 + (1/6)*P.X 1 + (1/6)*P.Y 1 + (-2/3)*P.X 2 + (-2/3)*P.Y 2 + (-1/2)*P.X 3 + (-1/2)*P.Y 3 + (-1/3)*P.X 4 + (-1/3)*P.Y 4 + (-1/6)*P.X 5 + (-1/6)*P.Y 5) := by
  have step := theta_succ P marks 3
  have hh : half P 3=P.Y 1 := by
    simp only [half]
    rw [show shellSlot 3 = (1 : Fin 8) by decide]
    norm_num
  rw [hh] at step
  linarith only [t3 P,step]

private theorem t5 : theta P marks 5=((5/12) + (1/6)*P.X 0 + (1/6)*P.Y 0 + (1/6)*P.X 1 + (1/6)*P.Y 1 + (1/3)*P.X 2 + (-2/3)*P.Y 2 + (-1/2)*P.X 3 + (-1/2)*P.Y 3 + (-1/3)*P.X 4 + (-1/3)*P.Y 4 + (-1/6)*P.X 5 + (-1/6)*P.Y 5) := by
  have step := theta_succ P marks 4
  have hh : half P 4=P.X 2 := by
    simp only [half]
    rw [show shellSlot 4 = (2 : Fin 8) by decide]
    norm_num
  rw [hh] at step
  linarith only [t4 P,step]

private theorem t6 : theta P marks 6=((5/12) + (1/6)*P.X 0 + (1/6)*P.Y 0 + (1/6)*P.X 1 + (1/6)*P.Y 1 + (1/3)*P.X 2 + (1/3)*P.Y 2 + (-1/2)*P.X 3 + (-1/2)*P.Y 3 + (-1/3)*P.X 4 + (-1/3)*P.Y 4 + (-1/6)*P.X 5 + (-1/6)*P.Y 5) := by
  have step := theta_succ P marks 5
  have hh : half P 5=P.Y 2 := by
    simp only [half]
    rw [show shellSlot 5 = (2 : Fin 8) by decide]
    norm_num
  rw [hh] at step
  linarith only [t5 P,step]

private theorem t7 : theta P marks 7=((5/12) + (1/6)*P.X 0 + (1/6)*P.Y 0 + (1/6)*P.X 1 + (1/6)*P.Y 1 + (1/3)*P.X 2 + (1/3)*P.Y 2 + (1/2)*P.X 3 + (-1/2)*P.Y 3 + (-1/3)*P.X 4 + (-1/3)*P.Y 4 + (-1/6)*P.X 5 + (-1/6)*P.Y 5) := by
  have step := theta_succ P marks 6
  have hh : half P 6=P.X 3 := by
    simp only [half]
    rw [show shellSlot 6 = (3 : Fin 8) by decide]
    norm_num
  rw [hh] at step
  linarith only [t6 P,step]

private theorem t8 : theta P marks 8=((5/12) + (1/6)*P.X 0 + (1/6)*P.Y 0 + (1/6)*P.X 1 + (1/6)*P.Y 1 + (1/3)*P.X 2 + (1/3)*P.Y 2 + (1/2)*P.X 3 + (1/2)*P.Y 3 + (-1/3)*P.X 4 + (-1/3)*P.Y 4 + (-1/6)*P.X 5 + (-1/6)*P.Y 5) := by
  have step := theta_succ P marks 7
  have hh : half P 7=P.Y 3 := by
    simp only [half]
    rw [show shellSlot 7 = (3 : Fin 8) by decide]
    norm_num
  rw [hh] at step
  linarith only [t7 P,step]

private theorem t9 : theta P marks 9=((5/12) + (1/6)*P.X 0 + (1/6)*P.Y 0 + (1/6)*P.X 1 + (1/6)*P.Y 1 + (1/3)*P.X 2 + (1/3)*P.Y 2 + (1/2)*P.X 3 + (1/2)*P.Y 3 + (2/3)*P.X 4 + (-1/3)*P.Y 4 + (-1/6)*P.X 5 + (-1/6)*P.Y 5) := by
  have step := theta_succ P marks 8
  have hh : half P 8=P.X 4 := by
    simp only [half]
    rw [show shellSlot 8 = (4 : Fin 8) by decide]
    norm_num
  rw [hh] at step
  linarith only [t8 P,step]

private theorem t10 : theta P marks 10=((5/12) + (1/6)*P.X 0 + (1/6)*P.Y 0 + (1/6)*P.X 1 + (1/6)*P.Y 1 + (1/3)*P.X 2 + (1/3)*P.Y 2 + (1/2)*P.X 3 + (1/2)*P.Y 3 + (2/3)*P.X 4 + (2/3)*P.Y 4 + (-1/6)*P.X 5 + (-1/6)*P.Y 5) := by
  have step := theta_succ P marks 9
  have hh : half P 9=P.Y 4 := by
    simp only [half]
    rw [show shellSlot 9 = (4 : Fin 8) by decide]
    norm_num
  rw [hh] at step
  linarith only [t9 P,step]

private theorem t11 : theta P marks 11=((5/12) + (1/6)*P.X 0 + (1/6)*P.Y 0 + (1/6)*P.X 1 + (1/6)*P.Y 1 + (1/3)*P.X 2 + (1/3)*P.Y 2 + (1/2)*P.X 3 + (1/2)*P.Y 3 + (2/3)*P.X 4 + (2/3)*P.Y 4 + (5/6)*P.X 5 + (-1/6)*P.Y 5) := by
  have step := theta_succ P marks 10
  have hh : half P 10=P.X 5 := by
    simp only [half]
    rw [show shellSlot 10 = (5 : Fin 8) by decide]
    norm_num
  rw [hh] at step
  linarith only [t10 P,step]

private theorem t12 : theta P marks 12=((5/12) + (1/6)*P.X 0 + (1/6)*P.Y 0 + (1/6)*P.X 1 + (1/6)*P.Y 1 + (1/3)*P.X 2 + (1/3)*P.Y 2 + (1/2)*P.X 3 + (1/2)*P.Y 3 + (2/3)*P.X 4 + (2/3)*P.Y 4 + (5/6)*P.X 5 + (5/6)*P.Y 5) := by
  have step := theta_succ P marks 11
  have hh : half P 11=P.Y 5 := by
    simp only [half]
    rw [show shellSlot 11 = (5 : Fin 8) by decide]
    norm_num
  rw [hh] at step
  linarith only [t11 P,step]

private theorem t13 : theta P marks 13=((5/12) + (1/6)*P.X 0 + (1/6)*P.Y 0 + (1/6)*P.X 1 + (1/6)*P.Y 1 + (1/3)*P.X 2 + (1/3)*P.Y 2 + (1/2)*P.X 3 + (1/2)*P.Y 3 + (2/3)*P.X 4 + (2/3)*P.Y 4 + (5/6)*P.X 5 + (5/6)*P.Y 5 + 1*P.X 6) := by
  have step := theta_succ P marks 12
  have hh : half P 12=P.X 6 := by
    simp only [half]
    rw [show shellSlot 12 = (6 : Fin 8) by decide]
    norm_num
  rw [hh] at step
  linarith only [t12 P,step]

private theorem t14 : theta P marks 14=((5/12) + (1/6)*P.X 0 + (1/6)*P.Y 0 + (1/6)*P.X 1 + (1/6)*P.Y 1 + (1/3)*P.X 2 + (1/3)*P.Y 2 + (1/2)*P.X 3 + (1/2)*P.Y 3 + (2/3)*P.X 4 + (2/3)*P.Y 4 + (5/6)*P.X 5 + (5/6)*P.Y 5 + 1*P.X 6 + 1*P.Y 6) := by
  have step := theta_succ P marks 13
  have hh : half P 13=P.Y 6 := by
    simp only [half]
    rw [show shellSlot 13 = (6 : Fin 8) by decide]
    norm_num
  rw [hh] at step
  linarith only [t13 P,step]

private theorem t15 : theta P marks 15=((5/12) + (1/6)*P.X 0 + (1/6)*P.Y 0 + (1/6)*P.X 1 + (1/6)*P.Y 1 + (1/3)*P.X 2 + (1/3)*P.Y 2 + (1/2)*P.X 3 + (1/2)*P.Y 3 + (2/3)*P.X 4 + (2/3)*P.Y 4 + (5/6)*P.X 5 + (5/6)*P.Y 5 + 1*P.X 6 + 1*P.Y 6 + 1*P.X 7) := by
  have step := theta_succ P marks 14
  have hh : half P 14=P.X 7 := by
    simp only [half]
    rw [show shellSlot 14 = (7 : Fin 8) by decide]
    norm_num
  rw [hh] at step
  linarith only [t14 P,step]

private theorem lower0 : -P.X 0≤(1/12) := by linarith only [(P.half_box 0).1]

private theorem upper1 : P.Y 0≤(1/12) := by linarith only [(P.half_box 0).2.2.2]

private theorem upper2 : P.X 1≤(1/12) := by linarith only [(P.half_box 1).2.1]

private theorem lower3 : -P.Y 1≤(1/12) := by linarith only [(P.half_box 1).2.2.1]

private theorem lower4 : -P.X 2≤(1/12) := by linarith only [(P.half_box 2).1]

private theorem lower5 : -P.Y 2≤(1/12) := by linarith only [(P.half_box 2).2.2.1]

private theorem upper8 : P.X 4≤(1/12) := by linarith only [(P.half_box 4).2.1]

private theorem upper9 : P.Y 4≤(1/12) := by linarith only [(P.half_box 4).2.2.2]

private theorem upper10 : P.X 5≤(1/12) := by linarith only [(P.half_box 5).2.1]

private theorem upper11 : P.Y 5≤(1/12) := by linarith only [(P.half_box 5).2.2.2]

private theorem lower16 : -P.arc 1≤0 := by linarith only [(P.arc_box 1).1]

private theorem lower17 : -P.arc 2≤0 := by linarith only [(P.arc_box 2).1]

private theorem lower18 : -P.arc 3≤0 := by linarith only [(P.arc_box 3).1]

private theorem lower19 : -P.arc 4≤0 := by linarith only [(P.arc_box 4).1]

private theorem upper21 : P.arc 6≤(192169/2500000) := by linarith only [(P.arc_box 6).2]

private theorem lower22 : -P.arc 7≤0 := by linarith only [(P.arc_box 7).1]

include key in
private theorem lower25 : -DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2≤0 := by linarith only [(tri_0_2 P key).2.1]

include key in
private theorem lower27 : -DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 6≤0 := by linarith only [(tri_0_6 P key).2.1]

include key in
private theorem lower33 : -DiskCovering.N25.Lower.B16.Plane.Faces.chord P 2 3≤0 := by linarith only [(tri_2_3 P key).2.1]

include key in
private theorem lower35 : -DiskCovering.N25.Lower.B16.Plane.Faces.chord P 3 4≤0 := by linarith only [(tri_3_4 P key).2.1]

include key in
private theorem lower37 : -DiskCovering.N25.Lower.B16.Plane.Faces.chord P 4 5≤0 := by linarith only [(tri_4_5 P key).2.1]

include key in
private theorem lower39 : -DiskCovering.N25.Lower.B16.Plane.Faces.chord P 5 6≤0 := by linarith only [(tri_5_6 P key).2.1]

private theorem lower1 : -P.Y 0≤(1/12) := by linarith only [(P.half_box 0).2.2.1]

private theorem lower2 : -P.X 1≤(1/12) := by linarith only [(P.half_box 1).1]

private theorem upper4 : P.X 2≤(1/12) := by linarith only [(P.half_box 2).2.1]

private theorem upper5 : P.Y 2≤(1/12) := by linarith only [(P.half_box 2).2.2.2]

private theorem lower8 : -P.X 4≤(1/12) := by linarith only [(P.half_box 4).1]

private theorem lower9 : -P.Y 4≤(1/12) := by linarith only [(P.half_box 4).2.2.1]

private theorem lower10 : -P.X 5≤(1/12) := by linarith only [(P.half_box 5).1]

private theorem lower11 : -P.Y 5≤(1/12) := by linarith only [(P.half_box 5).2.2.1]

private theorem lower12 : -P.X 6≤(1/12) := by linarith only [(P.half_box 6).1]

private theorem lower15 : -P.Y 7≤(1/12) := by linarith only [(P.half_box 7).2.2.1]

private theorem upper16 : P.arc 1≤(192169/2500000) := by linarith only [(P.arc_box 1).2]

private theorem lower20 : -P.arc 5≤0 := by linarith only [(P.arc_box 5).1]

private theorem lower21 : -P.arc 6≤0 := by linarith only [(P.arc_box 6).1]

private theorem upper0 : P.X 0≤(1/12) := by linarith only [(P.half_box 0).2.1]

private theorem upper3 : P.Y 1≤(1/12) := by linarith only [(P.half_box 1).2.2.2]

private theorem upper15 : P.Y 7≤(1/12) := by linarith only [(P.half_box 7).2.2.2]

private theorem upper20 : P.arc 5≤(192169/2500000) := by linarith only [(P.arc_box 5).2]

private theorem upper7 : P.Y 3≤(1/12) := by linarith only [(P.half_box 3).2.2.2]

private theorem upper12 : P.X 6≤(1/12) := by linarith only [(P.half_box 6).2.1]

private theorem upper13 : P.Y 6≤(1/12) := by linarith only [(P.half_box 6).2.2.2]

private theorem upper14 : P.X 7≤(1/12) := by linarith only [(P.half_box 7).2.1]

private theorem upper17 : P.arc 2≤(192169/2500000) := by linarith only [(P.arc_box 2).2]

private theorem upper18 : P.arc 3≤(192169/2500000) := by linarith only [(P.arc_box 3).2]

private theorem upper19 : P.arc 4≤(192169/2500000) := by linarith only [(P.arc_box 4).2]

private theorem upper22 : P.arc 7≤(192169/2500000) := by linarith only [(P.arc_box 7).2]

include key in
private theorem upper25 : DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 2≤1 := by linarith only [(tri_0_2 P key).2.2]

include key in
private theorem upper27 : DiskCovering.N25.Lower.B16.Plane.Faces.chord P 0 6≤1 := by linarith only [(tri_0_6 P key).2.2]

include key in
private theorem upper33 : DiskCovering.N25.Lower.B16.Plane.Faces.chord P 2 3≤1 := by linarith only [(tri_2_3 P key).2.2]

include key in
private theorem upper35 : DiskCovering.N25.Lower.B16.Plane.Faces.chord P 3 4≤1 := by linarith only [(tri_3_4 P key).2.2]

include key in
private theorem upper37 : DiskCovering.N25.Lower.B16.Plane.Faces.chord P 4 5≤1 := by linarith only [(tri_4_5 P key).2.2]

include key in
private theorem upper39 : DiskCovering.N25.Lower.B16.Plane.Faces.chord P 5 6≤1 := by linarith only [(tri_5_6 P key).2.2]

private theorem upper6 : P.X 3≤(1/12) := by linarith only [(P.half_box 3).2.1]

private theorem lower36 : -DiskCovering.N25.Lower.B16.Plane.Faces.angle P 3 4≤0 := by linarith only [(DiskCovering.N25.Lower.B16.Plane.Faces.angle_box P 3 4).1]

private theorem lower7 : -P.Y 3≤(1/12) := by linarith only [(P.half_box 3).2.2.1]

private theorem lower6 : -P.X 3≤(1/12) := by linarith only [(P.half_box 3).1]

private theorem lower38 : -DiskCovering.N25.Lower.B16.Plane.Faces.angle P 4 5≤0 := by linarith only [(DiskCovering.N25.Lower.B16.Plane.Faces.angle_box P 4 5).1]

include key mark in
private theorem cap0 : (-3387/100000)≤theta P marks 0 := by
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q0 P key mark) (by norm_num : (0 : ℝ) ≤ (214469/1000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (q17 P key mark) (by norm_num : (0 : ℝ) ≤ (3033851/10000000)))
      (mul_le_mul_of_nonneg_left (q19 P key mark) (by norm_num : (0 : ℝ) ≤ (171267/1250000)))))
      (add_le_add (mul_le_mul_of_nonneg_left (q35 P) (by norm_num : (0 : ℝ) ≤ (4403987/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (q51 P) (by norm_num : (0 : ℝ) ≤ (419581/5000000)))
      (mul_le_mul_of_nonneg_left (q67 P) (by norm_num : (0 : ℝ) ≤ (50971/500000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q69 P) (by norm_num : (0 : ℝ) ≤ (4552633/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (q83 P) (by norm_num : (0 : ℝ) ≤ (1594203/2500000)))
      (mul_le_mul_of_nonneg_left (q101 P) (by norm_num : (0 : ℝ) ≤ (942029/2000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q117 P) (by norm_num : (0 : ℝ) ≤ (942029/2000000)))
      (mul_le_mul_of_nonneg_left (q135 P) (by norm_num : (0 : ℝ) ≤ (1521739/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q151 P) (by norm_num : (0 : ℝ) ≤ (1521739/5000000)))
      (mul_le_mul_of_nonneg_left (q169 P) (by norm_num : (0 : ℝ) ≤ (444683/10000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q171 P) (by norm_num : (0 : ℝ) ≤ (100887/1250000)))
      (add_le_add (mul_le_mul_of_nonneg_left (q185 P) (by norm_num : (0 : ℝ) ≤ (38043/312500)))
      (mul_le_mul_of_nonneg_left (q558 P key) (by norm_num : (0 : ℝ) ≤ (18823/10000000)))))
      (add_le_add (mul_le_mul_of_nonneg_left (q561 P key) (by norm_num : (0 : ℝ) ≤ (18823/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (q583 P key) (by norm_num : (0 : ℝ) ≤ (18823/10000000)))
      (mul_le_mul_of_nonneg_left (q590 P key) (by norm_num : (0 : ℝ) ≤ (18823/10000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q597 P key) (by norm_num : (0 : ℝ) ≤ (18823/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (q605 P key) (by norm_num : (0 : ℝ) ≤ (18823/10000000)))
      (mul_le_mul_of_nonneg_left (q617 P key mark) (by norm_num : (0 : ℝ) ≤ (18823/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q740 P) (by norm_num : (0 : ℝ) ≤ (332859/10000000)))
      (mul_le_mul_of_nonneg_left (q804 P) (by norm_num : (0 : ℝ) ≤ (332859/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q860 P) (by norm_num : (0 : ℝ) ≤ (332859/10000000)))
      (mul_le_mul_of_nonneg_left (q940 P) (by norm_num : (0 : ℝ) ≤ (457891/10000000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q1230 P key mark) (by norm_num : (0 : ℝ) ≤ (3240751/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (q1272 P key mark) (by norm_num : (0 : ℝ) ≤ (294971/5000000)))
      (mul_le_mul_of_nonneg_left (q1608 P key mark) (by norm_num : (0 : ℝ) ≤ (141657/10000000)))))
      (add_le_add (mul_le_mul_of_nonneg_left (q1691 P key mark) (by norm_num : (0 : ℝ) ≤ (10751/2500000)))
      (add_le_add (mul_le_mul_of_nonneg_left (q1804 P) (by norm_num : (0 : ℝ) ≤ (10751/2500000)))
      (mul_le_mul_of_nonneg_left (lower0 P) (by norm_num : (0 : ℝ) ≤ (13/150000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper1 P) (by norm_num : (0 : ℝ) ≤ (1/30000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (upper2 P) (by norm_num : (0 : ℝ) ≤ (1/30000000)))
      (mul_le_mul_of_nonneg_left (lower3 P) (by norm_num : (0 : ℝ) ≤ (23/300000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower4 P) (by norm_num : (0 : ℝ) ≤ (7/300000000)))
      (mul_le_mul_of_nonneg_left (lower5 P) (by norm_num : (0 : ℝ) ≤ (1/30000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper8 P) (by norm_num : (0 : ℝ) ≤ (1/30000000)))
      (mul_le_mul_of_nonneg_left (upper9 P) (by norm_num : (0 : ℝ) ≤ (1/30000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper10 P) (by norm_num : (0 : ℝ) ≤ (1/15000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (upper11 P) (by norm_num : (0 : ℝ) ≤ (7/150000000)))
      (mul_le_mul_of_nonneg_left (lower16 P) (by norm_num : (0 : ℝ) ≤ (1/25000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower17 P) (by norm_num : (0 : ℝ) ≤ (19/500000000)))
      (mul_le_mul_of_nonneg_left (lower18 P) (by norm_num : (0 : ℝ) ≤ (1/25000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower19 P) (by norm_num : (0 : ℝ) ≤ (1/50000000)))
      (mul_le_mul_of_nonneg_left (upper21 P) (by norm_num : (0 : ℝ) ≤ (214469/1000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower22 P) (by norm_num : (0 : ℝ) ≤ (3/50000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (lower25 P key) (by norm_num : (0 : ℝ) ≤ (139960031/5000000000000000)))
      (mul_le_mul_of_nonneg_left (lower27 P key) (by norm_num : (0 : ℝ) ≤ (637431/125000000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower33 P key) (by norm_num : (0 : ℝ) ≤ (33167/2500000000000)))
      (mul_le_mul_of_nonneg_left (lower35 P key) (by norm_num : (0 : ℝ) ≤ (33167/2500000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower37 P key) (by norm_num : (0 : ℝ) ≤ (33167/2500000000000)))
      (mul_le_mul_of_nonneg_left (lower39 P key) (by norm_num : (0 : ℝ) ≤ (40257/2000000000000)))))))))
  have th := t0 P
  linarith only [prices,th]

include key mark in
private theorem cap1 : theta P marks 0≤(3387/100000) := by
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q0 P key mark) (by norm_num : (0 : ℝ) ≤ (214469/1000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (q73 P) (by norm_num : (0 : ℝ) ≤ (38043/312500)))
      (mul_le_mul_of_nonneg_left (q89 P) (by norm_num : (0 : ℝ) ≤ (444683/10000000)))))
      (add_le_add (mul_le_mul_of_nonneg_left (q91 P) (by norm_num : (0 : ℝ) ≤ (100887/1250000)))
      (add_le_add (mul_le_mul_of_nonneg_left (q103 P) (by norm_num : (0 : ℝ) ≤ (1521739/5000000)))
      (mul_le_mul_of_nonneg_left (q119 P) (by norm_num : (0 : ℝ) ≤ (1521739/5000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q133 P) (by norm_num : (0 : ℝ) ≤ (942029/2000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (q149 P) (by norm_num : (0 : ℝ) ≤ (942029/2000000)))
      (mul_le_mul_of_nonneg_left (q163 P) (by norm_num : (0 : ℝ) ≤ (1594203/2500000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q179 P) (by norm_num : (0 : ℝ) ≤ (50971/500000)))
      (mul_le_mul_of_nonneg_left (q181 P) (by norm_num : (0 : ℝ) ≤ (4552633/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q195 P) (by norm_num : (0 : ℝ) ≤ (419581/5000000)))
      (mul_le_mul_of_nonneg_left (q211 P) (by norm_num : (0 : ℝ) ≤ (4403987/10000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q225 P) (by norm_num : (0 : ℝ) ≤ (3033851/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (q227 P) (by norm_num : (0 : ℝ) ≤ (171267/1250000)))
      (mul_le_mul_of_nonneg_left (q554 P key) (by norm_num : (0 : ℝ) ≤ (18823/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q565 P key) (by norm_num : (0 : ℝ) ≤ (18823/10000000)))
      (mul_le_mul_of_nonneg_left (q584 P key) (by norm_num : (0 : ℝ) ≤ (18823/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q590 P key) (by norm_num : (0 : ℝ) ≤ (18823/10000000)))
      (mul_le_mul_of_nonneg_left (q597 P key) (by norm_num : (0 : ℝ) ≤ (18823/10000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q604 P key) (by norm_num : (0 : ℝ) ≤ (18823/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (q617 P key mark) (by norm_num : (0 : ℝ) ≤ (18823/10000000)))
      (mul_le_mul_of_nonneg_left (q772 P) (by norm_num : (0 : ℝ) ≤ (457891/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q804 P) (by norm_num : (0 : ℝ) ≤ (332859/10000000)))
      (mul_le_mul_of_nonneg_left (q860 P) (by norm_num : (0 : ℝ) ≤ (332859/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q908 P) (by norm_num : (0 : ℝ) ≤ (332859/10000000)))
      (mul_le_mul_of_nonneg_left (q1314 P key mark) (by norm_num : (0 : ℝ) ≤ (731599/10000000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q1398 P key mark) (by norm_num : (0 : ℝ) ≤ (1549547/5000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (q1523 P key mark) (by norm_num : (0 : ℝ) ≤ (10751/2500000)))
      (mul_le_mul_of_nonneg_left (q1734 P key mark) (by norm_num : (0 : ℝ) ≤ (141657/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q1804 P) (by norm_num : (0 : ℝ) ≤ (8376337/10000000)))
      (mul_le_mul_of_nonneg_left (lower0 P) (by norm_num : (0 : ℝ) ≤ (1/30000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower1 P) (by norm_num : (0 : ℝ) ≤ (1/30000000)))
      (mul_le_mul_of_nonneg_left (lower2 P) (by norm_num : (0 : ℝ) ≤ (1/30000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower3 P) (by norm_num : (0 : ℝ) ≤ (1/30000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (upper4 P) (by norm_num : (0 : ℝ) ≤ (1/75000000)))
      (mul_le_mul_of_nonneg_left (upper5 P) (by norm_num : (0 : ℝ) ≤ (1/30000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower8 P) (by norm_num : (0 : ℝ) ≤ (1/30000000)))
      (mul_le_mul_of_nonneg_left (lower9 P) (by norm_num : (0 : ℝ) ≤ (1/30000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower10 P) (by norm_num : (0 : ℝ) ≤ (1/15000000)))
      (mul_le_mul_of_nonneg_left (lower11 P) (by norm_num : (0 : ℝ) ≤ (17/300000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower12 P) (by norm_num : (0 : ℝ) ≤ (11/100000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (lower15 P) (by norm_num : (0 : ℝ) ≤ (3/25000000)))
      (mul_le_mul_of_nonneg_left (upper16 P) (by norm_num : (0 : ℝ) ≤ (214469/1000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower18 P) (by norm_num : (0 : ℝ) ≤ (1/50000000)))
      (mul_le_mul_of_nonneg_left (lower19 P) (by norm_num : (0 : ℝ) ≤ (1/25000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower20 P) (by norm_num : (0 : ℝ) ≤ (19/500000000)))
      (mul_le_mul_of_nonneg_left (lower21 P) (by norm_num : (0 : ℝ) ≤ (1/25000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower22 P) (by norm_num : (0 : ℝ) ≤ (3/50000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (lower25 P key) (by norm_num : (0 : ℝ) ≤ (637431/125000000000000)))
      (mul_le_mul_of_nonneg_left (lower27 P key) (by norm_num : (0 : ℝ) ≤ (139960031/5000000000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower33 P key) (by norm_num : (0 : ℝ) ≤ (40257/2000000000000)))
      (mul_le_mul_of_nonneg_left (lower35 P key) (by norm_num : (0 : ℝ) ≤ (33167/2500000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower37 P key) (by norm_num : (0 : ℝ) ≤ (33167/2500000000000)))
      (mul_le_mul_of_nonneg_left (lower39 P key) (by norm_num : (0 : ℝ) ≤ (33167/2500000000000)))))))))
  have th := t0 P
  linarith only [prices,th]

include key mark in
private theorem cap2 : (-931/100000)≤theta P marks 1 := by
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q0 P key mark) (by norm_num : (0 : ℝ) ≤ (2812083/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (q19 P key mark) (by norm_num : (0 : ℝ) ≤ (1186179/2500000)))
      (mul_le_mul_of_nonneg_left (q21 P key mark) (by norm_num : (0 : ℝ) ≤ (1313821/2500000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q35 P) (by norm_num : (0 : ℝ) ≤ (4149321/10000000)))
      (mul_le_mul_of_nonneg_left (q37 P) (by norm_num : (0 : ℝ) ≤ (5850679/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q51 P) (by norm_num : (0 : ℝ) ≤ (9524719/10000000)))
      (mul_le_mul_of_nonneg_left (q69 P) (by norm_num : (0 : ℝ) ≤ (1223043/2000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q83 P) (by norm_num : (0 : ℝ) ≤ (3807773/10000000)))
      (mul_le_mul_of_nonneg_left (q85 P) (by norm_num : (0 : ℝ) ≤ (2307443/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q101 P) (by norm_num : (0 : ℝ) ≤ (5117941/10000000)))
      (mul_le_mul_of_nonneg_left (q117 P) (by norm_num : (0 : ℝ) ≤ (5117941/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q133 P) (by norm_num : (0 : ℝ) ≤ (717/625000)))
      (mul_le_mul_of_nonneg_left (q135 P) (by norm_num : (0 : ℝ) ≤ (277041/1000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q149 P) (by norm_num : (0 : ℝ) ≤ (1390941/5000000)))
      (mul_le_mul_of_nonneg_left (q167 P) (by norm_num : (0 : ℝ) ≤ (119717/10000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q183 P) (by norm_num : (0 : ℝ) ≤ (119717/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (q205 P) (by norm_num : (0 : ℝ) ≤ (475281/10000000)))
      (mul_le_mul_of_nonneg_left (q221 P) (by norm_num : (0 : ℝ) ≤ (98067/1250000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q223 P) (by norm_num : (0 : ℝ) ≤ (206141/5000000)))
      (mul_le_mul_of_nonneg_left (q229 P) (by norm_num : (0 : ℝ) ≤ (598409/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q555 P key) (by norm_num : (0 : ℝ) ≤ (29973/2000000)))
      (mul_le_mul_of_nonneg_left (q564 P key) (by norm_num : (0 : ℝ) ≤ (29973/2000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q583 P key) (by norm_num : (0 : ℝ) ≤ (29973/2000000)))
      (mul_le_mul_of_nonneg_left (q590 P key) (by norm_num : (0 : ℝ) ≤ (29973/2000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q597 P key) (by norm_num : (0 : ℝ) ≤ (29973/2000000)))
      (mul_le_mul_of_nonneg_left (q605 P key) (by norm_num : (0 : ℝ) ≤ (29973/2000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q617 P key mark) (by norm_num : (0 : ℝ) ≤ (29973/2000000)))
      (mul_le_mul_of_nonneg_left (q740 P) (by norm_num : (0 : ℝ) ≤ (2650191/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q796 P) (by norm_num : (0 : ℝ) ≤ (655703/5000000)))
      (mul_le_mul_of_nonneg_left (q805 P) (by norm_num : (0 : ℝ) ≤ (669393/10000000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q860 P) (by norm_num : (0 : ℝ) ≤ (2650191/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (q924 P) (by norm_num : (0 : ℝ) ≤ (3645689/10000000)))
      (mul_le_mul_of_nonneg_left (q1482 P key mark) (by norm_num : (0 : ℝ) ≤ (432073/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q1739 P key mark) (by norm_num : (0 : ℝ) ≤ (450961/5000000)))
      (mul_le_mul_of_nonneg_left (q1804 P) (by norm_num : (0 : ℝ) ≤ (104937/500000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper0 P) (by norm_num : (0 : ℝ) ≤ (1/30000000)))
      (mul_le_mul_of_nonneg_left (upper1 P) (by norm_num : (0 : ℝ) ≤ (1/30000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper2 P) (by norm_num : (0 : ℝ) ≤ (1/30000000)))
      (mul_le_mul_of_nonneg_left (upper3 P) (by norm_num : (0 : ℝ) ≤ (31/300000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper4 P) (by norm_num : (0 : ℝ) ≤ (1/15000000)))
      (mul_le_mul_of_nonneg_left (lower5 P) (by norm_num : (0 : ℝ) ≤ (1/30000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper8 P) (by norm_num : (0 : ℝ) ≤ (1/30000000)))
      (mul_le_mul_of_nonneg_left (upper9 P) (by norm_num : (0 : ℝ) ≤ (1/30000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper10 P) (by norm_num : (0 : ℝ) ≤ (1/15000000)))
      (mul_le_mul_of_nonneg_left (upper11 P) (by norm_num : (0 : ℝ) ≤ (1/15000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower12 P) (by norm_num : (0 : ℝ) ≤ (3/50000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (upper15 P) (by norm_num : (0 : ℝ) ≤ (1/100000000)))
      (mul_le_mul_of_nonneg_left (lower16 P) (by norm_num : (0 : ℝ) ≤ (9/1000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower17 P) (by norm_num : (0 : ℝ) ≤ (23/1000000000)))
      (mul_le_mul_of_nonneg_left (lower18 P) (by norm_num : (0 : ℝ) ≤ (11/500000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower19 P) (by norm_num : (0 : ℝ) ≤ (9/1000000000)))
      (mul_le_mul_of_nonneg_left (upper20 P) (by norm_num : (0 : ℝ) ≤ (1/50000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower21 P) (by norm_num : (0 : ℝ) ≤ (3/50000000)))
      (mul_le_mul_of_nonneg_left (lower22 P) (by norm_num : (0 : ℝ) ≤ (11/500000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower25 P key) (by norm_num : (0 : ℝ) ≤ (49667059/5000000000000000)))
      (mul_le_mul_of_nonneg_left (lower27 P key) (by norm_num : (0 : ℝ) ≤ (107263/25000000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower33 P key) (by norm_num : (0 : ℝ) ≤ (2517/500000000000)))
      (mul_le_mul_of_nonneg_left (lower35 P key) (by norm_num : (0 : ℝ) ≤ (1017/500000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower37 P key) (by norm_num : (0 : ℝ) ≤ (2517/500000000000)))
      (mul_le_mul_of_nonneg_left (lower39 P key) (by norm_num : (0 : ℝ) ≤ (2307/400000000000)))))))))
  have th := t1 P
  linarith only [prices,th]

include key mark in
private theorem cap3 : theta P marks 1≤(3871/50000) := by
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q0 P key mark) (by norm_num : (0 : ℝ) ≤ (946729/5000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (q89 P) (by norm_num : (0 : ℝ) ≤ (42947/2000000)))
      (mul_le_mul_of_nonneg_left (q103 P) (by norm_num : (0 : ℝ) ≤ (1165587/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q117 P) (by norm_num : (0 : ℝ) ≤ (1917313/10000000)))
      (mul_le_mul_of_nonneg_left (q119 P) (by norm_num : (0 : ℝ) ≤ (20693/500000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q131 P) (by norm_num : (0 : ℝ) ≤ (386263/5000000)))
      (mul_le_mul_of_nonneg_left (q133 P) (by norm_num : (0 : ℝ) ≤ (645063/2000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q149 P) (by norm_num : (0 : ℝ) ≤ (49973/125000)))
      (add_le_add (mul_le_mul_of_nonneg_left (q163 P) (by norm_num : (0 : ℝ) ≤ (3131597/5000000)))
      (mul_le_mul_of_nonneg_left (q217 P) (by norm_num : (0 : ℝ) ≤ (1983623/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q225 P) (by norm_num : (0 : ℝ) ≤ (1983623/10000000)))
      (mul_le_mul_of_nonneg_left (q273 P key mark) (by norm_num : (0 : ℝ) ≤ (440259/2500000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q469 P key mark) (by norm_num : (0 : ℝ) ≤ (1698503/10000000)))
      (mul_le_mul_of_nonneg_left (q555 P key) (by norm_num : (0 : ℝ) ≤ (6771/1000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q565 P key) (by norm_num : (0 : ℝ) ≤ (6771/1000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (q584 P key) (by norm_num : (0 : ℝ) ≤ (6771/1000000)))
      (mul_le_mul_of_nonneg_left (q590 P key) (by norm_num : (0 : ℝ) ≤ (6771/1000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q597 P key) (by norm_num : (0 : ℝ) ≤ (6771/1000000)))
      (mul_le_mul_of_nonneg_left (q604 P key) (by norm_num : (0 : ℝ) ≤ (6771/1000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q617 P key mark) (by norm_num : (0 : ℝ) ≤ (6771/1000000)))
      (mul_le_mul_of_nonneg_left (q764 P) (by norm_num : (0 : ℝ) ≤ (1564467/10000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q772 P) (by norm_num : (0 : ℝ) ≤ (41339/5000000)))
      (mul_le_mul_of_nonneg_left (q804 P) (by norm_num : (0 : ℝ) ≤ (1197373/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q852 P) (by norm_num : (0 : ℝ) ≤ (1197373/10000000)))
      (mul_le_mul_of_nonneg_left (q909 P) (by norm_num : (0 : ℝ) ≤ (598687/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q1351 P key mark) (by norm_num : (0 : ℝ) ≤ (2557673/10000000)))
      (mul_le_mul_of_nonneg_left (q1440 P key mark) (by norm_num : (0 : ℝ) ≤ (901647/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q1608 P key mark) (by norm_num : (0 : ℝ) ≤ (195213/10000000)))
      (mul_le_mul_of_nonneg_left (q1645 P key mark) (by norm_num : (0 : ℝ) ≤ (148391/10000000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q1687 P key mark) (by norm_num : (0 : ℝ) ≤ (168531/5000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (q1804 P) (by norm_num : (0 : ℝ) ≤ (8528547/10000000)))
      (mul_le_mul_of_nonneg_left (upper0 P) (by norm_num : (0 : ℝ) ≤ (11/75000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper1 P) (by norm_num : (0 : ℝ) ≤ (1/15000000)))
      (mul_le_mul_of_nonneg_left (upper2 P) (by norm_num : (0 : ℝ) ≤ (1/15000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper3 P) (by norm_num : (0 : ℝ) ≤ (1/15000000)))
      (mul_le_mul_of_nonneg_left (upper4 P) (by norm_num : (0 : ℝ) ≤ (31/300000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper5 P) (by norm_num : (0 : ℝ) ≤ (1/30000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (upper7 P) (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (mul_le_mul_of_nonneg_left (lower8 P) (by norm_num : (0 : ℝ) ≤ (1/30000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper9 P) (by norm_num : (0 : ℝ) ≤ (1/15000000)))
      (mul_le_mul_of_nonneg_left (lower10 P) (by norm_num : (0 : ℝ) ≤ (1/15000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper11 P) (by norm_num : (0 : ℝ) ≤ (1/7500000)))
      (mul_le_mul_of_nonneg_left (upper12 P) (by norm_num : (0 : ℝ) ≤ (3/50000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper13 P) (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (upper14 P) (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (mul_le_mul_of_nonneg_left (upper15 P) (by norm_num : (0 : ℝ) ≤ (3/20000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper16 P) (by norm_num : (0 : ℝ) ≤ (946729/5000000)))
      (mul_le_mul_of_nonneg_left (lower18 P) (by norm_num : (0 : ℝ) ≤ (7/250000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower19 P) (by norm_num : (0 : ℝ) ≤ (1/25000000)))
      (mul_le_mul_of_nonneg_left (lower20 P) (by norm_num : (0 : ℝ) ≤ (7/250000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower21 P) (by norm_num : (0 : ℝ) ≤ (1/20000000)))
      (mul_le_mul_of_nonneg_left (lower22 P) (by norm_num : (0 : ℝ) ≤ (22326263/1000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower25 P key) (by norm_num : (0 : ℝ) ≤ (63317679/5000000000000000)))
      (mul_le_mul_of_nonneg_left (lower27 P key) (by norm_num : (0 : ℝ) ≤ (141447/5000000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower33 P key) (by norm_num : (0 : ℝ) ≤ (1389/200000000000)))
      (mul_le_mul_of_nonneg_left (lower35 P key) (by norm_num : (0 : ℝ) ≤ (1209/250000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower37 P key) (by norm_num : (0 : ℝ) ≤ (1209/250000000000)))
      (mul_le_mul_of_nonneg_left (lower39 P key) (by norm_num : (0 : ℝ) ≤ (459/250000000000)))))))))
  have th := t1 P
  linarith only [prices,th]

include key mark in
private theorem cap4 : (6261/100000)≤theta P marks 2 := by
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q0 P key mark) (by norm_num : (0 : ℝ) ≤ (1295417/5000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (q35 P) (by norm_num : (0 : ℝ) ≤ 1))
      (mul_le_mul_of_nonneg_left (q51 P) (by norm_num : (0 : ℝ) ≤ (9386147/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q67 P) (by norm_num : (0 : ℝ) ≤ (21509/400000)))
      (mul_le_mul_of_nonneg_left (q69 P) (by norm_num : (0 : ℝ) ≤ (5392817/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q83 P) (by norm_num : (0 : ℝ) ≤ (5946043/10000000)))
      (mul_le_mul_of_nonneg_left (q101 P) (by norm_num : (0 : ℝ) ≤ (267461/625000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q117 P) (by norm_num : (0 : ℝ) ≤ (267461/625000)))
      (add_le_add (mul_le_mul_of_nonneg_left (q133 P) (by norm_num : (0 : ℝ) ≤ (3781407/10000000)))
      (mul_le_mul_of_nonneg_left (q149 P) (by norm_num : (0 : ℝ) ≤ (3781407/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q167 P) (by norm_num : (0 : ℝ) ≤ (946043/10000000)))
      (mul_le_mul_of_nonneg_left (q183 P) (by norm_num : (0 : ℝ) ≤ (946043/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q201 P) (by norm_num : (0 : ℝ) ≤ (314677/5000000)))
      (mul_le_mul_of_nonneg_left (q217 P) (by norm_num : (0 : ℝ) ≤ (343729/5000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q219 P) (by norm_num : (0 : ℝ) ≤ (274949/5000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (q231 P) (by norm_num : (0 : ℝ) ≤ (309339/2500000)))
      (mul_le_mul_of_nonneg_left (q556 P key) (by norm_num : (0 : ℝ) ≤ (35897/2000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q564 P key) (by norm_num : (0 : ℝ) ≤ (150089/10000000)))
      (mul_le_mul_of_nonneg_left (q565 P key) (by norm_num : (0 : ℝ) ≤ (7349/2500000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q583 P key) (by norm_num : (0 : ℝ) ≤ (35897/2000000)))
      (mul_le_mul_of_nonneg_left (q590 P key) (by norm_num : (0 : ℝ) ≤ (35897/2000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q597 P key) (by norm_num : (0 : ℝ) ≤ (35897/2000000)))
      (mul_le_mul_of_nonneg_left (q604 P key) (by norm_num : (0 : ℝ) ≤ (35897/2000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q617 P key mark) (by norm_num : (0 : ℝ) ≤ (35897/2000000)))
      (mul_le_mul_of_nonneg_left (q740 P) (by norm_num : (0 : ℝ) ≤ (3173983/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q796 P) (by norm_num : (0 : ℝ) ≤ (3173983/10000000)))
      (mul_le_mul_of_nonneg_left (q860 P) (by norm_num : (0 : ℝ) ≤ (836589/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q861 P) (by norm_num : (0 : ℝ) ≤ (1168697/10000000)))
      (mul_le_mul_of_nonneg_left (q916 P) (by norm_num : (0 : ℝ) ≤ (809163/5000000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q924 P) (by norm_num : (0 : ℝ) ≤ (1555657/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (q1487 P key mark) (by norm_num : (0 : ℝ) ≤ (767317/10000000)))
      (mul_le_mul_of_nonneg_left (q1529 P key mark) (by norm_num : (0 : ℝ) ≤ (1211/625000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q1744 P key mark) (by norm_num : (0 : ℝ) ≤ (1216003/10000000)))
      (mul_le_mul_of_nonneg_left (q1804 P) (by norm_num : (0 : ℝ) ≤ (2453359/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower0 P) (by norm_num : (0 : ℝ) ≤ (1/15000000)))
      (mul_le_mul_of_nonneg_left (lower1 P) (by norm_num : (0 : ℝ) ≤ (1/15000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower2 P) (by norm_num : (0 : ℝ) ≤ (1/15000000)))
      (mul_le_mul_of_nonneg_left (lower3 P) (by norm_num : (0 : ℝ) ≤ (19/150000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower4 P) (by norm_num : (0 : ℝ) ≤ (1/75000000)))
      (mul_le_mul_of_nonneg_left (lower5 P) (by norm_num : (0 : ℝ) ≤ (1/30000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower8 P) (by norm_num : (0 : ℝ) ≤ (1/15000000)))
      (mul_le_mul_of_nonneg_left (lower9 P) (by norm_num : (0 : ℝ) ≤ (1/15000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower10 P) (by norm_num : (0 : ℝ) ≤ (1/30000000)))
      (mul_le_mul_of_nonneg_left (lower11 P) (by norm_num : (0 : ℝ) ≤ (1/30000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper12 P) (by norm_num : (0 : ℝ) ≤ (1/20000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (upper15 P) (by norm_num : (0 : ℝ) ≤ (1/100000000)))
      (mul_le_mul_of_nonneg_left (lower16 P) (by norm_num : (0 : ℝ) ≤ (3/200000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper17 P) (by norm_num : (0 : ℝ) ≤ (7/250000000)))
      (mul_le_mul_of_nonneg_left (upper18 P) (by norm_num : (0 : ℝ) ≤ (33/1000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper19 P) (by norm_num : (0 : ℝ) ≤ (3/500000000)))
      (mul_le_mul_of_nonneg_left (upper20 P) (by norm_num : (0 : ℝ) ≤ (3/100000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper21 P) (by norm_num : (0 : ℝ) ≤ (3/40000000)))
      (mul_le_mul_of_nonneg_left (upper22 P) (by norm_num : (0 : ℝ) ≤ (1/20000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower25 P key) (by norm_num : (0 : ℝ) ≤ (490797/25000000000000)))
      (mul_le_mul_of_nonneg_left (lower27 P key) (by norm_num : (0 : ℝ) ≤ (24832401/500000000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower33 P key) (by norm_num : (0 : ℝ) ≤ (8713/500000000000)))
      (mul_le_mul_of_nonneg_left (lower35 P key) (by norm_num : (0 : ℝ) ≤ (8713/500000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower37 P key) (by norm_num : (0 : ℝ) ≤ (8713/500000000000)))
      (mul_le_mul_of_nonneg_left (lower39 P key) (by norm_num : (0 : ℝ) ≤ (8713/500000000000)))))))))
  have th := t2 P
  linarith only [prices,th]

include key mark in
private theorem cap5 : theta P marks 2≤(14271/100000) := by
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q0 P key mark) (by norm_num : (0 : ℝ) ≤ (2769363/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (q17 P key mark) (by norm_num : (0 : ℝ) ≤ (2269987/5000000)))
      (mul_le_mul_of_nonneg_left (q89 P) (by norm_num : (0 : ℝ) ≤ (31447/500000)))))
      (add_le_add (mul_le_mul_of_nonneg_left (q133 P) (by norm_num : (0 : ℝ) ≤ (1462893/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (q149 P) (by norm_num : (0 : ℝ) ≤ (1462893/10000000)))
      (mul_le_mul_of_nonneg_left (q163 P) (by norm_num : (0 : ℝ) ≤ (1346409/10000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q165 P) (by norm_num : (0 : ℝ) ≤ (1783151/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (q181 P) (by norm_num : (0 : ℝ) ≤ (1317219/10000000)))
      (mul_le_mul_of_nonneg_left (q197 P) (by norm_num : (0 : ℝ) ≤ (3361333/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q213 P) (by norm_num : (0 : ℝ) ≤ (2730013/5000000)))
      (mul_le_mul_of_nonneg_left (q257 P key mark) (by norm_num : (0 : ℝ) ≤ (3950337/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q259 P key mark) (by norm_num : (0 : ℝ) ≤ (1509689/10000000)))
      (mul_le_mul_of_nonneg_left (q473 P key mark) (by norm_num : (0 : ℝ) ≤ (1812341/10000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q555 P key) (by norm_num : (0 : ℝ) ≤ (243719/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (q565 P key) (by norm_num : (0 : ℝ) ≤ (243719/10000000)))
      (mul_le_mul_of_nonneg_left (q582 P key) (by norm_num : (0 : ℝ) ≤ (243719/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q590 P key) (by norm_num : (0 : ℝ) ≤ (243719/10000000)))
      (mul_le_mul_of_nonneg_left (q597 P key) (by norm_num : (0 : ℝ) ≤ (243719/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q604 P key) (by norm_num : (0 : ℝ) ≤ (243719/10000000)))
      (mul_le_mul_of_nonneg_left (q617 P key mark) (by norm_num : (0 : ℝ) ≤ (243719/10000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q765 P) (by norm_num : (0 : ℝ) ≤ (452629/2500000)))
      (add_le_add (mul_le_mul_of_nonneg_left (q804 P) (by norm_num : (0 : ℝ) ≤ (248183/2000000)))
      (mul_le_mul_of_nonneg_left (q812 P) (by norm_num : (0 : ℝ) ≤ (1330717/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q813 P) (by norm_num : (0 : ℝ) ≤ (203773/10000000)))
      (mul_le_mul_of_nonneg_left (q860 P) (by norm_num : (0 : ℝ) ≤ (538737/1250000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q908 P) (by norm_num : (0 : ℝ) ≤ (538737/1250000)))
      (mul_le_mul_of_nonneg_left (q1608 P key mark) (by norm_num : (0 : ℝ) ≤ (7139/2000000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q1613 P key mark) (by norm_num : (0 : ℝ) ≤ (368547/5000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (q1776 P key mark) (by norm_num : (0 : ℝ) ≤ (203731/1250000)))
      (mul_le_mul_of_nonneg_left (q1777 P key mark) (by norm_num : (0 : ℝ) ≤ (203907/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q1804 P) (by norm_num : (0 : ℝ) ≤ (4553061/5000000)))
      (mul_le_mul_of_nonneg_left (lower0 P) (by norm_num : (0 : ℝ) ≤ (1/30000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower1 P) (by norm_num : (0 : ℝ) ≤ (1/30000000)))
      (mul_le_mul_of_nonneg_left (lower2 P) (by norm_num : (0 : ℝ) ≤ (1/30000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower3 P) (by norm_num : (0 : ℝ) ≤ (1/30000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (lower4 P) (by norm_num : (0 : ℝ) ≤ (11/300000000)))
      (mul_le_mul_of_nonneg_left (lower5 P) (by norm_num : (0 : ℝ) ≤ (1/15000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower8 P) (by norm_num : (0 : ℝ) ≤ (1/30000000)))
      (mul_le_mul_of_nonneg_left (lower9 P) (by norm_num : (0 : ℝ) ≤ (1/30000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower10 P) (by norm_num : (0 : ℝ) ≤ (1/15000000)))
      (mul_le_mul_of_nonneg_left (lower11 P) (by norm_num : (0 : ℝ) ≤ (1/15000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower12 P) (by norm_num : (0 : ℝ) ≤ (3/100000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (upper16 P) (by norm_num : (0 : ℝ) ≤ (2769363/10000000)))
      (mul_le_mul_of_nonneg_left (lower17 P) (by norm_num : (0 : ℝ) ≤ (1/25000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper18 P) (by norm_num : (0 : ℝ) ≤ (1/40000000)))
      (mul_le_mul_of_nonneg_left (lower19 P) (by norm_num : (0 : ℝ) ≤ (3/500000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower20 P) (by norm_num : (0 : ℝ) ≤ (1/100000000)))
      (mul_le_mul_of_nonneg_left (upper21 P) (by norm_num : (0 : ℝ) ≤ (11/1000000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower22 P) (by norm_num : (0 : ℝ) ≤ (1/50000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (upper25 P key) (by norm_num : (0 : ℝ) ≤ (5914023/1000000000000000)))
      (mul_le_mul_of_nonneg_left (upper27 P key) (by norm_num : (0 : ℝ) ≤ (51950451/5000000000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper33 P key) (by norm_num : (0 : ℝ) ≤ (19941/5000000000000)))
      (mul_le_mul_of_nonneg_left (upper35 P key) (by norm_num : (0 : ℝ) ≤ (5249/2500000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper37 P key) (by norm_num : (0 : ℝ) ≤ (12749/2500000000000)))
      (mul_le_mul_of_nonneg_left (upper39 P key) (by norm_num : (0 : ℝ) ≤ (12749/2500000000000)))))))))
  have th := t2 P
  linarith only [prices,th]

include key mark in
private theorem cap6 : (341/2500)≤theta P marks 3 := by
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q0 P key mark) (by norm_num : (0 : ℝ) ≤ (1295417/5000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (q51 P) (by norm_num : (0 : ℝ) ≤ (415369/10000000)))
      (mul_le_mul_of_nonneg_left (q53 P) (by norm_num : (0 : ℝ) ≤ (8955277/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q67 P) (by norm_num : (0 : ℝ) ≤ (417593/10000000)))
      (mul_le_mul_of_nonneg_left (q69 P) (by norm_num : (0 : ℝ) ≤ (110569/200000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q83 P) (by norm_num : (0 : ℝ) ≤ (5946043/10000000)))
      (mul_le_mul_of_nonneg_left (q101 P) (by norm_num : (0 : ℝ) ≤ (267461/625000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q117 P) (by norm_num : (0 : ℝ) ≤ (267461/625000)))
      (add_le_add (mul_le_mul_of_nonneg_left (q133 P) (by norm_num : (0 : ℝ) ≤ (3781407/10000000)))
      (mul_le_mul_of_nonneg_left (q149 P) (by norm_num : (0 : ℝ) ≤ (3781407/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q167 P) (by norm_num : (0 : ℝ) ≤ (946043/10000000)))
      (mul_le_mul_of_nonneg_left (q183 P) (by norm_num : (0 : ℝ) ≤ (946043/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q201 P) (by norm_num : (0 : ℝ) ≤ (2483/312500)))
      (mul_le_mul_of_nonneg_left (q203 P) (by norm_num : (0 : ℝ) ≤ (274949/5000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q217 P) (by norm_num : (0 : ℝ) ≤ (309339/2500000)))
      (add_le_add (mul_le_mul_of_nonneg_left (q231 P) (by norm_num : (0 : ℝ) ≤ (309339/2500000)))
      (mul_le_mul_of_nonneg_left (q556 P key) (by norm_num : (0 : ℝ) ≤ (35897/2000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q564 P key) (by norm_num : (0 : ℝ) ≤ (150089/10000000)))
      (mul_le_mul_of_nonneg_left (q565 P key) (by norm_num : (0 : ℝ) ≤ (7349/2500000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q583 P key) (by norm_num : (0 : ℝ) ≤ (35897/2000000)))
      (mul_le_mul_of_nonneg_left (q590 P key) (by norm_num : (0 : ℝ) ≤ (35897/2000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q597 P key) (by norm_num : (0 : ℝ) ≤ (35897/2000000)))
      (mul_le_mul_of_nonneg_left (q604 P key) (by norm_num : (0 : ℝ) ≤ (35897/2000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q617 P key mark) (by norm_num : (0 : ℝ) ≤ (35897/2000000)))
      (mul_le_mul_of_nonneg_left (q740 P) (by norm_num : (0 : ℝ) ≤ (3173983/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q796 P) (by norm_num : (0 : ℝ) ≤ (3173983/10000000)))
      (mul_le_mul_of_nonneg_left (q860 P) (by norm_num : (0 : ℝ) ≤ (836589/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q861 P) (by norm_num : (0 : ℝ) ≤ (1168697/10000000)))
      (mul_le_mul_of_nonneg_left (q916 P) (by norm_num : (0 : ℝ) ≤ (809163/5000000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q924 P) (by norm_num : (0 : ℝ) ≤ (1555657/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (q1487 P key mark) (by norm_num : (0 : ℝ) ≤ (786693/10000000)))
      (mul_le_mul_of_nonneg_left (q1744 P key mark) (by norm_num : (0 : ℝ) ≤ (1216003/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q1804 P) (by norm_num : (0 : ℝ) ≤ (2453359/10000000)))
      (mul_le_mul_of_nonneg_left (lower0 P) (by norm_num : (0 : ℝ) ≤ (1/15000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower1 P) (by norm_num : (0 : ℝ) ≤ (1/15000000)))
      (mul_le_mul_of_nonneg_left (lower2 P) (by norm_num : (0 : ℝ) ≤ (1/15000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower3 P) (by norm_num : (0 : ℝ) ≤ (1/9375000)))
      (add_le_add (mul_le_mul_of_nonneg_left (lower4 P) (by norm_num : (0 : ℝ) ≤ (1/30000000)))
      (mul_le_mul_of_nonneg_left (lower5 P) (by norm_num : (0 : ℝ) ≤ (1/30000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower8 P) (by norm_num : (0 : ℝ) ≤ (1/15000000)))
      (mul_le_mul_of_nonneg_left (lower9 P) (by norm_num : (0 : ℝ) ≤ (1/15000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower10 P) (by norm_num : (0 : ℝ) ≤ (1/30000000)))
      (mul_le_mul_of_nonneg_left (lower11 P) (by norm_num : (0 : ℝ) ≤ (1/30000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper12 P) (by norm_num : (0 : ℝ) ≤ (1/20000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (upper15 P) (by norm_num : (0 : ℝ) ≤ (1/100000000)))
      (mul_le_mul_of_nonneg_left (lower16 P) (by norm_num : (0 : ℝ) ≤ (3/250000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper17 P) (by norm_num : (0 : ℝ) ≤ (3/200000000)))
      (mul_le_mul_of_nonneg_left (upper18 P) (by norm_num : (0 : ℝ) ≤ (33/1000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper19 P) (by norm_num : (0 : ℝ) ≤ (3/500000000)))
      (mul_le_mul_of_nonneg_left (upper20 P) (by norm_num : (0 : ℝ) ≤ (3/100000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper21 P) (by norm_num : (0 : ℝ) ≤ (3/40000000)))
      (mul_le_mul_of_nonneg_left (upper22 P) (by norm_num : (0 : ℝ) ≤ (1/20000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower25 P key) (by norm_num : (0 : ℝ) ≤ (490797/25000000000000)))
      (mul_le_mul_of_nonneg_left (lower27 P key) (by norm_num : (0 : ℝ) ≤ (24832401/500000000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower33 P key) (by norm_num : (0 : ℝ) ≤ (8713/500000000000)))
      (mul_le_mul_of_nonneg_left (lower35 P key) (by norm_num : (0 : ℝ) ≤ (8713/500000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower37 P key) (by norm_num : (0 : ℝ) ≤ (8713/500000000000)))
      (mul_le_mul_of_nonneg_left (lower39 P key) (by norm_num : (0 : ℝ) ≤ (8713/500000000000)))))))))
  have th := t3 P
  linarith only [prices,th]

include key mark in
private theorem cap7 : theta P marks 3≤(4083/20000) := by
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q0 P key mark) (by norm_num : (0 : ℝ) ≤ (811279/2500000)))
      (add_le_add (mul_le_mul_of_nonneg_left (q17 P key mark) (by norm_num : (0 : ℝ) ≤ (1636799/5000000)))
      (mul_le_mul_of_nonneg_left (q37 P) (by norm_num : (0 : ℝ) ≤ (42471/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q39 P) (by norm_num : (0 : ℝ) ≤ (9957529/10000000)))
      (mul_le_mul_of_nonneg_left (q89 P) (by norm_num : (0 : ℝ) ≤ (671343/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q135 P) (by norm_num : (0 : ℝ) ≤ (1085087/5000000)))
      (mul_le_mul_of_nonneg_left (q151 P) (by norm_num : (0 : ℝ) ≤ (1085087/5000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q165 P) (by norm_num : (0 : ℝ) ≤ (493169/1000000)))
      (mul_le_mul_of_nonneg_left (q181 P) (by norm_num : (0 : ℝ) ≤ (2023509/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q197 P) (by norm_num : (0 : ℝ) ≤ (5008819/10000000)))
      (mul_le_mul_of_nonneg_left (q213 P) (by norm_num : (0 : ℝ) ≤ (3363201/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q257 P key mark) (by norm_num : (0 : ℝ) ≤ (45653/2500000)))
      (mul_le_mul_of_nonneg_left (q259 P key mark) (by norm_num : (0 : ℝ) ≤ (654379/1000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q473 P key mark) (by norm_num : (0 : ℝ) ≤ (13823/156250)))
      (mul_le_mul_of_nonneg_left (q555 P key) (by norm_num : (0 : ℝ) ≤ (58661/10000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q556 P key) (by norm_num : (0 : ℝ) ≤ (148817/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (q565 P key) (by norm_num : (0 : ℝ) ≤ (103739/5000000)))
      (mul_le_mul_of_nonneg_left (q583 P key) (by norm_num : (0 : ℝ) ≤ (103739/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q590 P key) (by norm_num : (0 : ℝ) ≤ (65839/5000000)))
      (mul_le_mul_of_nonneg_left (q591 P key) (by norm_num : (0 : ℝ) ≤ (75799/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q597 P key) (by norm_num : (0 : ℝ) ≤ (103739/5000000)))
      (mul_le_mul_of_nonneg_left (q604 P key) (by norm_num : (0 : ℝ) ≤ (103739/5000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q617 P key mark) (by norm_num : (0 : ℝ) ≤ (103739/5000000)))
      (mul_le_mul_of_nonneg_left (q765 P) (by norm_num : (0 : ℝ) ≤ (138903/1250000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q773 P) (by norm_num : (0 : ℝ) ≤ (361639/5000000)))
      (mul_le_mul_of_nonneg_left (q812 P) (by norm_num : (0 : ℝ) ≤ (3709587/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q820 P) (by norm_num : (0 : ℝ) ≤ (18517/400000)))
      (mul_le_mul_of_nonneg_left (q860 P) (by norm_num : (0 : ℝ) ≤ (733801/2000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q908 P) (by norm_num : (0 : ℝ) ≤ (369827/2500000)))
      (mul_le_mul_of_nonneg_left (q917 P) (by norm_num : (0 : ℝ) ≤ (1094849/10000000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q1613 P key mark) (by norm_num : (0 : ℝ) ≤ (839179/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (q1776 P key mark) (by norm_num : (0 : ℝ) ≤ (1561439/10000000)))
      (mul_le_mul_of_nonneg_left (q1804 P) (by norm_num : (0 : ℝ) ≤ (9172513/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper0 P) (by norm_num : (0 : ℝ) ≤ (17/300000000)))
      (mul_le_mul_of_nonneg_left (upper1 P) (by norm_num : (0 : ℝ) ≤ (1/15000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper2 P) (by norm_num : (0 : ℝ) ≤ (1/15000000)))
      (mul_le_mul_of_nonneg_left (upper3 P) (by norm_num : (0 : ℝ) ≤ (1/15000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper4 P) (by norm_num : (0 : ℝ) ≤ (17/150000000)))
      (mul_le_mul_of_nonneg_left (upper5 P) (by norm_num : (0 : ℝ) ≤ (1/7500000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper6 P) (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (mul_le_mul_of_nonneg_left (upper7 P) (by norm_num : (0 : ℝ) ≤ (1/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper8 P) (by norm_num : (0 : ℝ) ≤ (1/15000000)))
      (mul_le_mul_of_nonneg_left (upper9 P) (by norm_num : (0 : ℝ) ≤ (1/15000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower10 P) (by norm_num : (0 : ℝ) ≤ (1/15000000)))
      (mul_le_mul_of_nonneg_left (lower11 P) (by norm_num : (0 : ℝ) ≤ (1/15000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper12 P) (by norm_num : (0 : ℝ) ≤ (1/100000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (upper16 P) (by norm_num : (0 : ℝ) ≤ (33/2000000000)))
      (mul_le_mul_of_nonneg_left (upper17 P) (by norm_num : (0 : ℝ) ≤ (27/200000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper18 P) (by norm_num : (0 : ℝ) ≤ (3/40000000)))
      (mul_le_mul_of_nonneg_left (upper19 P) (by norm_num : (0 : ℝ) ≤ (1/25000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower20 P) (by norm_num : (0 : ℝ) ≤ (9/500000000)))
      (mul_le_mul_of_nonneg_left (upper21 P) (by norm_num : (0 : ℝ) ≤ (9/1000000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper22 P) (by norm_num : (0 : ℝ) ≤ (7/200000000)))
      (mul_le_mul_of_nonneg_left (lower25 P key) (by norm_num : (0 : ℝ) ≤ (431103/12500000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower27 P key) (by norm_num : (0 : ℝ) ≤ (295079437/5000000000000000)))
      (mul_le_mul_of_nonneg_left (lower33 P key) (by norm_num : (0 : ℝ) ≤ (34831/1250000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper35 P key) (by norm_num : (0 : ℝ) ≤ (342947/10000000000000)))
      (mul_le_mul_of_nonneg_left (lower36 P) (by norm_num : (0 : ℝ) ≤ (1/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower37 P key) (by norm_num : (0 : ℝ) ≤ (31081/1250000000000)))
      (mul_le_mul_of_nonneg_left (lower39 P key) (by norm_num : (0 : ℝ) ≤ (27331/1250000000000)))))))))
  have th := t3 P
  linarith only [prices,th]

include key mark in
private theorem cap8 : (10083/50000)≤theta P marks 4 := by
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q0 P key mark) (by norm_num : (0 : ℝ) ≤ (55463/312500)))
      (add_le_add (mul_le_mul_of_nonneg_left (q21 P key mark) (by norm_num : (0 : ℝ) ≤ (25241/5000000)))
      (mul_le_mul_of_nonneg_left (q47 P) (by norm_num : (0 : ℝ) ≤ (25241/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q67 P) (by norm_num : (0 : ℝ) ≤ (1486479/2000000)))
      (mul_le_mul_of_nonneg_left (q83 P) (by norm_num : (0 : ℝ) ≤ (1486479/2000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q99 P) (by norm_num : (0 : ℝ) ≤ (180179/312500)))
      (mul_le_mul_of_nonneg_left (q115 P) (by norm_num : (0 : ℝ) ≤ (109417/400000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q117 P) (by norm_num : (0 : ℝ) ≤ (3030303/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (q131 P) (by norm_num : (0 : ℝ) ≤ (2137517/10000000)))
      (mul_le_mul_of_nonneg_left (q133 P) (by norm_num : (0 : ℝ) ≤ (392309/2000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q149 P) (by norm_num : (0 : ℝ) ≤ (4099061/10000000)))
      (mul_le_mul_of_nonneg_left (q165 P) (by norm_num : (0 : ℝ) ≤ (448649/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q167 P) (by norm_num : (0 : ℝ) ≤ (1535097/10000000)))
      (mul_le_mul_of_nonneg_left (q181 P) (by norm_num : (0 : ℝ) ≤ (486479/2000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q217 P) (by norm_num : (0 : ℝ) ≤ (790271/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (q219 P) (by norm_num : (0 : ℝ) ≤ (15663/2500000)))
      (mul_le_mul_of_nonneg_left (q229 P) (by norm_num : (0 : ℝ) ≤ (852923/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q555 P key) (by norm_num : (0 : ℝ) ≤ (3261/500000)))
      (mul_le_mul_of_nonneg_left (q565 P key) (by norm_num : (0 : ℝ) ≤ (3261/500000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q583 P key) (by norm_num : (0 : ℝ) ≤ (3261/500000)))
      (mul_le_mul_of_nonneg_left (q590 P key) (by norm_num : (0 : ℝ) ≤ (3261/500000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q597 P key) (by norm_num : (0 : ℝ) ≤ (3261/500000)))
      (add_le_add (mul_le_mul_of_nonneg_left (q604 P key) (by norm_num : (0 : ℝ) ≤ (3261/500000)))
      (mul_le_mul_of_nonneg_left (q617 P key mark) (by norm_num : (0 : ℝ) ≤ (3261/500000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q740 P) (by norm_num : (0 : ℝ) ≤ (288337/2500000)))
      (mul_le_mul_of_nonneg_left (q796 P) (by norm_num : (0 : ℝ) ≤ (288337/2500000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q852 P) (by norm_num : (0 : ℝ) ≤ (288337/2500000)))
      (mul_le_mul_of_nonneg_left (q916 P) (by norm_num : (0 : ℝ) ≤ (288337/2500000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q1491 P key mark) (by norm_num : (0 : ℝ) ≤ (201927/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (q1745 P key mark) (by norm_num : (0 : ℝ) ≤ (1003051/10000000)))
      (mul_le_mul_of_nonneg_left (q1787 P key mark) (by norm_num : (0 : ℝ) ≤ (31551/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q1804 P) (by norm_num : (0 : ℝ) ≤ (479769/2500000)))
      (mul_le_mul_of_nonneg_left (upper0 P) (by norm_num : (0 : ℝ) ≤ (11/150000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper1 P) (by norm_num : (0 : ℝ) ≤ (1/30000000)))
      (mul_le_mul_of_nonneg_left (upper2 P) (by norm_num : (0 : ℝ) ≤ (1/30000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper3 P) (by norm_num : (0 : ℝ) ≤ (7/120000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (lower4 P) (by norm_num : (0 : ℝ) ≤ (1/30000000)))
      (mul_le_mul_of_nonneg_left (lower5 P) (by norm_num : (0 : ℝ) ≤ (1/30000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower8 P) (by norm_num : (0 : ℝ) ≤ (1/15000000)))
      (mul_le_mul_of_nonneg_left (upper9 P) (by norm_num : (0 : ℝ) ≤ (1/30000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower10 P) (by norm_num : (0 : ℝ) ≤ (1/30000000)))
      (mul_le_mul_of_nonneg_left (lower11 P) (by norm_num : (0 : ℝ) ≤ (1/30000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper12 P) (by norm_num : (0 : ℝ) ≤ (3/50000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (upper15 P) (by norm_num : (0 : ℝ) ≤ (9/200000000)))
      (mul_le_mul_of_nonneg_left (upper16 P) (by norm_num : (0 : ℝ) ≤ (28832721/200000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper18 P) (by norm_num : (0 : ℝ) ≤ (7/1000000000)))
      (mul_le_mul_of_nonneg_left (upper19 P) (by norm_num : (0 : ℝ) ≤ (1/250000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower20 P) (by norm_num : (0 : ℝ) ≤ (11/2000000000)))
      (mul_le_mul_of_nonneg_left (upper21 P) (by norm_num : (0 : ℝ) ≤ (1/40000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper22 P) (by norm_num : (0 : ℝ) ≤ (19/200000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (upper25 P key) (by norm_num : (0 : ℝ) ≤ (10552941/1000000000000000)))
      (mul_le_mul_of_nonneg_left (upper27 P key) (by norm_num : (0 : ℝ) ≤ (4285161248133/625000000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper33 P key) (by norm_num : (0 : ℝ) ≤ (2331/125000000000)))
      (mul_le_mul_of_nonneg_left (upper35 P key) (by norm_num : (0 : ℝ) ≤ (2331/125000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper37 P key) (by norm_num : (0 : ℝ) ≤ (2331/125000000000)))
      (mul_le_mul_of_nonneg_left (upper39 P key) (by norm_num : (0 : ℝ) ≤ (2331/125000000000)))))))))
  have th := t4 P
  linarith only [prices,th]

include key mark in
private theorem cap9 : theta P marks 4≤(13543/50000) := by
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q0 P key mark) (by norm_num : (0 : ℝ) ≤ (1434581/5000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (q17 P key mark) (by norm_num : (0 : ℝ) ≤ (1826051/5000000)))
      (mul_le_mul_of_nonneg_left (q35 P) (by norm_num : (0 : ℝ) ≤ (2508779/10000000)))))
      (add_le_add (mul_le_mul_of_nonneg_left (q37 P) (by norm_num : (0 : ℝ) ≤ (4582461/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (q51 P) (by norm_num : (0 : ℝ) ≤ (4420657/10000000)))
      (mul_le_mul_of_nonneg_left (q165 P) (by norm_num : (0 : ℝ) ≤ (3333333/10000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q181 P) (by norm_num : (0 : ℝ) ≤ (796287/2500000)))
      (add_le_add (mul_le_mul_of_nonneg_left (q197 P) (by norm_num : (0 : ℝ) ≤ (521161/2000000)))
      (mul_le_mul_of_nonneg_left (q213 P) (by norm_num : (0 : ℝ) ≤ (1319097/2500000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q225 P) (by norm_num : (0 : ℝ) ≤ (7349/40000)))
      (mul_le_mul_of_nonneg_left (q257 P key mark) (by norm_num : (0 : ℝ) ≤ (1602807/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q259 P key mark) (by norm_num : (0 : ℝ) ≤ (1836331/10000000)))
      (mul_le_mul_of_nonneg_left (q473 P key mark) (by norm_num : (0 : ℝ) ≤ (29637/2000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q558 P key) (by norm_num : (0 : ℝ) ≤ (80649/2500000)))
      (add_le_add (mul_le_mul_of_nonneg_left (q565 P key) (by norm_num : (0 : ℝ) ≤ (80649/2500000)))
      (mul_le_mul_of_nonneg_left (q581 P key) (by norm_num : (0 : ℝ) ≤ (80649/2500000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q590 P key) (by norm_num : (0 : ℝ) ≤ (80649/2500000)))
      (mul_le_mul_of_nonneg_left (q597 P key) (by norm_num : (0 : ℝ) ≤ (80649/2500000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q604 P key) (by norm_num : (0 : ℝ) ≤ (80649/2500000)))
      (mul_le_mul_of_nonneg_left (q617 P key mark) (by norm_num : (0 : ℝ) ≤ (80649/2500000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q782 P) (by norm_num : (0 : ℝ) ≤ (118571/1000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (q821 P) (by norm_num : (0 : ℝ) ≤ (563761/2000000)))
      (mul_le_mul_of_nonneg_left (q829 P) (by norm_num : (0 : ℝ) ≤ (33571/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q860 P) (by norm_num : (0 : ℝ) ≤ (2080481/10000000)))
      (mul_le_mul_of_nonneg_left (q868 P) (by norm_num : (0 : ℝ) ≤ (313213/2500000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q869 P) (by norm_num : (0 : ℝ) ≤ (118571/1000000)))
      (mul_le_mul_of_nonneg_left (q917 P) (by norm_num : (0 : ℝ) ≤ (356547/1250000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q1566 P key mark) (by norm_num : (0 : ℝ) ≤ (2427803/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (q1734 P key mark) (by norm_num : (0 : ℝ) ≤ (1670227/10000000)))
      (mul_le_mul_of_nonneg_left (q1776 P key mark) (by norm_num : (0 : ℝ) ≤ (94697/1250000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q1804 P) (by norm_num : (0 : ℝ) ≤ (981547/1250000)))
      (mul_le_mul_of_nonneg_left (lower0 P) (by norm_num : (0 : ℝ) ≤ (7/300000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower1 P) (by norm_num : (0 : ℝ) ≤ (1/30000000)))
      (mul_le_mul_of_nonneg_left (lower2 P) (by norm_num : (0 : ℝ) ≤ (1/30000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower3 P) (by norm_num : (0 : ℝ) ≤ (19/300000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (lower4 P) (by norm_num : (0 : ℝ) ≤ (1/15000000)))
      (mul_le_mul_of_nonneg_left (lower5 P) (by norm_num : (0 : ℝ) ≤ (1/15000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower8 P) (by norm_num : (0 : ℝ) ≤ (1/30000000)))
      (mul_le_mul_of_nonneg_left (lower9 P) (by norm_num : (0 : ℝ) ≤ (1/30000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper10 P) (by norm_num : (0 : ℝ) ≤ (1/30000000)))
      (mul_le_mul_of_nonneg_left (upper11 P) (by norm_num : (0 : ℝ) ≤ (1/30000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower12 P) (by norm_num : (0 : ℝ) ≤ (3/100000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (upper15 P) (by norm_num : (0 : ℝ) ≤ (3/100000000)))
      (mul_le_mul_of_nonneg_left (upper16 P) (by norm_num : (0 : ℝ) ≤ (9/1000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper17 P) (by norm_num : (0 : ℝ) ≤ (1303/50000)))
      (mul_le_mul_of_nonneg_left (upper18 P) (by norm_num : (0 : ℝ) ≤ (1/20000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper20 P) (by norm_num : (0 : ℝ) ≤ (49/1000000000)))
      (mul_le_mul_of_nonneg_left (lower21 P) (by norm_num : (0 : ℝ) ≤ (3/1000000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper22 P) (by norm_num : (0 : ℝ) ≤ (3/100000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (upper25 P key) (by norm_num : (0 : ℝ) ≤ (310657351/5000000000000000)))
      (mul_le_mul_of_nonneg_left (upper27 P key) (by norm_num : (0 : ℝ) ≤ (310657351/5000000000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper33 P key) (by norm_num : (0 : ℝ) ≤ (3047/156250000000)))
      (mul_le_mul_of_nonneg_left (upper35 P key) (by norm_num : (0 : ℝ) ≤ (13779/625000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper37 P key) (by norm_num : (0 : ℝ) ≤ (7827/312500000000)))
      (mul_le_mul_of_nonneg_left (upper39 P key) (by norm_num : (0 : ℝ) ≤ (13779/625000000000)))))))))
  have th := t4 P
  linarith only [prices,th]

include key mark in
private theorem cap10 : (5407/20000)≤theta P marks 5 := by
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q0 P key mark) (by norm_num : (0 : ℝ) ≤ (2191817/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (q19 P key mark) (by norm_num : (0 : ℝ) ≤ (840981/10000000)))
      (mul_le_mul_of_nonneg_left (q41 P) (by norm_num : (0 : ℝ) ≤ (47463/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q43 P) (by norm_num : (0 : ℝ) ≤ (85353/625000)))
      (mul_le_mul_of_nonneg_left (q59 P) (by norm_num : (0 : ℝ) ≤ (57213/500000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q85 P) (by norm_num : (0 : ℝ) ≤ (382413/400000)))
      (mul_le_mul_of_nonneg_left (q87 P) (by norm_num : (0 : ℝ) ≤ (17587/400000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q99 P) (by norm_num : (0 : ℝ) ≤ (77013/100000)))
      (mul_le_mul_of_nonneg_left (q115 P) (by norm_num : (0 : ℝ) ≤ (106313/312500))))
      (add_le_add (mul_le_mul_of_nonneg_left (q117 P) (by norm_num : (0 : ℝ) ≤ (859857/2000000)))
      (mul_le_mul_of_nonneg_left (q133 P) (by norm_num : (0 : ℝ) ≤ (3017317/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q147 P) (by norm_num : (0 : ℝ) ≤ (29623/62500)))
      (mul_le_mul_of_nonneg_left (q149 P) (by norm_num : (0 : ℝ) ≤ (647477/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q165 P) (by norm_num : (0 : ℝ) ≤ (4367967/10000000)))
      (mul_le_mul_of_nonneg_left (q181 P) (by norm_num : (0 : ℝ) ≤ (4367967/10000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q215 P) (by norm_num : (0 : ℝ) ≤ (1030259/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (q217 P) (by norm_num : (0 : ℝ) ≤ (121973/2500000)))
      (mul_le_mul_of_nonneg_left (q227 P) (by norm_num : (0 : ℝ) ≤ (473011/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q259 P key mark) (by norm_num : (0 : ℝ) ≤ (57213/1000000)))
      (mul_le_mul_of_nonneg_left (q558 P key) (by norm_num : (0 : ℝ) ≤ (20203/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q565 P key) (by norm_num : (0 : ℝ) ≤ (20203/5000000)))
      (mul_le_mul_of_nonneg_left (q581 P key) (by norm_num : (0 : ℝ) ≤ (20203/5000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q590 P key) (by norm_num : (0 : ℝ) ≤ (20203/5000000)))
      (mul_le_mul_of_nonneg_left (q597 P key) (by norm_num : (0 : ℝ) ≤ (20203/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q604 P key) (by norm_num : (0 : ℝ) ≤ (20203/5000000)))
      (mul_le_mul_of_nonneg_left (q617 P key mark) (by norm_num : (0 : ℝ) ≤ (20203/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q752 P) (by norm_num : (0 : ℝ) ≤ (20627/2500000)))
      (mul_le_mul_of_nonneg_left (q796 P) (by norm_num : (0 : ℝ) ≤ (714541/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q852 P) (by norm_num : (0 : ℝ) ≤ (714541/10000000)))
      (mul_le_mul_of_nonneg_left (q916 P) (by norm_num : (0 : ℝ) ≤ (714541/10000000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q1403 P key mark) (by norm_num : (0 : ℝ) ≤ (1182527/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (q1571 P key mark) (by norm_num : (0 : ℝ) ≤ (5251/156250)))
      (mul_le_mul_of_nonneg_left (q1781 P key mark) (by norm_num : (0 : ℝ) ≤ (357581/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q1804 P) (by norm_num : (0 : ℝ) ≤ (3415841/10000000)))
      (mul_le_mul_of_nonneg_left (lower0 P) (by norm_num : (0 : ℝ) ≤ (7/150000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower1 P) (by norm_num : (0 : ℝ) ≤ (1/15000000)))
      (mul_le_mul_of_nonneg_left (lower2 P) (by norm_num : (0 : ℝ) ≤ (1/15000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower3 P) (by norm_num : (0 : ℝ) ≤ (13/150000000)))
      (mul_le_mul_of_nonneg_left (lower4 P) (by norm_num : (0 : ℝ) ≤ (1/30000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower5 P) (by norm_num : (0 : ℝ) ≤ (1/30000000)))
      (mul_le_mul_of_nonneg_left (lower7 P) (by norm_num : (0 : ℝ) ≤ (1/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower8 P) (by norm_num : (0 : ℝ) ≤ (1/15000000)))
      (mul_le_mul_of_nonneg_left (lower9 P) (by norm_num : (0 : ℝ) ≤ (1/15000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower10 P) (by norm_num : (0 : ℝ) ≤ (1/30000000)))
      (mul_le_mul_of_nonneg_left (lower11 P) (by norm_num : (0 : ℝ) ≤ (1/30000000)))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper12 P) (by norm_num : (0 : ℝ) ≤ (1/12500000)))
      (mul_le_mul_of_nonneg_left (upper13 P) (by norm_num : (0 : ℝ) ≤ (1/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper15 P) (by norm_num : (0 : ℝ) ≤ (1/25000000)))
      (mul_le_mul_of_nonneg_left (upper16 P) (by norm_num : (0 : ℝ) ≤ (1/100000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper17 P) (by norm_num : (0 : ℝ) ≤ (3/80000000)))
      (mul_le_mul_of_nonneg_left (upper18 P) (by norm_num : (0 : ℝ) ≤ (3/100000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper19 P) (by norm_num : (0 : ℝ) ≤ (27/1000000000)))
      (mul_le_mul_of_nonneg_left (upper20 P) (by norm_num : (0 : ℝ) ≤ (9/250000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper21 P) (by norm_num : (0 : ℝ) ≤ (47/400000000)))
      (mul_le_mul_of_nonneg_left (upper22 P) (by norm_num : (0 : ℝ) ≤ (13/200000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper25 P key) (by norm_num : (0 : ℝ) ≤ (1399169/25000000000000)))
      (mul_le_mul_of_nonneg_left (upper27 P key) (by norm_num : (0 : ℝ) ≤ (78902082001/12500000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper33 P key) (by norm_num : (0 : ℝ) ≤ (523/39062500000)))
      (mul_le_mul_of_nonneg_left (upper35 P key) (by norm_num : (0 : ℝ) ≤ (25063/1250000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper37 P key) (by norm_num : (0 : ℝ) ≤ (25063/1250000000000)))
      (mul_le_mul_of_nonneg_left (upper39 P key) (by norm_num : (0 : ℝ) ≤ (25063/1250000000000)))))))))
  have th := t5 P
  linarith only [prices,th]

include key mark in
private theorem cap11 : theta P marks 5≤(267/800) := by
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q0 P key mark) (by norm_num : (0 : ℝ) ≤ (2703443/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (q17 P key mark) (by norm_num : (0 : ℝ) ≤ (2015181/10000000)))
      (mul_le_mul_of_nonneg_left (q37 P) (by norm_num : (0 : ℝ) ≤ (2905247/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q53 P) (by norm_num : (0 : ℝ) ≤ (4734883/10000000)))
      (mul_le_mul_of_nonneg_left (q69 P) (by norm_num : (0 : ℝ) ≤ (1019227/1250000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q135 P) (by norm_num : (0 : ℝ) ≤ (151931/10000000)))
      (mul_le_mul_of_nonneg_left (q151 P) (by norm_num : (0 : ℝ) ≤ (151931/10000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q165 P) (by norm_num : (0 : ℝ) ≤ (1383459/5000000)))
      (mul_le_mul_of_nonneg_left (q181 P) (by norm_num : (0 : ℝ) ≤ (812933/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q197 P) (by norm_num : (0 : ℝ) ≤ (292149/500000)))
      (mul_le_mul_of_nonneg_left (q213 P) (by norm_num : (0 : ℝ) ≤ (3950893/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q215 P) (by norm_num : (0 : ℝ) ≤ (966441/5000000)))
      (mul_le_mul_of_nonneg_left (q225 P) (by norm_num : (0 : ℝ) ≤ (1044231/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q259 P key mark) (by norm_num : (0 : ℝ) ≤ (3795313/10000000)))
      (mul_le_mul_of_nonneg_left (q345 P key mark) (by norm_num : (0 : ℝ) ≤ (434987/2500000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q558 P key) (by norm_num : (0 : ℝ) ≤ (142763/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (q565 P key) (by norm_num : (0 : ℝ) ≤ (142763/10000000)))
      (mul_le_mul_of_nonneg_left (q581 P key) (by norm_num : (0 : ℝ) ≤ (142763/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q590 P key) (by norm_num : (0 : ℝ) ≤ (142763/10000000)))
      (mul_le_mul_of_nonneg_left (q598 P key) (by norm_num : (0 : ℝ) ≤ (142763/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q604 P key) (by norm_num : (0 : ℝ) ≤ (142763/10000000)))
      (mul_le_mul_of_nonneg_left (q617 P key mark) (by norm_num : (0 : ℝ) ≤ (142763/10000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q744 P) (by norm_num : (0 : ℝ) ≤ (58303/2000000)))
      (mul_le_mul_of_nonneg_left (q820 P) (by norm_num : (0 : ℝ) ≤ (467659/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q828 P) (by norm_num : (0 : ℝ) ≤ (231027/2500000)))
      (mul_le_mul_of_nonneg_left (q829 P) (by norm_num : (0 : ℝ) ≤ (113283/2000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q868 P) (by norm_num : (0 : ℝ) ≤ (3472917/10000000)))
      (mul_le_mul_of_nonneg_left (q916 P) (by norm_num : (0 : ℝ) ≤ (2524597/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q1566 P key mark) (by norm_num : (0 : ℝ) ≤ (244457/2500000)))
      (mul_le_mul_of_nonneg_left (q1608 P key mark) (by norm_num : (0 : ℝ) ≤ (48289/5000000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q1650 P key mark) (by norm_num : (0 : ℝ) ≤ (4371/156250)))
      (add_le_add (mul_le_mul_of_nonneg_left (q1692 P key mark) (by norm_num : (0 : ℝ) ≤ (94697/1250000)))
      (mul_le_mul_of_nonneg_left (q1734 P key mark) (by norm_num : (0 : ℝ) ≤ (18543/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q1804 P) (by norm_num : (0 : ℝ) ≤ (3479091/5000000)))
      (mul_le_mul_of_nonneg_left (upper0 P) (by norm_num : (0 : ℝ) ≤ (11/75000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper1 P) (by norm_num : (0 : ℝ) ≤ (1/15000000)))
      (mul_le_mul_of_nonneg_left (upper2 P) (by norm_num : (0 : ℝ) ≤ (1/15000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper3 P) (by norm_num : (0 : ℝ) ≤ (13/150000000)))
      (mul_le_mul_of_nonneg_left (upper4 P) (by norm_num : (0 : ℝ) ≤ (1/18750000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper5 P) (by norm_num : (0 : ℝ) ≤ (1/30000000)))
      (mul_le_mul_of_nonneg_left (upper8 P) (by norm_num : (0 : ℝ) ≤ (1/15000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper9 P) (by norm_num : (0 : ℝ) ≤ (1/15000000)))
      (mul_le_mul_of_nonneg_left (upper10 P) (by norm_num : (0 : ℝ) ≤ (1/30000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper11 P) (by norm_num : (0 : ℝ) ≤ (1/30000000)))
      (mul_le_mul_of_nonneg_left (upper12 P) (by norm_num : (0 : ℝ) ≤ (7/50000000)))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper13 P) (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (mul_le_mul_of_nonneg_left (upper14 P) (by norm_num : (0 : ℝ) ≤ (1/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper15 P) (by norm_num : (0 : ℝ) ≤ (1/5000000)))
      (mul_le_mul_of_nonneg_left (lower16 P) (by norm_num : (0 : ℝ) ≤ (17/1000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower17 P) (by norm_num : (0 : ℝ) ≤ (11/1000000000)))
      (mul_le_mul_of_nonneg_left (lower18 P) (by norm_num : (0 : ℝ) ≤ (1/20000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper19 P) (by norm_num : (0 : ℝ) ≤ (1/100000000)))
      (mul_le_mul_of_nonneg_left (lower20 P) (by norm_num : (0 : ℝ) ≤ (7/500000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper21 P) (by norm_num : (0 : ℝ) ≤ (1/500000000)))
      (mul_le_mul_of_nonneg_left (upper22 P) (by norm_num : (0 : ℝ) ≤ (1/25000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower25 P key) (by norm_num : (0 : ℝ) ≤ (125441599/2500000000000000)))
      (mul_le_mul_of_nonneg_left (lower27 P key) (by norm_num : (0 : ℝ) ≤ (125441599/2500000000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower33 P key) (by norm_num : (0 : ℝ) ≤ (3943/312500000000)))
      (mul_le_mul_of_nonneg_left (lower35 P key) (by norm_num : (0 : ℝ) ≤ (36427/2500000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower37 P key) (by norm_num : (0 : ℝ) ≤ (42717/2000000000000)))
      (mul_le_mul_of_nonneg_left (lower39 P key) (by norm_num : (0 : ℝ) ≤ (36427/2500000000000)))))))))
  have th := t5 P
  linarith only [prices,th]

include key mark in
private theorem cap12 : (33451/100000)≤theta P marks 6 := by
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q0 P key mark) (by norm_num : (0 : ℝ) ≤ (1868913/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (q19 P key mark) (by norm_num : (0 : ℝ) ≤ (2293/10000000)))
      (mul_le_mul_of_nonneg_left (q41 P) (by norm_num : (0 : ℝ) ≤ (14169/1250000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q43 P) (by norm_num : (0 : ℝ) ≤ (3567/31250)))
      (mul_le_mul_of_nonneg_left (q57 P) (by norm_num : (0 : ℝ) ≤ (83791/1250000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q99 P) (by norm_num : (0 : ℝ) ≤ (1301063/2000000)))
      (mul_le_mul_of_nonneg_left (q115 P) (by norm_num : (0 : ℝ) ≤ (6221957/10000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q117 P) (by norm_num : (0 : ℝ) ≤ (141679/5000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (q131 P) (by norm_num : (0 : ℝ) ≤ (381247/2500000)))
      (mul_le_mul_of_nonneg_left (q133 P) (by norm_num : (0 : ℝ) ≤ (3313661/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q147 P) (by norm_num : (0 : ℝ) ≤ (4838649/10000000)))
      (mul_le_mul_of_nonneg_left (q165 P) (by norm_num : (0 : ℝ) ≤ (1585991/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q181 P) (by norm_num : (0 : ℝ) ≤ (1585991/5000000)))
      (mul_le_mul_of_nonneg_left (q197 P) (by norm_num : (0 : ℝ) ≤ (183467/1000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q213 P) (by norm_num : (0 : ℝ) ≤ (405819/2000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (q215 P) (by norm_num : (0 : ℝ) ≤ (306647/5000000)))
      (mul_le_mul_of_nonneg_left (q227 P) (by norm_num : (0 : ℝ) ≤ (138989/1000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q259 P key mark) (by norm_num : (0 : ℝ) ≤ (1252499/10000000)))
      (mul_le_mul_of_nonneg_left (q557 P key) (by norm_num : (0 : ℝ) ≤ (60697/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q565 P key) (by norm_num : (0 : ℝ) ≤ (60697/5000000)))
      (mul_le_mul_of_nonneg_left (q581 P key) (by norm_num : (0 : ℝ) ≤ (60697/5000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q590 P key) (by norm_num : (0 : ℝ) ≤ (60697/5000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (q597 P key) (by norm_num : (0 : ℝ) ≤ (60697/5000000)))
      (mul_le_mul_of_nonneg_left (q604 P key) (by norm_num : (0 : ℝ) ≤ (60697/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q617 P key mark) (by norm_num : (0 : ℝ) ≤ (60697/5000000)))
      (mul_le_mul_of_nonneg_left (q783 P) (by norm_num : (0 : ℝ) ≤ (159353/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q796 P) (by norm_num : (0 : ℝ) ≤ (536681/2500000)))
      (mul_le_mul_of_nonneg_left (q852 P) (by norm_num : (0 : ℝ) ≤ (536681/2500000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q908 P) (by norm_num : (0 : ℝ) ≤ (536681/2500000)))
      (add_le_add (mul_le_mul_of_nonneg_left (q1487 P key mark) (by norm_num : (0 : ℝ) ≤ (36529/500000)))
      (mul_le_mul_of_nonneg_left (q1739 P key mark) (by norm_num : (0 : ℝ) ≤ (1006783/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q1781 P key mark) (by norm_num : (0 : ℝ) ≤ (2867/10000000)))
      (mul_le_mul_of_nonneg_left (q1804 P) (by norm_num : (0 : ℝ) ≤ (3652039/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower0 P) (by norm_num : (0 : ℝ) ≤ (1/37500000)))
      (mul_le_mul_of_nonneg_left (upper1 P) (by norm_num : (0 : ℝ) ≤ (1/30000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper2 P) (by norm_num : (0 : ℝ) ≤ (1/30000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (upper3 P) (by norm_num : (0 : ℝ) ≤ (1/30000000)))
      (mul_le_mul_of_nonneg_left (lower4 P) (by norm_num : (0 : ℝ) ≤ (1/30000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower5 P) (by norm_num : (0 : ℝ) ≤ (1/30000000)))
      (mul_le_mul_of_nonneg_left (lower8 P) (by norm_num : (0 : ℝ) ≤ (1/15000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower9 P) (by norm_num : (0 : ℝ) ≤ (1/15000000)))
      (mul_le_mul_of_nonneg_left (lower10 P) (by norm_num : (0 : ℝ) ≤ (1/30000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower11 P) (by norm_num : (0 : ℝ) ≤ (1/30000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (lower12 P) (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (mul_le_mul_of_nonneg_left (lower15 P) (by norm_num : (0 : ℝ) ≤ (1/25000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper17 P) (by norm_num : (0 : ℝ) ≤ (5838799/50000000)))
      (mul_le_mul_of_nonneg_left (lower18 P) (by norm_num : (0 : ℝ) ≤ (19/500000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower19 P) (by norm_num : (0 : ℝ) ≤ (51/1000000000)))
      (mul_le_mul_of_nonneg_left (lower20 P) (by norm_num : (0 : ℝ) ≤ (11/250000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower21 P) (by norm_num : (0 : ℝ) ≤ (7/100000000)))
      (mul_le_mul_of_nonneg_left (lower22 P) (by norm_num : (0 : ℝ) ≤ (3/50000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper25 P key) (by norm_num : (0 : ℝ) ≤ (116977/2500000000000)))
      (mul_le_mul_of_nonneg_left (upper27 P key) (by norm_num : (0 : ℝ) ≤ (8897/125000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper33 P key) (by norm_num : (0 : ℝ) ≤ (3633/156250000000)))
      (mul_le_mul_of_nonneg_left (upper35 P key) (by norm_num : (0 : ℝ) ≤ (32587/1250000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper37 P key) (by norm_num : (0 : ℝ) ≤ (32587/1250000000000)))
      (mul_le_mul_of_nonneg_left (upper39 P key) (by norm_num : (0 : ℝ) ≤ (32587/1250000000000)))))))))
  have th := t6 P
  linarith only [prices,th]

include key mark in
private theorem cap13 : theta P marks 6≤(40193/100000) := by
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q0 P key mark) (by norm_num : (0 : ℝ) ≤ (2270301/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (q17 P key mark) (by norm_num : (0 : ℝ) ≤ (2736733/10000000)))
      (mul_le_mul_of_nonneg_left (q37 P) (by norm_num : (0 : ℝ) ≤ (4297223/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q53 P) (by norm_num : (0 : ℝ) ≤ (2393823/10000000)))
      (mul_le_mul_of_nonneg_left (q67 P) (by norm_num : (0 : ℝ) ≤ (907079/2500000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q83 P) (by norm_num : (0 : ℝ) ≤ (4871031/10000000)))
      (mul_le_mul_of_nonneg_left (q167 P) (by norm_num : (0 : ℝ) ≤ (509069/10000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q199 P) (by norm_num : (0 : ℝ) ≤ (123947/500000)))
      (add_le_add (mul_le_mul_of_nonneg_left (q213 P) (by norm_num : (0 : ℝ) ≤ (3721341/10000000)))
      (mul_le_mul_of_nonneg_left (q215 P) (by norm_num : (0 : ℝ) ≤ (15193/1000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q225 P) (by norm_num : (0 : ℝ) ≤ (2312781/10000000)))
      (mul_le_mul_of_nonneg_left (q257 P key mark) (by norm_num : (0 : ℝ) ≤ (220053/2500000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q259 P key mark) (by norm_num : (0 : ℝ) ≤ (340139/5000000)))
      (mul_le_mul_of_nonneg_left (q343 P key mark) (by norm_num : (0 : ℝ) ≤ (248543/2000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q558 P key) (by norm_num : (0 : ℝ) ≤ (57481/2500000)))
      (add_le_add (mul_le_mul_of_nonneg_left (q565 P key) (by norm_num : (0 : ℝ) ≤ (57481/2500000)))
      (mul_le_mul_of_nonneg_left (q583 P key) (by norm_num : (0 : ℝ) ≤ (57481/2500000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q588 P key) (by norm_num : (0 : ℝ) ≤ (57481/2500000)))
      (mul_le_mul_of_nonneg_left (q597 P key) (by norm_num : (0 : ℝ) ≤ (57481/2500000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q604 P key) (by norm_num : (0 : ℝ) ≤ (57481/2500000)))
      (mul_le_mul_of_nonneg_left (q617 P key mark) (by norm_num : (0 : ℝ) ≤ (57481/2500000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q740 P) (by norm_num : (0 : ℝ) ≤ (4065937/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (q839 P) (by norm_num : (0 : ℝ) ≤ (120727/2000000)))
      (mul_le_mul_of_nonneg_left (q876 P) (by norm_num : (0 : ℝ) ≤ (94933/2000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q877 P) (by norm_num : (0 : ℝ) ≤ (448909/2500000)))
      (mul_le_mul_of_nonneg_left (q916 P) (by norm_num : (0 : ℝ) ≤ (2789861/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q925 P) (by norm_num : (0 : ℝ) ≤ (319019/5000000)))
      (mul_le_mul_of_nonneg_left (q1482 P key mark) (by norm_num : (0 : ℝ) ≤ (243197/2500000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q1566 P key mark) (by norm_num : (0 : ℝ) ≤ (94697/1250000)))
      (add_le_add (mul_le_mul_of_nonneg_left (q1692 P key mark) (by norm_num : (0 : ℝ) ≤ (46279/1000000)))
      (mul_le_mul_of_nonneg_left (q1776 P key mark) (by norm_num : (0 : ℝ) ≤ (633787/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q1804 P) (by norm_num : (0 : ℝ) ≤ (1120727/2000000)))
      (mul_le_mul_of_nonneg_left (lower0 P) (by norm_num : (0 : ℝ) ≤ (1/7500000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower1 P) (by norm_num : (0 : ℝ) ≤ (1/30000000)))
      (mul_le_mul_of_nonneg_left (lower2 P) (by norm_num : (0 : ℝ) ≤ (1/30000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower3 P) (by norm_num : (0 : ℝ) ≤ (11/150000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (upper4 P) (by norm_num : (0 : ℝ) ≤ (1/30000000)))
      (mul_le_mul_of_nonneg_left (upper5 P) (by norm_num : (0 : ℝ) ≤ (1/30000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper8 P) (by norm_num : (0 : ℝ) ≤ (1/15000000)))
      (mul_le_mul_of_nonneg_left (upper9 P) (by norm_num : (0 : ℝ) ≤ (1/15000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper10 P) (by norm_num : (0 : ℝ) ≤ (1/30000000)))
      (mul_le_mul_of_nonneg_left (upper11 P) (by norm_num : (0 : ℝ) ≤ (1/30000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower12 P) (by norm_num : (0 : ℝ) ≤ (1/25000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (lower15 P) (by norm_num : (0 : ℝ) ≤ (1/12500000)))
      (mul_le_mul_of_nonneg_left (lower16 P) (by norm_num : (0 : ℝ) ≤ (33/500000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower17 P) (by norm_num : (0 : ℝ) ≤ (13/400000000)))
      (mul_le_mul_of_nonneg_left (upper18 P) (by norm_num : (0 : ℝ) ≤ (29447/312500))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower20 P) (by norm_num : (0 : ℝ) ≤ (17/400000000)))
      (mul_le_mul_of_nonneg_left (lower21 P) (by norm_num : (0 : ℝ) ≤ (9/250000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower22 P) (by norm_num : (0 : ℝ) ≤ (39/400000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (lower25 P key) (by norm_num : (0 : ℝ) ≤ (63862553/1250000000000000)))
      (mul_le_mul_of_nonneg_left (lower27 P key) (by norm_num : (0 : ℝ) ≤ (63862553/1250000000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower33 P key) (by norm_num : (0 : ℝ) ≤ (7837/312500000000)))
      (mul_le_mul_of_nonneg_left (lower35 P key) (by norm_num : (0 : ℝ) ≤ (3939/312500000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower37 P key) (by norm_num : (0 : ℝ) ≤ (7837/312500000000)))
      (mul_le_mul_of_nonneg_left (lower39 P key) (by norm_num : (0 : ℝ) ≤ (7837/312500000000)))))))))
  have th := t6 P
  linarith only [prices,th]

include key mark in
private theorem cap14 : (40223/100000)≤theta P marks 7 := by
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q0 P key mark) (by norm_num : (0 : ℝ) ≤ (2533823/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (q19 P key mark) (by norm_num : (0 : ℝ) ≤ (29051/2500000)))
      (mul_le_mul_of_nonneg_left (q41 P) (by norm_num : (0 : ℝ) ≤ (638989/2500000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q55 P) (by norm_num : (0 : ℝ) ≤ (31619/2500000)))
      (mul_le_mul_of_nonneg_left (q57 P) (by norm_num : (0 : ℝ) ≤ (60737/250000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q89 P) (by norm_num : (0 : ℝ) ≤ (824271/10000000)))
      (mul_le_mul_of_nonneg_left (q117 P) (by norm_num : (0 : ℝ) ≤ (915933/1250000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q119 P) (by norm_num : (0 : ℝ) ≤ (334067/1250000)))
      (mul_le_mul_of_nonneg_left (q133 P) (by norm_num : (0 : ℝ) ≤ (6395581/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q147 P) (by norm_num : (0 : ℝ) ≤ (1590909/2500000)))
      (mul_le_mul_of_nonneg_left (q149 P) (by norm_num : (0 : ℝ) ≤ (6389/2000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q165 P) (by norm_num : (0 : ℝ) ≤ (2364457/5000000)))
      (mul_le_mul_of_nonneg_left (q181 P) (by norm_num : (0 : ℝ) ≤ (2364457/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q197 P) (by norm_num : (0 : ℝ) ≤ (2963789/10000000)))
      (mul_le_mul_of_nonneg_left (q199 P) (by norm_num : (0 : ℝ) ≤ (184031/10000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q213 P) (by norm_num : (0 : ℝ) ≤ (2041719/5000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (q227 P) (by norm_num : (0 : ℝ) ≤ (821843/5000000)))
      (mul_le_mul_of_nonneg_left (q259 P key mark) (by norm_num : (0 : ℝ) ≤ (304969/1250000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q558 P key) (by norm_num : (0 : ℝ) ≤ (61941/5000000)))
      (mul_le_mul_of_nonneg_left (q565 P key) (by norm_num : (0 : ℝ) ≤ (61941/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q583 P key) (by norm_num : (0 : ℝ) ≤ (61941/5000000)))
      (mul_le_mul_of_nonneg_left (q588 P key) (by norm_num : (0 : ℝ) ≤ (61941/5000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q597 P key) (by norm_num : (0 : ℝ) ≤ (61941/5000000)))
      (mul_le_mul_of_nonneg_left (q604 P key) (by norm_num : (0 : ℝ) ≤ (61941/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q617 P key mark) (by norm_num : (0 : ℝ) ≤ (61941/5000000)))
      (mul_le_mul_of_nonneg_left (q765 P) (by norm_num : (0 : ℝ) ≤ (397137/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q773 P) (by norm_num : (0 : ℝ) ≤ (301083/10000000)))
      (mul_le_mul_of_nonneg_left (q808 P) (by norm_num : (0 : ℝ) ≤ (126481/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q852 P) (by norm_num : (0 : ℝ) ≤ (1095357/5000000)))
      (mul_le_mul_of_nonneg_left (q908 P) (by norm_num : (0 : ℝ) ≤ (1095357/5000000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q1403 P key mark) (by norm_num : (0 : ℝ) ≤ (8699/625000)))
      (add_le_add (mul_le_mul_of_nonneg_left (q1529 P key mark) (by norm_num : (0 : ℝ) ≤ (177017/2000000)))
      (mul_le_mul_of_nonneg_left (q1613 P key mark) (by norm_num : (0 : ℝ) ≤ (29051/2000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q1739 P key mark) (by norm_num : (0 : ℝ) ≤ (1030339/10000000)))
      (mul_le_mul_of_nonneg_left (q1804 P) (by norm_num : (0 : ℝ) ≤ (2626481/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower0 P) (by norm_num : (0 : ℝ) ≤ (1/15000000)))
      (mul_le_mul_of_nonneg_left (lower1 P) (by norm_num : (0 : ℝ) ≤ (1/15000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower2 P) (by norm_num : (0 : ℝ) ≤ (1/15000000)))
      (mul_le_mul_of_nonneg_left (lower3 P) (by norm_num : (0 : ℝ) ≤ (1/15000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower4 P) (by norm_num : (0 : ℝ) ≤ (1/30000000)))
      (mul_le_mul_of_nonneg_left (upper5 P) (by norm_num : (0 : ℝ) ≤ (1/15000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper8 P) (by norm_num : (0 : ℝ) ≤ (1/30000000)))
      (mul_le_mul_of_nonneg_left (upper9 P) (by norm_num : (0 : ℝ) ≤ (1/30000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper10 P) (by norm_num : (0 : ℝ) ≤ (1/15000000)))
      (mul_le_mul_of_nonneg_left (upper11 P) (by norm_num : (0 : ℝ) ≤ (1/15000000)))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper12 P) (by norm_num : (0 : ℝ) ≤ (3/50000000)))
      (mul_le_mul_of_nonneg_left (upper13 P) (by norm_num : (0 : ℝ) ≤ (1/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper14 P) (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (mul_le_mul_of_nonneg_left (upper15 P) (by norm_num : (0 : ℝ) ≤ (3/50000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper16 P) (by norm_num : (0 : ℝ) ≤ (3/100000000)))
      (mul_le_mul_of_nonneg_left (upper18 P) (by norm_num : (0 : ℝ) ≤ (9/250000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper19 P) (by norm_num : (0 : ℝ) ≤ (11/250000000)))
      (mul_le_mul_of_nonneg_left (upper20 P) (by norm_num : (0 : ℝ) ≤ (31/500000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper21 P) (by norm_num : (0 : ℝ) ≤ (141/2000000000)))
      (mul_le_mul_of_nonneg_left (upper22 P) (by norm_num : (0 : ℝ) ≤ (1/200000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper25 P key) (by norm_num : (0 : ℝ) ≤ (111253/5000000000000)))
      (mul_le_mul_of_nonneg_left (upper27 P key) (by norm_num : (0 : ℝ) ≤ (280013/50000000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper33 P key) (by norm_num : (0 : ℝ) ≤ (4611/1250000000000)))
      (mul_le_mul_of_nonneg_left (upper35 P key) (by norm_num : (0 : ℝ) ≤ (1299/156250000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper37 P key) (by norm_num : (0 : ℝ) ≤ (4611/1250000000000)))
      (mul_le_mul_of_nonneg_left (upper39 P key) (by norm_num : (0 : ℝ) ≤ (4611/1250000000000)))))))))
  have th := t7 P
  linarith only [prices,th]

include key mark in
private theorem cap15 : theta P marks 7≤(9319/20000) := by
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q0 P key mark) (by norm_num : (0 : ℝ) ≤ (344167/1250000)))
      (add_le_add (mul_le_mul_of_nonneg_left (q19 P key mark) (by norm_num : (0 : ℝ) ≤ (2509599/10000000)))
      (mul_le_mul_of_nonneg_left (q37 P) (by norm_num : (0 : ℝ) ≤ (1199389/2000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q53 P) (by norm_num : (0 : ℝ) ≤ (2518767/5000000)))
      (mul_le_mul_of_nonneg_left (q69 P) (by norm_num : (0 : ℝ) ≤ (6782361/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q83 P) (by norm_num : (0 : ℝ) ≤ (4851053/10000000)))
      (mul_le_mul_of_nonneg_left (q85 P) (by norm_num : (0 : ℝ) ≤ (482827/2500000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q101 P) (by norm_num : (0 : ℝ) ≤ (2599559/5000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (q103 P) (by norm_num : (0 : ℝ) ≤ (2400441/5000000)))
      (mul_le_mul_of_nonneg_left (q167 P) (by norm_num : (0 : ℝ) ≤ (1782361/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q183 P) (by norm_num : (0 : ℝ) ≤ (445959/5000000)))
      (mul_le_mul_of_nonneg_left (q199 P) (by norm_num : (0 : ℝ) ≤ (2827601/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q215 P) (by norm_num : (0 : ℝ) ≤ (697469/2000000)))
      (mul_le_mul_of_nonneg_left (q259 P key mark) (by norm_num : (0 : ℝ) ≤ (697469/2000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q475 P key mark) (by norm_num : (0 : ℝ) ≤ (890443/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (q558 P key) (by norm_num : (0 : ℝ) ≤ (19831/2000000)))
      (mul_le_mul_of_nonneg_left (q565 P key) (by norm_num : (0 : ℝ) ≤ (19831/2000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q583 P key) (by norm_num : (0 : ℝ) ≤ (19831/2000000)))
      (mul_le_mul_of_nonneg_left (q588 P key) (by norm_num : (0 : ℝ) ≤ (19831/2000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q597 P key) (by norm_num : (0 : ℝ) ≤ (40869/5000000)))
      (mul_le_mul_of_nonneg_left (q598 P key) (by norm_num : (0 : ℝ) ≤ (17417/10000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q604 P key) (by norm_num : (0 : ℝ) ≤ (19831/2000000)))
      (mul_le_mul_of_nonneg_left (q617 P key mark) (by norm_num : (0 : ℝ) ≤ (19831/2000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q740 P) (by norm_num : (0 : ℝ) ≤ (876721/5000000)))
      (mul_le_mul_of_nonneg_left (q808 P) (by norm_num : (0 : ℝ) ≤ (20247/1000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q876 P) (by norm_num : (0 : ℝ) ≤ (100737/10000000)))
      (mul_le_mul_of_nonneg_left (q884 P) (by norm_num : (0 : ℝ) ≤ (4421/25000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q916 P) (by norm_num : (0 : ℝ) ≤ (197437/5000000)))
      (mul_le_mul_of_nonneg_left (q924 P) (by norm_num : (0 : ℝ) ≤ (1358569/10000000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q1230 P key mark) (by norm_num : (0 : ℝ) ≤ (12597/1000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (q1566 P key mark) (by norm_num : (0 : ℝ) ≤ (373111/5000000)))
      (mul_le_mul_of_nonneg_left (q1781 P key mark) (by norm_num : (0 : ℝ) ≤ (824681/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q1804 P) (by norm_num : (0 : ℝ) ≤ (520247/1000000)))
      (mul_le_mul_of_nonneg_left (upper0 P) (by norm_num : (0 : ℝ) ≤ (1/15000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper1 P) (by norm_num : (0 : ℝ) ≤ (1/15000000)))
      (mul_le_mul_of_nonneg_left (lower2 P) (by norm_num : (0 : ℝ) ≤ (1/30000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower3 P) (by norm_num : (0 : ℝ) ≤ (1/18750000)))
      (mul_le_mul_of_nonneg_left (upper4 P) (by norm_num : (0 : ℝ) ≤ (1/30000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper5 P) (by norm_num : (0 : ℝ) ≤ (1/30000000)))
      (mul_le_mul_of_nonneg_left (lower8 P) (by norm_num : (0 : ℝ) ≤ (1/30000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower9 P) (by norm_num : (0 : ℝ) ≤ (1/30000000)))
      (mul_le_mul_of_nonneg_left (lower10 P) (by norm_num : (0 : ℝ) ≤ (1/15000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower11 P) (by norm_num : (0 : ℝ) ≤ (1/15000000)))
      (mul_le_mul_of_nonneg_left (upper12 P) (by norm_num : (0 : ℝ) ≤ (1/50000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper13 P) (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (upper14 P) (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (mul_le_mul_of_nonneg_left (upper15 P) (by norm_num : (0 : ℝ) ≤ (1/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower16 P) (by norm_num : (0 : ℝ) ≤ (59/1000000000)))
      (mul_le_mul_of_nonneg_left (lower17 P) (by norm_num : (0 : ℝ) ≤ (29/1000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower18 P) (by norm_num : (0 : ℝ) ≤ (43/1000000000)))
      (mul_le_mul_of_nonneg_left (lower19 P) (by norm_num : (0 : ℝ) ≤ (1/10000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower20 P) (by norm_num : (0 : ℝ) ≤ (27/400000000)))
      (mul_le_mul_of_nonneg_left (lower21 P) (by norm_num : (0 : ℝ) ≤ (3/100000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower25 P key) (by norm_num : (0 : ℝ) ≤ (34131963/2500000000000000)))
      (mul_le_mul_of_nonneg_left (lower27 P key) (by norm_num : (0 : ℝ) ≤ (331149/25000000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower33 P key) (by norm_num : (0 : ℝ) ≤ (2699/500000000000)))
      (mul_le_mul_of_nonneg_left (lower35 P key) (by norm_num : (0 : ℝ) ≤ (29/15625000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower37 P key) (by norm_num : (0 : ℝ) ≤ (46323/10000000000000)))
      (mul_le_mul_of_nonneg_left (lower39 P key) (by norm_num : (0 : ℝ) ≤ (1199/500000000000)))))))))
  have th := t7 P
  linarith only [prices,th]

include key mark in
private theorem cap16 : (4669/10000)≤theta P marks 8 := by
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q0 P key mark) (by norm_num : (0 : ℝ) ≤ (38399/200000)))
      (add_le_add (mul_le_mul_of_nonneg_left (q19 P key mark) (by norm_num : (0 : ℝ) ≤ (419521/10000000)))
      (mul_le_mul_of_nonneg_left (q39 P) (by norm_num : (0 : ℝ) ≤ (736509/2500000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q55 P) (by norm_num : (0 : ℝ) ≤ (2939221/10000000)))
      (mul_le_mul_of_nonneg_left (q87 P) (by norm_num : (0 : ℝ) ≤ (542773/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q131 P) (by norm_num : (0 : ℝ) ≤ (1443567/2500000)))
      (mul_le_mul_of_nonneg_left (q133 P) (by norm_num : (0 : ℝ) ≤ (840127/10000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q147 P) (by norm_num : (0 : ℝ) ≤ (1322879/2000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (q163 P) (by norm_num : (0 : ℝ) ≤ (309233/625000)))
      (mul_le_mul_of_nonneg_left (q179 P) (by norm_num : (0 : ℝ) ≤ (2183307/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q181 P) (by norm_num : (0 : ℝ) ≤ (23449/100000)))
      (mul_le_mul_of_nonneg_left (q197 P) (by norm_num : (0 : ℝ) ≤ (384513/1250000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q213 P) (by norm_num : (0 : ℝ) ≤ (4021089/10000000)))
      (mul_le_mul_of_nonneg_left (q227 P) (by norm_num : (0 : ℝ) ≤ (747287/5000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q259 P key mark) (by norm_num : (0 : ℝ) ≤ (505303/2000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (q473 P key mark) (by norm_num : (0 : ℝ) ≤ (419521/10000000)))
      (mul_le_mul_of_nonneg_left (q557 P key) (by norm_num : (0 : ℝ) ≤ (114151/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q565 P key) (by norm_num : (0 : ℝ) ≤ (114151/10000000)))
      (mul_le_mul_of_nonneg_left (q583 P key) (by norm_num : (0 : ℝ) ≤ (114151/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q588 P key) (by norm_num : (0 : ℝ) ≤ (114151/10000000)))
      (mul_le_mul_of_nonneg_left (q597 P key) (by norm_num : (0 : ℝ) ≤ (114151/10000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q604 P key) (by norm_num : (0 : ℝ) ≤ (114151/10000000)))
      (mul_le_mul_of_nonneg_left (q617 P key mark) (by norm_num : (0 : ℝ) ≤ (114151/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q756 P) (by norm_num : (0 : ℝ) ≤ (828537/10000000)))
      (mul_le_mul_of_nonneg_left (q757 P) (by norm_num : (0 : ℝ) ≤ (198383/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q765 P) (by norm_num : (0 : ℝ) ≤ (198331/5000000)))
      (mul_le_mul_of_nonneg_left (q839 P) (by norm_num : (0 : ℝ) ≤ (37461/1250000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q852 P) (by norm_num : (0 : ℝ) ≤ (1009313/5000000)))
      (mul_le_mul_of_nonneg_left (q908 P) (by norm_num : (0 : ℝ) ≤ (1009313/5000000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q1487 P key mark) (by norm_num : (0 : ℝ) ≤ (8519/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (q1529 P key mark) (by norm_num : (0 : ℝ) ≤ (339233/5000000)))
      (mul_le_mul_of_nonneg_left (q1734 P key mark) (by norm_num : (0 : ℝ) ≤ (429539/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q1804 P) (by norm_num : (0 : ℝ) ≤ (662461/1250000)))
      (mul_le_mul_of_nonneg_left (upper0 P) (by norm_num : (0 : ℝ) ≤ (1/30000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper1 P) (by norm_num : (0 : ℝ) ≤ (1/30000000)))
      (mul_le_mul_of_nonneg_left (upper2 P) (by norm_num : (0 : ℝ) ≤ (1/30000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper3 P) (by norm_num : (0 : ℝ) ≤ (1/75000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (lower4 P) (by norm_num : (0 : ℝ) ≤ (1/75000000)))
      (mul_le_mul_of_nonneg_left (lower5 P) (by norm_num : (0 : ℝ) ≤ (1/30000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper8 P) (by norm_num : (0 : ℝ) ≤ (1/30000000)))
      (mul_le_mul_of_nonneg_left (upper9 P) (by norm_num : (0 : ℝ) ≤ (1/30000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper10 P) (by norm_num : (0 : ℝ) ≤ (1/15000000)))
      (mul_le_mul_of_nonneg_left (upper11 P) (by norm_num : (0 : ℝ) ≤ (1/15000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower12 P) (by norm_num : (0 : ℝ) ≤ (1/12500000)))
      (add_le_add (mul_le_mul_of_nonneg_left (upper15 P) (by norm_num : (0 : ℝ) ≤ (1/50000000)))
      (mul_le_mul_of_nonneg_left (upper16 P) (by norm_num : (0 : ℝ) ≤ (13/400000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper17 P) (by norm_num : (0 : ℝ) ≤ (27/400000000)))
      (mul_le_mul_of_nonneg_left (upper18 P) (by norm_num : (0 : ℝ) ≤ (3151591/25000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper19 P) (by norm_num : (0 : ℝ) ≤ (53/1000000000)))
      (mul_le_mul_of_nonneg_left (upper20 P) (by norm_num : (0 : ℝ) ≤ (1/20000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper21 P) (by norm_num : (0 : ℝ) ≤ (47/1000000000)))
      (mul_le_mul_of_nonneg_left (upper22 P) (by norm_num : (0 : ℝ) ≤ (3/40000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower25 P key) (by norm_num : (0 : ℝ) ≤ (356207/10000000000000)))
      (mul_le_mul_of_nonneg_left (lower27 P key) (by norm_num : (0 : ℝ) ≤ (89600487/2500000000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower33 P key) (by norm_num : (0 : ℝ) ≤ (30479/2500000000000)))
      (mul_le_mul_of_nonneg_left (lower35 P key) (by norm_num : (0 : ℝ) ≤ (1693/156250000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower37 P key) (by norm_num : (0 : ℝ) ≤ (37979/2500000000000)))
      (mul_le_mul_of_nonneg_left (lower39 P key) (by norm_num : (0 : ℝ) ≤ (37979/2500000000000)))))))))
  have th := t8 P
  linarith only [prices,th]

include key mark in
private theorem cap17 : theta P marks 8≤(5331/10000) := by
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q0 P key mark) (by norm_num : (0 : ℝ) ≤ (38399/200000)))
      (add_le_add (mul_le_mul_of_nonneg_left (q19 P key mark) (by norm_num : (0 : ℝ) ≤ (747287/5000000)))
      (mul_le_mul_of_nonneg_left (q37 P) (by norm_num : (0 : ℝ) ≤ (4021089/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q53 P) (by norm_num : (0 : ℝ) ≤ (384513/1250000)))
      (mul_le_mul_of_nonneg_left (q67 P) (by norm_num : (0 : ℝ) ≤ (2183307/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q69 P) (by norm_num : (0 : ℝ) ≤ (23449/100000)))
      (mul_le_mul_of_nonneg_left (q83 P) (by norm_num : (0 : ℝ) ≤ (309233/625000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q99 P) (by norm_num : (0 : ℝ) ≤ (1322879/2000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (q115 P) (by norm_num : (0 : ℝ) ≤ (1443567/2500000)))
      (mul_le_mul_of_nonneg_left (q117 P) (by norm_num : (0 : ℝ) ≤ (840127/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q167 P) (by norm_num : (0 : ℝ) ≤ (542773/10000000)))
      (mul_le_mul_of_nonneg_left (q199 P) (by norm_num : (0 : ℝ) ≤ (2939221/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q215 P) (by norm_num : (0 : ℝ) ≤ (736509/2500000)))
      (mul_le_mul_of_nonneg_left (q227 P) (by norm_num : (0 : ℝ) ≤ (419521/10000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q259 P key mark) (by norm_num : (0 : ℝ) ≤ (505303/2000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (q345 P key mark) (by norm_num : (0 : ℝ) ≤ (419521/10000000)))
      (mul_le_mul_of_nonneg_left (q558 P key) (by norm_num : (0 : ℝ) ≤ (114151/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q564 P key) (by norm_num : (0 : ℝ) ≤ (114151/10000000)))
      (mul_le_mul_of_nonneg_left (q583 P key) (by norm_num : (0 : ℝ) ≤ (114151/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q590 P key) (by norm_num : (0 : ℝ) ≤ (114151/10000000)))
      (mul_le_mul_of_nonneg_left (q595 P key) (by norm_num : (0 : ℝ) ≤ (114151/10000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q604 P key) (by norm_num : (0 : ℝ) ≤ (114151/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (q617 P key mark) (by norm_num : (0 : ℝ) ≤ (114151/10000000)))
      (mul_le_mul_of_nonneg_left (q740 P) (by norm_num : (0 : ℝ) ≤ (1009313/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q796 P) (by norm_num : (0 : ℝ) ≤ (1009313/5000000)))
      (mul_le_mul_of_nonneg_left (q895 P) (by norm_num : (0 : ℝ) ≤ (37461/1250000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q924 P) (by norm_num : (0 : ℝ) ≤ (828537/10000000)))
      (mul_le_mul_of_nonneg_left (q925 P) (by norm_num : (0 : ℝ) ≤ (198383/10000000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q933 P) (by norm_num : (0 : ℝ) ≤ (198331/5000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (q1566 P key mark) (by norm_num : (0 : ℝ) ≤ (429539/5000000)))
      (mul_le_mul_of_nonneg_left (q1697 P key mark) (by norm_num : (0 : ℝ) ≤ (339233/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q1781 P key mark) (by norm_num : (0 : ℝ) ≤ (8519/10000000)))
      (mul_le_mul_of_nonneg_left (q1804 P) (by norm_num : (0 : ℝ) ≤ (3633021/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower0 P) (by norm_num : (0 : ℝ) ≤ (1/75000000)))
      (mul_le_mul_of_nonneg_left (lower1 P) (by norm_num : (0 : ℝ) ≤ (1/30000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower2 P) (by norm_num : (0 : ℝ) ≤ (1/30000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (lower3 P) (by norm_num : (0 : ℝ) ≤ (17/150000000)))
      (mul_le_mul_of_nonneg_left (upper4 P) (by norm_num : (0 : ℝ) ≤ (1/30000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper5 P) (by norm_num : (0 : ℝ) ≤ (1/30000000)))
      (mul_le_mul_of_nonneg_left (lower8 P) (by norm_num : (0 : ℝ) ≤ (1/30000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower9 P) (by norm_num : (0 : ℝ) ≤ (1/30000000)))
      (mul_le_mul_of_nonneg_left (lower10 P) (by norm_num : (0 : ℝ) ≤ (1/15000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower11 P) (by norm_num : (0 : ℝ) ≤ (7/150000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (lower12 P) (by norm_num : (0 : ℝ) ≤ (1/50000000)))
      (mul_le_mul_of_nonneg_left (upper16 P) (by norm_num : (0 : ℝ) ≤ (47/1000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper17 P) (by norm_num : (0 : ℝ) ≤ (1/20000000)))
      (mul_le_mul_of_nonneg_left (upper18 P) (by norm_num : (0 : ℝ) ≤ (53/1000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper19 P) (by norm_num : (0 : ℝ) ≤ (3151591/25000000)))
      (mul_le_mul_of_nonneg_left (upper20 P) (by norm_num : (0 : ℝ) ≤ (27/400000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper21 P) (by norm_num : (0 : ℝ) ≤ (13/400000000)))
      (mul_le_mul_of_nonneg_left (upper22 P) (by norm_num : (0 : ℝ) ≤ (3/40000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower25 P key) (by norm_num : (0 : ℝ) ≤ (89600487/2500000000000000)))
      (mul_le_mul_of_nonneg_left (lower27 P key) (by norm_num : (0 : ℝ) ≤ (356207/10000000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower33 P key) (by norm_num : (0 : ℝ) ≤ (37979/2500000000000)))
      (mul_le_mul_of_nonneg_left (lower35 P key) (by norm_num : (0 : ℝ) ≤ (37979/2500000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower37 P key) (by norm_num : (0 : ℝ) ≤ (1693/156250000000)))
      (mul_le_mul_of_nonneg_left (lower39 P key) (by norm_num : (0 : ℝ) ≤ (30479/2500000000000)))))))))
  have th := t8 P
  linarith only [prices,th]

include key mark in
private theorem cap18 : (10681/20000)≤theta P marks 9 := by
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q0 P key mark) (by norm_num : (0 : ℝ) ≤ (344167/1250000)))
      (add_le_add (mul_le_mul_of_nonneg_left (q39 P) (by norm_num : (0 : ℝ) ≤ (697469/2000000)))
      (mul_le_mul_of_nonneg_left (q55 P) (by norm_num : (0 : ℝ) ≤ (2827601/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q71 P) (by norm_num : (0 : ℝ) ≤ (445959/5000000)))
      (mul_le_mul_of_nonneg_left (q87 P) (by norm_num : (0 : ℝ) ≤ (1782361/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q149 P) (by norm_num : (0 : ℝ) ≤ (2599559/5000000)))
      (mul_le_mul_of_nonneg_left (q151 P) (by norm_num : (0 : ℝ) ≤ (2400441/5000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q163 P) (by norm_num : (0 : ℝ) ≤ (4851053/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (q165 P) (by norm_num : (0 : ℝ) ≤ (482827/2500000)))
      (mul_le_mul_of_nonneg_left (q181 P) (by norm_num : (0 : ℝ) ≤ (6782361/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q197 P) (by norm_num : (0 : ℝ) ≤ (2518767/5000000)))
      (mul_le_mul_of_nonneg_left (q213 P) (by norm_num : (0 : ℝ) ≤ (1199389/2000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q227 P) (by norm_num : (0 : ℝ) ≤ (2509599/10000000)))
      (mul_le_mul_of_nonneg_left (q259 P key mark) (by norm_num : (0 : ℝ) ≤ (697469/2000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q347 P key mark) (by norm_num : (0 : ℝ) ≤ (890443/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (q558 P key) (by norm_num : (0 : ℝ) ≤ (19831/2000000)))
      (mul_le_mul_of_nonneg_left (q565 P key) (by norm_num : (0 : ℝ) ≤ (19831/2000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q583 P key) (by norm_num : (0 : ℝ) ≤ (19831/2000000)))
      (mul_le_mul_of_nonneg_left (q590 P key) (by norm_num : (0 : ℝ) ≤ (40869/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q591 P key) (by norm_num : (0 : ℝ) ≤ (17417/10000000)))
      (mul_le_mul_of_nonneg_left (q595 P key) (by norm_num : (0 : ℝ) ≤ (19831/2000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q604 P key) (by norm_num : (0 : ℝ) ≤ (19831/2000000)))
      (mul_le_mul_of_nonneg_left (q617 P key mark) (by norm_num : (0 : ℝ) ≤ (19831/2000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q748 P) (by norm_num : (0 : ℝ) ≤ (197437/5000000)))
      (mul_le_mul_of_nonneg_left (q756 P) (by norm_num : (0 : ℝ) ≤ (1358569/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q820 P) (by norm_num : (0 : ℝ) ≤ (100737/10000000)))
      (mul_le_mul_of_nonneg_left (q828 P) (by norm_num : (0 : ℝ) ≤ (4421/25000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q864 P) (by norm_num : (0 : ℝ) ≤ (20247/1000000)))
      (mul_le_mul_of_nonneg_left (q908 P) (by norm_num : (0 : ℝ) ≤ (876721/5000000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q1398 P key mark) (by norm_num : (0 : ℝ) ≤ (12597/1000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (q1487 P key mark) (by norm_num : (0 : ℝ) ≤ (824681/10000000)))
      (mul_le_mul_of_nonneg_left (q1734 P key mark) (by norm_num : (0 : ℝ) ≤ (373111/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q1804 P) (by norm_num : (0 : ℝ) ≤ (6869137/10000000)))
      (mul_le_mul_of_nonneg_left (upper0 P) (by norm_num : (0 : ℝ) ≤ (1/7500000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper1 P) (by norm_num : (0 : ℝ) ≤ (1/7500000)))
      (mul_le_mul_of_nonneg_left (upper2 P) (by norm_num : (0 : ℝ) ≤ (1/7500000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper3 P) (by norm_num : (0 : ℝ) ≤ (1/18750000)))
      (add_le_add (mul_le_mul_of_nonneg_left (lower4 P) (by norm_num : (0 : ℝ) ≤ (1/30000000)))
      (mul_le_mul_of_nonneg_left (lower5 P) (by norm_num : (0 : ℝ) ≤ (1/30000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper8 P) (by norm_num : (0 : ℝ) ≤ (1/30000000)))
      (mul_le_mul_of_nonneg_left (upper9 P) (by norm_num : (0 : ℝ) ≤ (1/30000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper10 P) (by norm_num : (0 : ℝ) ≤ (1/15000000)))
      (mul_le_mul_of_nonneg_left (upper11 P) (by norm_num : (0 : ℝ) ≤ (1/15000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower12 P) (by norm_num : (0 : ℝ) ≤ (1/50000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (upper14 P) (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (mul_le_mul_of_nonneg_left (upper15 P) (by norm_num : (0 : ℝ) ≤ (1/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower16 P) (by norm_num : (0 : ℝ) ≤ (3/100000000)))
      (mul_le_mul_of_nonneg_left (lower17 P) (by norm_num : (0 : ℝ) ≤ (27/400000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower18 P) (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (mul_le_mul_of_nonneg_left (lower19 P) (by norm_num : (0 : ℝ) ≤ (43/1000000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower20 P) (by norm_num : (0 : ℝ) ≤ (29/1000000000)))
      (mul_le_mul_of_nonneg_left (lower21 P) (by norm_num : (0 : ℝ) ≤ (59/1000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower25 P key) (by norm_num : (0 : ℝ) ≤ (331149/25000000000000)))
      (mul_le_mul_of_nonneg_left (lower27 P key) (by norm_num : (0 : ℝ) ≤ (34131963/2500000000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower33 P key) (by norm_num : (0 : ℝ) ≤ (1199/500000000000)))
      (mul_le_mul_of_nonneg_left (lower35 P key) (by norm_num : (0 : ℝ) ≤ (46323/10000000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower37 P key) (by norm_num : (0 : ℝ) ≤ (29/15625000000)))
      (mul_le_mul_of_nonneg_left (lower39 P key) (by norm_num : (0 : ℝ) ≤ (2699/500000000000)))))))))
  have th := t9 P
  linarith only [prices,th]

include key mark in
private theorem cap19 : theta P marks 9≤(59777/100000) := by
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q0 P key mark) (by norm_num : (0 : ℝ) ≤ (2533823/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (q19 P key mark) (by norm_num : (0 : ℝ) ≤ (821843/5000000)))
      (mul_le_mul_of_nonneg_left (q37 P) (by norm_num : (0 : ℝ) ≤ (243713/625000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q39 P) (by norm_num : (0 : ℝ) ≤ (184031/10000000)))
      (mul_le_mul_of_nonneg_left (q53 P) (by norm_num : (0 : ℝ) ≤ (157391/500000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q69 P) (by norm_num : (0 : ℝ) ≤ (2364457/5000000)))
      (mul_le_mul_of_nonneg_left (q85 P) (by norm_num : (0 : ℝ) ≤ (2364457/5000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q101 P) (by norm_num : (0 : ℝ) ≤ (6395581/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (q115 P) (by norm_num : (0 : ℝ) ≤ (1590909/2500000)))
      (mul_le_mul_of_nonneg_left (q117 P) (by norm_num : (0 : ℝ) ≤ (6389/2000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q133 P) (by norm_num : (0 : ℝ) ≤ (915933/1250000)))
      (mul_le_mul_of_nonneg_left (q135 P) (by norm_num : (0 : ℝ) ≤ (334067/1250000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q169 P) (by norm_num : (0 : ℝ) ≤ (824271/10000000)))
      (mul_le_mul_of_nonneg_left (q201 P) (by norm_num : (0 : ℝ) ≤ (638989/2500000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q215 P) (by norm_num : (0 : ℝ) ≤ (31619/2500000)))
      (add_le_add (mul_le_mul_of_nonneg_left (q217 P) (by norm_num : (0 : ℝ) ≤ (60737/250000)))
      (mul_le_mul_of_nonneg_left (q227 P) (by norm_num : (0 : ℝ) ≤ (29051/2500000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q259 P key mark) (by norm_num : (0 : ℝ) ≤ (304969/1250000)))
      (mul_le_mul_of_nonneg_left (q558 P key) (by norm_num : (0 : ℝ) ≤ (61941/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q565 P key) (by norm_num : (0 : ℝ) ≤ (61941/5000000)))
      (mul_le_mul_of_nonneg_left (q583 P key) (by norm_num : (0 : ℝ) ≤ (61941/5000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q590 P key) (by norm_num : (0 : ℝ) ≤ (61941/5000000)))
      (mul_le_mul_of_nonneg_left (q595 P key) (by norm_num : (0 : ℝ) ≤ (61941/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q604 P key) (by norm_num : (0 : ℝ) ≤ (61941/5000000)))
      (mul_le_mul_of_nonneg_left (q617 P key mark) (by norm_num : (0 : ℝ) ≤ (61941/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q740 P) (by norm_num : (0 : ℝ) ≤ (1095357/5000000)))
      (mul_le_mul_of_nonneg_left (q796 P) (by norm_num : (0 : ℝ) ≤ (1095357/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q864 P) (by norm_num : (0 : ℝ) ≤ (126481/5000000)))
      (mul_le_mul_of_nonneg_left (q933 P) (by norm_num : (0 : ℝ) ≤ (397137/5000000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q941 P) (by norm_num : (0 : ℝ) ≤ (301083/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (q1151 P key mark) (by norm_num : (0 : ℝ) ≤ (8699/625000)))
      (mul_le_mul_of_nonneg_left (q1487 P key mark) (by norm_num : (0 : ℝ) ≤ (6071/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q1571 P key mark) (by norm_num : (0 : ℝ) ≤ (1024269/10000000)))
      (mul_le_mul_of_nonneg_left (q1697 P key mark) (by norm_num : (0 : ℝ) ≤ (1030339/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q1804 P) (by norm_num : (0 : ℝ) ≤ (717259/2000000)))
      (mul_le_mul_of_nonneg_left (lower0 P) (by norm_num : (0 : ℝ) ≤ (11/150000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower1 P) (by norm_num : (0 : ℝ) ≤ (1/30000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (lower2 P) (by norm_num : (0 : ℝ) ≤ (1/7500000)))
      (mul_le_mul_of_nonneg_left (lower3 P) (by norm_num : (0 : ℝ) ≤ (23/150000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper4 P) (by norm_num : (0 : ℝ) ≤ (1/30000000)))
      (mul_le_mul_of_nonneg_left (upper5 P) (by norm_num : (0 : ℝ) ≤ (1/30000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower8 P) (by norm_num : (0 : ℝ) ≤ (1/30000000)))
      (mul_le_mul_of_nonneg_left (lower9 P) (by norm_num : (0 : ℝ) ≤ (1/30000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper10 P) (by norm_num : (0 : ℝ) ≤ (1/30000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (upper11 P) (by norm_num : (0 : ℝ) ≤ (1/75000000)))
      (mul_le_mul_of_nonneg_left (lower16 P) (by norm_num : (0 : ℝ) ≤ (71/2000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper17 P) (by norm_num : (0 : ℝ) ≤ (31/500000000)))
      (mul_le_mul_of_nonneg_left (upper18 P) (by norm_num : (0 : ℝ) ≤ (11/250000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper19 P) (by norm_num : (0 : ℝ) ≤ (9/250000000)))
      (mul_le_mul_of_nonneg_left (upper20 P) (by norm_num : (0 : ℝ) ≤ (17/200000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper21 P) (by norm_num : (0 : ℝ) ≤ (3/100000000)))
      (mul_le_mul_of_nonneg_left (upper22 P) (by norm_num : (0 : ℝ) ≤ (1/200000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper25 P key) (by norm_num : (0 : ℝ) ≤ (111253/5000000000000)))
      (mul_le_mul_of_nonneg_left (upper27 P key) (by norm_num : (0 : ℝ) ≤ (280013/50000000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper33 P key) (by norm_num : (0 : ℝ) ≤ (4611/1250000000000)))
      (mul_le_mul_of_nonneg_left (upper35 P key) (by norm_num : (0 : ℝ) ≤ (4611/1250000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper37 P key) (by norm_num : (0 : ℝ) ≤ (1299/156250000000)))
      (mul_le_mul_of_nonneg_left (upper39 P key) (by norm_num : (0 : ℝ) ≤ (4611/1250000000000)))))))))
  have th := t9 P
  linarith only [prices,th]

include key mark in
private theorem cap20 : (59807/100000)≤theta P marks 10 := by
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q0 P key mark) (by norm_num : (0 : ℝ) ≤ (2270301/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (q17 P key mark) (by norm_num : (0 : ℝ) ≤ (2312781/10000000)))
      (mul_le_mul_of_nonneg_left (q37 P) (by norm_num : (0 : ℝ) ≤ (1242401/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q39 P) (by norm_num : (0 : ℝ) ≤ (263087/1000000)))
      (mul_le_mul_of_nonneg_left (q53 P) (by norm_num : (0 : ℝ) ≤ (123947/500000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q87 P) (by norm_num : (0 : ℝ) ≤ (509069/10000000)))
      (mul_le_mul_of_nonneg_left (q163 P) (by norm_num : (0 : ℝ) ≤ (4871031/10000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q179 P) (by norm_num : (0 : ℝ) ≤ (907079/2500000)))
      (add_le_add (mul_le_mul_of_nonneg_left (q197 P) (by norm_num : (0 : ℝ) ≤ (2393823/10000000)))
      (mul_le_mul_of_nonneg_left (q213 P) (by norm_num : (0 : ℝ) ≤ (4297223/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q225 P) (by norm_num : (0 : ℝ) ≤ (2736733/10000000)))
      (mul_le_mul_of_nonneg_left (q257 P key mark) (by norm_num : (0 : ℝ) ≤ (220053/2500000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q259 P key mark) (by norm_num : (0 : ℝ) ≤ (340139/5000000)))
      (mul_le_mul_of_nonneg_left (q471 P key mark) (by norm_num : (0 : ℝ) ≤ (248543/2000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q558 P key) (by norm_num : (0 : ℝ) ≤ (57481/2500000)))
      (add_le_add (mul_le_mul_of_nonneg_left (q565 P key) (by norm_num : (0 : ℝ) ≤ (57481/2500000)))
      (mul_le_mul_of_nonneg_left (q583 P key) (by norm_num : (0 : ℝ) ≤ (57481/2500000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q590 P key) (by norm_num : (0 : ℝ) ≤ (57481/2500000)))
      (mul_le_mul_of_nonneg_left (q595 P key) (by norm_num : (0 : ℝ) ≤ (57481/2500000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q604 P key) (by norm_num : (0 : ℝ) ≤ (57481/2500000)))
      (mul_le_mul_of_nonneg_left (q617 P key mark) (by norm_num : (0 : ℝ) ≤ (57481/2500000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q748 P) (by norm_num : (0 : ℝ) ≤ (2789861/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (q757 P) (by norm_num : (0 : ℝ) ≤ (319019/5000000)))
      (mul_le_mul_of_nonneg_left (q820 P) (by norm_num : (0 : ℝ) ≤ (94933/2000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q821 P) (by norm_num : (0 : ℝ) ≤ (448909/2500000)))
      (mul_le_mul_of_nonneg_left (q895 P) (by norm_num : (0 : ℝ) ≤ (120727/2000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q908 P) (by norm_num : (0 : ℝ) ≤ (4065937/10000000)))
      (mul_le_mul_of_nonneg_left (q1482 P key mark) (by norm_num : (0 : ℝ) ≤ (147393/5000000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q1524 P key mark) (by norm_num : (0 : ℝ) ≤ (46279/1000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (q1566 P key mark) (by norm_num : (0 : ℝ) ≤ (243197/2500000)))
      (mul_le_mul_of_nonneg_left (q1734 P key mark) (by norm_num : (0 : ℝ) ≤ (1730363/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q1804 P) (by norm_num : (0 : ℝ) ≤ (7270301/10000000)))
      (mul_le_mul_of_nonneg_left (lower0 P) (by norm_num : (0 : ℝ) ≤ (11/75000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower1 P) (by norm_num : (0 : ℝ) ≤ (1/15000000)))
      (mul_le_mul_of_nonneg_left (lower2 P) (by norm_num : (0 : ℝ) ≤ (1/15000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower3 P) (by norm_num : (0 : ℝ) ≤ (1/9375000)))
      (add_le_add (mul_le_mul_of_nonneg_left (lower4 P) (by norm_num : (0 : ℝ) ≤ (1/30000000)))
      (mul_le_mul_of_nonneg_left (lower5 P) (by norm_num : (0 : ℝ) ≤ (1/30000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower8 P) (by norm_num : (0 : ℝ) ≤ (1/15000000)))
      (mul_le_mul_of_nonneg_left (lower9 P) (by norm_num : (0 : ℝ) ≤ (1/15000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower10 P) (by norm_num : (0 : ℝ) ≤ (1/30000000)))
      (mul_le_mul_of_nonneg_left (lower11 P) (by norm_num : (0 : ℝ) ≤ (1/30000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper12 P) (by norm_num : (0 : ℝ) ≤ (7/100000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (upper15 P) (by norm_num : (0 : ℝ) ≤ (1/100000000)))
      (mul_le_mul_of_nonneg_left (lower16 P) (by norm_num : (0 : ℝ) ≤ (9/250000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower17 P) (by norm_num : (0 : ℝ) ≤ (17/400000000)))
      (mul_le_mul_of_nonneg_left (upper19 P) (by norm_num : (0 : ℝ) ≤ (29447/312500))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower20 P) (by norm_num : (0 : ℝ) ≤ (13/400000000)))
      (mul_le_mul_of_nonneg_left (lower21 P) (by norm_num : (0 : ℝ) ≤ (1/62500000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower22 P) (by norm_num : (0 : ℝ) ≤ (19/400000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (lower25 P key) (by norm_num : (0 : ℝ) ≤ (63862553/1250000000000000)))
      (mul_le_mul_of_nonneg_left (lower27 P key) (by norm_num : (0 : ℝ) ≤ (347455129/5000000000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower33 P key) (by norm_num : (0 : ℝ) ≤ (7837/312500000000)))
      (mul_le_mul_of_nonneg_left (lower35 P key) (by norm_num : (0 : ℝ) ≤ (7837/312500000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower37 P key) (by norm_num : (0 : ℝ) ≤ (3939/312500000000)))
      (mul_le_mul_of_nonneg_left (lower39 P key) (by norm_num : (0 : ℝ) ≤ (7837/312500000000)))))))))
  have th := t10 P
  linarith only [prices,th]

include key mark in
private theorem cap21 : theta P marks 10≤(66549/100000) := by
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q0 P key mark) (by norm_num : (0 : ℝ) ≤ (1868913/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (q19 P key mark) (by norm_num : (0 : ℝ) ≤ (138989/1000000)))
      (mul_le_mul_of_nonneg_left (q37 P) (by norm_num : (0 : ℝ) ≤ (405819/2000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q39 P) (by norm_num : (0 : ℝ) ≤ (306647/5000000)))
      (mul_le_mul_of_nonneg_left (q53 P) (by norm_num : (0 : ℝ) ≤ (183467/1000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q69 P) (by norm_num : (0 : ℝ) ≤ (1585991/5000000)))
      (mul_le_mul_of_nonneg_left (q85 P) (by norm_num : (0 : ℝ) ≤ (1585991/5000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q99 P) (by norm_num : (0 : ℝ) ≤ (4838649/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (q115 P) (by norm_num : (0 : ℝ) ≤ (381247/2500000)))
      (mul_le_mul_of_nonneg_left (q117 P) (by norm_num : (0 : ℝ) ≤ (3313661/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q131 P) (by norm_num : (0 : ℝ) ≤ (6221957/10000000)))
      (mul_le_mul_of_nonneg_left (q133 P) (by norm_num : (0 : ℝ) ≤ (141679/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q147 P) (by norm_num : (0 : ℝ) ≤ (1301063/2000000)))
      (mul_le_mul_of_nonneg_left (q203 P) (by norm_num : (0 : ℝ) ≤ (83791/1250000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q217 P) (by norm_num : (0 : ℝ) ≤ (2449/31250)))
      (add_le_add (mul_le_mul_of_nonneg_left (q219 P) (by norm_num : (0 : ℝ) ≤ (58889/1250000)))
      (mul_le_mul_of_nonneg_left (q227 P) (by norm_num : (0 : ℝ) ≤ (2293/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q259 P key mark) (by norm_num : (0 : ℝ) ≤ (1252499/10000000)))
      (mul_le_mul_of_nonneg_left (q558 P key) (by norm_num : (0 : ℝ) ≤ (60697/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q564 P key) (by norm_num : (0 : ℝ) ≤ (60697/5000000)))
      (mul_le_mul_of_nonneg_left (q583 P key) (by norm_num : (0 : ℝ) ≤ (60697/5000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q590 P key) (by norm_num : (0 : ℝ) ≤ (60697/5000000)))
      (mul_le_mul_of_nonneg_left (q597 P key) (by norm_num : (0 : ℝ) ≤ (60697/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q602 P key) (by norm_num : (0 : ℝ) ≤ (60697/5000000)))
      (mul_le_mul_of_nonneg_left (q617 P key mark) (by norm_num : (0 : ℝ) ≤ (60697/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q740 P) (by norm_num : (0 : ℝ) ≤ (536681/2500000)))
      (mul_le_mul_of_nonneg_left (q796 P) (by norm_num : (0 : ℝ) ≤ (536681/2500000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q852 P) (by norm_num : (0 : ℝ) ≤ (536681/2500000)))
      (mul_le_mul_of_nonneg_left (q951 P) (by norm_num : (0 : ℝ) ≤ (159353/5000000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q1571 P key mark) (by norm_num : (0 : ℝ) ≤ (20193/200000)))
      (add_le_add (mul_le_mul_of_nonneg_left (q1739 P key mark) (by norm_num : (0 : ℝ) ≤ (2867/10000000)))
      (mul_le_mul_of_nonneg_left (q1781 P key mark) (by norm_num : (0 : ℝ) ≤ (727713/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q1804 P) (by norm_num : (0 : ℝ) ≤ (496343/2500000)))
      (mul_le_mul_of_nonneg_left (lower0 P) (by norm_num : (0 : ℝ) ≤ (11/150000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower1 P) (by norm_num : (0 : ℝ) ≤ (1/30000000)))
      (mul_le_mul_of_nonneg_left (lower2 P) (by norm_num : (0 : ℝ) ≤ (1/30000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower3 P) (by norm_num : (0 : ℝ) ≤ (1/7500000)))
      (add_le_add (mul_le_mul_of_nonneg_left (lower4 P) (by norm_num : (0 : ℝ) ≤ (1/15000000)))
      (mul_le_mul_of_nonneg_left (lower5 P) (by norm_num : (0 : ℝ) ≤ (1/15000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower6 P) (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (mul_le_mul_of_nonneg_left (lower7 P) (by norm_num : (0 : ℝ) ≤ (1/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower8 P) (by norm_num : (0 : ℝ) ≤ (1/30000000)))
      (mul_le_mul_of_nonneg_left (lower9 P) (by norm_num : (0 : ℝ) ≤ (1/30000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower10 P) (by norm_num : (0 : ℝ) ≤ (1/15000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (lower11 P) (by norm_num : (0 : ℝ) ≤ (1/15000000)))
      (mul_le_mul_of_nonneg_left (lower15 P) (by norm_num : (0 : ℝ) ≤ (3/50000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower16 P) (by norm_num : (0 : ℝ) ≤ (7/100000000)))
      (mul_le_mul_of_nonneg_left (lower17 P) (by norm_num : (0 : ℝ) ≤ (11/250000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower18 P) (by norm_num : (0 : ℝ) ≤ (51/1000000000)))
      (mul_le_mul_of_nonneg_left (lower19 P) (by norm_num : (0 : ℝ) ≤ (19/500000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper20 P) (by norm_num : (0 : ℝ) ≤ (5838799/50000000)))
      (mul_le_mul_of_nonneg_left (lower22 P) (by norm_num : (0 : ℝ) ≤ (3/50000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper25 P key) (by norm_num : (0 : ℝ) ≤ (8897/125000000000)))
      (mul_le_mul_of_nonneg_left (upper27 P key) (by norm_num : (0 : ℝ) ≤ (116977/2500000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper33 P key) (by norm_num : (0 : ℝ) ≤ (32587/1250000000000)))
      (mul_le_mul_of_nonneg_left (upper35 P key) (by norm_num : (0 : ℝ) ≤ (32587/1250000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper37 P key) (by norm_num : (0 : ℝ) ≤ (32587/1250000000000)))
      (mul_le_mul_of_nonneg_left (upper39 P key) (by norm_num : (0 : ℝ) ≤ (3633/156250000000)))))))))
  have th := t10 P
  linarith only [prices,th]

include key mark in
private theorem cap22 : (533/800)≤theta P marks 11 := by
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q0 P key mark) (by norm_num : (0 : ℝ) ≤ (2703443/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (q17 P key mark) (by norm_num : (0 : ℝ) ≤ (1044231/5000000)))
      (mul_le_mul_of_nonneg_left (q37 P) (by norm_num : (0 : ℝ) ≤ (235351/400000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q53 P) (by norm_num : (0 : ℝ) ≤ (2467011/5000000)))
      (mul_le_mul_of_nonneg_left (q69 P) (by norm_num : (0 : ℝ) ≤ (2534823/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q85 P) (by norm_num : (0 : ℝ) ≤ (208509/2500000)))
      (mul_le_mul_of_nonneg_left (q87 P) (by norm_num : (0 : ℝ) ≤ (966441/5000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q103 P) (by norm_num : (0 : ℝ) ≤ (151931/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (q119 P) (by norm_num : (0 : ℝ) ≤ (151931/10000000)))
      (mul_le_mul_of_nonneg_left (q181 P) (by norm_num : (0 : ℝ) ≤ (1019227/1250000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q197 P) (by norm_num : (0 : ℝ) ≤ (4734883/10000000)))
      (mul_le_mul_of_nonneg_left (q213 P) (by norm_num : (0 : ℝ) ≤ (2905247/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q225 P) (by norm_num : (0 : ℝ) ≤ (2015181/10000000)))
      (mul_le_mul_of_nonneg_left (q259 P key mark) (by norm_num : (0 : ℝ) ≤ (3795313/10000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q473 P key mark) (by norm_num : (0 : ℝ) ≤ (434987/2500000)))
      (add_le_add (mul_le_mul_of_nonneg_left (q558 P key) (by norm_num : (0 : ℝ) ≤ (142763/10000000)))
      (mul_le_mul_of_nonneg_left (q565 P key) (by norm_num : (0 : ℝ) ≤ (142763/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q583 P key) (by norm_num : (0 : ℝ) ≤ (142763/10000000)))
      (mul_le_mul_of_nonneg_left (q591 P key) (by norm_num : (0 : ℝ) ≤ (142763/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q597 P key) (by norm_num : (0 : ℝ) ≤ (142763/10000000)))
      (mul_le_mul_of_nonneg_left (q602 P key) (by norm_num : (0 : ℝ) ≤ (142763/10000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q617 P key mark) (by norm_num : (0 : ℝ) ≤ (142763/10000000)))
      (mul_le_mul_of_nonneg_left (q748 P) (by norm_num : (0 : ℝ) ≤ (2524597/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q812 P) (by norm_num : (0 : ℝ) ≤ (3472917/10000000)))
      (mul_le_mul_of_nonneg_left (q876 P) (by norm_num : (0 : ℝ) ≤ (467659/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q884 P) (by norm_num : (0 : ℝ) ≤ (231027/2500000)))
      (mul_le_mul_of_nonneg_left (q885 P) (by norm_num : (0 : ℝ) ≤ (113283/2000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q912 P) (by norm_num : (0 : ℝ) ≤ (58303/2000000)))
      (mul_le_mul_of_nonneg_left (q1482 P key mark) (by norm_num : (0 : ℝ) ≤ (546581/10000000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q1524 P key mark) (by norm_num : (0 : ℝ) ≤ (42199/2000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (q1566 P key mark) (by norm_num : (0 : ℝ) ≤ (316831/10000000)))
      (mul_le_mul_of_nonneg_left (q1650 P key mark) (by norm_num : (0 : ℝ) ≤ (48289/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q1734 P key mark) (by norm_num : (0 : ℝ) ≤ (244457/2500000)))
      (mul_le_mul_of_nonneg_left (q1804 P) (by norm_num : (0 : ℝ) ≤ (539053/625000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower0 P) (by norm_num : (0 : ℝ) ≤ (23/300000000)))
      (mul_le_mul_of_nonneg_left (lower1 P) (by norm_num : (0 : ℝ) ≤ (1/15000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower2 P) (by norm_num : (0 : ℝ) ≤ (1/15000000)))
      (mul_le_mul_of_nonneg_left (lower3 P) (by norm_num : (0 : ℝ) ≤ (13/150000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper4 P) (by norm_num : (0 : ℝ) ≤ (1/60000000)))
      (mul_le_mul_of_nonneg_left (lower5 P) (by norm_num : (0 : ℝ) ≤ (1/30000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower8 P) (by norm_num : (0 : ℝ) ≤ (1/15000000)))
      (mul_le_mul_of_nonneg_left (lower9 P) (by norm_num : (0 : ℝ) ≤ (1/15000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower10 P) (by norm_num : (0 : ℝ) ≤ (1/30000000)))
      (mul_le_mul_of_nonneg_left (lower11 P) (by norm_num : (0 : ℝ) ≤ (1/75000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper12 P) (by norm_num : (0 : ℝ) ≤ (1/50000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (upper15 P) (by norm_num : (0 : ℝ) ≤ (1/12500000)))
      (mul_le_mul_of_nonneg_left (lower16 P) (by norm_num : (0 : ℝ) ≤ (37/1000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower17 P) (by norm_num : (0 : ℝ) ≤ (1/250000000)))
      (mul_le_mul_of_nonneg_left (upper18 P) (by norm_num : (0 : ℝ) ≤ (1/100000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower19 P) (by norm_num : (0 : ℝ) ≤ (1/20000000)))
      (mul_le_mul_of_nonneg_left (lower20 P) (by norm_num : (0 : ℝ) ≤ (11/1000000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower21 P) (by norm_num : (0 : ℝ) ≤ (17/1000000000)))
      (mul_le_mul_of_nonneg_left (lower22 P) (by norm_num : (0 : ℝ) ≤ (1/100000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower25 P key) (by norm_num : (0 : ℝ) ≤ (158878281/5000000000000000)))
      (mul_le_mul_of_nonneg_left (lower27 P key) (by norm_num : (0 : ℝ) ≤ (125441599/2500000000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower33 P key) (by norm_num : (0 : ℝ) ≤ (36427/2500000000000)))
      (mul_le_mul_of_nonneg_left (lower35 P key) (by norm_num : (0 : ℝ) ≤ (42717/2000000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower37 P key) (by norm_num : (0 : ℝ) ≤ (36427/2500000000000)))
      (mul_le_mul_of_nonneg_left (lower39 P key) (by norm_num : (0 : ℝ) ≤ (3943/312500000000)))))))))
  have th := t11 P
  linarith only [prices,th]

include key mark in
private theorem cap23 : theta P marks 11≤(14593/20000) := by
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q0 P key mark) (by norm_num : (0 : ℝ) ≤ (2191817/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (q19 P key mark) (by norm_num : (0 : ℝ) ≤ (473011/5000000)))
      (mul_le_mul_of_nonneg_left (q39 P) (by norm_num : (0 : ℝ) ≤ (1030259/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q41 P) (by norm_num : (0 : ℝ) ≤ (121973/2500000)))
      (mul_le_mul_of_nonneg_left (q69 P) (by norm_num : (0 : ℝ) ≤ (4367967/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q85 P) (by norm_num : (0 : ℝ) ≤ (4367967/10000000)))
      (mul_le_mul_of_nonneg_left (q99 P) (by norm_num : (0 : ℝ) ≤ (29623/62500))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q101 P) (by norm_num : (0 : ℝ) ≤ (647477/5000000)))
      (mul_le_mul_of_nonneg_left (q117 P) (by norm_num : (0 : ℝ) ≤ (3017317/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q131 P) (by norm_num : (0 : ℝ) ≤ (77013/100000)))
      (mul_le_mul_of_nonneg_left (q147 P) (by norm_num : (0 : ℝ) ≤ (106313/312500)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q149 P) (by norm_num : (0 : ℝ) ≤ (859857/2000000)))
      (mul_le_mul_of_nonneg_left (q165 P) (by norm_num : (0 : ℝ) ≤ (382413/400000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q167 P) (by norm_num : (0 : ℝ) ≤ (17587/400000)))
      (mul_le_mul_of_nonneg_left (q203 P) (by norm_num : (0 : ℝ) ≤ (57213/500000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q217 P) (by norm_num : (0 : ℝ) ≤ (47463/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (q219 P) (by norm_num : (0 : ℝ) ≤ (85353/625000)))
      (mul_le_mul_of_nonneg_left (q227 P) (by norm_num : (0 : ℝ) ≤ (840981/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q259 P key mark) (by norm_num : (0 : ℝ) ≤ (57213/1000000)))
      (mul_le_mul_of_nonneg_left (q558 P key) (by norm_num : (0 : ℝ) ≤ (20203/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q565 P key) (by norm_num : (0 : ℝ) ≤ (20203/5000000)))
      (mul_le_mul_of_nonneg_left (q583 P key) (by norm_num : (0 : ℝ) ≤ (20203/5000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q590 P key) (by norm_num : (0 : ℝ) ≤ (20203/5000000)))
      (mul_le_mul_of_nonneg_left (q597 P key) (by norm_num : (0 : ℝ) ≤ (20203/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q602 P key) (by norm_num : (0 : ℝ) ≤ (20203/5000000)))
      (mul_le_mul_of_nonneg_left (q617 P key mark) (by norm_num : (0 : ℝ) ≤ (20203/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q748 P) (by norm_num : (0 : ℝ) ≤ (714541/10000000)))
      (mul_le_mul_of_nonneg_left (q796 P) (by norm_num : (0 : ℝ) ≤ (714541/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q852 P) (by norm_num : (0 : ℝ) ≤ (714541/10000000)))
      (mul_le_mul_of_nonneg_left (q920 P) (by norm_num : (0 : ℝ) ≤ (20627/2500000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q1151 P key mark) (by norm_num : (0 : ℝ) ≤ (525613/5000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (q1235 P key mark) (by norm_num : (0 : ℝ) ≤ (319/6250)))
      (mul_le_mul_of_nonneg_left (q1571 P key mark) (by norm_num : (0 : ℝ) ≤ (5251/156250)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q1781 P key mark) (by norm_num : (0 : ℝ) ≤ (5251/156250)))
      (mul_le_mul_of_nonneg_left (q1804 P) (by norm_num : (0 : ℝ) ≤ (69967/400000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower0 P) (by norm_num : (0 : ℝ) ≤ (11/150000000)))
      (mul_le_mul_of_nonneg_left (lower1 P) (by norm_num : (0 : ℝ) ≤ (1/30000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper2 P) (by norm_num : (0 : ℝ) ≤ (1/15000000)))
      (mul_le_mul_of_nonneg_left (lower3 P) (by norm_num : (0 : ℝ) ≤ (1/30000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper4 P) (by norm_num : (0 : ℝ) ≤ (1/30000000)))
      (mul_le_mul_of_nonneg_left (upper5 P) (by norm_num : (0 : ℝ) ≤ (1/30000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper8 P) (by norm_num : (0 : ℝ) ≤ (1/15000000)))
      (mul_le_mul_of_nonneg_left (lower9 P) (by norm_num : (0 : ℝ) ≤ (1/30000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper10 P) (by norm_num : (0 : ℝ) ≤ (1/30000000)))
      (mul_le_mul_of_nonneg_left (upper11 P) (by norm_num : (0 : ℝ) ≤ (1/30000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower12 P) (by norm_num : (0 : ℝ) ≤ (1/50000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (upper15 P) (by norm_num : (0 : ℝ) ≤ (1/50000000)))
      (mul_le_mul_of_nonneg_left (upper16 P) (by norm_num : (0 : ℝ) ≤ (13/400000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper17 P) (by norm_num : (0 : ℝ) ≤ (9/250000000)))
      (mul_le_mul_of_nonneg_left (upper18 P) (by norm_num : (0 : ℝ) ≤ (27/1000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper19 P) (by norm_num : (0 : ℝ) ≤ (3/100000000)))
      (mul_le_mul_of_nonneg_left (upper20 P) (by norm_num : (0 : ℝ) ≤ (3/80000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper21 P) (by norm_num : (0 : ℝ) ≤ (1/100000000)))
      (mul_le_mul_of_nonneg_left (lower22 P) (by norm_num : (0 : ℝ) ≤ (1/50000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper25 P key) (by norm_num : (0 : ℝ) ≤ (1399169/25000000000000)))
      (mul_le_mul_of_nonneg_left (upper27 P key) (by norm_num : (0 : ℝ) ≤ (1399169/25000000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper33 P key) (by norm_num : (0 : ℝ) ≤ (25063/1250000000000)))
      (mul_le_mul_of_nonneg_left (upper35 P key) (by norm_num : (0 : ℝ) ≤ (25063/1250000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper37 P key) (by norm_num : (0 : ℝ) ≤ (25063/1250000000000)))
      (mul_le_mul_of_nonneg_left (upper39 P key) (by norm_num : (0 : ℝ) ≤ (523/39062500000)))))))))
  have th := t11 P
  linarith only [prices,th]

include key mark in
private theorem cap24 : (36457/50000)≤theta P marks 12 := by
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q0 P key mark) (by norm_num : (0 : ℝ) ≤ (1434581/5000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (q17 P key mark) (by norm_num : (0 : ℝ) ≤ (7349/40000)))
      (mul_le_mul_of_nonneg_left (q37 P) (by norm_num : (0 : ℝ) ≤ (1319097/2500000)))))
      (add_le_add (mul_le_mul_of_nonneg_left (q53 P) (by norm_num : (0 : ℝ) ≤ (521161/2000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (q69 P) (by norm_num : (0 : ℝ) ≤ (796287/2500000)))
      (mul_le_mul_of_nonneg_left (q85 P) (by norm_num : (0 : ℝ) ≤ (3333333/10000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q197 P) (by norm_num : (0 : ℝ) ≤ (4420657/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (q211 P) (by norm_num : (0 : ℝ) ≤ (1385887/2000000)))
      (mul_le_mul_of_nonneg_left (q213 P) (by norm_num : (0 : ℝ) ≤ (32361/2000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q225 P) (by norm_num : (0 : ℝ) ≤ (1826051/5000000)))
      (mul_le_mul_of_nonneg_left (q257 P key mark) (by norm_num : (0 : ℝ) ≤ (1602807/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q259 P key mark) (by norm_num : (0 : ℝ) ≤ (1836331/10000000)))
      (mul_le_mul_of_nonneg_left (q345 P key mark) (by norm_num : (0 : ℝ) ≤ (29637/2000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q558 P key) (by norm_num : (0 : ℝ) ≤ (80649/2500000)))
      (add_le_add (mul_le_mul_of_nonneg_left (q565 P key) (by norm_num : (0 : ℝ) ≤ (80649/2500000)))
      (mul_le_mul_of_nonneg_left (q583 P key) (by norm_num : (0 : ℝ) ≤ (80649/2500000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q590 P key) (by norm_num : (0 : ℝ) ≤ (80649/2500000)))
      (mul_le_mul_of_nonneg_left (q597 P key) (by norm_num : (0 : ℝ) ≤ (80649/2500000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q602 P key) (by norm_num : (0 : ℝ) ≤ (80649/2500000)))
      (mul_le_mul_of_nonneg_left (q617 P key mark) (by norm_num : (0 : ℝ) ≤ (80649/2500000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q749 P) (by norm_num : (0 : ℝ) ≤ (356547/1250000)))
      (add_le_add (mul_le_mul_of_nonneg_left (q804 P) (by norm_num : (0 : ℝ) ≤ (2080481/10000000)))
      (mul_le_mul_of_nonneg_left (q812 P) (by norm_num : (0 : ℝ) ≤ (313213/2500000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q813 P) (by norm_num : (0 : ℝ) ≤ (118571/1000000)))
      (mul_le_mul_of_nonneg_left (q877 P) (by norm_num : (0 : ℝ) ≤ (563761/2000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q885 P) (by norm_num : (0 : ℝ) ≤ (33571/10000000)))
      (mul_le_mul_of_nonneg_left (q950 P) (by norm_num : (0 : ℝ) ≤ (118571/1000000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q1482 P key mark) (by norm_num : (0 : ℝ) ≤ (94697/1250000)))
      (add_le_add (mul_le_mul_of_nonneg_left (q1566 P key mark) (by norm_num : (0 : ℝ) ≤ (1670227/10000000)))
      (mul_le_mul_of_nonneg_left (q1734 P key mark) (by norm_num : (0 : ℝ) ≤ (2427803/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q1804 P) (by norm_num : (0 : ℝ) ≤ (9519043/10000000)))
      (mul_le_mul_of_nonneg_left (upper0 P) (by norm_num : (0 : ℝ) ≤ (19/300000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper1 P) (by norm_num : (0 : ℝ) ≤ (1/30000000)))
      (mul_le_mul_of_nonneg_left (upper2 P) (by norm_num : (0 : ℝ) ≤ (1/30000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper3 P) (by norm_num : (0 : ℝ) ≤ (1/300000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (upper4 P) (by norm_num : (0 : ℝ) ≤ (1/15000000)))
      (mul_le_mul_of_nonneg_left (upper5 P) (by norm_num : (0 : ℝ) ≤ (1/15000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper8 P) (by norm_num : (0 : ℝ) ≤ (1/30000000)))
      (mul_le_mul_of_nonneg_left (upper9 P) (by norm_num : (0 : ℝ) ≤ (1/30000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower10 P) (by norm_num : (0 : ℝ) ≤ (1/30000000)))
      (mul_le_mul_of_nonneg_left (lower11 P) (by norm_num : (0 : ℝ) ≤ (1/30000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower12 P) (by norm_num : (0 : ℝ) ≤ (3/100000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (upper15 P) (by norm_num : (0 : ℝ) ≤ (1/100000000)))
      (mul_le_mul_of_nonneg_left (lower16 P) (by norm_num : (0 : ℝ) ≤ (3/1000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper17 P) (by norm_num : (0 : ℝ) ≤ (49/1000000000)))
      (mul_le_mul_of_nonneg_left (upper19 P) (by norm_num : (0 : ℝ) ≤ (1/20000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper20 P) (by norm_num : (0 : ℝ) ≤ (1303/50000)))
      (mul_le_mul_of_nonneg_left (lower21 P) (by norm_num : (0 : ℝ) ≤ (1/500000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper22 P) (by norm_num : (0 : ℝ) ≤ (3/100000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (upper25 P key) (by norm_num : (0 : ℝ) ≤ (310657351/5000000000000000)))
      (mul_le_mul_of_nonneg_left (upper27 P key) (by norm_num : (0 : ℝ) ≤ (310657351/5000000000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper33 P key) (by norm_num : (0 : ℝ) ≤ (13779/625000000000)))
      (mul_le_mul_of_nonneg_left (upper35 P key) (by norm_num : (0 : ℝ) ≤ (7827/312500000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper37 P key) (by norm_num : (0 : ℝ) ≤ (13779/625000000000)))
      (mul_le_mul_of_nonneg_left (upper39 P key) (by norm_num : (0 : ℝ) ≤ (3047/156250000000)))))))))
  have th := t12 P
  linarith only [prices,th]

include key mark in
private theorem cap25 : theta P marks 12≤(39917/50000) := by
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q0 P key mark) (by norm_num : (0 : ℝ) ≤ (55463/312500)))
      (add_le_add (mul_le_mul_of_nonneg_left (q21 P key mark) (by norm_num : (0 : ℝ) ≤ (852923/10000000)))
      (mul_le_mul_of_nonneg_left (q41 P) (by norm_num : (0 : ℝ) ≤ (790271/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q43 P) (by norm_num : (0 : ℝ) ≤ (15663/2500000)))
      (mul_le_mul_of_nonneg_left (q69 P) (by norm_num : (0 : ℝ) ≤ (486479/2000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q85 P) (by norm_num : (0 : ℝ) ≤ (448649/5000000)))
      (mul_le_mul_of_nonneg_left (q87 P) (by norm_num : (0 : ℝ) ≤ (1535097/10000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q99 P) (by norm_num : (0 : ℝ) ≤ (2137517/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (q101 P) (by norm_num : (0 : ℝ) ≤ (392309/2000000)))
      (mul_le_mul_of_nonneg_left (q117 P) (by norm_num : (0 : ℝ) ≤ (4099061/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q131 P) (by norm_num : (0 : ℝ) ≤ (109417/400000)))
      (mul_le_mul_of_nonneg_left (q133 P) (by norm_num : (0 : ℝ) ≤ (3030303/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q147 P) (by norm_num : (0 : ℝ) ≤ (180179/312500)))
      (mul_le_mul_of_nonneg_left (q163 P) (by norm_num : (0 : ℝ) ≤ (1486479/2000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q179 P) (by norm_num : (0 : ℝ) ≤ (1486479/2000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (q223 P) (by norm_num : (0 : ℝ) ≤ (25241/5000000)))
      (mul_le_mul_of_nonneg_left (q229 P) (by norm_num : (0 : ℝ) ≤ (25241/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q558 P key) (by norm_num : (0 : ℝ) ≤ (3261/500000)))
      (mul_le_mul_of_nonneg_left (q562 P key) (by norm_num : (0 : ℝ) ≤ (3261/500000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q583 P key) (by norm_num : (0 : ℝ) ≤ (3261/500000)))
      (mul_le_mul_of_nonneg_left (q590 P key) (by norm_num : (0 : ℝ) ≤ (3261/500000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q597 P key) (by norm_num : (0 : ℝ) ≤ (3261/500000)))
      (mul_le_mul_of_nonneg_left (q604 P key) (by norm_num : (0 : ℝ) ≤ (3261/500000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q617 P key mark) (by norm_num : (0 : ℝ) ≤ (3261/500000)))
      (mul_le_mul_of_nonneg_left (q748 P) (by norm_num : (0 : ℝ) ≤ (288337/2500000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q796 P) (by norm_num : (0 : ℝ) ≤ (288337/2500000)))
      (mul_le_mul_of_nonneg_left (q852 P) (by norm_num : (0 : ℝ) ≤ (288337/2500000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q908 P) (by norm_num : (0 : ℝ) ≤ (288337/2500000)))
      (mul_le_mul_of_nonneg_left (q1241 P key mark) (by norm_num : (0 : ℝ) ≤ (460079/10000000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q1493 P key mark) (by norm_num : (0 : ℝ) ≤ (31551/5000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (q1577 P key mark) (by norm_num : (0 : ℝ) ≤ (135743/2500000)))
      (mul_le_mul_of_nonneg_left (q1785 P key mark) (by norm_num : (0 : ℝ) ≤ (201927/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q1804 P) (by norm_num : (0 : ℝ) ≤ (252409/10000000)))
      (mul_le_mul_of_nonneg_left (upper0 P) (by norm_num : (0 : ℝ) ≤ (7/600000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower1 P) (by norm_num : (0 : ℝ) ≤ (1/30000000)))
      (mul_le_mul_of_nonneg_left (lower2 P) (by norm_num : (0 : ℝ) ≤ (1/30000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper3 P) (by norm_num : (0 : ℝ) ≤ (1/37500000)))
      (add_le_add (mul_le_mul_of_nonneg_left (lower4 P) (by norm_num : (0 : ℝ) ≤ (1/15000000)))
      (mul_le_mul_of_nonneg_left (lower5 P) (by norm_num : (0 : ℝ) ≤ (1/15000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower6 P) (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (mul_le_mul_of_nonneg_left (lower8 P) (by norm_num : (0 : ℝ) ≤ (1/30000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower9 P) (by norm_num : (0 : ℝ) ≤ (1/30000000)))
      (mul_le_mul_of_nonneg_left (lower10 P) (by norm_num : (0 : ℝ) ≤ (1/15000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower11 P) (by norm_num : (0 : ℝ) ≤ (1/15000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (upper12 P) (by norm_num : (0 : ℝ) ≤ (1/40000000)))
      (mul_le_mul_of_nonneg_left (upper15 P) (by norm_num : (0 : ℝ) ≤ (1/25000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper16 P) (by norm_num : (0 : ℝ) ≤ (1/40000000)))
      (mul_le_mul_of_nonneg_left (lower17 P) (by norm_num : (0 : ℝ) ≤ (11/2000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper18 P) (by norm_num : (0 : ℝ) ≤ (1/250000000)))
      (mul_le_mul_of_nonneg_left (upper19 P) (by norm_num : (0 : ℝ) ≤ (7/1000000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper21 P) (by norm_num : (0 : ℝ) ≤ (28832721/200000000)))
      (mul_le_mul_of_nonneg_left (upper22 P) (by norm_num : (0 : ℝ) ≤ (19/200000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper25 P key) (by norm_num : (0 : ℝ) ≤ (6597291/156250000000000)))
      (mul_le_mul_of_nonneg_left (upper27 P key) (by norm_num : (0 : ℝ) ≤ (10552941/1000000000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper33 P key) (by norm_num : (0 : ℝ) ≤ (2331/125000000000)))
      (mul_le_mul_of_nonneg_left (upper35 P key) (by norm_num : (0 : ℝ) ≤ (2331/125000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper37 P key) (by norm_num : (0 : ℝ) ≤ (2331/125000000000)))
      (mul_le_mul_of_nonneg_left (upper39 P key) (by norm_num : (0 : ℝ) ≤ (2331/125000000000)))))))))
  have th := t12 P
  linarith only [prices,th]

include key mark in
private theorem cap26 : (15917/20000)≤theta P marks 13 := by
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q0 P key mark) (by norm_num : (0 : ℝ) ≤ (811279/2500000)))
      (add_le_add (mul_le_mul_of_nonneg_left (q37 P) (by norm_num : (0 : ℝ) ≤ (3363201/5000000)))
      (mul_le_mul_of_nonneg_left (q53 P) (by norm_num : (0 : ℝ) ≤ (5008819/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q69 P) (by norm_num : (0 : ℝ) ≤ (2023509/5000000)))
      (mul_le_mul_of_nonneg_left (q85 P) (by norm_num : (0 : ℝ) ≤ (493169/1000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q103 P) (by norm_num : (0 : ℝ) ≤ (1085087/5000000)))
      (mul_le_mul_of_nonneg_left (q119 P) (by norm_num : (0 : ℝ) ≤ (1085087/5000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q169 P) (by norm_num : (0 : ℝ) ≤ (671343/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (q213 P) (by norm_num : (0 : ℝ) ≤ (42471/10000000)))
      (mul_le_mul_of_nonneg_left (q215 P) (by norm_num : (0 : ℝ) ≤ (9957529/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q225 P) (by norm_num : (0 : ℝ) ≤ (1636799/5000000)))
      (mul_le_mul_of_nonneg_left (q257 P key mark) (by norm_num : (0 : ℝ) ≤ (45653/2500000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q259 P key mark) (by norm_num : (0 : ℝ) ≤ (654379/1000000)))
      (mul_le_mul_of_nonneg_left (q345 P key mark) (by norm_num : (0 : ℝ) ≤ (13823/156250)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q558 P key) (by norm_num : (0 : ℝ) ≤ (103739/5000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (q562 P key) (by norm_num : (0 : ℝ) ≤ (58661/10000000)))
      (mul_le_mul_of_nonneg_left (q563 P key) (by norm_num : (0 : ℝ) ≤ (148817/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q583 P key) (by norm_num : (0 : ℝ) ≤ (103739/5000000)))
      (mul_le_mul_of_nonneg_left (q590 P key) (by norm_num : (0 : ℝ) ≤ (103739/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q597 P key) (by norm_num : (0 : ℝ) ≤ (65839/5000000)))
      (mul_le_mul_of_nonneg_left (q598 P key) (by norm_num : (0 : ℝ) ≤ (75799/10000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q604 P key) (by norm_num : (0 : ℝ) ≤ (103739/5000000)))
      (mul_le_mul_of_nonneg_left (q617 P key mark) (by norm_num : (0 : ℝ) ≤ (103739/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q740 P) (by norm_num : (0 : ℝ) ≤ (369827/2500000)))
      (mul_le_mul_of_nonneg_left (q749 P) (by norm_num : (0 : ℝ) ≤ (1094849/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q804 P) (by norm_num : (0 : ℝ) ≤ (733801/2000000)))
      (mul_le_mul_of_nonneg_left (q868 P) (by norm_num : (0 : ℝ) ≤ (3709587/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q876 P) (by norm_num : (0 : ℝ) ≤ (18517/400000)))
      (mul_le_mul_of_nonneg_left (q933 P) (by norm_num : (0 : ℝ) ≤ (138903/1250000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q941 P) (by norm_num : (0 : ℝ) ≤ (361639/5000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (q1482 P key mark) (by norm_num : (0 : ℝ) ≤ (1561439/10000000)))
      (mul_le_mul_of_nonneg_left (q1655 P key mark) (by norm_num : (0 : ℝ) ≤ (839179/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q1804 P) (by norm_num : (0 : ℝ) ≤ (10839179/10000000)))
      (mul_le_mul_of_nonneg_left (lower0 P) (by norm_num : (0 : ℝ) ≤ (1/15000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower1 P) (by norm_num : (0 : ℝ) ≤ (1/15000000)))
      (mul_le_mul_of_nonneg_left (lower2 P) (by norm_num : (0 : ℝ) ≤ (1/15000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower3 P) (by norm_num : (0 : ℝ) ≤ (17/300000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (lower4 P) (by norm_num : (0 : ℝ) ≤ (1/7500000)))
      (mul_le_mul_of_nonneg_left (lower5 P) (by norm_num : (0 : ℝ) ≤ (1/7500000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper8 P) (by norm_num : (0 : ℝ) ≤ (1/30000000)))
      (mul_le_mul_of_nonneg_left (upper9 P) (by norm_num : (0 : ℝ) ≤ (1/30000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper10 P) (by norm_num : (0 : ℝ) ≤ (1/15000000)))
      (mul_le_mul_of_nonneg_left (upper11 P) (by norm_num : (0 : ℝ) ≤ (7/150000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower15 P) (by norm_num : (0 : ℝ) ≤ (1/100000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (upper16 P) (by norm_num : (0 : ℝ) ≤ (9/1000000000)))
      (mul_le_mul_of_nonneg_left (lower17 P) (by norm_num : (0 : ℝ) ≤ (9/500000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper18 P) (by norm_num : (0 : ℝ) ≤ (1/25000000)))
      (mul_le_mul_of_nonneg_left (upper19 P) (by norm_num : (0 : ℝ) ≤ (3/40000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper20 P) (by norm_num : (0 : ℝ) ≤ (27/200000000)))
      (mul_le_mul_of_nonneg_left (upper21 P) (by norm_num : (0 : ℝ) ≤ (33/2000000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper22 P) (by norm_num : (0 : ℝ) ≤ (7/200000000)))
      (mul_le_mul_of_nonneg_left (lower25 P key) (by norm_num : (0 : ℝ) ≤ (295079437/5000000000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower27 P key) (by norm_num : (0 : ℝ) ≤ (431103/12500000000000)))
      (mul_le_mul_of_nonneg_left (lower33 P key) (by norm_num : (0 : ℝ) ≤ (27331/1250000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower35 P key) (by norm_num : (0 : ℝ) ≤ (31081/1250000000000)))
      (mul_le_mul_of_nonneg_left (upper37 P key) (by norm_num : (0 : ℝ) ≤ (342947/10000000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower38 P) (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (mul_le_mul_of_nonneg_left (lower39 P key) (by norm_num : (0 : ℝ) ≤ (34831/1250000000000)))))))))
  have th := t13 P
  linarith only [prices,th]

include key mark in
private theorem cap27 : theta P marks 13≤(2159/2500) := by
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q0 P key mark) (by norm_num : (0 : ℝ) ≤ (1295417/5000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (q23 P key mark) (by norm_num : (0 : ℝ) ≤ (309339/2500000)))
      (mul_le_mul_of_nonneg_left (q41 P) (by norm_num : (0 : ℝ) ≤ (343729/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q43 P) (by norm_num : (0 : ℝ) ≤ (274949/5000000)))
      (mul_le_mul_of_nonneg_left (q57 P) (by norm_num : (0 : ℝ) ≤ (314677/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q71 P) (by norm_num : (0 : ℝ) ≤ (946043/10000000)))
      (mul_le_mul_of_nonneg_left (q87 P) (by norm_num : (0 : ℝ) ≤ (946043/10000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q101 P) (by norm_num : (0 : ℝ) ≤ (3781407/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (q117 P) (by norm_num : (0 : ℝ) ≤ (3781407/10000000)))
      (mul_le_mul_of_nonneg_left (q133 P) (by norm_num : (0 : ℝ) ≤ (267461/625000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q149 P) (by norm_num : (0 : ℝ) ≤ (267461/625000)))
      (mul_le_mul_of_nonneg_left (q163 P) (by norm_num : (0 : ℝ) ≤ (417593/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q165 P) (by norm_num : (0 : ℝ) ≤ (110569/200000)))
      (mul_le_mul_of_nonneg_left (q179 P) (by norm_num : (0 : ℝ) ≤ (5946043/10000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q195 P) (by norm_num : (0 : ℝ) ≤ (415369/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (q197 P) (by norm_num : (0 : ℝ) ≤ (8955277/10000000)))
      (mul_le_mul_of_nonneg_left (q557 P key) (by norm_num : (0 : ℝ) ≤ (150089/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q558 P key) (by norm_num : (0 : ℝ) ≤ (7349/2500000)))
      (mul_le_mul_of_nonneg_left (q563 P key) (by norm_num : (0 : ℝ) ≤ (35897/2000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q583 P key) (by norm_num : (0 : ℝ) ≤ (35897/2000000)))
      (mul_le_mul_of_nonneg_left (q590 P key) (by norm_num : (0 : ℝ) ≤ (35897/2000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q597 P key) (by norm_num : (0 : ℝ) ≤ (35897/2000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (q604 P key) (by norm_num : (0 : ℝ) ≤ (35897/2000000)))
      (mul_le_mul_of_nonneg_left (q617 P key mark) (by norm_num : (0 : ℝ) ≤ (35897/2000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q748 P) (by norm_num : (0 : ℝ) ≤ (809163/5000000)))
      (mul_le_mul_of_nonneg_left (q756 P) (by norm_num : (0 : ℝ) ≤ (1555657/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q804 P) (by norm_num : (0 : ℝ) ≤ (836589/10000000)))
      (mul_le_mul_of_nonneg_left (q805 P) (by norm_num : (0 : ℝ) ≤ (1168697/10000000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q852 P) (by norm_num : (0 : ℝ) ≤ (3173983/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (q908 P) (by norm_num : (0 : ℝ) ≤ (3173983/10000000)))
      (mul_le_mul_of_nonneg_left (q1576 P key mark) (by norm_num : (0 : ℝ) ≤ (1216003/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q1781 P key mark) (by norm_num : (0 : ℝ) ≤ (786693/10000000)))
      (mul_le_mul_of_nonneg_left (q1804 P) (by norm_num : (0 : ℝ) ≤ (786693/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper0 P) (by norm_num : (0 : ℝ) ≤ (23/300000000)))
      (mul_le_mul_of_nonneg_left (upper1 P) (by norm_num : (0 : ℝ) ≤ (1/15000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper2 P) (by norm_num : (0 : ℝ) ≤ (1/15000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (upper3 P) (by norm_num : (0 : ℝ) ≤ (7/60000000)))
      (mul_le_mul_of_nonneg_left (upper4 P) (by norm_num : (0 : ℝ) ≤ (1/30000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper5 P) (by norm_num : (0 : ℝ) ≤ (1/30000000)))
      (mul_le_mul_of_nonneg_left (upper8 P) (by norm_num : (0 : ℝ) ≤ (1/15000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper9 P) (by norm_num : (0 : ℝ) ≤ (1/15000000)))
      (mul_le_mul_of_nonneg_left (upper10 P) (by norm_num : (0 : ℝ) ≤ (1/30000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper11 P) (by norm_num : (0 : ℝ) ≤ (1/30000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (lower12 P) (by norm_num : (0 : ℝ) ≤ (1/25000000)))
      (mul_le_mul_of_nonneg_left (upper16 P) (by norm_num : (0 : ℝ) ≤ (3/40000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper17 P) (by norm_num : (0 : ℝ) ≤ (3/100000000)))
      (mul_le_mul_of_nonneg_left (upper18 P) (by norm_num : (0 : ℝ) ≤ (3/500000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper19 P) (by norm_num : (0 : ℝ) ≤ (33/1000000000)))
      (mul_le_mul_of_nonneg_left (upper20 P) (by norm_num : (0 : ℝ) ≤ (3/200000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower21 P) (by norm_num : (0 : ℝ) ≤ (3/250000000)))
      (mul_le_mul_of_nonneg_left (upper22 P) (by norm_num : (0 : ℝ) ≤ (1/20000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower25 P key) (by norm_num : (0 : ℝ) ≤ (24832401/500000000000000)))
      (mul_le_mul_of_nonneg_left (lower27 P key) (by norm_num : (0 : ℝ) ≤ (490797/25000000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower33 P key) (by norm_num : (0 : ℝ) ≤ (8713/500000000000)))
      (mul_le_mul_of_nonneg_left (lower35 P key) (by norm_num : (0 : ℝ) ≤ (8713/500000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower37 P key) (by norm_num : (0 : ℝ) ≤ (8713/500000000000)))
      (mul_le_mul_of_nonneg_left (lower39 P key) (by norm_num : (0 : ℝ) ≤ (8713/500000000000)))))))))
  have th := t13 P
  linarith only [prices,th]

include key mark in
private theorem cap28 : (85729/100000)≤theta P marks 14 := by
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q0 P key mark) (by norm_num : (0 : ℝ) ≤ (2769363/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (q37 P) (by norm_num : (0 : ℝ) ≤ (2730013/5000000)))
      (mul_le_mul_of_nonneg_left (q53 P) (by norm_num : (0 : ℝ) ≤ (3361333/10000000)))))
      (add_le_add (mul_le_mul_of_nonneg_left (q67 P) (by norm_num : (0 : ℝ) ≤ (1317219/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (q83 P) (by norm_num : (0 : ℝ) ≤ (2919/1000000)))
      (mul_le_mul_of_nonneg_left (q85 P) (by norm_num : (0 : ℝ) ≤ (310037/1000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q101 P) (by norm_num : (0 : ℝ) ≤ (1462893/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (q117 P) (by norm_num : (0 : ℝ) ≤ (1462893/10000000)))
      (mul_le_mul_of_nonneg_left (q169 P) (by norm_num : (0 : ℝ) ≤ (31447/500000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q225 P) (by norm_num : (0 : ℝ) ≤ (2269987/5000000)))
      (mul_le_mul_of_nonneg_left (q257 P key mark) (by norm_num : (0 : ℝ) ≤ (3950337/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q259 P key mark) (by norm_num : (0 : ℝ) ≤ (1509689/10000000)))
      (mul_le_mul_of_nonneg_left (q345 P key mark) (by norm_num : (0 : ℝ) ≤ (1812341/10000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q558 P key) (by norm_num : (0 : ℝ) ≤ (243719/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (q562 P key) (by norm_num : (0 : ℝ) ≤ (243719/10000000)))
      (mul_le_mul_of_nonneg_left (q583 P key) (by norm_num : (0 : ℝ) ≤ (243719/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q590 P key) (by norm_num : (0 : ℝ) ≤ (243719/10000000)))
      (mul_le_mul_of_nonneg_left (q597 P key) (by norm_num : (0 : ℝ) ≤ (243719/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q603 P key) (by norm_num : (0 : ℝ) ≤ (243719/10000000)))
      (mul_le_mul_of_nonneg_left (q617 P key mark) (by norm_num : (0 : ℝ) ≤ (243719/10000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q740 P) (by norm_num : (0 : ℝ) ≤ (538737/1250000)))
      (add_le_add (mul_le_mul_of_nonneg_left (q804 P) (by norm_num : (0 : ℝ) ≤ (538737/1250000)))
      (mul_le_mul_of_nonneg_left (q860 P) (by norm_num : (0 : ℝ) ≤ (248183/2000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q868 P) (by norm_num : (0 : ℝ) ≤ (1330717/5000000)))
      (mul_le_mul_of_nonneg_left (q869 P) (by norm_num : (0 : ℝ) ≤ (203773/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q933 P) (by norm_num : (0 : ℝ) ≤ (452629/2500000)))
      (mul_le_mul_of_nonneg_left (q1482 P key mark) (by norm_num : (0 : ℝ) ≤ (203731/1250000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q1483 P key mark) (by norm_num : (0 : ℝ) ≤ (203907/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (q1650 P key mark) (by norm_num : (0 : ℝ) ≤ (7139/2000000)))
      (mul_le_mul_of_nonneg_left (q1655 P key mark) (by norm_num : (0 : ℝ) ≤ (368547/5000000)))))
      (add_le_add (mul_le_mul_of_nonneg_left (q1804 P) (by norm_num : (0 : ℝ) ≤ (10772789/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (upper0 P) (by norm_num : (0 : ℝ) ≤ (1/30000000)))
      (mul_le_mul_of_nonneg_left (upper1 P) (by norm_num : (0 : ℝ) ≤ (1/30000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper2 P) (by norm_num : (0 : ℝ) ≤ (1/30000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (upper3 P) (by norm_num : (0 : ℝ) ≤ (1/300000000)))
      (mul_le_mul_of_nonneg_left (lower4 P) (by norm_num : (0 : ℝ) ≤ (1/30000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower5 P) (by norm_num : (0 : ℝ) ≤ (1/30000000)))
      (mul_le_mul_of_nonneg_left (upper8 P) (by norm_num : (0 : ℝ) ≤ (1/30000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper9 P) (by norm_num : (0 : ℝ) ≤ (1/30000000)))
      (mul_le_mul_of_nonneg_left (lower10 P) (by norm_num : (0 : ℝ) ≤ (1/30000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower11 P) (by norm_num : (0 : ℝ) ≤ (1/300000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (upper16 P) (by norm_num : (0 : ℝ) ≤ (11/1000000000)))
      (mul_le_mul_of_nonneg_left (lower17 P) (by norm_num : (0 : ℝ) ≤ (1/100000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower18 P) (by norm_num : (0 : ℝ) ≤ (3/500000000)))
      (mul_le_mul_of_nonneg_left (upper19 P) (by norm_num : (0 : ℝ) ≤ (1/40000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower20 P) (by norm_num : (0 : ℝ) ≤ (1/25000000)))
      (mul_le_mul_of_nonneg_left (upper21 P) (by norm_num : (0 : ℝ) ≤ (2769363/10000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower22 P) (by norm_num : (0 : ℝ) ≤ (1/50000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (upper25 P key) (by norm_num : (0 : ℝ) ≤ (51950451/5000000000000000)))
      (mul_le_mul_of_nonneg_left (upper27 P key) (by norm_num : (0 : ℝ) ≤ (5914023/1000000000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper33 P key) (by norm_num : (0 : ℝ) ≤ (12749/2500000000000)))
      (mul_le_mul_of_nonneg_left (upper35 P key) (by norm_num : (0 : ℝ) ≤ (12749/2500000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper37 P key) (by norm_num : (0 : ℝ) ≤ (5249/2500000000000)))
      (mul_le_mul_of_nonneg_left (upper39 P key) (by norm_num : (0 : ℝ) ≤ (19941/5000000000000)))))))))
  have th := t14 P
  linarith only [prices,th]

include key mark in
private theorem cap29 : theta P marks 14≤(93739/100000) := by
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q0 P key mark) (by norm_num : (0 : ℝ) ≤ (1295417/5000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (q23 P key mark) (by norm_num : (0 : ℝ) ≤ (309339/2500000)))
      (mul_le_mul_of_nonneg_left (q41 P) (by norm_num : (0 : ℝ) ≤ (343729/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q43 P) (by norm_num : (0 : ℝ) ≤ (274949/5000000)))
      (mul_le_mul_of_nonneg_left (q57 P) (by norm_num : (0 : ℝ) ≤ (314677/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q71 P) (by norm_num : (0 : ℝ) ≤ (946043/10000000)))
      (mul_le_mul_of_nonneg_left (q87 P) (by norm_num : (0 : ℝ) ≤ (946043/10000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q101 P) (by norm_num : (0 : ℝ) ≤ (3781407/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (q117 P) (by norm_num : (0 : ℝ) ≤ (3781407/10000000)))
      (mul_le_mul_of_nonneg_left (q133 P) (by norm_num : (0 : ℝ) ≤ (267461/625000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q149 P) (by norm_num : (0 : ℝ) ≤ (267461/625000)))
      (mul_le_mul_of_nonneg_left (q163 P) (by norm_num : (0 : ℝ) ≤ (5946043/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q179 P) (by norm_num : (0 : ℝ) ≤ (21509/400000)))
      (mul_le_mul_of_nonneg_left (q181 P) (by norm_num : (0 : ℝ) ≤ (5392817/10000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q195 P) (by norm_num : (0 : ℝ) ≤ (9386147/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (q211 P) (by norm_num : (0 : ℝ) ≤ 1))
      (mul_le_mul_of_nonneg_left (q557 P key) (by norm_num : (0 : ℝ) ≤ (150089/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q558 P key) (by norm_num : (0 : ℝ) ≤ (7349/2500000)))
      (mul_le_mul_of_nonneg_left (q563 P key) (by norm_num : (0 : ℝ) ≤ (35897/2000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q583 P key) (by norm_num : (0 : ℝ) ≤ (35897/2000000)))
      (mul_le_mul_of_nonneg_left (q590 P key) (by norm_num : (0 : ℝ) ≤ (35897/2000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q597 P key) (by norm_num : (0 : ℝ) ≤ (35897/2000000)))
      (mul_le_mul_of_nonneg_left (q604 P key) (by norm_num : (0 : ℝ) ≤ (35897/2000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q617 P key mark) (by norm_num : (0 : ℝ) ≤ (35897/2000000)))
      (mul_le_mul_of_nonneg_left (q748 P) (by norm_num : (0 : ℝ) ≤ (809163/5000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q756 P) (by norm_num : (0 : ℝ) ≤ (1555657/10000000)))
      (mul_le_mul_of_nonneg_left (q804 P) (by norm_num : (0 : ℝ) ≤ (836589/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q805 P) (by norm_num : (0 : ℝ) ≤ (1168697/10000000)))
      (mul_le_mul_of_nonneg_left (q852 P) (by norm_num : (0 : ℝ) ≤ (3173983/10000000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q908 P) (by norm_num : (0 : ℝ) ≤ (3173983/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (q1576 P key mark) (by norm_num : (0 : ℝ) ≤ (1216003/10000000)))
      (mul_le_mul_of_nonneg_left (q1697 P key mark) (by norm_num : (0 : ℝ) ≤ (1211/625000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q1781 P key mark) (by norm_num : (0 : ℝ) ≤ (767317/10000000)))
      (mul_le_mul_of_nonneg_left (q1804 P) (by norm_num : (0 : ℝ) ≤ (786693/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper0 P) (by norm_num : (0 : ℝ) ≤ (23/300000000)))
      (mul_le_mul_of_nonneg_left (upper1 P) (by norm_num : (0 : ℝ) ≤ (1/15000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper2 P) (by norm_num : (0 : ℝ) ≤ (1/15000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (upper3 P) (by norm_num : (0 : ℝ) ≤ (7/60000000)))
      (mul_le_mul_of_nonneg_left (upper4 P) (by norm_num : (0 : ℝ) ≤ (1/30000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper5 P) (by norm_num : (0 : ℝ) ≤ (1/30000000)))
      (mul_le_mul_of_nonneg_left (upper8 P) (by norm_num : (0 : ℝ) ≤ (1/15000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper9 P) (by norm_num : (0 : ℝ) ≤ (1/15000000)))
      (mul_le_mul_of_nonneg_left (upper10 P) (by norm_num : (0 : ℝ) ≤ (1/30000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper11 P) (by norm_num : (0 : ℝ) ≤ (1/18750000)))
      (add_le_add (mul_le_mul_of_nonneg_left (lower12 P) (by norm_num : (0 : ℝ) ≤ (3/50000000)))
      (mul_le_mul_of_nonneg_left (upper16 P) (by norm_num : (0 : ℝ) ≤ (3/40000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper17 P) (by norm_num : (0 : ℝ) ≤ (3/100000000)))
      (mul_le_mul_of_nonneg_left (upper18 P) (by norm_num : (0 : ℝ) ≤ (3/500000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (upper19 P) (by norm_num : (0 : ℝ) ≤ (33/1000000000)))
      (mul_le_mul_of_nonneg_left (upper20 P) (by norm_num : (0 : ℝ) ≤ (7/250000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower21 P) (by norm_num : (0 : ℝ) ≤ (3/200000000)))
      (mul_le_mul_of_nonneg_left (upper22 P) (by norm_num : (0 : ℝ) ≤ (1/20000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower25 P key) (by norm_num : (0 : ℝ) ≤ (24832401/500000000000000)))
      (mul_le_mul_of_nonneg_left (lower27 P key) (by norm_num : (0 : ℝ) ≤ (490797/25000000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower33 P key) (by norm_num : (0 : ℝ) ≤ (8713/500000000000)))
      (mul_le_mul_of_nonneg_left (lower35 P key) (by norm_num : (0 : ℝ) ≤ (8713/500000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower37 P key) (by norm_num : (0 : ℝ) ≤ (8713/500000000000)))
      (mul_le_mul_of_nonneg_left (lower39 P key) (by norm_num : (0 : ℝ) ≤ (8713/500000000000)))))))))
  have th := t14 P
  linarith only [prices,th]

include key mark in
private theorem cap30 : (46129/50000)≤theta P marks 15 := by
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q0 P key mark) (by norm_num : (0 : ℝ) ≤ (946729/5000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (q17 P key mark) (by norm_num : (0 : ℝ) ≤ (1983623/10000000)))
      (mul_le_mul_of_nonneg_left (q41 P) (by norm_num : (0 : ℝ) ≤ (1983623/10000000)))))
      (add_le_add (mul_le_mul_of_nonneg_left (q83 P) (by norm_num : (0 : ℝ) ≤ (3131597/5000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (q101 P) (by norm_num : (0 : ℝ) ≤ (49973/125000)))
      (mul_le_mul_of_nonneg_left (q115 P) (by norm_num : (0 : ℝ) ≤ (386263/5000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q117 P) (by norm_num : (0 : ℝ) ≤ (645063/2000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (q133 P) (by norm_num : (0 : ℝ) ≤ (1917313/10000000)))
      (mul_le_mul_of_nonneg_left (q135 P) (by norm_num : (0 : ℝ) ≤ (20693/500000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q151 P) (by norm_num : (0 : ℝ) ≤ (1165587/5000000)))
      (mul_le_mul_of_nonneg_left (q169 P) (by norm_num : (0 : ℝ) ≤ (42947/2000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q273 P key mark) (by norm_num : (0 : ℝ) ≤ (440259/2500000)))
      (mul_le_mul_of_nonneg_left (q341 P key mark) (by norm_num : (0 : ℝ) ≤ (1698503/10000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q558 P key) (by norm_num : (0 : ℝ) ≤ (6771/1000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (q562 P key) (by norm_num : (0 : ℝ) ≤ (6771/1000000)))
      (mul_le_mul_of_nonneg_left (q583 P key) (by norm_num : (0 : ℝ) ≤ (6771/1000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q590 P key) (by norm_num : (0 : ℝ) ≤ (6771/1000000)))
      (mul_le_mul_of_nonneg_left (q597 P key) (by norm_num : (0 : ℝ) ≤ (6771/1000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q605 P key) (by norm_num : (0 : ℝ) ≤ (6771/1000000)))
      (mul_le_mul_of_nonneg_left (q617 P key mark) (by norm_num : (0 : ℝ) ≤ (6771/1000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q741 P) (by norm_num : (0 : ℝ) ≤ (598687/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (q796 P) (by norm_num : (0 : ℝ) ≤ (1197373/10000000)))
      (mul_le_mul_of_nonneg_left (q860 P) (by norm_num : (0 : ℝ) ≤ (1197373/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q932 P) (by norm_num : (0 : ℝ) ≤ (1564467/10000000)))
      (mul_le_mul_of_nonneg_left (q940 P) (by norm_num : (0 : ℝ) ≤ (41339/5000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q1146 P key mark) (by norm_num : (0 : ℝ) ≤ (901647/5000000)))
      (mul_le_mul_of_nonneg_left (q1183 P key mark) (by norm_num : (0 : ℝ) ≤ (1204641/5000000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q1267 P key mark) (by norm_num : (0 : ℝ) ≤ (148391/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (q1519 P key mark) (by norm_num : (0 : ℝ) ≤ (242727/5000000)))
      (mul_le_mul_of_nonneg_left (q1650 P key mark) (by norm_num : (0 : ℝ) ≤ (195213/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q1804 P) (by norm_num : (0 : ℝ) ≤ (10195213/10000000)))
      (mul_le_mul_of_nonneg_left (lower0 P) (by norm_num : (0 : ℝ) ≤ (1/60000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower1 P) (by norm_num : (0 : ℝ) ≤ (1/15000000)))
      (mul_le_mul_of_nonneg_left (lower2 P) (by norm_num : (0 : ℝ) ≤ (1/15000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower3 P) (by norm_num : (0 : ℝ) ≤ (1/9375000)))
      (add_le_add (mul_le_mul_of_nonneg_left (lower4 P) (by norm_num : (0 : ℝ) ≤ (1/12000000)))
      (mul_le_mul_of_nonneg_left (lower5 P) (by norm_num : (0 : ℝ) ≤ (1/7500000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower7 P) (by norm_num : (0 : ℝ) ≤ (1/10000000)))
      (mul_le_mul_of_nonneg_left (upper8 P) (by norm_num : (0 : ℝ) ≤ (1/30000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower9 P) (by norm_num : (0 : ℝ) ≤ (1/15000000)))
      (mul_le_mul_of_nonneg_left (lower10 P) (by norm_num : (0 : ℝ) ≤ (1/30000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper11 P) (by norm_num : (0 : ℝ) ≤ (11/300000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (lower15 P) (by norm_num : (0 : ℝ) ≤ (7/100000000)))
      (mul_le_mul_of_nonneg_left (lower16 P) (by norm_num : (0 : ℝ) ≤ (1/20000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower17 P) (by norm_num : (0 : ℝ) ≤ (53/1000000000)))
      (mul_le_mul_of_nonneg_left (lower18 P) (by norm_num : (0 : ℝ) ≤ (1/25000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower19 P) (by norm_num : (0 : ℝ) ≤ (7/250000000)))
      (mul_le_mul_of_nonneg_left (upper21 P) (by norm_num : (0 : ℝ) ≤ (946729/5000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower22 P) (by norm_num : (0 : ℝ) ≤ (1395393/62500000)))
      (add_le_add (mul_le_mul_of_nonneg_left (lower25 P key) (by norm_num : (0 : ℝ) ≤ (44871/5000000000000)))
      (mul_le_mul_of_nonneg_left (lower27 P key) (by norm_num : (0 : ℝ) ≤ (63317679/5000000000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower33 P key) (by norm_num : (0 : ℝ) ≤ (459/250000000000)))
      (mul_le_mul_of_nonneg_left (lower35 P key) (by norm_num : (0 : ℝ) ≤ (1209/250000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower37 P key) (by norm_num : (0 : ℝ) ≤ (1209/250000000000)))
      (mul_le_mul_of_nonneg_left (lower39 P key) (by norm_num : (0 : ℝ) ≤ (1389/200000000000)))))))))
  have th := t15 P
  linarith only [prices,th]

include key mark in
private theorem cap31 : theta P marks 15≤(100931/100000) := by
  have prices := (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q0 P key mark) (by norm_num : (0 : ℝ) ≤ (2812083/10000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (q21 P key mark) (by norm_num : (0 : ℝ) ≤ (598409/5000000)))
      (mul_le_mul_of_nonneg_left (q45 P) (by norm_num : (0 : ℝ) ≤ (98067/1250000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q47 P) (by norm_num : (0 : ℝ) ≤ (206141/5000000)))
      (mul_le_mul_of_nonneg_left (q61 P) (by norm_num : (0 : ℝ) ≤ (475281/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q71 P) (by norm_num : (0 : ℝ) ≤ (119717/10000000)))
      (mul_le_mul_of_nonneg_left (q87 P) (by norm_num : (0 : ℝ) ≤ (119717/10000000))))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q101 P) (by norm_num : (0 : ℝ) ≤ (1390941/5000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (q117 P) (by norm_num : (0 : ℝ) ≤ (717/625000)))
      (mul_le_mul_of_nonneg_left (q119 P) (by norm_num : (0 : ℝ) ≤ (277041/1000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q133 P) (by norm_num : (0 : ℝ) ≤ (5117941/10000000)))
      (mul_le_mul_of_nonneg_left (q149 P) (by norm_num : (0 : ℝ) ≤ (5117941/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q163 P) (by norm_num : (0 : ℝ) ≤ (3807773/10000000)))
      (mul_le_mul_of_nonneg_left (q165 P) (by norm_num : (0 : ℝ) ≤ (2307443/10000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q181 P) (by norm_num : (0 : ℝ) ≤ (1223043/2000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (q195 P) (by norm_num : (0 : ℝ) ≤ (9524719/10000000)))
      (mul_le_mul_of_nonneg_left (q211 P) (by norm_num : (0 : ℝ) ≤ (4149321/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q213 P) (by norm_num : (0 : ℝ) ≤ (5850679/10000000)))
      (mul_le_mul_of_nonneg_left (q227 P) (by norm_num : (0 : ℝ) ≤ (1186179/2500000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q229 P) (by norm_num : (0 : ℝ) ≤ (1313821/2500000)))
      (mul_le_mul_of_nonneg_left (q557 P key) (by norm_num : (0 : ℝ) ≤ (29973/2000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q562 P key) (by norm_num : (0 : ℝ) ≤ (29973/2000000)))
      (mul_le_mul_of_nonneg_left (q584 P key) (by norm_num : (0 : ℝ) ≤ (29973/2000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q590 P key) (by norm_num : (0 : ℝ) ≤ (29973/2000000)))
      (mul_le_mul_of_nonneg_left (q597 P key) (by norm_num : (0 : ℝ) ≤ (29973/2000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q604 P key) (by norm_num : (0 : ℝ) ≤ (29973/2000000)))
      (mul_le_mul_of_nonneg_left (q617 P key mark) (by norm_num : (0 : ℝ) ≤ (29973/2000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q756 P) (by norm_num : (0 : ℝ) ≤ (3645689/10000000)))
      (mul_le_mul_of_nonneg_left (q804 P) (by norm_num : (0 : ℝ) ≤ (2650191/10000000))))))))
      (add_le_add (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q852 P) (by norm_num : (0 : ℝ) ≤ (655703/5000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (q861 P) (by norm_num : (0 : ℝ) ≤ (669393/10000000)))
      (mul_le_mul_of_nonneg_left (q908 P) (by norm_num : (0 : ℝ) ≤ (2650191/10000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (q1571 P key mark) (by norm_num : (0 : ℝ) ≤ (450961/5000000)))
      (mul_le_mul_of_nonneg_left (q1776 P key mark) (by norm_num : (0 : ℝ) ≤ (432073/10000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (q1804 P) (by norm_num : (0 : ℝ) ≤ (432073/10000000)))
      (mul_le_mul_of_nonneg_left (lower0 P) (by norm_num : (0 : ℝ) ≤ (7/300000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower1 P) (by norm_num : (0 : ℝ) ≤ (1/30000000)))
      (mul_le_mul_of_nonneg_left (lower2 P) (by norm_num : (0 : ℝ) ≤ (1/30000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower3 P) (by norm_num : (0 : ℝ) ≤ (7/75000000)))
      (mul_le_mul_of_nonneg_left (upper4 P) (by norm_num : (0 : ℝ) ≤ (1/30000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper5 P) (by norm_num : (0 : ℝ) ≤ (1/30000000)))
      (mul_le_mul_of_nonneg_left (lower8 P) (by norm_num : (0 : ℝ) ≤ (1/30000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower9 P) (by norm_num : (0 : ℝ) ≤ (1/30000000)))
      (mul_le_mul_of_nonneg_left (lower10 P) (by norm_num : (0 : ℝ) ≤ (1/15000000)))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper11 P) (by norm_num : (0 : ℝ) ≤ (1/30000000)))
      (add_le_add (mul_le_mul_of_nonneg_left (upper12 P) (by norm_num : (0 : ℝ) ≤ (7/100000000)))
      (mul_le_mul_of_nonneg_left (lower16 P) (by norm_num : (0 : ℝ) ≤ (3/50000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (upper17 P) (by norm_num : (0 : ℝ) ≤ (1/50000000)))
      (mul_le_mul_of_nonneg_left (lower18 P) (by norm_num : (0 : ℝ) ≤ (9/1000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower19 P) (by norm_num : (0 : ℝ) ≤ (11/500000000)))
      (mul_le_mul_of_nonneg_left (lower20 P) (by norm_num : (0 : ℝ) ≤ (23/1000000000))))))
      (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower21 P) (by norm_num : (0 : ℝ) ≤ (9/1000000000)))
      (mul_le_mul_of_nonneg_left (lower22 P) (by norm_num : (0 : ℝ) ≤ (11/500000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower25 P key) (by norm_num : (0 : ℝ) ≤ (107263/25000000000000)))
      (mul_le_mul_of_nonneg_left (lower27 P key) (by norm_num : (0 : ℝ) ≤ (49667059/5000000000000000)))))
      (add_le_add (add_le_add (mul_le_mul_of_nonneg_left (lower33 P key) (by norm_num : (0 : ℝ) ≤ (2307/400000000000)))
      (mul_le_mul_of_nonneg_left (lower35 P key) (by norm_num : (0 : ℝ) ≤ (2517/500000000000))))
      (add_le_add (mul_le_mul_of_nonneg_left (lower37 P key) (by norm_num : (0 : ℝ) ≤ (1017/500000000000)))
      (mul_le_mul_of_nonneg_left (lower39 P key) (by norm_num : (0 : ℝ) ≤ (2517/500000000000)))))))))
  have th := t15 P
  linarith only [prices,th]

include key mark in
theorem bounds :
    (-3387/100000)≤theta P marks 0 ∧ theta P marks 0≤(3387/100000) ∧
    (-931/100000)≤theta P marks 1 ∧ theta P marks 1≤(3871/50000) ∧
    (6261/100000)≤theta P marks 2 ∧ theta P marks 2≤(14271/100000) ∧
    (341/2500)≤theta P marks 3 ∧ theta P marks 3≤(4083/20000) ∧
    (10083/50000)≤theta P marks 4 ∧ theta P marks 4≤(13543/50000) ∧
    (5407/20000)≤theta P marks 5 ∧ theta P marks 5≤(267/800) ∧
    (33451/100000)≤theta P marks 6 ∧ theta P marks 6≤(40193/100000) ∧
    (40223/100000)≤theta P marks 7 ∧ theta P marks 7≤(9319/20000) ∧
    (4669/10000)≤theta P marks 8 ∧ theta P marks 8≤(5331/10000) ∧
    (10681/20000)≤theta P marks 9 ∧ theta P marks 9≤(59777/100000) ∧
    (59807/100000)≤theta P marks 10 ∧ theta P marks 10≤(66549/100000) ∧
    (533/800)≤theta P marks 11 ∧ theta P marks 11≤(14593/20000) ∧
    (36457/50000)≤theta P marks 12 ∧ theta P marks 12≤(39917/50000) ∧
    (15917/20000)≤theta P marks 13 ∧ theta P marks 13≤(2159/2500) ∧
    (85729/100000)≤theta P marks 14 ∧ theta P marks 14≤(93739/100000) ∧
    (46129/50000)≤theta P marks 15 ∧ theta P marks 15≤(100931/100000) :=
  ⟨cap0 P key mark, cap1 P key mark, cap2 P key mark, cap3 P key mark, cap4 P key mark, cap5 P key mark, cap6 P key mark, cap7 P key mark, cap8 P key mark, cap9 P key mark, cap10 P key mark, cap11 P key mark, cap12 P key mark, cap13 P key mark, cap14 P key mark, cap15 P key mark, cap16 P key mark, cap17 P key mark, cap18 P key mark, cap19 P key mark, cap20 P key mark, cap21 P key mark, cap22 P key mark, cap23 P key mark, cap24 P key mark, cap25 P key mark, cap26 P key mark, cap27 P key mark, cap28 P key mark, cap29 P key mark, cap30 P key mark, cap31 P key mark⟩

def window : Fin 16 → ℚ × ℚ := (fun k => match k.val with
  | 0 => ((-3387/100000),(3387/100000))
  | 1 => ((-931/100000),(3871/50000))
  | 2 => ((6261/100000),(14271/100000))
  | 3 => ((341/2500),(4083/20000))
  | 4 => ((10083/50000),(13543/50000))
  | 5 => ((5407/20000),(267/800))
  | 6 => ((33451/100000),(40193/100000))
  | 7 => ((40223/100000),(9319/20000))
  | 8 => ((4669/10000),(5331/10000))
  | 9 => ((10681/20000),(59777/100000))
  | 10 => ((59807/100000),(66549/100000))
  | 11 => ((533/800),(14593/20000))
  | 12 => ((36457/50000),(39917/50000))
  | 13 => ((15917/20000),(2159/2500))
  | 14 => ((85729/100000),(93739/100000))
  | _ => ((46129/50000),(100931/100000)))

include key mark in
theorem physical (h : Fin 16) :
    theta P marks h.val∈Set.Icc ((window h).1:ℝ) ((window h).2:ℝ) := by
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, a24, a25, a26, a27, a28, a29, a30, a31⟩ := bounds P key mark
  fin_cases h
  · change theta P marks 0∈Set.Icc (((-3387/100000) : ℚ) : ℝ) (((3387/100000) : ℚ) : ℝ)
    push_cast
    exact ⟨a0,a1⟩
  · change theta P marks 1∈Set.Icc (((-931/100000) : ℚ) : ℝ) (((3871/50000) : ℚ) : ℝ)
    push_cast
    exact ⟨a2,a3⟩
  · change theta P marks 2∈Set.Icc (((6261/100000) : ℚ) : ℝ) (((14271/100000) : ℚ) : ℝ)
    push_cast
    exact ⟨a4,a5⟩
  · change theta P marks 3∈Set.Icc (((341/2500) : ℚ) : ℝ) (((4083/20000) : ℚ) : ℝ)
    push_cast
    exact ⟨a6,a7⟩
  · change theta P marks 4∈Set.Icc (((10083/50000) : ℚ) : ℝ) (((13543/50000) : ℚ) : ℝ)
    push_cast
    exact ⟨a8,a9⟩
  · change theta P marks 5∈Set.Icc (((5407/20000) : ℚ) : ℝ) (((267/800) : ℚ) : ℝ)
    push_cast
    exact ⟨a10,a11⟩
  · change theta P marks 6∈Set.Icc (((33451/100000) : ℚ) : ℝ) (((40193/100000) : ℚ) : ℝ)
    push_cast
    exact ⟨a12,a13⟩
  · change theta P marks 7∈Set.Icc (((40223/100000) : ℚ) : ℝ) (((9319/20000) : ℚ) : ℝ)
    push_cast
    exact ⟨a14,a15⟩
  · change theta P marks 8∈Set.Icc (((4669/10000) : ℚ) : ℝ) (((5331/10000) : ℚ) : ℝ)
    push_cast
    exact ⟨a16,a17⟩
  · change theta P marks 9∈Set.Icc (((10681/20000) : ℚ) : ℝ) (((59777/100000) : ℚ) : ℝ)
    push_cast
    exact ⟨a18,a19⟩
  · change theta P marks 10∈Set.Icc (((59807/100000) : ℚ) : ℝ) (((66549/100000) : ℚ) : ℝ)
    push_cast
    exact ⟨a20,a21⟩
  · change theta P marks 11∈Set.Icc (((533/800) : ℚ) : ℝ) (((14593/20000) : ℚ) : ℝ)
    push_cast
    exact ⟨a22,a23⟩
  · change theta P marks 12∈Set.Icc (((36457/50000) : ℚ) : ℝ) (((39917/50000) : ℚ) : ℝ)
    push_cast
    exact ⟨a24,a25⟩
  · change theta P marks 13∈Set.Icc (((15917/20000) : ℚ) : ℝ) (((2159/2500) : ℚ) : ℝ)
    push_cast
    exact ⟨a26,a27⟩
  · change theta P marks 14∈Set.Icc (((85729/100000) : ℚ) : ℝ) (((93739/100000) : ℚ) : ℝ)
    push_cast
    exact ⟨a28,a29⟩
  · change theta P marks 15∈Set.Icc (((46129/50000) : ℚ) : ℝ) (((100931/100000) : ℚ) : ℝ)
    push_cast
    exact ⟨a30,a31⟩

end DiskCovering.N25.Lower.B16.Plane.Entrance.Block000
