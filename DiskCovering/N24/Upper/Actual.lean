module

public import DiskCovering.N24.Upper.CoordinateBounds
public import DiskCovering.N24.Root.ContactBinding
meta import DiskCovering.N24.Upper.CoordinateBounds
meta import DiskCovering.N24.Root.ContactBinding

@[expose] public section

namespace DiskCovering.N24.Upper
open Root (contact_0_1_8 contact_0_3_6 contact_0_4_7 contact_0_4_8 contact_0_5_6 contact_0_5_7 contact_10_17 contact_10_19 contact_11_12 contact_11_23 contact_12_20 contact_13_20 contact_13_22 contact_14_21 contact_14_23 contact_15_16 contact_15_21 contact_17_18 contact_18_22 contact_1_12_20 contact_1_8_13 contact_3_11_23 contact_3_6_14 contact_4_10_17 contact_4_7_10 contact_4_8_18 contact_5_6_15 contact_5_7_9 contact_5_9_16 contact_6_14_21 contact_7_10_19 contact_7_9_19 contact_8_13_22 contact_9_16 contact_9_19)
open Geometry.Rod (orient orient_reverse triangle_of_halfplanes)
open Geometry.Basic (InTriangle cross dot sqNorm switching_triangle_covered vsub)
open Geometry.Circle (CircularCap)
open Geometry.Rod.MeshCertificate Exact.Interval

private def orientationRows : List Face := initialFaces ++ terminalFaces

private theorem orientations_checked :
    orientationRows.all (fun f => decide (facesPositive meshBox f.a f.b f.c)) = true := by
  native_decide

private theorem mesh_oriented (a b c : ℕ) (h : (⟨a,b,c⟩ : Face) ∈ orientationRows) :
    0 < orient (meshVertex a) (meshVertex b) (meshVertex c) := by
  have accepted : decide (facesPositive meshBox a b c) = true :=
    List.all_eq_true.mp orientations_checked ⟨a, b, c⟩ h
  exact orient_of_checked (a := a) (b := b) (c := c) (of_decide_eq_true accepted)

private def inactiveRows : List (Fin 24 × Fin 24 × Fin 24) := [(0, 1, 2), (0, 2, 3), (1, 12, 2), (1, 13, 20), (2, 11, 3), (2, 12, 11), (3, 23, 14), (4, 17, 18), (5, 15, 16), (6, 21, 15), (8, 18, 22)]

private def inactiveTest (f : Fin 24 × Fin 24 × Fin 24) : Bool :=
  decide ((residualB (centerBox f.1) (centerBox f.2.1) (centerBox f.2.2) radiusBox).hi ≤ 0)

private theorem inactive_rows : inactiveRows.all inactiveTest = true := by
  native_decide

private theorem inactive_checked (a b c : Fin 24) (h : (a,b,c) ∈ inactiveRows) :
    (residualB (centerBox a) (centerBox b) (centerBox c) radiusBox).hi ≤ 0 :=
  of_decide_eq_true ((List.all_eq_true.mp inactive_rows) (a,b,c) h)

private theorem tri_swap (a b c : Point) (t : ℝ) :
    triResidual a b c t = triResidual a c b t := by
  unfold triResidual sqDist orient cross vsub
  ring

private theorem pair_swap (a b : Point) (t : ℝ) : pairResidual a b t = pairResidual b a t := by
  unfold pairResidual sqNorm dot cross
  ring

private theorem actual_pair (i : Fin 15) :
    pairResidual (centers (ownerCycle i)) (centers (ownerCycle (i+1))) (Root.exactRoot 23) = 0 := by
  fin_cases i
  · exact Root.contact_10_17
  · exact Root.contact_17_18
  · exact Root.contact_18_22
  · exact (pair_swap (centers 22) (centers 13) _).trans Root.contact_13_22
  · exact Root.contact_13_20
  · exact (pair_swap (centers 20) (centers 12) _).trans Root.contact_12_20
  · exact (pair_swap (centers 12) (centers 11) _).trans Root.contact_11_12
  · exact Root.contact_11_23
  · exact (pair_swap (centers 23) (centers 14) _).trans Root.contact_14_23
  · exact Root.contact_14_21
  · exact (pair_swap (centers 21) (centers 15) _).trans Root.contact_15_21
  · exact Root.contact_15_16
  · exact (pair_swap (centers 16) (centers 9) _).trans Root.contact_9_16
  · exact Root.contact_9_19
  · exact (pair_swap (centers 19) (centers 10) _).trans Root.contact_10_19

theorem actual_anchor (i : Fin 15) : sqNorm (anchor i) = 1 ∧
    sqDist (anchor i) (centers (ownerCycle i)) = radius^2 ∧
    sqDist (anchor i) (centers (ownerCycle (i+1))) = radius^2 := by
  have den : Exact.Interval.Contains (denomB (centerBox (ownerCycle i)) (centerBox (ownerCycle (i+1))))
      (2*cross (centers (ownerCycle i)) (centers (ownerCycle (i+1)))) := by
    simpa only [denomB, Rat.cast_ofNat] using mulBounds_contains (pointBounds_contains 2) (detB_sound (center_mem _) (center_mem _))
  have hn := Exact.Interval.ne_zero (denom_nonzeroB i) den
  have hc : cross (centers (ownerCycle i)) (centers (ownerCycle (i+1))) ≠ 0 :=
    fun h => hn (by rw [h,mul_zero])
  simpa only [anchor,Root.radius_sq] using anchor_incidences hc (actual_pair i)

theorem cap_covered (i : Fin 15) {p : Point} (hp : CircularCap (anchor i) (anchor (i+1)) p) :
    sqDist p (centers (ownerCycle (i+1))) ≤ radius^2 := by
  have hr : radius < 1 := Root.radius_lt_upper.trans (by norm_num)
  have hsmall : radius^2 < 1 := by
    have h := mul_pos (sub_pos.mpr hr) (show 0 < 1+radius by linarith [Root.radius_pos])
    nlinarith only [h]
  exact Geometry.Circle.CircularCap.distance_le (actual_anchor i).1 (actual_anchor (i+1)).1 hsmall
    (actual_anchor i).2.2.le (actual_anchor (i+1)).2.1.le hp

private theorem reverse_nonneg {a b p : Point} (h : orient a b p ≤ 0) : 0 ≤ orient b a p := by
  rw [orient_reverse a b p]
  exact neg_nonneg.mpr h

theorem classify_disk (p : Point) (hp : inUnitDisk p) :
    Geometry.Rod.MeshCertificate.Contains meshVertex initialFaces p ∨ ∃ i : Fin 15, CircularCap (anchor i) (anchor (i+1)) p := by
  by_cases exterior : ∃ i : Fin 15, orient (anchor i) (anchor (i+1)) p ≤ 0
  · obtain ⟨i,hi⟩ := exterior
    right; refine ⟨i,?_⟩
    apply cap_of_right (actual_anchor i).1 (actual_anchor (i+1)).1 _ hp hi
    exact anchor_cross_pos i
  left
  have houter (i : Fin 15) : 0 < orient (anchor i) (anchor (i+1)) p :=
    lt_of_not_ge (fun h => exterior ⟨i,h⟩)
  have side1 : 0 ≤ orient (anchor 0) (anchor 1) p := (houter 0).le
  by_cases side2 : 0 ≤ orient (anchor 0) (anchor 2) p
  case neg =>
    refine ⟨⟨24,25,26⟩, by decide +kernel, ?_⟩
    exact triangle_of_halfplanes (mesh_oriented 24 25 26
      (by decide +kernel)) side1 (houter 1).le (reverse_nonneg (le_of_not_ge side2))
  by_cases side3 : 0 ≤ orient (anchor 0) (anchor 3) p
  case neg =>
    refine ⟨⟨24,26,27⟩, by decide +kernel, ?_⟩
    exact triangle_of_halfplanes (mesh_oriented 24 26 27
      (by decide +kernel)) side2 (houter 2).le (reverse_nonneg (le_of_not_ge side3))
  by_cases side4 : 0 ≤ orient (anchor 0) (anchor 4) p
  case neg =>
    refine ⟨⟨24,27,28⟩, by decide +kernel, ?_⟩
    exact triangle_of_halfplanes (mesh_oriented 24 27 28
      (by decide +kernel)) side3 (houter 3).le (reverse_nonneg (le_of_not_ge side4))
  by_cases side5 : 0 ≤ orient (anchor 0) (anchor 5) p
  case neg =>
    refine ⟨⟨24,28,29⟩, by decide +kernel, ?_⟩
    exact triangle_of_halfplanes (mesh_oriented 24 28 29
      (by decide +kernel)) side4 (houter 4).le (reverse_nonneg (le_of_not_ge side5))
  by_cases side6 : 0 ≤ orient (anchor 0) (anchor 6) p
  case neg =>
    refine ⟨⟨24,29,30⟩, by decide +kernel, ?_⟩
    exact triangle_of_halfplanes (mesh_oriented 24 29 30
      (by decide +kernel)) side5 (houter 5).le (reverse_nonneg (le_of_not_ge side6))
  by_cases side7 : 0 ≤ orient (anchor 0) (anchor 7) p
  case neg =>
    refine ⟨⟨24,30,31⟩, by decide +kernel, ?_⟩
    exact triangle_of_halfplanes (mesh_oriented 24 30 31
      (by decide +kernel)) side6 (houter 6).le (reverse_nonneg (le_of_not_ge side7))
  by_cases side8 : 0 ≤ orient (anchor 0) (anchor 8) p
  case neg =>
    refine ⟨⟨24,31,32⟩, by decide +kernel, ?_⟩
    exact triangle_of_halfplanes (mesh_oriented 24 31 32
      (by decide +kernel)) side7 (houter 7).le (reverse_nonneg (le_of_not_ge side8))
  by_cases side9 : 0 ≤ orient (anchor 0) (anchor 9) p
  case neg =>
    refine ⟨⟨24,32,33⟩, by decide +kernel, ?_⟩
    exact triangle_of_halfplanes (mesh_oriented 24 32 33
      (by decide +kernel)) side8 (houter 8).le (reverse_nonneg (le_of_not_ge side9))
  by_cases side10 : 0 ≤ orient (anchor 0) (anchor 10) p
  case neg =>
    refine ⟨⟨24,33,34⟩, by decide +kernel, ?_⟩
    exact triangle_of_halfplanes (mesh_oriented 24 33 34
      (by decide +kernel)) side9 (houter 9).le (reverse_nonneg (le_of_not_ge side10))
  by_cases side11 : 0 ≤ orient (anchor 0) (anchor 11) p
  case neg =>
    refine ⟨⟨24,34,35⟩, by decide +kernel, ?_⟩
    exact triangle_of_halfplanes (mesh_oriented 24 34 35
      (by decide +kernel)) side10 (houter 10).le (reverse_nonneg (le_of_not_ge side11))
  by_cases side12 : 0 ≤ orient (anchor 0) (anchor 12) p
  case neg =>
    refine ⟨⟨24,35,36⟩, by decide +kernel, ?_⟩
    exact triangle_of_halfplanes (mesh_oriented 24 35 36
      (by decide +kernel)) side11 (houter 11).le (reverse_nonneg (le_of_not_ge side12))
  by_cases side13 : 0 ≤ orient (anchor 0) (anchor 13) p
  case neg =>
    refine ⟨⟨24,36,37⟩, by decide +kernel, ?_⟩
    exact triangle_of_halfplanes (mesh_oriented 24 36 37
      (by decide +kernel)) side12 (houter 12).le (reverse_nonneg (le_of_not_ge side13))
  refine ⟨⟨24,37,38⟩, by decide +kernel, ?_⟩
  exact triangle_of_halfplanes (mesh_oriented 24 37 38
    (by decide +kernel)) side13 (houter 13).le (houter 14).le

private theorem inactive_face {a b c : Fin 24}
    (h : (residualB (centerBox a) (centerBox b) (centerBox c) radiusBox).hi ≤ 0) :
    triResidual (centers a) (centers b) (centers c) (radius^2) ≤ 0 := by
  rw [Root.radius_sq]
  exact (residualB_sound (center_mem a) (center_mem b) (center_mem c) radius_mem).2.trans
    (by exact_mod_cast h)

private theorem core_terminal {a b c : Fin 24} {p : Point}
    (hd : 0 < orient (centers a) (centers b) (centers c))
    (he : triResidual (centers a) (centers b) (centers c) (radius^2) ≤ 0)
    (hx : InTriangle (centers a) (centers b) (centers c) p) :
    ∃ i : Fin 24, sqDist p (centers i) ≤ radius^2 := by
  rcases center_triangle_covered hd.ne' he hx with h | h | h
  · exact ⟨a,h⟩
  · exact ⟨b,h⟩
  · exact ⟨c,h⟩

theorem cover_terminal (f : Face) (hf : f ∈ terminalFaces) {p : Point} (hx : f.Contains meshVertex p) :
    ∃ i : Fin 24, sqDist p (centers i) ≤ radius^2 := by
  simp only [terminalFaces,List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · apply core_terminal (a := 0) (b := 1) (c := 2)
      (mesh_oriented 0 1 2 (by decide +kernel)) _ hx
    exact inactive_face (inactive_checked 0 1 2 (by decide +kernel))
  · apply core_terminal (a := 0) (b := 2) (c := 3)
      (mesh_oriented 0 2 3 (by decide +kernel)) _ hx
    exact inactive_face (inactive_checked 0 2 3 (by decide +kernel))
  · apply core_terminal (a := 0) (b := 3) (c := 6)
      (mesh_oriented 0 3 6 (by decide +kernel)) _ hx
    rw [Root.radius_sq]
    have h := Root.contact_0_3_6
    exact h.le
  · apply core_terminal (a := 0) (b := 4) (c := 8)
      (mesh_oriented 0 4 8 (by decide +kernel)) _ hx
    rw [Root.radius_sq]
    have h := Root.contact_0_4_8
    exact h.le
  · apply core_terminal (a := 0) (b := 5) (c := 7)
      (mesh_oriented 0 5 7 (by decide +kernel)) _ hx
    rw [Root.radius_sq]
    have h := Root.contact_0_5_7
    exact h.le
  · apply core_terminal (a := 0) (b := 6) (c := 5)
      (mesh_oriented 0 6 5 (by decide +kernel)) _ hx
    rw [Root.radius_sq]
    have h := Root.contact_0_5_6
    exact ((tri_swap (centers 0) (centers 6) (centers 5) _).trans h).le
  · apply core_terminal (a := 0) (b := 7) (c := 4)
      (mesh_oriented 0 7 4 (by decide +kernel)) _ hx
    rw [Root.radius_sq]
    have h := Root.contact_0_4_7
    exact ((tri_swap (centers 0) (centers 7) (centers 4) _).trans h).le
  · apply core_terminal (a := 0) (b := 8) (c := 1)
      (mesh_oriented 0 8 1 (by decide +kernel)) _ hx
    rw [Root.radius_sq]
    have h := Root.contact_0_1_8
    exact ((tri_swap (centers 0) (centers 8) (centers 1) _).trans h).le
  · apply core_terminal (a := 1) (b := 8) (c := 13)
      (mesh_oriented 1 8 13 (by decide +kernel)) _ hx
    rw [Root.radius_sq]
    have h := Root.contact_1_8_13
    exact h.le
  · apply core_terminal (a := 1) (b := 12) (c := 2)
      (mesh_oriented 1 12 2 (by decide +kernel)) _ hx
    exact inactive_face (inactive_checked 1 12 2 (by decide +kernel))
  · apply core_terminal (a := 1) (b := 13) (c := 20)
      (mesh_oriented 1 13 20 (by decide +kernel)) _ hx
    exact inactive_face (inactive_checked 1 13 20 (by decide +kernel))
  · apply core_terminal (a := 1) (b := 20) (c := 12)
      (mesh_oriented 1 20 12 (by decide +kernel)) _ hx
    rw [Root.radius_sq]
    have h := Root.contact_1_12_20
    exact ((tri_swap (centers 1) (centers 20) (centers 12) _).trans h).le
  · apply core_terminal (a := 2) (b := 11) (c := 3)
      (mesh_oriented 2 11 3 (by decide +kernel)) _ hx
    exact inactive_face (inactive_checked 2 11 3 (by decide +kernel))
  · apply core_terminal (a := 2) (b := 12) (c := 11)
      (mesh_oriented 2 12 11 (by decide +kernel)) _ hx
    exact inactive_face (inactive_checked 2 12 11 (by decide +kernel))
  · apply core_terminal (a := 3) (b := 11) (c := 23)
      (mesh_oriented 3 11 23 (by decide +kernel)) _ hx
    rw [Root.radius_sq]
    have h := Root.contact_3_11_23
    exact h.le
  · apply core_terminal (a := 3) (b := 14) (c := 6)
      (mesh_oriented 3 14 6 (by decide +kernel)) _ hx
    rw [Root.radius_sq]
    have h := Root.contact_3_6_14
    exact ((tri_swap (centers 3) (centers 14) (centers 6) _).trans h).le
  · apply core_terminal (a := 3) (b := 23) (c := 14)
      (mesh_oriented 3 23 14 (by decide +kernel)) _ hx
    exact inactive_face (inactive_checked 3 23 14 (by decide +kernel))
  · apply core_terminal (a := 4) (b := 7) (c := 10)
      (mesh_oriented 4 7 10 (by decide +kernel)) _ hx
    rw [Root.radius_sq]
    have h := Root.contact_4_7_10
    exact h.le
  · apply core_terminal (a := 4) (b := 10) (c := 17)
      (mesh_oriented 4 10 17 (by decide +kernel)) _ hx
    rw [Root.radius_sq]
    have h := Root.contact_4_10_17
    exact h.le
  · apply core_terminal (a := 4) (b := 17) (c := 18)
      (mesh_oriented 4 17 18 (by decide +kernel)) _ hx
    exact inactive_face (inactive_checked 4 17 18 (by decide +kernel))
  · apply core_terminal (a := 4) (b := 18) (c := 8)
      (mesh_oriented 4 18 8 (by decide +kernel)) _ hx
    rw [Root.radius_sq]
    have h := Root.contact_4_8_18
    exact ((tri_swap (centers 4) (centers 18) (centers 8) _).trans h).le
  · apply core_terminal (a := 5) (b := 6) (c := 15)
      (mesh_oriented 5 6 15 (by decide +kernel)) _ hx
    rw [Root.radius_sq]
    have h := Root.contact_5_6_15
    exact h.le
  · apply core_terminal (a := 5) (b := 9) (c := 7)
      (mesh_oriented 5 9 7 (by decide +kernel)) _ hx
    rw [Root.radius_sq]
    have h := Root.contact_5_7_9
    exact ((tri_swap (centers 5) (centers 9) (centers 7) _).trans h).le
  · apply core_terminal (a := 5) (b := 15) (c := 16)
      (mesh_oriented 5 15 16 (by decide +kernel)) _ hx
    exact inactive_face (inactive_checked 5 15 16 (by decide +kernel))
  · apply core_terminal (a := 5) (b := 16) (c := 9)
      (mesh_oriented 5 16 9 (by decide +kernel)) _ hx
    rw [Root.radius_sq]
    have h := Root.contact_5_9_16
    exact ((tri_swap (centers 5) (centers 16) (centers 9) _).trans h).le
  · apply core_terminal (a := 6) (b := 14) (c := 21)
      (mesh_oriented 6 14 21 (by decide +kernel)) _ hx
    rw [Root.radius_sq]
    have h := Root.contact_6_14_21
    exact h.le
  · apply core_terminal (a := 6) (b := 21) (c := 15)
      (mesh_oriented 6 21 15 (by decide +kernel)) _ hx
    exact inactive_face (inactive_checked 6 21 15 (by decide +kernel))
  · apply core_terminal (a := 7) (b := 9) (c := 19)
      (mesh_oriented 7 9 19 (by decide +kernel)) _ hx
    rw [Root.radius_sq]
    have h := Root.contact_7_9_19
    exact h.le
  · apply core_terminal (a := 7) (b := 19) (c := 10)
      (mesh_oriented 7 19 10 (by decide +kernel)) _ hx
    rw [Root.radius_sq]
    have h := Root.contact_7_10_19
    exact ((tri_swap (centers 7) (centers 19) (centers 10) _).trans h).le
  · apply core_terminal (a := 8) (b := 18) (c := 22)
      (mesh_oriented 8 18 22 (by decide +kernel)) _ hx
    exact inactive_face (inactive_checked 8 18 22 (by decide +kernel))
  · apply core_terminal (a := 8) (b := 22) (c := 13)
      (mesh_oriented 8 22 13 (by decide +kernel)) _ hx
    rw [Root.radius_sq]
    have h := Root.contact_8_13_22
    exact ((tri_swap (centers 8) (centers 22) (centers 13) _).trans h).le
  · have htri : InTriangle (centers 16) (centers 9) (anchor 12) p := (triangle_cycle.mp (triangle_reverse.mp hx))
    rcases switching_triangle_covered (actual_anchor 12).2.1.le (actual_anchor 12).2.2.le htri with h | h
    · exact ⟨16,h⟩
    · exact ⟨9,h⟩
  · have htri : InTriangle (centers 9) (anchor 13) (anchor 12) p := (triangle_reverse.mp (triangle_cycle.mp hx))
    exact ⟨9,owner_triangle_covered (actual_anchor 13).2.1.le (actual_anchor 12).2.2.le htri⟩
  · have htri : InTriangle (centers 9) (centers 19) (anchor 13) p := (triangle_reverse.mp (triangle_cycle.mp hx))
    rcases switching_triangle_covered (actual_anchor 13).2.1.le (actual_anchor 13).2.2.le htri with h | h
    · exact ⟨9,h⟩
    · exact ⟨19,h⟩
  · have htri : InTriangle (centers 19) (centers 10) (anchor 14) p := (triangle_cycle.mp (triangle_reverse.mp hx))
    rcases switching_triangle_covered (actual_anchor 14).2.1.le (actual_anchor 14).2.2.le htri with h | h
    · exact ⟨19,h⟩
    · exact ⟨10,h⟩
  · have htri : InTriangle (centers 10) (centers 17) (anchor 0) p := (triangle_reverse.mp (triangle_cycle.mp hx))
    rcases switching_triangle_covered (actual_anchor 0).2.1.le (actual_anchor 0).2.2.le htri with h | h
    · exact ⟨10,h⟩
    · exact ⟨17,h⟩
  · have htri : InTriangle (centers 10) (anchor 0) (anchor 14) p := (triangle_reverse.mp (triangle_cycle.mp hx))
    exact ⟨10,owner_triangle_covered (actual_anchor 0).2.1.le (actual_anchor 14).2.2.le htri⟩
  · have htri : InTriangle (centers 12) (centers 11) (anchor 6) p := (triangle_cycle.mp (triangle_reverse.mp hx))
    rcases switching_triangle_covered (actual_anchor 6).2.1.le (actual_anchor 6).2.2.le htri with h | h
    · exact ⟨12,h⟩
    · exact ⟨11,h⟩
  · have htri : InTriangle (centers 11) (anchor 7) (anchor 6) p := (triangle_reverse.mp (triangle_cycle.mp hx))
    exact ⟨11,owner_triangle_covered (actual_anchor 7).2.1.le (actual_anchor 6).2.2.le htri⟩
  · have htri : InTriangle (centers 11) (centers 23) (anchor 7) p := (triangle_reverse.mp (triangle_cycle.mp hx))
    rcases switching_triangle_covered (actual_anchor 7).2.1.le (actual_anchor 7).2.2.le htri with h | h
    · exact ⟨11,h⟩
    · exact ⟨23,h⟩
  · have htri : InTriangle (centers 20) (centers 12) (anchor 5) p := (triangle_cycle.mp (triangle_reverse.mp hx))
    rcases switching_triangle_covered (actual_anchor 5).2.1.le (actual_anchor 5).2.2.le htri with h | h
    · exact ⟨20,h⟩
    · exact ⟨12,h⟩
  · have htri : InTriangle (centers 12) (anchor 6) (anchor 5) p := (triangle_reverse.mp (triangle_cycle.mp hx))
    exact ⟨12,owner_triangle_covered (actual_anchor 6).2.1.le (actual_anchor 5).2.2.le htri⟩
  · have htri : InTriangle (centers 22) (centers 13) (anchor 3) p := (triangle_cycle.mp (triangle_reverse.mp hx))
    rcases switching_triangle_covered (actual_anchor 3).2.1.le (actual_anchor 3).2.2.le htri with h | h
    · exact ⟨22,h⟩
    · exact ⟨13,h⟩
  · have htri : InTriangle (centers 13) (anchor 4) (anchor 3) p := (triangle_reverse.mp (triangle_cycle.mp hx))
    exact ⟨13,owner_triangle_covered (actual_anchor 4).2.1.le (actual_anchor 3).2.2.le htri⟩
  · have htri : InTriangle (centers 13) (centers 20) (anchor 4) p := (triangle_reverse.mp (triangle_cycle.mp hx))
    rcases switching_triangle_covered (actual_anchor 4).2.1.le (actual_anchor 4).2.2.le htri with h | h
    · exact ⟨13,h⟩
    · exact ⟨20,h⟩
  · have htri : InTriangle (centers 23) (centers 14) (anchor 8) p := (triangle_cycle.mp (triangle_reverse.mp hx))
    rcases switching_triangle_covered (actual_anchor 8).2.1.le (actual_anchor 8).2.2.le htri with h | h
    · exact ⟨23,h⟩
    · exact ⟨14,h⟩
  · have htri : InTriangle (centers 14) (anchor 9) (anchor 8) p := (triangle_reverse.mp (triangle_cycle.mp hx))
    exact ⟨14,owner_triangle_covered (actual_anchor 9).2.1.le (actual_anchor 8).2.2.le htri⟩
  · have htri : InTriangle (centers 14) (centers 21) (anchor 9) p := (triangle_reverse.mp (triangle_cycle.mp hx))
    rcases switching_triangle_covered (actual_anchor 9).2.1.le (actual_anchor 9).2.2.le htri with h | h
    · exact ⟨14,h⟩
    · exact ⟨21,h⟩
  · have htri : InTriangle (centers 21) (centers 15) (anchor 10) p := (triangle_cycle.mp (triangle_reverse.mp hx))
    rcases switching_triangle_covered (actual_anchor 10).2.1.le (actual_anchor 10).2.2.le htri with h | h
    · exact ⟨21,h⟩
    · exact ⟨15,h⟩
  · have htri : InTriangle (centers 15) (anchor 11) (anchor 10) p := (triangle_reverse.mp (triangle_cycle.mp hx))
    exact ⟨15,owner_triangle_covered (actual_anchor 11).2.1.le (actual_anchor 10).2.2.le htri⟩
  · have htri : InTriangle (centers 15) (centers 16) (anchor 11) p := (triangle_reverse.mp (triangle_cycle.mp hx))
    rcases switching_triangle_covered (actual_anchor 11).2.1.le (actual_anchor 11).2.2.le htri with h | h
    · exact ⟨15,h⟩
    · exact ⟨16,h⟩
  · have htri : InTriangle (centers 16) (anchor 12) (anchor 11) p := (triangle_reverse.mp (triangle_cycle.mp hx))
    exact ⟨16,owner_triangle_covered (actual_anchor 12).2.1.le (actual_anchor 11).2.2.le htri⟩
  · have htri : InTriangle (centers 17) (anchor 1) (anchor 0) p := (triangle_reverse.mp (triangle_cycle.mp hx))
    exact ⟨17,owner_triangle_covered (actual_anchor 1).2.1.le (actual_anchor 0).2.2.le htri⟩
  · have htri : InTriangle (centers 17) (centers 18) (anchor 1) p := (triangle_reverse.mp (triangle_cycle.mp hx))
    rcases switching_triangle_covered (actual_anchor 1).2.1.le (actual_anchor 1).2.2.le htri with h | h
    · exact ⟨17,h⟩
    · exact ⟨18,h⟩
  · have htri : InTriangle (centers 18) (anchor 2) (anchor 1) p := (triangle_reverse.mp (triangle_cycle.mp hx))
    exact ⟨18,owner_triangle_covered (actual_anchor 2).2.1.le (actual_anchor 1).2.2.le htri⟩
  · have htri : InTriangle (centers 18) (centers 22) (anchor 2) p := (triangle_reverse.mp (triangle_cycle.mp hx))
    rcases switching_triangle_covered (actual_anchor 2).2.1.le (actual_anchor 2).2.2.le htri with h | h
    · exact ⟨18,h⟩
    · exact ⟨22,h⟩
  · have htri : InTriangle (centers 19) (anchor 14) (anchor 13) p := (triangle_reverse.mp (triangle_cycle.mp hx))
    exact ⟨19,owner_triangle_covered (actual_anchor 14).2.1.le (actual_anchor 13).2.2.le htri⟩
  · have htri : InTriangle (centers 20) (anchor 5) (anchor 4) p := (triangle_reverse.mp (triangle_cycle.mp hx))
    exact ⟨20,owner_triangle_covered (actual_anchor 5).2.1.le (actual_anchor 4).2.2.le htri⟩
  · have htri : InTriangle (centers 21) (anchor 10) (anchor 9) p := (triangle_reverse.mp (triangle_cycle.mp hx))
    exact ⟨21,owner_triangle_covered (actual_anchor 10).2.1.le (actual_anchor 9).2.2.le htri⟩
  · have htri : InTriangle (centers 22) (anchor 3) (anchor 2) p := (triangle_reverse.mp (triangle_cycle.mp hx))
    exact ⟨22,owner_triangle_covered (actual_anchor 3).2.1.le (actual_anchor 2).2.2.le htri⟩
  · have htri : InTriangle (centers 23) (anchor 8) (anchor 7) p := (triangle_reverse.mp (triangle_cycle.mp hx))
    exact ⟨23,owner_triangle_covered (actual_anchor 8).2.1.le (actual_anchor 7).2.2.le htri⟩

/-- The 31 center triangles, 30 belt triangles and 15 closed caps cover the unit disk. -/
theorem covers_actual : covers 24 centers radius := by
  apply Geometry.Rod.MeshCertificate.covers_of_regions (steps := meshSteps) (faces := initialFaces)
    (v := meshVertex) (cap := fun (i : Fin 15) p => CircularCap (anchor i) (anchor (i+1)) p)
    Root.radius_pos.le classify_disk all_steps_sound
  · intro f hf p hp
    exact cover_terminal f (terminal_replay f hf) hp
  · intro i p hp
    exact ⟨ownerCycle (i+1),cap_covered i hp⟩

end DiskCovering.N24.Upper
