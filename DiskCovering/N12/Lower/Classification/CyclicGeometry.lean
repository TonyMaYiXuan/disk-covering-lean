module

public import DiskCovering.N12.Lower.Classification.GraphRealization
public import DiskCovering.N12.Root.Thresholds

@[expose] public section

namespace DiskCovering.N12.Lower.Classification
open Root (angleCap)
open Geometry.Basic (Rotation dot length sqNorm)
open scoped BigOperators
open Exact.Interval.GapAngleBox

def cyclicNext {B : ℕ} (i : Fin B) : Fin B :=
  ⟨(i.val+1)%B,Nat.mod_lt _ (by have h := i.isLt; omega)⟩

def boundarySite {B I : ℕ} (i : Fin B) : Fin (B+I) :=
  ⟨i.val,by have h := i.isLt; omega⟩

noncomputable section

def angleRotation (t : ℝ) : Rotation :=
  ⟨Real.cos t,Real.sin t,by nlinarith [Real.sin_sq_add_cos_sq t]⟩

def turn (t : ℝ) (p : Point) : Point := (angleRotation t).apply p

def mirror (p : Point) : Point := (p.1,-p.2)

theorem turn_zero (p : Point) : turn 0 p = p := by simp [turn,angleRotation,Geometry.Basic.Rotation.apply]

theorem turn_add (s t : ℝ) (p : Point) : turn s (turn t p) = turn (s+t) p := by
  apply Prod.ext <;> simp only [turn,angleRotation,Geometry.Basic.Rotation.apply,
    Real.sin_add,Real.cos_add] <;> ring

theorem mirror_turn (t : ℝ) (p : Point) : mirror (turn t p) = turn (-t) (mirror p) := by
  apply Prod.ext <;> simp only [turn,angleRotation,Geometry.Basic.Rotation.apply,mirror,
    Real.sin_neg,Real.cos_neg] <;> ring

theorem mirror_reverse_step (t : ℝ) (p : Point) :
    turn t (mirror (turn t p)) = mirror p := by
  rw [mirror_turn,turn_add]
  simpa only [add_neg_cancel] using turn_zero (mirror p)

theorem mirror_sqDist (p q : Point) : sqDist (mirror p) (mirror q) = sqDist p q := by
  unfold mirror sqDist
  ring

theorem mirror_sqNorm (p : Point) : sqNorm (mirror p) = sqNorm p := by
  unfold mirror sqNorm
  ring

theorem turn_unitPoint (t a : ℝ) :
    turn t (Geometry.Wheel.RelativeBoundaryAngle.unitPoint a) = Geometry.Wheel.RelativeBoundaryAngle.unitPoint (t+a) := by
  apply Prod.ext <;> simp only [turn,angleRotation,Geometry.Basic.Rotation.apply,
    Geometry.Wheel.RelativeBoundaryAngle.unitPoint,Geometry.Wheel.PolarChordDistance.polarPoint,one_mul,
    Real.cos_add,Real.sin_add]

theorem turn_chord {p : Point} (hp : sqNorm p = 1) (a b : ℝ) :
    sqDist (turn a p) (turn b p) = 2*(1-Real.cos (b-a)) := by
  have hdot : dot (turn a p) (turn b p) = Real.cos (b-a)*sqNorm p := by
    rw [Real.cos_sub]
    unfold turn angleRotation Geometry.Basic.Rotation.apply dot sqNorm
    ring
  have hid : sqDist (turn a p) (turn b p) =
      sqNorm (turn a p)+sqNorm (turn b p)-2*dot (turn a p) (turn b p) := by
    unfold sqDist sqNorm dot
    ring
  rw [hid,hdot]
  change sqNorm ((angleRotation a).apply p)+sqNorm ((angleRotation b).apply p)-
    2*(Real.cos (b-a)*sqNorm p) = _
  rw [Geometry.Basic.Rotation.sqNorm_apply,Geometry.Basic.Rotation.sqNorm_apply,hp]
  ring

def gapPrefix {B : ℕ} (g : Fin B → ℝ) (k : ℕ) : ℝ :=
  ∑ i, if i.val < k then g i else 0

theorem gapPrefix_zero {B : ℕ} (g : Fin B → ℝ) : gapPrefix g 0 = 0 := by
  simp [gapPrefix]

theorem gapPrefix_succ {B : ℕ} (g : Fin B → ℝ) (k : ℕ) (hk : k < B) :
    gapPrefix g (k+1) = gapPrefix g k + g ⟨k,hk⟩ := by
  have ht (i : Fin B) : (if i.val < k+1 then g i else 0) =
      (if i.val < k then g i else 0)+(if i = ⟨k,hk⟩ then g i else 0) := by
    by_cases he : i = ⟨k,hk⟩
    · subst i
      simp
    · have hv : i.val ≠ k := by intro h; apply he; exact Fin.ext h
      by_cases hi : i.val < k
      · simp [hi,he,show i.val < k+1 by omega]
      · simp [hi,he,show ¬ i.val < k+1 by omega]
  simp only [gapPrefix,ht,Finset.sum_add_distrib]
  simp

theorem segmentSum_eq_prefix {B : ℕ} (g : Fin B → ℝ)
    (i j : ℕ) (hij : i ≤ j) : segmentSumR g i j = gapPrefix g j-gapPrefix g i := by
  unfold segmentSumR gapPrefix
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _
  change (if i ≤ k.val ∧ k.val < j then g k else 0) =
    (if k.val < j then g k else 0) - (if k.val < i then g k else 0)
  by_cases hi : k.val < i
  · simp [hi,show k.val < j by omega,show ¬ i ≤ k.val by omega]
  · simp [hi,show i ≤ k.val by omega]

/-- Local circle steps determine every actual chord.  The closing step is
retained in the hypothesis, although the non-wrapping formula only needs
the steps between the two supplied indices. -/
theorem circle_steps_chord {B : ℕ} (hB : 0 < B) (A : Fin B → Point)
    (g : Fin B → ℝ) (hunit : ∀ i, sqNorm (A i) = 1)
    (hstep : ∀ i, A (cyclicNext i) = turn (g i) (A i))
    (i j : Fin B) (hij : i ≤ j) :
    sqDist (A i) (A j) = 2*(1-Real.cos (segmentSumR g i.val j.val)) := by
  let z : Fin B := ⟨0,hB⟩
  have hprefix : ∀ k (hk : k < B), A ⟨k,hk⟩ = turn (gapPrefix g k) (A z) := by
    intro k
    induction k with
    | zero => intro hk; simp [gapPrefix_zero,turn_zero,z]
    | succ k ih =>
        intro hk
        have hk' : k < B := by omega
        have hn : cyclicNext (⟨k,hk'⟩ : Fin B) = ⟨k+1,hk⟩ := by
          apply Fin.ext
          simp [cyclicNext,Nat.mod_eq_of_lt hk]
        rw [← hn,hstep,ih hk',turn_add,gapPrefix_succ g k hk']
        congr 1
        ring
  rw [hprefix i.val i.isLt,hprefix j.val j.isLt,turn_chord (hunit z),
    segmentSum_eq_prefix g i.val j.val hij]

/-- A geometric realization of the literal topology graph.  All fields
are actual positions, gaps, and local circle equations; no lower-bound or
certificate conclusion is supplied as data. -/
structure Realization (B I : ℕ) (fs : List DiskCovering.N12.Lower.Energy.Metric.Face) (r : ℝ) where
  boundary_pos : 0 < B
  radius_nonneg : 0 ≤ r
  face_bounds : ∀ f ∈ fs, f.a < f.b ∧ f.b < f.c ∧ f.c < B+I
  point : Fin (graphVertexCount B I fs) → Point
  gap : Fin B → ℝ
  gap_pos : ∀ i, 0 < gap i
  gap_le : ∀ i, gap i ≤ (angleCap : ℝ)
  gap_sum : (∑ i, gap i) = 2*Real.pi
  anchors_unit : ∀ i, sqNorm (point (anchorVertex B I fs i)) = 1
  circleStep : ∀ i, point (anchorVertex B I fs (cyclicNext i)) =
    turn (gap i) (point (anchorVertex B I fs i))
  rods : ∀ e ∈ graphEdges B I fs,
    ∀ h1 : e.1 < graphVertexCount B I fs, ∀ h2 : e.2 < graphVertexCount B I fs,
      sqDist (point ⟨e.1,h1⟩) (point ⟨e.2,h2⟩) ≤ r^2

namespace Realization
open Geometry.Basic (length)
variable {B I : ℕ} {fs : List DiskCovering.N12.Lower.Energy.Metric.Face} {r : ℝ} (R : Realization B I fs r)

def anchor (i : Fin B) : Point := R.point (anchorVertex B I fs i)
def center (i : Fin (B+I)) : Point := R.point (centerVertex B I fs i)
def witness (i : Fin fs.length) : Point := R.point (faceVertex B I fs i)

theorem arcs (i j : Fin B) (hij : i ≤ j) :
    sqDist (R.point (anchorVertex B I fs i)) (R.point (anchorVertex B I fs j)) =
      2*(1-Real.cos (segmentSumR R.gap i.val j.val)) :=
  circle_steps_chord R.boundary_pos R.anchor R.gap R.anchors_unit R.circleStep i j hij

theorem indexed_edges_rods {e : ℕ}
    (edges : Fin e → Fin (graphVertexCount B I fs) × Fin (graphVertexCount B I fs))
    (hbind : List.ofFn (fun k => ((edges k).1.val,(edges k).2.val)) = graphEdges B I fs) :
    ∀ k, sqDist (R.point (edges k).1) (R.point (edges k).2) ≤ r^2 := by
  intro k
  have hm : ((edges k).1.val,(edges k).2.val) ∈ graphEdges B I fs := by
    rw [← hbind]
    exact List.mem_ofFn.mpr ⟨k,rfl⟩
  exact R.rods _ hm (edges k).1.isLt (edges k).2.isLt

theorem boundary_rods (i : Fin B) :
    sqDist (R.anchor i) (R.center (boundarySite i)) ≤ r^2 ∧
    sqDist (R.anchor i) (R.center (boundarySite (cyclicNext i))) ≤ r^2 := by
  have hmem : [(i.val,B+i.val),(i.val,B+(i.val+1)%B)] ∈
      List.ofFn (fun j : Fin B => [(j.val,B+j.val),(j.val,B+(j.val+1)%B)]) :=
    List.mem_ofFn.mpr ⟨i,rfl⟩
  constructor
  · have hm : (i.val,B+i.val) ∈ graphEdges B I fs := by
      apply List.mem_append_left
      exact List.mem_flatten.mpr ⟨_,hmem,by simp⟩
    exact R.rods _ hm (anchorVertex B I fs i).isLt
      (centerVertex B I fs (boundarySite i)).isLt
  · have hm : (i.val,B+(i.val+1)%B) ∈ graphEdges B I fs := by
      apply List.mem_append_left
      exact List.mem_flatten.mpr ⟨_,hmem,by simp⟩
    exact R.rods _ hm (anchorVertex B I fs i).isLt
      (centerVertex B I fs (boundarySite (cyclicNext i))).isLt

theorem face_rods (k : Fin fs.length) (v : Fin (B+I))
    (hv : v.val ∈ faceVertices (fs.get k)) :
    sqDist (R.witness k) (R.center v) ≤ r^2 := by
  have hm : (B+(B+I)+k.val,B+v.val) ∈ graphEdges B I fs := by
    apply List.mem_append_right
    apply List.mem_flatten.mpr
    refine ⟨_,List.mem_ofFn.mpr ⟨k,rfl⟩,?_⟩
    simpa only [faceVertices,Finset.mem_insert,Finset.mem_singleton,
      List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq,eq_self_iff_true,
      true_and,Nat.add_left_cancel_iff] using hv
  exact R.rods _ hm (faceVertex B I fs k).isLt (centerVertex B I fs v).isLt

end Realization

namespace ActualCoverData
open Root (angleCap)
variable {target : ℝ} (D : ActualCoverData target (angleCap : ℝ))

theorem metric_circle_step (i : Fin D.B) :
    D.metricAnchor (cyclicNext i) = turn (D.metricGap i) (D.metricAnchor i) := by
  rw [D.metricAnchor_eq,D.metricAnchor_eq,turn_unitPoint]
  by_cases hn : i.val+1 < D.B
  · have he : (cyclicNext i).castSucc = i.succ := by
      apply Fin.ext
      simp [cyclicNext,Nat.mod_eq_of_lt hn]
    rw [he,metricGap]
    congr 1
    ring
  · have hl : i.val+1 = D.B := by have h := i.isLt; omega
    have he : cyclicNext i = (⟨0,D.cycle.count_pos⟩ : Fin D.B) := by
      apply Fin.ext
      simp [cyclicNext,hl]
    have hs : i.succ = Fin.last D.B := Fin.ext hl
    rw [he,metricGap,hs,D.metricAngle_last]
    have hzero : D.metricAngle ((⟨0,D.cycle.count_pos⟩ : Fin D.B).castSucc) = 0 :=
      D.metricAngle_zero
    rw [hzero]
    have ht : 2*Real.pi-D.metricAngle i.castSucc+D.metricAngle i.castSucc =
        2*Real.pi := by ring
    rw [ht]
    simp [Geometry.Wheel.RelativeBoundaryAngle.unitPoint,Geometry.Wheel.PolarChordDistance.polarPoint,
      Real.cos_two_pi,Real.sin_two_pi]

def realization : Realization D.B D.I D.faceRows D.ρ where
  boundary_pos := D.cycle.count_pos
  radius_nonneg := D.radius_nonneg
  face_bounds := D.faceRows_sorted
  point := D.graphPoint
  gap := D.metricGap
  gap_pos := D.metricGap_pos
  gap_le := fun i => (D.metricGap_lt_cap i).le
  gap_sum := D.metricGap_sum
  anchors_unit := by
    intro i
    rw [D.graphPoint_anchor,D.metricAnchor_eq]
    exact Geometry.Wheel.RelativeBoundaryAngle.unitPoint_sqNorm _
  circleStep := by
    intro i
    simp only [D.graphPoint_anchor]
    exact D.metric_circle_step i
  rods := D.graphEdge_rods

end ActualCoverData
end
end DiskCovering.N12.Lower.Classification
