module

public import DiskCovering.N20.Lower.Classification.SupportedCycle.InnerBoundary
public import DiskCovering.N20.Lower.Classification.SupportedCycle.AngularStep
public import DiskCovering.N20.Lower.Classification.SupportedCycle.GenericProbe
public import DiskCovering.N20.Lower.Classification.OriginFace

@[expose] public section

/-!
The III boundary has a genuinely nonzero angular weight around the origin.
For nearby probes off all site lines, every positive triangle contributes
zero or one full turn, and a real III face contains the probe.  Antisymmetric
edge cancellation is performed before passing to zero.  The remaining BII
edges stay at distance at least 1-3ρ from zero, so the angular sum is continuous
there.  This handles a site or an internal III edge passing through zero.
-/

namespace DiskCovering.N20.Lower.Classification.SupportedCycle
open Geometry.Rod (orient)
open Geometry.Basic (InTriangle PreparedCover cross length length_le_of_sq_le sqNorm vsub)

open Geometry.UnitDiskVoronoi Geometry.Rod.TwoLayerBoundaryCount DiskCovering.N20.Lower.Classification.SupportedCycle.AngularStep
open scoped BigOperators
noncomputable section

theorem triangle_swap_last {a b c x : Point} (h : InTriangle a b c x) :
    InTriangle a c b x := by
  obtain ⟨w,hw,hs,hx,hy⟩ := h
  refine ⟨![w 0,w 2,w 1],?_,?_,?_,?_⟩
  · intro i
    fin_cases i <;> simp <;> exact hw _
  all_goals (simp [Fin.sum_univ_succ] at hs hx hy ⊢; linarith)

theorem triangle_sub_point {a b c x : Point} (h : InTriangle a b c x) :
    InTriangle (vsub a x) (vsub b x) (vsub c x) (0,0) := by
  obtain ⟨w,hw,hs,hx,hy⟩ := h
  refine ⟨w,hw,hs,?_,?_⟩
  all_goals simp [Fin.sum_univ_succ,vsub] at hs hx hy ⊢
  · nlinarith only [hx, congrArg (fun t : ℝ => t * x.1) hs]
  · nlinarith only [hy, congrArg (fun t : ℝ => t * x.2) hs]

def faceAngle {m : ℕ} {c : Fin m → Point} (f : ActualFace c) (x : Point) : ℝ :=
  ∑ e ∈ f.positiveEdges, atPoint (c e.1) (c e.2) x

theorem faceAngle_triangle {m : ℕ} {c : Fin m → Point} (f : ActualFace c) (x : Point) :
    faceAngle f x = triangleWeight (vsub (c (f.labels 0)) x)
      (vsub (c f.positiveSecond) x) (vsub (c f.positiveThird) x) := by
  classical
  let a := f.labels 0
  let b := f.positiveSecond
  let d := f.positiveThird
  have h := f.positive_labels
  have hab : a ≠ b := h.1
  have hbd : b ≠ d := h.2.1
  have had : a ≠ d := h.2.2.1
  have hABBD : (a,b) ≠ (b,d) := fun he => hab (congrArg Prod.fst he)
  have hABDA : (a,b) ≠ (d,a) := fun he => had (congrArg Prod.fst he)
  have hBDDA : (b,d) ≠ (d,a) := fun he => hbd (congrArg Prod.fst he)
  simp [faceAngle,ActualFace.positiveEdges,triangleWeight,atPoint,
    a,b,d,hABBD,hABDA,hBDDA,add_assoc]

theorem GenericProbe.Generic.cross_sub_ne {m : ℕ} {c : Fin m → Point} {x : Point}
    (hx : GenericProbe.Generic c x) {i j : Fin m} (hij : i ≠ j) :
    cross (vsub (c i) x) (vsub (c j) x) ≠ 0 := by
  have hid : cross (vsub (c i) x) (vsub (c j) x) =
      cross (vsub (c j) (c i)) (vsub x (c i)) := by
    dsimp [cross,vsub]
    ring
  rw [hid]
  exact hx i j hij

variable {N : ℕ} {ρ : ℝ} (C : PreparedCover N ρ)

theorem positive_face_translated_area (f : ActualFace C.center) (x : Point) :
    0 < orient (vsub (C.center (f.labels 0)) x)
      (vsub (C.center f.positiveSecond) x) (vsub (C.center f.positiveThird) x) := by
  have h := f.positive_orientation C.general_position.no_three
  have hid : orient (vsub (C.center (f.labels 0)) x)
      (vsub (C.center f.positiveSecond) x) (vsub (C.center f.positiveThird) x) =
      cross (vsub (C.center f.positiveSecond) (C.center (f.labels 0)))
        (vsub (C.center f.positiveThird) (C.center (f.labels 0))) := by
    dsimp [orient,cross,vsub]
    ring
  rwa [hid]

theorem faceAngle_nonneg (f : ActualFace C.center) {x : Point}
    (hx : GenericProbe.Generic C.center x) : 0 ≤ faceAngle f x := by
  rw [faceAngle_triangle]
  have h := f.positive_labels
  exact triangleWeight_nonneg (positive_face_translated_area C f x)
    (hx.cross_sub_ne h.1) (hx.cross_sub_ne h.2.1)
    (hx.cross_sub_ne h.2.2.1.symm)

theorem faceAngle_full_turn (f : ActualFace C.center) {x : Point}
    (hx : GenericProbe.Generic C.center x)
    (htri : InTriangle (C.center (f.labels 0)) (C.center (f.labels 1))
      (C.center (f.labels 2)) x) : faceAngle f x = 2*Real.pi := by
  have hpositive : InTriangle (C.center (f.labels 0))
      (C.center f.positiveSecond) (C.center f.positiveThird) x := by
    by_cases h : 0 < f.originalOrientation
    · simpa [ActualFace.positiveSecond,ActualFace.positiveThird,h] using htri
    · simpa [ActualFace.positiveSecond,ActualFace.positiveThird,h] using triangle_swap_last htri
  rw [faceAngle_triangle]
  have h := f.positive_labels
  exact triangleWeight_of_contains_origin (positive_face_translated_area C f x)
    (triangle_sub_point hpositive)
    (hx.cross_sub_ne h.1) (hx.cross_sub_ne h.2.1)
    (hx.cross_sub_ne h.2.2.1.symm)

def boundaryAngle (x : Point) : ℝ :=
  ∑ e ∈ innerBoundary C.center, atPoint (C.center e.1) (C.center e.2) x

theorem boundaryAngle_faces (x : Point) :
    boundaryAngle C x = ∑ f ∈ innerFaces C.center, faceAngle f x :=
  innerBoundary_sum C (fun e => atPoint (C.center e.1) (C.center e.2) x)
    (fun e => atPoint_swap (C.center e.1) (C.center e.2) x)

theorem boundaryAngle_continuousAt_zero (hρ : ρ < 1/3) :
    ContinuousAt (boundaryAngle C) (0,0) := by
  classical
  have hsum (S : Finset (Fin C.m × Fin C.m))
      (hS : S ⊆ innerBoundary C.center) :
      ContinuousAt (fun x : Point => ∑ e ∈ S,
        atPoint (C.center e.1) (C.center e.2) x) (0,0) := by
    revert hS
    induction S using Finset.induction_on with
    | empty => intro _; simpa using (continuousAt_const : ContinuousAt (fun _ : Point => (0 : ℝ)) (0,0))
    | @insert e S he ih =>
      intro hS
      simp only [Finset.sum_insert he]
      apply ContinuousAt.add
      · exact atPoint_continuousAt_zero (fun t ht ht1 =>
          innerBoundary_avoids_origin C hρ (hS (Finset.mem_insert_self e S)) ht ht1)
      · exact ih (fun e he => hS (Finset.mem_insert_of_mem he))
  exact hsum _ (Finset.Subset.refl _)

theorem boundaryAngle_at_probe (hρ : ρ < 1/3) {x : Point}
    (hx : GenericProbe.Generic C.center x)
    (hxsmall : sqNorm x ≤ (1/10 : ℝ)^2) (hxmargin : 3*ρ+length x < 1) :
    2*Real.pi ≤ boundaryAngle C x := by
  classical
  obtain ⟨f,hftri⟩ := DiskCovering.N20.Lower.Classification.OriginFace.nearby_actual_face C hρ x hxsmall
  have hinner := DiskCovering.N20.Lower.Classification.OriginFace.containing_face_all_inner C f x hftri hxmargin
  have hf : f ∈ innerFaces C.center := mem_innerFaces.mpr (fun i hi =>
    mem_interiorSites.mpr (hinner i hi))
  have hsum : faceAngle f x ≤ ∑ g ∈ innerFaces C.center, faceAngle g x :=
    Finset.single_le_sum (fun g _ => faceAngle_nonneg C g hx) hf
  rw [faceAngle_full_turn C f hx hftri] at hsum
  rwa [boundaryAngle_faces]

/-- The nonzero angular identity is now obtained from the real covering,
including covers for which the origin lies on a center or an internal edge. -/
theorem boundaryAngle_at_origin (hρ : ρ < 1/3) :
    2*Real.pi ≤ boundaryAngle C (0,0) := by
  let ε : ℝ := min (1/100) ((1-3*ρ)/100)
  have hε : 0 < ε := lt_min (by norm_num) (by linarith)
  apply GenericProbe.lower_at_origin C.center C.centers_injective (boundaryAngle C)
    (boundaryAngle_continuousAt_zero C hρ) (2*Real.pi) ε hε
  intro x hx hy hgeneric
  have hεsmall : ε ≤ 1/100 := min_le_left _ _
  have hεmargin : ε ≤ (1-3*ρ)/100 := min_le_right _ _
  have hxsq : x.1^2 ≤ ε^2 := by
    obtain ⟨hlo,hhi⟩ := abs_lt.mp hx
    nlinarith
  have hysq : x.2^2 ≤ ε^2 := by
    obtain ⟨hlo,hhi⟩ := abs_lt.mp hy
    nlinarith
  have hnorm : sqNorm x ≤ 2*ε^2 := by dsimp [sqNorm]; linarith
  have hlen : length x ≤ 2*ε := length_le_of_sq_le (by positivity) (by nlinarith)
  apply boundaryAngle_at_probe C hρ hgeneric
  · nlinarith
  · linarith

/-- Actual support-circle entrance, with nonzero signed angular weight and
the correct original interior labels.  Every edge carries an actual BII
guard by innerBoundary_actual_guard. -/
theorem exists_actual_angular_cycle (hρ : ρ < 1/3) :
    ∃ cycle : Geometry.FiniteComplex.FiniteDirectedCycles.SimpleCycle (innerBoundary C.center),
      3 ≤ cycle.length ∧ cycle.length ≤ (interiorSites C.center).card ∧
      (∑ i : Fin cycle.length,
        step (C.center (cycle.vertex i))
          (C.center (cycle.vertex (finRotate cycle.length i)))) ≠ 0 := by
  have hpositive : 0 < boundaryAngle C (0,0) :=
    lt_of_lt_of_le (by positivity : 0 < 2*Real.pi) (boundaryAngle_at_origin C hρ)
  apply inner_cycle_of_nonzero_weight C (fun i j => step (C.center i) (C.center j))
    (fun i j => step_swap _ _) ?_
  have h := innerBoundary_sum C (fun e => step (C.center e.1) (C.center e.2))
    (fun e => step_swap _ _)
  have hne : (∑ e ∈ innerBoundary C.center, step (C.center e.1) (C.center e.2)) ≠ 0 := by
    simpa [boundaryAngle,atPoint,vsub] using hpositive.ne'
  rwa [h] at hne

end
end DiskCovering.N20.Lower.Classification.SupportedCycle
