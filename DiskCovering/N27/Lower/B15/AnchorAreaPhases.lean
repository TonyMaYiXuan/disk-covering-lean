module

public import DiskCovering.N27.Lower.B15.Elimination.AnchorArea
meta import DiskCovering.N27.Lower.B15.Elimination.AnchorArea
public import DiskCovering.N27.Lower.B15.Elimination.SupportRelabel
meta import DiskCovering.N27.Lower.B15.Elimination.SupportRelabel
public import DiskCovering.N27.Lower.Candidate.Bundle01
meta import DiskCovering.N27.Lower.Candidate.Bundle01

@[expose] public section


/-! The two noncandidate phases of the original balanced triangular core.
Every positive face uses one actual Voronoi witness, and the same owner
frame transports all circle anchors, centers and face witnesses. -/

namespace DiskCovering.N27.Lower.B15.Classification.AnchorAreaPhases
open DiskCovering.N27.Lower.Classification (ActualCompetitor)
open DiskCovering.Geometry.Basic (sqNorm)

open DiskCovering.N27.Lower.Candidate hiding Vertex Rod owner
open Elimination.Residual.AnchorArea Elimination.Residual.AnchorAreaData
open DiskCovering.Energy.Graph.Exact.CyclicAngleTransport
open scoped BigOperators

namespace Frame
open Elimination.Residual.B15SupportRelabel

def flip : Data := ⟨true, 1, false, 0⟩

private theorem owner_flip :
    ∀ i : DiskCovering.N27.Lower.Candidate.Anchor, phaseReflection (DiskCovering.N27.Lower.Candidate.owner i) =
      DiskCovering.N27.Lower.Candidate.owner (owner flip i) := by decide +kernel

private theorem compose_owner (r : Data) (i : DiskCovering.N27.Lower.Candidate.Anchor) :
    owner (compose r flip) i = owner r (owner flip i) := by
  have h : ∀ rev : Bool, ∀ base i : Fin 15,
      owner (compose ⟨rev,base,false,0⟩ flip) i =
        owner ⟨rev,base,false,0⟩ (owner flip i) := by native_decide
  exact h r.ownerReverse r.ownerBase i

end Frame

noncomputable section

private theorem next_eq : ∀ i, Elimination.Residual.AnchorArea.next i = nextOwner i := by decide +kernel

/-- Phase two is read on the original labels of that phase. Its needed
faces are exactly the images of the same 15 positive stars. -/
structure Incidence {R : ℝ} (C : ActualCompetitor R)
    (phaseTwo : Bool) (frame : Elimination.Residual.B15SupportRelabel.Data) where
  owner_count : C.ownerCycle.count = 15
  center : Center → Fin C.siteCount
  owner_binding : ∀ i : DiskCovering.N27.Lower.Candidate.Anchor,
    center (DiskCovering.N27.Lower.Candidate.owner i) =
      actualOwner C owner_count (Elimination.Residual.B15SupportRelabel.owner frame i)
  face : Fin 15 → C.Face
  face_binding : ∀ f j, center
    (if phaseTwo then phaseReflection (faceCorners f j) else faceCorners f j) ∈ (face f).val

private def Incidence.toFirst {R : ℝ} {C : ActualCompetitor R}
    {r : Elimination.Residual.B15SupportRelabel.Data} (I : Incidence C true r) :
    Incidence C false (Elimination.Residual.B15SupportRelabel.compose r Frame.flip) where
  owner_count := I.owner_count
  center := I.center ∘ phaseReflection
  owner_binding := fun i => by
    rw [Function.comp_apply, Frame.owner_flip, Frame.compose_owner]
    exact I.owner_binding _
  face := I.face
  face_binding := fun f j => I.face_binding f j

variable {R : ℝ} {C : ActualCompetitor R} {r : Elimination.Residual.B15SupportRelabel.Data}

private def placement (I : Incidence C false r) : Vertex → Point :=
  fun v => Fin.addCases (motive := fun _ => Point)
    (fun i : Fin 15 => reflect r.ownerReverse
      (actualAnchor C I.owner_count (Elimination.Residual.B15SupportRelabel.anchor r i)))
    (fun w => Fin.addCases (motive := fun _ => Point) (fun i : Fin 27 => reflect r.ownerReverse (C.centers (I.center i)))
      (fun f : Fin 15 => reflect r.ownerReverse (C.faceWitness (I.face f))) w) v

private theorem placement_anchor (I : Incidence C false r) (i : DiskCovering.N27.Lower.Candidate.Anchor) :
    placement I (anchorVertex i) =
      reflect r.ownerReverse
        (actualAnchor C I.owner_count (Elimination.Residual.B15SupportRelabel.anchor r i)) := by
  change placement I (i.castAdd 42) = _
  simp [placement]

private theorem placement_center (I : Incidence C false r) (i : Center) :
    placement I (centerVertex i) = reflect r.ownerReverse (C.centers (I.center i)) := by
  change placement I (Fin.natAdd 15 (i.castAdd 15)) = _
  simp [placement, Fin.addCases_right]

private theorem placement_face (I : Incidence C false r) (f : Fin 15) :
    placement I (faceVertex f) = reflect r.ownerReverse (C.faceWitness (I.face f)) := by
  have he : faceVertex f = Fin.natAdd 15 (Fin.natAdd 27 f) := by
    apply Fin.ext
    simp [faceVertex]
    omega
  rw [he]
  simp [placement, Fin.addCases_right]

private theorem rods (I : Incidence C false r) (e : Rod) :
    sqDist (placement I (ends e).1) (placement I (ends e).2) ≤ C.coveringRadius ^ 2 := by
  cases e with
  | inl e =>
      obtain ⟨i,j⟩ := e
      simp only [ends, placement_anchor, placement_center, sqDist_reflect, next_eq]
      have h := actualAnchor_rods C I.owner_count (Elimination.Residual.B15SupportRelabel.anchor r i)
      have hnext : ∀ a, Elimination.Residual.B15SupportRelabel.nextOwner a = DiskCovering.N27.Lower.Candidate.nextOwner a := by
        decide +kernel
      have he := Elimination.Residual.B15SupportRelabel.owner_edge r i
      simp only [hnext] at he
      fin_cases j
      · change sqDist (actualAnchor C I.owner_count _) (C.centers (I.center (DiskCovering.N27.Lower.Candidate.owner i))) ≤ _
        rw [I.owner_binding]
        rcases he with h₀ | h₁
        · rw [h₀.1]
          exact h.1
        · rw [h₁.1]
          exact h.2
      · change sqDist (actualAnchor C I.owner_count _) (C.centers (I.center (DiskCovering.N27.Lower.Candidate.owner (nextOwner i)))) ≤ _
        rw [I.owner_binding]
        rcases he with h₀ | h₁
        · rw [h₀.2]
          exact h.2
        · rw [h₁.2]
          exact h.1
  | inr e =>
      obtain ⟨f,j⟩ := e
      simp only [ends, placement_face, placement_center, sqDist_reflect]
      exact C.faceWitness_rods (I.face f) (I.face_binding f j)

private theorem sin_gap (g : DiskCovering.N27.Lower.Candidate.Anchor → ℝ) (φ : ℝ)
    (hg : ∑ i, g i = 2 * Real.pi) (i : DiskCovering.N27.Lower.Candidate.Anchor) :
    Real.sin ((φ + Candidate.FullAngle.angles g (nextOwner i)) - (φ + Candidate.FullAngle.angles g i)) =
      Real.sin (g i) := by
  by_cases hi : i.val + 1 < 15
  · have hn : (nextOwner i).val = i.val + 1 := by
      simp [nextOwner, Nat.mod_eq_of_lt hi]
    have hlt : i < nextOwner i := by
      change i.val < (nextOwner i).val
      omega
    have hs : DiskCovering.Exact.Interval.GapAngleBox.segmentSumR g i.val (nextOwner i).val = g i := by
      change (∑ j : DiskCovering.N27.Lower.Candidate.Anchor, if i.val ≤ j.val ∧ j.val < (nextOwner i).val
        then g j else 0) = g i
      rw [Finset.sum_eq_single i]
      · simp [hn]
      · intro j _ hj
        have hjv : j.val ≠ i.val := fun h => hj (Fin.ext h)
        have h : ¬ (i.val ≤ j.val ∧ j.val < (nextOwner i).val) := by omega
        exact ite_eq_right h
      · simp
    have he : (φ + Candidate.FullAngle.angles g (nextOwner i)) - (φ + Candidate.FullAngle.angles g i) = g i := by
      linarith [(Candidate.FullAngle.angles_sub (g := g) hlt).trans hs]
    rw [he]
  · have hilast : i.val = 14 := by omega
    have hn : nextOwner i = 0 := Fin.ext (by simp [nextOwner, hilast])
    have hs : (∑ j, g j) - Candidate.FullAngle.angles g i = g i := by
      change (∑ j, g j) - (∑ j : DiskCovering.N27.Lower.Candidate.Anchor, if 0 ≤ j.val ∧ j.val < i.val
        then g j else 0) = g i
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
      · simp
      · intro j _ hj
        have hjv : j.val ≠ i.val := fun h => hj (Fin.ext h)
        have hjlt : j.val < i.val := by omega
        simp [hjlt]
      · simp
    have he : (φ + Candidate.FullAngle.angles g (nextOwner i)) - (φ + Candidate.FullAngle.angles g i) =
        g i - 2 * Real.pi := by
      rw [hn, Candidate.FullAngle.angles_zero]
      linarith
    rw [he, Real.sin_sub_two_pi]

private theorem area_lower (I : Incidence C false r) :
    303 / 100 < DiskCovering.Energy.Analytic.CircleAnchorArea.area next (placement I ∘ anchorVertex) := by
  let d := Elimination.Residual.B15SupportRelabel.frame r
  let g := actualGaps C I.owner_count
  let g' : DiskCovering.N27.Lower.Candidate.Anchor → ℝ := fun i => g (d.gap i)
  let φ := Candidate.CompetitorAngles.phase C I.owner_count
  let φ' := (d.sign : ℝ) * (φ + Candidate.FullAngle.angles g d.base)
  have hvalid := Elimination.Residual.B15SupportRelabel.frame_valid r
  have hg := actualGaps_full_domain C I.owner_count
  have hg' : Candidate.FullAngle.FullDomain g' := d.domain hvalid hg
  have hcircle (i : DiskCovering.N27.Lower.Candidate.Anchor) :
      placement I (anchorVertex i) =
        (Real.cos (φ' + Candidate.FullAngle.angles g' i), Real.sin (φ' + Candidate.FullAngle.angles g' i)) := by
    rw [placement_anchor, Candidate.CompetitorAngles.actualAnchor_eq_circle]
    exact circle_transport d hvalid g hg.2 φ i
  have he := DiskCovering.Energy.Analytic.CircleAnchorArea.area_eq_sin next (fun i => φ' + Candidate.FullAngle.angles g' i)
    g' (placement I ∘ anchorVertex) hcircle (fun i => by rw [next_eq]; exact sin_gap g' φ' hg'.2 i)
  rw [he]
  have hpi := Candidate.FullAngle.pi_bounds
  have hl := DiskCovering.Energy.Analytic.CircleAnchorArea.sineArea_lower g' (cap := (Candidate.FullAngle.gapCap : ℝ))
    (δ := 227 / 1000) 13 (by norm_num [Candidate.FullAngle.gapCap]) hg'.1 hg'.2
    (by norm_num [Candidate.FullAngle.gapCap, Candidate.FullAngle.piLo] at hpi ⊢; linarith [hpi.1])
    (by norm_num [Candidate.FullAngle.gapCap, Candidate.FullAngle.piHi] at hpi ⊢; linarith [hpi.2])
  refine lt_of_lt_of_le ?_ hl
  have hm := mul_le_mul_of_nonneg_right hpi.1
    (show 0 ≤ 1 - (Candidate.FullAngle.gapCap : ℝ)^2 / 6 by norm_num [Candidate.FullAngle.gapCap])
  norm_num [Candidate.FullAngle.piLo, Candidate.FullAngle.gapCap] at hm ⊢
  linarith

theorem phaseOne_excluded (I : Incidence C false r) : False := by
  have hunit (i : DiskCovering.N27.Lower.Candidate.Anchor) : sqNorm (placement I (anchorVertex i)) = 1 := by
    rw [placement_anchor]
    have h := actualAnchor_unit C I.owner_count (Elimination.Residual.B15SupportRelabel.anchor r i)
    cases r.ownerReverse <;> simpa [reflect, sqNorm] using h
  have hu := area_upper (placement I) C.radius_nonneg C.below_upper.le hunit (rods I)
  linarith [area_lower I]

theorem phaseTwo_excluded (I : Incidence C true r) : False :=
  phaseOne_excluded I.toFirst



end
end DiskCovering.N27.Lower.B15.Classification.AnchorAreaPhases
