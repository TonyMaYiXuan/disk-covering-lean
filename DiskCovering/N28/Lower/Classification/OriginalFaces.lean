module

public import DiskCovering.N28.Lower.Classification.LabeledContacts
public import DiskCovering.Geometry.Rod.CyclicBoundaryFrame
public import DiskCovering.Geometry.Basic.OrderedBoundaryAnchors
public import DiskCovering.Geometry.UnitDiskVoronoi.Faces
public import DiskCovering.Energy.Analytic.TrigonometricQuartic

@[expose] public section

namespace DiskCovering.N28.Lower.Classification.CaseCover
open Root (upperRadius upperRadiusQ)
open Geometry.UnitDiskVoronoi (VoronoiCell)
open Geometry.Basic (length)

open Geometry.Basic.UnitDiskVoronoi Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open DiskCovering.N28.Lower.Candidate Geometry.Rod.BoundaryPhase Geometry.Radial.BoundaryPhase
open scoped BigOperators

noncomputable section

private theorem angle_cap : 2*Real.arcsin upperRadius ≤ Candidate.ChordBudget.cap := by
  let x : ℝ := Candidate.ChordBudget.cap/2
  have hx : 0 ≤ x := by norm_num [x,Candidate.ChordBudget.cap]
  have h := DiskCovering.Energy.Analytic.TrigonometricQuartic.seventh_error (Real.pi/2) (-x)
  rw [Real.cos_add,Real.cos_pi_div_two,Real.sin_pi_div_two,Real.sin_neg,
    zero_mul,one_mul,sub_neg_eq_add,zero_add,abs_neg,abs_of_nonneg hx] at h
  simp only [DiskCovering.Energy.Analytic.TrigonometricQuartic.cosineSeventh,Real.cos_pi_div_two,Real.sin_pi_div_two,
    zero_mul,one_mul,zero_sub] at h
  have hv : upperRadius < x-x^3/6+x^5/120-x^7/5040-x^8/40320 := by
    norm_num [upperRadius,upperRadiusQ,x,Candidate.ChordBudget.cap]
  have hs : upperRadius ≤ Real.sin x := by nlinarith only [(abs_le.mp h).1,hv]
  have ha := Real.arcsin_le_arcsin hs
  rw [Real.arcsin_sin (by linarith [Real.pi_pos] : -(Real.pi/2) ≤ x)
    (by dsimp [x,Candidate.ChordBudget.cap]; linarith [Real.pi_gt_three] : x ≤ Real.pi/2)] at ha
  change Real.arcsin upperRadius ≤ Candidate.ChordBudget.cap/2 at ha
  linarith

/-- Matching to actual Voronoi faces and the endpoints of actual boundary
arcs, all with the same original center permutation. -/
structure OriginalFaces {d : Fin 28 → Point} (C : BoundaryCycle d) where
  sixteen : C.count=16
  label : Equiv.Perm (Fin 28)
  cycle : CyclicMap 16
  face : Fin 27 → VoronoiFace d
  corner : ∀ (i : Fin 27) k, k ∈ Upper.members (Root.contact (Fin.natAdd 16 i)) →
    label k ∈ (face i).val
  edge : ∀ (i : Fin 16) k, k ∈ Upper.members (Root.contact (i.castLE (by decide))) →
    let j : Fin C.count := ⟨cycle.index i.val, sixteen.symm ▸ cycle.index_lt i.val⟩
    label k = C.owner j ∨ label k = C.owner (C.next j)

namespace OriginalFaces

variable {d : Fin 28 → Point} {C : BoundaryCycle d} (F : OriginalFaces C)

def port (i : Fin 16) : Fin C.count :=
  ⟨F.cycle.index i.val, F.sixteen.symm ▸ F.cycle.index_lt i.val⟩

def actual (j : Fin 43) : Point :=
  if hj : j.val < 16 then C.switch (F.port ⟨j.val,hj⟩)
  else (F.face ⟨j.val-16,by omega⟩).witness

private theorem actual_boundary (i : Fin 16) :
    F.actual (i.castLE (by decide)) = C.switch (F.port i) := by simp [actual,i.isLt]

theorem nearest (hn : NormalizedCover d upperRadius) (j : Fin 43) (k : Fin 28)
    (hk : k ∈ Upper.members (Root.contact j)) : VoronoiCell d (F.label k) (F.actual j) := by
  by_cases h : j.val < 16
  · let i : Fin 16 := ⟨j.val,h⟩
    have hj : i.castLE (by decide : 16 ≤ 43) = j := Fin.ext rfl
    have H := F.edge i k (hj.symm ▸ hk)
    change F.label k = C.owner (F.port i) ∨
      F.label k = C.owner (C.next (F.port i)) at H
    rw [←hj,F.actual_boundary]
    rcases H with H|H
    · simpa only [H] using (C.switch_cells (F.port i)).1
    · simpa only [H] using (C.switch_cells (F.port i)).2
  · let i : Fin 27 := ⟨j.val-16,by omega⟩
    have hj : Fin.natAdd 16 i = j := by apply Fin.ext; dsimp [i]; omega
    have H := F.corner i k (hj.symm ▸ hk)
    simp only [actual,dite_eq_right h]
    exact (F.face i).witness_mem hn.no_three_collinear _ H

def turns (i : ℕ) : ℝ := F.cycle.turn (Geometry.Basic.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.normalizedTurn C) i
def gap (i : Fin 16) : ℝ := 2*Real.pi*(F.turns (i.val+1)-F.turns i.val)

theorem gap_domain (hn : NormalizedCover d upperRadius) :
    (∀ i, 0 < F.gap i ∧ F.gap i ≤ Candidate.ChordBudget.cap) ∧ ∑ i, F.gap i = 2*Real.pi := by
  have hcount := F.sixteen
  have hp : (Geometry.Basic.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.normalizedTurn C) 16 = (Geometry.Basic.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.normalizedTurn C) 0 + 1 := by
    rw [(Geometry.Basic.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.normalizedTurn_outside C) (by omega : C.count ≤ 16),(Geometry.Basic.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.normalizedTurn_zero C),zero_add]
  constructor
  · intro i
    let k : Fin C.count := ⟨F.cycle.gapIndex i,F.sixteen.symm ▸ F.cycle.gapIndex_lt i⟩
    have hstep := F.cycle.turn_step (Geometry.Basic.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.normalizedTurn C) hp i
    have hdiff : (Geometry.Basic.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.normalizedTurn C) (k.val+1)-(Geometry.Basic.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.normalizedTurn C) k.val = (Geometry.Basic.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.normalizedGap C) k := by
      unfold Geometry.Basic.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.normalizedGap
      split_ifs with h
      · rfl
      · rw [(Geometry.Basic.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.normalizedTurn_outside C) (by omega)]
    have he : F.gap i=2*C.halfArc (C.next k) := by
      unfold gap turns
      rw [hstep]
      change 2*Real.pi*((Geometry.Basic.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.normalizedTurn C) (k.val+1)-(Geometry.Basic.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.normalizedTurn C) k.val) = _
      rw [hdiff,(Geometry.Basic.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.normalizedGap_eq C)]
      unfold Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.halfArc
      ring
    rw [he]
    have hhalf := C.halfArc_le_arcsin hn (by norm_num [upperRadius,upperRadiusQ]) (C.next k)
    constructor <;> linarith [C.halfArc_pos (C.next k),angle_cap]
  · simp only [gap,←Finset.mul_sum,Fin.sum_univ_eq_sum_range
      (fun j => F.turns (j+1)-F.turns j) 16,Finset.sum_range_sub]
    rw [turns, F.cycle.turn_period]
    change 2*Real.pi*(F.cycle.turn (Geometry.Basic.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.normalizedTurn C) 0+1-F.cycle.turn (Geometry.Basic.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.normalizedTurn C) 0)=_
    ring

/-- Pick the phase of the critical root's first anchor in turns. The
discrete frame handles either orientation of the actual cycle. -/
def contactLayout (hn : NormalizedCover d upperRadius) (phase : ℝ) : ContactLayout d where
  label := F.label
  witness := F.actual
  nearest := F.nearest hn
  motion := fun p => rotatePoint phase (F.cycle.frame (Geometry.Basic.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.normalizedTurn C) ((Geometry.Basic.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.normalizedPoint C) p))
  norm := fun p => by simp only [length,sqNorm_rotatePoint,F.cycle.frame_norm,
    Geometry.Basic.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.normalizedPoint]
  dist := fun p q => by rw [Geometry.Basic.UnitDiskVoronoi.sqDist_rotatePoint,F.cycle.frame_sqDist,(Geometry.Basic.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.normalizedPoint_sqDist C)]
  θ := fun i => 2*Real.pi*(F.turns i.val+phase)
  boundary := by
    intro i
    have hp : (F.port i).val = F.cycle.index i.val := rfl
    rw [F.actual_boundary,(Geometry.Basic.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.normalizedPoint_switch C),hp,F.cycle.frame_point,rotatePoint_boundaryPoint]
    rfl

end OriginalFaces
end
end DiskCovering.N28.Lower.Classification.CaseCover
