module

public import DiskCovering.N26.Lower.Minimality.CycleCharges
public import DiskCovering.N26.Lower.Minimality.FixedDiagram

@[expose] public section

namespace DiskCovering.N26.Lower.Minimality
open DiskCovering.N26.Lower.Exact (workingUpper_lt_half workingUpper_pos workingUpper)
open Geometry.Radial (RadialStrictVoronoiCover)
open Geometry.Basic (length)
open Geometry.UnitDiskVoronoi (unitBoundaryCells)

open Geometry.UnitDiskVoronoi Geometry.Radial.RadialNormalization Geometry.UnitDiskVoronoi.VoronoiStarArea Geometry.UnitDiskVoronoi.VoronoiStarBudget Geometry.Basic.VectorAngle
open scoped Classical BigOperators
noncomputable section

def ownerAngles {n : ℕ} {c : Fin n → Point} (f : VoronoiFace c) : ℝ :=
  ∑ v ∈ unitBoundaryCells c, corner v f

def innerAngles {n : ℕ} {c : Fin n → Point} (f : VoronoiFace c) : ℝ :=
  ∑ v ∈ Geometry.Rod.TwoLayerBoundaryCount.interiorSites c, corner v f

def areaLoss {n : ℕ} {c : Fin n → Point} (f : VoronoiFace c) : ℝ :=
  A-area f/workingUpper^2

theorem owner_inner_angles {n : ℕ} {c : Fin n → Point} {ρ : ℝ}
    (h : NormalizedCover c ρ) (f : VoronoiFace c) :
    innerAngles f + ownerAngles f = Real.pi := by
  have hh := Finset.sum_sdiff (f := fun v => corner v f) (Finset.subset_univ (unitBoundaryCells c))
  have hall : (∑ v : Fin n, corner v f) = ∑ v ∈ f.val, corner v f := by
    symm
    apply Finset.sum_subset (Finset.subset_univ f.val)
    intro v _ hv
    simp only [corner,dite_eq_right hv]
  exact hh.trans (hall.trans (corner_sum_on_face h f))

private theorem corner_nonneg {n : ℕ} {c : Fin n → Point} (v : Fin n) (f : VoronoiFace c) :
    0 ≤ corner v f := by
  unfold corner
  split_ifs with hf
  · exact (angle_mem_Icc _ _).1
  · exact le_rfl

private theorem owner_angles_nonneg {n : ℕ} {c : Fin n → Point} (f : VoronoiFace c) :
    0 ≤ ownerAngles f := Finset.sum_nonneg (fun v _ => corner_nonneg v f)

private theorem area_loss_nonneg {n : ℕ} {c : Fin n → Point}
    (h : NormalizedCover c workingUpper) (f : VoronoiFace c) : 0 ≤ areaLoss f := by
  apply sub_nonneg.mpr
  apply (div_le_iff₀ (sq_pos_of_pos workingUpper_pos)).2
  simpa only [mul_comm] using face_le_equilateral h f

private theorem outside_angles {n : ℕ} {D : RadialStrictVoronoiCover n workingUpper}
    (C : (Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.ActualAngularCycle D)) (i : Fin C.cycle.length) :
    ownerAngles (C.support i).outside = corner (D.boundary.owner (C.support i).owner) (C.support i).outside := by
  let o := D.boundary.owner (C.support i).owner
  have ho : o ∈ unitBoundaryCells D.center := (D.owner_iff o).2 ⟨_,rfl⟩
  apply Finset.sum_eq_single o
  · intro v hv hne
    have hnot : v ∉ (C.support i).outside.val := fun hvf => hne (owner_of_outside C i v hv hvf)
    simp only [corner,dite_eq_right hnot]
  · intro hnot; exact False.elim (hnot ho)

private def hits {I F : Type*} [Fintype I] [DecidableEq F] (select : I → F) (f : F) : ℕ :=
  (Finset.univ.filter (fun i => select i=f)).card

private theorem hits_sum {I F : Type*} [Fintype I] [Fintype F] [DecidableEq F]
    (select : I → F) (w : F → ℝ) : (∑ i, w (select i)) = ∑ f, (hits select f : ℝ)*w f := by
  calc
    _ = ∑ i : I, ∑ f : F, if select i=f then w f else 0 := by simp
    _ = ∑ f : F, ∑ i : I, if select i=f then w f else 0 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro f _
      simp only [←Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,hits]

private theorem hits_zero {I F : Type*} [Fintype I] [DecidableEq F]
    {s : I → F} {f : F} (h : ∀ i, s i ≠ f) : hits s f = 0 := by simp [hits,h]

/-- For the actual winding cycle the total reserve on all original non-rim
faces is at least 0.4920 per edge, including at repeated support owners.
The inside multiplicity bound allows at most two half-deficits per III face. -/
theorem original_inner_reserve {n : ℕ} {D : RadialStrictVoronoiCover n workingUpper}
    (C : (Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.ActualAngularCycle D)) (h : NormalizedCover D.center workingUpper)
    (hk : 4 ≤ C.cycle.length) :
    (C.cycle.length:ℝ)*(4920/10000) ≤
      ∑ f ∈ (Finset.univ \ originalRimFaces D.boundary h workingUpper_lt_half),
        (areaLoss f + ownerAngles f/2) := by
  let E := fun i => (C.support i).outside
  let J := fun i => (C.support i).inside
  let L := fun f : D.Face => areaLoss f
  let P := fun f : D.Face => areaLoss f+ownerAngles f/2
  let rem := Finset.univ \ originalRimFaces D.boundary h workingUpper_lt_half
  have hP (f : D.Face) : 0 ≤ P f := by dsimp only [P]; linarith [area_loss_nonneg h f,owner_angles_nonneg f]
  have row (i : Fin C.cycle.length) : (4920:ℝ)/10000 ≤ P (E i)+L (J i)/2 := by
    simpa only [P,E,L,J,areaLoss,outside_angles] using original_support_pair_price D C i
  have per (f : D.Face) :
      (hits E f:ℝ)*P f + (hits J f:ℝ)*(L f/2) ≤ if f∈rem then P f else 0 := by
    by_cases hf : f ∈ rem
    · rw [ite_eq_left hf]
      by_cases ho : ∃ i, E i=f
      · obtain ⟨i,hi⟩ := ho
        have hj0 : hits J f=0 := hits_zero (fun j hj => inside_ne_outside C j i (hj.trans hi.symm))
        have h₁ : (hits E f:ℝ) ≤ 1 := by exact_mod_cast outside_at_most_one C (by omega) f
        simp only [hj0,Nat.cast_zero,zero_mul,add_zero]
        simpa only [one_mul] using mul_le_mul_of_nonneg_right h₁ (hP f)
      · have h0 : hits E f=0 := hits_zero (fun i hi => ho ⟨i,hi⟩)
        have h₂ : (hits J f:ℝ) ≤ 2 := by exact_mod_cast inside_at_most_two C hk f
        have hd : 0 ≤ L f := area_loss_nonneg h f
        have bound := mul_le_mul_of_nonneg_right h₂ (show 0 ≤ L f/2 by linarith)
        simp only [h0,Nat.cast_zero,zero_mul,zero_add]
        dsimp only [P,L] at *
        linarith only [bound,owner_angles_nonneg f]
    · rw [ite_eq_right hf]
      have mem : f ∈ originalRimFaces D.boundary h workingUpper_lt_half := by simpa [rem] using hf
      have h₀ : hits E f=0 := hits_zero fun i hi => by
        apply (support_disjoint_rim C h i).2
        change E i ∈ originalRimFaces D.boundary h workingUpper_lt_half
        rwa [hi]
      have h₁ : hits J f=0 := hits_zero fun i hi => by
        apply (support_disjoint_rim C h i).1
        change J i ∈ originalRimFaces D.boundary h workingUpper_lt_half
        rwa [hi]
      simp [h₀,h₁]
  have hrow := Finset.sum_le_sum (s := Finset.univ) (fun i _ => row i)
  have hall := Finset.sum_le_sum (s := Finset.univ) (fun f _ => per f)
  rw [Finset.sum_add_distrib,hits_sum E P,hits_sum J (fun f => L f/2)] at hrow
  rw [Finset.sum_add_distrib] at hall
  have hrem : (∑ f : D.Face, if f∈rem then P f else 0) = ∑ f ∈ rem,P f := by
    rw [← Finset.sum_filter]
    congr 1
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [hrem] at hall
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,P,rem]
    using hrow.trans hall

end
end DiskCovering.N26.Lower.Minimality
