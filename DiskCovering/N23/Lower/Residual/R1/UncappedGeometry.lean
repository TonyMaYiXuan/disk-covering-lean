module

public import DiskCovering.N23.Lower.Residual.R1.UncappedSource
public import DiskCovering.N23.Lower.Classification.R1SevenChargeExclusion
public import DiskCovering.N23.Lower.Classification.R1EarClusters
public import DiskCovering.N23.Lower.Classification.SharedEarNormalPair

@[expose] public section

/-! Finite conditions extracted from the original eight-shallow strict
cover. The false mask entries are the original nonneighbors, not chosen
ears. Full charge identifies each of them with its original shallow ear
and supplies the local three-fan inequality used by the fixed catalogues. -/
namespace DiskCovering.N23.Lower.Residual.R1.UncappedSource.Data

open DiskCovering.N23.Lower.Classification Classification.StrictVoronoiCover DiskCovering.N23.Lower.Geometry.Classification.StrictVoronoiCover DiskCovering.Geometry.UnitDiskVoronoi
open Classification.StrictVoronoiCover.OriginEarStar DiskCovering.N23.Lower.Residual.R1.UncappedModel DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open scoped BigOperators Classical
noncomputable section

variable {D : StrictVoronoiCover} (P : DiskCovering.N23.Lower.Residual.R1.UncappedSource.Data D)

include P in
theorem shell_card : D.centralShell.card = 8 :=
  D.centralBoundary_size.symm.trans P.rim

theorem rimIndex_injective : Function.Injective P.rimIndex := by
  intro a b h
  exact Fin.ext (congrArg (fun i : Fin D.centralBoundary.size => i.val) h)

theorem rimIndex_surjective : Function.Surjective P.rimIndex := by
  intro i
  exact ⟨Fin.cast P.rim i, Fin.ext rfl⟩

theorem rootMask_true_card :
    ((Finset.univ : Finset (Fin 8)).filter (fun i => P.rootMask i = true)).card =
      D.rootDegree := by
  let R := (Finset.univ : Finset (Fin 8)).filter (fun i => P.rootMask i = true)
  have hinj : Function.Injective (fun i : Fin 8 => D.centralBoundary.vertex (P.rimIndex i)) :=
    D.centralBoundary.vertex.injective.comp P.rimIndex_injective
  have himage : R.image (fun i => D.centralBoundary.vertex (P.rimIndex i)) =
      D.rootNeighbors := by
    ext v
    constructor
    · intro hv
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
      exact mem_neighbors.mpr ((P.rootMask_true i).mp (Finset.mem_filter.mp hi).2)
    · intro hv
      have hs := D.rootNeighbors_centralShell P.deep hv
      have he : Finset.univ.image D.centralBoundary.vertex = D.centralShell :=
        D.centralBoundary.vertex_image
      rw [← he] at hs
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hs
      obtain ⟨j, rfl⟩ := P.rimIndex_surjective i
      refine Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hi⟩
      apply (P.rootMask_true j).mpr
      rw [hi]
      exact mem_neighbors.mp hv
  have hcard := congrArg Finset.card himage
  rw [Finset.card_image_of_injective _ hinj] at hcard
  exact hcard

theorem rootMask_false_card_add :
    ((Finset.univ : Finset (Fin 8)).filter (fun i => P.rootMask i = false)).card +
      D.rootDegree = 8 := by
  have hf : ∀ mask : RootMask,
      ((Finset.univ : Finset (Fin 8)).filter (fun i => mask i = false)).card +
        ((Finset.univ : Finset (Fin 8)).filter (fun i => mask i = true)).card = 8 := by
    decide +kernel
  have h := hf P.rootMask
  rw [P.rootMask_true_card] at h
  exact h

def nonneighbor (i : Fin 8) (hi : P.rootMask i = false) :
    NonNeighbor D D.chosenOriginStar :=
  ⟨D.centralBoundary.vertex (P.rimIndex i), D.centralBoundary.vertex_mem _, by
    rw [r1_origin_eq_centralRoot D D.chosenOriginStar P.deep]
    exact (P.rootMask_false i).mp hi⟩

include P in
theorem full_charge : Fintype.card (Charge D D.chosenOriginStar) = 8 :=
  r1_charge_count_eq_eight D D.chosenOriginStar P.boundary P.shell_card P.deep P.outside

theorem rootMask_isolated (i : Fin 8) (hi : P.rootMask i = false) :
    P.rootMask ((finRotate 8).symm i) = true ∧
      P.rootMask (finRotate 8 i) = true := by
  have hnot (j : Fin 8)
      (hadj : VoronoiAdjacent D.center
        (D.centralBoundary.vertex (P.rimIndex i))
        (D.centralBoundary.vertex (P.rimIndex j))) : P.rootMask j = true := by
    by_contra hn
    have hj : P.rootMask j = false := by
      cases hval : P.rootMask j <;> simp_all
    exact r1_nonneighbors_independent D D.chosenOriginStar P.shell_card P.deep
      P.full_charge (P.nonneighbor i hi) (P.nonneighbor j hj) hadj
  constructor
  · apply hnot
    have ha := (D.centralRim_adjacent (P.rimIndex ((finRotate 8).symm i))).symm
    simpa only [P.rimIndex_next, Equiv.apply_symm_apply] using ha
  · apply hnot
    simpa only [P.rimIndex_next] using D.centralRim_adjacent (P.rimIndex i)

theorem nonneighbor_is_ear (i : Fin 8) (hi : P.rootMask i = false) :
    ∃ f : PatchFace D D.chosenOriginStar,
      earIndex D D.chosenOriginStar P.deep f = P.rimIndex i := by
  obtain ⟨f, hf⟩ := r1_earVertex_surjective D D.chosenOriginStar P.shell_card
    P.deep P.full_charge (P.nonneighbor i hi)
  refine ⟨f, D.centralBoundary.vertex.injective ?_⟩
  rw [earIndex_eq]
  exact congrArg Subtype.val hf

theorem nonneighbor_fan_positive (i : Fin 8) (hi : P.rootMask i = false) :
    0 < P.fan i := by
  obtain ⟨f, hf⟩ := P.nonneighbor_is_ear i hi
  have h := r1_ear_fan_positive D D.chosenOriginStar P.shell_card P.deep
    P.full_charge P.outside f
  rwa [hf] at h

theorem nonneighbor_three_fans (i : Fin 8) (hi : P.rootMask i = false) :
    P.fan ((finRotate 8).symm i) + P.fan i + P.fan (finRotate 8 i) ≤ 6 := by
  obtain ⟨f, hf⟩ := P.nonneighbor_is_ear i hi
  have h := r1_ear_fan_sum_le_six D D.chosenOriginStar P.boundary P.shell_card P.deep
    P.full_charge P.outside f
  simpa only [earPrev, earNext, hf, P.rimIndex_symm, P.rimIndex_next, fan] using h

theorem fan_le_three (i : Fin 8) : P.fan i ≤ 3 := by
  have h := D.fanLength_bound P.outside (P.rimIndex i)
  simpa only [fan, P.boundary, Nat.reduceSub] using h

theorem zero_has_nonneighbor_neighbor (hd : D.rootDegree ≤ 6)
    (i : Fin 8) (hi : P.fan i = 0) :
    P.rootMask ((finRotate 8).symm i) = false ∨
      P.rootMask (finRotate 8 i) = false := by
  by_contra hnot
  have hm : P.rootMask i = true := by
    cases hv : P.rootMask i
    · have h := P.nonneighbor_fan_positive i hv
      omega
    · rfl
  have hp : P.rootMask ((finRotate 8).symm i) = true := by
    cases hv : P.rootMask ((finRotate 8).symm i)
    · exact (hnot (Or.inl hv)).elim
    · rfl
  have hn : P.rootMask (finRotate 8 i) = true := by
    cases hv : P.rootMask (finRotate 8 i)
    · exact (hnot (Or.inr hv)).elim
    · rfl
  apply r1_at_most_six_zero_three_roots_excludes D D.chosenOriginStar
    P.boundary P.shell_card P.deep P.outside hd (P.rimIndex i) hi
  · rw [r1_origin_eq_centralRoot D D.chosenOriginStar P.deep, P.rimIndex_symm]
    exact (P.rootMask_true _).mp hp
  · rw [r1_origin_eq_centralRoot D D.chosenOriginStar P.deep]
    exact (P.rootMask_true _).mp hm
  · rw [r1_origin_eq_centralRoot D D.chosenOriginStar P.deep, P.rimIndex_next]
    exact (P.rootMask_true _).mp hn

end
end DiskCovering.N23.Lower.Residual.R1.UncappedSource.Data
