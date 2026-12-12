module

public import DiskCovering.N29.Lower.B18.MarkedOffset
meta import DiskCovering.N29.Lower.B18.MarkedOffset

@[expose] public section

namespace DiskCovering.N29.Lower.B18.Classification.Eighteen.Marked
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum CountWindow PhysicalDiagram Rim cover_radius_pos positiveOwners)
open DiskCovering.N29.Lower.Classification.Eighteen (shell)
open Geometry.Basic (length length_sq sqDist_eq unitDisk_iff)
open K9.Classification.Eighteen.Chord DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord Geometry.Rod.TwoLayerBoundaryCount Geometry.Wheel.PolarChordDistance
open scoped BigOperators Classical
noncomputable section

private theorem touches_of_radial {n : ℕ} {d : Fin n→Point} {r : ℝ}
    (L : CappedMinimum 29 n r d) (i : Fin n) (hi : 1-r≤length (d i))
    (pos : 0<length (d i)) : i∈DiskCovering.N29.Lower.Classification.NineDisk.touches d r := by
  let θ := Geometry.CentralPatch.DiskRayCone.phase (d i)
  let t := length (d i)
  have rep : d i=polarPoint t θ := Geometry.CentralPatch.DiskRayCone.phase_rep _ pos
  have ht : t≤1 := by have H := (unitDisk_iff _).mp (L.inside i); dsimp [t]; nlinarith [length_sq (d i)]
  refine DiskCovering.N29.Lower.Classification.NineDisk.mem_touches.mpr ⟨polarPoint 1 θ,by simp [sqNorm_polarPoint],?_⟩
  have eqn : sqDist (polarPoint 1 θ) (d i)=(1-t)^2 := by
    conv_lhs => rw [rep,sqDist_eq,sqNorm_polarPoint,sqNorm_polarPoint,dot_polarPoint,sub_self,Real.cos_zero]
    ring
  rw [eqn]
  exact pow_le_pow_left₀ (sub_nonneg.mpr ht) (by dsimp [t]; linarith) 2

/-- Among the physical shell vertices at most one can exceed the common
outer threshold. Each consecutive pair consists of different labels. -/
theorem radial_pair {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
    (D : PhysicalDiagram d mark r) {Q : Finset (Fin n)} {v o : Fin 10→Fin n}
    (L : CappedMinimum 29 n r d) (W : CountWindow d r) (hu : r≤(Root.cap:ℝ))
    (A : Autonomous d mark r D.labels Q) (hb : (positiveOwners d).card=18)
    (P : NineLabels (shell Q (positiveOwners d) D.labels.1) (positiveOwners d) D.labels.1 v o) :
    ∀ i,min (shellRadius r (d (v i))) (shellRadius r (d (v (finRotate 10 i))))≤351/100 := by
  let T := DiskCovering.N29.Lower.Classification.NineDisk.touches d r \ positiveOwners d
  have cnt : T.card≤1 := by
    have := Finset.card_sdiff_add_card_eq_card W.positive_touch
    have := W.touch_max
    dsimp only [T]; omega
  have hr := cover_radius_pos L.covering
  have small : r<2/9 := hu.trans_lt (by norm_num [Root.cap])
  have high (i : Fin 10) (h : 351/100<shellRadius r (d (v i))) : v i∈T := by
    have outward : 1-r≤length (d (v i)) := by
      dsimp [shellRadius] at h
      norm_num [DiskCovering.N29.Lower.Classification.EightPrice.q] at h
      have eqn : (1-r)/r=1/r-1 := by field_simp [hr.ne']
      apply (div_le_div_iff_of_pos_right hr).mp
      rw [eqn, one_div]; linarith
    have hi := (Finset.mem_filter.mp (P.2.1 ▸ Finset.mem_image_of_mem v (Finset.mem_univ i))).1
    exact Finset.mem_sdiff.mpr ⟨touches_of_radial L _ outward (by linarith),
      Finset.disjoint_left.mp A.nonowners hi⟩
  intro i
  by_contra! bad
  have same := Finset.card_le_one.mp cnt _ (high i (lt_min_iff.mp bad).1) _ (high _ (lt_min_iff.mp bad).2)
  have ne : ∀ j : Fin 10, j≠finRotate 10 j := by native_decide
  exact ne i (P.1 same)

end
end DiskCovering.N29.Lower.B18.Classification.Eighteen.Marked
