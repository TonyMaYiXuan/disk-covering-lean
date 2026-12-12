module

public import DiskCovering.N28.Lower.Classification.SupportTable
public import DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles

@[expose] public section

namespace DiskCovering.N28.Lower.Classification.ActualCentral
open Geometry.UnitDiskVoronoi Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open Geometry.CentralPatch.CentralRootBlock Geometry.Rod.TwoLayerBoundaryCount
open scoped BigOperators Classical
noncomputable section

variable {n : Nat} {d : Fin n → Point} {σ : ℝ} {C : BoundaryCycle d} (A : Frame d σ C)

theorem Frame.incoming_eq_outgoing (hQ : originalBlock A.root=interiorSites d)
    {i : Fin A.rim.size} (h : A.advance i=0) :
    A.supportOwner (Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous A.rim i)=A.supportOwner i := by
  have same : (0:Fin (A.advance i+1))=Fin.last (A.advance i) := Fin.ext (by simpa using h.symm)
  rw [←A.ownerAt_first hQ i,←A.ownerAt_last hQ i,same]

private theorem reaches {k : Nat} (u v : Fin k) : ∃ m : Nat,(finRotate k)^[m] u=v := by
  refine ⟨v.val+k-u.val,Fin.ext ?_⟩
  rw [Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_iterate_val]
  rw [show u.val+(v.val+k-u.val)=v.val+k by have := u.isLt; omega]
  simp [Nat.mod_eq_of_lt v.isLt]

/-- Every used owner supports an edge at an end of a positive fan. A
zero-advance fan leaves its two incident supports on exactly the same owner. -/
theorem Frame.used_support_bound (w : Fin A.rim.size→Nat)
    (stay : ∀ i,w i=0 → A.supportOwner (Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous A.rim i)=A.supportOwner i) (step : ∃ t,0<w t) :
    DiskCovering.N28.Lower.Classification.SupportPrice.single A+DiskCovering.N28.Lower.Classification.SupportPrice.multiple A≤
      (Finset.univ.filter (fun i => 0<w i)).card := by
  let P := Finset.univ.filter fun i => 0<w i
  let V := Finset.univ.filter fun a => 0<A.multiplicity a
  obtain ⟨t,ht⟩ := step
  have sub : V⊆P.image A.supportOwner := by
    intro a ha
    obtain ⟨i,hi⟩ := Finset.card_pos.mp ((Finset.mem_filter.mp ha).2 : 0<(A.fiber a).card)
    have eq : A.supportOwner i=a := (Finset.mem_filter.mp hi).2
    by_contra absent
    have dis (j : Fin A.rim.size) (h : A.supportOwner j=a) : w j=0 := by
      by_contra! hj
      exact absent (Finset.mem_image.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by omega⟩,h⟩)
    have avoid {j : Fin A.rim.size} (hj : A.supportOwner j≠a) : A.supportOwner (finRotate A.rim.size j)≠a := by
      intro found
      have same := stay _ (dis _ found)
      simp only [Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous,Equiv.symm_apply_apply] at same
      exact hj (same.trans found)
    have avoidAll (m : Nat) : A.supportOwner ((finRotate _)^[m] t)≠a := by
      induction m with
      | zero => exact fun h => (Nat.ne_of_gt ht) (dis t h)
      | succ m ih => rw [Function.iterate_succ_apply']; exact avoid ih
    obtain ⟨m,hm⟩ := reaches t i
    exact avoidAll m (hm ▸ eq)
  rw [DiskCovering.N28.Lower.Classification.SupportPrice.used_count]
  exact (Finset.card_le_card sub).trans Finset.card_image_le

theorem Frame.positive_fans_of_step (hQ : originalBlock A.root=interiorSites d) (step : ∃ t,0<A.advance t) :
    DiskCovering.N28.Lower.Classification.SupportPrice.single A+DiskCovering.N28.Lower.Classification.SupportPrice.multiple A≤
      (Finset.univ.filter (fun i => 0<A.advance i)).card :=
  A.used_support_bound A.advance (fun _ => A.incoming_eq_outgoing hQ) step

theorem Frame.positive_fans (hQ : originalBlock A.root=interiorSites d) (ho : IsEmpty (OwnerFace d)) :
    DiskCovering.N28.Lower.Classification.SupportPrice.single A+DiskCovering.N28.Lower.Classification.SupportPrice.multiple A≤
      (Finset.univ.filter (fun i => 0<A.advance i)).card := by
  have hs := A.advance_sum hQ
  rw [Fintype.card_eq_zero_iff.mpr ho,Nat.add_zero] at hs
  obtain ⟨t,ht⟩ : ∃ t,0<A.advance t := by
    by_contra! h
    have hz (i) : A.advance i=0 := by have := h i; omega
    simp only [hz,Finset.sum_const_zero] at hs
    have := C.count_pos
    omega
  exact A.positive_fans_of_step hQ ⟨t,ht⟩

theorem Frame.zero_budget (hQ : originalBlock A.root=interiorSites d) (ho : IsEmpty (OwnerFace d)) :
    (Finset.univ.filter (fun i => A.advance i=0)).card+DiskCovering.N28.Lower.Classification.SupportPrice.single A+DiskCovering.N28.Lower.Classification.SupportPrice.multiple A≤A.rim.size := by
  have h := A.positive_fans hQ ho
  have hpart := (Finset.univ : Finset (Fin A.rim.size)).card_filter_add_card_filter_not
    (fun i => A.advance i = 0)
  simp only [Finset.card_univ, Fintype.card_fin, ← Nat.pos_iff_ne_zero] at hpart
  omega

end
end DiskCovering.N28.Lower.Classification.ActualCentral
