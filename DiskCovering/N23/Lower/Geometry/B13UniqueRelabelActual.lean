module

public import DiskCovering.N23.Lower.Geometry.B13UniqueActual
public import DiskCovering.N23.Lower.Geometry.B13RingRelabel

@[expose] public section

/-! Final analytic consumption of a finite unique-five cyclic match.
The match records an actual OOI face and actual owner labels, together
with a cyclic permutation or reversed cyclic permutation. It supplies
no area, angle, radius, degree or exclusion oracle. -/
namespace DiskCovering.N23.Lower.Geometry.Classification.StrictVoronoiCover
open DiskCovering.N23.Lower.Classification.StrictVoronoiCover (TwoFan b13Ring centralBoundary degree markedOwners owner13)
open DiskCovering.N23.Lower.Classification (StrictVoronoiCover)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.N23.Lower.Geometry.B13RingPrice DiskCovering.N23.Lower.Geometry.SeamTransport
open scoped BigOperators Classical
noncomputable section
variable (D : StrictVoronoiCover)

theorem b13_unique_reindex_excludes (hB : D.B=13) (p : UniquePosition)
    (e : Equiv.Perm (Fin 13))
    (he : ∀ i,e (finRotate 13 i)=finRotate 13 (e i))
    (hmarked : p.marked.image e=D.markedOwners hB)
    {a : Fin D.m} (haI : a∈D.interiorSites) (hd : D.degree a=5)
    (hn : ∀ i : D.TwoFan,a≠D.centralBoundary.vertex i.val)
    (f : D.Face) (ha : a∈f.val)
    (hl : D.owner13 hB (e p.special)∈f.val)
    (hr : D.owner13 hB (e (finRotate 13 p.special))∈f.val) : False := by
  let R := D.b13Ring hB
  have he' : ∀ i,e (finRotate 13 i)=R.next (e i) := he
  have hm : (D.markedOwners hB).card=5 := by
    rw [← hmarked,Finset.card_image_of_injective _ e.injective]
    exact p.marked_card
  have hr' : D.owner13 hB (finRotate 13 (e p.special))∈f.val := by
    rw [← he p.special]
    exact hr
  have hraw := (ordinary_five_ring_budget D) hB hm haI hd hn f (e p.special) ha hl hr'
  apply (R.reindex e he').unique_position_excludes p rfl
  rw [R.reindex_area e he',R.reindex_budget_sum e he',hmarked]
  simpa only [B13RingPrice.Ring.reindex,he'] using hraw

theorem b13_unique_reflect_reindex_excludes (hB : D.B=13) (p : UniquePosition)
    (e : Equiv.Perm (Fin 13))
    (he : ∀ i,e (finRotate 13 i)=(finRotate 13).symm (e i))
    (hmarked : p.marked.image e=D.markedOwners hB)
    {a : Fin D.m} (haI : a∈D.interiorSites) (hd : D.degree a=5)
    (hn : ∀ i : D.TwoFan,a≠D.centralBoundary.vertex i.val)
    (f : D.Face) (ha : a∈f.val)
    (hl : D.owner13 hB (e p.special)∈f.val)
    (hr : D.owner13 hB (e (finRotate 13 p.special))∈f.val) : False := by
  let R := D.b13Ring hB
  have he' : ∀ i,e (finRotate 13 i)=R.next.symm (e i) := he
  have hm : (D.markedOwners hB).card=5 := by
    rw [← hmarked,Finset.card_image_of_injective _ e.injective]
    exact p.marked_card
  have hl' : D.owner13 hB (finRotate 13 (e (finRotate 13 p.special)))∈f.val := by
    have hnext := R.reflected_next e he' p.special
    change finRotate 13 (e (finRotate 13 p.special))=e p.special at hnext
    rw [hnext]
    exact hl
  have hraw := (ordinary_five_ring_budget D) hB hm haI hd hn f
    (e (finRotate 13 p.special)) ha hr hl'
  have hbeta : actualBeta ((R.reflectReindex e he').center p.special)
      ((R.reflectReindex e he').center ((R.reflectReindex e he').next p.special))=
      actualBeta (R.center (e (finRotate 13 p.special)))
        (R.center (R.next (e (finRotate 13 p.special)))) := by
    change actualBeta (DiskCovering.N23.Lower.Geometry.B13RingPrice.mirror (R.center (e p.special)))
      (DiskCovering.N23.Lower.Geometry.B13RingPrice.mirror (R.center (e (finRotate 13 p.special))))=_
    rw [DiskCovering.N23.Lower.Geometry.B13RingPrice.mirror_beta,R.reflected_next e he',actual_beta_symm]
  apply (R.reflectReindex e he').unique_position_excludes p rfl
  rw [R.reflectReindex_area e he',R.reflectReindex_budget_sum e he',hmarked]
  simp_rw [hbeta]
  exact hraw

/-- The finite output needed from the unique-five graph reduction. The
special face is kept with its physical site and original owner labels. -/
structure UniqueCyclicMatch (hB : D.B=13) (a : Fin D.m) where
  position : UniquePosition
  labels : Equiv.Perm (Fin 13)
  reflected : Bool
  successor : ∀ i,labels (finRotate 13 i)=
    if reflected then (finRotate 13).symm (labels i) else finRotate 13 (labels i)
  marked : position.marked.image labels=D.markedOwners hB
  face : D.Face
  site_mem : a∈face.val
  left_mem : D.owner13 hB (labels position.special)∈face.val
  right_mem : D.owner13 hB (labels (finRotate 13 position.special))∈face.val

/-- Once the actual graph supplies its finite cyclic match, every
analytic and whole-area premise has already been proved from D. -/
theorem b13_unique_cyclic_excludes (hB : D.B=13)
    {a : Fin D.m} (ha : a∈D.interiorSites) (hd : D.degree a=5)
    (hn : ∀ i : D.TwoFan,a≠D.centralBoundary.vertex i.val)
    (K : (UniqueCyclicMatch D) hB a) : False := by
  cases hreflect : K.reflected with
  | false =>
      have he : ∀ i,K.labels (finRotate 13 i)=finRotate 13 (K.labels i) := by
        intro i
        simpa [hreflect] using K.successor i
      exact (b13_unique_reindex_excludes D) hB K.position K.labels he K.marked
        ha hd hn K.face K.site_mem K.left_mem K.right_mem
  | true =>
      have he : ∀ i,K.labels (finRotate 13 i)=(finRotate 13).symm (K.labels i) := by
        intro i
        simpa [hreflect] using K.successor i
      exact (b13_unique_reflect_reindex_excludes D) hB K.position K.labels he K.marked
        ha hd hn K.face K.site_mem K.left_mem K.right_mem

end
end DiskCovering.N23.Lower.Geometry.Classification.StrictVoronoiCover
