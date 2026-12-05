module

public import DiskCovering.N23.Lower.Geometry.B13GlobalStars
public import DiskCovering.N23.Lower.Geometry.B13UniqueFive

@[expose] public section

/-! Consume the specified-edge five-star bound on original faces.  Once
the finite cyclic position is identified, the fixed support certificates
apply without a supplied global area inequality. -/
namespace DiskCovering.N23.Classification.StrictVoronoiCover

open UnitDiskVoronoi B13StarLoss FixedFiveStar SeamTransport
open scoped BigOperators Classical
noncomputable section
variable (D : StrictVoronoiCover)

theorem owner13_injective (hB : D.B=13) : Function.Injective (D.owner13 hB) := by
  intro i j hij
  have he := D.owner_injective hij
  exact Fin.ext (congrArg (fun x : Fin D.B => x.val) he)

theorem owner13_boundary (hB : D.B=13) (i : Fin 13) :
    D.owner13 hB i ∈ unitBoundaryCells D.center :=
  D.boundary.owner_boundary (Fin.cast hB.symm i)

/-- The ordinary five-star is disjoint from every selected OOI pair.
Its complement has sixteen other original good faces when there are
five marked owners. -/
theorem ordinary_five_global_budget (hB : D.B=13)
    (hm : (D.markedOwners hB).card=5)
    {a b c : Fin D.m} {f : D.Face}
    (haI : a∈D.interiorSites) (hd : D.degree a=5)
    (hn : ∀ i : D.TwoFan,a≠D.centralBoundary.vertex i.val)
    (ha : a∈f.val) (hb : b∈f.val) (hc : c∈f.val)
    (hab : a≠b) (hbc : b≠c) (hac : a≠c) :
    (∑ g,D.faceArea g) ≤
      (∑ i∈D.markedOwners hB,(D.b13Ring hB).fanBudget i)+
      16*equilateral*U^2+
      U^2*(starConstant+max (SeamSupport.H1 (actualBeta (D.center b) (D.center c)))
        (H2 (actualBeta (D.center b) (D.center c)))) := by
  let S := D.starFaces a
  let R := (Finset.univ : Finset D.Face) \ (S ∪ D.markedFaces)
  have hdis : Disjoint S D.markedFaces := D.ordinary_star_disjoint_marked hB haI hn
  have hS : S.card=5 := (D.starFaces_card haI).trans hd
  have hP : D.markedFaces.card=10 := by
    rw [D.markedFaces_card (D.b13_no_outside hB) (D.b13_capCount_zero hB),
      ← D.markedOwners_card hB,hm]
  have hR : R.card=16 := by
    have hh := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (S ∪ D.markedFaces))
    rw [Finset.card_union_of_disjoint hdis,hS,hP,Finset.card_univ,
      D.b13_full_face_count hB] at hh
    change R.card+(5+10)=31 at hh
    omega
  have hsplit := D.face_sum_split (Finset.subset_univ (S ∪ D.markedFaces)) D.faceArea
  rw [Finset.sum_union hdis] at hsplit
  have hgood := Finset.sum_le_sum (s:=R) (fun g _ => D.face_equilateral g)
  simp only [Finset.sum_const,hR,nsmul_eq_mul,Nat.cast_ofNat] at hgood
  have hpair := D.markedFaces_price hB
  have hstar := D.fixed_five_star haI hd ha hb hc hab hbc hac
  change (∑ g∈R,D.faceArea g)+((∑ g∈S,D.faceArea g)+
    (∑ g∈D.markedFaces,D.faceArea g))=(∑ g,D.faceArea g) at hsplit
  change (∑ g∈S,D.faceArea g)≤_ at hstar
  have hc16 : 16*(U^2*equilateral)=16*equilateral*U^2 := by ring
  linarith [hgood,hpair,hsplit,hstar,hc16]

/-- The original OOI face opposite a specified original owner edge is
used in the fixed five-star price. This keeps the very same special chord
as the subsequent thirteen-variable seam certificate. -/
theorem ordinary_five_ring_budget (hB : D.B=13)
    (hm : (D.markedOwners hB).card=5)
    {a : Fin D.m} (haI : a∈D.interiorSites) (hd : D.degree a=5)
    (hn : ∀ i : D.TwoFan,a≠D.centralBoundary.vertex i.val)
    (f : D.Face) (s : Fin 13)
    (ha : a∈f.val) (hl : D.owner13 hB s∈f.val)
    (hr : D.owner13 hB (finRotate 13 s)∈f.val) :
    (D.b13Ring hB).area ≤
      (∑ i∈D.markedOwners hB,(D.b13Ring hB).fanBudget i)+
      16*equilateral*U^2+
      U^2*(starConstant+
        max (SeamSupport.H1 (actualBeta ((D.b13Ring hB).center s)
          ((D.b13Ring hB).center ((D.b13Ring hB).next s))))
          (H2 (actualBeta ((D.b13Ring hB).center s)
            ((D.b13Ring hB).center ((D.b13Ring hB).next s))))) := by
  have hal : a≠D.owner13 hB s := by
    intro he
    exact (TwoLayerBoundaryCount.mem_interiorSites.mp haI) (he.symm ▸ D.owner13_boundary hB s)
  have har : a≠D.owner13 hB (finRotate 13 s) := by
    intro he
    exact (TwoLayerBoundaryCount.mem_interiorSites.mp haI) (he.symm ▸ D.owner13_boundary hB _)
  have hlr : D.owner13 hB s≠D.owner13 hB (finRotate 13 s) := by
    intro he
    exact FiniteCyclicList.rotate_ne (by norm_num : 2≤13) s
      ((D.owner13_injective hB he).symm)
  rw [D.b13Ring_area_eq]
  exact D.ordinary_five_global_budget hB hm haI hd hn ha hl hr hal hlr har

theorem b13_unique_one_actual_excludes (hB : D.B=13)
    (hM : D.markedOwners hB=B13RingPrice.markedOne)
    {a : Fin D.m} (haI : a∈D.interiorSites) (hd : D.degree a=5)
    (hn : ∀ i : D.TwoFan,a≠D.centralBoundary.vertex i.val)
    (f : D.Face) (ha : a∈f.val)
    (hl : D.owner13 hB 1∈f.val) (hr : D.owner13 hB (finRotate 13 1)∈f.val) : False := by
  apply (D.b13Ring hB).unique_one_excludes rfl
  have hm : (D.markedOwners hB).card=5 := by rw [hM];exact B13RingPrice.markedOne_card
  have h := D.ordinary_five_ring_budget hB hm haI hd hn f 1 ha hl hr
  rwa [hM] at h

theorem b13_unique_two_actual_excludes (hB : D.B=13)
    (hM : D.markedOwners hB=B13RingPrice.markedTwo)
    {a : Fin D.m} (haI : a∈D.interiorSites) (hd : D.degree a=5)
    (hn : ∀ i : D.TwoFan,a≠D.centralBoundary.vertex i.val)
    (f : D.Face) (ha : a∈f.val)
    (hl : D.owner13 hB 3∈f.val) (hr : D.owner13 hB (finRotate 13 3)∈f.val) : False := by
  apply (D.b13Ring hB).unique_two_excludes rfl
  have hm : (D.markedOwners hB).card=5 := by rw [hM];exact B13RingPrice.markedTwo_card
  have h := D.ordinary_five_ring_budget hB hm haI hd hn f 3 ha hl hr
  rwa [hM] at h

end
end DiskCovering.N23.Classification.StrictVoronoiCover
