module

public import DiskCovering.N23.Lower.Classification.LocalEarRimIncidence

@[expose] public section

/-! Count actual short and long patch partners by their original rim
incidences. A single-deep central disk with s rim edges and C selected
charge edges has exactly s-C nonroot faces outside the partner image.
Every such face has at most two rim edges; a nonshort partner has at
most one. The exact rim partition consequently gives L+C <= s, where
L counts the actual nonshort patches.

This is an incidence proof on the original embedded triangulation.
No labelled fan words, triangulations, or geometric samples are listed.
-/
namespace DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarBudget
open scoped BigOperators Classical
noncomputable section
variable (D : StrictVoronoiCover) (S : OriginStar D)

def shortPatchFaces (hz : ShellNeighbors D S) : Finset (PatchFace D S) :=
  Finset.univ.filter (ShortPatch D S hz)

def longPatchFaces (hz : ShellNeighbors D S) : Finset (PatchFace D S) :=
  Finset.univ.filter (fun f=>¬ShortPatch D S hz f)

theorem short_long_patch_card (hz : ShellNeighbors D S) :
    (shortPatchFaces D S hz).card+(longPatchFaces D S hz).card=
      Fintype.card (PatchFace D S) := by
  have he : longPatchFaces D S hz=
      Finset.univ\shortPatchFaces D S hz := by
    ext f
    simp only [longPatchFaces,shortPatchFaces,Finset.mem_filter,
      Finset.mem_sdiff,Finset.mem_univ,true_and]
  have hle : (shortPatchFaces D S hz).card≤Fintype.card (PatchFace D S) := by
    simpa only [Finset.card_univ] using
      Finset.card_le_card (Finset.subset_univ (shortPatchFaces D S hz))
  rw [he,Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ]
  omega

theorem long_patch_count_add_charge_le_rim (hz : ShellNeighbors D S)
    (hd : D.centralDeep.card=1) :
    (longPatchFaces D S hz).card+Fintype.card (Charge D S)≤
      D.centralBoundary.size := by
  let A : Finset (NonRootFace D S):=Finset.univ.image (partner D S)
  let E : Finset (NonRootFace D S):=Finset.univ\A
  have hA : A.card=Fintype.card (PatchFace D S) := by
    change (Finset.univ.image (partner D S)).card=Fintype.card (PatchFace D S)
    rw [Finset.card_image_of_injective _ (partner_injective D S),Finset.card_univ]
  have hAsub : A⊆Finset.univ:=Finset.subset_univ A
  have hAle : A.card≤Fintype.card (NonRootFace D S) := by
    simpa only [Finset.card_univ] using Finset.card_le_card hAsub
  have hcentral:=D.single_deep_face_count hd
  have hsplit:=centralSplit_card D S
  have hstar:=Fintype.card_congr (faceSplit D S)
  simp only [Fintype.card_sum] at hstar
  have hcharge:=charge_card D S
  have hE : E.card+Fintype.card (Charge D S)=D.centralBoundary.size := by
    change (Finset.univ\A).card+Fintype.card (Charge D S)=D.centralBoundary.size
    rw [Finset.card_sdiff_of_subset hAsub,Finset.card_univ]
    omega
  have hpartner (f : PatchFace D S) :
      (rimFaceEdges D (partner D S f).val).card+
        (if ¬ShortPatch D S hz f then 1 else 0)≤2 := by
    have hle:=rimFaceEdges_card_le_two D (partner D S f).val
    by_cases hf : ShortPatch D S hz f
    · simp only [hf,not_true_eq_false,ite_false,add_zero]
      exact hle
    · have hne : (rimFaceEdges D (partner D S f).val).card≠2 :=
        fun hc=>hf ((shortPatch_iff_partner_two_rim D S hz hd f).mpr hc)
      simp only [hf,not_false_eq_true,ite_true]
      omega
  have hlong : (∑ f : PatchFace D S,
      if ¬ShortPatch D S hz f then (1 : ℕ) else 0)=
        (longPatchFaces D S hz).card := by
    simp only [longPatchFaces,Finset.card_eq_sum_ones,Finset.sum_filter]
  have hpartners:=Finset.sum_le_sum (s:=(Finset.univ : Finset (PatchFace D S)))
    (fun f _=>hpartner f)
  rw [Finset.sum_add_distrib,hlong,Finset.sum_const,Finset.card_univ,
    Nat.nsmul_eq_mul] at hpartners
  have hextra:=Finset.sum_le_sum (s:=E)
    (fun g _=>rimFaceEdges_card_le_two D g.val)
  rw [Finset.sum_const,Nat.nsmul_eq_mul] at hextra
  have hdis : Disjoint E A := by
    apply Finset.disjoint_left.mpr
    intro g he ha
    exact (Finset.mem_sdiff.mp he).2 ha
  have hunion : E∪A=Finset.univ:=Finset.sdiff_union_of_subset hAsub
  have himage : (∑ g∈A,(rimFaceEdges D g.val).card)=
      ∑ f : PatchFace D S,(rimFaceEdges D (partner D S f).val).card := by
    change (∑ g∈Finset.univ.image (partner D S),(rimFaceEdges D g.val).card)=_
    rw [Finset.sum_image]
    exact fun _ _ _ _ he=>(partner_injective D S) he
  have htotal:=nonroot_rim_incidence_identity D S
  rw [←hunion,Finset.sum_union hdis] at htotal
  rw [←himage] at hpartners
  have hbudget := Nat.add_le_add hextra hpartners
  omega

/-- The form usable as a lower bound on the number of actual short
patches. It has no subtraction and remains valid at complete charge.
-/
theorem short_patch_count_shell_budget (hz : ShellNeighbors D S)
    (hd : D.centralDeep.card=1) :
    Fintype.card (PatchFace D S)+Fintype.card (Charge D S)≤
      (shortPatchFaces D S hz).card+D.centralBoundary.size := by
  have hlong:=long_patch_count_add_charge_le_rim D S hz hd
  have hsplit:=short_long_patch_card D S hz
  omega

theorem eight_rim_seven_charge_at_most_one_long (hz : ShellNeighbors D S)
    (hd : D.centralDeep.card=1) (hs : D.centralShell.card=8)
    (hc : Fintype.card (Charge D S)=7) : (longPatchFaces D S hz).card≤1 := by
  have h:=long_patch_count_add_charge_le_rim D S hz hd
  rw [D.centralBoundary_size,hs,hc] at h
  omega

theorem eight_rim_seven_charge_two_patch_has_short (hz : ShellNeighbors D S)
    (hd : D.centralDeep.card=1) (hs : D.centralShell.card=8)
    (hc : Fintype.card (Charge D S)=7)
    (hp : 2≤Fintype.card (PatchFace D S)) :
    ∃ f : PatchFace D S,ShortPatch D S hz f := by
  have h:=short_patch_count_shell_budget D S hz hd
  rw [D.centralBoundary_size,hs,hc] at h
  have hpos : 0<(shortPatchFaces D S hz).card := by omega
  obtain ⟨f,hf⟩:=Finset.card_pos.mp hpos
  exact ⟨f,(Finset.mem_filter.mp hf).2⟩

theorem eight_rim_seven_charge_three_patch_two_short (hz : ShellNeighbors D S)
    (hd : D.centralDeep.card=1) (hs : D.centralShell.card=8)
    (hc : Fintype.card (Charge D S)=7)
    (hp : Fintype.card (PatchFace D S)=3) :
    ∃ f g : PatchFace D S,f≠g ∧ ShortPatch D S hz f ∧ ShortPatch D S hz g := by
  have h:=short_patch_count_shell_budget D S hz hd
  rw [D.centralBoundary_size,hs,hc,hp] at h
  have htwo : 1<(shortPatchFaces D S hz).card := by omega
  obtain ⟨f,hf,g,hg,hfg⟩:=Finset.one_lt_card.mp htwo
  exact ⟨f,g,hfg,(Finset.mem_filter.mp hf).2,(Finset.mem_filter.mp hg).2⟩

end
end DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar
