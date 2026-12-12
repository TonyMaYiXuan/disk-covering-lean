module

public import DiskCovering.N23.Lower.Geometry.B13PreservedStars
public import DiskCovering.N23.Lower.Classification.MarkedStars

@[expose] public section

/-! The complete B13 low-degree face ledger.  A selected collection of
actual star faces replaces exactly the marked pairs it contains.  All
other original faces retain their equilateral circumradius bound.  This
proves the area input of `Ring.low_degree_excludes` rather than assuming
it.  The four branches only distinguish the marked/unmarked status of
two physical sites; they do not enumerate triangulations. -/
namespace DiskCovering.N23.Lower.Geometry.Classification.StrictVoronoiCover
open DiskCovering.N23.Lower.Classification.StrictVoronoiCover (TwoFan adjacent_five_star_union_card b13Ring b13Ring_area_eq b13_capCount_zero b13_eight_marked_count b13_four_or_two_five b13_full_face_count b13_nine_repeated_marked_count b13_no_outside centralBoundary centralShell centralVertex_inner degree faceArea markedOwner markedOwner_injective markedOwners markedOwners_card markedOwners_noAdjacent starFaces starFaces_card starFaces_inter_card supportOwner twoFanFace twoFanFace_injective twoFan_degree_ge_five twoFan_five_not_adjacent twoFan_price)
open DiskCovering.N23.Lower.Classification (StrictVoronoiCover)
open Root (U)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.N23.Lower.Geometry.B13StarLoss
open scoped BigOperators Classical
noncomputable section
variable (D : StrictVoronoiCover)

private theorem sum_partition {α : Type*} [Fintype α] [DecidableEq α]
    (S : Finset α) (w : α → ℝ) :
    (∑ x ∈ Finset.univ \ S,w x)+(∑ x ∈ S,w x)=∑ x,w x := by
  have hdis : Disjoint (Finset.univ \ S) S := Finset.disjoint_left.mpr (by
    intro x hx hs
    exact (Finset.mem_sdiff.mp hx).2 hs)
  have he : (Finset.univ \ S) ∪ S = Finset.univ := by
    ext x
    simp
  rw [← Finset.sum_union hdis,he]

def fanFacesOf (J : Finset D.TwoFan) : Finset D.Face :=
  (J ×ˢ (Finset.univ : Finset (Fin 2))).image (fun x => D.twoFanFace x.1 x.2)

theorem fanFacesOf_card (hB : D.B=13) (J : Finset D.TwoFan) :
    ((fanFacesOf D) J).card=2*J.card := by
  rw [fanFacesOf,Finset.card_image_of_injective _
    (D.twoFanFace_injective (D.b13_no_outside hB) (D.b13_capCount_zero hB)),
    Finset.card_product,Finset.card_univ,Fintype.card_fin]
  omega

theorem fanFacesOf_price (hB : D.B=13) (J : Finset D.TwoFan) :
    (∑ f ∈ (fanFacesOf D) J,D.faceArea f) ≤
      ∑ i ∈ J,(D.b13Ring hB).fanBudget (D.markedOwner hB i) := by
  rw [fanFacesOf,Finset.sum_image]
  · rw [Finset.sum_product]
    simp only [Fin.sum_univ_two]
    exact Finset.sum_le_sum (fun i _ => (D.twoFan_price hB i).le)
  · intro x _ y _ h
    exact D.twoFanFace_injective (D.b13_no_outside hB) (D.b13_capCount_zero hB) h

/-- Replace a local collection of original faces and precisely the fan
pairs contained in it. `membership` is literal physical incidence, not
an isomorphism or a new free angle vector. -/
theorem global_pair_replacement (hB : D.B=13) (S : Finset D.Face)
    (J : Finset D.TwoFan)
    (membership : ∀ i k,D.twoFanFace i k∈S ↔ i∈J)
    (hlocal : (∑ f ∈ S,D.faceArea f) <
      (∑ i ∈ J,(D.b13Ring hB).fanBudget (D.markedOwner hB i))+
      ((S.card : ℝ)-2*(J.card : ℝ))*equilateral*U^2-U^2/2) :
    (∑ f,D.faceArea f) <
      (∑ i ∈ D.markedOwners hB,(D.b13Ring hB).fanBudget i)+
      (31-2*((D.markedOwners hB).card : ℝ))*equilateral*U^2-U^2/2 := by
  let K := (Finset.univ : Finset D.TwoFan) \ J
  let P := (fanFacesOf D) K
  let R := (Finset.univ : Finset D.Face) \ (S ∪ P)
  have hSP : Disjoint S P := Finset.disjoint_left.mpr (by
    intro f hs hp
    obtain ⟨⟨i,k⟩,hik,he⟩ := Finset.mem_image.mp hp
    have hi : i∈K := (Finset.mem_product.mp hik).1
    have hin : i∈J := (membership i k).mp (by rw [he];exact hs)
    exact (Finset.mem_sdiff.mp hi).2 hin)
  have harea := sum_partition (S ∪ P) D.faceArea
  rw [Finset.sum_union hSP] at harea
  have houtside := (fanFacesOf_price D) hB K
  have hgood := Finset.sum_le_sum (s:=R) (fun f _ => (face_equilateral D) f)
  simp only [Finset.sum_const,nsmul_eq_mul] at hgood
  have hfaces := Finset.card_sdiff_add_card_eq_card
    (Finset.subset_univ (S ∪ P))
  rw [Finset.card_union_of_disjoint hSP,Finset.card_univ,
    D.b13_full_face_count hB] at hfaces
  have hP : P.card=2*K.card := (fanFacesOf_card D) hB K
  rw [hP] at hfaces
  have hcounts := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ J)
  rw [Finset.card_univ,Fintype.card_coe,← D.markedOwners_card hB] at hcounts
  have hfacesR : (R.card : ℝ)+(S.card : ℝ)+2*(K.card : ℝ)=31 := by
    have h : R.card+S.card+2*K.card=31 := by
      change R.card+(S.card+2*K.card)=31 at hfaces
      omega
    exact_mod_cast h
  have hcountsR : (K.card : ℝ)+(J.card : ℝ)=(D.markedOwners hB).card := by
    exact_mod_cast hcounts
  have hbudget := sum_partition J
    (fun i : D.TwoFan => (D.b13Ring hB).fanBudget (D.markedOwner hB i))
  have hall : (∑ i : D.TwoFan,(D.b13Ring hB).fanBudget (D.markedOwner hB i))=
      ∑ i∈D.markedOwners hB,(D.b13Ring hB).fanBudget i := by
    rw [markedOwners,Finset.sum_image (fun i _ j _ h => D.markedOwner_injective hB h)]
  rw [hall] at hbudget
  have hweight := congrArg (fun x : ℝ => x*equilateral*U^2) hfacesR
  have hmark := congrArg (fun x : ℝ => 2*x*equilateral*U^2) hcountsR
  change (∑ f∈R,D.faceArea f)+((∑ f∈S,D.faceArea f)+(∑ f∈P,D.faceArea f))=
    (∑ f,D.faceArea f) at harea
  change (∑ f∈P,D.faceArea f)≤_ at houtside
  change (∑ i∈K,(D.b13Ring hB).fanBudget (D.markedOwner hB i))+
    (∑ i∈J,(D.b13Ring hB).fanBudget (D.markedOwner hB i))=_ at hbudget
  nlinarith

private theorem replacement_excludes (hB : D.B=13)
    (hcount : (D.markedOwners hB).card=5 ∨ (D.markedOwners hB).card=6)
    (S : Finset D.Face) (J : Finset D.TwoFan)
    (membership : ∀ i k,D.twoFanFace i k∈S ↔ i∈J)
    (hlocal : (∑ f∈S,D.faceArea f)<
      (∑ i∈J,(D.b13Ring hB).fanBudget (D.markedOwner hB i))+
      ((S.card : ℝ)-2*(J.card : ℝ))*equilateral*U^2-U^2/2) : False := by
  apply (D.b13Ring hB).low_degree_excludes (D.markedOwners hB)
    (D.markedOwners_noAdjacent hB) hcount
  rw [D.b13Ring_area_eq]
  exact ((global_pair_replacement D) hB S J membership hlocal).le

theorem b13_four_excludes (hB : D.B=13)
    (hcount : (D.markedOwners hB).card=5 ∨ (D.markedOwners hB).card=6)
    {a : Fin D.m} (ha : a∈D.interiorSites) (hd : D.degree a=4) : False := by
  have hn (i : D.TwoFan) : a≠D.centralBoundary.vertex i.val := by
    intro he
    have h := D.twoFan_degree_ge_five hB i
    rw [← he,hd] at h
    omega
  apply (replacement_excludes D) hB hcount (D.starFaces a) ∅
  · intro i k
    rw [(twoFanFace_mem_star_iff D) hB i k ha]
    simp only [Finset.notMem_empty,iff_false]
    exact hn i
  · have h := (four_star_loss D) ha hd
    rw [D.starFaces_card ha,hd]
    simp only [Finset.sum_empty,Finset.card_empty,Nat.cast_zero,Nat.cast_ofNat,
      mul_zero,sub_zero,zero_add]
    nlinarith

private theorem two_ordinary_five_excludes (hB : D.B=13)
    (hcount : (D.markedOwners hB).card=5 ∨ (D.markedOwners hB).card=6)
    {a b : Fin D.m} (ha : a∈D.interiorSites) (hb : b∈D.interiorSites)
    (hab : a≠b) (hda : D.degree a=5) (hdb : D.degree b=5)
    (hna : ∀ i : D.TwoFan,a≠D.centralBoundary.vertex i.val)
    (hnb : ∀ i : D.TwoFan,b≠D.centralBoundary.vertex i.val) : False := by
  apply (replacement_excludes D) hB hcount (D.starFaces a ∪ D.starFaces b) ∅
  · intro i k
    rw [Finset.mem_union,(twoFanFace_mem_star_iff D) hB i k ha,
      (twoFanFace_mem_star_iff D) hB i k hb]
    simp [hna i,hnb i]
  · simp only [Finset.sum_empty,Finset.card_empty,Nat.cast_zero,mul_zero,
      sub_zero,zero_add]
    by_cases hadj : VoronoiAdjacent D.center a b
    · have h := (adjacent_five_stars_loss D) ha hb hadj hda hdb
      rw [D.adjacent_five_star_union_card ha hb hadj hda hdb]
      norm_num
      nlinarith
    · have h := (nonadjacent_five_stars_loss D) ha hb hab hadj hda hdb
      rw [(nonadjacent_five_star_union_card D) ha hb hab hadj hda hdb]
      norm_num
      nlinarith

private theorem one_marked_five_excludes (hB : D.B=13)
    (hcount : (D.markedOwners hB).card=5 ∨ (D.markedOwners hB).card=6)
    (i : D.TwoFan) {b : Fin D.m} (hb : b∈D.interiorSites)
    (hda : D.degree (D.centralBoundary.vertex i.val)=5) (hdb : D.degree b=5)
    (hnb : ∀ j : D.TwoFan,b≠D.centralBoundary.vertex j.val) : False := by
  let a := D.centralBoundary.vertex i.val
  have ha : a∈D.interiorSites := DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.mem_interiorSites.mpr (D.centralVertex_inner i.val)
  have hab : a≠b := (hnb i).symm
  apply (replacement_excludes D) hB hcount (D.starFaces a ∪ D.starFaces b) {i}
  · intro j k
    rw [Finset.mem_union,(twoFanFace_mem_star_iff D) hB j k ha,
      (twoFanFace_mem_star_iff D) hB j k hb,Finset.mem_singleton]
    have he : a=D.centralBoundary.vertex j.val ↔ j=i := by
      constructor
      · intro he
        exact (Subtype.ext (D.centralBoundary.vertex.injective he)).symm
      · intro he
        subst j
        rfl
    simp only [he,hnb j,or_false]
  · simp only [Finset.sum_singleton,Finset.card_singleton,Nat.cast_one,mul_one]
    by_cases hadj : VoronoiAdjacent D.center a b
    · have h := (twoFan_adjacent_star_loss D) hB i hb hadj hda hdb
      rw [D.adjacent_five_star_union_card ha hb hadj hda hdb]
      norm_num
      nlinarith
    · have hinter : D.starFaces a∩D.starFaces b=∅ := by
        apply Finset.card_eq_zero.mp
        rw [D.starFaces_inter_card ha hab,ite_eq_right hadj]
      have hdis := Finset.disjoint_iff_inter_eq_empty.mpr hinter
      rw [Finset.sum_union hdis,
        (nonadjacent_five_star_union_card D) ha hb hab hadj hda hdb]
      have h₀ := (twoFan_star_loss D) hB i hda
      have h₁ := (five_star_loss D) hb hdb
      norm_num
      nlinarith

private theorem two_marked_five_excludes (hB : D.B=13)
    (hcount : (D.markedOwners hB).card=5 ∨ (D.markedOwners hB).card=6)
    (i j : D.TwoFan) (hij : i≠j)
    (hdi : D.degree (D.centralBoundary.vertex i.val)=5)
    (hdj : D.degree (D.centralBoundary.vertex j.val)=5) : False := by
  let a := D.centralBoundary.vertex i.val
  let b := D.centralBoundary.vertex j.val
  have ha : a∈D.interiorSites := DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.mem_interiorSites.mpr (D.centralVertex_inner i.val)
  have hb : b∈D.interiorSites := DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.mem_interiorSites.mpr (D.centralVertex_inner j.val)
  have hab : a≠b := fun he => hij (Subtype.ext (D.centralBoundary.vertex.injective he))
  have hadj : ¬ VoronoiAdjacent D.center a b := D.twoFan_five_not_adjacent hB i j hij hdi hdj
  apply (replacement_excludes D) hB hcount (D.starFaces a ∪ D.starFaces b) {i,j}
  · intro l k
    rw [Finset.mem_union,(twoFanFace_mem_star_iff D) hB l k ha,
      (twoFanFace_mem_star_iff D) hB l k hb]
    have ha' : a=D.centralBoundary.vertex l.val ↔ l=i := by
      constructor
      · intro he
        exact (Subtype.ext (D.centralBoundary.vertex.injective he)).symm
      · rintro rfl
        rfl
    have hb' : b=D.centralBoundary.vertex l.val ↔ l=j := by
      constructor
      · intro he
        exact (Subtype.ext (D.centralBoundary.vertex.injective he)).symm
      · rintro rfl
        rfl
    simp only [ha',hb',Finset.mem_insert,Finset.mem_singleton]
  · have hinter : D.starFaces a∩D.starFaces b=∅ := by
      apply Finset.card_eq_zero.mp
      rw [D.starFaces_inter_card ha hab,ite_eq_right hadj]
    have hdis := Finset.disjoint_iff_inter_eq_empty.mpr hinter
    rw [Finset.sum_union hdis,
      (nonadjacent_five_star_union_card D) ha hb hab hadj hdi hdj]
    have hpair : ({i,j} : Finset D.TwoFan).card=2 := by simp [hij]
    simp only [Finset.sum_pair hij,hpair,Nat.cast_ofNat]
    have h₀ := (twoFan_star_loss D) hB i hdi
    have h₁ := (twoFan_star_loss D) hB j hdj
    nlinarith

/-- Any two distinct actual degree-five interior sites give the required
half-unit normalized deficit, including all marked-pair overlap cases. -/
theorem b13_two_five_excludes (hB : D.B=13)
    (hcount : (D.markedOwners hB).card=5 ∨ (D.markedOwners hB).card=6)
    {a b : Fin D.m} (ha : a∈D.interiorSites) (hb : b∈D.interiorSites)
    (hab : a≠b) (hda : D.degree a=5) (hdb : D.degree b=5) : False := by
  by_cases hma : ∃ i : D.TwoFan,a=D.centralBoundary.vertex i.val
  · obtain ⟨i,rfl⟩ := hma
    by_cases hmb : ∃ j : D.TwoFan,b=D.centralBoundary.vertex j.val
    · obtain ⟨j,rfl⟩ := hmb
      have hij : i≠j := by intro he; subst j; exact hab rfl
      exact (two_marked_five_excludes D) hB hcount i j hij hda hdb
    · push Not at hmb
      exact (one_marked_five_excludes D) hB hcount i hb hda hdb hmb
  · push Not at hma
    by_cases hmb : ∃ j : D.TwoFan,b=D.centralBoundary.vertex j.val
    · obtain ⟨j,rfl⟩ := hmb
      exact (one_marked_five_excludes D) hB hcount j ha hdb hda hma
    · push Not at hmb
      exact (two_ordinary_five_excludes D) hB hcount ha hb hab hda hdb hma hmb

/-- The complete low-degree branch, without an area or angle premise. -/
theorem b13_low_degree_excludes (hB : D.B=13)
    (hcount : (D.markedOwners hB).card=5 ∨ (D.markedOwners hB).card=6)
    (hlow : (∃ a∈D.interiorSites,D.degree a=4) ∨
      ∃ a∈D.interiorSites,∃ b∈D.interiorSites,
        a≠b ∧ D.degree a=5 ∧ D.degree b=5) : False := by
  rcases hlow with ⟨a,ha,hd⟩ | ⟨a,ha,b,hb,hab,hda,hdb⟩
  · exact (b13_four_excludes D) hB hcount ha hd
  · exact (b13_two_five_excludes D) hB hcount ha hb hab hda hdb

/-- Every repeated-support nine-rim branch is closed by its actual degree
sum. No chosen low-degree site or face-area inequality is a premise. -/
theorem b13_nine_repeated_excludes (hB : D.B=13)
    (hs : D.centralShell.card=9) (hn : ¬ Function.Injective D.supportOwner) : False := by
  exact (b13_low_degree_excludes D) hB (D.b13_nine_repeated_marked_count hB hs hn)
    (D.b13_four_or_two_five hB (D.b13_no_outside hB) (by omega))

theorem b13_eight_low_degree_excludes (hB : D.B=13) (hs : D.centralShell.card=8)
    (hlow : (∃ a∈D.interiorSites,D.degree a=4) ∨
      ∃ a∈D.interiorSites,∃ b∈D.interiorSites,
        a≠b ∧ D.degree a=5 ∧ D.degree b=5) : False := by
  exact (b13_low_degree_excludes D) hB (Or.inl (D.b13_eight_marked_count hB hs)) hlow

end
end DiskCovering.N23.Lower.Geometry.Classification.StrictVoronoiCover
