module

public import DiskCovering.N23.Lower.Geometry.B13ActualStars
public import DiskCovering.N23.Lower.Classification.TwoFanPrices

@[expose] public section

/-! Original-face ledgers for a degree-five two-step fan.  The supplied
pair inequality is precisely the preserved-angle price of the physical
pair, with its original boundary charges already cancelled against the
same fan budget.  Every remaining angle and area below belongs to the
same complete actual star. -/
namespace DiskCovering.N23.Lower.Geometry.Classification.StrictVoronoiCover
open DiskCovering.N23.Lower.Classification.StrictVoronoiCover (TwoFan adjacent_five_star_union_card b13Ring b13_capCount_zero b13_no_outside centralBoundary centralVertex_inner degree faceArea markedFaces markedOwner starFaces starFaces_card starFaces_inter_card twoFanFace twoFanFace_injective twoFanFace_vertices twoFan_preserved_price)
open DiskCovering.N23.Lower.Classification (StrictVoronoiCover)
open Root (U U_pos)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.N23.Lower.Geometry.B13StarLoss DiskCovering.N23.Lower.Geometry.B13FanPrice
open scoped BigOperators Classical
noncomputable section
variable (D : StrictVoronoiCover)

theorem face_sum_split {S T : Finset D.Face} (hST : S ⊆ T) (w : D.Face → ℝ) :
    (∑ f ∈ T \ S, w f)+(∑ f ∈ S, w f) = ∑ f ∈ T, w f := by
  have hdis : Disjoint (T \ S) S := Finset.disjoint_left.mpr (by
    intro f hf hs
    exact (Finset.mem_sdiff.mp hf).2 hs)
  have he : (T \ S) ∪ S = T := by
    ext f
    constructor
    · intro hf
      rcases Finset.mem_union.mp hf with hf | hf
      · exact (Finset.mem_sdiff.mp hf).1
      · exact hST hf
    · intro hf
      by_cases hs : f ∈ S
      · exact Finset.mem_union.mpr (Or.inr hs)
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mpr ⟨hf,hs⟩))
  rw [← Finset.sum_union hdis, he]

theorem preserved_five_star_loss {a : Fin D.m} (ha : a ∈ D.interiorSites)
    (hdegree : D.degree a = 5) (f₀ f₁ : D.Face) (hne : f₀ ≠ f₁)
    (h₀ : f₀ ∈ D.starFaces a) (h₁ : f₁ ∈ D.starFaces a) (budget : ℝ)
    (pair : D.faceArea f₀+D.faceArea f₁+
      U^2*eta*((starAngle D) a f₀+(starAngle D) a f₁) <
        budget+U^2*(extraPair-basePair)) :
    (∑ f ∈ D.starFaces a, D.faceArea f) <
      budget+U^2*(3*equilateral-1/4) := by
  let P : Finset D.Face := {f₀,f₁}
  have hP : P.card = 2 := by simp [P,hne]
  have hPS : P ⊆ D.starFaces a := by
    intro f hf
    rcases (show f=f₀ ∨ f=f₁ by simpa [P] using hf) with rfl | rfl
    · exact h₀
    · exact h₁
  have hR : (D.starFaces a \ P).card = 3 := by
    have h := Finset.card_sdiff_add_card_eq_card hPS
    rw [D.starFaces_card ha,hdegree,hP] at h
    omega
  have hrest := Finset.sum_le_sum (s:=D.starFaces a \ P) (fun f hf =>
    (incident_face_price D) (((mem_starFaces D) a f).mp (Finset.mem_sdiff.mp hf).1)
      DiskCovering.N23.Lower.Geometry.B13StarLoss.eta_positive)
  have harea := (face_sum_split D) hPS D.faceArea
  have hangle := (face_sum_split D) hPS ((starAngle D) a)
  rw [(star_angle_sum D) ha] at hangle
  simp only [P,Finset.sum_pair hne] at harea hangle
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    P, hR, nsmul_eq_mul, Nat.cast_ofNat] at hrest
  have hcomb : (∑ f ∈ D.starFaces a, D.faceArea f) + U^2*eta*(2*Real.pi) =
      (∑ x ∈ D.starFaces a \ {f₀, f₁}, D.faceArea x +
        U^2*eta*∑ i ∈ D.starFaces a \ {f₀, f₁}, (starAngle D) a i) +
      (D.faceArea f₀ + D.faceArea f₁ +
        U^2*eta*((starAngle D) a f₀ + (starAngle D) a f₁)) := by
    rw [← harea, ← hangle]
    ring
  have hlin : U^2*(extraPair-basePair) + U^2*(3*etaPlus) +
      U^2*(basePair+3*equilateral-(extraPair+3*etaPlus-2*eta*Real.pi)) -
      U^2*(1/4) =
      U^2*(3*equilateral-1/4) + U^2*eta*(2*Real.pi) := by ring
  have hl := mul_lt_mul_of_pos_left DiskCovering.N23.Lower.Geometry.B13StarLoss.preserved_ear_loss
    (sq_pos_of_pos U_pos)
  linarith [pair, hrest, hcomb, hlin, hl]

/-- The preserved physical pair is outside the second star: a pair of
OOI faces has only its own interior vertex.  The remaining actual union
has four single-mark faces and two shared faces. -/
theorem preserved_adjacent_five_stars_loss {a b : Fin D.m}
    (ha : a ∈ D.interiorSites) (hb : b ∈ D.interiorSites)
    (hab : VoronoiAdjacent D.center a b) (hda : D.degree a = 5)
    (hdb : D.degree b = 5) (f₀ f₁ : D.Face) (hne : f₀ ≠ f₁)
    (ha₀ : f₀ ∈ D.starFaces a) (ha₁ : f₁ ∈ D.starFaces a)
    (hb₀ : f₀ ∉ D.starFaces b) (hb₁ : f₁ ∉ D.starFaces b) (budget : ℝ)
    (pair : D.faceArea f₀+D.faceArea f₁+
      U^2*eta*((starAngle D) a f₀+(starAngle D) a f₁) <
        budget+U^2*(extraPair-basePair)) :
    (∑ f ∈ D.starFaces a ∪ D.starFaces b, D.faceArea f) <
      budget+U^2*(6*equilateral-1/2) := by
  let T := D.starFaces a ∪ D.starFaces b
  let J := D.starFaces a ∩ D.starFaces b
  let P : Finset D.Face := {f₀,f₁}
  let R := T \ (J ∪ P)
  let ang := fun f => (starAngle D) a f+(starAngle D) b f
  have hJ : J.card = 2 := by
    dsimp [J]
    rw [D.starFaces_inter_card ha hab.1,ite_eq_left hab]
  have hT : T.card = 8 := D.adjacent_five_star_union_card ha hb hab hda hdb
  have hP : P.card = 2 := by simp [P,hne]
  have hPT : P ⊆ T := by
    intro f hf
    rcases (show f=f₀ ∨ f=f₁ by simpa [P] using hf) with rfl | rfl
    · exact Finset.mem_union.mpr (Or.inl ha₀)
    · exact Finset.mem_union.mpr (Or.inl ha₁)
  have hJT : J ⊆ T := fun f hf => Finset.mem_union.mpr
    (Or.inl (Finset.mem_inter.mp hf).1)
  have hJP : Disjoint J P := Finset.disjoint_left.mpr (by
    intro f hf hp
    rcases (show f=f₀ ∨ f=f₁ by simpa [P] using hp) with rfl | rfl
    · exact hb₀ (Finset.mem_inter.mp hf).2
    · exact hb₁ (Finset.mem_inter.mp hf).2)
  have hsub : J ∪ P ⊆ T := Finset.union_subset hJT hPT
  have hR : R.card = 4 := by
    have h := Finset.card_sdiff_add_card_eq_card hsub
    rw [Finset.card_union_of_disjoint hJP,hJ,hP,hT] at h
    dsimp [R]
    omega
  have hRsingle : R ⊆ T \ J := by
    intro f hf
    obtain ⟨ht,hnot⟩ := Finset.mem_sdiff.mp hf
    exact Finset.mem_sdiff.mpr ⟨ht,fun hj => hnot (Finset.mem_union.mpr (Or.inl hj))⟩
  have hrest := Finset.sum_le_sum (s:=R) (fun f hf =>
    (one_mark_face_price D) (hRsingle hf) DiskCovering.N23.Lower.Geometry.B13StarLoss.eta_positive)
  have hnegative : ∀ t ∈ Set.Icc (0 : ℝ) Real.pi,
      DiskCovering.N23.Lower.Geometry.StarPrice.F t+(-eta)*t ≤ etaMinus := DiskCovering.N23.Lower.Geometry.B13StarLoss.eta_negative
  have hshared := Finset.sum_le_sum (s:=J) (fun f hf =>
    (shared_incident_face_price D (price:=eta)) hab.1
      (((mem_starFaces D) a f).mp (Finset.mem_inter.mp hf).1)
      (((mem_starFaces D) b f).mp (Finset.mem_inter.mp hf).2) hnegative)
  have hangle : (∑ f ∈ T, ang f) = 4*Real.pi := by
    rw [Finset.sum_add_distrib,
      (star_angle_sum_over D) ha T Finset.subset_union_left,
      (star_angle_sum_over D) hb T Finset.subset_union_right]
    ring
  have hb₀' : (starAngle D) b f₀ = 0 := (starAngle_of_not_mem D)
    (fun h => hb₀ (((mem_starFaces D) b f₀).mpr h))
  have hb₁' : (starAngle D) b f₁ = 0 := (starAngle_of_not_mem D)
    (fun h => hb₁ (((mem_starFaces D) b f₁).mpr h))
  have hsplit := (face_sum_split D) hsub
    (fun f => D.faceArea f+U^2*eta*ang f)
  rw [Finset.sum_union hJP] at hsplit
  dsimp [ang] at hsplit
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum,
    P, Finset.sum_pair hne] at hsplit
  have hangle' : ∑ x ∈ T, (starAngle D) a x + ∑ x ∈ T, (starAngle D) b x = 4*Real.pi := by
    simpa only [ang, Finset.sum_add_distrib] using hangle
  rw [hangle',hb₀',hb₁',add_zero,add_zero] at hsplit
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    R, P, hR, hJ, nsmul_eq_mul, Nat.cast_ofNat] at hrest hshared
  have hpair_ang : D.faceArea f₀+U^2*eta*(starAngle D) a f₀ +
      (D.faceArea f₁+U^2*eta*(starAngle D) a f₁) =
      D.faceArea f₀+D.faceArea f₁+U^2*eta*((starAngle D) a f₀+(starAngle D) a f₁) := by ring
  have hlin : U^2*(extraPair-basePair) + U^2*(4*etaPlus) +
      U^2*(2*etaMinus+eta*(2*Real.pi)) +
      U^2*(basePair+6*equilateral-(extraPair+4*etaPlus+2*etaMinus-2*eta*Real.pi)) -
      U^2*(1/2) =
      U^2*(6*equilateral-1/2) + U^2*eta*(4*Real.pi) := by ring
  have hl := mul_lt_mul_of_pos_left DiskCovering.N23.Lower.Geometry.B13StarLoss.preserved_adjacent_loss
    (sq_pos_of_pos U_pos)
  change (∑ f ∈ T,D.faceArea f) < _
  linarith [pair, hrest, hshared, hsplit, hpair_ang, hlin, hl]

theorem twoFanFace_mem_star (hB : D.B = 13) (i : D.TwoFan) (k : Fin 2) :
    D.twoFanFace i k ∈ D.starFaces (D.centralBoundary.vertex i.val) := by
  apply ((mem_starFaces D) _ _).mpr
  rw [D.twoFanFace_vertices (D.b13_no_outside hB)]
  simp

/-- An OOI face contains exactly its own interior fan vertex. -/
theorem twoFanFace_not_mem_other_star (hB : D.B = 13) (i : D.TwoFan) (k : Fin 2)
    {a : Fin D.m} (ha : a ∈ D.interiorSites)
    (hne : a ≠ D.centralBoundary.vertex i.val) :
    D.twoFanFace i k ∉ D.starFaces a := by
  intro h
  have hv := ((mem_starFaces D) a _).mp h
  rw [D.twoFanFace_vertices (D.b13_no_outside hB)] at hv
  simp only [Finset.mem_insert,Finset.mem_singleton] at hv
  rcases hv with he | he | he
  · exact hne he
  · exact (DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.mem_interiorSites.mp ha) (he.symm ▸ D.boundary.owner_boundary _)
  · exact (DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.mem_interiorSites.mp ha) (he.symm ▸ D.boundary.owner_boundary _)

theorem twoFan_faces_distinct (hB : D.B = 13) (i : D.TwoFan) :
    D.twoFanFace i 0 ≠ D.twoFanFace i 1 := by
  intro he
  have hh : (i,(0 : Fin 2))=(i,(1 : Fin 2)) :=
    D.twoFanFace_injective (D.b13_no_outside hB) (D.b13_capCount_zero hB) he
  exact (by decide : (0 : Fin 2) ≠ 1) (congrArg Prod.snd hh)

theorem twoFanFace_mem_star_iff (hB : D.B = 13) (i : D.TwoFan) (k : Fin 2)
    {a : Fin D.m} (ha : a ∈ D.interiorSites) :
    D.twoFanFace i k ∈ D.starFaces a ↔ a=D.centralBoundary.vertex i.val := by
  constructor
  · intro hf
    by_contra hn
    exact (twoFanFace_not_mem_other_star D) hB i k ha hn hf
  · intro he
    rw [he]
    exact (twoFanFace_mem_star D) hB i k

/-- The preserved deficit on an actual degree-five marked fan. All pair
prices, centers, face witnesses and star angles are now supplied by D. -/
theorem twoFan_star_loss (hB : D.B = 13) (i : D.TwoFan)
    (hd : D.degree (D.centralBoundary.vertex i.val) = 5) :
    (∑ f ∈ D.starFaces (D.centralBoundary.vertex i.val), D.faceArea f) <
      (D.b13Ring hB).fanBudget (D.markedOwner hB i)+
        U^2*(3*equilateral-1/4) := by
  apply (preserved_five_star_loss D)
    (DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.mem_interiorSites.mpr (D.centralVertex_inner i.val)) hd
    (D.twoFanFace i 0) (D.twoFanFace i 1) ((twoFan_faces_distinct D) hB i)
    ((twoFanFace_mem_star D) hB i 0) ((twoFanFace_mem_star D) hB i 1)
  exact D.twoFan_preserved_price hB i

/-- If the other actual degree-five star meets this fan vertex, the
two original OOI faces remain outside the other star automatically. -/
theorem twoFan_adjacent_star_loss (hB : D.B = 13) (i : D.TwoFan)
    {b : Fin D.m} (hb : b ∈ D.interiorSites)
    (hadj : VoronoiAdjacent D.center (D.centralBoundary.vertex i.val) b)
    (hda : D.degree (D.centralBoundary.vertex i.val) = 5)
    (hdb : D.degree b = 5) :
    (∑ f ∈ D.starFaces (D.centralBoundary.vertex i.val) ∪ D.starFaces b,
      D.faceArea f) <
      (D.b13Ring hB).fanBudget (D.markedOwner hB i)+
        U^2*(6*equilateral-1/2) := by
  apply (preserved_adjacent_five_stars_loss D)
    (DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.mem_interiorSites.mpr (D.centralVertex_inner i.val)) hb hadj hda hdb
    (D.twoFanFace i 0) (D.twoFanFace i 1) ((twoFan_faces_distinct D) hB i)
    ((twoFanFace_mem_star D) hB i 0) ((twoFanFace_mem_star D) hB i 1)
    ((twoFanFace_not_mem_other_star D) hB i 0 hb hadj.1.symm)
    ((twoFanFace_not_mem_other_star D) hB i 1 hb hadj.1.symm)
  exact D.twoFan_preserved_price hB i

theorem ordinary_star_disjoint_marked (hB : D.B = 13)
    {a : Fin D.m} (ha : a ∈ D.interiorSites)
    (hn : ∀ i : D.TwoFan, a ≠ D.centralBoundary.vertex i.val) :
    Disjoint (D.starFaces a) D.markedFaces := by
  apply Finset.disjoint_left.mpr
  intro f hf hm
  obtain ⟨⟨i,k⟩,_,he⟩ := Finset.mem_image.mp hm
  rw [← he] at hf
  exact (twoFanFace_not_mem_other_star D) hB i k ha (hn i) hf

/-- The star of a marked fan meets the entire selected pair family in
exactly its own two faces; no OOI area is charged to a second inner site. -/
theorem twoFan_star_marked_inter (hB : D.B = 13) (i : D.TwoFan) :
    D.starFaces (D.centralBoundary.vertex i.val) ∩ D.markedFaces =
      {D.twoFanFace i 0,D.twoFanFace i 1} := by
  ext f
  constructor
  · intro hf
    obtain ⟨hs,hm⟩ := Finset.mem_inter.mp hf
    obtain ⟨⟨j,k⟩,_,he⟩ := Finset.mem_image.mp hm
    have hij : i=j := by
      by_contra hn
      have hv : D.centralBoundary.vertex i.val ≠ D.centralBoundary.vertex j.val := by
        intro hv
        exact hn (Subtype.ext (D.centralBoundary.vertex.injective hv))
      rw [← he] at hs
      exact (twoFanFace_not_mem_other_star D) hB j k
        (DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.mem_interiorSites.mpr (D.centralVertex_inner i.val)) hv hs
    subst j
    fin_cases k <;> simp_all
  · intro hf
    rcases (show f=D.twoFanFace i 0 ∨ f=D.twoFanFace i 1 by simpa using hf) with rfl | rfl
    · exact Finset.mem_inter.mpr ⟨(twoFanFace_mem_star D) hB i 0,
        Finset.mem_image.mpr ⟨(i,0),Finset.mem_univ _,rfl⟩⟩
    · exact Finset.mem_inter.mpr ⟨(twoFanFace_mem_star D) hB i 1,
        Finset.mem_image.mpr ⟨(i,1),Finset.mem_univ _,rfl⟩⟩

end
end DiskCovering.N23.Lower.Geometry.Classification.StrictVoronoiCover
