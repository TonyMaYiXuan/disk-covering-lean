module

public import DiskCovering.N23.Lower.Classification.B13DoubleCore
public import DiskCovering.N23.Lower.Classification.B13CyclicFans
public import DiskCovering.N23.Lower.Classification.OriginEarBudget

@[expose] public section

/-! Actual double-core colours force the unique-five fan word.  The
small binary-word lemma consumes only four/four face counts and the two
actual common deep neighbors.  The resulting cyclic fan record retains
the original physical OOI face and is consumed by its analytic theorem. -/
namespace DiskCovering.N23.Lower.Classification.StrictVoronoiCover

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.N23.Lower.Classification.B13CyclicWords DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open scoped BigOperators Classical
noncomputable section
variable (D : StrictVoronoiCover)

theorem b13_rim_eight (hB : D.B=13) : D.centralBoundary.size=8 :=
  D.centralBoundary_size.trans (D.b13_eight_two_counts hB).2.2.1

def rimEight (hB : D.B=13) : Fin 8 ≃ Fin D.centralBoundary.size :=
  finCongr (D.b13_rim_eight hB).symm

theorem rimEight_next (hB : D.B=13) (i : Fin 8) :
    D.rimEight hB (finRotate 8 i)=finRotate D.centralBoundary.size (D.rimEight hB i) := by
  apply Fin.ext
  change (finRotate 8 i).val=(finRotate D.centralBoundary.size (D.rimEight hB i)).val
  rw [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val,DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val,
    show ((D.rimEight hB i).val) = i.val from rfl,D.b13_rim_eight hB]

theorem rimEight_previous (hB : D.B=13) (i : Fin 8) :
    D.rimEight hB ((finRotate 8).symm i)=
      (finRotate D.centralBoundary.size).symm (D.rimEight hB i) := by
  apply (finRotate D.centralBoundary.size).injective
  rw [← D.rimEight_next,Equiv.apply_symm_apply,Equiv.apply_symm_apply]

theorem rimEight_filter_image (hB : D.B=13)
    (P : Fin D.centralBoundary.size → Prop) [DecidablePred P] :
    (Finset.univ.filter (fun i => P (D.rimEight hB i))).image (D.rimEight hB)=
      Finset.univ.filter P := by
  ext j
  constructor
  · intro hj
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hi).2⟩
  · intro hj
    refine Finset.mem_image.mpr ⟨(D.rimEight hB).symm j,?_,Equiv.apply_symm_apply _ _⟩
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ _,by simpa using (Finset.mem_filter.mp hj).2⟩

def doubleWord (hB : D.B=13) (x : Fin D.m) : Fin 8 → Bool :=
  fun i => D.rimColour x (D.rimEight hB i)

theorem doubleWord_junction (hB : D.B=13) (x : Fin D.m) (i : Fin 8) :
    junction (D.doubleWord hB x) i ↔ D.rimJunction x (D.rimEight hB i) := by
  unfold junction doubleWord rimJunction
  rw [D.rimEight_previous]

theorem doubleWord_trueCount (hB : D.B=13) {x y : Fin D.m}
    (hx : x∈D.centralDeep) (hy : y∈D.centralDeep)
    (hxy : VoronoiAdjacent D.center x y) : trueCount (D.doubleWord hB x)=4 := by
  have h := D.b13_deep_rim_faces_four hB hx hy hxy
  unfold deepRimFaces at h
  rw [← D.rimEight_filter_image hB (fun i => x∈(D.centralBoundary.insideFace i).val),
    Finset.card_image_of_injective _ (D.rimEight hB).injective] at h
  simpa [trueCount,doubleWord,rimColour] using h

theorem doubleWord_junction_image (hB : D.B=13) {x y : Fin D.m}
    (hx : x∈D.centralDeep) (hy : y∈D.centralDeep)
    (hxy : VoronoiAdjacent D.center x y) :
    (Finset.univ.filter (junction (D.doubleWord hB x))).image
      (fun i => D.centralBoundary.vertex (D.rimEight hB i))⊆D.commonNeighbors x y := by
  intro s hs
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hs
  exact D.b13_junction_common hB hx hy hxy
    ((D.doubleWord_junction hB x i).mp (Finset.mem_filter.mp hi).2)

theorem doubleWord_junctionCount (hB : D.B=13) {x y : Fin D.m}
    (hx : x∈D.centralDeep) (hy : y∈D.centralDeep)
    (hxy : VoronoiAdjacent D.center x y) : junctionCount (D.doubleWord hB x)≤2 := by
  have h := Finset.card_le_card (D.doubleWord_junction_image hB hx hy hxy)
  have hinj : Function.Injective (fun i => D.centralBoundary.vertex (D.rimEight hB i)) :=
    D.centralBoundary.vertex.injective.comp (D.rimEight hB).injective
  rw [Finset.card_image_of_injective _ hinj,
    D.commonNeighbors_card_two (D.centralDeep_inner hx) hxy] at h
  exact h

theorem b13_five_shallow (hB : D.B=13) {x y t : Fin D.m}
    (hx : x∈D.centralDeep) (hy : y∈D.centralDeep)
    (hxy : VoronoiAdjacent D.center x y) (ht : t∈D.interiorSites) (ht5 : D.degree t=5) :
    t∈D.centralShell := by
  have htQ := (D.no_outside_iff (D.b13_no_outside hB) t).mpr
    (DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.mem_interiorSites.mp ht)
  refine Finset.mem_inter.mpr ⟨htQ,?_⟩
  by_contra hn
  have hd : t∈D.centralDeep := Finset.mem_sdiff.mpr ⟨htQ,hn⟩
  rw [D.b13_deep_pair hB hx hy hxy.1] at hd
  obtain ⟨hdx,hdy⟩ := D.b13_adjacent_deep_degree_six hB hx hy hxy
  rcases (show t=x ∨ t=y by simpa using hd) with he | he <;> subst t <;> omega

private theorem junction_count_exact (w : Fin 8→Bool) (t : Fin 8)
    (hc : trueCount w=4) (hj : junctionCount w≤2) (ht : ¬ junction w t) :
    junctionCount w=2 := by
  obtain ⟨s,r,p,_,hjpos⟩ := force_two_positions w t hc hj ht
  let e := Equiv.ofBijective (map8 s r) (map8_bijective s r)
  have he : ({(0 : Fin 8),4} : Finset (Fin 8)).image e=
      Finset.univ.filter (junction w) := by
    ext i
    constructor
    · intro hi
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_univ _,(hjpos j).mpr (by simpa using hj)⟩
    · intro hi
      refine Finset.mem_image.mpr ⟨e.symm i,?_,Equiv.apply_symm_apply _ _⟩
      have hji := (Finset.mem_filter.mp hi).2
      have hh : junction w (map8 s r (e.symm i)) := by
        change junction w (e (e.symm i))
        simpa using hji
      simpa using (hjpos (e.symm i)).mp hh
  unfold junctionCount
  rw [← he,Finset.card_image_of_injective _ e.injective]
  decide

theorem b13_adjacent_deep_excludes (hB : D.B=13) {x y : Fin D.m}
    (hx : x∈D.centralDeep) (hy : y∈D.centralDeep)
    (hxy : VoronoiAdjacent D.center x y) : False := by
  obtain ⟨t,ht,ht5,hother⟩ := D.b13_unique_degree_sequence hB
  have htS := D.b13_five_shallow hB hx hy hxy ht ht5
  have htImage : t∈Finset.univ.image D.centralBoundary.vertex := by
    rw [D.centralBoundary.vertex_image]
    exact htS
  obtain ⟨it,_,hit⟩ := Finset.mem_image.mp htImage
  let t8 := (D.rimEight hB).symm it
  let w := D.doubleWord hB x
  have htpoint : D.centralBoundary.vertex (D.rimEight hB t8)=t := by
    rw [Equiv.apply_symm_apply]
    exact hit
  have hinj : Function.Injective (fun i => D.centralBoundary.vertex (D.rimEight hB i)) :=
    D.centralBoundary.vertex.injective.comp (D.rimEight hB).injective
  have htrue : trueCount w=4 := D.doubleWord_trueCount hB hx hy hxy
  have hjunction : junctionCount w≤2 := D.doubleWord_junctionCount hB hx hy hxy
  have htcommon : t∉D.commonNeighbors x y := by
    intro htc
    have hd := D.b13_shallow_degree_formula hB hx hy hxy (D.rimEight hB t8)
    have hf := D.b13_fan_positive hB (D.rimEight hB t8)
    rw [htpoint,ht5,ite_eq_left htc] at hd
    omega
  have htjunction : ¬ junction w t8 := by
    intro hj
    have hh := D.b13_junction_common hB hx hy hxy
      ((D.doubleWord_junction hB x t8).mp hj)
    rw [htpoint] at hh
    exact htcommon hh
  have hj2 : junctionCount w=2 := junction_count_exact w t8 htrue hjunction htjunction
  have hcommonImage : (Finset.univ.filter (junction w)).image
      (fun i => D.centralBoundary.vertex (D.rimEight hB i))=D.commonNeighbors x y := by
    apply Finset.eq_of_subset_of_card_le (D.doubleWord_junction_image hB hx hy hxy)
    rw [Finset.card_image_of_injective _ hinj,
      D.commonNeighbors_card_two (D.centralDeep_inner hx) hxy]
    exact hj2.ge
  have hcommon (i : Fin 8) :
      D.centralBoundary.vertex (D.rimEight hB i)∈D.commonNeighbors x y ↔ junction w i := by
    rw [← hcommonImage]
    constructor
    · intro hi
      obtain ⟨j,hj,he⟩ := Finset.mem_image.mp hi
      have hji := hinj he
      subst j
      exact (Finset.mem_filter.mp hj).2
    · intro hi
      exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩,rfl⟩
  let f := fun i => D.fanLength (D.rimEight hB i)
  have hfan (i : Fin 8) : f i=if junction w i ∨ i=t8 then 1 else 2 := by
    have hd := D.b13_shallow_degree_formula hB hx hy hxy (D.rimEight hB i)
    have hpos := D.b13_fan_positive hB (D.rimEight hB i)
    by_cases he : i=t8
    · subst i
      rw [htpoint,ht5,ite_eq_right htcommon] at hd
      simp only [or_true,ite_true]
      dsimp [f]
      omega
    · have hsne : D.centralBoundary.vertex (D.rimEight hB i)≠t := by
        intro h
        exact he (hinj (h.trans htpoint.symm))
      have hd6 := hother _ (DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.mem_interiorSites.mpr (D.centralVertex_inner _)) hsne
      rw [hd6] at hd
      by_cases hj : junction w i
      · rw [ite_eq_left ((hcommon i).mpr hj)] at hd
        simp only [hj,true_or,ite_true]
        dsimp [f]
        omega
      · rw [ite_eq_right (fun hm => hj ((hcommon i).mp hm))] at hd
        simp only [hj,he,or_false,ite_false]
        dsimp [f]
        omega
  obtain ⟨s,r,p,htmap,hfanmap⟩ := force_fan_word w t8 f htrue hjunction htjunction hfan
  let e := Equiv.ofBijective (map8 s r) (map8_bijective s r)
  let P : D.CyclicFans hB := {
    position := p
    rim := e.trans (D.rimEight hB)
    reversed := r
    next := by
      intro i
      have he : (e.trans (D.rimEight hB)) i = D.rimEight hB (map8 s r i) := rfl
      have he' : (e.trans (D.rimEight hB)) (finRotate 8 i) =
          D.rimEight hB (map8 s r (finRotate 8 i)) := rfl
      rw [he', he, map8_next]
      cases r <;> simp only [Bool.false_eq_true, ite_false, ite_true,
        D.rimEight_next, D.rimEight_previous]
    fan_eq := by
      intro i
      exact hfanmap i }
  have hsite : P.uniqueSite=t := by
    change D.centralBoundary.vertex (D.rimEight hB (map8 s r (uniqueIndex p)))=t
    rw [htmap]
    exact htpoint
  apply P.excludes
  rw [hsite]
  exact ht5

/-- B13 is excluded from the original strict competitor, with no origin,
deep-adjacency, degree, angle, area, graph or cyclic-word premise. -/
theorem b13_impossible (hB : D.B=13) : False := by
  have hs := (D.b13_eight_two_counts hB).2.2.1
  obtain ⟨x,hx,y,hy,hxy⟩ := OriginEarStar.b13_eight_deep_edge_exists D hB hs
  exact D.b13_adjacent_deep_excludes hB hx hy hxy

end
end DiskCovering.N23.Lower.Classification.StrictVoronoiCover
