module

public import DiskCovering.N26.Lower.Classification.SeventeenCore
public import DiskCovering.N26.Lower.Residual.StarSeventeen
public import DiskCovering.N26.Lower.Residual.StarEarBudget

@[expose] public section

namespace DiskCovering.N26.Lower.Classification
open DiskCovering.N26.Lower.Exact (workingUpper)
open Geometry.Radial (RadialStrictVoronoiCover)
open Geometry.Basic (length)
open Geometry.UnitDiskVoronoi (VoronoiCell)

open Geometry.UnitDiskVoronoi Geometry.CentralPatch.CentralBarrier Geometry.Rod.TwoLayerBoundaryCount Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open scoped Classical
noncomputable section

/-- The original eight labelled shell sites and their physical deep-star
adjacencies, after applying the global area bounds in the same diagram. -/
theorem seventeen_remaining_mask {R : ℝ} (D : RadialStrictVoronoiCover 26 R) (cap : R≤workingUpper)
    (C : (Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.ActualAngularCycle (atCap D cap))) (hm : D.m=26) (hb : D.B=17) :
    ∃ z : Fin D.m, deepSites D.center={z} ∧ VoronoiCell D.center z (0,0) ∧
      Finset.univ.image C.cycle.vertex=shellSites D.center ∧
      ∃ mask : Finset (Fin C.cycle.length), mask.image C.cycle.vertex=neighbors D.center z ∧
        5≤mask.card ∧ mask.card≤7 ∧
        ∀ i,i∈mask ↔ VoronoiAdjacent D.center z (C.cycle.vertex i) := by
  obtain ⟨z,hz,h0,hs⟩ := seventeen_deep C hm hb
  have hlen := ((shell_cases C hm).2.2.2 hb).1
  obtain ⟨m,eq,h4,h8,hmasks⟩ := seventeen_deep_mask D cap C z hlen hz hs
  have count : m.card=(neighbors D.center z).card := by
    rw [←eq,Finset.card_image_of_injective _ C.cycle.vertex_injective]
  have inside : z∈deepSites D.center := by rw [hz]; simp
  have cut := Residual.Star.seventeen_degree_four_eight D cap hm hb inside
  have nofour : m.card≠4 := fun h => cut (Or.inl (count.symm.trans h))
  have noeight : m.card≠8 := fun h => cut (Or.inr (count.symm.trans h))
  exact ⟨z,hz,h0,hs,m,eq,by omega,by omega,hmasks⟩

/-- Both possible support multiplicities obey the same radial price. On the
actual eight-site ring only the six- and seven-neighbor masks can remain. -/
theorem seventeen_six_seven_mask {R : ℝ} (D : RadialStrictVoronoiCover 26 R) (cap : R≤workingUpper)
    (C : (Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.ActualAngularCycle (atCap D cap))) (hm : D.m=26) (hb : D.B=17) :
    ∃ z : Fin D.m, deepSites D.center={z} ∧ VoronoiCell D.center z (0,0) ∧
      Finset.univ.image C.cycle.vertex=shellSites D.center ∧
      ∃ mask : Finset (Fin C.cycle.length), mask.image C.cycle.vertex=neighbors D.center z ∧
        (mask.card=6 ∨ mask.card=7) ∧ ∀ i,i∈mask ↔ VoronoiAdjacent D.center z (C.cycle.vertex i) := by
  obtain ⟨z,hz,h0,hs,m,eq,h5,h7,near⟩ := seventeen_remaining_mask D cap C hm hb
  have nofive : m.card≠5 := by
    intro five
    have H : (neighbors D.center z).card=5 := by
      rw [←eq,Finset.card_image_of_injective _ C.cycle.vertex_injective,five]
    exact Residual.Star.five_impossible C hm hb hz hs H
  exact ⟨z,hz,h0,hs,m,eq,by omega,near⟩


/-- A six-neighbor deep center forces exactly seven distinct original support
owners. The eight-owner alternative contradicts the four physical concentric
circle budgets, the outer boundary and the translated deep-neighbor budget. -/
theorem seventeen_six_forces_repeat {R : ℝ} (D : RadialStrictVoronoiCover 26 R)
    (cap : R≤workingUpper) (C : (Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.ActualAngularCycle (atCap D cap))) (hm : D.m=26)
    (hb : D.B=17) {z : Fin D.m} (hz : deepSites D.center={z})
    (shell : Finset.univ.image C.cycle.vertex=shellSites D.center)
    (six : (neighbors D.center z).card=6) :
    (Residual.Star.used (Residual.Star.ownerLabel C)).card=7 := by
  obtain ⟨_,support⟩ := (shell_cases C hm).2.2.2 hb
  rcases support with seven|eight
  · exact seven.1
  · exact False.elim (Residual.Star.Six.six_distinct_impossible C hm hb hz shell six eight.1)


/-- The six-neighbor case is also excluded for a genuinely repeated owner,
by coalescing all of its guarded neighbors on the translated deep circle. -/
theorem seventeen_seven_mask {R : ℝ} (D : RadialStrictVoronoiCover 26 R) (cap : R≤workingUpper)
    (C : (Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.ActualAngularCycle (atCap D cap))) (hm : D.m=26) (hb : D.B=17) :
    ∃ z : Fin D.m,deepSites D.center={z} ∧ VoronoiCell D.center z (0,0) ∧
      Finset.univ.image C.cycle.vertex=shellSites D.center ∧
      ∃ mask : Finset (Fin C.cycle.length),mask.image C.cycle.vertex=neighbors D.center z ∧
        mask.card=7 ∧ ∀ i,i∈mask ↔ VoronoiAdjacent D.center z (C.cycle.vertex i) := by
  obtain ⟨z,hz,h0,hs,m,eq,deg,near⟩ := seventeen_six_seven_mask D cap C hm hb
  rcases deg with six|seven
  · have h : (neighbors D.center z).card=6 := by
      rw [←eq,Finset.card_image_of_injective _ C.cycle.vertex_injective,six]
    have k := seventeen_six_forces_repeat D cap C hm hb hz hs h
    exact False.elim (Residual.Star.GroupCircle.six_repeated_impossible C hm hb hz hs h k)
  · exact ⟨z,hz,h0,hs,m,eq,seven,near⟩


/-- On the original positive boundary of the root block the sole missing
deep spoke has an actual ear. Its two incident rim edges share that very
face, and its base forms the seventh original deep triangle. -/
theorem seventeen_actual_ear {R : ℝ} (D : RadialStrictVoronoiCover 26 R) (cap : R≤workingUpper)
    (C : (Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.ActualAngularCycle (atCap D cap))) (A : ActualCentral.Frame D.center D.rho D.boundary)
    (hm : D.m=26) (hb : D.B=17) : ∃ i,Residual.Star.SevenEar.Ear A i := by
  obtain ⟨z,hz,_,shell,m,eq,seven,_⟩ := seventeen_seven_mask D cap C hm hb
  have root : A.root.val∈deepSites D.center := Finset.mem_sdiff.mpr ⟨A.root.property,A.rootDeep⟩
  rw [hz,Finset.mem_singleton] at root
  obtain ⟨_,eight,total⟩ := seventeen_frame_size D cap A C hm hb
  apply Residual.Star.SevenEar.complete A eight total (ActualCentral.full_at_seventeen D A hb hm)
  · rw [root,←eq,←shell]
    exact Finset.image_subset_image (Finset.subset_univ m)
  · rw [root,←eq,Finset.card_image_of_injective _ C.cycle.vertex_injective,seven]

/-- In the seven-owner case the repeated label occurs on the two sides
of a genuine deep neighbor at one base vertex of the sole shell ear. -/
theorem seventeen_repeated_ear {R : ℝ} (D : RadialStrictVoronoiCover 26 R) (cap : R≤workingUpper)
    (C : (Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.ActualAngularCycle (atCap D cap))) (A : ActualCentral.Frame D.center D.rho D.boundary)
    (hm : D.m=26) (hb : D.B=17) {z : Fin D.m} (hz : deepSites D.center={z})
    (shell : Finset.univ.image C.cycle.vertex=shellSites D.center)
    (h7 : (neighbors D.center z).card=7) (seven : (Residual.Star.used (Residual.Star.ownerLabel C)).card=7) :
    ∃ (o : Fin D.B) (i : Fin C.cycle.length),
      Residual.Star.multiplicity (Residual.Star.ownerLabel C) o=2 ∧
      Residual.Star.ownerLabel C ((finRotate _).symm i)=o ∧ Residual.Star.ownerLabel C i=o ∧
      Residual.Star.nearFlag C z i=true ∧ (Residual.Star.nearFlag C z ((finRotate _).symm i)=false ∨
        Residual.Star.nearFlag C z (finRotate _ i)=false) :=
  Residual.Star.GroupCircle.repeated_meets_ear C A hm hb hz shell h7 seven

/-- The physical two-terminal angular cap excludes the last genuine
seven-owner ear. All eight positive shell edges have distinct owners. -/
theorem seventeen_distinct_supports {R : ℝ} (D : RadialStrictVoronoiCover 26 R) (cap : R≤workingUpper)
    (C : (Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.ActualAngularCycle (atCap D cap))) (A : ActualCentral.Frame D.center D.rho D.boundary)
    (hm : D.m=26) (hb : D.B=17) {z : Fin D.m} (hz : deepSites D.center={z})
    (shell : Finset.univ.image C.cycle.vertex=shellSites D.center)
    (h7 : (neighbors D.center z).card=7) :
    (Residual.Star.used (Residual.Star.ownerLabel C)).card=8 := by
  obtain ⟨_,support⟩ := (shell_cases C hm).2.2.2 hb
  rcases support with seven|eight
  · exact False.elim (Residual.Star.Terminal.exclude C A hm hb hz shell h7 seven.1)
  · exact eight.1

/-- The winding label at the missing spoke has one actual circumcenter
common to its three shell sites. The positive winding pays only the two
exposed angles on this pair of consecutive edges. -/
theorem seventeen_winding_ear {R : ℝ} (D : RadialStrictVoronoiCover 26 R) (cap : R≤workingUpper)
    (C : (Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.ActualAngularCycle (atCap D cap))) (A : ActualCentral.Frame D.center D.rho D.boundary)
    (hm : D.m=26) (hb : D.B=17) {z : Fin D.m} (hz : deepSites D.center={z})
    (shell : Finset.univ.image C.cycle.vertex=shellSites D.center)
    (degree : (neighbors D.center z).card=7) : ∃ (i : Fin C.cycle.length)
    (T : Residual.Star.EarArc.Chart C i), Residual.Star.nearFlag C z i=false ∧
      2*Real.pi≤T.angle ((finRotate _).symm i)+T.angle (finRotate _ i)+
        ∑ j,if j=(finRotate _).symm i ∨ j=i then 0 else Residual.Star.RepeatArc.endpointTotal C j := by
  have eight := ((shell_cases C hm).2.2.2 hb).1
  obtain ⟨m,bind,_,_,_⟩ := seventeen_deep_mask D cap C z eight hz shell
  have c : m.card=7 := by rw [←bind,Finset.card_image_of_injective _ C.cycle.vertex_injective] at degree; exact degree
  have exc : (Finset.univ \ m).card=1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin]
    omega
  obtain ⟨i,hi⟩ := Finset.card_eq_one.mp exc
  have out : i∉m := by
    have v : i∈Finset.univ \ m := by rw [hi]; simp
    exact (Finset.mem_sdiff.mp v).2
  have absent : Residual.Star.nearFlag C z i=false := by
    simpa [Residual.Star.nearFlag,←bind,Finset.mem_image,C.cycle.vertex_injective.eq_iff] using out
  have h7 : (neighbors D.center z).card=7 := by rw [←bind,Finset.card_image_of_injective _ C.cycle.vertex_injective,c]
  obtain ⟨T⟩ := Residual.Star.EarArc.actual C A hm hb hz h7 i absent
  have ne {k : ℕ} (h : k=8) : ∀ j : Fin k,(finRotate _).symm j≠j := by subst k; decide +kernel
  exact ⟨i,T,absent,T.winding (ne eight i)⟩

/-- No normalized 26-site strict cover at the working cap has seventeen
boundary owners. The last eight-owner possibility uses the actual ear
face and both exposed radial footprints on its two consecutive edges. -/
theorem seventeen_impossible {R : ℝ} (D : RadialStrictVoronoiCover 26 R) (cap : R≤workingUpper)
    (hm : D.m=26) (hb : D.B=17) : False := by
  obtain ⟨C⟩ := original_cycle D cap
  obtain ⟨A⟩ := ActualCentral.frame_of_competitor D cap
  obtain ⟨z,hz,_,shell,m,bind,degree,_⟩ := seventeen_seven_mask D cap C hm hb
  have eight := ((shell_cases C hm).2.2.2 hb).1
  have h7 : (neighbors D.center z).card=7 := by rw [←bind,Finset.card_image_of_injective _ C.cycle.vertex_injective,degree]
  have all : neighbors D.center z⊆Finset.univ.image C.cycle.vertex := by
    rw [←bind]; exact Finset.image_subset_image (Finset.subset_univ m)
  have distinct := seventeen_distinct_supports D cap C A hm hb hz shell h7
  have exc : (Finset.univ \ m).card=1 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin]
    omega
  obtain ⟨i,hi⟩ := Finset.card_eq_one.mp exc
  have filter (j : Fin C.cycle.length) : j∈m ↔ j≠i := by
    have q := Finset.ext_iff.mp hi j
    simp only [Finset.mem_sdiff,Finset.mem_univ,true_and,Finset.mem_singleton] at q
    tauto
  have masks (j : Fin C.cycle.length) : Residual.Star.nearFlag C z j=decide (j≠i) := by
    have mem : C.cycle.vertex j∈neighbors D.center z ↔ j≠i := by
      rw [←bind]
      constructor
      · intro h
        obtain ⟨k,hk,eq⟩ := Finset.mem_image.mp h
        exact (filter j).mp (C.cycle.vertex_injective eq ▸ hk)
      · intro h
        exact Finset.mem_image.mpr ⟨j,(filter j).mpr h,rfl⟩
    exact Bool.decide_congr mem
  have miss : Residual.Star.nearFlag C z i=false := by simp [masks]
  obtain ⟨T⟩ := Residual.Star.EarArc.actual C A hm hb hz h7 i miss
  exact Residual.Star.EarArc.excludes C hz shell all eight hb distinct i T masks

end
end DiskCovering.N26.Lower.Classification
