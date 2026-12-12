module

public import DiskCovering.Exact.Certificate.FinsetCheck
meta import DiskCovering.Exact.Certificate.FinsetCheck
public import DiskCovering.N27.Lower.Classification.Bundle01
meta import DiskCovering.N27.Lower.Classification.Bundle01
public import DiskCovering.N27.Lower.Classification.ShellChordFilling
meta import DiskCovering.N27.Lower.Classification.ShellChordFilling

@[expose] public section


/-!
The genuine one-deep link in the ORIGINAL shell order.

The only geometric input is the proved actual chord no-split theorem. A
genuine incident face gives a shell chord; no-split says its two endpoints
are consecutive among the genuine root neighbors. The actual interior
link has degree two, and so does the induced cyclic order. Inclusion of
these two finite neighbor sets is therefore equality. No compatible
ordering is supplied as a hypothesis.

The two small finite gates concern only subsets of Fin 9 and Fin 10.
-/
namespace DiskCovering.N27.Lower.Classification.OneDeepShellOrder

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree DiskCovering.N27.Lower.Classification.ShellArcData

def EmptyArc {n : ℕ} (S : Finset (Fin n)) (a b : Fin n) : Prop :=
  ∀ v ∈ S, ¬ between a (position a b) v

instance {n : ℕ} (S : Finset (Fin n)) (a b : Fin n) :
    Decidable (EmptyArc S a b) := by
  unfold EmptyArc
  infer_instance

/-- The unoriented edge of the cyclic order induced by the ORIGINAL shell
indices. Empty arcs include their two endpoints only through this separate
membership condition; `between` itself is strictly internal. -/
def Consecutive {n : ℕ} (S : Finset (Fin n)) (a b : Fin n) : Prop :=
  a ∈ S ∧ b ∈ S ∧ a ≠ b ∧ (EmptyArc S a b ∨ EmptyArc S b a)

instance {n : ℕ} (S : Finset (Fin n)) (a b : Fin n) :
    Decidable (Consecutive S a b) := by
  unfold Consecutive
  infer_instance

def cyclicNeighbors {n : ℕ} (S : Finset (Fin n)) (a : Fin n) : Finset (Fin n) :=
  S.filter (fun b => a ≠ b ∧ (EmptyArc S a b ∨ EmptyArc S b a))

theorem mem_cyclicNeighbors {n : ℕ} (S : Finset (Fin n)) (a b : Fin n)
    (ha : a ∈ S) : b ∈ cyclicNeighbors S a ↔ Consecutive S a b := by
  simp only [cyclicNeighbors, Finset.mem_filter, Consecutive, ha, true_and]

/-- This finite statement contains no graph, coordinates, or actual face. -/
def cyclicDegreeCheck (n : ℕ) : Bool :=
  (Finset.univ : Finset (Fin n)).powerset.checkAll fun S =>
    if 3 ≤ S.card then
      S.checkAll fun a => decide ((cyclicNeighbors S a).card = 2)
    else true

set_option maxHeartbeats 16000000 in
theorem cyclic_degree_nine : cyclicDegreeCheck 9 = true := by native_decide

set_option maxHeartbeats 16000000 in
theorem cyclic_degree_ten : cyclicDegreeCheck 10 = true := by native_decide

theorem cyclic_degree_two {n : ℕ} (hn : n = 9 ∨ n = 10)
    (S : Finset (Fin n)) (hS : 3 ≤ S.card) (a : Fin n) (ha : a ∈ S) :
    (cyclicNeighbors S a).card = 2 := by
  have hcheck : cyclicDegreeCheck n = true := by
    rcases hn with rfl | rfl
    · exact cyclic_degree_nine
    · exact cyclic_degree_ten
  have hm : S ∈ (Finset.univ : Finset (Fin n)).powerset :=
    Finset.mem_powerset.mpr (Finset.subset_univ S)
  have hSCheck := (Finset.checkAll_eq_true _ _).mp hcheck S hm
  rw [ite_eq_left hS] at hSCheck
  exact of_decide_eq_true ((Finset.checkAll_eq_true _ _).mp hSCheck a ha)

open scoped Classical
noncomputable section

variable {R : ℝ} (C : ActualCompetitor R) (D : Data C.centers C.block)

abbrev Neighbors := C.oneDeep_neighborIndices D
abbrev ShellNeighbor := ↥(Neighbors C D)

theorem root_ne_shell (a : Fin D.size) : C.originLabel ≠ D.vertex a := by
  intro he
  have hs := (Finset.mem_inter.mp (D.vertex_mem a)).2
  rw [← he] at hs
  exact (Finset.mem_sdiff.mp C.originLabel_deep).2 hs

def physicalNeighbor (a : ShellNeighbor C D) : Neighbor C.centers C.originLabel :=
  ⟨D.vertex a.val, (Finset.mem_filter.mp a.property).2⟩

theorem physicalNeighbor_injective : Function.Injective (physicalNeighbor C D) := by
  intro a b he
  apply Subtype.ext
  apply D.vertex.injective
  exact congrArg Subtype.val he

theorem physicalNeighbor_surjective (hd : C.blockDeep.card = 1) :
    Function.Surjective (physicalNeighbor C D) := by
  intro x
  have hx : x.val ∈ (C.oneDeep_neighborIndices D).image D.vertex := by
    rw [C.oneDeep_neighborIndices_image D hd]
    exact mem_neighbors.mpr x.property
  obtain ⟨a, ha, he⟩ := Finset.mem_image.mp hx
  exact ⟨⟨a, ha⟩, Subtype.ext he⟩

def actualNeighbors (a : ShellNeighbor C D) : Finset (ShellNeighbor C D) :=
  Finset.univ.filter (fun b =>
    (activeLink C.centers C.originLabel).Adj (physicalNeighbor C D a) (physicalNeighbor C D b))

theorem actualNeighbors_image (hd : C.blockDeep.card = 1) (a : ShellNeighbor C D) :
    (actualNeighbors C D a).image (physicalNeighbor C D) =
      (activeLink C.centers C.originLabel).neighborFinset (physicalNeighbor C D a) := by
  ext y
  constructor
  · intro hy
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
    exact ((activeLink C.centers C.originLabel).mem_neighborFinset _ _).mpr (Finset.mem_filter.mp hb).2
  · intro hy
    obtain ⟨b, rfl⟩ := physicalNeighbor_surjective C D hd y
    exact Finset.mem_image.mpr ⟨b,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((activeLink C.centers C.originLabel).mem_neighborFinset _ _).mp hy⟩, rfl⟩

theorem actualNeighbors_card (hd : C.blockDeep.card = 1) (a : ShellNeighbor C D) :
    (actualNeighbors C D a).card = 2 := by
  have hc := congrArg Finset.card (actualNeighbors_image C D hd a)
  rw [Finset.card_image_of_injective _ (physicalNeighbor_injective C D),
    SimpleGraph.card_neighborFinset_eq_degree] at hc
  exact hc.trans (activeLink_degree_two C.prepared.normalizedCover
    (mem_interiorSites.mp (Finset.mem_sdiff.mp C.originLabel_deep).1)
    (physicalNeighbor C D a))

/-- A genuine root-link edge cannot skip genuine root neighbors on both
open shell arcs. This is where the physical F₂ chord filling is consumed. -/
theorem actual_link_consecutive (hdeep : deepSites C.centers ⊆ C.block)
    (a b : ShellNeighbor C D)
    (hab : (activeLink C.centers C.originLabel).Adj
      (physicalNeighbor C D a) (physicalNeighbor C D b)) :
    Consecutive (Neighbors C D) a.val b.val := by
  obtain ⟨hne, f, hroot, ha, hb⟩ :=
    (activeLink_adj_iff (physicalNeighbor C D a) (physicalNeighbor C D b)).mp hab
  have hab' : a.val ≠ b.val := by
    intro he
    apply hne
    exact congrArg (physicalNeighbor C D) (Subtype.ext he)
  have hedge : VoronoiAdjacent C.centers (D.vertex a.val) (D.vertex b.val) :=
    DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFourStar.face_edge C.prepared.normalizedCover f
      (fun he => hab' (D.vertex.injective he)) ha hb
  refine ⟨a.property, b.property, hab', ?_⟩
  by_cases hforward : EmptyArc (Neighbors C D) a.val b.val
  · exact Or.inl hforward
  · right
    obtain ⟨v, hv, hav⟩ : ∃ v ∈ Neighbors C D,
        between a.val (position a.val b.val) v := by
      simpa only [EmptyArc, not_forall, not_not, exists_prop] using hforward
    intro w hw hbw
    exact DiskCovering.N27.Lower.Classification.ShellChordFilling.no_deep_neighbors_on_opposite_arcs C D hdeep
      a.val b.val v w hedge C.originLabel_mem_blockDeep hav hbw
      (Finset.mem_filter.mp hv).2 (Finset.mem_filter.mp hw).2

theorem actualNeighbors_eq_cyclic (hd : C.blockDeep.card = 1)
    (hdeep : deepSites C.centers ⊆ C.block) (hn : D.size = 9 ∨ D.size = 10)
    (a : ShellNeighbor C D) :
    (actualNeighbors C D a).image Subtype.val = cyclicNeighbors (Neighbors C D) a.val := by
  have hsub : (actualNeighbors C D a).image Subtype.val ⊆
      cyclicNeighbors (Neighbors C D) a.val := by
    intro b hb
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hb
    exact (mem_cyclicNeighbors _ _ _ a.property).mpr
      (actual_link_consecutive C D hdeep a c (Finset.mem_filter.mp hc).2)
  apply Finset.eq_of_subset_of_card_le hsub
  have hleft := cyclic_degree_two hn (Neighbors C D)
    (by have hcard := C.oneDeep_neighborIndices_card D hd; dsimp [Neighbors]; omega) a.val a.property
  have hright : ((actualNeighbors C D a).image Subtype.val).card = 2 := by
    rw [Finset.card_image_of_injective _ Subtype.val_injective, actualNeighbors_card C D hd a]
  omega

/-- Exact order agreement for all original root-link edges, not merely a
necessary noncrossing condition. Both sides refer to the same shell labels. -/
theorem actual_link_iff_consecutive (hd : C.blockDeep.card = 1)
    (hdeep : deepSites C.centers ⊆ C.block) (hn : D.size = 9 ∨ D.size = 10)
    (a b : ShellNeighbor C D) :
    (activeLink C.centers C.originLabel).Adj
      (physicalNeighbor C D a) (physicalNeighbor C D b) ↔
      Consecutive (Neighbors C D) a.val b.val := by
  constructor
  · exact actual_link_consecutive C D hdeep a b
  · intro hc
    have hm := (mem_cyclicNeighbors _ _ _ a.property).mpr hc
    rw [← actualNeighbors_eq_cyclic C D hd hdeep hn a] at hm
    obtain ⟨b', hb', he⟩ := Finset.mem_image.mp hm
    have hbb : b' = b := Subtype.ext he
    subst b'
    exact (Finset.mem_filter.mp hb').2

/-- Every induced-shell consecutive pair has its ORIGINAL incident face;
conversely every such original incident face gives exactly that pair. -/
theorem actual_face_iff_consecutive (hd : C.blockDeep.card = 1)
    (hdeep : deepSites C.centers ⊆ C.block) (hn : D.size = 9 ∨ D.size = 10)
    (a b : Fin D.size) (hab : a ≠ b) :
    (∃ f : C.Face, f.val = {C.originLabel, D.vertex a, D.vertex b}) ↔
      Consecutive (Neighbors C D) a b := by
  constructor
  · rintro ⟨f, hf⟩
    have hr : C.originLabel ∈ f.val := by rw [hf]; simp
    have ha : D.vertex a ∈ f.val := by rw [hf]; simp
    have hb : D.vertex b ∈ f.val := by rw [hf]; simp
    have hna : a ∈ Neighbors C D := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFourStar.face_edge C.prepared.normalizedCover f (root_ne_shell C D a) hr ha⟩
    have hnb : b ∈ Neighbors C D := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFourStar.face_edge C.prepared.normalizedCover f (root_ne_shell C D b) hr hb⟩
    let a' : ShellNeighbor C D := ⟨a, hna⟩
    let b' : ShellNeighbor C D := ⟨b, hnb⟩
    apply actual_link_consecutive C D hdeep a' b'
    apply (activeLink_adj_iff _ _).mpr
    refine ⟨?_, f, hr, ha, hb⟩
    intro he
    exact hab (D.vertex.injective (congrArg Subtype.val he))
  · intro hc
    let a' : ShellNeighbor C D := ⟨a, hc.1⟩
    let b' : ShellNeighbor C D := ⟨b, hc.2.1⟩
    have he := (actual_link_iff_consecutive C D hd hdeep hn a' b').mpr hc
    obtain ⟨_, f, hr, ha, hb⟩ := (activeLink_adj_iff _ _).mp he
    exact ⟨f, f.eq_three_members (root_ne_shell C D a) (root_ne_shell C D b)
      (fun h => hab (D.vertex.injective h)) hr ha hb⟩

/-- This surjective face statement rules out an unrecorded part of the
actual star. In particular the original last-to-first link face is kept. -/
theorem every_incident_face_has_consecutive_pair (hd : C.blockDeep.card = 1)
    (hdeep : deepSites C.centers ⊆ C.block) (hn : D.size = 9 ∨ D.size = 10)
    (f : C.Face) (hr : C.originLabel ∈ f.val) :
    ∃ a b : Fin D.size, Consecutive (Neighbors C D) a b ∧
      f.val = {C.originLabel, D.vertex a, D.vertex b} := by
  obtain ⟨v, hv, hvr, _⟩ := face_exists_third_label f C.originLabel C.originLabel
  obtain ⟨w, hw, hwr, hwv⟩ := face_exists_third_label f C.originLabel v
  have hrv := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFourStar.face_edge C.prepared.normalizedCover f hvr.symm hr hv
  have hrw := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFourStar.face_edge C.prepared.normalizedCover f hwr.symm hr hw
  obtain ⟨a, ha⟩ := physicalNeighbor_surjective C D hd ⟨v, hrv⟩
  obtain ⟨b, hb⟩ := physicalNeighbor_surjective C D hd ⟨w, hrw⟩
  have hva : D.vertex a.val = v := congrArg Subtype.val ha
  have hwb : D.vertex b.val = w := congrArg Subtype.val hb
  have hab : a.val ≠ b.val := by
    intro he
    exact hwv (hwb.symm.trans ((congrArg D.vertex he).symm.trans hva))
  have hf : f.val = {C.originLabel, D.vertex a.val, D.vertex b.val} := by
    rw [hva, hwb]
    exact f.eq_three_members hvr.symm hwr.symm hwv.symm hr hv hw
  exact ⟨a.val, b.val,
    (actual_face_iff_consecutive C D hd hdeep hn a.val b.val hab).mp ⟨f, hf⟩, hf⟩




end
end DiskCovering.N27.Lower.Classification.OneDeepShellOrder
