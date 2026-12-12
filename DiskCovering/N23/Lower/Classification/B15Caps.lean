module

public import DiskCovering.N23.Lower.Classification.B15LongCaps
meta import DiskCovering.N23.Lower.Classification.B15ShortEars
meta import DiskCovering.N23.Lower.Classification.B15ArcBlocks
meta import DiskCovering.N23.Lower.Classification.B15LongCaps

@[expose] public section

/-! The complete original OOO face count is at most three. It equals the
number of short ears plus the number of three-step chords. All labels,
faces, neighbours, arc endpoints and budgets belong to the original
fifteen-owner diagram. The result does not identify a peeled polygon with
a cover by fewer disks.
-/
namespace DiskCovering.N23.Lower.Classification

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.N23.Lower.Classification.B15ShortEars
open scoped BigOperators Classical
noncomputable section

namespace B15Caps

theorem shape_classification_check : ∀ b : Fin 16, b.val=15 →
    ∀ x y z : Fin b.val, x≠y → x≠z → y≠z →
      DiskCovering.Geometry.Radial.BoundaryPathSpan.cyclicSpan x y≤3 → DiskCovering.Geometry.Radial.BoundaryPathSpan.cyclicSpan x z≤3 →
      DiskCovering.Geometry.Radial.BoundaryPathSpan.cyclicSpan y z≤3 →
      ∃ a, ({x,y,z} : Finset (Fin b.val))=window a ∨
        ∃ t : Fin 2, ({x,y,z} : Finset (Fin b.val))=DiskCovering.N23.Lower.Classification.B15LongCaps.shape a t 1 := by
  native_decide

theorem shape_unique_check : ∀ b : Fin 16, b.val=15 →
    (∀ a c : Fin b.val, window a=window c→a=c) ∧
    (∀ a c : Fin b.val, ∀ t u : Fin 2,
      DiskCovering.N23.Lower.Classification.B15LongCaps.shape a t 1=DiskCovering.N23.Lower.Classification.B15LongCaps.shape c u 1→a=c) ∧
    (∀ a c : Fin b.val, ∀ t : Fin 2, window a≠DiskCovering.N23.Lower.Classification.B15LongCaps.shape c t 1) := by
  native_decide

theorem three_step_nontrivial_check : ∀ b : Fin 16, b.val=15 →
    ∀ a : Fin b.val, a≠advance a 3 := by native_decide

theorem tip_three_step_check : ∀ b : Fin 16, b.val=15 →
    ∀ a i : Fin b.val,
      (a=advance i 1→advance a 3≠i ∧ advance a 3≠advance i 2) ∧
      (advance a 3=advance i 1→a≠i ∧ a≠advance i 2) := by native_decide

theorem disjoint_ear_check : ∀ b : Fin 16, b.val=15 →
    ∀ a i : Fin b.val,
      a≠advance i 1 → a≠advance i 3 → a≠advance i 5 →
      advance a 3≠advance i 1 → advance a 3≠advance i 3 →
      advance a 3≠advance i 5 →
      Disjoint (DiskCovering.N23.Lower.Classification.B15ArcBlocks.window a 4) (window i) ∨
      Disjoint (DiskCovering.N23.Lower.Classification.B15ArcBlocks.window a 4) (window (advance i 2)) ∨
      Disjoint (DiskCovering.N23.Lower.Classification.B15ArcBlocks.window a 4) (window (advance i 4)) := by native_decide

theorem short_window_eq {b : ℕ} (a : Fin b) : DiskCovering.N23.Lower.Classification.B15ArcBlocks.window a 3=window a := by
  ext j
  simp only [DiskCovering.N23.Lower.Classification.B15ArcBlocks.window,Finset.mem_image,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨i,rfl⟩
    fin_cases i <;> simp [window,advance,Function.iterate_succ_apply']
  · intro hj
    simp only [window,Finset.mem_insert,Finset.mem_singleton] at hj
    rcases hj with rfl|rfl|rfl
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩

end B15Caps

namespace StrictVoronoiCover
variable (D : StrictVoronoiCover)

theorem b15_outer_face_kind (hB : D.B=15) (f : D.Face) (hf : f∈D.outerFaces) :
    ∃ a, D.outerIndices f=window a ∨ ∃ t : Fin 2,
      D.outerIndices f=DiskCovering.N23.Lower.Classification.B15LongCaps.shape a t 1 := by
  have hout := (D.mem_outerFaces f).mp hf
  obtain ⟨a,ha⟩ := (D.owner_iff (f.labels 0)).mp (hout (f.labels_mem 0))
  obtain ⟨b,hb⟩ := (D.owner_iff (f.labels 1)).mp (hout (f.labels_mem 1))
  obtain ⟨c,hc⟩ := (D.owner_iff (f.labels 2)).mp (hout (f.labels_mem 2))
  have hab : a≠b := by
    intro he
    exact f.labels.injective.ne (by decide : (0 : Fin 3)≠1)
      (ha.symm.trans ((congrArg D.boundary.owner he).trans hb))
  have hac : a≠c := by
    intro he
    exact f.labels.injective.ne (by decide : (0 : Fin 3)≠2)
      (ha.symm.trans ((congrArg D.boundary.owner he).trans hc))
  have hbc : b≠c := by
    intro he
    exact f.labels.injective.ne (by decide : (1 : Fin 3)≠2)
      (hb.symm.trans ((congrArg D.boundary.owner he).trans hc))
  have hadj (i j : Fin 3) (hij : i≠j) : VoronoiAdjacent D.center (f.labels i) (f.labels j) :=
    f.edge_is_voronoi_adjacent D.normalizedCover.no_three_collinear i j hij
  have h₁ : DiskCovering.Geometry.Radial.BoundaryPathSpan.cyclicSpan a b≤3 := by
    simpa only [hB] using D.owner_one_edge_span (by rw [ha,hb];exact hadj 0 1 (by decide))
  have h₂ : DiskCovering.Geometry.Radial.BoundaryPathSpan.cyclicSpan a c≤3 := by
    simpa only [hB] using D.owner_one_edge_span (by rw [ha,hc];exact hadj 0 2 (by decide))
  have h₃ : DiskCovering.Geometry.Radial.BoundaryPathSpan.cyclicSpan b c≤3 := by
    simpa only [hB] using D.owner_one_edge_span (by rw [hb,hc];exact hadj 1 2 (by decide))
  have hindices : D.outerIndices f={a,b,c} := by
    ext j
    simp only [D.mem_outerIndices,f.mem_iff_labels,←ha,←hb,←hc,
      D.owner_injective.eq_iff,Finset.mem_insert,Finset.mem_singleton]
  rw [hindices]
  exact DiskCovering.N23.Lower.Classification.B15Caps.shape_classification_check
    ⟨D.B,by have h:=D.boundary_le_fifteen;omega⟩ hB a b c hab hac hbc h₁ h₂ h₃

def shortEarRepresentative (i : {i // i∈D.shortEarStarts}) : D.Face :=
  Classical.choose ((D.mem_shortEarStarts i.val).mp i.property)

theorem shortEarRepresentative_spec (i : {i // i∈D.shortEarStarts}) :
    D.shortEarRepresentative i∈D.outerFaces ∧ D.outerIndices (D.shortEarRepresentative i)=window i.val :=
  Classical.choose_spec ((D.mem_shortEarStarts i.val).mp i.property)

def longCapRepresentative (hB : D.B=15) (i : {i // i∈D.longChordStarts}) : D.LongCap i.val :=
  Classical.choice (D.b15_long_cap_exists hB i.val ((D.mem_longChordStarts i.val).mp i.property))

def longFaceRepresentative (hB : D.B=15) (i : {i // i∈D.longChordStarts}) : D.Face :=
  (D.longCapRepresentative hB i).outer

theorem longFaceRepresentative_spec (hB : D.B=15) (i : {i // i∈D.longChordStarts}) :
    D.longFaceRepresentative hB i∈D.outerFaces ∧
      D.outerIndices (D.longFaceRepresentative hB i)=
        DiskCovering.N23.Lower.Classification.B15LongCaps.shape i.val (D.longCapRepresentative hB i).diagonal 1 :=
  ⟨(D.longCapRepresentative hB i).face_outer 1,(D.longCapRepresentative hB i).face_indices 1⟩

theorem long_shape_chord (hB : D.B=15) (f : D.Face) {a : Fin D.B} {t : Fin 2}
    (hf : D.outerIndices f=DiskCovering.N23.Lower.Classification.B15LongCaps.shape a t 1) : a∈D.longChordStarts := by
  apply (D.mem_longChordStarts a).mpr
  have hne := DiskCovering.N23.Lower.Classification.B15Caps.three_step_nontrivial_check
    ⟨D.B,by have h:=D.boundary_le_fifteen;omega⟩ hB a
  apply D.face_adjacent_members f (D.owner_injective.ne hne)
  · apply (D.mem_outerIndices f a).mp
    rw [hf]
    fin_cases t <;> simp [DiskCovering.N23.Lower.Classification.B15LongCaps.shape]
  · apply (D.mem_outerIndices f (advance a 3)).mp
    rw [hf]
    fin_cases t <;> simp [DiskCovering.N23.Lower.Classification.B15LongCaps.shape]

theorem outerFaces_eq_ears_union_long (hB : D.B=15) :
    D.outerFaces=(Finset.univ.image D.shortEarRepresentative)∪
      (Finset.univ.image (D.longFaceRepresentative hB)) := by
  ext f
  constructor
  · intro hf
    obtain ⟨a,ha|⟨t,ht⟩⟩ := D.b15_outer_face_kind hB f hf
    · have hm : a∈D.shortEarStarts := (D.mem_shortEarStarts a).mpr ⟨f,hf,ha⟩
      let i : {i // i∈D.shortEarStarts} := ⟨a,hm⟩
      have he : D.shortEarRepresentative i=f := by
        apply Subtype.ext
        rw [←D.outerIndices_image _ (D.shortEarRepresentative_spec i).1,
          ←D.outerIndices_image f hf,(D.shortEarRepresentative_spec i).2,ha]
      exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,he⟩)
    · let i : {i // i∈D.longChordStarts} := ⟨a,D.long_shape_chord hB f ht⟩
      have hfval : f.val=(DiskCovering.N23.Lower.Classification.B15LongCaps.shape a t 1).image D.boundary.owner := by
        rw [←D.outerIndices_image f hf,ht]
      obtain ⟨P,hP,_⟩ := D.long_cap_from_face hB a t f hfval
      have he : D.longFaceRepresentative hB i=f :=
        (D.long_cap_outer_unique hB (D.longCapRepresentative hB i) P).trans hP
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,he⟩)
  · rintro hf
    rcases Finset.mem_union.mp hf with hf|hf
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hf
      exact (D.shortEarRepresentative_spec i).1
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hf
      exact (D.longFaceRepresentative_spec hB i).1

/-- Exact census: one extra nonconsecutive OOO face for each three-step
chord, besides its short ear. This is an equality for original faces. -/
theorem b15_cap_count_eq (hB : D.B=15) :
    D.capCount=D.shortEarStarts.card+D.longChordStarts.card := by
  have hfinite := DiskCovering.N23.Lower.Classification.B15Caps.shape_unique_check
    ⟨D.B,by have h:=D.boundary_le_fifteen;omega⟩ hB
  have hshort : Function.Injective D.shortEarRepresentative := by
    intro i j he
    apply Subtype.ext
    apply hfinite.1 i.val j.val
    rw [←(D.shortEarRepresentative_spec i).2,←(D.shortEarRepresentative_spec j).2,he]
  have hlong : Function.Injective (D.longFaceRepresentative hB) := by
    intro i j he
    apply Subtype.ext
    apply hfinite.2.1 i.val j.val (D.longCapRepresentative hB i).diagonal
      (D.longCapRepresentative hB j).diagonal
    rw [←(D.longFaceRepresentative_spec hB i).2,←(D.longFaceRepresentative_spec hB j).2,he]
  have hd : Disjoint (Finset.univ.image D.shortEarRepresentative)
      (Finset.univ.image (D.longFaceRepresentative hB)) := by
    apply Finset.disjoint_left.mpr
    intro f hf hg
    obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hf
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hg
    apply hfinite.2.2 i.val j.val (D.longCapRepresentative hB j).diagonal
    rw [←(D.shortEarRepresentative_spec i).2,←(D.longFaceRepresentative_spec hB j).2,hi,hj]
  change D.outerFaces.card=_
  rw [D.outerFaces_eq_ears_union_long hB,Finset.card_union_of_disjoint hd,
    Finset.card_image_of_injective _ hshort,Finset.card_image_of_injective _ hlong]
  simp

theorem short_ear_vertices {i : Fin D.B} (hi : i∈D.shortEarStarts) :
    ∃ f : D.Face, f.val={D.boundary.owner i,D.boundary.owner (advance i 1),
      D.boundary.owner (advance i 2)} := by
  obtain ⟨f,hf,hfi⟩ := (D.mem_shortEarStarts i).mp hi
  refine ⟨f,?_⟩
  rw [←D.outerIndices_image f hf,hfi]
  simp only [window,Finset.image_insert,Finset.image_singleton,advance,
    Function.iterate_succ_apply',Function.iterate_zero_apply]

theorem long_chord_avoids_ear_tip (hB : D.B=15) {i a : Fin D.B}
    (hi : i∈D.shortEarStarts) (ha : a∈D.longChordStarts) :
    a≠advance i 1 ∧ advance a 3≠advance i 1 := by
  obtain ⟨f,hf⟩ := D.short_ear_vertices hi
  have hf' : f.val={D.boundary.owner i,D.boundary.owner (finRotate D.B i),
      D.boundary.owner (finRotate D.B (finRotate D.B i))} := by
    simpa only [advance,Function.iterate_succ_apply',Function.iterate_zero_apply] using hf
  have hcheck := DiskCovering.N23.Lower.Classification.B15Caps.tip_three_step_check
    ⟨D.B,by have h:=D.boundary_le_fifteen;omega⟩ hB a i
  have hadj := (D.mem_longChordStarts a).mp ha
  constructor
  · intro he
    have hadj' : VoronoiAdjacent D.center (D.boundary.owner (finRotate D.B i))
        (D.boundary.owner (advance a 3)) := by
      rw [show finRotate D.B i=a from by simpa only [advance,Function.iterate_one] using he.symm]
      exact hadj
    rcases D.outer_ear_tip_neighbors i f hf' hadj' with hv|hv
    · exact (hcheck.1 he).1 (D.owner_injective hv)
    · exact (hcheck.1 he).2 (D.owner_injective hv)
  · intro he
    have hadj' : VoronoiAdjacent D.center (D.boundary.owner (finRotate D.B i))
        (D.boundary.owner a) := by
      rw [show finRotate D.B i=advance a 3 from
        by simpa only [advance,Function.iterate_one] using he.symm]
      exact voronoiDualGraph_symmetric D.center hadj
    rcases D.outer_ear_tip_neighbors i f hf' hadj' with hv|hv
    · exact (hcheck.2 he).1 (D.owner_injective hv)
    · exact (hcheck.2 he).2 (D.owner_injective hv)

theorem short_ear_block_short (hB : D.B=15) {i : Fin D.B} (hi : i∈D.shortEarStarts) :
    (∑ j∈window i,(Energy.Analytic.RadialStrictVoronoiCover.arc D) j)<1/6 := by
  obtain ⟨f,hf⟩ := D.short_ear_vertices hi
  have hne : i≠advance i 2 := (DiskCovering.N23.Lower.Classification.B15LongCaps.middle_distinct_check
    ⟨D.B,by have h:=D.boundary_le_fifteen;omega⟩ hB i).1
  have hadj := D.face_adjacent_members f (D.owner_injective.ne hne)
    (by rw [hf];simp) (by rw [hf];simp)
  simpa only [DiskCovering.N23.Lower.Classification.B15Caps.short_window_eq] using D.b15_owner_block_short hB i 3 (Or.inl rfl) hadj

theorem no_long_chord_with_three_ears (hB : D.B=15) {a : Fin D.B}
    (ha : a∈D.longChordStarts) (hc : 3≤D.shortEarStarts.card) : False := by
  obtain ⟨S,hS,hcard⟩ := Finset.exists_subset_card_eq hc
  let e : Fin 3↪o Fin D.B := S.orderEmbOfFin hcard
  have he (j : Fin 3) : e j∈D.shortEarStarts := hS (S.orderEmbOfFin_mem hcard j)
  obtain ⟨i,hi⟩ := D.three_short_ears_chain hB (he 0) (he 1) (he 2)
    (e.injective.ne (by decide)) (e.injective.ne (by decide)) (e.injective.ne (by decide))
  have hm (j : Fin D.B) (hj : j∈({i,advance i 2,advance i 4} : Finset (Fin D.B))) :
      j∈D.shortEarStarts := by
    rw [←hi] at hj
    simp only [Finset.mem_insert,Finset.mem_singleton] at hj
    rcases hj with rfl|rfl|rfl
    · exact he 0
    · exact he 1
    · exact he 2
  have h0 := D.long_chord_avoids_ear_tip hB (hm i (by simp)) ha
  have h2 := D.long_chord_avoids_ear_tip hB (hm (advance i 2) (by simp)) ha
  have h4 := D.long_chord_avoids_ear_tip hB (hm (advance i 4) (by simp)) ha
  have he3 : advance (advance i 2) 1=advance i 3 := by
    simp only [advance,Function.iterate_succ_apply',Function.iterate_zero_apply]
  have he5 : advance (advance i 4) 1=advance i 5 := by
    simp only [advance,Function.iterate_succ_apply',Function.iterate_zero_apply]
  rw [he3] at h2
  rw [he5] at h4
  have hdis := DiskCovering.N23.Lower.Classification.B15Caps.disjoint_ear_check
    ⟨D.B,by have h:=D.boundary_le_fifteen;omega⟩ hB a i
    h0.1 h2.1 h4.1 h0.2 h2.2 h4.2
  have hlong := D.b15_owner_block_short hB a 4 (Or.inr rfl) ((D.mem_longChordStarts a).mp ha)
  have bad (j : Fin D.B) (hj : j∈D.shortEarStarts)
      (hd : Disjoint (DiskCovering.N23.Lower.Classification.B15ArcBlocks.window a 4) (window j)) : False := by
    have hjcard : (window j).card=3 := by
      rw [←DiskCovering.N23.Lower.Classification.B15Caps.short_window_eq,D.ownerArcBlock_card hB j 3 (by omega)]
    have hu : 7≤(DiskCovering.N23.Lower.Classification.B15ArcBlocks.window a 4∪window j).card := by
      rw [Finset.card_union_of_disjoint hd,D.ownerArcBlock_card hB a 4 (by omega),hjcard]
    exact D.b15_no_seven_owner_blocks hB _ _ hu hlong (D.short_ear_block_short hB hj)
  rcases hdis with hd|hd|hd
  · exact bad i (hm i (by simp)) hd
  · exact bad (advance i 2) (hm _ (by simp)) hd
  · exact bad (advance i 4) (hm _ (by simp)) hd

/-- The full B15 cap count, including nonconsecutive long-cap faces. -/
theorem b15_capCount_le_three (hB : D.B=15) : D.capCount≤3 := by
  have hs := D.b15_short_ear_count_le_three hB
  have hl := D.b15_long_chord_count_le_one hB
  rw [D.b15_cap_count_eq hB]
  by_cases h0 : D.longChordStarts.card=0
  · omega
  · obtain ⟨a,ha⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero h0)
    have hs2 : D.shortEarStarts.card≤2 := by
      by_contra hn
      exact D.no_long_chord_with_three_ears hB ha (by omega)
    omega

theorem long_chord_has_short_ear (hB : D.B=15) {a : Fin D.B} (ha : a∈D.longChordStarts) :
    D.shortEarStarts.Nonempty := by
  obtain ⟨P⟩ := D.b15_long_cap_exists hB a ((D.mem_longChordStarts a).mp ha)
  have htwo : ∀ t : Fin 2,t=0 ∨ t=1 := by decide
  rcases htwo P.diagonal with h|h
  · refine ⟨a,(D.mem_shortEarStarts a).mpr ⟨P.ear,P.face_outer 0,?_⟩⟩
    have hh := P.face_indices 0
    rw [h,DiskCovering.N23.Lower.Classification.B15LongCaps.shape_zero_zero] at hh
    exact hh
  · refine ⟨advance a 1,(D.mem_shortEarStarts _).mpr ⟨P.ear,P.face_outer 0,?_⟩⟩
    have hh := P.face_indices 0
    rw [h,DiskCovering.N23.Lower.Classification.B15LongCaps.shape_one_zero] at hh
    exact hh

/-- A single outer face is necessarily an actual consecutive short ear. -/
theorem b15_one_cap_consecutive (hB : D.B=15) (hc : D.capCount=1) :
    D.longChordStarts.card=0 ∧ D.shortEarStarts.card=1 := by
  have he := D.b15_cap_count_eq hB
  by_cases h0 : D.longChordStarts.card=0
  · exact ⟨h0,by omega⟩
  · obtain ⟨a,ha⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero h0)
    have hs := Finset.card_pos.mpr (D.long_chord_has_short_ear hB ha)
    omega

theorem b15_positive_cap_cases (hB : D.B=15) (hc : 0<D.capCount) :
    D.capCount=1 ∨ D.capCount=2 ∨ D.capCount=3 := by
  have h := D.b15_capCount_le_three hB
  omega

end StrictVoronoiCover
end
end DiskCovering.N23.Lower.Classification
