module

public import DiskCovering.N25.Lower.Classification.B16CoreActual
public import DiskCovering.N25.Lower.Classification.B16CandidateLower
public import DiskCovering.N25.Lower.B16.Roles.Block000
public import DiskCovering.N25.Lower.B16.Wheel.UniformEars.Actual
public import DiskCovering.N25.Lower.B16.Plane.Schedules
public import DiskCovering.N25.Lower.B16.Plane.Spatial.Complete
public import DiskCovering.N25.Lower.B16.Plane.Short.Block002
public import DiskCovering.N25.Lower.B16.Plane.Short.Block003

@[expose] public section

/-! The canonical full wheel transports its original faces to the frozen candidate
lower bound. Every nonwheel advances through its signed angular or physical
Cartesian bounds on the same classified frame. -/

namespace DiskCovering.N25.Lower.Classification.B16Exclusion

theorem impossible {ρ : ℝ} (C : Prepared25 ρ) (hB : C.boundary.count = 16) : False := by
  classical
  have leave (h : DiskCovering.N25.Lower.Classification.B16CandidateSource.UniformTwoSteps C hB) : False := by
    obtain ⟨m,coreOrder,rows⟩ := DiskCovering.N25.Lower.Classification.B16CandidateSource.uniformFaces_of_outer C hB
      (DiskCovering.N25.Lower.Classification.B16CandidateSource.uniformOuter_of_fans C hB (DiskCovering.N25.Lower.Classification.B16CandidateSource.uniformFans_of_adjacency C hB
        (DiskCovering.N25.Lower.Classification.B16CandidateSource.uniformAdjacency_of_twoSteps C hB h)))
    exact (DiskCovering.N25.Lower.Classification.B16CandidateSource.ofFaceRows C hB m coreOrder rows).impossible
  by_cases word : B16.UniformWord.Occurs C hB
  · exact leave (B16.UniformWord.uniform C hB word)
  by_cases h : DiskCovering.N25.Lower.Classification.B16CandidateSource.UniformTwoSteps C hB
  · exact leave h
  · obtain ⟨P⟩ := DiskCovering.N25.Lower.Classification.B16CandidateSource.catalogPlacement_nonempty C hB
    obtain ⟨Q,role⟩ := B16.Roles.locate P B16.Roles.lookup
      (of_decide_eq_true B16.Roles.Block000.actual_check)
    suffices geometric : ∀ T : DiskCovering.N25.Lower.Classification.B16CandidateSource.CatalogPlacement C hB,
        B16.Plane.Remaining T → B16.Plane.Traced T ∨ DiskCovering.N25.Lower.Classification.B16CandidateSource.UniformTwoSteps C hB by
      rcases geometric Q (B16.Plane.remaining_of_roles Q role) with trace | uniform
      · exact B16.Plane.traced_impossible Q trace
      · exact h uniform
    intro T actualFrame
    by_cases first : T.row=17 ∧ T.repeats=∅
    · exact (B16.Plane.Short.Block002.impossible T first.1 first.2).elim
    by_cases second : T.row=20 ∧ T.repeats={3}
    · exact (B16.Plane.Short.Block003.impossible T second.1 second.2).elim
    obtain ⟨annulus⟩ := B16.Wheel.ordered C hB T
    by_cases wheel : T.row=21
    · exact Or.inr (B16.Wheel.UniformEars.actual C hB annulus T wheel)
    suffices nonwheel :
        (T.row=17 ∧ T.repeats={0} ∧ B16.Plane.Faces.Budgets T 8 B16.Plane.Faces.hub17 ∧
          B16.Plane.Faces.Budgets T 0 B16.Plane.Faces.corner17) ∨
        (T.row=20 ∧ (T.repeats=∅ ∨ T.repeats={0}) ∧
          B16.Plane.Faces.Budgets T 8 B16.Plane.Faces.hub20 ∧
          (T.repeats={0} → B16.Plane.Faces.Budgets T 0 B16.Plane.Faces.corner20)) by
      obtain ⟨kind,⟨chart⟩⟩ : ∃ f : B16.Plane.Entrance.Family, Nonempty (B16.Plane.Entrance.Chart T f) := by
        rcases nonwheel with ⟨key,mark,_⟩ | ⟨key,mark,_⟩
        · exact ⟨.seventeen,B16.Plane.Entrance.chart T .seventeen key mark⟩
        · rcases mark with m|m
          · exact ⟨.distinct,B16.Plane.Entrance.chart T .distinct key m⟩
          · exact ⟨.paired,B16.Plane.Entrance.chart T .paired key m⟩
      exact (B16.Plane.Spatial.impossible chart).elim
    rcases actualFrame with ⟨m,role,marks,_⟩|w
    · rcases role with ⟨key,hm|hm⟩|⟨key,hm|hm|hm⟩
      · subst m
        exact (first ⟨key,by simpa using marks⟩).elim
      · subst m
        have hmark : T.repeats={0} := by simpa using marks
        exact Or.inl ⟨key,hmark,B16.Plane.Faces.row17 T key hmark⟩
      · subst m
        exact Or.inr ⟨key,Or.inl (by simpa using marks),B16.Plane.Faces.row20 T key⟩
      · subst m
        exact Or.inr ⟨key,Or.inr (by simpa using marks),B16.Plane.Faces.row20 T key⟩
      · subst m
        exact (second ⟨key,by simpa using marks⟩).elim
    · exact (wheel w).elim

theorem remaining_boundary {ρ : ℝ} (C : Prepared25 ρ) :
    C.boundary.count = 14 ∨ C.boundary.count = 15 := by
  rcases DiskCovering.N25.Lower.Classification.B17Exclusion.boundary_parent C with h14 | h15 | h16
  · exact Or.inl h14
  · exact Or.inr h15
  · exact False.elim (impossible C h16)


end DiskCovering.N25.Lower.Classification.B16Exclusion
