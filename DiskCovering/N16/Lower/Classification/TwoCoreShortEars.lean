module

public import DiskCovering.N16.Lower.Classification.TwoCoreShortCapVertices
public import DiskCovering.N16.Lower.Classification.TwoCoreBoundaryWeight

@[expose] public section

/-! Exact actual-face contents of 2/3-step short caps. -/

namespace DiskCovering.N16.Lower.Classification
open Geometry.Basic (length)

open DiskCovering.N16.Root

open Root
open DiskCovering.N16.Lower.Classification.Model
open scoped BigOperators

noncomputable section

/-- An actual face is a row of the very same supplied two-core face table. -/
theorem twoCore_actual_face_row (ρ : ℝ) (s : TwoCoreInput ρ)
    (f : VoronoiFace s.centers) :
    ∃ h : Fin s.faces.length, rowSites (s.faces.get h) = f.val := by
  have hm : f.canonicalRow ∈ s.faces :=
    (s.faces_complete _).mpr (f.canonicalRow_actual s.general_position.no_three)
  obtain ⟨h,hh⟩ := List.get_of_mem hm
  refine ⟨h,?_⟩
  rw [hh]
  exact f.canonicalRow_sites

/-- The row bridge also preserves membership of every original center label. -/
theorem twoCore_actual_face_row_members (ρ : ℝ) (s : TwoCoreInput ρ)
    (f : VoronoiFace s.centers) :
    ∃ h : Fin s.faces.length, ∀ v : Fin 16,
      v.val ∈ faceVertices (s.faces.get h) ↔ v ∈ f.val := by
  obtain ⟨h,hh⟩ := twoCore_actual_face_row ρ s f
  have hcanon := s.faces_canonical (s.faces.get h) (List.get_mem s.faces h)
  refine ⟨h,?_⟩
  intro v
  have hm := rowSites_mem_iff (s.faces.get h) (by omega) (by omega) hcanon.2.2 v
  rw [hh] at hm
  exact hm.symm

/-- The indexed row carries exactly the original face labels, both as
bounded sites and as the natural-number table vertices. -/
theorem twoCore_actual_face_row_values (ρ : ℝ) (s : TwoCoreInput ρ)
    (f : VoronoiFace s.centers) :
    ∃ h : Fin s.faces.length, rowSites (s.faces.get h) = f.val ∧
      faceVertices (s.faces.get h) = f.val.image Fin.val := by
  obtain ⟨h,hh⟩ := twoCore_actual_face_row ρ s f
  have hcanon := s.faces_canonical (s.faces.get h) (List.get_mem s.faces h)
  have hv := rowSites_values (s.faces.get h) (by omega) (by omega) hcanon.2.2
  rw [hh] at hv
  exact ⟨h,hh,hv.symm⟩

/-- Distinct actual faces remain distinct rows in the supplied face table. -/
theorem twoCore_distinct_actual_face_rows (ρ : ℝ) (s : TwoCoreInput ρ)
    (f g : VoronoiFace s.centers) (hfg : f ≠ g) :
    ∃ j k : Fin s.faces.length, j ≠ k ∧
      rowSites (s.faces.get j) = f.val ∧ rowSites (s.faces.get k) = g.val := by
  obtain ⟨j,hj⟩ := twoCore_actual_face_row ρ s f
  obtain ⟨k,hk⟩ := twoCore_actual_face_row ρ s g
  refine ⟨j,k,?_,hj,hk⟩
  intro he
  apply hfg
  apply Subtype.ext
  rw [he] at hj
  exact hj.symm.trans hk

/-- Every actual skeleton edge has an incident row in this same table. -/
theorem twoCore_actual_edge_row (ρ : ℝ) (s : TwoCoreInput ρ)
    (u v : Fin 16) (hadj : (actualLinkSkeleton s.centers).Adj u v) :
    ∃ h : Fin s.faces.length,
      u.val ∈ faceVertices (s.faces.get h) ∧ v.val ∈ faceVertices (s.faces.get h) := by
  obtain ⟨model⟩ := twoCore_has_boundary_owner_walk ρ s
  obtain ⟨f,hu,hv⟩ := model.actualLink_edge_has_face s.general_position.no_three
    s.general_position.no_four s.general_position.no_boundary_triple u v hadj
  obtain ⟨h,hh⟩ := twoCore_actual_face_row_members ρ s f
  refine ⟨h,?_,?_⟩
  · apply (hh u).mpr
    simpa only [f.linkTriangle_vertices] using hu
  · apply (hh v).mpr
    simpa only [f.linkTriangle_vertices] using hv

/-- The row hypotheses consumed by short-cap winding are consequences of
the same actual chord, for any number of owner steps. -/
theorem twoCore_short_chord_has_row (ρ : ℝ) (s : TwoCoreInput ρ)
    (i : Fin s.B) (k : ℕ)
    (chord : (actualLinkSkeleton s.centers).Adj (twoCoreOwnerAfter ρ s i 0)
      (twoCoreOwnerAfter ρ s i k)) :
    ∃ h : Fin s.faces.length, i.val ∈ faceVertices (s.faces.get h) ∧
      ((finRotate s.B)^[k] i).val ∈ faceVertices (s.faces.get h) := by
  obtain ⟨h,h0,hk⟩ := twoCore_actual_edge_row ρ s _ _ chord
  refine ⟨h,?_,?_⟩
  · simpa [twoCoreOwnerAfter,twoCoreBoundaryOwner] using h0
  · simpa [twoCoreOwnerAfter,twoCoreBoundaryOwner] using hk

/-- Two actual face rows cannot witness two short ears with adjacent middle
owners. The face-to-edge conversion preserves the same center labels. -/
theorem twoCore_adjacent_short_ear_rows_impossible (ρ : ℝ) (s : TwoCoreInput ρ)
    (i : Fin s.B) (h h' : Fin s.faces.length)
    (h0 : (twoCoreOwnerAfter ρ s i 0).val ∈ faceVertices (s.faces.get h))
    (h2 : (twoCoreOwnerAfter ρ s i 2).val ∈ faceVertices (s.faces.get h))
    (h1 : (twoCoreOwnerAfter ρ s i 1).val ∈ faceVertices (s.faces.get h'))
    (h3 : (twoCoreOwnerAfter ρ s i 3).val ∈ faceVertices (s.faces.get h')) : False := by
  have hB : 11 ≤ s.B := by rcases s.counts with hh | hh <;> omega
  have h02 := twoCoreOwnerAfter_ne ρ s i (a := 0) (b := 2) (by omega) (by omega) (by decide)
  have h13 := twoCoreOwnerAfter_ne ρ s i (a := 1) (b := 3) (by omega) (by omega) (by decide)
  have hchord := twoCore_face_pair_actual_adj ρ s h _ _ h02 h0 h2
  have hcross := twoCore_face_pair_actual_adj ρ s h' _ _ h13 h1 h3
  exact twoCore_adjacent_short_chords_impossible ρ s i hchord hcross

/-- Two real faces sharing an s-boundary edge are the same real face. -/
theorem twoCoreArcEdge_unique_face (ρ : ℝ) (s : TwoCoreInput ρ)
    (i : Fin s.B) (t : ℕ) (f g : VoronoiFace s.centers)
    (hf0 : twoCoreOwnerAfter ρ s i t ∈ f.val)
    (hf1 : twoCoreOwnerAfter ρ s i (t+1) ∈ f.val)
    (hg0 : twoCoreOwnerAfter ρ s i t ∈ g.val)
    (hg1 : twoCoreOwnerAfter ρ s i (t+1) ∈ g.val) : f = g := by
  classical
  obtain ⟨model⟩ := twoCore_has_boundary_owner_walk ρ s
  let e := twoCoreArcEdge ρ s i t
  have hboundary : e.val.toFinset ∈ model.boundaryEdges :=
    twoCoreArcEdge_boundary ρ s model i t
  have hcount := model.actualEdge_face_count s.general_position.no_three
    s.general_position.no_four s.general_position.no_boundary_triple e
  have hone : (Finset.univ.filter (fun q : VoronoiFace s.centers =>
      e.val ∈ q.linkTriangle.edges)).card = 1 := by simpa [hboundary] using hcount
  have hadj : (actualLinkSkeleton s.centers).Adj (twoCoreOwnerAfter ρ s i t)
      (twoCoreOwnerAfter ρ s i (t+1)) := by
    simpa [twoCoreOwnerAfter,Function.iterate_succ_apply'] using
      twoCoreBoundary_step ρ s ((finRotate s.B)^[t] i)
  have hf : f ∈ Finset.univ.filter (fun q : VoronoiFace s.centers =>
      e.val ∈ q.linkTriangle.edges) := by
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    exact (f.linkTriangle_edge _ _).mpr ⟨hadj.ne,hf0,hf1⟩
  have hg : g ∈ Finset.univ.filter (fun q : VoronoiFace s.centers =>
      e.val ∈ q.linkTriangle.edges) := by
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    exact (g.linkTriangle_edge _ _).mpr ⟨hadj.ne,hg0,hg1⟩
  obtain ⟨q,hq⟩ := Finset.card_eq_one.mp hone
  rw [hq] at hf hg
  have hfq : f = q := by simpa only [Finset.mem_singleton] using hf
  have hgq : g = q := by simpa only [Finset.mem_singleton] using hg
  exact hfq.trans hgq.symm

/-- Any real triangular face included in three distinct labels is exactly
that triple. -/
theorem actualFace_eq_three_of_subset {m : ℕ} {centers : Fin m → Point}
    (f : VoronoiFace centers) (a b c : Fin m)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hsub : f.val ⊆ {a,b,c}) : f.val = {a,b,c} := by
  apply Finset.eq_of_subset_of_card_le hsub
  rw [f.card]
  simp [hab,hac,hbc]

theorem actualFace_eq_three_of_mem {m : ℕ} {centers : Fin m → Point}
    (f : VoronoiFace centers) (a b c : Fin m)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : a ∈ f.val) (hb : b ∈ f.val) (hc : c ∈ f.val) : f.val = {a,b,c} := by
  have hsub : ({a,b,c} : Finset (Fin m)) ⊆ f.val := by
    intro x hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  apply (Finset.eq_of_subset_of_card_le hsub ?_).symm
  rw [f.card]
  simp [hab,hac,hbc]

/-- A real triangular face supported on four labels contains either the
first pair or the second pair. -/
theorem actualFace_in_four_contains_pair {m : ℕ} {centers : Fin m → Point}
    (f : VoronoiFace centers) (a b c d : Fin m)
    (hsub : f.val ⊆ {a,b,c,d}) :
    (a ∈ f.val ∧ b ∈ f.val) ∨ (c ∈ f.val ∧ d ∈ f.val) := by
  classical
  by_contra hpair
  have hab : a ∉ f.val ∨ b ∉ f.val := by
    by_contra h
    push Not at h
    exact hpair (Or.inl h)
  have hcd : c ∉ f.val ∨ d ∉ f.val := by
    by_contra h
    push Not at h
    exact hpair (Or.inr h)
  have hsmall (x y : Fin m) (hs : f.val ⊆ {x,y}) : False := by
    have hc := Finset.card_le_card hs
    have hp := Finset.card_insert_le x ({y} : Finset (Fin m))
    simp only [Finset.card_singleton] at hp
    rw [f.card] at hc
    omega
  rcases hab with ha | hb <;> rcases hcd with hc | hd
  · apply hsmall b d
    intro x hx
    have h := hsub hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at h ⊢
    rcases h with rfl | rfl | rfl | rfl <;> simp_all
  · apply hsmall b c
    intro x hx
    have h := hsub hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at h ⊢
    rcases h with rfl | rfl | rfl | rfl <;> simp_all
  · apply hsmall a d
    intro x hx
    have h := hsub hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at h ⊢
    rcases h with rfl | rfl | rfl | rfl <;> simp_all
  · apply hsmall a c
    intro x hx
    have h := hsub hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at h ⊢
    rcases h with rfl | rfl | rfl | rfl <;> simp_all

/-- The 2-step short cap is exactly one actual BBB face, with the same
three original owner labels and the same F₂ filling. -/
theorem twoCoreShort_filling_one_ear (ρ : ℝ) (s : TwoCoreInput ρ) (i : Fin s.B)
    (chord : (actualLinkSkeleton s.centers).Adj (twoCoreOwnerAfter ρ s i 0)
      (twoCoreOwnerAfter ρ s i 2))
    (h : Fin s.faces.length) (hb : i.val ∈ faceVertices (s.faces.get h))
    (hc : ((finRotate s.B)^[2] i).val ∈ faceVertices (s.faces.get h))
    (coeff : VoronoiFace s.centers → ZMod 2)
    (hfill : (∑ f, coeff f • actualEdgeFaceBoundary f) =
      actualWalkChain (twoCoreShortChordWalk2 ρ s i chord)) :
    ∃ f : VoronoiFace s.centers,
      f.val = {twoCoreOwnerAfter ρ s i 0,twoCoreOwnerAfter ρ s i 1,
        twoCoreOwnerAfter ρ s i 2} ∧ actualFilledFaces coeff = {f} := by
  classical
  have hB : 11 ≤ s.B := by rcases s.counts with hh | hh <;> omega
  have h01 := twoCoreOwnerAfter_ne ρ s i (a := 0) (b := 1) (by omega) (by omega) (by decide)
  have h02 := twoCoreOwnerAfter_ne ρ s i (a := 0) (b := 2) (by omega) (by omega) (by decide)
  have h12 := twoCoreOwnerAfter_ne ρ s i (a := 1) (b := 2) (by omega) (by omega) (by decide)
  obtain ⟨f,_,hf⟩ := twoCoreArcEdge_has_face_of_color ρ s coeff _ hfill i 0
    (twoCoreOwnerAfter ρ s i 0) 1 (Or.inl rfl)
    (twoCoreShortChord_arc_edge_one2 ρ s i chord 0 (by omega))
  have hshape (g : VoronoiFace s.centers) (hg : coeff g = 1) :
      g.val = {twoCoreOwnerAfter ρ s i 0,twoCoreOwnerAfter ρ s i 1,
        twoCoreOwnerAfter ρ s i 2} :=
    actualFace_eq_three_of_subset g _ _ _ h01 h02 h12
      (twoCoreShort_filled_face_vertices2 ρ s i chord h hb hc coeff hfill g hg)
  refine ⟨f,hshape f hf,?_⟩
  ext g
  simp only [actualFilledFaces,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
  constructor
  · intro hg
    exact Subtype.ext ((hshape g hg).trans (hshape f hf).symm)
  · intro hgf
    simpa [hgf] using hf

/-- The 3-step short cap is exactly two actual BBB triangles. The displayed
alternatives specify the two possible diagonals, on the original owner
and actual-face identities. Only one triangle must be an ear of the original
boundary; the other uses a two-step chord. -/
theorem twoCoreShort_filling_two_triangles (ρ : ℝ) (s : TwoCoreInput ρ) (i : Fin s.B)
    (chord : (actualLinkSkeleton s.centers).Adj (twoCoreOwnerAfter ρ s i 0)
      (twoCoreOwnerAfter ρ s i 3))
    (h : Fin s.faces.length) (hb : i.val ∈ faceVertices (s.faces.get h))
    (hc : ((finRotate s.B)^[3] i).val ∈ faceVertices (s.faces.get h))
    (coeff : VoronoiFace s.centers → ZMod 2)
    (hfill : (∑ f, coeff f • actualEdgeFaceBoundary f) =
      actualWalkChain (twoCoreShortChordWalk3 ρ s i chord)) :
    ∃ f g : VoronoiFace s.centers, f ≠ g ∧ actualFilledFaces coeff = {f,g} ∧
      ((f.val = {twoCoreOwnerAfter ρ s i 0,twoCoreOwnerAfter ρ s i 1,
          twoCoreOwnerAfter ρ s i 2} ∧
        g.val = {twoCoreOwnerAfter ρ s i 0,twoCoreOwnerAfter ρ s i 2,
          twoCoreOwnerAfter ρ s i 3}) ∨
       (f.val = {twoCoreOwnerAfter ρ s i 0,twoCoreOwnerAfter ρ s i 1,
          twoCoreOwnerAfter ρ s i 3} ∧
        g.val = {twoCoreOwnerAfter ρ s i 1,twoCoreOwnerAfter ρ s i 2,
          twoCoreOwnerAfter ρ s i 3})) := by
  classical
  let a := twoCoreOwnerAfter ρ s i 0
  let b := twoCoreOwnerAfter ρ s i 1
  let c := twoCoreOwnerAfter ρ s i 2
  let d := twoCoreOwnerAfter ρ s i 3
  have hB : 11 ≤ s.B := by rcases s.counts with hh | hh <;> omega
  have hab : a ≠ b := twoCoreOwnerAfter_ne ρ s i (a := 0) (b := 1) (by omega) (by omega) (by decide)
  have hac : a ≠ c := twoCoreOwnerAfter_ne ρ s i (a := 0) (b := 2) (by omega) (by omega) (by decide)
  have had : a ≠ d := twoCoreOwnerAfter_ne ρ s i (a := 0) (b := 3) (by omega) (by omega) (by decide)
  have hbc : b ≠ c := twoCoreOwnerAfter_ne ρ s i (a := 1) (b := 2) (by omega) (by omega) (by decide)
  have hbd : b ≠ d := twoCoreOwnerAfter_ne ρ s i (a := 1) (b := 3) (by omega) (by omega) (by decide)
  have hcd : c ≠ d := twoCoreOwnerAfter_ne ρ s i (a := 2) (b := 3) (by omega) (by omega) (by decide)
  obtain ⟨f,hfa,hfb⟩ := twoCoreArcEdge_has_face ρ s i 0
  obtain ⟨g,hgc,hgd⟩ := twoCoreArcEdge_has_face ρ s i 2
  have hf : coeff f = 1 := (twoCoreArcEdge_face_coeff ρ s coeff _ hfill i 0 f hfa hfb).trans
    (twoCoreShortChord_arc_edge_one3 ρ s i chord 0 (by omega))
  have hg : coeff g = 1 := (twoCoreArcEdge_face_coeff ρ s coeff _ hfill i 2 g hgc hgd).trans
    (twoCoreShortChord_arc_edge_one3 ρ s i chord 2 (by omega))
  have hfg : f ≠ g := by
    intro he
    subst g
    have hsub : ({a,b,c,d} : Finset (Fin 16)) ⊆ f.val := by
      intro x hx
      simp only [Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> assumption
    have hcard := Finset.card_le_card hsub
    rw [f.card] at hcard
    have hfour : ({a,b,c,d} : Finset (Fin 16)).card = 4 := by
      simp [hab,hac,had,hbc,hbd,hcd]
    rw [hfour] at hcard
    omega
  have hsub (q : VoronoiFace s.centers) (hq : coeff q = 1) : q.val ⊆ {a,b,c,d} :=
    twoCoreShort_filled_face_vertices3 ρ s i chord h hb hc coeff hfill q hq
  have hwhich (q : VoronoiFace s.centers) (hq : coeff q = 1) : q = f ∨ q = g := by
    rcases actualFace_in_four_contains_pair q a b c d (hsub q hq) with h | h
    · exact Or.inl (twoCoreArcEdge_unique_face ρ s i 0 q f h.1 h.2 hfa hfb)
    · exact Or.inr (twoCoreArcEdge_unique_face ρ s i 2 q g h.1 h.2 hgc hgd)
  have hfilled : actualFilledFaces coeff = {f,g} := by
    ext q
    simp only [actualFilledFaces,Finset.mem_filter,Finset.mem_univ,true_and,
      Finset.mem_insert,Finset.mem_singleton]
    constructor
    · exact hwhich q
    · rintro (rfl | rfl) <;> assumption
  obtain ⟨q,hqb,hqc⟩ := twoCoreArcEdge_has_face ρ s i 1
  have hq : coeff q = 1 := (twoCoreArcEdge_face_coeff ρ s coeff _ hfill i 1 q hqb hqc).trans
    (twoCoreShortChord_arc_edge_one3 ρ s i chord 1 (by omega))
  refine ⟨f,g,hfg,hfilled,?_⟩
  rcases hwhich q hq with hqf | hqg
  · have hfc : c ∈ f.val := by simpa [hqf] using hqc
    have hgsub : g.val ⊆ {c,a,d,b} := by
      intro x hx
      have hx' := hsub g hg hx
      simp only [Finset.mem_insert,Finset.mem_singleton] at hx' ⊢
      rcases hx' with rfl | rfl | rfl | rfl <;> simp
    have hga : a ∈ g.val := by
      rcases actualFace_in_four_contains_pair g c a d b hgsub with hca | hdb
      · exact hca.2
      · have he : f = g := twoCoreArcEdge_unique_face ρ s i 1 f g hfb hfc hdb.2 hgc
        exact (hfg he).elim
    left
    exact ⟨actualFace_eq_three_of_mem f a b c hab hac hbc hfa hfb hfc,
      actualFace_eq_three_of_mem g a c d hac had hcd hga hgc hgd⟩
  · have hgb : b ∈ g.val := by simpa [hqg] using hqb
    have hfsub : f.val ⊆ {a,d,b,c} := by
      intro x hx
      have hx' := hsub f hf hx
      simp only [Finset.mem_insert,Finset.mem_singleton] at hx' ⊢
      rcases hx' with rfl | rfl | rfl | rfl <;> simp
    have hfd : d ∈ f.val := by
      rcases actualFace_in_four_contains_pair f a d b c hfsub with had' | hbc'
      · exact had'.2
      · have he : f = g := twoCoreArcEdge_unique_face ρ s i 1 f g hfb hbc'.2 hgb hgc
        exact (hfg he).elim
    right
    exact ⟨actualFace_eq_three_of_mem f a b d hab had hbd hfa hfb hfd,
      actualFace_eq_three_of_mem g b c d hbc hbd hcd hgb hgc hgd⟩

/-- An actual 2-step chord unconditionally provides its unique original
BBB ear as a row of s.faces, with the same witness data as that row. -/
theorem twoCoreShort_BBB_row2 (ρ : ℝ) (s : TwoCoreInput ρ) (i : Fin s.B)
    (chord : (actualLinkSkeleton s.centers).Adj (twoCoreOwnerAfter ρ s i 0)
      (twoCoreOwnerAfter ρ s i 2)) :
    ∃ h : Fin s.faces.length,
      rowSites (s.faces.get h) = {twoCoreOwnerAfter ρ s i 0,
        twoCoreOwnerAfter ρ s i 1,twoCoreOwnerAfter ρ s i 2} ∧
      faceVertices (s.faces.get h) = {(twoCoreOwnerAfter ρ s i 0).val,
        (twoCoreOwnerAfter ρ s i 1).val,(twoCoreOwnerAfter ρ s i 2).val} := by
  obtain ⟨h,hb,hc⟩ := twoCore_short_chord_has_row ρ s i 2 chord
  obtain ⟨coeff,hfill,_⟩ := twoCoreShortChord_filling2 ρ s i chord
  obtain ⟨f,hshape,_⟩ := twoCoreShort_filling_one_ear ρ s i chord h hb hc coeff hfill
  obtain ⟨j,hrow,hvalues⟩ := twoCore_actual_face_row_values ρ s f
  refine ⟨j,hrow.trans hshape,?_⟩
  rw [hvalues,hshape]
  simp

/-- A 3-step chord unconditionally supplies two distinct original BBB face
rows, with one of the two specified triangulations of its four owners. -/
theorem twoCoreShort_BBB_rows3 (ρ : ℝ) (s : TwoCoreInput ρ) (i : Fin s.B)
    (chord : (actualLinkSkeleton s.centers).Adj (twoCoreOwnerAfter ρ s i 0)
      (twoCoreOwnerAfter ρ s i 3)) :
    ∃ j k : Fin s.faces.length, j ≠ k ∧
      ((rowSites (s.faces.get j) = {twoCoreOwnerAfter ρ s i 0,
          twoCoreOwnerAfter ρ s i 1,twoCoreOwnerAfter ρ s i 2} ∧
        rowSites (s.faces.get k) = {twoCoreOwnerAfter ρ s i 0,
          twoCoreOwnerAfter ρ s i 2,twoCoreOwnerAfter ρ s i 3}) ∨
       (rowSites (s.faces.get j) = {twoCoreOwnerAfter ρ s i 0,
          twoCoreOwnerAfter ρ s i 1,twoCoreOwnerAfter ρ s i 3} ∧
        rowSites (s.faces.get k) = {twoCoreOwnerAfter ρ s i 1,
          twoCoreOwnerAfter ρ s i 2,twoCoreOwnerAfter ρ s i 3})) := by
  obtain ⟨h,hb,hc⟩ := twoCore_short_chord_has_row ρ s i 3 chord
  obtain ⟨coeff,hfill,_⟩ := twoCoreShortChord_filling3 ρ s i chord
  obtain ⟨f,g,hfg,_,hshape⟩ := twoCoreShort_filling_two_triangles ρ s i chord h hb hc coeff hfill
  obtain ⟨j,k,hjk,hj,hk⟩ := twoCore_distinct_actual_face_rows ρ s f g hfg
  refine ⟨j,k,hjk,?_⟩
  rcases hshape with hs | hs
  · exact Or.inl ⟨hj.trans hs.1,hk.trans hs.2⟩
  · exact Or.inr ⟨hj.trans hs.1,hk.trans hs.2⟩

/-- The middle owner of a 2-step short chord has no actual inner neighbor. -/
theorem twoCoreShort_mid_no_inner_neighbor2 (ρ : ℝ) (s : TwoCoreInput ρ)
    (i : Fin s.B)
    (chord : (actualLinkSkeleton s.centers).Adj (twoCoreOwnerAfter ρ s i 0)
      (twoCoreOwnerAfter ρ s i 2)) (v : Fin 16) (hv : s.B ≤ v.val) :
    ¬ (actualLinkSkeleton s.centers).Adj (twoCoreOwnerAfter ρ s i 1) v := by
  intro hadj
  obtain ⟨h,hb,hc⟩ := twoCore_short_chord_has_row ρ s i 2 chord
  obtain ⟨coeff,hfill,_⟩ := twoCoreShortChord_filling2 ρ s i chord
  obtain ⟨model⟩ := twoCore_has_boundary_owner_walk ρ s
  obtain ⟨f,hu,hv'⟩ := model.actualLink_edge_has_face s.general_position.no_three
    s.general_position.no_four s.general_position.no_boundary_triple _ _ hadj
  have hu' : twoCoreOwnerAfter ρ s i 1 ∈ f.val := by
    simpa only [f.linkTriangle_vertices] using hu
  have hv'' : v ∈ f.val := by simpa only [f.linkTriangle_vertices] using hv'
  have hone := twoCoreShort_mid_owner_color2 ρ s i chord coeff hfill f hu'
  have hzero := twoCoreShortChord_inner_zero2 ρ s i chord h hb hc coeff hfill v hv f hv''
  rw [hone] at hzero
  norm_num at hzero

/-- Neither intermediate owner of a 3-step short chord has an actual inner
neighbor; in particular neither can support a real core edge. -/
theorem twoCoreShort_mid_no_inner_neighbor3 (ρ : ℝ) (s : TwoCoreInput ρ)
    (i : Fin s.B)
    (chord : (actualLinkSkeleton s.centers).Adj (twoCoreOwnerAfter ρ s i 0)
      (twoCoreOwnerAfter ρ s i 3)) (t : ℕ) (ht : t = 1 ∨ t = 2)
    (v : Fin 16) (hv : s.B ≤ v.val) :
    ¬ (actualLinkSkeleton s.centers).Adj (twoCoreOwnerAfter ρ s i t) v := by
  intro hadj
  obtain ⟨h,hb,hc⟩ := twoCore_short_chord_has_row ρ s i 3 chord
  obtain ⟨coeff,hfill,_⟩ := twoCoreShortChord_filling3 ρ s i chord
  obtain ⟨model⟩ := twoCore_has_boundary_owner_walk ρ s
  obtain ⟨f,hu,hv'⟩ := model.actualLink_edge_has_face s.general_position.no_three
    s.general_position.no_four s.general_position.no_boundary_triple _ _ hadj
  have hu' : twoCoreOwnerAfter ρ s i t ∈ f.val := by
    simpa only [f.linkTriangle_vertices] using hu
  have hv'' : v ∈ f.val := by simpa only [f.linkTriangle_vertices] using hv'
  have hone := twoCoreShort_mid_owner_color3 ρ s i chord coeff hfill t ht f hu'
  have hzero := twoCoreShortChord_inner_zero3 ρ s i chord h hb hc coeff hfill v hv f hv''
  rw [hone] at hzero
  norm_num at hzero

end
end DiskCovering.N16.Lower.Classification
