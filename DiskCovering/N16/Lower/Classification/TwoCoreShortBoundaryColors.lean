module

public import DiskCovering.N16.Lower.Classification.TwoCoreShortColors

@[expose] public section

/-! Fix actual boundary-owner colors using the same s-owner edges which
form the short-cap F₂ chain. -/

namespace DiskCovering.N16.Lower.Classification

open DiskCovering.N16.Root

open Root DiskCovering.N16.Lower.Classification.Model
open scoped BigOperators Classical

noncomputable section

/-- An actual s-boundary edge has a real incident face containing its
two original owner labels. -/
theorem twoCoreArcEdge_has_face (ρ : ℝ) (s : TwoCoreInput ρ)
    (i : Fin s.B) (t : ℕ) :
    ∃ f : VoronoiFace s.centers, twoCoreOwnerAfter ρ s i t ∈ f.val ∧
      twoCoreOwnerAfter ρ s i (t+1) ∈ f.val := by
  obtain ⟨model⟩ := twoCore_has_boundary_owner_walk ρ s
  have hadj : (actualLinkSkeleton s.centers).Adj (twoCoreOwnerAfter ρ s i t)
      (twoCoreOwnerAfter ρ s i (t+1)) := by
    simpa [twoCoreOwnerAfter,Function.iterate_succ_apply'] using
      twoCoreBoundary_step ρ s ((finRotate s.B)^[t] i)
  obtain ⟨f,ha,hb⟩ := model.actualLink_edge_has_face s.general_position.no_three
    s.general_position.no_four s.general_position.no_boundary_triple _ _ hadj
  refine ⟨f,?_,?_⟩
  · simpa only [f.linkTriangle_vertices] using ha
  · simpa only [f.linkTriangle_vertices] using hb

theorem twoCoreArcEdge_forces_site_color (ρ : ℝ) (s : TwoCoreInput ρ)
    (coeff : VoronoiFace s.centers → ZMod 2) (cycle : ActualEdge s.centers → ZMod 2)
    (hfill : (∑ f, coeff f • actualEdgeFaceBoundary f) = cycle)
    (i : Fin s.B) (t : ℕ) (v : Fin 16) (c : ZMod 2)
    (hv : v = twoCoreOwnerAfter ρ s i t ∨ v = twoCoreOwnerAfter ρ s i (t+1))
    (hconstant : ∀ f g : VoronoiFace s.centers,
      v ∈ f.val → v ∈ g.val → coeff f = coeff g)
    (hvalue : cycle (twoCoreArcEdge ρ s i t) = c) :
    ∀ f : VoronoiFace s.centers, v ∈ f.val → coeff f = c := by
  obtain ⟨q,hqa,hqb⟩ := twoCoreArcEdge_has_face ρ s i t
  have hqv : v ∈ q.val := by rcases hv with rfl | rfl <;> assumption
  have hq := twoCoreArcEdge_face_coeff ρ s coeff cycle hfill i t q hqa hqb
  intro f hf
  exact (hconstant f q hf hqv).trans (hq.trans hvalue)

theorem twoCoreArcEdge_has_face_of_color (ρ : ℝ) (s : TwoCoreInput ρ)
    (coeff : VoronoiFace s.centers → ZMod 2) (cycle : ActualEdge s.centers → ZMod 2)
    (hfill : (∑ f, coeff f • actualEdgeFaceBoundary f) = cycle)
    (i : Fin s.B) (t : ℕ) (v : Fin 16) (c : ZMod 2)
    (hv : v = twoCoreOwnerAfter ρ s i t ∨ v = twoCoreOwnerAfter ρ s i (t+1))
    (hvalue : cycle (twoCoreArcEdge ρ s i t) = c) :
    ∃ f : VoronoiFace s.centers, v ∈ f.val ∧ coeff f = c := by
  obtain ⟨q,hqa,hqb⟩ := twoCoreArcEdge_has_face ρ s i t
  refine ⟨q,?_,?_⟩
  · rcases hv with rfl | rfl <;> assumption
  · exact (twoCoreArcEdge_face_coeff ρ s coeff cycle hfill i t q hqa hqb).trans hvalue

theorem twoCore_prev_ne_after (ρ : ℝ) (s : TwoCoreInput ρ)
    (i : Fin s.B) (t : ℕ) (ht : t ≤ 2) :
    (finRotate s.B).symm i ≠ (finRotate s.B)^[t] i := by
  have hB : 11 ≤ s.B := by rcases s.counts with h | h <;> omega
  intro he
  have he' := congrArg (finRotate s.B) he
  have horbit : (finRotate s.B)^[0] i = (finRotate s.B)^[t+1] i := by
    calc
      (finRotate s.B)^[0] i = i := rfl
      _ = (finRotate s.B) ((finRotate s.B).symm i) := ((finRotate s.B).apply_symm_apply i).symm
      _ = (finRotate s.B) ((finRotate s.B)^[t] i) := he'
      _ = (finRotate s.B)^[t+1] i := by rw [Function.iterate_succ_apply']
  have h := owner_rotation_injective i (a := 0) (b := t+1)
    (by omega) (by omega) horbit
  omega

theorem twoCore_after_index_ne (ρ : ℝ) (s : TwoCoreInput ρ) (i : Fin s.B)
    {a b : ℕ} (ha : a < s.B) (hb : b < s.B) (hne : a ≠ b) :
    (finRotate s.B)^[a] i ≠ (finRotate s.B)^[b] i := by
  intro he
  exact hne (owner_rotation_injective i ha hb he)

/-- The sole intermediate boundary owner of a 2-step short cap has
coefficient 1 on every actual incident face. -/
theorem twoCoreShort_mid_owner_color2 (ρ : ℝ) (s : TwoCoreInput ρ) (i : Fin s.B)
    (chord : (actualLinkSkeleton s.centers).Adj (twoCoreOwnerAfter ρ s i 0)
      (twoCoreOwnerAfter ρ s i 2)) (coeff : VoronoiFace s.centers → ZMod 2)
    (hfill : (∑ f, coeff f • actualEdgeFaceBoundary f) =
      actualWalkChain (twoCoreShortChordWalk2 ρ s i chord)) :
    ∀ f : VoronoiFace s.centers, twoCoreOwnerAfter ρ s i 1 ∈ f.val → coeff f = 1 := by
  have hB : 11 ≤ s.B := by rcases s.counts with h | h <;> omega
  have h10 := twoCoreOwnerAfter_ne ρ s i (a := 1) (b := 0) (by omega) (by omega) (by decide)
  have h12 := twoCoreOwnerAfter_ne ρ s i (a := 1) (b := 2) (by omega) (by omega) (by decide)
  have hconstant := twoCoreShortChord_site_colors2 ρ s i chord coeff hfill
    (twoCoreOwnerAfter ρ s i 1) h10 h12
  apply twoCoreArcEdge_forces_site_color ρ s coeff _ hfill i 0
    (twoCoreOwnerAfter ρ s i 1) 1 (Or.inr rfl) hconstant
  exact twoCoreShortChord_arc_edge_one2 ρ s i chord 0 (by omega)

/-- Both intermediate boundary owners of a 3-step short cap have
coefficient 1 on every actual incident face. -/
theorem twoCoreShort_mid_owner_color3 (ρ : ℝ) (s : TwoCoreInput ρ) (i : Fin s.B)
    (chord : (actualLinkSkeleton s.centers).Adj (twoCoreOwnerAfter ρ s i 0)
      (twoCoreOwnerAfter ρ s i 3)) (coeff : VoronoiFace s.centers → ZMod 2)
    (hfill : (∑ f, coeff f • actualEdgeFaceBoundary f) =
      actualWalkChain (twoCoreShortChordWalk3 ρ s i chord))
    (t : ℕ) (ht : t = 1 ∨ t = 2) :
    ∀ f : VoronoiFace s.centers, twoCoreOwnerAfter ρ s i t ∈ f.val → coeff f = 1 := by
  have hB : 11 ≤ s.B := by rcases s.counts with h | h <;> omega
  have ht0 : t ≠ 0 := by rcases ht with h | h <;> omega
  have ht3 : t ≠ 3 := by rcases ht with h | h <;> omega
  have h0 := twoCoreOwnerAfter_ne ρ s i (a := t) (b := 0) (by omega) (by omega) ht0
  have h3 := twoCoreOwnerAfter_ne ρ s i (a := t) (b := 3) (by omega) (by omega) ht3
  have hconstant := twoCoreShortChord_site_colors3 ρ s i chord coeff hfill
    (twoCoreOwnerAfter ρ s i t) h0 h3
  let prev := t-1
  have hprev : prev+1 = t := by dsimp [prev]; omega
  apply twoCoreArcEdge_forces_site_color ρ s coeff _ hfill i prev
    (twoCoreOwnerAfter ρ s i t) 1 (Or.inr (by rw [hprev])) hconstant
  exact twoCoreShortChord_arc_edge_one3 ρ s i chord prev (by dsimp [prev]; omega)

def twoCoreBoundaryEdge (ρ : ℝ) (s : TwoCoreInput ρ) (j : Fin s.B) : Sym2 (Fin 16) :=
  s(twoCoreBoundaryOwner ρ s j,twoCoreBoundaryOwner ρ s (finRotate s.B j))

theorem twoCoreBoundaryEdge_injective (ρ : ℝ) (s : TwoCoreInput ρ) :
    Function.Injective (twoCoreBoundaryEdge ρ s) := by
  classical
  have hB : 3 ≤ s.B := by rcases s.counts with h | h <;> omega
  have hnext (j : Fin s.B) : cyclicSuccessor (by omega) j = finRotate s.B j := by
    apply Fin.ext
    simpa [cyclicSuccessor] using (Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val j).symm
  intro j k h
  have hsets := congrArg Sym2.toFinset h
  simp only [twoCoreBoundaryEdge, Sym2.toFinset_mk_eq] at hsets
  apply cyclic_owner_edge_unique hB (twoCoreBoundaryOwner ρ s)
    (twoCoreBoundaryOwner_injective ρ s) j k
  simpa only [hnext] using hsets

/-- An s-boundary edge outside the two-step short arc has zero chain value. -/
theorem twoCoreShort_other_boundary_edge_zero2 (ρ : ℝ) (s : TwoCoreInput ρ)
    (i j : Fin s.B)
    (chord : (actualLinkSkeleton s.centers).Adj (twoCoreOwnerAfter ρ s i 0)
      (twoCoreOwnerAfter ρ s i 2))
    (h0 : j ≠ i) (h1 : j ≠ finRotate s.B i) :
    actualWalkChain (twoCoreShortChordWalk2 ρ s i chord) (twoCoreArcEdge ρ s j 0) = 0 := by
  classical
  obtain ⟨model⟩ := twoCore_has_boundary_owner_walk ρ s
  by_contra hn
  rcases (twoCoreShortChord_support2 ρ s i chord (twoCoreArcEdge ρ s j 0)).mp hn with he | he | he
  · apply h0
    apply twoCoreBoundaryEdge_injective ρ s
    simpa [twoCoreArcEdge,twoCoreOwnerAfter,twoCoreBoundaryEdge] using he
  · apply h1
    apply twoCoreBoundaryEdge_injective ρ s
    simpa [twoCoreArcEdge,twoCoreOwnerAfter,twoCoreBoundaryEdge,
      Function.iterate_succ_apply'] using he
  · have hbound := twoCoreArcEdge_boundary ρ s model j 0
    have he' : (twoCoreArcEdge ρ s j 0).val =
        (twoCoreShortChordEdge2 ρ s i chord).val := by
      simpa [twoCoreShortChordEdge2,Sym2.eq_swap] using he
    apply twoCoreShortChord_nonboundary2 ρ s model i chord
    rw [he'] at hbound
    exact hbound

/-- An s-boundary edge outside the three-step short arc has zero chain value. -/
theorem twoCoreShort_other_boundary_edge_zero3 (ρ : ℝ) (s : TwoCoreInput ρ)
    (i j : Fin s.B)
    (chord : (actualLinkSkeleton s.centers).Adj (twoCoreOwnerAfter ρ s i 0)
      (twoCoreOwnerAfter ρ s i 3))
    (h0 : j ≠ i) (h1 : j ≠ finRotate s.B i)
    (h2 : j ≠ finRotate s.B (finRotate s.B i)) :
    actualWalkChain (twoCoreShortChordWalk3 ρ s i chord) (twoCoreArcEdge ρ s j 0) = 0 := by
  classical
  obtain ⟨model⟩ := twoCore_has_boundary_owner_walk ρ s
  by_contra hn
  rcases (twoCoreShortChord_support3 ρ s i chord (twoCoreArcEdge ρ s j 0)).mp hn with he | he | he | he
  · apply h0
    apply twoCoreBoundaryEdge_injective ρ s
    simpa [twoCoreArcEdge,twoCoreOwnerAfter,twoCoreBoundaryEdge] using he
  · apply h1
    apply twoCoreBoundaryEdge_injective ρ s
    simpa [twoCoreArcEdge,twoCoreOwnerAfter,twoCoreBoundaryEdge,
      Function.iterate_succ_apply'] using he
  · apply h2
    apply twoCoreBoundaryEdge_injective ρ s
    simpa [twoCoreArcEdge,twoCoreOwnerAfter,twoCoreBoundaryEdge,
      Function.iterate_succ_apply'] using he
  · have hbound := twoCoreArcEdge_boundary ρ s model j 0
    have he' : (twoCoreArcEdge ρ s j 0).val =
        (twoCoreShortChordEdge3 ρ s i chord).val := by
      simpa [twoCoreShortChordEdge3,Sym2.eq_swap] using he
    apply twoCoreShortChord_nonboundary3 ρ s model i chord
    rw [he'] at hbound
    exact hbound

/-- Every boundary owner strictly on the complementary arc of a 2-step
short cap has coefficient 0 on its actual incident faces. -/
theorem twoCoreShort_long_owner_color2 (ρ : ℝ) (s : TwoCoreInput ρ)
    (i j : Fin s.B)
    (chord : (actualLinkSkeleton s.centers).Adj (twoCoreOwnerAfter ρ s i 0)
      (twoCoreOwnerAfter ρ s i 2)) (coeff : VoronoiFace s.centers → ZMod 2)
    (hfill : (∑ f, coeff f • actualEdgeFaceBoundary f) =
      actualWalkChain (twoCoreShortChordWalk2 ρ s i chord))
    (h0 : j ≠ i) (h1 : j ≠ finRotate s.B i)
    (h2 : j ≠ finRotate s.B (finRotate s.B i)) :
    ∀ f : VoronoiFace s.centers, twoCoreBoundaryOwner ρ s j ∈ f.val → coeff f = 0 := by
  have hv0 : twoCoreBoundaryOwner ρ s j ≠ twoCoreOwnerAfter ρ s i 0 := by
    intro h
    apply h0
    apply twoCoreBoundaryOwner_injective ρ s
    simpa [twoCoreOwnerAfter] using h
  have hv2 : twoCoreBoundaryOwner ρ s j ≠ twoCoreOwnerAfter ρ s i 2 := by
    intro h
    apply h2
    apply twoCoreBoundaryOwner_injective ρ s
    simpa [twoCoreOwnerAfter,Function.iterate_succ_apply'] using h
  have hconstant := twoCoreShortChord_site_colors2 ρ s i chord coeff hfill
    (twoCoreBoundaryOwner ρ s j) hv0 hv2
  apply twoCoreArcEdge_forces_site_color ρ s coeff _ hfill j 0
    (twoCoreBoundaryOwner ρ s j) 0 (Or.inl rfl) hconstant
  exact twoCoreShort_other_boundary_edge_zero2 ρ s i j chord h0 h1

/-- Every boundary owner strictly on the complementary arc of a 3-step
short cap has coefficient 0 on its actual incident faces. -/
theorem twoCoreShort_long_owner_color3 (ρ : ℝ) (s : TwoCoreInput ρ)
    (i j : Fin s.B)
    (chord : (actualLinkSkeleton s.centers).Adj (twoCoreOwnerAfter ρ s i 0)
      (twoCoreOwnerAfter ρ s i 3)) (coeff : VoronoiFace s.centers → ZMod 2)
    (hfill : (∑ f, coeff f • actualEdgeFaceBoundary f) =
      actualWalkChain (twoCoreShortChordWalk3 ρ s i chord))
    (h0 : j ≠ i) (h1 : j ≠ finRotate s.B i)
    (h2 : j ≠ finRotate s.B (finRotate s.B i))
    (h3 : j ≠ finRotate s.B (finRotate s.B (finRotate s.B i))) :
    ∀ f : VoronoiFace s.centers, twoCoreBoundaryOwner ρ s j ∈ f.val → coeff f = 0 := by
  have hv0 : twoCoreBoundaryOwner ρ s j ≠ twoCoreOwnerAfter ρ s i 0 := by
    intro h
    apply h0
    apply twoCoreBoundaryOwner_injective ρ s
    simpa [twoCoreOwnerAfter] using h
  have hv3 : twoCoreBoundaryOwner ρ s j ≠ twoCoreOwnerAfter ρ s i 3 := by
    intro h
    apply h3
    apply twoCoreBoundaryOwner_injective ρ s
    simpa [twoCoreOwnerAfter,Function.iterate_succ_apply'] using h
  have hconstant := twoCoreShortChord_site_colors3 ρ s i chord coeff hfill
    (twoCoreBoundaryOwner ρ s j) hv0 hv3
  apply twoCoreArcEdge_forces_site_color ρ s coeff _ hfill j 0
    (twoCoreBoundaryOwner ρ s j) 0 (Or.inl rfl) hconstant
  exact twoCoreShort_other_boundary_edge_zero3 ρ s i j chord h0 h1 h2

/-- Each endpoint of a 2-step BB chord is incident to an actual face of
each color.  Endpoints are therefore not assigned to just one side. -/
theorem twoCoreShort_endpoints_both_colors2 (ρ : ℝ) (s : TwoCoreInput ρ)
    (i : Fin s.B)
    (chord : (actualLinkSkeleton s.centers).Adj (twoCoreOwnerAfter ρ s i 0)
      (twoCoreOwnerAfter ρ s i 2)) (coeff : VoronoiFace s.centers → ZMod 2)
    (hfill : (∑ f, coeff f • actualEdgeFaceBoundary f) =
      actualWalkChain (twoCoreShortChordWalk2 ρ s i chord)) :
    ∀ v : Fin 16, v = twoCoreOwnerAfter ρ s i 0 ∨ v = twoCoreOwnerAfter ρ s i 2 →
      (∃ f : VoronoiFace s.centers, v ∈ f.val ∧ coeff f = 1) ∧
      (∃ f : VoronoiFace s.centers, v ∈ f.val ∧ coeff f = 0) := by
  have hB : 11 ≤ s.B := by rcases s.counts with h | h <;> omega
  intro v hv
  rcases hv with rfl | rfl
  · let prev := (finRotate s.B).symm i
    have hp0 : prev ≠ i := by simpa [prev] using twoCore_prev_ne_after ρ s i 0 (by omega)
    have hp1 : prev ≠ finRotate s.B i := by simpa [prev] using twoCore_prev_ne_after ρ s i 1 (by omega)
    constructor
    · exact twoCoreArcEdge_has_face_of_color ρ s coeff _ hfill i 0
        (twoCoreOwnerAfter ρ s i 0) 1 (Or.inl rfl)
        (twoCoreShortChord_arc_edge_one2 ρ s i chord 0 (by omega))
    · apply twoCoreArcEdge_has_face_of_color ρ s coeff _ hfill prev 0
        (twoCoreOwnerAfter ρ s i 0) 0 (Or.inr ?_)
        (twoCoreShort_other_boundary_edge_zero2 ρ s i prev chord hp0 hp1)
      change twoCoreBoundaryOwner ρ s i =
        twoCoreBoundaryOwner ρ s ((finRotate s.B) ((finRotate s.B).symm i))
      rw [(finRotate s.B).apply_symm_apply]
  · let j := (finRotate s.B)^[2] i
    have hj0 : j ≠ i := by
      simpa [j] using twoCore_after_index_ne ρ s i (a := 2) (b := 0) (by omega) (by omega) (by decide)
    have hj1 : j ≠ finRotate s.B i := by
      simpa [j] using twoCore_after_index_ne ρ s i (a := 2) (b := 1) (by omega) (by omega) (by decide)
    constructor
    · exact twoCoreArcEdge_has_face_of_color ρ s coeff _ hfill i 1
        (twoCoreOwnerAfter ρ s i 2) 1 (Or.inr rfl)
        (twoCoreShortChord_arc_edge_one2 ρ s i chord 1 (by omega))
    · apply twoCoreArcEdge_has_face_of_color ρ s coeff _ hfill j 0
        (twoCoreOwnerAfter ρ s i 2) 0 (Or.inl ?_)
        (twoCoreShort_other_boundary_edge_zero2 ρ s i j chord hj0 hj1)
      rfl

/-- Each endpoint of a 3-step BB chord is incident to an actual face of
each color.  Endpoints are therefore not assigned to just one side. -/
theorem twoCoreShort_endpoints_both_colors3 (ρ : ℝ) (s : TwoCoreInput ρ)
    (i : Fin s.B)
    (chord : (actualLinkSkeleton s.centers).Adj (twoCoreOwnerAfter ρ s i 0)
      (twoCoreOwnerAfter ρ s i 3)) (coeff : VoronoiFace s.centers → ZMod 2)
    (hfill : (∑ f, coeff f • actualEdgeFaceBoundary f) =
      actualWalkChain (twoCoreShortChordWalk3 ρ s i chord)) :
    ∀ v : Fin 16, v = twoCoreOwnerAfter ρ s i 0 ∨ v = twoCoreOwnerAfter ρ s i 3 →
      (∃ f : VoronoiFace s.centers, v ∈ f.val ∧ coeff f = 1) ∧
      (∃ f : VoronoiFace s.centers, v ∈ f.val ∧ coeff f = 0) := by
  have hB : 11 ≤ s.B := by rcases s.counts with h | h <;> omega
  intro v hv
  rcases hv with rfl | rfl
  · let prev := (finRotate s.B).symm i
    have hp0 : prev ≠ i := by simpa [prev] using twoCore_prev_ne_after ρ s i 0 (by omega)
    have hp1 : prev ≠ finRotate s.B i := by simpa [prev] using twoCore_prev_ne_after ρ s i 1 (by omega)
    have hp2 : prev ≠ finRotate s.B (finRotate s.B i) := by
      simpa [prev, Function.iterate_succ_apply'] using twoCore_prev_ne_after ρ s i 2 (by omega)
    constructor
    · exact twoCoreArcEdge_has_face_of_color ρ s coeff _ hfill i 0
        (twoCoreOwnerAfter ρ s i 0) 1 (Or.inl rfl)
        (twoCoreShortChord_arc_edge_one3 ρ s i chord 0 (by omega))
    · apply twoCoreArcEdge_has_face_of_color ρ s coeff _ hfill prev 0
        (twoCoreOwnerAfter ρ s i 0) 0 (Or.inr ?_)
        (twoCoreShort_other_boundary_edge_zero3 ρ s i prev chord hp0 hp1 hp2)
      change twoCoreBoundaryOwner ρ s i =
        twoCoreBoundaryOwner ρ s ((finRotate s.B) ((finRotate s.B).symm i))
      rw [(finRotate s.B).apply_symm_apply]
  · let j := (finRotate s.B)^[3] i
    have hj0 : j ≠ i := by
      simpa [j] using twoCore_after_index_ne ρ s i (a := 3) (b := 0) (by omega) (by omega) (by decide)
    have hj1 : j ≠ finRotate s.B i := by
      simpa [j] using twoCore_after_index_ne ρ s i (a := 3) (b := 1) (by omega) (by omega) (by decide)
    have hj2 : j ≠ finRotate s.B (finRotate s.B i) := by
      simpa [j, Function.iterate_succ_apply'] using twoCore_after_index_ne ρ s i
        (a := 3) (b := 2) (by omega) (by omega) (by decide)
    constructor
    · exact twoCoreArcEdge_has_face_of_color ρ s coeff _ hfill i 2
        (twoCoreOwnerAfter ρ s i 3) 1 (Or.inr rfl)
        (twoCoreShortChord_arc_edge_one3 ρ s i chord 2 (by omega))
    · apply twoCoreArcEdge_has_face_of_color ρ s coeff _ hfill j 0
        (twoCoreOwnerAfter ρ s i 3) 0 (Or.inl ?_)
        (twoCoreShort_other_boundary_edge_zero3 ρ s i j chord hj0 hj1 hj2)
      rfl

/-- Adjacent short-ear middle owners cannot both have their corresponding
actual BB chords: the second chord would join opposite sides of the first. -/
theorem twoCore_adjacent_short_chords_impossible (ρ : ℝ) (s : TwoCoreInput ρ)
    (i : Fin s.B)
    (chord : (actualLinkSkeleton s.centers).Adj (twoCoreOwnerAfter ρ s i 0)
      (twoCoreOwnerAfter ρ s i 2)) :
    ¬ (actualLinkSkeleton s.centers).Adj (twoCoreOwnerAfter ρ s i 1)
      (twoCoreOwnerAfter ρ s i 3) := by
  intro hcross
  obtain ⟨coeff,hfill,_⟩ := twoCoreShortChord_filling2 ρ s i chord
  obtain ⟨model⟩ := twoCore_has_boundary_owner_walk ρ s
  obtain ⟨f,hf1,hf3⟩ := model.actualLink_edge_has_face s.general_position.no_three
    s.general_position.no_four s.general_position.no_boundary_triple _ _ hcross
  have hf1' : twoCoreOwnerAfter ρ s i 1 ∈ f.val := by
    simpa only [f.linkTriangle_vertices] using hf1
  have hf3' : twoCoreOwnerAfter ρ s i 3 ∈ f.val := by
    simpa only [f.linkTriangle_vertices] using hf3
  have hB : 11 ≤ s.B := by rcases s.counts with h | h <;> omega
  let j := (finRotate s.B)^[3] i
  have hj0 : j ≠ i := by
    simpa [j] using twoCore_after_index_ne ρ s i (a := 3) (b := 0) (by omega) (by omega) (by decide)
  have hj1 : j ≠ finRotate s.B i := by
    simpa [j] using twoCore_after_index_ne ρ s i (a := 3) (b := 1) (by omega) (by omega) (by decide)
  have hj2 : j ≠ finRotate s.B (finRotate s.B i) := by
    simpa [j, Function.iterate_succ_apply'] using twoCore_after_index_ne ρ s i
      (a := 3) (b := 2) (by omega) (by omega) (by decide)
  have hone := twoCoreShort_mid_owner_color2 ρ s i chord coeff hfill f hf1'
  have hzero := twoCoreShort_long_owner_color2 ρ s i j chord coeff hfill hj0 hj1 hj2 f
    (by simpa [j,twoCoreOwnerAfter] using hf3')
  rw [hone] at hzero
  norm_num at hzero

end
end DiskCovering.N16.Lower.Classification
