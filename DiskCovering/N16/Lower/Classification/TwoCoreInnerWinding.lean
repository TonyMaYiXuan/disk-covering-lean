module

public import DiskCovering.N16.Lower.Classification.InnerBoundaryWinding
public import DiskCovering.N16.Lower.Classification.CommonAnchor
public import DiskCovering.N16.Lower.Classification.CanonicalFaceBinding

@[expose] public section

/-! Recover the nonzero actual III-face boundary from the same two-core input. -/

namespace DiskCovering.N16.Lower.Classification
open Geometry.Basic (BoundaryCircumcenter FourPointCocircular sqNorm)
open Geometry.Circle (CircularCap)
open Geometry.UnitDiskVoronoi (VoronoiCell irredundant_cell_contains_cap unitBoundaryCells)

open DiskCovering.N16.Root

open DiskCovering
open Root
open DiskCovering.N16.Lower.Classification.Model
open scoped BigOperators

noncomputable section

/-- The actual boundary owners are exactly the first `s.B` actual sites. -/
theorem twoCore_boundary_cells_card (ρ : ℝ) (s : TwoCoreInput ρ) :
    (unitBoundaryCells s.centers).card = s.B := by
  classical
  let e : Fin s.B → Fin 16 := fun i => ⟨i.val, lt_of_lt_of_le i.isLt s.boundary_le⟩
  have he : Function.Injective e := by
    intro i j h
    apply Fin.ext
    exact congrArg (fun x : Fin 16 => x.val) h
  have hcells : unitBoundaryCells s.centers = Finset.univ.image e := by
    ext i
    simp only [unitBoundaryCells, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_image]
    rw [s.boundary_owners]
    constructor
    · intro hi
      exact ⟨⟨i.val,hi⟩, Fin.ext rfl⟩
    · rintro ⟨j, hj⟩
      rw [←hj]
      exact j.isLt
  rw [hcells, Finset.card_image_of_injective _ he]
  simp

/-- Reconstruct an owner walk on the very same normalized `s.centers`; this
uses the original cover and irredundancy, not another normalized subcover. -/
theorem twoCore_has_boundary_owner_walk (ρ : ℝ) (s : TwoCoreInput ρ) :
    Nonempty (CyclicBoundaryOwnerWalk 16 ρ s.centers) := by
  have hcard := twoCore_boundary_cells_card ρ s
  have hLower : 11 ≤ (unitBoundaryCells s.centers).card := by
    rw [hcard]
    rcases s.counts with h | h <;> omega
  have hUpper : (unitBoundaryCells s.centers).card ≤ 15 := by
    rw [hcard]
    rcases s.counts with h | h <;> omega
  have hr := twoCore_radius_le_sharp ρ s
  have hsmall : ρ^2 < 1 := by nlinarith [s.radius_nonneg]
  have hnoReturn : ∀ i a b, sqNorm a = 1 → sqNorm b = 1 →
      VoronoiCell s.centers i a → VoronoiCell s.centers i b →
      ∀ x, CircularCap a b x → VoronoiCell s.centers i x := by
    intro i a b ha hb hai hbi x hx
    exact irredundant_cell_contains_cap s.cover s.private_points s.normalized
      hsmall i a b ha hb hai hbi x hx
  exact normalized_cover_has_cyclic_boundary_owner_walk s.centers (by decide) (by decide)
    s.cover s.radius_lt s.private_points s.normalized s.general_position.distinct
    hLower hUpper hnoReturn

/-- The uncancelled boundary of the actual internal face set has nonzero
angular weight. Both the face set and centers are those of the given input. -/
theorem twoCore_inner_boundary_angle_nonzero (ρ : ℝ) (s : TwoCoreInput ρ) :
    (∑ e ∈ actualDirectedBoundary (innerVoronoiFaces s.centers),
      boundaryAngleWeight s.centers e) ≠ 0 := by
  obtain ⟨model⟩ := twoCore_has_boundary_owner_walk ρ s
  have hsmall : 3*ρ < 1 := by
    have hr := twoCore_radius_le_sharp ρ s
    nlinarith
  exact model.inner_boundary_angle_nonzero s.general_position.no_three
    s.general_position.no_four s.general_position.no_boundary_triple hsmall

/-- A real face is internal exactly when its actual three sites are not
boundary owners; this uses the input's owner identity, not a new relabeling. -/
theorem twoCore_internal_row_iff (ρ : ℝ) (s : TwoCoreInput ρ) (f : Face)
    (hf : ActualFace s.centers f) :
    internalFace s.B f = true ↔
      ∀ i ∈ rowSites f, ¬ ∃ q, sqNorm q = 1 ∧ VoronoiCell s.centers i q := by
  classical
  have hb := actualFace_bounds hf
  have h0 : f.1 < 16 := by omega
  have h1 : f.2.1 < 16 := by omega
  have h2 : f.2.2 < 16 := hb.2.2
  have hsite (i : Fin 16) : i ∈ rowSites f ↔ i.val ∈ faceVertices f :=
    rowSites_mem_iff f h0 h1 h2 i
  constructor
  · intro hrow i hi hcontact
    have hbnd : s.B ≤ f.1 ∧ s.B ≤ f.2.1 ∧ s.B ≤ f.2.2 := by
      simpa [internalFace] using hrow
    have hmem : i.val = f.1 ∨ i.val = f.2.1 ∨ i.val = f.2.2 := by
      simpa [faceVertices] using (hsite i).mp hi
    have hlt := (s.boundary_owners i).mp hcontact
    omega
  · intro hinner
    have hbound (i : Fin 16) (hi : i ∈ rowSites f) : s.B ≤ i.val := by
      by_contra hn
      exact hinner i hi ((s.boundary_owners i).mpr (by omega))
    let a : Fin 16 := ⟨f.1,h0⟩
    let b : Fin 16 := ⟨f.2.1,h1⟩
    let c : Fin 16 := ⟨f.2.2,h2⟩
    have ha : a ∈ rowSites f := (hsite a).mpr (by simp [faceVertices,a])
    have hb' : b ∈ rowSites f := (hsite b).mpr (by simp [faceVertices,b])
    have hc : c ∈ rowSites f := (hsite c).mpr (by simp [faceVertices,c])
    have hbounds : s.B ≤ f.1 ∧ s.B ≤ f.2.1 ∧ s.B ≤ f.2.2 :=
      ⟨hbound a ha, hbound b hb', hbound c hc⟩
    simpa [internalFace] using hbounds

/-- `s.faces` and the geometric internal Voronoi face set have identical
site sets; the particular face witness remains the original input witness. -/
theorem twoCore_internal_faces_are_actual (ρ : ℝ) (s : TwoCoreInput ρ) :
    ((s.faces.filter (internalFace s.B)).map faceVertices).toFinset =
      (innerVoronoiFaces s.centers).image (fun f => f.val.image Fin.val) := by
  classical
  have hnoThree : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      SitePerturbationCurve.orientation (s.centers i) (s.centers j) (s.centers k) ≠ 0 :=
    s.general_position.no_three
  ext vertices
  constructor
  · intro hv
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
    obtain ⟨hf,hinner⟩ := List.mem_filter.mp hf
    have hactual := (s.faces_complete f).mp hf
    have hb := actualFace_bounds hactual
    let g : VoronoiFace s.centers := ⟨rowSites f, actualFace_sites_mem hactual⟩
    have hg : g ∈ innerVoronoiFaces s.centers := by
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_univ _, (twoCore_internal_row_iff ρ s f hactual).mp hinner⟩
    refine Finset.mem_image.mpr ⟨g,hg,?_⟩
    change (rowSites f).image Fin.val = faceVertices f
    exact rowSites_values f (by omega) (by omega) hb.2.2
  · intro hv
    obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp hv
    have hinner : ∀ i ∈ g.val, ¬ ∃ q, sqNorm q = 1 ∧ VoronoiCell s.centers i q :=
      (Finset.mem_filter.mp hg).2
    have hrow : g.val ∈ (canonicalFaces s.centers).toFinset.image rowSites := by
      rw [canonicalFaces_to_voronoi hnoThree]
      exact g.prop
    obtain ⟨f,hf,hfs⟩ := Finset.mem_image.mp hrow
    have hf' := (canonicalFaces_complete s.centers f).mp (List.mem_toFinset.mp hf)
    have hb := actualFace_bounds hf'
    have hint : internalFace s.B f = true := by
      apply (twoCore_internal_row_iff ρ s f hf').mpr
      simpa [hfs] using hinner
    apply List.mem_toFinset.mpr
    apply List.mem_map.mpr
    refine ⟨f,List.mem_filter.mpr ⟨(s.faces_complete f).mpr hf',hint⟩,?_⟩
    have hv := rowSites_values f (by omega) (by omega) hb.2.2
    rw [hfs] at hv
    exact hv.symm

/-- The III-face set used by the actual winding theorem is exactly the
four/five-point core fan of the input, with its original site identities. -/
theorem twoCore_actual_inner_fan (ρ : ℝ) (s : TwoCoreInput ρ) :
    let v := fun j : ℕ => (s.inner_order ⟨j % s.I, Nat.mod_lt _ s.inner_pos⟩).val.val
    (innerVoronoiFaces s.centers).image (fun f => f.val.image Fin.val) =
      if s.I = 4 then
        ({ {v 0, v 1, v 2}, {v 0, v 2, v 3} } : Finset (Finset ℕ))
      else
        ({ {v 0, v 1, v 2}, {v 0, v 2, v 3}, {v 0, v 3, v 4} } : Finset (Finset ℕ)) := by
  rw [← twoCore_internal_faces_are_actual ρ s]
  exact s.core_fan

/-- A signed coefficient of one is an actual surviving directed face edge.
The two possible directions are counted in the same real face family. -/
theorem actualBoundary_of_signed_one {m : ℕ} {centers : Fin m → Point}
    (hinj : Function.Injective centers)
    (hnoThree : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      SitePerturbationCurve.orientation (centers i) (centers j) (centers k) ≠ 0)
    (hnoFour : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      ¬ FourPointCocircular (centers i) (centers j) (centers k) (centers l))
    (hnoBoundary : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      ¬ BoundaryCircumcenter (centers i) (centers j) (centers k))
    (faces : Finset (VoronoiFace centers)) (u v : Fin m)
    (hone : (∑ f ∈ faces, ((if (u,v) ∈ f.positiveEdges then (1 : ℤ) else 0) -
      (if (v,u) ∈ f.positiveEdges then 1 else 0))) = 1) :
    (u,v) ∈ actualDirectedBoundary faces := by
  classical
  let p := faces.filter (fun f => (u,v) ∈ f.positiveEdges)
  let q := faces.filter (fun f => (v,u) ∈ f.positiveEdges)
  have hp : p.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro f hf g hg
    exact positive_actual_edge_unique hinj hnoThree hnoFour hnoBoundary f g (u,v)
      (Finset.mem_filter.mp hf).2 (Finset.mem_filter.mp hg).2
  have hq : q.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro f hf g hg
    exact positive_actual_edge_unique hinj hnoThree hnoFour hnoBoundary f g (v,u)
      (Finset.mem_filter.mp hf).2 (Finset.mem_filter.mp hg).2
  have hpsum : (∑ f ∈ faces, if (u,v) ∈ f.positiveEdges then (1 : ℤ) else 0) =
      (p.card : ℤ) := by simp [p]
  have hqsum : (∑ f ∈ faces, if (v,u) ∈ f.positiveEdges then (1 : ℤ) else 0) =
      (q.card : ℤ) := by simp [q]
  simp only [Finset.sum_sub_distrib, hpsum, hqsum] at hone
  have hp' : (p.card : ℤ) ≤ 1 := by exact_mod_cast hp
  have hq' : (q.card : ℤ) ≤ 1 := by exact_mod_cast hq
  have hp1 : p.card = 1 := by omega
  have hq0 : q.card = 0 := by omega
  obtain ⟨f,hf⟩ := Finset.card_pos.mp (by omega : 0 < p.card)
  have hf' := Finset.mem_filter.mp hf
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_biUnion.mpr ⟨f,hf'.1,hf'.2⟩, ?_⟩
  intro hrev
  obtain ⟨g,hg,hge⟩ := Finset.mem_biUnion.mp hrev
  have hgq : g ∈ q := Finset.mem_filter.mpr ⟨hg,hge⟩
  rw [Finset.card_eq_zero.mp hq0] at hgq
  simp at hgq

/-- A size-specific view of the input's exact internal-site equivalence. -/
def twoCoreInnerSite (ρ : ℝ) (s : TwoCoreInput ρ) (n : ℕ) (hn : n = s.I) :
    Fin n → Fin 16 := fun i => (s.inner_order (Fin.cast hn i)).val

theorem twoCoreInnerSite_injective (ρ : ℝ) (s : TwoCoreInput ρ) (n : ℕ) (hn : n = s.I) :
    Function.Injective (twoCoreInnerSite ρ s n hn) := by
  intro i j h
  have hs : s.inner_order (Fin.cast hn i) = s.inner_order (Fin.cast hn j) :=
    Subtype.ext h
  exact Fin.cast_injective hn (s.inner_order.injective hs)

theorem twoCoreInnerSite_covers (ρ : ℝ) (s : TwoCoreInput ρ) (n : ℕ) (hn : n = s.I)
    (v : Fin 16) (hinner : ¬ ∃ q, sqNorm q = 1 ∧ VoronoiCell s.centers v q) :
    ∃ i, twoCoreInnerSite ρ s n hn i = v := by
  have hv : s.B ≤ v.val := by
    by_contra h
    exact hinner ((s.boundary_owners v).mpr (by omega))
  let t : {j : Fin 16 // s.B ≤ j.val} := ⟨v,hv⟩
  let j := s.inner_order.symm t
  refine ⟨Fin.cast hn.symm j, ?_⟩
  simp [twoCoreInnerSite, j, t]

/-- The fan is also equal as actual `Fin 16` site sets, so subsequent
oriented-edge arguments can refer to the same geometric faces directly. -/
theorem twoCore_inner_sites_fan (ρ : ℝ) (s : TwoCoreInput ρ) (n : ℕ) (hn : n = s.I)
    (hnpos : 0 < n) :
    let site := twoCoreInnerSite ρ s n hn
    let v := fun j : ℕ => site ⟨j % n, Nat.mod_lt _ hnpos⟩
    (innerVoronoiFaces s.centers).image Subtype.val =
      if n = 4 then
        ({ {v 0, v 1, v 2}, {v 0, v 2, v 3} } : Finset (Finset (Fin 16)))
      else
        ({ {v 0, v 1, v 2}, {v 0, v 2, v 3}, {v 0, v 3, v 4} } : Finset (Finset (Fin 16))) := by
  classical
  subst n
  apply Finset.image_injective (Finset.image_injective Fin.val_injective)
  simp only [apply_ite, Finset.image_image, Finset.image_insert, Finset.image_singleton,
    Function.comp_def]
  have h := twoCore_actual_inner_fan ρ s
  dsimp only at h ⊢
  by_cases hs : s.I = 4
  · simp only [ite_eq_left hs] at h ⊢
    simpa [twoCoreInnerSite] using h
  · simp only [ite_eq_right hs] at h ⊢
    simpa [twoCoreInnerSite] using h

end
end DiskCovering.N16.Lower.Classification
