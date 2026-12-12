module

public import DiskCovering.N16.Lower.Classification.InnerFanFiniteBridge

@[expose] public section

/-! The finite fan theorem applies to the original Voronoi faces. -/

namespace DiskCovering.N16.Lower.Classification
open Geometry.Basic (BoundaryCircumcenter FourPointCocircular length sqNorm)
open Geometry.UnitDiskVoronoi (VoronoiCell)

open DiskCovering.N16.Root

open DiskCovering.N16.Lower.Classification.Model

/-- A finite fan on an injectively enumerated set of inner sites is exactly
the same family as the original inner Voronoi faces. -/
theorem actualInner_fan_of_isFan {m n t : ℕ} {centers : Fin m → Point}
    (hn : 3 ≤ n) (site : Fin n → Fin m) (hsite : Function.Injective site)
    (hcover : ∀ v, (¬ ∃ q, sqNorm q = 1 ∧ VoronoiCell centers v q) →
      ∃ i, site i = v)
    (slots : Fin t → Geometry.FiniteComplex.FiniteTriangleFan.Triangle n)
    (hslots : ∀ s : Finset (Fin n), s.card = 3 →
      ∃! j, Geometry.FiniteComplex.FiniteTriangleFan.vertices (slots j) = s)
    (hfan : Geometry.FiniteComplex.FiniteTriangleFan.IsFan slots (actualInnerFaceState centers site slots)) :
    ∃ pivot : Fin n, ∀ s : Finset (Fin m),
      (∃ f : VoronoiFace centers, f ∈ innerVoronoiFaces centers ∧ f.val = s) ↔
        ∃ k : Fin (n - 2),
        s = {site pivot, site ((finRotate n)^[k.val + 1] pivot),
          site ((finRotate n)^[k.val + 2] pivot)} := by
  classical
  obtain ⟨pivot, hfan⟩ := hfan
  refine ⟨pivot, ?_⟩
  intro s
  constructor
  · rintro ⟨f, hf, rfl⟩
    obtain ⟨j, hj, _⟩ := inner_face_unique_slot site hsite hcover slots hslots f hf
    have hs : actualInnerFaceState centers site slots j ≠ 0 :=
      (actualInnerFaceState_present centers site slots j).mpr ⟨f, hf, hj⟩
    obtain ⟨k, hk⟩ := (hfan j).mp hs
    refine ⟨k, ?_⟩
    rw [hj, hk]
    simp
  · rintro ⟨k, hs⟩
    let i0 : Fin n := ⟨0, by omega⟩
    let i1 : Fin n := ⟨k.val + 1, by have := k.isLt; omega⟩
    let i2 : Fin n := ⟨k.val + 2, by have := k.isLt; omega⟩
    have h01 : i0 ≠ i1 := by
      intro h
      have hv := congrArg Fin.val h
      dsimp [i0, i1] at hv
      omega
    have h02 : i0 ≠ i2 := by
      intro h
      have hv := congrArg Fin.val h
      dsimp [i0, i2] at hv
      omega
    have h12 : i1 ≠ i2 := by
      intro h
      have hv := congrArg Fin.val h
      dsimp [i1, i2] at hv
      omega
    have hp0 : finCycle pivot i0 = pivot := by
      simpa [i0] using finCycle_eq_cycle_iteration pivot i0
    have hp1 : finCycle pivot i1 = (finRotate n)^[k.val + 1] pivot := by
      simpa [i1] using finCycle_eq_cycle_iteration pivot i1
    have hp2 : finCycle pivot i2 = (finRotate n)^[k.val + 2] pivot := by
      simpa [i2] using finCycle_eq_cycle_iteration pivot i2
    have hp01 : pivot ≠ (finRotate n)^[k.val + 1] pivot := by
      intro h
      apply h01
      apply (finCycle pivot).injective
      exact hp0.trans (h.trans hp1.symm)
    have hp02 : pivot ≠ (finRotate n)^[k.val + 2] pivot := by
      intro h
      apply h02
      apply (finCycle pivot).injective
      exact hp0.trans (h.trans hp2.symm)
    have hp12 : (finRotate n)^[k.val + 1] pivot ≠
        (finRotate n)^[k.val + 2] pivot := by
      intro h
      apply h12
      apply (finCycle pivot).injective
      exact hp1.trans (h.trans hp2.symm)
    let tri : Finset (Fin n) := {pivot, (finRotate n)^[k.val + 1] pivot,
      (finRotate n)^[k.val + 2] pivot}
    have hcard : tri.card = 3 := by
      dsimp only [tri]
      have hfirst : pivot ∉ ({(finRotate n)^[k.val + 1] pivot,
          (finRotate n)^[k.val + 2] pivot} : Finset (Fin n)) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hp01, hp02⟩
      have hsecond : (finRotate n)^[k.val + 1] pivot ∉
          ({(finRotate n)^[k.val + 2] pivot} : Finset (Fin n)) := by
        simpa only [Finset.mem_singleton] using hp12
      rw [Finset.card_insert_of_notMem hfirst, Finset.card_insert_of_notMem hsecond,
        Finset.card_singleton]
    obtain ⟨j, hj, _⟩ := hslots tri hcard
    have hjpresent : actualInnerFaceState centers site slots j ≠ 0 := by
      apply (hfan j).mpr
      exact ⟨k, hj⟩
    obtain ⟨g, hg, hval⟩ :=
      (actualInnerFaceState_present centers site slots j).mp hjpresent
    refine ⟨g, hg, ?_⟩
    rw [hval, hj]
    simpa [tri] using hs.symm

/-- The selected actual inner boundary cycle supplies all ring edges to the
four/five-site finite gate; its output names the original Voronoi faces. -/
theorem actualInner_cycle_fan {m : ℕ} {centers : Fin m → Point}
    (hinj : Function.Injective centers)
    (hnoThree : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      SitePerturbationCurve.orientation (centers i) (centers j) (centers k) ≠ 0)
    (hnoFour : ∀ i j k l, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      ¬ FourPointCocircular (centers i) (centers j) (centers k) (centers l))
    (hnoBoundary : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      ¬ BoundaryCircumcenter (centers i) (centers j) (centers k))
    (c : Geometry.FiniteComplex.FiniteDirectedCycles.SimpleCycle
      (actualDirectedBoundary (innerVoronoiFaces centers)))
    (hcover : ∀ v, (¬ ∃ q, sqNorm q = 1 ∧ VoronoiCell centers v q) →
      ∃ i, c.vertex i = v)
    (hlen : c.length = 4 ∨ c.length = 5) :
    ∃ pivot : Fin c.length, ∀ s : Finset (Fin m),
      (∃ f : VoronoiFace centers, f ∈ innerVoronoiFaces centers ∧ f.val = s) ↔
        ∃ k : Fin (c.length - 2),
        s = {c.vertex pivot, c.vertex ((finRotate c.length)^[k.val + 1] pivot),
          c.vertex ((finRotate c.length)^[k.val + 2] pivot)} := by
  rcases c with ⟨n, hn, site, hsite, hedges⟩
  dsimp only at hcover hlen ⊢
  rcases hlen with h4 | h5
  · subst n
    have hr := actualInner_ringInput hinj hnoThree hnoFour hnoBoundary
      site hsite hcover Geometry.FiniteComplex.FiniteTriangleFan.triangles4 Geometry.FiniteComplex.FiniteTriangleFan.triangles4_slots
      Geometry.FiniteComplex.FiniteTriangleFan.triangles4_frame_edge_match hedges
    exact actualInner_fan_of_isFan (by decide) site hsite hcover
      Geometry.FiniteComplex.FiniteTriangleFan.triangles4 Geometry.FiniteComplex.FiniteTriangleFan.triangles4_slots
      (Geometry.FiniteComplex.FiniteTriangleFan.ringInput4_isFan _ hr)
  · subst n
    have hr := actualInner_ringInput hinj hnoThree hnoFour hnoBoundary
      site hsite hcover Geometry.FiniteComplex.FiniteTriangleFan.triangles5 Geometry.FiniteComplex.FiniteTriangleFan.triangles5_slots
      Geometry.FiniteComplex.FiniteTriangleFan.triangles5_frame_edge_match hedges
    exact actualInner_fan_of_isFan (by decide) site hsite hcover
      Geometry.FiniteComplex.FiniteTriangleFan.triangles5 Geometry.FiniteComplex.FiniteTriangleFan.triangles5_slots
      (Geometry.FiniteComplex.FiniteTriangleFan.ringInput5_isFan _ hr)

end DiskCovering.N16.Lower.Classification
