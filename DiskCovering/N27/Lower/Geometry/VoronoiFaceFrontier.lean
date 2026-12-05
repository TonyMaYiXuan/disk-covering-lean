module

public import DiskCovering.Geometry.Basic.PlanePointAvoidance

@[expose] public section

/-!
The complete frontier of a finite union of original positive triangles is
contained in the union of its uncancelled edges.  The finitely many vertex
exceptions in `triangleUnion_frontier_edge` are removed by planar finite
line avoidance; no winding or Jordan assumption enters the conclusion.
-/

namespace DiskCovering.VoronoiFaceFrontier

open UnitDiskVoronoi PlaneTriangleTopology VoronoiFaceOrientation FiniteBoundaryIntegral RadialNormalization
open scoped Classical
noncomputable section

def edgeTrace {m : ℕ} (centers : Fin m → Point)
    (edges : Finset (Fin m × Fin m)) : Set Point :=
  {p | ∃ e ∈ edges, ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ p = blend t (centers e.1) (centers e.2)}

theorem edgeTrace_isCompact {m : ℕ} (centers : Fin m → Point)
    (edges : Finset (Fin m × Fin m)) : IsCompact (edgeTrace centers edges) := by
  induction edges using Finset.induction_on with
  | empty => simp [edgeTrace]
  | @insert e edges he ih =>
    have heq : edgeTrace centers (insert e edges) =
        (fun t : ℝ => blend t (centers e.1) (centers e.2)) '' Set.Icc 0 1 ∪
          edgeTrace centers edges := by
      ext p
      constructor
      · rintro ⟨f,hf,t,ht,ht1,hp⟩
        rcases Finset.mem_insert.mp hf with rfl | hf
        · exact Or.inl ⟨t,⟨ht,ht1⟩,hp.symm⟩
        · exact Or.inr ⟨f,hf,t,ht,ht1,hp⟩
      · rintro (⟨t,ht,hp⟩ | ⟨f,hf,t,ht,ht1,hp⟩)
        · exact ⟨e,Finset.mem_insert_self _ _,t,ht.1,ht.2,hp.symm⟩
        · exact ⟨f,Finset.mem_insert_of_mem hf,t,ht,ht1,hp⟩
    rw [heq]
    exact (isCompact_Icc.image (by fun_prop [blend])).union ih

theorem triangleUnion_meets_interior_open {m : ℕ} {centers : Fin m → Point}
    {r : ℝ} (h : NormalizedCover centers r)
    (faces : Finset (VoronoiFace centers)) {V : Set Point} (hV : IsOpen V)
    {p : Point} (hpV : p ∈ V) (hp : p ∈ triangleUnion faces) :
    (interior (triangleUnion faces) ∩ V).Nonempty := by
  obtain ⟨f,hf,hpf⟩ := hp
  have harea : 0 < orient (centers ((positiveTriangle f).a)) (centers (positiveTriangle f).b)
      (centers (positiveTriangle f).c) := positiveTriangle_positive h f
  obtain ⟨q,hq,hqV⟩ := strictTriangle_meets_open harea hV hpV hpf
  exact ⟨q,strict_mem_interior harea (fun _ h => ⟨f,hf,h⟩) hq,hqV⟩

/-- Full frontier inclusion, including original sites.  All geometric
objects in this theorem use the original finite face family. -/
theorem triangleUnion_frontier_subset_trace {m : ℕ} {centers : Fin m → Point}
    {r : ℝ} (h : NormalizedCover centers r)
    (hunit : ∀ i, inUnitDisk (centers i)) (faces : Finset (VoronoiFace centers)) :
    frontier (triangleUnion faces) ⊆ edgeTrace centers (boundaryEdges faces (fun f => directedEdges (positiveTriangle f))) := by
  let K := triangleUnion faces
  let S := edgeTrace centers (boundaryEdges faces (fun f => directedEdges (positiveTriangle f)))
  have hK : IsClosed K := (triangleUnion_isCompact h hunit faces).isClosed
  have hS : IsClosed S := (edgeTrace_isCompact centers _).isClosed
  intro p hp
  by_contra hpS
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp hS.isOpen_compl p hpS
  let D : Set Point := Set.Ioo (p.1-ε) (p.1+ε) ×ˢ Set.Ioo (p.2-ε) (p.2+ε)
  have hD : IsOpen D := isOpen_Ioo.prod isOpen_Ioo
  have hpD : p ∈ D := by
    change (p.1-ε < p.1 ∧ p.1 < p.1+ε) ∧ (p.2-ε < p.2 ∧ p.2 < p.2+ε)
    exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩
  have hDsub : D ⊆ Sᶜ := by
    intro q hq
    apply hball
    change dist q p < ε
    rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq,max_lt_iff]
    exact ⟨abs_lt.mpr ⟨by linarith [hq.1.1],by linarith [hq.1.2]⟩,
      abs_lt.mpr ⟨by linarith [hq.2.1],by linarith [hq.2.2]⟩⟩
  have hblend : ∀ x ∈ D, ∀ y ∈ D, ∀ t : ℝ,
      0 ≤ t → t ≤ 1 → blend t x y ∈ D := by
    intro x hx y hy t ht ht1
    have h0 : 0 ≤ 1-t := sub_nonneg.mpr ht1
    have h1 := (convex_Ioo (p.1-ε) (p.1+ε)) hx.1 hy.1 ht h0 (by ring : t + (1-t) = 1)
    have h2 := (convex_Ioo (p.2-ε) (p.2+ε)) hx.2 hy.2 ht h0 (by ring : t + (1-t) = 1)
    exact ⟨by simpa [blend, smul_eq_mul] using h1,
      by simpa [blend, smul_eq_mul] using h2⟩
  have hpK : p ∈ K := by
    have h := hp.1
    rwa [hK.closure_eq] at h
  have hseed := triangleUnion_meets_interior_open h faces hD hpD hpK
  have hDK : D ⊆ K := by
    apply open_convex_subset_of_frontier_avoids centers hK hD hblend hseed
    intro q hq hn hqD
    obtain ⟨e,he,t,ht,ht1,hqt⟩ := triangleUnion_frontier_edge h hunit faces hq hn
    exact hDsub hqD ⟨e,he,t,ht.le,ht1.le,hqt⟩
  exact hp.2 (mem_interior_iff_mem_nhds.mpr
    (Filter.mem_of_superset (hD.mem_nhds hpD) hDK))

end
end DiskCovering.VoronoiFaceFrontier
