module

public import DiskCovering.Geometry.UnitDiskVoronoi.DirectedBoundary
public import DiskCovering.Geometry.UnitDiskVoronoi.FaceChains
public import DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles
public import DiskCovering.Geometry.Basic.PreparedCover

@[expose] public section

/-! Two elementary finite constructions used to select the correct
cycle that bounds a specified face chain. Free-edge deletion gives a cochain with any
prescribed face values.  Balanced directed edges then contain a simple
cycle on which that cochain is nonzero.  The argument works in F₂, so no
analytic winding number or generic position of the origin is required. -/

namespace DiskCovering.Geometry.FiniteComplex.FiniteFaceCochains
open DiskCovering.Geometry.Basic (SiteGeneralPosition length)

open scoped BigOperators Classical
open DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles
noncomputable section

theorem prescribed_face_values {F E K : Type*} [Fintype F] [DecidableEq F]
    [Fintype E] [DecidableEq E] [Field K]
    (touch : F → E → Prop) [DecidableRel touch]
    (hfree : ∀ s : Finset F, s.Nonempty → ∃ e, (s.filter (fun f => touch f e)).card = 1)
    (target : F → K) :
    ∃ w : E → K, ∀ f, (∑ e, if touch f e then w e else 0) = target f := by
  have hsolve : ∀ s : Finset F, ∃ w : E → K,
      ∀ f ∈ s, (∑ e, if touch f e then w e else 0) = target f := by
    intro s
    induction s using Finset.strongInduction with
    | H s ih =>
      by_cases hs : s.Nonempty
      · obtain ⟨e, he⟩ := hfree s hs
        obtain ⟨f, hf, hu⟩ := Finset.card_eq_one_iff_existsUnique.mp he
        have hfs := (Finset.mem_filter.mp hf).1
        have hfe := (Finset.mem_filter.mp hf).2
        obtain ⟨w, hw⟩ := ih (s.erase f) (Finset.erase_ssubset hfs)
        let δ : K := target f - ∑ a, if touch f a then w a else 0
        let w' : E → K := fun a => w a + if a = e then δ else 0
        have hchange (g : F) : (∑ a, if touch g a then w' a else 0) =
            (∑ a, if touch g a then w a else 0) + if touch g e then δ else 0 := by
          calc
            _ = (∑ a, if touch g a then w a else 0) +
                ∑ a, if a = e then (if touch g a then δ else 0) else 0 := by
              rw [← Finset.sum_add_distrib]
              apply Finset.sum_congr rfl
              intro a _
              by_cases ha : a = e
              · subst a
                by_cases ht : touch g e <;> simp [w', ht]
              · by_cases ht : touch g a <;> simp [w', ha, ht]
            _ = _ := by simp
        refine ⟨w', ?_⟩
        intro g hg
        rw [hchange]
        by_cases hgf : g = f
        · subst g
          rw [ite_eq_left hfe]
          dsimp [δ]
          ring
        · have hge : ¬ touch g e := by
            intro hge
            exact hgf (hu g (Finset.mem_filter.mpr ⟨hg, hge⟩))
          rw [ite_eq_right hge, add_zero]
          exact hw g (Finset.mem_erase.mpr ⟨hgf, hg⟩)
      · exact ⟨fun _ => 0, fun f hf => (hs ⟨f, hf⟩).elim⟩
  obtain ⟨w, hw⟩ := hsolve Finset.univ
  exact ⟨w, fun f => hw f (Finset.mem_univ f)⟩

/-- The shared cycle deletion proof, now over any additive commutative
group.  In particular the detecting weight may take values in F₂. -/
theorem nonzero_weight_cycle {V W : Type*} [Fintype V] [DecidableEq V] [AddCommGroup W]
    (E : Finset (V × V)) (w : V → V → W)
    (hbal : Balanced E) (hsum : (∑ e ∈ E, w e.1 e.2) ≠ 0) :
    ∃ c : SimpleCycle E, (∑ i : Fin c.length,
      w (c.vertex i) (c.vertex (finRotate c.length i))) ≠ 0 := by
  revert hbal hsum
  induction E using Finset.strongInduction with
  | H E ih =>
    intro hbal hsum
    have hne : E.Nonempty := by
      by_contra he
      have hempty := Finset.not_nonempty_iff_eq_empty.mp he
      simp [hempty] at hsum
    obtain ⟨c⟩ := exists_simpleCycle hbal hne
    by_cases hc : (∑ i : Fin c.length,
        w (c.vertex i) (c.vertex (finRotate c.length i))) ≠ 0
    · exact ⟨c, hc⟩
    · have hz : (∑ e ∈ c.edges, w e.1 e.2) = 0 := by
        rw [FiniteDirectedCycles.SimpleCycle.edges, Finset.sum_image c.edge_map_injective.injOn]
        exact not_ne_iff.mp hc
      have hs : (∑ e ∈ E \ c.edges, w e.1 e.2) ≠ 0 := by
        rw [Finset.sum_sdiff_eq_sub c.edges_subset, hz, sub_zero]
        exact hsum
      obtain ⟨d, hd⟩ := ih (E \ c.edges)
        (Finset.sdiff_ssubset c.edges_subset c.edges_nonempty)
        (balanced_sdiff hbal c.balanced c.edges_subset) hs
      exact ⟨⟨d.length, d.length_pos, d.vertex, d.vertex_injective,
        fun i => (Finset.mem_sdiff.mp (d.edge_mem i)).1⟩, hd⟩

/-- Cancellation of opposite actual face edges in arbitrary characteristic.
The absence of fixed points comes from the actual distinct site labels,
so this proof is also valid in characteristic two. -/
theorem directed_boundary_sum_group {m : ℕ} {c : Fin m → Point} {W : Type*}
    [AddCommGroup W] (h : SiteGeneralPosition c)
    (faces : Finset (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFace c)) (w : Fin m × Fin m → W)
    (hw : ∀ e, w e.swap = -w e) :
    (∑ e ∈ DiskCovering.Geometry.UnitDiskVoronoi.actualDirectedBoundary faces, w e) =
      ∑ f ∈ faces, ∑ e ∈ UnitDiskVoronoi.VoronoiFace.positiveEdges f, w e := by
  let all := DiskCovering.Geometry.UnitDiskVoronoi.actualDirectedEdges faces
  let paired := all.filter (fun e => e.swap ∈ all)
  have hdisj : (↑faces : Set (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFace c)).PairwiseDisjoint
      UnitDiskVoronoi.VoronoiFace.positiveEdges := by
    intro f hf g hg hfg
    apply Finset.disjoint_left.mpr
    intro e hef heg
    exact hfg (DiskCovering.Geometry.UnitDiskVoronoi.positive_actual_edge_unique h.injective h.no_three h.no_four
      h.no_boundary_three f g e hef heg)
  have hall : (∑ e ∈ all, w e) =
      ∑ f ∈ faces, ∑ e ∈ UnitDiskVoronoi.VoronoiFace.positiveEdges f, w e := by
    exact Finset.sum_biUnion hdisj
  have hloop : ∀ e ∈ all, e.1 ≠ e.2 := by
    intro e he
    obtain ⟨f, _, hf⟩ := Finset.mem_biUnion.mp he
    exact (UnitDiskVoronoi.VoronoiFace.positive_edge_side h.no_three f e hf).1
  have hpaired : (∑ e ∈ paired, w e) = 0 := by
    apply Finset.sum_involution (fun e _ => e.swap)
    · intro e he
      rw [hw, add_neg_cancel]
    · intro e he _ heq
      have hsame : e.1 = e.2 := by simpa using (congrArg Prod.fst heq).symm
      exact hloop e (Finset.mem_filter.mp he).1 hsame
    · intro e _
      exact Prod.swap_swap e
    · intro e he
      have hp := Finset.mem_filter.mp he
      exact Finset.mem_filter.mpr ⟨hp.2, by simpa using hp.1⟩
  have hpart : (∑ e ∈ DiskCovering.Geometry.UnitDiskVoronoi.actualDirectedBoundary faces, w e) +
      (∑ e ∈ paired, w e) = ∑ e ∈ all, w e := by
    simpa [paired, DiskCovering.Geometry.UnitDiskVoronoi.actualDirectedBoundary, all] using
      Finset.sum_filter_add_sum_filter_not all (fun e => e.swap ∉ all) w
  rw [hpaired, add_zero, hall] at hpart
  exact hpart

theorem positive_edges_sum {m : ℕ} {c : Fin m → Point} {W : Type*} [AddCommMonoid W]
    (f : DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFace c) (w : Sym2 (Fin m) → W) :
    (∑ e ∈ UnitDiskVoronoi.VoronoiFace.positiveEdges f, w s(e.1,e.2)) =
      ∑ e ∈ (UnitDiskVoronoi.VoronoiFace.linkTriangle f).edges, w e := by
  have h01 : f.labels 0 ≠ f.labels 1 := f.labels.injective.ne (by decide)
  have h02 : f.labels 0 ≠ f.labels 2 := f.labels.injective.ne (by decide)
  have h12 : f.labels 1 ≠ f.labels 2 := f.labels.injective.ne (by decide)
  by_cases hpos : 0 < UnitDiskVoronoi.VoronoiFace.originalOrientation f
  · simp [UnitDiskVoronoi.VoronoiFace.positiveEdges, UnitDiskVoronoi.VoronoiFace.positiveSecond,
      UnitDiskVoronoi.VoronoiFace.positiveThird, UnitDiskVoronoi.VoronoiFace.linkTriangle,
      FiniteLinkEuler.Triangle.edges, hpos, h01, h02, h12, Ne.symm h01,
      Ne.symm h02]
  · have hswap (a b : Fin m) : w s(a,b) = w s(b,a) := congrArg w Sym2.eq_swap
    simp [UnitDiskVoronoi.VoronoiFace.positiveEdges, UnitDiskVoronoi.VoronoiFace.positiveSecond,
      UnitDiskVoronoi.VoronoiFace.positiveThird, UnitDiskVoronoi.VoronoiFace.linkTriangle,
      FiniteLinkEuler.Triangle.edges, hpos, h01, h02, h12, Ne.symm h01,
      Ne.symm h02, Ne.symm h12]
    rw [hswap (f.labels 0) (f.labels 2), hswap (f.labels 2) (f.labels 1),
      hswap (f.labels 1) (f.labels 0)]
    ac_rfl

end
end DiskCovering.Geometry.FiniteComplex.FiniteFaceCochains
