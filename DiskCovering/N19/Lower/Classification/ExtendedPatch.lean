module

public import DiskCovering.N19.Lower.Classification.InnerTopology

@[expose] public section

/-! Actual filling also works when an interior patch is enlarged by selected
boundary labels.  Every omitted label is a genuine boundary cell, whose
unit-circle zero seed forces all omitted incident faces to have coefficient
zero.  This supplies the link argument for a real supporting boundary owner. -/

namespace DiskCovering.N19.Lower.Classification.ExtendedPatch
open Geometry.UnitDiskVoronoi (unitBoundaryCells)

open Geometry.Rod.UnitDiskVoronoi Geometry.UnitDiskVoronoi Geometry.Radial.RadialNormalization Geometry.Rod.TwoLayerBoundaryCount Geometry.UnitDiskVoronoi.VoronoiInteriorLink
open Geometry.UnitDiskVoronoi.VoronoiCycleFilling Geometry.UnitDiskVoronoi.VoronoiFaceCoefficients Geometry.UnitDiskVoronoi.VoronoiWalkChains Geometry.CentralPatch.CentralPatchLink
open scoped Classical BigOperators
noncomputable section

theorem exists_filling {n : ℕ} {c : Fin n → Point} {ρ : ℝ}
    (h : NormalizedCover c ρ) (Q : Finset (Fin n)) (hIQ : interiorSites c ⊆ Q)
    (cycle : Edge c → ZMod 2)
    (hcycle : (Geometry.FiniteComplex.FiniteCycleFilling.incidence Geometry.UnitDiskVoronoi.VoronoiCycleFilling.Edge.src Geometry.UnitDiskVoronoi.VoronoiCycleFilling.Edge.dst).mulVecLin cycle = 0)
    (hsupport : ∀ e : Edge c, ¬ e.val ⊆ Q → cycle e = 0) :
    ∃ a : VoronoiFace c → ZMod 2,
      (∑ f, a f • faceBoundary f) = cycle ∧
      ∀ f : VoronoiFace c, ¬ f.val ⊆ Q → a f = 0 := by
  obtain ⟨a, hfill, _⟩ := existsUnique_actual_filling h cycle hcycle
  refine ⟨a, hfill, ?_⟩
  intro f hf
  obtain ⟨v, hvf, hvQ⟩ := Finset.not_subset.mp hf
  have hvB : v ∈ unitBoundaryCells c := by
    by_contra hv
    exact hvQ (hIQ (mem_interiorSites.mpr hv))
  apply boundary_site_faces_zero h a v hvB ?_ f hvf
  intro e hve
  rw [edgeCoefficient_of_filling a cycle hfill]
  exact hsupport e (fun he => hvQ (he hve))

theorem closed_integral_zero {n : ℕ} {c : Fin n → Point} {ρ : ℝ}
    (h : NormalizedCover c ρ) (Q : Finset (Fin n)) (hIQ : interiorSites c ⊆ Q)
    (w : Edge c → ZMod 2)
    (hface : ∀ f : VoronoiFace c, f.val ⊆ Q → ∑ e, w e * faceBoundary f e = 0)
    {x : Fin n} (p : (siteGraph c).Walk x x)
    (hpQ : ∀ z ∈ p.support, z ∈ Q) : integral w p = 0 := by
  obtain ⟨a, hfill, ha⟩ := exists_filling h Q hIQ (walkChain p)
    (closedWalk_cycle p) (walkChain_support Q p hpQ)
  unfold integral
  have hpoint (e : Edge c) : walkChain p e = ∑ f, a f * faceBoundary f e := by
    have hh := congrFun hfill e
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hh.symm
  simp_rw [hpoint, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro f hf
  by_cases hfQ : f.val ⊆ Q
  · have he : (∑ e : Edge c, w e * (a f * faceBoundary f e)) =
        a f * ∑ e : Edge c, w e * faceBoundary f e := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro e he
      ring
    rw [he, hface f hfQ, mul_zero]
  · simp [ha f hfQ]

theorem link_reachable_of_avoiding_path {n : ℕ} {c : Fin n → Point} {ρ : ℝ}
    (h : NormalizedCover c ρ) (Q : Finset (Fin n)) (hIQ : interiorSites c ⊆ Q)
    {v a b : Fin n} (hv : v ∈ Q) (_ha : a ∈ Q) (hb : b ∈ Q)
    (hva : VoronoiAdjacent c v a) (hvb : VoronoiAdjacent c v b)
    (p : (siteGraph c).Walk a b) (hpQ : ∀ z ∈ p.support, z ∈ Q)
    (hpv : v ∉ p.support) : (link c Q v).Reachable a b := by
  by_contra hnot
  let χ : Fin n → ZMod 2 := fun j =>
    if j = v then 0 else if (link c Q v).Reachable a j then 1 else 0
  have hχv : χ v = 0 := by simp [χ]
  have hχa : χ a = 1 := by simp [χ, hva.1.symm]
  have hχb : χ b = 0 := by simp [χ, hvb.1.symm, hnot]
  have hχedge {x y : Fin n} (hxy : (link c Q v).Adj x y) : χ x = χ y := by
    have hxv := hxy.2.1
    have hyv := hxy.2.2.1
    have he : (link c Q v).Reachable a x ↔ (link c Q v).Reachable a y :=
      ⟨fun hh => hh.trans hxy.reachable, fun hh => hh.trans hxy.symm.reachable⟩
    simp only [χ, ite_eq_right hxv, ite_eq_right hyv, he]
  let w : Edge c → ZMod 2 := starWeight v χ
  have hface (f : VoronoiFace c) (hfQ : f.val ⊆ Q) :
      (∑ e : Edge c, w e * faceBoundary f e) = 0 := by
    apply starWeight_face_sum h v χ hχv f
    intro hvf x hxf y hyf hxv hyv
    by_cases hxy : x = y
    · exact congrArg χ hxy
    exact hχedge ⟨hxy, hxv, hyv, f, hvf, hxf, hyf, hfQ⟩
  have hp0 : integral w p = 0 :=
    integral_zero_of_avoid w v (fun e he => by simp [w, starWeight, he]) p hpv
  have hbv : VoronoiAdjacent c b v := SimpleGraph.Adj.symm (G := siteGraph c) hvb
  let back : (siteGraph c).Walk b v := .cons hbv .nil
  let loop : (siteGraph c).Walk v v := .cons hva (p.append back)
  have hloopQ : ∀ z ∈ loop.support, z ∈ Q := by
    intro z hz
    change z ∈ v :: (p.append back).support at hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact hv
    · apply support_append_all p back (fun z => z ∈ Q) hpQ ?_ z hz
      intro z hz
      have hh : z = b ∨ z = v := by
        change z ∈ [b, v] at hz
        simpa using hz
      rcases hh with rfl | rfl
      · exact hb
      · exact hv
  have hzero := closed_integral_zero h Q hIQ w hface loop hloopQ
  have hvalue : integral w loop = 1 := by
    rw [show loop = .cons hva (p.append back) from rfl, integral_cons,
      integral_append, hp0]
    simp [w, back, starWeight_edge, hχv, hχa, hχb]
  rw [hvalue] at hzero
  norm_num at hzero

end
end DiskCovering.N19.Lower.Classification.ExtendedPatch
