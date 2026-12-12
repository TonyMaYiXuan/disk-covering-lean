module

public import DiskCovering.Geometry.CentralPatch.CentralPatchLink
public import DiskCovering.N30.Lower.Classification.TwoFanSatellite.Integrals

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.TwoFanSatellite
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.RadialNormalization DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiWalkChains DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open scoped Classical BigOperators
open DiskCovering.Geometry.CentralPatch.CentralPatchLink
noncomputable section

theorem reachable_of_avoiding_path_via_filling {n : ℕ} {c : Fin n → Point} {r : ℝ}
    (h : NormalizedCover c r) (Q : Finset (Fin n))
    (hQI : Q ⊆ interiorSites c) (hfillPatch : Fills c Q)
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
    simp only [χ, ite_eq_right hxv, ite_eq_right hyv]
    simp only [he]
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
      intro w hw
      have hw' : w = b ∨ w = v := by
        change w ∈ [b, v] at hw
        simpa using hw
      rcases hw' with rfl | rfl
      · exact hb
      · exact hv
  have hzero := closed_integral_zero_via_filling h Q hQI hfillPatch w hface loop hloopQ
  have hvalue : integral w loop = 1 := by
    rw [show loop = .cons hva (p.append back) from rfl, integral_cons,
      integral_append, hp0]
    simp [w, back, starWeight_edge, hχv, hχa, hχb]
  rw [hvalue] at hzero
  norm_num at hzero

theorem original_link_reachable_via_filling {n : ℕ} {c : Fin n → Point} {r : ℝ}
    (h : NormalizedCover c r) (root : InteriorVertex c)
    (hroot : root.val ∉ shellSites c) (hfillPatch : Fills c (originalBlock root))
    {v a b : Fin n} (hv : v ∈ originalBlock root)
    (ha : a ∈ originalBlock root) (hb : b ∈ originalBlock root)
    (hva : VoronoiAdjacent c v a) (hvb : VoronoiAdjacent c v b) :
    (link c (originalBlock root) v).Reachable a b := by
  obtain ⟨p, hpQ, hpv⟩ := DiskCovering.Geometry.CentralPatch.CentralBlockGraph.exists_avoiding_original_walk
    h root hroot hv ha hb hva.1.symm hvb.1.symm
  exact reachable_of_avoiding_path_via_filling h (originalBlock root) (originalBlock_subset root)
    hfillPatch hv ha hb hva hvb p hpQ hpv

theorem restrictedLink_connected_via_filling {n : ℕ} {c : Fin n → Point} {r : ℝ}
    (h : NormalizedCover c r) (root : InteriorVertex c)
    (hroot : root.val ∉ shellSites c) (hfillPatch : Fills c (originalBlock root))
    {v : Fin n} (hv : v ∈ originalBlock root)
    (hne : Nonempty (Neighbor c (originalBlock root) v)) :
    (restrictedLink c (originalBlock root) v).Connected := by
  let := hne
  refine ⟨?_⟩
  intro a b
  obtain ⟨p⟩ := original_link_reachable_via_filling h root hroot hfillPatch hv
    a.property.2 b.property.2 a.property.1 b.property.1
  have hsupport := link_walk_support h p a.property
  exact Combinatorics.RootBlock.exists_walk_of_rtc _
    (Combinatorics.RootBlock.walk_lift_rtc (link c (originalBlock root) v)
      {j | VoronoiAdjacent c v j ∧ j ∈ originalBlock root} p hsupport)

theorem original_edge_has_face_via_filling {n : ℕ} {c : Fin n → Point} {r : ℝ}
    (h : NormalizedCover c r) (root : InteriorVertex c)
    (hroot : root.val ∉ shellSites c) (hfillPatch : Fills c (originalBlock root))
    (hcard : 3 ≤ (originalBlock root).card)
    {v a : Fin n} (hv : v ∈ originalBlock root) (ha : a ∈ originalBlock root)
    (hva : VoronoiAdjacent c v a) :
    ∃ f : VoronoiFace c, v ∈ f.val ∧ a ∈ f.val ∧ f.val ⊆ originalBlock root := by
  obtain ⟨b, hb, hba, hvb⟩ := another_original_neighbor h root hroot hcard hv ha hva
  obtain ⟨p⟩ := original_link_reachable_via_filling h root hroot hfillPatch hv ha hb hva hvb
  obtain ⟨t, hat, q, hp⟩ := SimpleGraph.Walk.exists_eq_cons_of_ne hba.symm p
  obtain ⟨_, _, _, f, hvf, haf, _, hfQ⟩ := hat
  exact ⟨f, hvf, haf, hfQ⟩

end
end DiskCovering.N30.Lower.Classification.TwoFanSatellite
