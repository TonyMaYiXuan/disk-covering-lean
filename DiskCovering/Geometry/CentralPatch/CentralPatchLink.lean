module

public import DiskCovering.Geometry.CentralPatch.CentralBlockGraph
public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiWalkChains

@[expose] public section

/-!
Connected links in the actual central block.  A separation of the link
defines a star cochain.  It sums to zero on every original block face,
whereas a genuine avoiding block path closes it to a walk of integral one.
The actual same-block face filling rules this out.
-/

namespace DiskCovering.Geometry.CentralPatch.CentralPatchLink

open DiskCovering.Geometry.UnitDiskVoronoi Radial.RadialNormalization UnitDiskVoronoi.VoronoiInteriorLink UnitDiskVoronoi.VoronoiCycleFilling
open UnitDiskVoronoi.VoronoiWalkChains DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralBarrier Rod.TwoLayerBoundaryCount
open scoped Classical BigOperators
noncomputable section

def link {n : ℕ} (c : Fin n → Point) (Q : Finset (Fin n)) (v : Fin n) :
    SimpleGraph (Fin n) where
  Adj x y := x ≠ y ∧ x ≠ v ∧ y ≠ v ∧
    ∃ f : VoronoiFace c, v ∈ f.val ∧ x ∈ f.val ∧ y ∈ f.val ∧ f.val ⊆ Q
  symm := ⟨by
    rintro x y ⟨hxy, hx, hy, f, hvf, hxf, hyf, hfQ⟩
    exact ⟨hxy.symm, hy, hx, f, hvf, hyf, hxf, hfQ⟩⟩
  loopless := ⟨by rintro x ⟨hx, _⟩; exact hx rfl⟩

abbrev Neighbor {n : ℕ} (c : Fin n → Point) (Q : Finset (Fin n)) (v : Fin n) :=
  {j : Fin n // VoronoiAdjacent c v j ∧ j ∈ Q}

def restrictedLink {n : ℕ} (c : Fin n → Point) (Q : Finset (Fin n)) (v : Fin n) :
    SimpleGraph (Neighbor c Q v) :=
  (link c Q v).induce {j | VoronoiAdjacent c v j ∧ j ∈ Q}

theorem link_endpoints {n : ℕ} {c : Fin n → Point} {r : ℝ}
    (h : NormalizedCover c r) {Q : Finset (Fin n)} {v x y : Fin n}
    (hxy : (link c Q v).Adj x y) :
    (VoronoiAdjacent c v x ∧ x ∈ Q) ∧ (VoronoiAdjacent c v y ∧ y ∈ Q) := by
  obtain ⟨_, hx, hy, f, hvf, hxf, hyf, hfQ⟩ := hxy
  exact ⟨⟨⟨hx.symm, f.witness,
    f.witness_mem h.no_three_collinear _ hvf,
    f.witness_mem h.no_three_collinear _ hxf⟩, hfQ hxf⟩,
    ⟨⟨hy.symm, f.witness,
    f.witness_mem h.no_three_collinear _ hvf,
    f.witness_mem h.no_three_collinear _ hyf⟩, hfQ hyf⟩⟩

theorem link_walk_support {n : ℕ} {c : Fin n → Point} {r : ℝ}
    (h : NormalizedCover c r) {Q : Finset (Fin n)} {v x y : Fin n}
    (p : (link c Q v).Walk x y) (hx : VoronoiAdjacent c v x ∧ x ∈ Q) :
    ∀ z ∈ p.support, VoronoiAdjacent c v z ∧ z ∈ Q := by
  revert hx
  induction p with
  | nil =>
    intro hx z hz
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
    subst z
    exact hx
  | @cons x t y hxt p ih =>
    intro hx z hz
    simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | hz
    · exact hx
    · exact ih (link_endpoints h hxt).2 z hz

def starWeight {n : ℕ} {c : Fin n → Point} (v : Fin n) (χ : Fin n → ZMod 2)
    (e : Edge c) : ZMod 2 := if v ∈ e.val then ∑ j ∈ e.val, χ j else 0

theorem starWeight_edge {n : ℕ} {c : Fin n → Point} (v : Fin n)
    (χ : Fin n → ZMod 2) {x y : Fin n} (hxy : VoronoiAdjacent c x y) :
    starWeight v χ (edgeOfAdjacent hxy) =
      if v = x ∨ v = y then χ x + χ y else 0 := by
  simp [starWeight, edgeOfAdjacent, hxy.1]

theorem starWeight_face_sum {n : ℕ} {c : Fin n → Point} {r : ℝ}
    (h : NormalizedCover c r) (v : Fin n) (χ : Fin n → ZMod 2)
    (hχv : χ v = 0) (f : VoronoiFace c)
    (hsame : v ∈ f.val → ∀ x ∈ f.val, ∀ y ∈ f.val,
      x ≠ v → y ≠ v → χ x = χ y) :
    (∑ e : Edge c, starWeight v χ e * faceBoundary f e) = 0 := by
  have hsum : (∑ e : Edge c, starWeight v χ e * faceBoundary f e) =
      ∑ i : Fin 3, starWeight v χ (faceEdge h f i) := by
    simp_rw [faceBoundary_sum h f, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i hi
    simp
  rw [hsum]
  have h01 := f.labels.injective.ne (by decide : (0 : Fin 3) ≠ 1)
  have h12 := f.labels.injective.ne (by decide : (1 : Fin 3) ≠ 2)
  have h02 := f.labels.injective.ne (by decide : (0 : Fin 3) ≠ 2)
  by_cases hv0 : v = f.labels 0
  · have he := hsame (by simpa [hv0] using f.labels_mem 0)
      (f.labels 1) (f.labels_mem 1) (f.labels 2) (f.labels_mem 2)
      (by simp [hv0]) (by simp [hv0])
    have hz : χ (f.labels 0) = 0 := by simpa [hv0] using hχv
    simp [Fin.sum_univ_succ, faceEdge, starWeight, edgeOfAdjacent, hv0, h01, h02,
      h02.symm, hz, he]
  by_cases hv1 : v = f.labels 1
  · have he := hsame (by simpa [hv1] using f.labels_mem 1)
      (f.labels 0) (f.labels_mem 0) (f.labels 2) (f.labels_mem 2)
      (by simp [hv1]) (by simp [hv1])
    have hz : χ (f.labels 1) = 0 := by simpa [hv1] using hχv
    simp [Fin.sum_univ_succ, faceEdge, starWeight, edgeOfAdjacent, hv1, h01, h12,
      h01.symm, hz, he]
  by_cases hv2 : v = f.labels 2
  · have he := hsame (by simpa [hv2] using f.labels_mem 2)
      (f.labels 0) (f.labels_mem 0) (f.labels 1) (f.labels_mem 1)
      (by simp [hv2]) (by simp [hv2])
    have hz : χ (f.labels 2) = 0 := by simpa [hv2] using hχv
    simp [Fin.sum_univ_succ, faceEdge, starWeight, edgeOfAdjacent, hv2, h12,
      h02.symm, h12.symm, hz, he]
  simp [Fin.sum_univ_succ, faceEdge, starWeight, edgeOfAdjacent, hv0, hv1, hv2]

/-- A real avoiding path supplies the only global topological input to
the cochain argument.  It is constructed for the central root block below. -/
theorem reachable_of_avoiding_path {n : ℕ} {c : Fin n → Point} {r : ℝ}
    (h : NormalizedCover c r) (Q : Finset (Fin n))
    (hQI : Q ⊆ interiorSites c) (hdeep : deepSites c ⊆ Q)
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
  have hzero := closed_integral_zero h Q hQI hdeep w hface loop hloopQ
  have hvalue : integral w loop = 1 := by
    rw [show loop = .cons hva (p.append back) from rfl, integral_cons,
      integral_append, hp0]
    simp [w, back, starWeight_edge, hχv, hχa, hχb]
  rw [hvalue] at hzero
  norm_num at hzero

theorem original_link_reachable {n : ℕ} {c : Fin n → Point} {r : ℝ}
    (h : NormalizedCover c r) (root : InteriorVertex c)
    (hroot : root.val ∉ shellSites c) (hdeep : deepSites c ⊆ originalBlock root)
    {v a b : Fin n} (hv : v ∈ originalBlock root)
    (ha : a ∈ originalBlock root) (hb : b ∈ originalBlock root)
    (hva : VoronoiAdjacent c v a) (hvb : VoronoiAdjacent c v b) :
    (link c (originalBlock root) v).Reachable a b := by
  obtain ⟨p, hpQ, hpv⟩ := DiskCovering.Geometry.CentralPatch.CentralBlockGraph.exists_avoiding_original_walk
    h root hroot hv ha hb hva.1.symm hvb.1.symm
  exact reachable_of_avoiding_path h (originalBlock root) (originalBlock_subset root)
    hdeep hv ha hb hva hvb p hpQ hpv

theorem restrictedLink_connected {n : ℕ} {c : Fin n → Point} {r : ℝ}
    (h : NormalizedCover c r) (root : InteriorVertex c)
    (hroot : root.val ∉ shellSites c) (hdeep : deepSites c ⊆ originalBlock root)
    {v : Fin n} (hv : v ∈ originalBlock root)
    (hne : Nonempty (Neighbor c (originalBlock root) v)) :
    (restrictedLink c (originalBlock root) v).Connected := by
  let := hne
  refine ⟨?_⟩
  intro a b
  obtain ⟨p⟩ := original_link_reachable h root hroot hdeep hv
    a.property.2 b.property.2 a.property.1 b.property.1
  have hsupport := link_walk_support h p a.property
  exact Combinatorics.RootBlock.exists_walk_of_rtc _
    (Combinatorics.RootBlock.walk_lift_rtc (link c (originalBlock root) v)
      {j | VoronoiAdjacent c v j ∧ j ∈ originalBlock root} p hsupport)

theorem another_original_neighbor {n : ℕ} {c : Fin n → Point} {r : ℝ}
    (h : NormalizedCover c r) (root : InteriorVertex c)
    (hroot : root.val ∉ shellSites c) (hcard : 3 ≤ (originalBlock root).card)
    {v a : Fin n} (hv : v ∈ originalBlock root) (ha : a ∈ originalBlock root)
    (hva : VoronoiAdjacent c v a) :
    ∃ b ∈ originalBlock root, b ≠ a ∧ VoronoiAdjacent c v b := by
  have hthird : ∃ w ∈ originalBlock root, w ≠ v ∧ w ≠ a := by
    by_contra! hn
    have hsub : originalBlock root ⊆ {v, a} := by
      intro w hw
      by_cases hwv : w = v
      · simp [hwv]
      · simp [hn w hw hwv]
    have hc := Finset.card_le_card hsub
    have hpair : ({v, a} : Finset (Fin n)).card = 2 := by simp [hva.1]
    rw [hpair] at hc
    omega
  obtain ⟨w, hw, hwv, hwa⟩ := hthird
  obtain ⟨p, hpQ, hpa⟩ := DiskCovering.Geometry.CentralPatch.CentralBlockGraph.exists_avoiding_original_walk
    h root hroot ha hv hw hva.1 hwa
  obtain ⟨b, hvb, q, hp⟩ := SimpleGraph.Walk.exists_eq_cons_of_ne hwv.symm p
  rw [hp] at hpQ hpa
  refine ⟨b, hpQ b (by simp), ?_, hvb⟩
  intro hba
  apply hpa
  change a ∈ v :: q.support
  exact List.mem_cons.mpr (Or.inr (by simpa only [hba] using q.start_mem_support))

/-- Every actual adjacency inside the central block belongs to an actual
face wholly inside that block.  This follows from the constructed link,
not from an assumed triangulation of a supplied polygon. -/
theorem original_edge_has_face {n : ℕ} {c : Fin n → Point} {r : ℝ}
    (h : NormalizedCover c r) (root : InteriorVertex c)
    (hroot : root.val ∉ shellSites c) (hdeep : deepSites c ⊆ originalBlock root)
    (hcard : 3 ≤ (originalBlock root).card)
    {v a : Fin n} (hv : v ∈ originalBlock root) (ha : a ∈ originalBlock root)
    (hva : VoronoiAdjacent c v a) :
    ∃ f : VoronoiFace c, v ∈ f.val ∧ a ∈ f.val ∧ f.val ⊆ originalBlock root := by
  obtain ⟨b, hb, hba, hvb⟩ := another_original_neighbor h root hroot hcard hv ha hva
  obtain ⟨p⟩ := original_link_reachable h root hroot hdeep hv ha hb hva hvb
  obtain ⟨t, hat, q, hp⟩ := SimpleGraph.Walk.exists_eq_cons_of_ne hba.symm p
  obtain ⟨_, _, _, f, hvf, haf, _, hfQ⟩ := hat
  exact ⟨f, hvf, haf, hfQ⟩


end
end DiskCovering.Geometry.CentralPatch.CentralPatchLink
