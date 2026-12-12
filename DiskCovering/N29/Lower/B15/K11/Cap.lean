module

public import DiskCovering.N29.Lower.B15.K11.Chord

@[expose] public section

namespace DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven
open DiskCovering.N29.Lower.Classification (DiagramLabels Recurs Rim ShellPatch cyclicEdges diskEdges normalized_edges onBlock ownerShell positiveOwners)

open Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Rod.TwoLayerBoundaryCount
open Geometry.UnitDiskVoronoi.VoronoiInteriorLink Geometry.UnitDiskVoronoi.VoronoiCycleFilling Geometry.UnitDiskVoronoi.VoronoiFaceCoefficients Geometry.UnitDiskVoronoi.VoronoiWalkChains Geometry.CentralPatch.CentralBarrier
open scoped BigOperators

private theorem four_slots_injective {m : ℕ} (size : m = 11) (i : Fin m) :
    Function.Injective (![i, finRotate m i, finRotate m (finRotate m i),
      finRotate m (finRotate m (finRotate m i))] : Fin 4 → Fin m) := by
  subst m
  exact (by decide +kernel : ∀ j : Fin 11,
    Function.Injective (![j, finRotate 11 j, finRotate 11 (finRotate 11 j),
      finRotate 11 (finRotate 11 (finRotate 11 j))] : Fin 4 → Fin 11)) i

/-- The three original shell edges and their closing chord select actual
faces. The middle inside face is selected, and the selected deep sites
retain every neighbor of the original diagram. -/
theorem three_step_cap_support {n : ℕ} {d : Fin n → Point} {mark : Fin n → Rim} {r : ℝ}
    {K : DiagramLabels n} {Q : Finset (Fin n)} (recurs : Recurs d mark r K)
    (P : ShellPatch (positiveOwners d) Q K.1) (size : P.size = 11)
    (disjoint : Disjoint Q (positiveOwners d)) (complete : Q ∪ positiveOwners d = Finset.univ)
    (i : Fin P.size)
    (chord : {P.vertices i, P.vertices (finRotate P.size (finRotate P.size (finRotate P.size i)))} ∈
      diskEdges K.1) :
    let j := finRotate P.size i
    let boundary := insert (P.vertices i) (shellEar P j)
    ∃ deep ⊆ Q \ ownerShell Q (positiveOwners d) (diskEdges K.1),
      P.inside j ⊆ boundary ∪ deep ∧
      ∀ x ∈ deep, ∀ y, {x,y} ∈ diskEdges K.1 → y ∈ boundary ∪ deep := by
  classical
  let next := finRotate P.size
  let j := next i
  let k := next j
  let l := next k
  let p := P.vertices i
  let q := P.vertices j
  let s := P.vertices k
  let t := P.vertices l
  let boundary : Finset (Fin n) := {p,q,s,t}
  change ∃ deep ⊆ Q \ ownerShell Q (positiveOwners d) (diskEdges K.1),
    P.inside j ⊆ boundary ∪ deep ∧
    ∀ x ∈ deep, ∀ y, {x,y} ∈ diskEdges K.1 → y ∈ boundary ∪ deep
  have distinct := P.vertices.injective.comp (four_slots_injective size i)
  have p_q : p ≠ q := distinct.ne (by decide : (0 : Fin 4) ≠ 1)
  have p_s : p ≠ s := distinct.ne (by decide : (0 : Fin 4) ≠ 2)
  have q_t : q ≠ t := distinct.ne (by decide : (1 : Fin 4) ≠ 3)
  have shell_mem (u : Fin P.size) : P.vertices u ∈ ownerShell Q (positiveOwners d) (diskEdges K.1) :=
    P.vertex_set ▸ Finset.mem_image_of_mem _ (Finset.mem_univ u)
  have inQ (u : Fin P.size) : P.vertices u ∈ Q := (Finset.mem_filter.mp (shell_mem u)).1
  have boundary_inQ : boundary ⊆ Q := by
    simp only [boundary, Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact ⟨inQ i, inQ j, inQ k, inQ l⟩
  have side (u : Fin P.size) : {P.vertices u, P.vertices (next u)} ∈ diskEdges K.1 := by
    have ne := P.vertices.injective.ne (Geometry.FiniteComplex.FiniteCyclicList.rotate_ne (by have := P.size_ge; omega) u).symm
    have sub : ({P.vertices u,P.vertices (next u)} : Finset (Fin n)) ⊆ P.inside u := by
      simpa only [Finset.insert_subset_iff, Finset.singleton_subset_iff] using P.inside_edge u
    exact Finset.mem_biUnion.mpr ⟨P.inside u, (Finset.mem_filter.mp (P.inside_mem u)).1,
      Finset.mem_powersetCard.mpr ⟨sub, Finset.card_pair ne⟩⟩
  obtain ⟨_, _, _, e, C, ha, radius, actualFaces, _⟩ := recurs 1 zero_lt_one
  have actualEdges : diskEdges K.1 = voronoiEdges e :=
    (congrArg diskEdges actualFaces.symm).trans (normalized_edges C ha.normalized radius)
  have qInterior : Q = interiorSites e := by
    ext x
    rw [mem_interiorSites, ha.boundary_labels]
    exact ⟨fun hx hy => Finset.disjoint_left.mp disjoint hx hy,
      fun hx => (Finset.mem_union.mp (complete ▸ Finset.mem_univ x)).resolve_right hx⟩
  have lift {x y : Fin n} (h : {x,y} ∈ diskEdges K.1) : VoronoiAdjacent e x y :=
    (pair_mem_voronoiEdges_iff e x y).mp (actualEdges ▸ h)
  have pq : VoronoiAdjacent e p q := lift (side i)
  have qs : VoronoiAdjacent e q s := lift (side j)
  have st : VoronoiAdjacent e s t := lift (side k)
  have tp : VoronoiAdjacent e t p := lift (by simpa only [Finset.pair_comm] using chord)
  let path : (siteGraph e).Walk p p := .cons pq (.cons qs (.cons st (.cons tp .nil)))
  let chain := walkChain path
  have supported {u : Fin n} (hu : u ∈ path.support) : u ∈ boundary := by
    change u ∈ [p,q,s,t,p] at hu
    simpa [boundary, or_assoc, or_left_comm, or_comm] using hu
  obtain ⟨coef, fill, outside_zero⟩ := exists_patch_filling ha.normalized Q qInterior.le
    (qInterior.symm ▸ (Finset.sdiff_subset : deepSites e ⊆ interiorSites e))
    chain (closedWalk_cycle path) (walkChain_support Q path (fun _ hz => boundary_inQ (supported hz)))
  have chain_apply (u : Edge e) :
      chain u = atom (edgeOfAdjacent pq) u + atom (edgeOfAdjacent qs) u +
        atom (edgeOfAdjacent st) u + atom (edgeOfAdjacent tp) u := by
    simp [chain, path, Pi.add_apply, add_assoc]
  have chain_zero (x : Fin n) (hx : x ∉ boundary) (u : Edge e) (xu : x ∈ u.val) :
      edgeCoefficient coef u = 0 := by
    rw [edgeCoefficient_of_filling coef chain fill, chain_apply]
    have vanishes {a b : Fin n} (ab : VoronoiAdjacent e a b)
        (am : a ∈ boundary) (bm : b ∈ boundary) : atom (edgeOfAdjacent ab) u = 0 := by
      apply ite_eq_right
      intro h
      rw [h] at xu
      have : x = a ∨ x = b := by simpa [edgeOfAdjacent] using xu
      exact hx (this.elim (fun h => h.symm ▸ am) (fun h => h.symm ▸ bm))
    simp [vanishes pq (by simp [boundary]) (by simp [boundary]),
      vanishes qs (by simp [boundary]) (by simp [boundary]),
      vanishes st (by simp [boundary]) (by simp [boundary]),
      vanishes tp (by simp [boundary]) (by simp [boundary])]
  let outer (u : Fin P.size) : VoronoiFace e :=
    ⟨{P.vertices u, P.vertices (next u), P.supporter u}, actualFaces.symm ▸ P.outside u⟩
  have outer_zero (u : Fin P.size) : coef (outer u) = 0 := by
    apply outside_zero
    intro included
    exact Finset.disjoint_left.mp disjoint (included (by simp [outer])) (P.genuine_owner u)
  let middle : VoronoiFace e := ⟨P.inside j, actualFaces.symm ▸ (Finset.mem_filter.mp (P.inside_mem j)).1⟩
  have middleQ : middle.val ⊆ Q := (Finset.mem_filter.mp (P.inside_mem j)).2
  have middle_ne : middle ≠ outer j := by
    intro same
    exact Finset.disjoint_left.mp disjoint
      (middleQ (same.symm ▸ (by simp [outer] : P.supporter j ∈ (outer j).val))) (P.genuine_owner j)
  let rib := edgeOfAdjacent qs
  have onMiddle : touch middle rib := by
    simpa only [touch, rib, edgeOfAdjacent, Finset.insert_subset_iff, Finset.singleton_subset_iff] using P.inside_edge j
  have onOuter : touch (outer j) rib := by
    simp [touch, rib, edgeOfAdjacent, outer, q, s, k]
  have both : ({middle,outer j} : Finset (VoronoiFace e)) ⊆ Finset.univ.filter fun f => touch f rib := by
    simp [Finset.insert_subset_iff, onMiddle, onOuter]
  have only : (Finset.univ.filter fun f => touch f rib) = {middle,outer j} :=
    (Finset.eq_of_subset_of_card_le both (by
      rw [Finset.card_pair middle_ne]
      exact touching_faces_card_le_two ha.normalized rib)).symm
  have middle_chain : chain rib = 1 := by
    have neq₁ : rib ≠ edgeOfAdjacent pq := by
      intro h
      have hm : p ∈ rib.val := h.symm ▸ (by simp [edgeOfAdjacent])
      simp [rib, edgeOfAdjacent, p_q, p_s] at hm
    have neq₃ : rib ≠ edgeOfAdjacent st := by
      intro h
      have hm : q ∈ (edgeOfAdjacent st).val := h ▸ (by simp [rib, edgeOfAdjacent])
      simp [edgeOfAdjacent, qs.1, q_t] at hm
    have neq₄ : rib ≠ edgeOfAdjacent tp := by
      intro h
      have hm : q ∈ (edgeOfAdjacent tp).val := h ▸ (by simp [rib, edgeOfAdjacent])
      simp [edgeOfAdjacent, p_q.symm, q_t] at hm
    rw [chain_apply]
    simp [atom, neq₁, neq₃, neq₄, rib]
  have middle_selected : coef middle ≠ 0 := by
    have hc := edgeCoefficient_of_filling coef chain fill rib
    rw [edgeCoefficient_eq_filter, only, Finset.sum_insert (by simpa using middle_ne),
      Finset.sum_singleton, outer_zero, add_zero, middle_chain] at hc
    rw [hc]
    decide
  let deep := (Q \ ownerShell Q (positiveOwners d) (diskEdges K.1)).filter
    (fun x => ∃ f : VoronoiFace e, x ∈ f.val ∧ coef f ≠ 0)
  have selected {f : VoronoiFace e} (hf : coef f ≠ 0) {x : Fin n} (hx : x ∈ f.val) :
      x ∈ boundary ∪ deep := by
    by_cases hb : x ∈ boundary
    · exact Finset.mem_union_left _ hb
    have inside : f.val ⊆ Q := by
      by_contra h
      exact hf (outside_zero f h)
    have hs : x ∉ ownerShell Q (positiveOwners d) (diskEdges K.1) := by
      intro h
      rw [← P.vertex_set] at h
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp h
      exact hf (incident_faces_zero_of_one_zero ha.normalized coef (P.vertices u) (chain_zero _ hb)
        (outer u) (by simp [outer]) (outer_zero u) f hx)
    exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨inside hx, hs⟩, f, hx, hf⟩)
  refine ⟨deep, Finset.filter_subset _ _, fun x hx => selected middle_selected hx, ?_⟩
  intro x hx y hy
  obtain ⟨xDeep, f, xf, fs⟩ := Finset.mem_filter.mp hx
  have hxOutside : x ∉ boundary := by
    intro xb
    simp only [boundary, Finset.mem_insert, Finset.mem_singleton] at xb
    rcases xb with eq | eq | eq | eq
    all_goals exact (Finset.mem_sdiff.mp xDeep).2 (eq.symm ▸ shell_mem _)
  obtain ⟨g, hg, sub⟩ := Finset.mem_biUnion.mp hy
  let face : VoronoiFace e := ⟨g, actualFaces.symm ▸ hg⟩
  have xface : x ∈ face.val := (Finset.mem_powersetCard.mp sub).1 (by simp)
  have yface : y ∈ face.val := (Finset.mem_powersetCard.mp sub).1 (by simp)
  have gs : coef face ≠ 0 := fun h0 =>
    fs (incident_faces_zero_of_one_zero ha.normalized coef x (chain_zero x hxOutside) face xface h0 f xf)
  exact selected gs yface

/-- The genuine middle inside face at a three-step chord is an original
shell ear once the original eleven-shell deep sites have degree at least five. -/
theorem inside_ear_of_three_step_chord {n : ℕ} {d : Fin n → Point} {mark : Fin n → Rim} {r : ℝ}
    {K : DiagramLabels n} {Q : Finset (Fin n)} (recurs : Recurs d mark r K)
    (P : ShellPatch (positiveOwners d) Q K.1) (size : P.size = 11) (sites : Q.card = 14)
    (disjoint : Disjoint Q (positiveOwners d)) (complete : Q ∪ positiveOwners d = Finset.univ)
    (degree : ∀ x ∈ Q \ ownerShell Q (positiveOwners d) (diskEdges K.1),
      5 ≤ (Finset.univ.filter fun y => {x,y} ∈ diskEdges K.1).card)
    (i : Fin P.size)
    (chord : {P.vertices i, P.vertices (finRotate P.size (finRotate P.size (finRotate P.size i)))} ∈
      diskEdges K.1) :
    let j := finRotate P.size i
    P.inside j = shellEar P i ∨ P.inside j = shellEar P j := by
  classical
  let j := finRotate P.size i
  let boundary := insert (P.vertices i) (shellEar P j)
  obtain ⟨deep, within, middle, neighbors⟩ := three_step_cap_support recurs P size disjoint complete i chord
  change P.inside j ⊆ boundary ∪ deep at middle
  have boundary_card : boundary.card ≤ 4 := by
    have ear : (shellEar P j).card ≤ 3 := by
      unfold shellEar
      exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right
        ((Finset.card_insert_le _ _).trans (by simp)) 1)
    exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ear 1)
  have deep_card : deep.card ≤ 3 := by
    apply (Finset.card_le_card within).trans
    have shellIn : ownerShell Q (positiveOwners d) (diskEdges K.1) ⊆ Q := Finset.filter_subset _ _
    rw [Finset.card_sdiff_of_subset shellIn, ← P.size_eq, size, sites]
  have empty := short_cap_deep_empty_of_neighbor_support recurs boundary deep boundary_card deep_card
    (fun x hx => degree x (within hx)) neighbors
  rw [empty, Finset.union_empty] at middle
  have triangles (f : Finset (Fin n)) (hf : f ∈ K.1) : f.card = 3 := (recurs.face_incidences hf).1
  have prev : (finRotate P.size).symm j = i := Equiv.symm_apply_apply _ _
  have supported : P.inside j ⊆ insert (P.vertices ((finRotate P.size).symm j)) (shellEar P j) := by
    rw [prev]
    exact middle
  have ear := inside_ear_of_short_cap P triangles j supported
  simpa only [prev] using ear

private theorem eleven_span {k : ℕ} (size : k = 11) (u v : Fin k) (distinct : u ≠ v) :
    ∃ (i : Fin k) (l : Fin 5),
      ({u,v} : Finset (Fin k)) = {i, ((finRotate k : Fin k → Fin k)^[l.val + 1]) i} := by
  subst k
  have finite : ∀ a b : Fin 11, a ≠ b → ∃ (i : Fin 11) (l : Fin 5),
      ({a,b} : Finset (Fin 11)) = {i, ((finRotate 11 : Fin 11 → Fin 11)^[l.val + 1]) i} := by
    decide +kernel
  exact finite u v distinct

/-- Once the four- and five-step diagonals and the actual three-point ears
are excluded, every edge between two shell sites is a rim edge. -/
theorem chordless_of_no_long_chord_or_ear {n : ℕ} {d : Fin n → Point} {mark : Fin n → Rim} {r : ℝ}
    {K : DiagramLabels n} {Q : Finset (Fin n)} (recurs : Recurs d mark r K)
    (P : ShellPatch (positiveOwners d) Q K.1) (size : P.size = 11) (sites : Q.card = 14)
    (disjoint : Disjoint Q (positiveOwners d)) (complete : Q ∪ positiveOwners d = Finset.univ)
    (degree : ∀ x ∈ Q \ ownerShell Q (positiveOwners d) (diskEdges K.1),
      5 ≤ (Finset.univ.filter fun y => {x,y} ∈ diskEdges K.1).card)
    (noLong : ∀ (i : Fin P.size) (steps : ℕ), (steps = 4 ∨ steps = 5) →
      ({P.vertices i, P.vertices (((finRotate P.size : Fin P.size → Fin P.size)^[steps]) i)} :
        Finset (Fin n)) ∉ diskEdges K.1)
    (noEar : ∀ i, shellEar P i ∉ onBlock K.1 Q) :
    ∀ e ∈ onBlock (diskEdges K.1) Q,
      e ⊆ ownerShell Q (positiveOwners d) (diskEdges K.1) → e ∈ cyclicEdges P.vertices := by
  classical
  intro e he shell
  have actual := (Finset.mem_filter.mp he).1
  obtain ⟨f,_,edge⟩ := Finset.mem_biUnion.mp actual
  obtain ⟨a,b,ne,rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp edge).2
  rw [← P.vertex_set] at shell
  obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp (shell (by simp : a ∈ ({a,b} : Finset (Fin n))))
  obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp (shell (by simp : b ∈ ({P.vertices u,b} : Finset (Fin n))))
  obtain ⟨i,l,ends⟩ := eleven_span size u v (fun eq => ne (congrArg P.vertices eq))
  have labels := congrArg (Finset.image P.vertices) ends
  simp only [Finset.image_insert, Finset.image_singleton] at labels
  rw [labels] at actual ⊢
  fin_cases l
  · exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
  · have ear := (inside_of_two_step_chord recurs P i actual).1
    exact (noEar i (ear ▸ P.inside_mem i)).elim
  · have ear := inside_ear_of_three_step_chord recurs P size sites disjoint complete degree i actual
    rcases ear with ear | ear
    · exact (noEar i (ear ▸ P.inside_mem _)).elim
    · exact (noEar _ (ear ▸ P.inside_mem _)).elim
  · exact (noLong i 4 (Or.inl rfl) actual).elim
  · exact (noLong i 5 (Or.inr rfl) actual).elim

end DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven
