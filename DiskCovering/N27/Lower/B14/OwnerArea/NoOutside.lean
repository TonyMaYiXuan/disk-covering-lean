module

public import DiskCovering.N27.Lower.B14.OwnerArea.RealBounds
public import DiskCovering.N27.Lower.Classification.Bundle03
public import DiskCovering.N27.Lower.Classification.OwnerWindows
public import DiskCovering.N27.Lower.Classification.Bundle01
public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling
public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiNoSeparatingTriangle
public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiBoundaryLink
public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink
public import DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
public import DiskCovering.Geometry.UnitDiskVoronoi.Graph

@[expose] public section

/-!
Nonowner connectivity and elimination of outside-block nonowners (`outsideBlock = ∅`)
for any 14-owner competitor (`B14`). Uses the continuous Voronoi F₂ cycle-filling
theorem, 4-cycle quadrilateral cut (`cutVertices.card ≤ 1`), degree-4 nonowner
exclusion (`RealBounds.no_deg4_nonowner`), and common owner-window bounds.
-/
namespace DiskCovering.N27.Lower.B14.OwnerArea.NoOutside
open DiskCovering.Geometry.Basic (length sqNorm vsub)
open DiskCovering.Geometry.UnitDiskVoronoi (unitBoundaryCells)

open _root_.DiskCovering
open DiskCovering.N27.Lower.Classification
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiBoundaryLink
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiNoSeparatingTriangle
open DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open DiskCovering.N27.Lower.B14.OwnerArea.RealBounds
open scoped Classical BigOperators

noncomputable section

private theorem mem_owners_iff_boundary {R : ℝ} (C : ActualCompetitor R) (v : Fin C.siteCount) :
    v ∈ C.owners ↔ v ∈ unitBoundaryCells C.centers := by
  rw [C.ownerCycle_exact, C.ownerCycle.owner_range]

private theorem mem_nonowners_iff_not_owner {R : ℝ} (C : ActualCompetitor R) (v : Fin C.siteCount) :
    v ∈ DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.interiorSites C.centers ↔ v ∉ C.owners := by
  rw [mem_owners_iff_boundary]
  simp [DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.interiorSites]

private theorem pair_faces_card_le_two {n : ℕ} {c : Fin n → Point} {r : ℝ}
    (h : DiskCovering.Geometry.Radial.RadialNormalization.NormalizedCover c r) {u v : Fin n} (huv : u ≠ v) :
    (Finset.univ.filter (fun f : VoronoiFace c => u ∈ f.val ∧ v ∈ f.val)).card ≤ 2 := by
  let S1 := Finset.univ.filter (fun f : VoronoiFace c =>
    (u, v) ∈ directedEdges (positiveTriangle f))
  let S2 := Finset.univ.filter (fun f : VoronoiFace c =>
    (v, u) ∈ directedEdges (positiveTriangle f))
  have hS1 : S1.card ≤ 1 := Finset.card_le_one.mpr fun f₁ hf₁ f₂ hf₂ => by
    have h1 := (Finset.mem_filter.mp hf₁).2
    have h2 := (Finset.mem_filter.mp hf₂).2
    exact directed_edge_unique h f₁ f₂ (u, v) h1 h2
  have hS2 : S2.card ≤ 1 := Finset.card_le_one.mpr fun f₁ hf₁ f₂ hf₂ => by
    have h1 := (Finset.mem_filter.mp hf₁).2
    have h2 := (Finset.mem_filter.mp hf₂).2
    exact directed_edge_unique h f₁ f₂ (v, u) h1 h2
  have hsub : Finset.univ.filter (fun f : VoronoiFace c => u ∈ f.val ∧ v ∈ f.val) ⊆ S1 ∪ S2 := by
    intro f hf
    obtain ⟨_, hu, hv⟩ := Finset.mem_filter.mp hf
    have htri := directed_or_swap_iff (siteGraph c) (positiveTriangle f)
      (positiveTriangle_valid h f) u v
    rw [positiveTriangle_vertices] at htri
    rcases htri.mpr ⟨huv, hu, hv⟩ with hdir | hdir
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdir⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdir⟩)
  exact (Finset.card_le_card hsub).trans ((Finset.card_union_le S1 S2).trans (by omega))

private theorem zip_tail_idxOf_diff {V : Type*} [DecidableEq V] :
    ∀ (xs : List V), xs.Nodup → ∀ {a b : V},
      s(a, b) ∈ (xs.zip xs.tail).map (fun ab => s(ab.1, ab.2)) →
      xs.idxOf a + 1 = xs.idxOf b ∨ xs.idxOf b + 1 = xs.idxOf a
  | [], _, _, _, h => by simp at h
  | [_], _, _, _, h => by simp at h
  | x :: y :: t, hnd, a, b, h => by
      simp only [List.tail_cons, List.zip_cons_cons, List.map_cons, List.mem_cons] at h
      have hnd_tail : (y :: t).Nodup := (List.nodup_cons.mp hnd).2
      have hx_not : x ∉ y :: t := (List.nodup_cons.mp hnd).1
      rcases h with hxy | hrest
      · rw [Sym2.eq_iff] at hxy
        have hne : x ≠ y := fun he => hx_not (he ▸ List.mem_cons_self)
        rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · left; simp [hne]
        · right; simp [hne]
      · have ih := zip_tail_idxOf_diff (y :: t) hnd_tail hrest
        obtain ⟨⟨p, q⟩, hpq, hsym⟩ := List.mem_map.mp hrest
        have hax : a ≠ x ∧ b ≠ x := by
          rw [Sym2.eq_iff] at hsym
          rcases hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨fun h => hx_not (h ▸ (List.of_mem_zip hpq).1),
              fun h => hx_not (h ▸ List.mem_cons_of_mem y (List.of_mem_zip hpq).2)⟩
          · exact ⟨fun h => hx_not (h ▸ List.mem_cons_of_mem y (List.of_mem_zip hpq).2),
              fun h => hx_not (h ▸ (List.of_mem_zip hpq).1)⟩
        have idx_cons : ∀ z, z ≠ x → (x :: y :: t).idxOf z = (y :: t).idxOf z + 1 := fun z hz => by
          rw [List.idxOf_cons_ne _ hz.symm]
        rw [idx_cons a hax.1, idx_cons b hax.2]
        omega

private theorem no_four_cycle_in_linear_link {V : Type*} [DecidableEq V]
    (xs : List V) (hnodup : xs.Nodup) (hmem : ∀ x : V, x ∈ xs)
    {G : SimpleGraph V}
    (hadj : ∀ x y : V, G.Adj x y ↔ s(x, y) ∈ (xs.zip xs.tail).map (fun ab => s(ab.1, ab.2)))
    {p₀ p₁ p₂ p₃ : V}
    (hp01 : p₀ ≠ p₁) (hp12 : p₁ ≠ p₂) (hp23 : p₂ ≠ p₃) (hp30 : p₃ ≠ p₀)
    (hp02 : p₀ ≠ p₂) (hp13 : p₁ ≠ p₃)
    (ha01 : G.Adj p₀ p₁) (ha12 : G.Adj p₁ p₂) (ha23 : G.Adj p₂ p₃) (ha30 : G.Adj p₃ p₀) : False := by
  have step (u v w : V) (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
      (hminv : xs.idxOf u ≤ xs.idxOf v) (hminw : xs.idxOf u ≤ xs.idxOf w)
      (hguv : G.Adj u v) (hguw : G.Adj u w) : False := by
    have hv := zip_tail_idxOf_diff xs hnodup ((hadj u v).mp hguv)
    have hw := zip_tail_idxOf_diff xs hnodup ((hadj u w).mp hguw)
    have hneq_v : xs.idxOf u ≠ xs.idxOf v := fun h => huv ((List.idxOf_inj (hmem u)).mp h)
    have hneq_w : xs.idxOf u ≠ xs.idxOf w := fun h => huw ((List.idxOf_inj (hmem u)).mp h)
    have hidx_eq : xs.idxOf v = xs.idxOf w := by omega
    exact hvw ((List.idxOf_inj (hmem v)).mp hidx_eq)
  by_cases h0 : xs.idxOf p₀ ≤ xs.idxOf p₁ ∧ xs.idxOf p₀ ≤ xs.idxOf p₃
  · exact step p₀ p₁ p₃ hp01 hp30.symm hp13 h0.1 h0.2 ha01 ha30.symm
  · by_cases h1 : xs.idxOf p₁ ≤ xs.idxOf p₀ ∧ xs.idxOf p₁ ≤ xs.idxOf p₂
    · exact step p₁ p₀ p₂ hp01.symm hp12 hp02 h1.1 h1.2 ha01.symm ha12
    · by_cases h2 : xs.idxOf p₂ ≤ xs.idxOf p₁ ∧ xs.idxOf p₂ ≤ xs.idxOf p₃
      · exact step p₂ p₁ p₃ hp12.symm hp23 hp13 h2.1 h2.2 ha12.symm ha23
      · exact step p₃ p₀ p₂ hp30 hp23.symm hp02 (by omega) (by omega) ha30 ha23.symm

private theorem list_zip_reflTransGen {α : Type*} (R : α → α → Prop)
    (hsym : ∀ {x y}, R x y → R y x) :
    ∀ xs : List α, (∀ p ∈ xs.zip xs.tail, R p.1 p.2) →
      ∀ u ∈ xs, ∀ v ∈ xs, Relation.ReflTransGen R u v
  | [], _, _, hu, _, _ => by simp at hu
  | [_], _, u, hu, v, hv => by
      simp only [List.mem_singleton] at hu hv
      rw [hu, hv]
  | a :: b :: t, hadj, u, hu, v, hv => by
      have hab : R a b := hadj (a, b) (by simp)
      have htail : ∀ p ∈ (b :: t).zip t, R p.1 p.2 := fun p hp =>
        hadj p (by simp [List.zip_cons_cons, hp])
      have ih := list_zip_reflTransGen R hsym (b :: t) htail
      have reach_b : ∀ x ∈ a :: b :: t, Relation.ReflTransGen R x b := fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hx
        · exact Relation.ReflTransGen.single hab
        · exact ih x hx b List.mem_cons_self
      have reach_from_b : ∀ x ∈ a :: b :: t, Relation.ReflTransGen R b x := fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hx
        · exact Relation.ReflTransGen.single (hsym hab)
        · exact ih b List.mem_cons_self x hx
      exact (reach_b u hu).trans (reach_from_b v hv)

private theorem zip_tail_reachable {V : Type*} {G : SimpleGraph V} :
    ∀ xs : List V, (∀ p ∈ xs.zip xs.tail, G.Adj p.1 p.2) →
      ∀ u ∈ xs, ∀ v ∈ xs, G.Reachable u v
  | [], _, _, hu, _, _ => by simp at hu
  | [a], _, u, hu, v, hv => by
      simp only [List.mem_singleton] at hu hv
      rw [hu, hv]
  | a :: b :: t, hadj, u, hu, v, hv => by
      have hab : G.Adj a b := hadj (a, b) (by simp)
      have htail : ∀ p ∈ (b :: t).zip t, G.Adj p.1 p.2 := fun p hp =>
        hadj p (by simp [List.zip_cons_cons, hp])
      have ih := zip_tail_reachable (b :: t) htail
      have reach_b : ∀ x ∈ a :: b :: t, G.Reachable x b := fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hab.reachable
        · exact ih x hx b List.mem_cons_self
      exact (reach_b u hu).trans (reach_b v hv).symm

private theorem no_four_cycle_in_activeLink {R : ℝ} (C : ActualCompetitor R) (hB : C.owners.card = 14)
    {y : Fin C.siteCount} {p₀ p₁ p₂ p₃ : Neighbor C.centers y}
    (hp01 : p₀ ≠ p₁) (hp12 : p₁ ≠ p₂) (hp23 : p₂ ≠ p₃) (hp30 : p₃ ≠ p₀)
    (hp02 : p₀ ≠ p₂) (hp13 : p₁ ≠ p₃)
    (ha01 : (activeLink C.centers y).Adj p₀ p₁) (ha12 : (activeLink C.centers y).Adj p₁ p₂)
    (ha23 : (activeLink C.centers y).Adj p₂ p₃) (ha30 : (activeLink C.centers y).Adj p₃ p₀) : False := by
  have hnorm := C.prepared.normalizedCover
  by_cases hy_bd : y ∈ unitBoundaryCells C.centers
  · obtain ⟨k, rfl⟩ := (C.ownerCycle.owner_range y).mp hy_bd
    obtain ⟨xs, hnodup, _, _, _, hmem, hadj, _⟩ :=
      exists_ordered_boundary_link C.ownerCycle hnorm C.radius_lt_half k
    exact no_four_cycle_in_linear_link xs hnodup hmem hadj hp01 hp12 hp23 hp30 hp02 hp13
      ha01 ha12 ha23 ha30
  · have hy_non : y ∉ C.owners := fun h => hy_bd ((mem_owners_iff_boundary C y).mp h)
    obtain ⟨xs, hnodup, _, hmem, hadj, _⟩ := exists_ordered_internal_link hnorm hy_bd
    let G := activeLink C.centers y
    have hzip : ∀ p ∈ xs.zip xs.tail, G.Adj p.1 p.2 := fun p hp => by
      rw [hadj p.1 p.2]
      refine List.mem_map.mpr ⟨p, ?_, rfl⟩
      simp only [DiskCovering.Geometry.FiniteComplex.FiniteLinkOrder.cyclePairs, List.mem_append]
      exact Or.inl hp
    have hconn : ∀ u v : Neighbor C.centers y, G.Reachable u v := fun u v =>
      zip_tail_reachable xs hzip u (hmem u) v (hmem v)
    let A : Finset (Neighbor C.centers y) := {p₀, p₁, p₂, p₃}
    have hcardA : A.card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [hp01, hp02, hp30.symm]),
        Finset.card_insert_of_notMem (by simp [hp12, hp13]),
        Finset.card_insert_of_notMem (by simp [hp23]), Finset.card_singleton]
    have hclosed : ∀ w ∈ A, ∀ z, G.Adj w z → z ∈ A := by
      intro w hw z hzw
      have hdeg2 : G.degree w = 2 := activeLink_degree_two hnorm hy_bd w
      have htwo : ∀ a b : Neighbor C.centers y, a ≠ b → a ∈ A → b ∈ A →
          G.Adj w a → G.Adj w b → z ∈ A := by
        intro a b hab haA hbA hwa hwb
        have hsub : {a, b} ⊆ G.neighborFinset w := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> exact (SimpleGraph.mem_neighborFinset G w _).mpr (by assumption)
        have hcard2 : ({a, b} : Finset _).card = 2 := Finset.card_pair hab
        have heq := Finset.eq_of_subset_of_card_le hsub (by rw [SimpleGraph.card_neighborFinset_eq_degree, hdeg2, hcard2])
        have hzmem : z ∈ G.neighborFinset w := (SimpleGraph.mem_neighborFinset G w z).mpr hzw
        rw [← heq] at hzmem
        rcases Finset.mem_insert.mp hzmem with rfl | hzb
        · exact haA
        · rw [Finset.mem_singleton.mp hzb]; exact hbA
      simp only [A, Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl
      · exact htwo p₁ p₃ hp13 (by simp [A]) (by simp [A]) ha01 ha30.symm
      · exact htwo p₀ p₂ hp02 (by simp [A]) (by simp [A]) ha01.symm ha12
      · exact htwo p₁ p₃ hp13 (by simp [A]) (by simp [A]) ha12.symm ha23
      · exact htwo p₂ p₀ hp02.symm (by simp [A]) (by simp [A]) ha23.symm ha30
    have huniv : (Finset.univ : Finset (Neighbor C.centers y)) = A := by
      have reach_mem : ∀ {u v : Neighbor C.centers y}, u ∈ A → G.Reachable u v → v ∈ A := by
        intro u v hu ⟨w⟩
        induction w with
        | nil => exact hu
        | cons hadj_st _ ih => exact ih (hclosed _ hu _ hadj_st)
      ext z
      exact ⟨fun _ => reach_mem (Finset.mem_insert_self p₀ _) (hconn p₀ z), fun _ => Finset.mem_univ _⟩
    have hdeg4 : (neighbors C.centers y).card = 4 := by
      have hcard_univ : Fintype.card (Neighbor C.centers y) = 4 := by
        rw [← Finset.card_univ, huniv, hcardA]
      rw [← hcard_univ]
      refine Finset.card_bij (fun (j : Fin C.siteCount) _ => (⟨j, mem_neighbors.mp (by assumption)⟩ : Neighbor C.centers y))
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ he => congrArg Subtype.val he)
        (fun x _ => ⟨x.val, mem_neighbors.mpr x.property, Subtype.ext rfl⟩)
    exact no_deg4_nonowner C hB hy_non hdeg4

theorem four_cycle_has_diagonal {R : ℝ} (C : ActualCompetitor R) (hB : C.owners.card = 14)
    {a b c d : Fin C.siteCount}
    (hab : a ≠ b) (hbc : b ≠ c) (hcd : c ≠ d) (hda : d ≠ a) (hac : a ≠ c) (hbd : b ≠ d)
    (eadj01 : VoronoiAdjacent C.centers a b) (eadj12 : VoronoiAdjacent C.centers b c)
    (eadj23 : VoronoiAdjacent C.centers c d) (eadj30 : VoronoiAdjacent C.centers d a) :
    VoronoiAdjacent C.centers a c ∨ VoronoiAdjacent C.centers b d := by
  by_contra hno
  rw [not_or] at hno
  rcases hno with ⟨hno_ac, hno_bd⟩
  have : NeZero C.siteCount := ⟨by
    have hpos : 0 < C.owners.card := by rw [hB]; decide
    obtain ⟨o, _⟩ := Finset.card_pos.mp hpos
    exact Fin.pos o |>.ne'⟩
  let e01 : Edge C.centers := edgeOfAdjacent eadj01
  let e12 : Edge C.centers := edgeOfAdjacent eadj12
  let e23 : Edge C.centers := edgeOfAdjacent eadj23
  let e30 : Edge C.centers := edgeOfAdjacent eadj30
  have he_val01 : e01.val = {a, b} := rfl
  have he_val12 : e12.val = {b, c} := rfl
  have he_val23 : e23.val = {c, d} := rfl
  have he_val30 : e30.val = {d, a} := rfl
  have hne01_12 : e01 ≠ e12 := fun h => by
    have ha_in : a ∈ e12.val := by rw [← h, he_val01]; simp
    rw [he_val12] at ha_in
    rcases Finset.mem_insert.mp ha_in with h1 | h1
    · exact hab h1
    · exact hac (Finset.mem_singleton.mp h1)
  have hne01_23 : e01 ≠ e23 := fun h => by
    have ha_in : a ∈ e23.val := by rw [← h, he_val01]; simp
    rw [he_val23] at ha_in
    rcases Finset.mem_insert.mp ha_in with h1 | h1
    · exact hac h1
    · exact hda (Finset.mem_singleton.mp h1).symm
  have hne01_30 : e01 ≠ e30 := fun h => by
    have hb_in : b ∈ e30.val := by rw [← h, he_val01]; simp
    rw [he_val30] at hb_in
    rcases Finset.mem_insert.mp hb_in with h1 | h1
    · exact hbd h1
    · exact hab (Finset.mem_singleton.mp h1).symm
  have hne12_23 : e12 ≠ e23 := fun h => by
    have hb_in : b ∈ e23.val := by rw [← h, he_val12]; simp
    rw [he_val23] at hb_in
    rcases Finset.mem_insert.mp hb_in with h1 | h1
    · exact hbc h1
    · exact hbd (Finset.mem_singleton.mp h1)
  have hne12_30 : e12 ≠ e30 := fun h => by
    have hb_in : b ∈ e30.val := by rw [← h, he_val12]; simp
    rw [he_val30] at hb_in
    rcases Finset.mem_insert.mp hb_in with h1 | h1
    · exact hbd h1
    · exact hab (Finset.mem_singleton.mp h1).symm
  have hne23_30 : e23 ≠ e30 := fun h => by
    have hc_in : c ∈ e30.val := by rw [← h, he_val23]; simp
    rw [he_val30] at hc_in
    rcases Finset.mem_insert.mp hc_in with h1 | h1
    · exact hcd h1
    · exact hac (Finset.mem_singleton.mp h1).symm
  let E4 : Finset (Edge C.centers) := {e01, e12, e23, e30}
  let cycle : Edge C.centers → ZMod 2 := fun e => if e ∈ E4 then 1 else 0
  have hcycle : (DiskCovering.Geometry.FiniteComplex.FiniteCycleFilling.incidence (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling.Edge.src (c := C.centers)) DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling.Edge.dst).mulVecLin cycle = 0 := by
    ext v
    rw [Matrix.mulVecLin_apply, Pi.zero_apply]
    change ∑ e : Edge C.centers,
      DiskCovering.Geometry.FiniteComplex.FiniteCycleFilling.incidence DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling.Edge.src DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling.Edge.dst v e * cycle e = 0
    have hzero : ∀ e : Edge C.centers, e ∉ E4 →
        DiskCovering.Geometry.FiniteComplex.FiniteCycleFilling.incidence DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling.Edge.src DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling.Edge.dst v e * cycle e = 0 := fun e he => by
      simp [cycle, he]
    rw [← Finset.sum_subset (Finset.subset_univ E4) (fun e _ he => hzero e he)]
    have hterm (e : Edge C.centers) (he : e ∈ E4) :
        DiskCovering.Geometry.FiniteComplex.FiniteCycleFilling.incidence DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling.Edge.src DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling.Edge.dst v e * cycle e =
          if v ∈ e.val then (1 : ZMod 2) else 0 := by
      rw [DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling.incidence_entry]
      simp [cycle, he]
    rw [Finset.sum_congr rfl hterm]
    rw [Finset.sum_insert (by simp [hne01_12, hne01_23, hne01_30]),
      Finset.sum_insert (by simp [hne12_23, hne12_30]),
      Finset.sum_insert (by simp [hne23_30]),
      Finset.sum_singleton]
    rw [he_val01, he_val12, he_val23, he_val30]
    by_cases hva : v = a
    · subst hva; simp [hab, hac, hda.symm]
    · by_cases hvb : v = b
      · subst hvb; simp [hab.symm, hbc, hbd]
      · by_cases hvc : v = c
        · subst hvc; simp [hac.symm, hbc.symm, hcd]
        · by_cases hvd : v = d
          · subst hvd; simp [hda, hbd.symm, hcd.symm]
          · simp [hva, hvb, hvc, hvd]
  obtain ⟨coeff, hcoeff, _⟩ := existsUnique_actual_filling C.prepared.normalizedCover cycle hcycle
  let S : Finset C.Face := Finset.univ.filter (fun f => coeff f ≠ 0)
  have hS_parity (e : Edge C.centers) :
      ((S.filter (fun f => e.src ∈ f.val ∧ e.dst ∈ f.val)).card : ZMod 2) = cycle e := by
    have hsum := congrFun hcoeff e
    rw [Finset.sum_apply] at hsum
    have hf_term (f : C.Face) : (coeff f • faceBoundary f) e =
        if f ∈ S ∧ e.src ∈ f.val ∧ e.dst ∈ f.val then (1 : ZMod 2) else 0 := by
      have hz2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
      rcases hz2 (coeff f) with hf0 | hf1
      · have hnot : f ∉ S := by simp [S, hf0]
        simp [hf0, hnot]
      · have hmemS : f ∈ S := by simp [S, hf1]
        simp [hf1, hmemS, faceBoundary, touch_iff]
    simp_rw [hf_term] at hsum
    rw [← hsum]
    have hfilt : S.filter (fun f => e.src ∈ f.val ∧ e.dst ∈ f.val) =
        Finset.univ.filter (fun f => f ∈ S ∧ e.src ∈ f.val ∧ e.dst ∈ f.val) := by
      ext f; simp
    rw [hfilt, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl (fun f _ => by split_ifs <;> simp)
  have hedge_card (u v : Fin C.siteCount) (huv : u ≠ v) :
      (S.filter (fun f => u ∈ f.val ∧ v ∈ f.val)).card ≤ 2 := by
    have hsub : S.filter (fun f => u ∈ f.val ∧ v ∈ f.val) ⊆
        Finset.univ.filter (fun f : C.Face => u ∈ f.val ∧ v ∈ f.val) := fun f hf => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf ⊢; exact hf.2
    exact (Finset.card_le_card hsub).trans (pair_faces_card_le_two C.prepared.normalizedCover huv)
  have hS_pair_eq_one (e : Edge C.centers) (he : e ∈ E4) :
      (S.filter (fun f => e.src ∈ f.val ∧ e.dst ∈ f.val)).card = 1 := by
    have hp := hS_parity e
    have hc1 : cycle e = 1 := by simp [cycle, he]
    rw [hc1] at hp
    have hle := hedge_card e.src e.dst e.src_ne_dst
    have hmod : (S.filter (fun f => e.src ∈ f.val ∧ e.dst ∈ f.val)).card % 2 = 1 := by
      have h0 := congrArg ZMod.val hp
      have hval1 : ZMod.val (1 : ZMod 2) = 1 := rfl
      simpa [hval1] using h0
    omega
  have hS_pair_eq_one_uv {u v : Fin C.siteCount} (huv : u ≠ v) (hadj : VoronoiAdjacent C.centers u v)
      (he4 : edgeOfAdjacent hadj ∈ E4) :
      (S.filter (fun f => u ∈ f.val ∧ v ∈ f.val)).card = 1 := by
    let e := edgeOfAdjacent hadj
    have heq : S.filter (fun f => u ∈ f.val ∧ v ∈ f.val) =
        S.filter (fun f => e.src ∈ f.val ∧ e.dst ∈ f.val) := by
      ext f
      simp only [Finset.mem_filter]
      have hes : e.val = {e.src, e.dst} := e.val_eq
      have hev : e.val = {u, v} := rfl
      constructor <;> rintro ⟨hfS, h1, h2⟩ <;> refine ⟨hfS, ?_⟩
      · have hmem1 : e.src ∈ ({u, v} : Finset _) := by rw [← hev]; exact e.labels_mem 0
        have hmem2 : e.dst ∈ ({u, v} : Finset _) := by rw [← hev]; exact e.labels_mem 1
        rcases Finset.mem_insert.mp hmem1 with h | h <;> rcases Finset.mem_insert.mp hmem2 with h' | h'
        · exact False.elim (e.src_ne_dst (h.trans h'.symm))
        · rw [h, Finset.mem_singleton.mp h']; exact ⟨h1, h2⟩
        · rw [Finset.mem_singleton.mp h, h']; exact ⟨h2, h1⟩
        · exact False.elim (e.src_ne_dst ((Finset.mem_singleton.mp h).trans (Finset.mem_singleton.mp h').symm))
      · have hmem1 : u ∈ ({e.src, e.dst} : Finset _) := by rw [← hes, hev]; simp
        have hmem2 : v ∈ ({e.src, e.dst} : Finset _) := by rw [← hes, hev]; simp
        rcases Finset.mem_insert.mp hmem1 with h | h <;> rcases Finset.mem_insert.mp hmem2 with h' | h'
        · exact False.elim (huv (h.trans h'.symm))
        · rw [h, Finset.mem_singleton.mp h']; exact ⟨h1, h2⟩
        · rw [Finset.mem_singleton.mp h, h']; exact ⟨h2, h1⟩
        · exact False.elim (huv ((Finset.mem_singleton.mp h).trans (Finset.mem_singleton.mp h').symm))
    rw [heq]
    exact hS_pair_eq_one e he4
  have hcut : C.QuadCut S a b c d := by
    intro u v huv hcard1
    have hadj : VoronoiAdjacent C.centers u v := by
      have hpos : 0 < (S.filter (fun f => u ∈ f.val ∧ v ∈ f.val)).card := by omega
      obtain ⟨f, hf⟩ := Finset.card_pos.mp hpos
      have hf' := Finset.mem_filter.mp hf
      exact C.face_adjacency f hf'.2.1 hf'.2.2 huv
    let e := edgeOfAdjacent hadj
    by_cases he4 : e ∈ E4
    · have hes : e.val = {u, v} := rfl
      have mem_pair (x y : Fin C.siteCount) (hx : e.val = {x, y})
          (hs : s(x, y) ∈ DiskCovering.Geometry.Circle.QuadrilateralRegion.edges a b c d) :
          s(u, v) ∈ DiskCovering.Geometry.Circle.QuadrilateralRegion.edges a b c d := by
        have he_uv : ({u, v} : Finset _) = {x, y} := hes.symm.trans hx
        have hu : u ∈ ({x, y} : Finset _) := he_uv ▸ Finset.mem_insert_self u {v}
        have hv' : v ∈ ({x, y} : Finset _) :=
          he_uv ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self v)
        rcases Finset.mem_insert.mp hu with rfl | hu' <;>
          rcases Finset.mem_insert.mp hv' with rfl | hv''
        · exact False.elim (huv rfl)
        · rwa [Finset.mem_singleton.mp hv'']
        · rw [Finset.mem_singleton.mp hu', Sym2.eq_swap]; exact hs
        · exact False.elim (huv ((Finset.mem_singleton.mp hu').trans (Finset.mem_singleton.mp hv'').symm))
      simp only [E4, Finset.mem_insert, Finset.mem_singleton] at he4
      rcases he4 with h | h | h | h
      · exact mem_pair a b (h ▸ he_val01) (by simp [DiskCovering.Geometry.Circle.QuadrilateralRegion.edges])
      · exact mem_pair b c (h ▸ he_val12) (by simp [DiskCovering.Geometry.Circle.QuadrilateralRegion.edges])
      · exact mem_pair c d (h ▸ he_val23) (by simp [DiskCovering.Geometry.Circle.QuadrilateralRegion.edges])
      · exact mem_pair d a (h ▸ he_val30) (by simp [DiskCovering.Geometry.Circle.QuadrilateralRegion.edges])
    · exfalso
      have hp := hS_parity e
      have hc0 : cycle e = 0 := by simp [cycle, he4]
      rw [hc0] at hp
      have heq : S.filter (fun f => u ∈ f.val ∧ v ∈ f.val) =
          S.filter (fun f => e.src ∈ f.val ∧ e.dst ∈ f.val) := by
        ext f
        simp only [Finset.mem_filter]
        have hes : e.val = {e.src, e.dst} := e.val_eq
        have hev : e.val = {u, v} := rfl
        constructor <;> rintro ⟨hfS, h1, h2⟩ <;> refine ⟨hfS, ?_⟩
        · have hmem1 : e.src ∈ ({u, v} : Finset _) := by rw [← hev]; exact e.labels_mem 0
          have hmem2 : e.dst ∈ ({u, v} : Finset _) := by rw [← hev]; exact e.labels_mem 1
          rcases Finset.mem_insert.mp hmem1 with h | h <;> rcases Finset.mem_insert.mp hmem2 with h' | h'
          · exact False.elim (e.src_ne_dst (h.trans h'.symm))
          · rw [h, Finset.mem_singleton.mp h']; exact ⟨h1, h2⟩
          · rw [Finset.mem_singleton.mp h, h']; exact ⟨h2, h1⟩
          · exact False.elim (e.src_ne_dst ((Finset.mem_singleton.mp h).trans (Finset.mem_singleton.mp h').symm))
        · have hmem1 : u ∈ ({e.src, e.dst} : Finset _) := by rw [← hes, hev]; simp
          have hmem2 : v ∈ ({e.src, e.dst} : Finset _) := by rw [← hes, hev]; simp
          rcases Finset.mem_insert.mp hmem1 with h | h <;> rcases Finset.mem_insert.mp hmem2 with h' | h'
          · exact False.elim (huv (h.trans h'.symm))
          · rw [h, Finset.mem_singleton.mp h']; exact ⟨h1, h2⟩
          · rw [Finset.mem_singleton.mp h, h']; exact ⟨h2, h1⟩
          · exact False.elim (huv ((Finset.mem_singleton.mp h).trans (Finset.mem_singleton.mp h').symm))
      rw [← heq, hcard1] at hp
      exact absurd hp (by decide)
  have hcut_le := C.four_cycle_cut_card_le_one S eadj01 eadj12 eadj23 eadj30 hac hbd hcut
  have hface_edge : ∀ {u v : Fin C.siteCount} (huv : u ≠ v) (hadj : VoronoiAdjacent C.centers u v),
      edgeOfAdjacent hadj ∈ E4 →
      (u = a ∧ v = b ∨ u = b ∧ v = c ∨ u = c ∧ v = d ∨ u = d ∧ v = a) →
      ∃ f ∈ S, ∃ w ∈ C.cutVertices S a b c d, f.val = {w, u, v} := by
    intro u v huv hadj he4 hcase
    have hcard1 := hS_pair_eq_one_uv huv hadj he4
    obtain ⟨f, hf⟩ := Finset.card_pos.mp (by omega : 0 < (S.filter (fun f => u ∈ f.val ∧ v ∈ f.val)).card)
    obtain ⟨hfS, hu, hv⟩ := Finset.mem_filter.mp hf
    have hf3 : f.val.card = 3 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp f.property).1).2
    have hsub2 : {u, v} ⊆ f.val := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hu
      · rw [Finset.mem_singleton.mp hx]; exact hv
    have hne_rem : (f.val \ {u, v}).Nonempty := by
      rw [← Finset.card_pos, Finset.card_sdiff_of_subset hsub2, hf3, Finset.card_pair huv]
      omega
    obtain ⟨w, hw⟩ := hne_rem
    obtain ⟨hwf, hwnuv⟩ := Finset.mem_sdiff.mp hw
    have hwu : w ≠ u := fun h => hwnuv (by simp [h])
    have hwv : w ≠ v := fun h => hwnuv (by simp [h])
    have hw_not_abcd : w ∉ ({a, b, c, d} : Finset _) := by
      intro hmem
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rcases hmem with rfl | rfl | rfl | rfl
        · exact hwu rfl
        · exact hwv rfl
        · exact hno_ac (C.face_adjacency f hu hwf hac)
        · exact hno_bd (C.face_adjacency f hv hwf hbd)
      · rcases hmem with rfl | rfl | rfl | rfl
        · exact hno_ac (C.face_adjacency f hwf hv hac)
        · exact hwu rfl
        · exact hwv rfl
        · exact hno_bd (C.face_adjacency f hu hwf hbd)
      · rcases hmem with rfl | rfl | rfl | rfl
        · exact hno_ac (C.face_adjacency f hwf hu hac)
        · exact hno_bd (C.face_adjacency f hwf hv hbd)
        · exact hwu rfl
        · exact hwv rfl
      · rcases hmem with rfl | rfl | rfl | rfl
        · exact hwv rfl
        · exact hno_bd (C.face_adjacency f hwf hu hbd)
        · exact hno_ac (C.face_adjacency f hv hwf hac)
        · exact hwu rfl
    have hw_cut : w ∈ C.cutVertices S a b c d := by
      rw [Classification.ActualCompetitor.cutVertices, Finset.mem_sdiff]
      exact ⟨Finset.mem_biUnion.mpr ⟨f, hfS, hwf⟩, hw_not_abcd⟩
    have hf_eq : f.val = {w, u, v} := by
      symm
      refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) ?_
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact hwf
        · exact hu
        · exact hv
      · rw [Finset.card_insert_of_notMem (by simp [hwu, hwv]), Finset.card_pair huv, hf3]
    exact ⟨f, hfS, w, hw_cut, hf_eq⟩
  obtain ⟨f01, _, y, hy_cut, hf01⟩ :=
    hface_edge hab eadj01 (Finset.mem_insert_self _ _) (Or.inl ⟨rfl, rfl⟩)
  obtain ⟨f12, _, y12, hy12_cut, hf12⟩ :=
    hface_edge hbc eadj12 (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) (Or.inr (Or.inl ⟨rfl, rfl⟩))
  obtain ⟨f23, _, y23, hy23_cut, hf23⟩ :=
    hface_edge hcd eadj23
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
      (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
  obtain ⟨f30, _, y30, hy30_cut, hf30⟩ :=
    hface_edge hda eadj30
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))))
      (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
  have hy_uniq (z : Fin C.siteCount) (hz : z ∈ C.cutVertices S a b c d) : z = y := by
    by_contra hne
    have hsub : {y, z} ⊆ C.cutVertices S a b c d := by
      intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hw
      · exact hy_cut
      · rw [Finset.mem_singleton.mp hw]; exact hz
    have hle := Finset.card_le_card hsub
    rw [Finset.card_pair (Ne.symm hne)] at hle
    omega
  rw [hy_uniq y12 hy12_cut] at hf12
  rw [hy_uniq y23 hy23_cut] at hf23
  rw [hy_uniq y30 hy30_cut] at hf30
  have hy_not_abcd : y ∉ ({a, b, c, d} : Finset _) := (Finset.mem_sdiff.mp hy_cut).2
  have hya : y ≠ a := fun h => hy_not_abcd (by simp [h])
  have hyb : y ≠ b := fun h => hy_not_abcd (by simp [h])
  have hyc : y ≠ c := fun h => hy_not_abcd (by simp [h])
  have hyd : y ≠ d := fun h => hy_not_abcd (by simp [h])
  let pa : Neighbor C.centers y := ⟨a, C.face_adjacency f01 (by rw [hf01]; simp) (by rw [hf01]; simp) hya⟩
  let pb : Neighbor C.centers y := ⟨b, C.face_adjacency f01 (by rw [hf01]; simp) (by rw [hf01]; simp) hyb⟩
  let pc : Neighbor C.centers y := ⟨c, C.face_adjacency f12 (by rw [hf12]; simp) (by rw [hf12]; simp) hyc⟩
  let pd : Neighbor C.centers y := ⟨d, C.face_adjacency f23 (by rw [hf23]; simp) (by rw [hf23]; simp) hyd⟩
  have hpa_pb : pa ≠ pb := fun h => hab (congrArg Subtype.val h)
  have hpb_pc : pb ≠ pc := fun h => hbc (congrArg Subtype.val h)
  have hpc_pd : pc ≠ pd := fun h => hcd (congrArg Subtype.val h)
  have hpd_pa : pd ≠ pa := fun h => hda (congrArg Subtype.val h)
  have hpa_pc : pa ≠ pc := fun h => hac (congrArg Subtype.val h)
  have hpb_pd : pb ≠ pd := fun h => hbd (congrArg Subtype.val h)
  have ha01 : (activeLink C.centers y).Adj pa pb :=
    (activeLink_adj_iff pa pb).mpr
      ⟨hpa_pb, f01, by rw [hf01]; simp, by dsimp [pa]; rw [hf01]; simp, by dsimp [pb]; rw [hf01]; simp⟩
  have ha12 : (activeLink C.centers y).Adj pb pc :=
    (activeLink_adj_iff pb pc).mpr
      ⟨hpb_pc, f12, by rw [hf12]; simp, by dsimp [pb]; rw [hf12]; simp, by dsimp [pc]; rw [hf12]; simp⟩
  have ha23 : (activeLink C.centers y).Adj pc pd :=
    (activeLink_adj_iff pc pd).mpr
      ⟨hpc_pd, f23, by rw [hf23]; simp, by dsimp [pc]; rw [hf23]; simp, by dsimp [pd]; rw [hf23]; simp⟩
  have ha30 : (activeLink C.centers y).Adj pd pa :=
    (activeLink_adj_iff pd pa).mpr
      ⟨hpd_pa, f30, by rw [hf30]; simp, by dsimp [pd]; rw [hf30]; simp, by dsimp [pa]; rw [hf30]; simp⟩
  exact no_four_cycle_in_activeLink C hB hpa_pb hpb_pc hpc_pd hpd_pa hpa_pc hpb_pd
    ha01 ha12 ha23 ha30

private theorem zip_tail_append_singleton {V : Type*} :
    ∀ (l : List V) (x : V), (l ++ [x]).zip (l ++ [x]).tail =
      (l.zip l.tail) ++ match l.getLast? with | some b => [(b, x)] | none => []
  | [], _ => rfl
  | [y], _ => rfl
  | y :: z :: t, x => by
      have ih := zip_tail_append_singleton (z :: t) x
      simp only [List.cons_append, List.tail_cons, List.zip_cons_cons]
      exact congrArg ((y, z) :: ·) ih

private theorem cyclePairs_rotate_one {V : Type*} (x : V) :
    ∀ (xs : List V) (_hxs : xs ≠ []) (p : Sym2 V),
      p ∈ (DiskCovering.Geometry.FiniteComplex.FiniteLinkOrder.cyclePairs (x :: xs)).map (fun ab => s(ab.1, ab.2)) ↔
        p ∈ (DiskCovering.Geometry.FiniteComplex.FiniteLinkOrder.cyclePairs (xs ++ [x])).map (fun ab => s(ab.1, ab.2))
  | [], hxs, _ => False.elim (hxs rfl)
  | y :: t, _, p => by
      have hzip := zip_tail_append_singleton (y :: t) x
      have hhead : ((y :: t) ++ [x]).head? = some y := rfl
      have hlast : ((y :: t) ++ [x]).getLast? = some x := by
        rw [List.getLast?_append_of_ne_nil (y :: t) (by simp)]
        rfl
      have hcp1 : DiskCovering.Geometry.FiniteComplex.FiniteLinkOrder.cyclePairs (x :: y :: t) =
          (x, y) :: ((y :: t).zip t) ++
            match (y :: t).getLast? with | some b => [(b, x)] | none => [] := by
        simp only [DiskCovering.Geometry.FiniteComplex.FiniteLinkOrder.cyclePairs, DiskCovering.Geometry.FiniteComplex.FiniteLinkOrder.closingPair, List.head?_cons,
          List.getLast?_cons_cons, List.tail_cons, List.zip_cons_cons]
        cases (y :: t).getLast? <;> rfl
      have hcp2 : DiskCovering.Geometry.FiniteComplex.FiniteLinkOrder.cyclePairs ((y :: t) ++ [x]) =
          ((y :: t).zip t ++
            match (y :: t).getLast? with | some b => [(b, x)] | none => []) ++ [(x, y)] := by
        simp only [DiskCovering.Geometry.FiniteComplex.FiniteLinkOrder.cyclePairs, DiskCovering.Geometry.FiniteComplex.FiniteLinkOrder.closingPair, hzip, hhead, hlast]
        cases (y :: t).getLast? <;> rfl
      rw [hcp1, hcp2]
      simp only [List.map_append, List.map_cons, List.mem_append, List.mem_cons, List.map_nil,
        List.mem_nil_iff, or_false]
      tauto

private theorem cyclePairs_rotate {V : Type*} :
    ∀ (k : ℕ) (xs : List V) (_hlen : 1 ≤ xs.length) (p : Sym2 V),
      p ∈ (DiskCovering.Geometry.FiniteComplex.FiniteLinkOrder.cyclePairs (xs.rotate k)).map (fun ab => s(ab.1, ab.2)) ↔
        p ∈ (DiskCovering.Geometry.FiniteComplex.FiniteLinkOrder.cyclePairs xs).map (fun ab => s(ab.1, ab.2))
  | 0, xs, _, p => by simp
  | k + 1, [], hlen, _ => by simp at hlen
  | k + 1, x :: t, _, p => by
      rw [List.rotate_cons_succ]
      rcases t with _ | ⟨y, t'⟩
      · rw [List.nil_append, List.rotate_singleton]
      · have hlen1 : 1 ≤ ((y :: t') ++ [x]).length := by simp
        rw [cyclePairs_rotate k ((y :: t') ++ [x]) hlen1 p]
        exact (cyclePairs_rotate_one x (y :: t') (by simp) p).symm

private theorem cyclePairs_cons_adj {V : Type*} {p y : V} {t : List V}
    (hnd : (p :: y :: t).Nodup) {q : V}
    (hq : s(p, q) ∈ (DiskCovering.Geometry.FiniteComplex.FiniteLinkOrder.cyclePairs (p :: y :: t)).map (fun ab => s(ab.1, ab.2))) :
    q = y ∨ some q = (y :: t).getLast? := by
  have hcp : DiskCovering.Geometry.FiniteComplex.FiniteLinkOrder.cyclePairs (p :: y :: t) =
      (p, y) :: ((y :: t).zip t) ++
        match (y :: t).getLast? with | some l => [(l, p)] | none => [] := by
    simp only [DiskCovering.Geometry.FiniteComplex.FiniteLinkOrder.cyclePairs, DiskCovering.Geometry.FiniteComplex.FiniteLinkOrder.closingPair, List.head?_cons,
      List.getLast?_cons_cons, List.tail_cons, List.zip_cons_cons]
    cases (y :: t).getLast? <;> rfl
  rw [hcp] at hq
  simp only [List.map_append, List.map_cons, List.mem_append, List.mem_cons] at hq
  have hp_not : p ∉ y :: t := (List.nodup_cons.mp hnd).1
  rcases hq with (hpy | hzip) | hclose
  · rw [Sym2.eq_iff] at hpy
    rcases hpy with ⟨_, rfl⟩ | ⟨hxy, rfl⟩
    · exact Or.inl rfl
    · exact False.elim (hp_not (hxy ▸ List.mem_cons_self))
  · obtain ⟨⟨a, b⟩, hab, hsym⟩ := List.mem_map.mp hzip
    have ha : a ∈ y :: t := (List.of_mem_zip hab).1
    have hb : b ∈ y :: t := List.mem_cons_of_mem y (List.of_mem_zip hab).2
    rw [Sym2.eq_iff] at hsym
    rcases hsym with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact False.elim (hp_not ha)
    · exact False.elim (hp_not hb)
  · cases hlast : (y :: t).getLast? with
    | none => simp [hlast] at hclose
    | some l =>
      rw [hlast] at hclose
      simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hclose
      rw [Sym2.eq_iff] at hclose
      have hl : l ∈ y :: t := List.mem_of_getLast? hlast
      rcases hclose with ⟨hpl, _⟩ | ⟨_, rfl⟩
      · exact False.elim (hp_not (hpl ▸ hl))
      · exact Or.inr rfl

private theorem cycle_delete_contiguous_connected {V : Type*} [DecidableEq V]
    (xs : List V) (hnodup : xs.Nodup) (hlen : 3 ≤ xs.length) (hmem : ∀ x : V, x ∈ xs)
    {G : SimpleGraph V}
    (hadj : ∀ x y : V, G.Adj x y ↔ s(x, y) ∈ (DiskCovering.Geometry.FiniteComplex.FiniteLinkOrder.cyclePairs xs).map (fun ab => s(ab.1, ab.2)))
    (K : Finset V) (hK3 : K.card ≤ 3)
    (hK_arc :
      K.card ≤ 1 ∨
      (∃ u v, u ≠ v ∧ K = {u, v} ∧ G.Adj u v) ∨
      (∃ u₀ u₁ u₂, u₀ ≠ u₁ ∧ u₁ ≠ u₂ ∧ u₀ ≠ u₂ ∧ K = {u₀, u₁, u₂} ∧ G.Adj u₀ u₁ ∧ G.Adj u₁ u₂))
    {a b : V} (ha : a ∉ K) (hb : b ∉ K) :
    Relation.ReflTransGen (fun x y => x ∉ K ∧ y ∉ K ∧ G.Adj x y) a b := by
  have exists_rest : ∃ rest : List V, (∀ x ∈ rest, x ∉ K) ∧
      (∀ x ∉ K, x ∈ rest) ∧ (∀ p ∈ rest.zip rest.tail, G.Adj p.1 p.2) := by
    have rot_props (k : ℕ) :
        let l := xs.rotate k
        l.Nodup ∧ l.length = xs.length ∧ (∀ x, x ∈ l) ∧
          (∀ x y, G.Adj x y ↔ s(x, y) ∈ (DiskCovering.Geometry.FiniteComplex.FiniteLinkOrder.cyclePairs l).map (fun ab => s(ab.1, ab.2))) := by
      refine ⟨(List.rotate_perm xs k).nodup_iff.mpr hnodup, List.length_rotate _ _,
        fun x => List.mem_rotate.mpr (hmem x), fun x y => ?_⟩
      rw [hadj x y, cyclePairs_rotate k xs (by omega)]
    have rotate_head (x : V) (hx : x ∈ xs) :
        (xs.rotate (xs.idxOf x))[0]'(by rw [List.length_rotate]; omega) = x := by
      rw [List.getElem_rotate]
      have hlt : xs.idxOf x < xs.length := xs.idxOf_lt_length_iff.mpr hx
      simp only [Nat.zero_add, Nat.mod_eq_of_lt hlt]
      exact List.getElem_idxOf hlt
    have finish_from_prefix (l : List V) (hl_nd : l.Nodup) (hl_mem : ∀ x, x ∈ l)
        (hl_adj : ∀ x y, G.Adj x y ↔ s(x, y) ∈ (DiskCovering.Geometry.FiniteComplex.FiniteLinkOrder.cyclePairs l).map (fun ab => s(ab.1, ab.2)))
        (m : ℕ) (hm : (l.take m).toFinset = K) :
        ∃ rest : List V, (∀ x ∈ rest, x ∉ K) ∧
          (∀ x ∉ K, x ∈ rest) ∧ (∀ p ∈ rest.zip rest.tail, G.Adj p.1 p.2) := by
      let rest := l.drop m
      refine ⟨rest, ?_, ?_, ?_⟩
      · intro x hx hxK
        rw [← hm, List.mem_toFinset] at hxK
        have hdrop : x ∈ l.drop m := hx
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hxK
        obtain ⟨j, hj, hEq⟩ := List.mem_iff_getElem.mp hdrop
        have hi' : i < l.length := by have := List.length_take_le' m l; omega
        have hj' : m + j < l.length := by rw [List.length_drop] at hj; omega
        have h1 : (l.take m)[i] = l[i]'hi' := List.getElem_take
        have h2 : (l.drop m)[j] = l[m + j]'hj' := List.getElem_drop
        have hget : l[i]'hi' = l[m + j]'hj' := h1.symm.trans (hEq.symm.trans h2)
        have heq_idx := (hl_nd.getElem_inj_iff).mp hget
        have hil : i < m := by
          have := List.length_take_le m l; omega
        omega
      · intro x hxK
        have hxl : x ∈ l := hl_mem x
        rw [← List.take_append_drop m l, List.mem_append] at hxl
        rcases hxl with htake | hdrop
        · exfalso; apply hxK; rw [← hm, List.mem_toFinset]; exact htake
        · exact hdrop
      · intro p hp
        rw [hl_adj p.1 p.2]
        refine List.mem_map.mpr ⟨p, ?_, rfl⟩
        have hcons_zip : ∀ (z : V) (ls : List V),
            ∀ q ∈ ls.zip ls.tail, q ∈ (z :: ls).zip (z :: ls).tail := by
          intro z ls q hq
          cases ls with
          | nil => simp at hq
          | cons y ys =>
            simp only [List.tail_cons, List.zip_cons_cons, List.mem_cons]
            exact Or.inr hq
        have hdrop_zip : ∀ (k : ℕ) (zs : List V),
            ∀ q ∈ (zs.drop k).zip (zs.drop k).tail, q ∈ zs.zip zs.tail := by
          intro k zs
          induction k generalizing zs with
          | zero => intro q hq; simpa using hq
          | succ k ih =>
            cases zs with
            | nil => intro q hq; simp at hq
            | cons z zs' =>
              intro q hq
              simp only [List.drop_succ_cons] at hq
              exact hcons_zip z zs' q (ih zs' q hq)
        have hmem_zip : p ∈ l.zip l.tail := hdrop_zip m l p hp
        simp only [DiskCovering.Geometry.FiniteComplex.FiniteLinkOrder.cyclePairs, List.mem_append]
        exact Or.inl hmem_zip
    rcases hK_arc with hK1 | ⟨u, v, huv, rfl, huv_adj⟩ | ⟨u₀, u₁, u₂, h01, h12, h02, rfl, ha01, ha12⟩
    · by_cases hKe : K = ∅
      · refine ⟨xs, fun x _ hx => by simp [hKe] at hx, fun x _ => hmem x, fun p hp => ?_⟩
        rw [hadj p.1 p.2]
        exact List.mem_map.mpr ⟨p, by simp [DiskCovering.Geometry.FiniteComplex.FiniteLinkOrder.cyclePairs, hp], rfl⟩
      · obtain ⟨u, hu⟩ := Finset.nonempty_iff_ne_empty.mpr hKe
        have hKu : K = {u} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hu, fun x hx =>
          by_contra fun hne => by
            have h2 := Finset.card_le_card (show ({u, x} : Finset _) ⊆ K from fun z hz => by
              rcases Finset.mem_insert.mp hz with rfl | hz
              · exact hu
              · rw [Finset.mem_singleton.mp hz]; exact hx)
            rw [Finset.card_pair (Ne.symm hne)] at h2
            omega⟩
        have hk := rot_props (xs.idxOf u)
        rcases hrot_eq : xs.rotate (xs.idxOf u) with _ | ⟨x0, r⟩
        · have := hk.2.1; rw [hrot_eq] at this; simp at this; omega
        · have h0 := rotate_head u (hmem u)
          simp only [hrot_eq, List.getElem_cons_zero] at h0
          have hx0 : x0 = u := h0
          rw [hx0] at hrot_eq
          apply finish_from_prefix (u :: r) (hrot_eq ▸ hk.1) (fun x => hrot_eq ▸ hk.2.2.1 x)
            (fun x y => by rw [← hrot_eq]; exact hk.2.2.2 x y) 1
          simp [hKu]
    · have hk := rot_props (xs.idxOf u)
      rcases hrot_eq : xs.rotate (xs.idxOf u) with _ | ⟨x0, _ | ⟨y0, r0⟩⟩
      · have := hk.2.1; rw [hrot_eq] at this; simp at this; omega
      · have := hk.2.1; rw [hrot_eq] at this; simp at this; omega
      · have h0 := rotate_head u (hmem u)
        simp only [hrot_eq, List.getElem_cons_zero] at h0
        have hx0 : x0 = u := h0
        rw [hx0] at hrot_eq
        have hl_nd : (u :: y0 :: r0).Nodup := hrot_eq ▸ hk.1
        have hl_adj : ∀ x y, G.Adj x y ↔
            s(x, y) ∈ (DiskCovering.Geometry.FiniteComplex.FiniteLinkOrder.cyclePairs (u :: y0 :: r0)).map (fun ab => s(ab.1, ab.2)) :=
          fun x y => by rw [← hrot_eq]; exact hk.2.2.2 x y
        have huv' := (hl_adj u v).mp huv_adj
        rcases cyclePairs_cons_adj hl_nd huv' with rfl | hlast
        · apply finish_from_prefix (u :: v :: r0) hl_nd (fun x => hrot_eq ▸ hk.2.2.1 x) hl_adj 2
          simp [Finset.pair_comm]
        · let l1 := u :: y0 :: r0
          have hlen_l1 : 3 ≤ l1.length := by
            have hrot_len : (u :: y0 :: r0).length = xs.length := by rw [← hrot_eq]; exact hk.2.1
            change 3 ≤ (u :: y0 :: r0).length
            omega
          have hlast_el : l1.getLast (by simp) = v := by
            rw [List.getLast?_eq_some_getLast (by simp)] at hlast
            exact (Option.some.inj hlast).symm
          let l2 := l1.rotate (l1.length - 1)
          have hlen_l2 : l2.length = l1.length := List.length_rotate _ _
          have hlen_l : 3 ≤ l2.length := by omega
          have hl2_0 : l2[0] = v := by
            dsimp [l2]
            rw [List.getElem_rotate]
            have hmod : (0 + (l1.length - 1)) % l1.length = l1.length - 1 := by
              rw [Nat.zero_add, Nat.mod_eq_of_lt (Nat.sub_lt (by omega) Nat.one_pos)]
            simp_rw [hmod]
            rw [← List.getLast_eq_getElem]
            exact hlast_el
          have hl2_1 : l2[1] = u := by
            dsimp [l2]
            rw [List.getElem_rotate]
            have hmod : (1 + (l1.length - 1)) % l1.length = 0 := by
              rw [Nat.add_sub_cancel' (by omega), Nat.mod_self]
            simp_rw [hmod]
            rfl
          rcases hl2_eq : l2 with _ | ⟨a0, _ | ⟨a1, r2⟩⟩
          · rw [hl2_eq] at hlen_l; simp at hlen_l
          · rw [hl2_eq] at hlen_l; simp at hlen_l
          · have ha0 : a0 = v := by simpa [hl2_eq] using hl2_0
            have ha1 : a1 = u := by simpa [hl2_eq] using hl2_1
            have hl2_perm := List.rotate_perm l1 (l1.length - 1)
            have hl2_nd : l2.Nodup := hl2_perm.nodup_iff.mpr hl_nd
            have hl1_mem : ∀ x, x ∈ l1 := fun x => by
              have hx := hk.2.2.1 x; rwa [hrot_eq] at hx
            have hl2_mem : ∀ x, x ∈ l2 := fun x => hl2_perm.mem_iff.mpr (hl1_mem x)
            have hl2_adj : ∀ x y, G.Adj x y ↔ s(x, y) ∈ (DiskCovering.Geometry.FiniteComplex.FiniteLinkOrder.cyclePairs l2).map (fun ab => s(ab.1, ab.2)) :=
              fun x y => by rw [hl_adj x y, cyclePairs_rotate _ l1 (by omega) _]
            rw [ha0, ha1] at hl2_eq
            apply finish_from_prefix (v :: u :: r2) (hl2_eq ▸ hl2_nd) (fun x => hl2_eq ▸ hl2_mem x)
              (fun x y => by rw [← hl2_eq]; exact hl2_adj x y) 2
            simp [Finset.pair_comm]
    · have hk := rot_props (xs.idxOf u₁)
      rcases hrot_eq : xs.rotate (xs.idxOf u₁) with _ | ⟨x0, _ | ⟨y0, r0⟩⟩
      · have := hk.2.1; rw [hrot_eq] at this; simp at this; omega
      · have := hk.2.1; rw [hrot_eq] at this; simp at this; omega
      · have h0 := rotate_head u₁ (hmem u₁)
        simp only [hrot_eq, List.getElem_cons_zero] at h0
        have hx0 : x0 = u₁ := h0
        rw [hx0] at hrot_eq
        have hl_nd : (u₁ :: y0 :: r0).Nodup := hrot_eq ▸ hk.1
        have hl_adj : ∀ x y, G.Adj x y ↔
            s(x, y) ∈ (DiskCovering.Geometry.FiniteComplex.FiniteLinkOrder.cyclePairs (u₁ :: y0 :: r0)).map (fun ab => s(ab.1, ab.2)) :=
          fun x y => by rw [← hrot_eq]; exact hk.2.2.2 x y
        have h10 := (hl_adj u₁ u₀).mp ha01.symm
        have h12' := (hl_adj u₁ u₂).mp ha12
        have hcases0 := cyclePairs_cons_adj hl_nd h10
        have hcases2 := cyclePairs_cons_adj hl_nd h12'
        let l1 := u₁ :: y0 :: r0
        have hl1_len : 3 ≤ l1.length := by
          have hrot_len : (u₁ :: y0 :: r0).length = xs.length := by rw [← hrot_eq]; exact hk.2.1
          change 3 ≤ (u₁ :: y0 :: r0).length
          omega
        let l2 := l1.rotate (l1.length - 1)
        have hl2_len : l2.length = l1.length := List.length_rotate _ _
        have hl2_perm := List.rotate_perm l1 (l1.length - 1)
        have hl2_nd : l2.Nodup := hl2_perm.nodup_iff.mpr hl_nd
        have hl1_mem : ∀ x, x ∈ l1 := fun x => by
          have hx := hk.2.2.1 x; rwa [hrot_eq] at hx
        have hl2_mem : ∀ x, x ∈ l2 := fun x => hl2_perm.mem_iff.mpr (hl1_mem x)
        have hl2_adj : ∀ x y, G.Adj x y ↔ s(x, y) ∈ (DiskCovering.Geometry.FiniteComplex.FiniteLinkOrder.cyclePairs l2).map (fun ab => s(ab.1, ab.2)) :=
          fun x y => by rw [hl_adj x y, cyclePairs_rotate _ l1 (by omega) _]
        have hl2_0 : l2[0]'(by omega) = l1.getLast (by simp [l1]) := by
          dsimp [l2]
          rw [List.getElem_rotate]
          have hmod : (0 + (l1.length - 1)) % l1.length = l1.length - 1 := by
            rw [Nat.zero_add, Nat.mod_eq_of_lt (Nat.sub_lt (by omega) Nat.one_pos)]
          simp_rw [hmod]
          rw [← List.getLast_eq_getElem]
        have hl2_1 : l2[1]'(by omega) = u₁ := by
          dsimp [l2]
          rw [List.getElem_rotate]
          have hmod : (1 + (l1.length - 1)) % l1.length = 0 := by
            rw [Nat.add_sub_cancel' (by omega), Nat.mod_self]
          simp_rw [hmod]
          rfl
        have hl2_2 : l2[2]'(by omega) = y0 := by
          dsimp [l2]
          rw [List.getElem_rotate]
          have hmod : (2 + (l1.length - 1)) % l1.length = 1 := by
            rw [show 2 + (l1.length - 1) = l1.length + 1 by omega, Nat.add_mod_left,
              Nat.mod_eq_of_lt (by omega)]
          simp_rw [hmod]
          rfl
        have hpair_set : ({l1.getLast (by simp [l1]), u₁, y0} : Finset V) = {u₀, u₁, u₂} := by
          have hlast_eq : some (l1.getLast (by simp [l1])) = (y0 :: r0).getLast? := by
            have : l1.getLast (by simp [l1]) = (y0 :: r0).getLast (by simp) := rfl
            rw [this, List.getLast?_eq_some_getLast]
          rcases hcases0 with h0y | h0l <;> rcases hcases2 with h2y | h2l
          · exact False.elim (h02 (h0y.trans h2y.symm))
          · have hlast2 : l1.getLast (by simp [l1]) = u₂ := Option.some.inj (hlast_eq.trans h2l.symm)
            rw [h0y, hlast2]
            ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
          · have hlast0 : l1.getLast (by simp [l1]) = u₀ := Option.some.inj (hlast_eq.trans h0l.symm)
            rw [hlast0, h2y]
          · have h0' : l1.getLast (by simp [l1]) = u₀ := Option.some.inj (hlast_eq.trans h0l.symm)
            have h2' : l1.getLast (by simp [l1]) = u₂ := Option.some.inj (hlast_eq.trans h2l.symm)
            exact False.elim (h02 (h0'.symm.trans h2'))
        rcases hl2_eq : l2 with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, r2⟩⟩⟩
        · rw [hl2_eq] at hl2_len; simp at hl2_len
        · rw [hl2_eq] at hl2_len; simp at hl2_len; omega
        · rw [hl2_eq] at hl2_len; simp at hl2_len; omega
        · have ha0 : a0 = l1.getLast (by simp [l1]) := by simpa [hl2_eq] using hl2_0
          have ha1 : a1 = u₁ := by simpa [hl2_eq] using hl2_1
          have ha2 : a2 = y0 := by simpa [hl2_eq] using hl2_2
          apply finish_from_prefix l2 hl2_nd hl2_mem hl2_adj 3
          have htake3 : l2.take 3 = [a0, a1, a2] := by simp [hl2_eq]
          rw [htake3, ha0, ha1, ha2]
          simpa using hpair_set
  obtain ⟨rest, hnoK, hmemK, hadj_rest⟩ := exists_rest
  have hsub : ∀ p ∈ rest.zip rest.tail, (fun x y => x ∉ K ∧ y ∉ K ∧ G.Adj x y) p.1 p.2 := fun p hp =>
    ⟨hnoK p.1 (List.of_mem_zip hp).1, hnoK p.2 (List.mem_of_mem_tail (List.of_mem_zip hp).2), hadj_rest p hp⟩
  exact list_zip_reflTransGen (fun x y => x ∉ K ∧ y ∉ K ∧ G.Adj x y)
    (fun h => ⟨h.2.1, h.1, h.2.2.symm⟩) rest hsub a (hmemK a ha) b (hmemK b hb)

theorem nonowner_link_avoid {R : ℝ} (C : ActualCompetitor R) (hB : C.owners.card = 14)
    (s a b : DiskCovering.Geometry.CentralPatch.CentralRootBlock.InteriorVertex C.centers)
    (hsa : DiskCovering.Geometry.CentralPatch.CentralRootBlock.adj C.centers s a) (hsb : DiskCovering.Geometry.CentralPatch.CentralRootBlock.adj C.centers s b) :
    Combinatorics.RootBlock.Avoid (DiskCovering.Geometry.CentralPatch.CentralRootBlock.adj C.centers) s a b := by
  have has : a ≠ s := fun h => hsa.1 (congrArg Subtype.val h).symm
  have hbs : b ≠ s := fun h => hsb.1 (congrArg Subtype.val h).symm
  refine ⟨has, hbs, ?_⟩
  have hnorm := C.prepared.normalizedCover
  have hpriv := C.prepared.toPreparedCover.private_points
  have hs_bd : s.val ∉ unitBoundaryCells C.centers := by
    intro hb
    exact (mem_nonowners_iff_not_owner C s.val).mp s.property ((mem_owners_iff_boundary C s.val).mpr hb)
  obtain ⟨xs, hnodup, hlen, hmem, hadj, _⟩ := exists_ordered_internal_link hnorm hs_bd
  have hwin := C.owner_neighbor_common_window (by omega : C.owners.card ≤ 17) s.val
  obtain ⟨idx0, hidx0⟩ := hwin
  have hcount : C.ownerCycle.count = 14 := C.ownerCycle_count.trans hB
  let G := activeLink C.centers s.val
  let K : Finset (Neighbor C.centers s.val) := Finset.univ.filter (fun x => x.val ∈ C.owners)
  have hK_idx : ∀ x ∈ K, ∃ i : Fin C.ownerCycle.count,
      C.ownerCycle.owner i = x.val ∧ DiskCovering.Geometry.FiniteComplex.FiniteCyclicWindow.forward idx0 i ≤ 2 := by
    intro x hx
    have hx_own : x.val ∈ C.owners := (Finset.mem_filter.mp hx).2
    obtain ⟨i, hi⟩ := (C.ownerCycle_exact x.val).mp hx_own
    have hadj_x : VoronoiAdjacent C.centers (C.ownerCycle.owner i) s.val := by
      rw [hi]
      exact ⟨x.property.1.symm, by obtain ⟨_, p, hp1, hp2⟩ := x.property; exact ⟨p, hp2, hp1⟩⟩
    have hf := hidx0 i hadj_x
    exact ⟨i, hi, by omega⟩
  let f_idx (d : Fin 3) : Fin C.ownerCycle.count :=
    match d with
    | 0 => idx0
    | 1 => C.ownerCycle.next idx0
    | 2 => C.ownerCycle.next (C.ownerCycle.next idx0)
  have hfwd_cases : ∀ (N : ℕ) (a0 i : Fin N), N = 14 → DiskCovering.Geometry.FiniteComplex.FiniteCyclicWindow.forward a0 i ≤ 2 →
      i = a0 ∨ i.val = (a0.val + 1) % N ∨ i.val = ((a0.val + 1) % N + 1) % N := by
    rintro _ a0 i rfl hle
    revert a0 i hle
    decide
  have hsub_K : K ⊆ (Finset.univ.filter (fun x : Neighbor C.centers s.val =>
      ∃ d : Fin 3, x.val = C.ownerCycle.owner (f_idx d))) := by
    intro x hx
    obtain ⟨i, hi, hf⟩ := hK_idx x hx
    rcases hfwd_cases C.ownerCycle.count idx0 i hcount hf with rfl | h1 | h2
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, 0, hi.symm⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, 1, ?_⟩
      rw [← hi]; congr 1; exact Fin.ext h1
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, 2, ?_⟩
      rw [← hi]; congr 1; exact Fin.ext h2
  have hK_le3 : K.card ≤ 3 := by
    let F := Finset.univ.filter (fun x : Neighbor C.centers s.val =>
      ∃ d : Fin 3, x.val = C.ownerCycle.owner (f_idx d))
    have hcard_img : F.card ≤ 3 := by
      let g : Neighbor C.centers s.val → Fin 3 := fun x =>
        if hx : ∃ d : Fin 3, x.val = C.ownerCycle.owner (f_idx d) then Classical.choose hx else 0
      have hcard := @Finset.card_le_card_of_injOn _ _ F (Finset.univ : Finset (Fin 3)) g
        (fun x _ => Finset.mem_univ (g x))
        (fun x₁ hx₁ x₂ hx₂ he => by
          have hx1d : ∃ d : Fin 3, x₁.val = C.ownerCycle.owner (f_idx d) := (Finset.mem_filter.mp hx₁).2
          have hx2d : ∃ d : Fin 3, x₂.val = C.ownerCycle.owner (f_idx d) := (Finset.mem_filter.mp hx₂).2
          have h1 : x₁.val = C.ownerCycle.owner (f_idx (g x₁)) := by
            dsimp [g]; split_ifs; exact Classical.choose_spec hx1d
          have h2 : x₂.val = C.ownerCycle.owner (f_idx (g x₂)) := by
            dsimp [g]; split_ifs; exact Classical.choose_spec hx2d
          exact Subtype.ext (h1.trans (by rw [he]; exact h2.symm)))
      simpa using hcard
    exact (Finset.card_le_card hsub_K).trans hcard_img
  have howner_adj : ∀ k : Fin C.ownerCycle.count,
      VoronoiAdjacent C.centers (C.ownerCycle.owner k) (C.ownerCycle.owner (C.ownerCycle.next k)) := fun k =>
    (nextNeighbor C.ownerCycle hnorm C.radius_lt_half k).property
  have hface_adj_nbr : ∀ u v : Neighbor C.centers s.val, u ≠ v →
      VoronoiAdjacent C.centers u.val v.val → G.Adj u v := fun u v huv hadj_uv => by
    have hus : VoronoiAdjacent C.centers s.val u.val := u.property
    have hvs : VoronoiAdjacent C.centers v.val s.val :=
      ⟨v.property.1.symm, by obtain ⟨_, p, hp1, hp2⟩ := v.property; exact ⟨p, hp2, hp1⟩⟩
    obtain ⟨f, hf⟩ := normalized_three_cycle_is_face hnorm hpriv hus hadj_uv hvs
    exact (activeLink_adj_iff u v).mpr ⟨huv, f, by rw [hf]; simp, by rw [hf]; simp, by rw [hf]; simp⟩
  have hK_arc :
      K.card ≤ 1 ∨
      (∃ u v, u ≠ v ∧ K = {u, v} ∧ G.Adj u v) ∨
      (∃ u₀ u₁ u₂, u₀ ≠ u₁ ∧ u₁ ≠ u₂ ∧ u₀ ≠ u₂ ∧ K = {u₀, u₁, u₂} ∧ G.Adj u₀ u₁ ∧ G.Adj u₁ u₂) := by
    by_cases hk1 : K.card ≤ 1
    · exact Or.inl hk1
    · have hk_ge2 : 2 ≤ K.card := by omega
      have hne_01 : f_idx 0 ≠ f_idx 1 := fun he => by
        have h : ∀ (N : ℕ) (a : Fin N), N = 14 → a.val = (a.val + 1) % N → False := by
          rintro _ a rfl; revert a; decide
        exact h C.ownerCycle.count idx0 hcount (congrArg Fin.val he)
      have hne_12 : f_idx 1 ≠ f_idx 2 := fun he => by
        have h : ∀ (N : ℕ) (a : Fin N), N = 14 →
            (a.val + 1) % N = ((a.val + 1) % N + 1) % N → False := by
          rintro _ a rfl; revert a; decide
        exact h C.ownerCycle.count idx0 hcount (congrArg Fin.val he)
      have hne_02 : f_idx 0 ≠ f_idx 2 := fun he => by
        have h : ∀ (N : ℕ) (a : Fin N), N = 14 → a.val = ((a.val + 1) % N + 1) % N → False := by
          rintro _ a rfl; revert a; decide
        exact h C.ownerCycle.count idx0 hcount (congrArg Fin.val he)
      have hmem_check : ∀ d : Fin 3,
          (∃ x ∈ K, x.val = C.ownerCycle.owner (f_idx d)) ∨
          (∀ x ∈ K, x.val ≠ C.ownerCycle.owner (f_idx d)) := fun d => by
        by_cases h : ∃ x ∈ K, x.val = C.ownerCycle.owner (f_idx d)
        · exact Or.inl h
        · push Not at h; exact Or.inr h
      have hK_sub3 : ∀ x ∈ K, x.val = C.ownerCycle.owner (f_idx 0) ∨
          x.val = C.ownerCycle.owner (f_idx 1) ∨ x.val = C.ownerCycle.owner (f_idx 2) := by
        intro x hx
        have hx' := (Finset.mem_filter.mp (hsub_K hx)).2
        rcases hx' with ⟨d, hd⟩
        fin_cases d
        · exact Or.inl hd
        · exact Or.inr (Or.inl hd)
        · exact Or.inr (Or.inr hd)
      rcases hmem_check 0 with ⟨x0, hx0K, hx0⟩ | hno0 <;>
        rcases hmem_check 1 with ⟨x1, hx1K, hx1⟩ | hno1 <;>
        rcases hmem_check 2 with ⟨x2, hx2K, hx2⟩ | hno2
      · have h01' : x0 ≠ x1 := fun h => hne_01 (C.ownerCycle.owner_injective (hx0.symm.trans (by rw [h]; exact hx1)))
        have h12' : x1 ≠ x2 := fun h => hne_12 (C.ownerCycle.owner_injective (hx1.symm.trans (by rw [h]; exact hx2)))
        have h02' : x0 ≠ x2 := fun h => hne_02 (C.ownerCycle.owner_injective (hx0.symm.trans (by rw [h]; exact hx2)))
        refine Or.inr (Or.inr ⟨x0, x1, x2, h01', h12', h02', ?_, ?_, ?_⟩)
        · ext x
          simp only [Finset.mem_insert, Finset.mem_singleton]
          refine ⟨fun hx => ?_, ?_⟩
          · rcases hK_sub3 x hx with he | he | he
            · exact Or.inl (Subtype.ext (he.trans hx0.symm))
            · exact Or.inr (Or.inl (Subtype.ext (he.trans hx1.symm)))
            · exact Or.inr (Or.inr (Subtype.ext (he.trans hx2.symm)))
          · rintro (rfl | rfl | rfl) <;> assumption
        · exact hface_adj_nbr x0 x1 h01' (by rw [hx0, hx1]; exact howner_adj idx0)
        · exact hface_adj_nbr x1 x2 h12' (by rw [hx1, hx2]; exact howner_adj (C.ownerCycle.next idx0))
      · have h01' : x0 ≠ x1 := fun h => hne_01 (C.ownerCycle.owner_injective (hx0.symm.trans (by rw [h]; exact hx1)))
        refine Or.inr (Or.inl ⟨x0, x1, h01', ?_, hface_adj_nbr x0 x1 h01' (by rw [hx0, hx1]; exact howner_adj idx0)⟩)
        ext x
        simp only [Finset.mem_insert, Finset.mem_singleton]
        refine ⟨fun hx => ?_, ?_⟩
        · rcases hK_sub3 x hx with he | he | he
          · exact Or.inl (Subtype.ext (he.trans hx0.symm))
          · exact Or.inr (Subtype.ext (he.trans hx1.symm))
          · exact False.elim (hno2 x hx he)
        · rintro (rfl | rfl) <;> assumption
      · have h02' : x0 ≠ x2 := fun h => hne_02 (C.ownerCycle.owner_injective (hx0.symm.trans (by rw [h]; exact hx2)))
        let omid := C.ownerCycle.owner (f_idx 1)
        have hno_s_mid : ¬ VoronoiAdjacent C.centers s.val omid := fun hadj_sm => by
          have hne_sm : s.val ≠ omid := fun h =>
            (mem_nonowners_iff_not_owner C s.val).mp s.property (h ▸ (C.ownerCycle_exact omid).mpr ⟨f_idx 1, rfl⟩)
          let xm : Neighbor C.centers s.val := ⟨omid, hne_sm, hadj_sm.2⟩
          have hxmK : xm ∈ K := Finset.mem_filter.mpr ⟨Finset.mem_univ _, (C.ownerCycle_exact omid).mpr ⟨f_idx 1, rfl⟩⟩
          exact hno1 xm hxmK rfl
        have hs0 : s.val ≠ x0.val := x0.property.1
        have hm2 : omid ≠ x2.val := by rw [hx2]; exact (howner_adj (C.ownerCycle.next idx0)).1
        have h2s : x2.val ≠ s.val := x2.property.1.symm
        have hsm : s.val ≠ omid := fun h =>
          (mem_nonowners_iff_not_owner C s.val).mp s.property (h ▸ (C.ownerCycle_exact omid).mpr ⟨f_idx 1, rfl⟩)
        have h02v : x0.val ≠ x2.val := fun h => h02' (Subtype.ext h)
        have hdiag := four_cycle_has_diagonal C hB hs0 (by rw [hx0]; exact (howner_adj idx0).1)
          hm2 h2s hsm h02v
          x0.property (by rw [hx0]; exact howner_adj idx0)
          (by rw [hx2]; exact howner_adj (C.ownerCycle.next idx0))
          ⟨x2.property.1.symm, by obtain ⟨_, p, hp1, hp2⟩ := x2.property; exact ⟨p, hp2, hp1⟩⟩
        have hadj_02 : VoronoiAdjacent C.centers x0.val x2.val := by
          rcases hdiag with hsm' | h02'
          · exact False.elim (hno_s_mid hsm')
          · exact h02'
        refine Or.inr (Or.inl ⟨x0, x2, h02', ?_, hface_adj_nbr x0 x2 h02' hadj_02⟩)
        ext x
        simp only [Finset.mem_insert, Finset.mem_singleton]
        refine ⟨fun hx => ?_, ?_⟩
        · rcases hK_sub3 x hx with he | he | he
          · exact Or.inl (Subtype.ext (he.trans hx0.symm))
          · exact False.elim (hno1 x hx he)
          · exact Or.inr (Subtype.ext (he.trans hx2.symm))
        · rintro (rfl | rfl) <;> assumption
      · exfalso
        have hK_sub0 : K ⊆ {x0} := fun x hx => by
          rcases hK_sub3 x hx with he | he | he
          · exact Finset.mem_singleton.mpr (Subtype.ext (he.trans hx0.symm))
          · exact False.elim (hno1 x hx he)
          · exact False.elim (hno2 x hx he)
        have := Finset.card_le_card hK_sub0
        rw [Finset.card_singleton] at this
        omega
      · have h12' : x1 ≠ x2 := fun h => hne_12 (C.ownerCycle.owner_injective (hx1.symm.trans (by rw [h]; exact hx2)))
        refine Or.inr (Or.inl ⟨x1, x2, h12', ?_, hface_adj_nbr x1 x2 h12' (by rw [hx1, hx2]; exact howner_adj (C.ownerCycle.next idx0))⟩)
        ext x
        simp only [Finset.mem_insert, Finset.mem_singleton]
        refine ⟨fun hx => ?_, ?_⟩
        · rcases hK_sub3 x hx with he | he | he
          · exact False.elim (hno0 x hx he)
          · exact Or.inl (Subtype.ext (he.trans hx1.symm))
          · exact Or.inr (Subtype.ext (he.trans hx2.symm))
        · rintro (rfl | rfl) <;> assumption
      · exfalso
        have hK_sub1 : K ⊆ {x1} := fun x hx => by
          rcases hK_sub3 x hx with he | he | he
          · exact False.elim (hno0 x hx he)
          · exact Finset.mem_singleton.mpr (Subtype.ext (he.trans hx1.symm))
          · exact False.elim (hno2 x hx he)
        have := Finset.card_le_card hK_sub1
        rw [Finset.card_singleton] at this
        omega
      · exfalso
        have hK_sub2 : K ⊆ {x2} := fun x hx => by
          rcases hK_sub3 x hx with he | he | he
          · exact False.elim (hno0 x hx he)
          · exact False.elim (hno1 x hx he)
          · exact Finset.mem_singleton.mpr (Subtype.ext (he.trans hx2.symm))
        have := Finset.card_le_card hK_sub2
        rw [Finset.card_singleton] at this
        omega
      · exfalso
        have hK_empty : K = ∅ := Finset.eq_empty_of_forall_notMem fun x hx => by
          rcases hK_sub3 x hx with he | he | he
          · exact hno0 x hx he
          · exact hno1 x hx he
          · exact hno2 x hx he
        rw [hK_empty, Finset.card_empty] at hk_ge2
        omega
  let na : Neighbor C.centers s.val := ⟨a.val, hsa⟩
  let nb : Neighbor C.centers s.val := ⟨b.val, hsb⟩
  have hna : na ∉ K := fun h => (mem_nonowners_iff_not_owner C a.val).mp a.property (Finset.mem_filter.mp h).2
  have hnb : nb ∉ K := fun h => (mem_nonowners_iff_not_owner C b.val).mp b.property (Finset.mem_filter.mp h).2
  have hwalk := cycle_delete_contiguous_connected xs hnodup hlen hmem hadj K hK_le3 hK_arc hna hnb
  have rec_lift : ∀ {x y : Neighbor C.centers s.val},
      Relation.ReflTransGen (fun u v => u ∉ K ∧ v ∉ K ∧ G.Adj u v) x y →
      ∀ (hx : x.val ∈ DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.interiorSites C.centers)
        (hy : y.val ∈ DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.interiorSites C.centers),
      Relation.ReflTransGen (Combinatorics.RootBlock.edgeWithout (DiskCovering.Geometry.CentralPatch.CentralRootBlock.adj C.centers) s)
        ⟨x.val, hx⟩ ⟨y.val, hy⟩ := by
    intro x y hxy
    induction hxy with
    | refl =>
      intro hx hy
      exact Relation.ReflTransGen.refl
    | @tail b' c' _ hstep ih =>
      intro hx hc
      have hb_non : b'.val ∈ DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.interiorSites C.centers :=
        (mem_nonowners_iff_not_owner C b'.val).mpr fun hb_own =>
          hstep.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb_own⟩)
      refine (ih hx hb_non).tail ?_
      refine ⟨fun h => b'.property.1 (congrArg Subtype.val h).symm,
        fun h => c'.property.1 (congrArg Subtype.val h).symm, ?_⟩
      obtain ⟨_, f, _, hbf, hcf⟩ := (activeLink_adj_iff b' c').mp hstep.2.2
      exact C.face_adjacency f hbf hcf (fun h => hstep.2.2.ne (Subtype.ext h))
  simpa using rec_lift hwalk a.property b.property

theorem interior_graph_connected {R : ℝ} (C : ActualCompetitor R) (hB : C.owners.card = 14) :
    ∀ a b : DiskCovering.Geometry.CentralPatch.CentralRootBlock.InteriorVertex C.centers,
      Relation.ReflTransGen (DiskCovering.Geometry.CentralPatch.CentralRootBlock.adj C.centers) a b := by
  intro a b
  have hnorm := C.prepared.normalizedCover
  have : NeZero C.siteCount := ⟨by
    have hpos : 0 < C.owners.card := by rw [hB]; decide
    obtain ⟨o, _⟩ := Finset.card_pos.mp hpos
    exact (Fin.pos o).ne'⟩
  have hin : ∀ i : Fin C.siteCount, inUnitDisk (C.centers i) := fun i => by
    have hw := hnorm.radial_wall i
    have hr2 : 0 ≤ C.coveringRadius ^ 2 := sq_nonneg _
    dsimp [inUnitDisk, sqDist, vsub]
    have heq : (C.centers i).1 ^ 2 + (C.centers i).2 ^ 2 = sqNorm (C.centers i) := by
      simp only [sqNorm]
    linarith only [hw, hr2, heq]
  have hreach := voronoiDualGraph_reachable C.centers hin a.val b.val
  have hcount : C.ownerCycle.count = 14 := C.ownerCycle_count.trans hB
  have hno_chord : ∀ k₁ k₂ : Fin C.ownerCycle.count,
      VoronoiAdjacent C.centers (C.ownerCycle.owner k₁) (C.ownerCycle.owner k₂) →
      k₂ = C.ownerCycle.next k₁ ∨ k₁ = C.ownerCycle.next k₂ := fun k₁ k₂ hadj => by
    have hspan := C.owner_one_edge_span (SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil) le_rfl
    have hne : k₁ ≠ k₂ := fun h => hadj.1 (by rw [h])
    have hcy : ∀ (N : ℕ) (x y : Fin N), N = 14 → x ≠ y →
        Classification.ShortPaths.cyclicSpan x y ≤ N - 13 →
        y.val = (x.val + 1) % N ∨ x.val = (y.val + 1) % N := by
      rintro _ x y rfl; revert x y; decide
    have hle1 : Classification.ShortPaths.cyclicSpan k₁ k₂ ≤ C.ownerCycle.count - 13 := by
      rw [hB] at hspan; omega
    rcases hcy C.ownerCycle.count k₁ k₂ hcount hne hle1 with h | h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Fin.ext h)
  have owner_link_data : ∀ k : Fin C.ownerCycle.count,
      ∃ w : DiskCovering.Geometry.CentralPatch.CentralRootBlock.InteriorVertex C.centers,
        VoronoiAdjacent C.centers (C.ownerCycle.owner k) w.val ∧
        VoronoiAdjacent C.centers (C.ownerCycle.owner (C.ownerCycle.next k)) w.val ∧
        (∀ u : DiskCovering.Geometry.CentralPatch.CentralRootBlock.InteriorVertex C.centers,
          VoronoiAdjacent C.centers (C.ownerCycle.owner k) u.val →
          Relation.ReflTransGen (DiskCovering.Geometry.CentralPatch.CentralRootBlock.adj C.centers) u w) := by
    intro k
    obtain ⟨xs, hnodup, _, hhead, hlast, hmem, hadj, _⟩ :=
      exists_ordered_boundary_link C.ownerCycle hnorm C.radius_lt_half k
    have hno_next_prev : nextNeighbor C.ownerCycle hnorm C.radius_lt_half k ≠
        prevNeighbor C.ownerCycle hnorm C.radius_lt_half k := fun h => by
      have h1 := congrArg Subtype.val h
      change C.ownerCycle.owner (C.ownerCycle.next k) =
        C.ownerCycle.owner (prev C.ownerCycle k) at h1
      have h2 := C.ownerCycle.owner_injective h1
      have h3 := congrArg (fun idx => C.ownerCycle.next idx) h2
      rw [next_prev] at h3
      have hno2 : ∀ (N : ℕ) (x : Fin N), N = 14 →
          ((x.val + 1) % N + 1) % N = x.val → False := by
        rintro _ x rfl; revert x; decide
      exact hno2 C.ownerCycle.count k hcount (by simpa [DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.next] using congrArg Fin.val h3)
    have hno_np_adj : ¬ (activeLink C.centers (C.ownerCycle.owner k)).Adj
        (nextNeighbor C.ownerCycle hnorm C.radius_lt_half k)
        (prevNeighbor C.ownerCycle hnorm C.radius_lt_half k) := fun hadj_np => by
      obtain ⟨_, f, _, h1, h2⟩ := (activeLink_adj_iff _ _).mp hadj_np
      have hadj_own := C.face_adjacency f h1 h2 (fun h => hno_next_prev (Subtype.ext h))
      rcases hno_chord (C.ownerCycle.next k) (prev C.ownerCycle k) hadj_own with h | h
      · have hno : ∀ (N : ℕ) (x p : Fin N), N = 14 →
            (p.val + 1) % N = x.val → p.val = ((x.val + 1) % N + 1) % N → False := by
          rintro _ x p rfl; revert x p; decide
        exact hno C.ownerCycle.count k (prev C.ownerCycle k) hcount
          (congrArg Fin.val (next_prev C.ownerCycle k)) (congrArg Fin.val h)
      · have hno : ∀ (N : ℕ) (x : Fin N), N = 14 → (x.val + 1) % N = x.val → False := by
          rintro _ x rfl; revert x; decide
        exact hno C.ownerCycle.count k hcount (congrArg Fin.val (h.trans (next_prev C.ownerCycle k)))
    rcases hxs_eq : xs with _ | ⟨x0, _ | ⟨w, t⟩⟩
    · simp [hxs_eq] at hhead
    · simp [hxs_eq] at hhead hlast
      have := hhead.symm.trans hlast
      exact False.elim (hno_next_prev this)
    · have hx0 : x0 = nextNeighbor C.ownerCycle hnorm C.radius_lt_half k :=
        Option.some.inj (by simpa [hxs_eq] using hhead)
      have hw_not_next : w ≠ nextNeighbor C.ownerCycle hnorm C.radius_lt_half k := by
        rw [hxs_eq] at hnodup
        have := (List.nodup_cons.mp hnodup).1
        rw [← hx0]
        exact fun h => this (h ▸ List.mem_cons_self)
      have hw_not_prev : w ≠ prevNeighbor C.ownerCycle hnorm C.radius_lt_half k := by
        intro hw_p
        have hadj_x0w : (activeLink C.centers (C.ownerCycle.owner k)).Adj x0 w := by
          rw [hadj x0 w, hxs_eq]
          exact List.mem_map.mpr ⟨(x0, w), by simp, rfl⟩
        rw [hx0, hw_p] at hadj_x0w
        exact hno_np_adj hadj_x0w
      have hnext_inj : ∀ a' b' : Fin C.ownerCycle.count,
          C.ownerCycle.next a' = C.ownerCycle.next b' → a' = b' := fun a' b' hab => by
        have hfin : ∀ (N : ℕ) (x y : Fin N), N = 14 →
            (x.val + 1) % N = (y.val + 1) % N → x = y := by
          rintro _ x y rfl hxy; revert x y hxy; decide
        exact hfin C.ownerCycle.count a' b' hcount
          (by simpa [DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.next] using congrArg Fin.val hab)
      have hw_non : w.val ∈ DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.interiorSites C.centers := by
        rw [mem_nonowners_iff_not_owner]
        intro hw_own
        obtain ⟨j, hj⟩ := (C.ownerCycle_exact w.val).mp hw_own
        have hadj_kj : VoronoiAdjacent C.centers (C.ownerCycle.owner k) (C.ownerCycle.owner j) := by
          rw [hj]
          exact w.property
        rcases hno_chord k j hadj_kj with rfl | hj_prev
        · exact hw_not_next (Subtype.ext hj.symm)
        · have hj' : j = prev C.ownerCycle k :=
            hnext_inj j (prev C.ownerCycle k) (hj_prev.symm.trans (next_prev C.ownerCycle k).symm)
          exact hw_not_prev (Subtype.ext (hj.symm.trans (congrArg C.ownerCycle.owner hj')))
      let w_int : DiskCovering.Geometry.CentralPatch.CentralRootBlock.InteriorVertex C.centers := ⟨w.val, hw_non⟩
      have hadj_kw : VoronoiAdjacent C.centers (C.ownerCycle.owner k) w_int.val := w.property
      have hadj_nw : VoronoiAdjacent C.centers (C.ownerCycle.owner (C.ownerCycle.next k)) w_int.val := by
        have hstep : (activeLink C.centers (C.ownerCycle.owner k)).Adj x0 w := by
          rw [hadj x0 w, hxs_eq]
          exact List.mem_map.mpr ⟨(x0, w), by simp, rfl⟩
        obtain ⟨_, f, _, hxf, hwf⟩ := (activeLink_adj_iff x0 w).mp hstep
        have heq_x0 : x0.val = C.ownerCycle.owner (C.ownerCycle.next k) := by rw [hx0]; rfl
        rw [← heq_x0]
        exact C.face_adjacency f hxf hwf (fun h => hw_not_next (Subtype.ext (h.symm.trans (congrArg Subtype.val hx0))))
      refine ⟨w_int, hadj_kw, hadj_nw, fun u hu => ?_⟩
      let nu : Neighbor C.centers (C.ownerCycle.owner k) := ⟨u.val, hu⟩
      have hnu_not_next : nu ≠ nextNeighbor C.ownerCycle hnorm C.radius_lt_half k := fun h =>
        (mem_nonowners_iff_not_owner C u.val).mp u.property
          (by rw [show u.val = C.ownerCycle.owner (C.ownerCycle.next k) from congrArg Subtype.val h]
              exact (C.ownerCycle_exact _).mpr ⟨C.ownerCycle.next k, rfl⟩)
      have hnu_not_prev : nu ≠ prevNeighbor C.ownerCycle hnorm C.radius_lt_half k := fun h =>
        (mem_nonowners_iff_not_owner C u.val).mp u.property
          (by rw [show u.val = C.ownerCycle.owner (prev C.ownerCycle k) from congrArg Subtype.val h]
              exact (C.ownerCycle_exact _).mpr ⟨prev C.ownerCycle k, rfl⟩)
      have hnu_mem : nu ∈ (w :: t).dropLast := by
        have hmem_xs : nu ∈ xs := hmem nu
        rw [hxs_eq] at hmem_xs
        rcases List.mem_cons.mp hmem_xs with rfl | hwt
        · exact False.elim (hnu_not_next hx0)
        · have hne_last : nu ≠ (w :: t).getLast (by simp) := by
            have hlast_eq : (w :: t).getLast (by simp) = xs.getLast (by simp [hxs_eq]) := by
              simp [hxs_eq]
            rw [hlast_eq]
            have hl := hlast
            rw [List.getLast?_eq_some_getLast (by simp [hxs_eq])] at hl
            have : xs.getLast (by simp [hxs_eq]) = prevNeighbor C.ownerCycle hnorm C.radius_lt_half k :=
              Option.some.inj hl
            rw [this]
            exact hnu_not_prev
          exact List.mem_dropLast_of_mem_of_ne_getLast hwt hne_last
      have hw_mem : w ∈ (w :: t).dropLast := by
        cases t with
        | nil =>
          exfalso
          have hl : (w :: ([] : List _)).getLast? = some w := rfl
          have : xs.getLast? = some w := by rw [hxs_eq]; exact hl
          rw [this] at hlast
          exact hw_not_prev (Option.some.inj hlast)
        | cons z t' => simp
      have hdrop_non : ∀ p ∈ (w :: t).dropLast, p.val ∈ DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.interiorSites C.centers := by
        intro p hp
        rw [mem_nonowners_iff_not_owner]
        intro hp_own
        obtain ⟨j, hj⟩ := (C.ownerCycle_exact p.val).mp hp_own
        have hadj_kj : VoronoiAdjacent C.centers (C.ownerCycle.owner k) (C.ownerCycle.owner j) := by
          rw [hj]; exact p.property
        have hnd' := hnodup
        rw [hxs_eq] at hnd'
        rcases hno_chord k j hadj_kj with rfl | hj_prev
        · have : p = x0 := Subtype.ext (hj.symm.trans (by rw [hx0]; rfl))
          have hx0_not : x0 ∉ w :: t := (List.nodup_cons.mp hnd').1
          exact hx0_not (this ▸ List.dropLast_subset _ hp)
        · have hj' : j = prev C.ownerCycle k :=
            hnext_inj j (prev C.ownerCycle k) (hj_prev.symm.trans (next_prev C.ownerCycle k).symm)
          have hp_last : p = (w :: t).getLast (by simp) := by
            have hl := hlast
            rw [List.getLast?_eq_some_getLast (by simp [hxs_eq])] at hl
            have hxs_last : xs.getLast (by simp [hxs_eq]) = prevNeighbor C.ownerCycle hnorm C.radius_lt_half k :=
              Option.some.inj hl
            have hget : (w :: t).getLast (by simp) = prevNeighbor C.ownerCycle hnorm C.radius_lt_half k := by
              simpa [hxs_eq] using hxs_last
            rw [hget]
            exact Subtype.ext (hj.symm.trans (congrArg C.ownerCycle.owner hj'))
          have hwt_nd : (w :: t).Nodup := (List.nodup_cons.mp hnd').2
          rw [List.dropLast_eq_take] at hp
          obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.mp hp
          have hlen_gt : 0 < (w :: t).length := by simp
          have hidx_lt2 : idx < (w :: t).length := by
            simp only [List.length_take] at hidx_lt
            omega
          have hlast_idx : (w :: t).length - 1 < (w :: t).length := Nat.sub_lt hlen_gt Nat.one_pos
          have helem : (w :: t)[idx]'hidx_lt2 = (w :: t)[(w :: t).length - 1]'hlast_idx := by
            have htake : ((w :: t).take ((w :: t).length - 1))[idx] = (w :: t)[idx] := List.getElem_take
            rw [← htake, hidx_eq, hp_last, List.getLast_eq_getElem]
          have heq_idx := hwt_nd.getElem_inj_iff.mp helem
          simp only [List.length_take] at hidx_lt
          omega
      let zs := (w :: t).dropLast
      have hzip_sub : ∀ l : List (Neighbor C.centers (C.ownerCycle.owner k)),
          l.dropLast.zip l.dropLast.tail ⊆ l.zip l.tail := by
        intro l
        induction l with
        | nil => simp
        | cons x xs' ih =>
          cases xs' with
          | nil => simp
          | cons y ys' =>
            intro pq hpq
            cases ys' with
            | nil => simp at hpq
            | cons z zs' =>
              have hdrop : (x :: y :: z :: zs').dropLast = x :: (y :: z :: zs').dropLast := rfl
              have htail : (y :: z :: zs').dropLast = y :: (z :: zs').dropLast := rfl
              rw [hdrop, htail] at hpq
              simp only [List.zip_cons_cons, List.tail_cons, List.mem_cons] at hpq ⊢
              rcases hpq with rfl | hrest
              · exact Or.inl rfl
              · have h2 : pq ∈ (y :: z :: zs').zip (y :: z :: zs').tail := by
                  have hrest' : pq ∈ (y :: z :: zs').dropLast.zip (y :: z :: zs').dropLast.tail := hrest
                  rw [htail] at hrest'
                  exact ih hrest'
                simp only [List.zip_cons_cons, List.tail_cons, List.mem_cons] at h2
                exact Or.inr h2
      have hzs_adj : ∀ pq ∈ zs.zip zs.tail,
          (activeLink C.centers (C.ownerCycle.owner k)).Adj pq.1 pq.2 := fun pq hpq => by
        have hmem_wt : pq ∈ (w :: t).zip (w :: t).tail := hzip_sub (w :: t) hpq
        have hmem_xs : pq ∈ xs.zip xs.tail := by
          rw [hxs_eq]
          cases hwt : w :: t with
          | nil => simp [hwt] at hmem_wt
          | cons y ys =>
            simp only [List.zip_cons_cons, List.tail_cons, List.mem_cons]
            exact Or.inr (by simpa [hwt] using hmem_wt)
        rw [hadj pq.1 pq.2]
        exact List.mem_map.mpr ⟨pq, hmem_xs, rfl⟩
      let Rz (x y : Neighbor C.centers (C.ownerCycle.owner k)) : Prop :=
        x.val ∈ DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.interiorSites C.centers ∧
        y.val ∈ DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.interiorSites C.centers ∧
        (activeLink C.centers (C.ownerCycle.owner k)).Adj x y
      have hwalk_zs : Relation.ReflTransGen Rz nu w := by
        refine list_zip_reflTransGen Rz (fun h => ⟨h.2.1, h.1, h.2.2.symm⟩) zs (fun pq hpq => ?_)
          nu hnu_mem w hw_mem
        exact ⟨hdrop_non pq.1 (List.of_mem_zip hpq).1,
          hdrop_non pq.2 (List.mem_of_mem_tail (List.of_mem_zip hpq).2),
          hzs_adj pq hpq⟩
      have lift_zs : ∀ {x y : Neighbor C.centers (C.ownerCycle.owner k)},
          Relation.ReflTransGen Rz x y →
          ∀ (hx : x.val ∈ DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.interiorSites C.centers)
            (hy : y.val ∈ DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.interiorSites C.centers),
          Relation.ReflTransGen (DiskCovering.Geometry.CentralPatch.CentralRootBlock.adj C.centers) ⟨x.val, hx⟩ ⟨y.val, hy⟩ := by
        intro x y hxy
        induction hxy with
        | refl => intro hx hy; exact Relation.ReflTransGen.refl
        | @tail b' c' _ hstep ih =>
          intro hx hc
          refine (ih hx hstep.1).tail ?_
          obtain ⟨_, f, _, hbf, hcf⟩ := (activeLink_adj_iff b' c').mp hstep.2.2
          exact C.face_adjacency f hbf hcf (fun h => hstep.2.2.ne (Subtype.ext h))
      exact lift_zs hwalk_zs u.property hw_non
  let w_fn : Fin C.ownerCycle.count → DiskCovering.Geometry.CentralPatch.CentralRootBlock.InteriorVertex C.centers :=
    fun k => Classical.choose (owner_link_data k)
  have hw_spec : ∀ k : Fin C.ownerCycle.count,
      VoronoiAdjacent C.centers (C.ownerCycle.owner k) (w_fn k).val ∧
      VoronoiAdjacent C.centers (C.ownerCycle.owner (C.ownerCycle.next k)) (w_fn k).val ∧
      (∀ u : DiskCovering.Geometry.CentralPatch.CentralRootBlock.InteriorVertex C.centers,
        VoronoiAdjacent C.centers (C.ownerCycle.owner k) u.val →
        Relation.ReflTransGen (DiskCovering.Geometry.CentralPatch.CentralRootBlock.adj C.centers) u (w_fn k)) :=
    fun k => Classical.choose_spec (owner_link_data k)
  have refl_symm : ∀ {x y : DiskCovering.Geometry.CentralPatch.CentralRootBlock.InteriorVertex C.centers},
      Relation.ReflTransGen (DiskCovering.Geometry.CentralPatch.CentralRootBlock.adj C.centers) x y →
      Relation.ReflTransGen (DiskCovering.Geometry.CentralPatch.CentralRootBlock.adj C.centers) y x := by
    intro x y hxy
    induction hxy with
    | refl => exact Relation.ReflTransGen.refl
    | @tail b' c' _ hstep ih =>
      exact (Relation.ReflTransGen.single ⟨hstep.1.symm, by
        obtain ⟨_, p, hp1, hp2⟩ := hstep; exact ⟨p, hp2, hp1⟩⟩).trans ih
  let lift (i : Fin C.siteCount) : DiskCovering.Geometry.CentralPatch.CentralRootBlock.InteriorVertex C.centers :=
    if hi : i ∈ DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.interiorSites C.centers then ⟨i, hi⟩
    else w_fn (Classical.choose ((C.ownerCycle_exact i).mp (by
      by_contra hno
      exact hi ((mem_nonowners_iff_not_owner C i).mpr hno))))
  have lift_int : ∀ (i : Fin C.siteCount) (hi : i ∈ DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.interiorSites C.centers),
      lift i = ⟨i, hi⟩ := fun i hi => by
    dsimp [lift]; split_ifs; rfl
  have lift_own : ∀ (i : Fin C.siteCount) (hi : i ∉ DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.interiorSites C.centers),
      ∃ k : Fin C.ownerCycle.count, C.ownerCycle.owner k = i ∧ lift i = w_fn k := by
    intro i hi
    have hown : i ∈ C.owners := by
      by_contra hno
      exact hi ((mem_nonowners_iff_not_owner C i).mpr hno)
    refine ⟨Classical.choose ((C.ownerCycle_exact i).mp hown), ?_, ?_⟩
    · exact Classical.choose_spec ((C.ownerCycle_exact i).mp hown)
    · dsimp [lift]; split_ifs; rfl
  have lift_step : ∀ u v : Fin C.siteCount, VoronoiAdjacent C.centers u v →
      Relation.ReflTransGen (DiskCovering.Geometry.CentralPatch.CentralRootBlock.adj C.centers) (lift u) (lift v) := by
    intro u v huv
    by_cases hu : u ∈ DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.interiorSites C.centers <;>
      by_cases hv : v ∈ DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.interiorSites C.centers
    · rw [lift_int u hu, lift_int v hv]
      exact Relation.ReflTransGen.single huv
    · obtain ⟨kv, hkv_own, hkv_lift⟩ := lift_own v hv
      rw [lift_int u hu, hkv_lift]
      have huv_sym : VoronoiAdjacent C.centers (C.ownerCycle.owner kv) u := by
        rw [hkv_own]
        exact ⟨huv.1.symm, by obtain ⟨_, p, hp1, hp2⟩ := huv; exact ⟨p, hp2, hp1⟩⟩
      exact (hw_spec kv).2.2 ⟨u, hu⟩ huv_sym
    · obtain ⟨ku, hku_own, hku_lift⟩ := lift_own u hu
      rw [hku_lift, lift_int v hv]
      have huv' : VoronoiAdjacent C.centers (C.ownerCycle.owner ku) v := by rw [hku_own]; exact huv
      exact refl_symm ((hw_spec ku).2.2 ⟨v, hv⟩ huv')
    · obtain ⟨ku, hku_own, hku_lift⟩ := lift_own u hu
      obtain ⟨kv, hkv_own, hkv_lift⟩ := lift_own v hv
      rw [hku_lift, hkv_lift]
      have hadj_own : VoronoiAdjacent C.centers (C.ownerCycle.owner ku) (C.ownerCycle.owner kv) := by
        rw [hku_own, hkv_own]; exact huv
      rcases hno_chord ku kv hadj_own with rfl | hprev
      · exact (hw_spec (C.ownerCycle.next ku)).2.2 (w_fn ku) (hw_spec ku).2.1
      · rw [hprev]
        exact refl_symm ((hw_spec (C.ownerCycle.next kv)).2.2 (w_fn kv) (hw_spec kv).2.1)
  have lift_reach : ∀ {x y : Fin C.siteCount},
      Relation.ReflTransGen (voronoiDualGraph C.centers) x y →
      Relation.ReflTransGen (DiskCovering.Geometry.CentralPatch.CentralRootBlock.adj C.centers) (lift x) (lift y) := by
    intro x y hxy
    induction hxy with
    | refl => exact Relation.ReflTransGen.refl
    | @tail u v _ huv ih => exact ih.trans (lift_step u v huv)
  have hgoal := lift_reach hreach
  rw [lift_int a.val a.property, lift_int b.val b.property] at hgoal
  exact hgoal

theorem fourteen_no_outside {R : ℝ} (C : ActualCompetitor R) (hB : C.owners.card = 14) :
    C.outsideBlock.card = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro v hv
  obtain ⟨hv_non, hv_not_blk⟩ := Finset.mem_sdiff.mp hv
  let vx : DiskCovering.Geometry.CentralPatch.CentralRootBlock.InteriorVertex C.centers := ⟨v, hv_non⟩
  have hconn := interior_graph_connected C hB C.root vx
  have hinblk : Combinatorics.RootBlock.InBlock (DiskCovering.Geometry.CentralPatch.CentralRootBlock.adj C.centers) C.root vx := by
    refine ⟨hconn, fun s hsr hsv => ?_⟩
    exact Combinatorics.RootBlock.noncut_of_neighbor_paths (DiskCovering.Geometry.CentralPatch.CentralRootBlock.adj C.centers)
      (fun u hu => hu.1 rfl)
      (fun u₁ u₂ hu => ⟨hu.1.symm, by obtain ⟨_, p, hp1, hp2⟩ := hu; exact ⟨p, hp2, hp1⟩⟩)
      s (fun a b ha hb => nonowner_link_avoid C hB s a b ha hb) C.root vx
      (fun h => hsr h.symm) (fun h => hsv h.symm) hconn
  have hv_blk : v ∈ C.block := by
    rw [C.block_eq_original, DiskCovering.Geometry.CentralPatch.CentralRootBlock.mem_originalBlock C.root vx, Combinatorics.RootBlock.mem_block]
    exact hinblk
  exact hv_not_blk hv_blk

end

end DiskCovering.N27.Lower.B14.OwnerArea.NoOutside
