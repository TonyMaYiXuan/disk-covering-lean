module

public import DiskCovering.N30.Lower.Classification.ShortCapsCount

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.ShortCaps
open Root (upperRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.N30.Lower.Classification.ShortSeparator DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceCoefficients
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiWalkChains DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink
open scoped Classical BigOperators
noncomputable section

variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)

/-- Original nonowners occurring in at least one selected face, except for the physical
separator middle vertex itself. No incident-star inclusion is presumed. -/
def insideSites {i : Fin D.B} {k : ℕ} (P : Bridge D i (path D i k)) : Finset (Fin D.m) :=
  D.interiorSites.filter fun x => x≠P.middle ∧ ∃ f∈capFaces D P,x∈f.val

theorem nonowner_ne {x : Fin D.m} (hx : x∈D.interiorSites) (j : Fin D.B) :
    x ≠ D.boundary.owner j := by
  intro he
  exact (Finset.mem_sdiff.mp hx).2 (he ▸ D.boundary.owner_boundary j)

/-- Actual site-link propagation makes membership of just one incident face sufficient
for the full original star to lie on the same side of the separator. -/
theorem inside_star {i : Fin D.B} {k : ℕ} (P : Bridge D i (path D i k))
    {x : Fin D.m} (hx : x∈insideSites D P) (g : D.Face) (hxg : x∈g.val) : g∈capFaces D P := by
  obtain ⟨hni,hxm,f,hf,hxf⟩ := Finset.mem_filter.mp hx
  have hzero (e : Edge D.center) (he : x∈e.val) : edgeCoefficient (coefficients D P) e = 0 := by
    rw [cap_edge D P]
    have houter (t : ℕ) : e ≠ outerRod D (path D i t) := by
      intro h
      rw [h] at he
      rcases (Finset.mem_insert.mp he) with a | b
      · exact nonowner_ne D hni _ a
      · exact nonowner_ne D hni _ (Finset.mem_singleton.mp b)
    have hleft : e ≠ edgeOfAdjacent P.left.symm := by
      intro h
      rw [h] at he
      rcases (Finset.mem_insert.mp he) with a | b
      · exact hxm a
      · exact nonowner_ne D hni _ (Finset.mem_singleton.mp b)
    have hright : e ≠ edgeOfAdjacent P.right.symm := by
      intro h
      rw [h] at he
      rcases (Finset.mem_insert.mp he) with a | b
      · exact nonowner_ne D hni _ a
      · exact hxm (Finset.mem_singleton.mp b)
    simp [capChain,arcChain,Finset.sum_apply,atom,houter,hleft,hright]
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _,?_⟩
  intro hg
  exact (Finset.mem_filter.mp hf).2
    (incident_faces_zero_of_one_zero D.normalizedCover _ x hzero g hxg hg f hxf)

def edgeFaces (x u : Fin D.m) : Finset D.Face :=
  Finset.univ.filter fun f => x∈f.val ∧ u∈f.val

private theorem edge_faces_card {i : Fin D.B} {k : ℕ} (P : Bridge D i (path D i k))
    {x u : Fin D.m} (hx : x∈insideSites D P) (h : VoronoiAdjacent D.center x u) :
    (edgeFaces D x u).card=2 :=
  interior_pair_faces_card D.normalizedCover (Finset.mem_sdiff.mp (Finset.mem_filter.mp hx).1).2 h

private theorem edge_faces_sub {i : Fin D.B} {k : ℕ} (P : Bridge D i (path D i k))
    {x u : Fin D.m} (hx : x∈insideSites D P) : edgeFaces D x u ⊆ capFaces D P :=
  fun f hf => inside_star D P hx f (Finset.mem_filter.mp hf).2.1

theorem edge_faces_zero {x u : Fin D.m} (hxu : x≠u)
    (r : Fin D.m → ℕ) (heq : r x=r u) (f : D.Face) (hf : f∈edgeFaces D x u) :
    (∑ e∈directedEdges (positiveTriangle f),compareWeight (r e.1) (r e.2))=0 := by
  let t := positiveTriangle f
  have ht := positiveTriangle_valid D.normalizedCover f
  have hab : (t.a,t.b) ≠ (t.b,t.c) := fun h => ht.1.1 (congrArg Prod.fst h)
  have hac : (t.a,t.b) ≠ (t.c,t.a) := fun h => ht.2.2.1 (congrArg Prod.fst h).symm
  have hbc : (t.b,t.c) ≠ (t.c,t.a) := fun h => ht.2.1.1 (congrArg Prod.fst h)
  have hxm : x∈t.vertices := by rw [positiveTriangle_vertices]; exact (Finset.mem_filter.mp hf).2.1
  have hum : u∈t.vertices := by rw [positiveTriangle_vertices]; exact (Finset.mem_filter.mp hf).2.2
  simp only [DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices,Finset.mem_insert,Finset.mem_singleton] at hxm hum
  have hor : r t.a=r t.b ∨ r t.b=r t.c ∨ r t.c=r t.a := by grind
  change (∑ e∈directedEdges t,compareWeight (r e.1) (r e.2))=0
  simp only [directedEdges,Finset.sum_insert,Finset.mem_insert,Finset.mem_singleton,
    hab,hac,hbc,or_self,not_false_eq_true,Finset.sum_singleton]
  rcases hor with h | h | h <;> rw [h] <;> unfold compareWeight <;> split_ifs <;> norm_num <;> omega

theorem choose_neighbor {x : Fin D.m} (hx : x∈D.interiorSites) (A : Finset (Fin D.m))
    (hA : A.card≤3) : ∃ u, VoronoiAdjacent D.center x u ∧ u∉A := by
  have hdeg := interior_degree_at_least_four D.normalizedCover D.prepared.private_points x
    (Finset.mem_sdiff.mp hx).2
  have hn : ¬neighbors D.center x ⊆ A := by intro h; have := Finset.card_le_card h; omega
  obtain ⟨u,hu,hout⟩ := Finset.not_subset.mp hn
  exact ⟨u,mem_neighbors.mp hu,hout⟩

theorem one_inside_count {i : Fin D.B} {k : ℕ} (hk₀ : 0 < k) (hk : k<D.B)
    (P : Bridge D i (path D i k)) {x : Fin D.m} (hx : x∈insideSites D P) :
    k+2 ≤ (capFaces D P).card := by
  obtain ⟨b,hb,hm⟩ := exists_ranks D hk P
  have h₀ := (Finset.mem_filter.mp hx).1
  have hmid := (Finset.mem_filter.mp hx).2.1
  obtain ⟨u,hu,_⟩ := choose_neighbor D h₀ ∅ (by simp)
  let r := fun t => if t=x then b u else b t
  have heq : r x = r u := by simp [r]
  have h := rank_budget D hk₀ hk P r
    (fun {t} ht => by simp [r,(nonowner_ne D h₀ _).symm,hb t ht])
    (by simp [r,hmid.symm,hm]) (edgeFaces D x u) (edge_faces_sub D P hx)
    (edge_faces_zero D hu.1 r heq)
  rwa [edge_faces_card D P hx hu] at h

theorem two_inside_count {i : Fin D.B} {k : ℕ} (hk₀ : 0 < k) (hk : k<D.B)
    (P : Bridge D i (path D i k)) {x y : Fin D.m}
    (hx : x∈insideSites D P) (hy : y∈insideSites D P) (hxy : x≠y) :
    k+4 ≤ (capFaces D P).card := by
  obtain ⟨b,hb,hm⟩ := exists_ranks D hk P
  have h₁ := (Finset.mem_filter.mp hx).1
  have h₂ := (Finset.mem_filter.mp hy).1
  have hxm := (Finset.mem_filter.mp hx).2.1
  have hym := (Finset.mem_filter.mp hy).2.1
  obtain ⟨u,hxu,hu⟩ := choose_neighbor D h₁ {y} (by simp)
  have huy : u≠y := fun h => hu (Finset.mem_singleton.mpr h)
  obtain ⟨v,hyv,hv⟩ := choose_neighbor D h₂ {x,u} (Finset.card_le_two.trans (by decide))
  have hvx : v≠x := fun h => hv (h ▸ Finset.mem_insert_self _ _)
  have hvu : v≠u := fun h => hv (by simp [h])
  let r := fun t => if t=x then b u else if t=y then b v else b t
  have hru : r x=r u := by simp [r,hxu.1.symm,huy]
  have hrv : r y=r v := by simp [r,hxy.symm,hvx,hyv.1.symm]
  have hdis : Disjoint (edgeFaces D x u) (edgeFaces D y v) := by
    apply Finset.disjoint_left.mpr
    intro f hf hg
    have hxuf := (Finset.mem_filter.mp hf).2
    have hyvf := (Finset.mem_filter.mp hg).2
    have hsub : ({x,u,y,v} : Finset (Fin D.m)) ⊆ f.val := by
      simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]
      exact ⟨hxuf.1,hxuf.2,hyvf⟩
    have hh := Finset.card_le_card hsub
    have h4 : ({x,u,y,v} : Finset (Fin D.m)).card=4 := by
      simp [hxu.1,hxy,hvx.symm,huy,hvu.symm,hyv.1]
    rw [h4,D.face_card f] at hh
    omega
  have h := rank_budget D hk₀ hk P r
    (fun {t} ht => by simp [r,(nonowner_ne D h₁ _).symm,(nonowner_ne D h₂ _).symm,hb t ht])
    (by simp [r,hxm.symm,hym.symm,hm]) (edgeFaces D x u ∪ edgeFaces D y v)
    (Finset.union_subset (edge_faces_sub D P hx) (edge_faces_sub D P hy)) (by
      intro f hf
      rcases Finset.mem_union.mp hf with hf | hf
      · exact edge_faces_zero D hxu.1 r hru f hf
      · exact edge_faces_zero D hyv.1 r hrv f hf)
  rw [Finset.card_union_of_disjoint hdis,edge_faces_card D P hx hxu,edge_faces_card D P hy hyv] at h
  exact h

/-- The complete single-cap face-price restrictions for spans three and four, on the
actual selected nonowners. In the 29-site case a span-three short cap has none. -/
theorem large_cap_counts {i : Fin D.B} {k l : ℕ} (ht : k+l=D.B) (hk : k≤11)
    (hB : 16≤D.B ∧ D.B≤18) (hN : D.m≤30) (P : Bridge D i (path D i k))
    (hU : D.rho<upperRadius) :
    (k≤4 ∧ (D.B=16 → k≤3) ∧ (D.B=17 → D.m≤29 → k≤3)) ∧
      (k=4 → (insideSites D P).card=0) ∧
      (k=3 → (insideSites D P).card≤1) ∧
      (k=3 → D.m≤29 → D.B≤17 → (insideSites D P).card=0) := by
  have hsp := actual_span_bounds D ht hk hB hN P hU
  refine ⟨hsp,?_⟩
  have he := (diagram_faces D).2
  have htotal : (outsideFaces D P).card + (capFaces D P).card = D.faces.card := by
    rw [outsideFaces, Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _),Finset.card_univ]
    exact Fintype.card_coe _
  have hcounts (hm : 3≤k) :
      (l=13 → 35<(outsideFaces D P).card) ∧
      (l=14 → 34<(outsideFaces D P).card) ∧ (l=15 → 33<(outsideFaces D P).card) := by
    have hpos : 0<k := by omega
    have hproper : k<D.B := by omega
    refine ⟨?_,?_,?_⟩
    · intro h
      have h' := outside_faces_count D ht hpos hproper hk P hU 1 (by simpa using h)
      norm_num [Price.single] at h'
      exact_mod_cast h'
    · intro h
      have h' := outside_faces_count D ht hpos hproper hk P hU 2 (by simpa using h)
      norm_num [Price.single] at h'
      exact_mod_cast h'
    · intro h
      have h' := outside_faces_count D ht hpos hproper hk P hU 3 (by simpa using h)
      norm_num [Price.single] at h'
      exact_mod_cast h'
  have h₁ {hm : 3≤k} (hs : 0<(insideSites D P).card) : k+2≤(capFaces D P).card := by
    obtain ⟨x,hx⟩ := Finset.card_pos.mp hs
    exact one_inside_count D (by omega) (by omega) P hx
  constructor
  · intro h4
    by_contra! hbad
    have H := h₁ (hm:=by omega) (by omega)
    obtain ⟨a,b,c⟩ := hcounts (by omega)
    by_cases h : l=13
    · have := a h
      omega
    · have := b (by omega)
      omega
  constructor
  · intro h3
    by_contra! hbad
    obtain ⟨x,hx,y,hy,hxy⟩ := Finset.one_lt_card.mp hbad
    have H := two_inside_count D (by omega) (by omega) P hx hy hxy
    obtain ⟨a,b,c⟩ := hcounts (by omega)
    by_cases h : l=13
    · have := a h
      omega
    by_cases h' : l=14
    · have := b h'
      omega
    · have := c (by omega)
      omega
  · intro h3 hm hb
    by_contra! hbad
    have H := h₁ (hm:=by omega) (by omega)
    obtain ⟨a,b,_⟩ := hcounts (by omega)
    by_cases h : l=13
    · have := a h
      omega
    · have := b (by omega)
      omega

end
end DiskCovering.N30.Lower.Classification.ShortCaps
