module

public import DiskCovering.N28.Lower.Classification.ActualCentral
public import DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiNoSeparatingTriangle

@[expose] public section

/-! Count the incidences of the genuine deep sites with the edges of their
actual central block. Rim edges consume no incidence and only a deep pair can
be counted twice. Equality forces every possible deep pair and forbids every
chord between two rim vertices. -/
namespace DiskCovering.N28.Lower.B16.DeepCount
open Geometry.UnitDiskVoronoi (PrivateWitnesses unitBoundaryCells)
open Geometry.UnitDiskVoronoi Geometry.Radial.RadialNormalization Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle
open Geometry.CentralPatch.CentralRootBlock Geometry.CentralPatch.CentralBarrier Geometry.CentralPatch.CentralPatchEuler Geometry.Rod.TwoLayerBoundaryCount
open Classification.ActualCentral
open scoped Classical BigOperators
noncomputable section
variable {n : ℕ} {d : Fin n → Point} {σ : ℝ} {C : BoundaryCycle d} (A : Frame d σ C)

def nonrim := edges d (originalBlock A.root) \ boundaryPairs d (originalBlock A.root)
def touching := (nonrim A).filter fun e => (e ∩ deepSites d).Nonempty
def double := (touching A).filter fun e => e⊆deepSites d

theorem count_patch :
    (deepSites d).card+A.rim.size=(originalBlock A.root).card := by
  have he : originalBlock A.root \ shellSites d=deepSites d := by
    ext z
    constructor
    · intro hz
      exact Finset.mem_sdiff.mpr ⟨originalBlock_subset A.root (Finset.mem_sdiff.mp hz).1,(Finset.mem_sdiff.mp hz).2⟩
    · intro hz
      exact Finset.mem_sdiff.mpr ⟨A.deep hz,(Finset.mem_sdiff.mp hz).2⟩
  rw [← he,A.rim.size_eq_shell_card]
  exact Finset.card_sdiff_add_card_inter _ _

theorem count_nonrim : (nonrim A).card+A.rim.size+A.rim.size+3=3*(originalBlock A.root).card := by
  have h := Geometry.CentralPatch.CentralPatchEuler.edge_count A.diagram.normalized A.root A.rootDeep A.deep
    (by have := A.ten; omega) A.rim
  have hs := Finset.card_sdiff_add_card_eq_card (Geometry.CentralPatch.CentralPatchEuler.boundaryPairs_subset A.diagram.normalized (originalBlock A.root))
  rw [Geometry.CentralPatch.CentralPatchEuler.boundaryPairs_card A.diagram.normalized A.rim] at hs
  dsimp only [nonrim]
  omega

theorem double_sub : (double A)⊆(deepSites d).powersetCard 2 := by
  intro e he
  obtain ⟨h,hD⟩ := Finset.mem_filter.mp he
  have hI := (Finset.mem_sdiff.mp (Finset.mem_filter.mp h).1).1
  exact Finset.mem_powersetCard.mpr ⟨hD,edge_card_two hI⟩

theorem boundary_shell {e : Finset (Fin n)} (he : e∈boundaryPairs d (originalBlock A.root)) :
    e⊆shellSites d := by
  obtain ⟨ab,hab,rfl⟩ := Finset.mem_image.mp he
  rw [A.rim.rim_complete] at hab
  obtain ⟨i,_,hi⟩ := Finset.mem_image.mp hab
  subst ab
  exact Finset.insert_subset_iff.mpr ⟨(Finset.mem_inter.mp (A.rim.vertex_mem i)).2,
    Finset.singleton_subset_iff.mpr (Finset.mem_inter.mp (A.rim.vertex_mem _)).2⟩

private theorem degree_at {z : Fin n} (hz : z∈deepSites d) :
    (Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors d z).card≤((touching A).filter fun e => z∈e).card := by
  let pair (v : Fin n) : Finset (Fin n) := {z,v}
  have hnin := (Finset.mem_sdiff.mp hz).2
  have hinj : Set.InjOn pair (↑(Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors d z)) := by
    intro x hx y _ hxy
    have hne := (Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.mem_neighbors.mp hx).1
    have hin : x∈pair y := hxy ▸ (by simp [pair] : x∈pair x)
    simpa [pair,hne.symm] using hin
  have hsub : (Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors d z).image pair⊆((touching A).filter fun e => z∈e) := by
    rintro e he
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp he
    have hadj := Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.mem_neighbors.mp hv
    have hvQ := block_deep_neighbors A.root (deep_bypass A.diagram.normalized) (A.deep hz) hnin hadj
    have hQ : pair v∈edges d (originalBlock A.root) :=
      Finset.mem_filter.mpr ⟨(pair_mem_voronoiEdges_iff ..).mpr hadj,
        Finset.insert_subset_iff.mpr ⟨A.deep hz,Finset.singleton_subset_iff.mpr hvQ⟩⟩
    have hR : pair v∉boundaryPairs d (originalBlock A.root) :=
      fun h => hnin ((boundary_shell A) h (by simp [pair]))
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hQ,hR⟩,
      z,Finset.mem_inter.mpr ⟨by simp [pair],hz⟩⟩,by simp [pair]⟩
  simpa only [Finset.card_image_of_injOn hinj] using Finset.card_le_card hsub

private theorem degree_sum :
    (∑ z∈deepSites d,(Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors d z).card)≤(touching A).card+(double A).card := by
  have h6 := Finset.sum_le_sum (s:=deepSites d) (fun z hz => degree_at A (z:=z) hz)
  have H : ∀ e∈(touching A), ((deepSites d).filter fun z => z∈e).card ≤
      1+(if e⊆deepSites d then 1 else 0) := by
    intro e he
    have htwo := edge_card_two (Finset.mem_sdiff.mp (Finset.mem_filter.mp he).1).1
    let J := (deepSites d).filter fun z => z∈e
    have hsub : J⊆e := fun z hz => (Finset.mem_filter.mp hz).2
    have hD : J⊆deepSites d := Finset.filter_subset _ _
    by_cases h : e⊆deepSites d
    · simpa only [h,ite_true,htwo] using Finset.card_le_card hsub
    · have hne : J≠e := fun heq => h (heq ▸ hD)
      have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub,hne⟩)
      change J.card ≤ _
      rw [ite_eq_right h]
      omega
  have hp := Finset.sum_le_sum H
  have eq : (∑ z∈deepSites d,((touching A).filter fun e => z∈e).card) =
      ∑ e∈(touching A),((deepSites d).filter fun z => z∈e).card := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
  rw [← eq,Finset.sum_add_distrib,← Finset.card_filter] at hp
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one] at hp
  change _ ≤ (touching A).card+(double A).card at hp
  exact h6.trans hp

theorem incidence_bound (hd : ∀ z∈deepSites d,6≤(Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors d z).card) :
    6*(deepSites d).card≤(touching A).card+(double A).card := by
  have H := Finset.sum_le_sum hd
  simp only [Finset.sum_const,nsmul_eq_mul,Nat.cast_id] at H
  have htotal := degree_sum A
  omega

/-- This bound applies to every extracted root block, with or without
exterior attachments and without any prescribed labeling of its deep graph. -/
theorem capacity (hd : ∀ z∈deepSites d,6≤(Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors d z).card) :
    6*(deepSites d).card+2*A.rim.size+3 ≤
    3*(originalBlock A.root).card+Nat.choose (deepSites d).card 2 := by
  have H := (incidence_bound A) hd
  have ht := Finset.card_le_card (Finset.filter_subset (fun e => (e∩deepSites d).Nonempty) (nonrim A))
  change (touching A).card≤(nonrim A).card at ht
  have hx := Finset.card_le_card (double_sub A)
  rw [Finset.card_powersetCard] at hx
  have hE := (count_nonrim A)
  omega

/-- At nine rim vertices and three deep sites, the degree bound uses
every available deep edge and leaves no chord between rim vertices. -/
theorem nine_edges
    (hd : ∀ z∈deepSites d,6≤(Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors d z).card)
    (h9 : A.rim.size=9) (h3 : (deepSites d).card=3) :
    (∀ a∈deepSites d,∀ b∈deepSites d,a≠b → VoronoiAdjacent d a b) ∧
    (∀ e∈edges d (originalBlock A.root),e⊆shellSites d → e∈boundaryPairs d (originalBlock A.root)) := by
  have hE := (count_nonrim A)
  have hcount := count_patch A
  have hsum := (incidence_bound A) hd
  have hT := Finset.filter_subset (fun e => (e∩deepSites d).Nonempty) (nonrim A)
  change (touching A)⊆(nonrim A) at hT
  have hX := (double_sub A)
  have he := Finset.card_le_card hT
  have hx := Finset.card_le_card hX
  have hpair : ((deepSites d).powersetCard 2).card=3 := by rw [Finset.card_powersetCard,h3]; decide
  have eqT : (touching A)=(nonrim A) := Finset.eq_of_subset_of_card_le hT (by omega)
  have eqX : (double A)=(deepSites d).powersetCard 2 := Finset.eq_of_subset_of_card_le hX (by omega)
  constructor
  · intro a ha b hb hab
    have hm : ({a,b}:Finset (Fin n))∈(double A) := by
      rw [eqX]
      exact Finset.mem_powersetCard.mpr ⟨Finset.insert_subset_iff.mpr
        ⟨ha,Finset.singleton_subset_iff.mpr hb⟩,by simp [hab]⟩
    exact (pair_mem_voronoiEdges_iff ..).mp
      (Finset.mem_filter.mp (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hm).1).1).1).1
  · intro e he hshell
    by_contra hr
    have hn : e∈(nonrim A) := Finset.mem_sdiff.mpr ⟨he,hr⟩
    rw [←eqT] at hn
    obtain ⟨z,hz⟩ := (Finset.mem_filter.mp hn).2
    obtain ⟨hze,hzd⟩ := Finset.mem_inter.mp hz
    exact (Finset.mem_sdiff.mp hzd).2 (hshell hze)

/-- With eight shell vertices the flat alternative forces exactly two deep
vertices. With twelve vertices and nine on the rim, equality determines all
deep edges and excludes every chord on the same rim. -/
theorem actual_routes {d : Fin 28 → Point} {C : BoundaryCycle d} {σ : ℝ} (A : Frame d σ C)
    (h16 : C.count=16) (hd : ∀ z∉unitBoundaryCells d,6≤(Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors d z).card) :
    (A.rim.size=8 → (deepSites d).card=2 ∧ (originalBlock A.root).card=10) ∧
    (A.rim.size=9 → (deepSites d).card=3 →
      (∀ a∈deepSites d,∀ b∈deepSites d,a≠b → VoronoiAdjacent d a b) ∧
      (∀ e∈edges d (originalBlock A.root),e⊆shellSites d → e∈boundaryPairs d (originalBlock A.root))) := by
  have hD (z) (hz : z∈deepSites d) := hd z (mem_interiorSites.mp (Finset.mem_sdiff.mp hz).1)
  have hc := boundary_card_add_interior_card d
  rw [←C.count_eq_boundary_card,h16] at hc
  have hup := Finset.card_le_card (originalBlock_subset A.root)
  have hcount := (count_patch A)
  have hcap := (capacity A) hD
  constructor
  · intro h8
    rw [h8] at hcount hcap
    have hten := A.ten
    have hq : (deepSites d).card=2 ∨ (deepSites d).card=3 ∨ (deepSites d).card=4 := by omega
    rcases hq with h|h|h
    · exact ⟨h,by omega⟩
    all_goals rw [h] at hcap
    all_goals norm_num [Nat.choose] at hcap
    all_goals omega
  · exact nine_edges A hD

/-- All three deep sites and all three shell port faces are recovered on the
original diagram. Every deep site has precisely four adjacent shell sites. -/
theorem nine_core_of_degree (hp : PrivateWitnesses d σ)
    (hd : ∀ z∈deepSites d,6≤(Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors d z).card)
    (h9 : A.rim.size=9) (h3 : (deepSites d).card=3) :
    (∀ z∈deepSites d,(Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors d z).card=6 ∧
      ((Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors d z)∩shellSites d).card=4) ∧
    (∃ f : VoronoiFace d,f.val=deepSites d ∧
      ∀ a∈deepSites d,∀ b∈deepSites d,a≠b →
      ∃ s∈shellSites d,∃ g : VoronoiFace d,g≠f ∧ g.val={a,b,s}) := by
  have hc := (nine_edges A hd h9 h3).1
  have ho {z} (hz : z∈deepSites d) : z∉unitBoundaryCells d := mem_interiorSites.mp (Finset.mem_sdiff.mp hz).1
  constructor
  · intro z hz
    let N := Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors d z
    have h6 := hd z hz
    have htotal := degree_sum A
    have he := count_nonrim A
    have hQ := count_patch A
    have ht := Finset.card_le_card (Finset.filter_subset (fun e => (e∩deepSites d).Nonempty) (nonrim A))
    change (touching A).card≤(nonrim A).card at ht
    have hx := Finset.card_le_card (double_sub A)
    rw [Finset.card_powersetCard,h3] at hx
    norm_num [Nat.choose] at hx
    have hrest := Finset.sum_le_sum (s:=(deepSites d).erase z)
      (fun v hv => hd v (Finset.mem_of_mem_erase hv))
    rw [Finset.sum_const,Finset.card_erase_of_mem hz,h3] at hrest
    norm_num at hrest
    have hsum := Finset.sum_erase_add (deepSites d) (fun v => (Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors d v).card) hz
    have deg : N.card=6 := by dsimp only [N]; omega
    refine ⟨deg,?_⟩
    have hdiff : N \ shellSites d=(deepSites d).erase z := by
      ext v
      constructor
      · intro hv
        obtain ⟨hv,hvS⟩ := Finset.mem_sdiff.mp hv
        have hv' := Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.mem_neighbors.mp hv
        have hvI := deep_neighbor_interior (Finset.mem_sdiff.mp hz).1 (Finset.mem_sdiff.mp hz).2 hv'
        exact Finset.mem_erase.mpr ⟨hv'.1.symm,Finset.mem_sdiff.mpr ⟨hvI,hvS⟩⟩
      · intro hv
        obtain ⟨hne,hv⟩ := Finset.mem_erase.mp hv
        exact Finset.mem_sdiff.mpr ⟨Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.mem_neighbors.mpr (hc z hz v hv hne.symm),(Finset.mem_sdiff.mp hv).2⟩
    have hsplit := Finset.card_sdiff_add_card_inter N (shellSites d)
    rw [hdiff,Finset.card_erase_of_mem hz,h3,deg] at hsplit
    change (N ∩ shellSites d).card = 4
    omega
  · obtain ⟨a,b,c,hab,hac,hbc,hs⟩ := Finset.card_eq_three.mp h3
    have ha : a∈deepSites d := by simp [hs]
    have hb : b∈deepSites d := by simp [hs]
    have hc' : c∈deepSites d := by simp [hs]
    obtain ⟨f,hf⟩ := Geometry.UnitDiskVoronoi.VoronoiNoSeparatingTriangle.normalized_three_cycle_is_face A.diagram.normalized hp
      (hc a ha b hb hab) (hc b hb c hc' hbc) (hc c hc' a ha hac.symm)
    have hfd : f.val=deepSites d := hf.trans hs.symm
    refine ⟨f,hfd,?_⟩
    intro v hv w hw hvw
    obtain ⟨g,hne,hv',hw'⟩ := Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.interior_edge_second_face A.diagram.normalized (ho hv) f
      (by rwa [hfd]) (by rwa [hfd]) hvw
    obtain ⟨s,hs',hsv,hsw⟩ := face_exists_third_label g v w
    have hg : g.val={v,w,s} := by
      symm
      apply Finset.eq_of_subset_of_card_le (by simpa [Finset.insert_subset_iff] using And.intro hv' (And.intro hw' hs'))
      simp [g.card,hvw,hsv.symm,hsw.symm]
    refine ⟨s,?_,g,hne,hg⟩
    by_contra hnot
    have hsQ := Geometry.CentralPatch.CentralPatchLink.deep_face_subset A.diagram.normalized A.root (A.deep hv) (Finset.mem_sdiff.mp hv).2 g hv' hs'
    have hsD : s∈deepSites d := Finset.mem_sdiff.mpr ⟨originalBlock_subset A.root hsQ,hnot⟩
    apply hne
    apply Subtype.ext
    rw [hfd]
    exact Finset.eq_of_subset_of_card_le (by
      rw [hg]
      exact Finset.insert_subset_iff.mpr ⟨hv,Finset.insert_subset_iff.mpr
        ⟨hw,Finset.singleton_subset_iff.mpr hsD⟩⟩) (by rw [h3,g.card])

/-- The same three-deep core in the sixteen-owner flat branch. -/
theorem nine_core {d : Fin 28 → Point} {C : BoundaryCycle d} {σ : ℝ} (A : Frame d σ C)
    (_h16 : C.count=16) (hp : PrivateWitnesses d σ)
    (hd : ∀ z∉unitBoundaryCells d,6≤(Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors d z).card)
    (h9 : A.rim.size=9) (h3 : (deepSites d).card=3) :
    (∀ z∈deepSites d,(Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors d z).card=6 ∧
      ((Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors d z)∩shellSites d).card=4) ∧
    (∃ f : VoronoiFace d,f.val=deepSites d ∧
      ∀ a∈deepSites d,∀ b∈deepSites d,a≠b →
      ∃ s∈shellSites d,∃ g : VoronoiFace d,g≠f ∧ g.val={a,b,s}) :=
  nine_core_of_degree A hp (fun z hz => hd z (mem_interiorSites.mp (Finset.mem_sdiff.mp hz).1)) h9 h3

end
end DiskCovering.N28.Lower.B16.DeepCount
