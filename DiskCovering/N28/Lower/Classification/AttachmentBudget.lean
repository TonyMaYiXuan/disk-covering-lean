module

public import DiskCovering.N28.Lower.Classification.ActualCentral
public import DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
public import DiskCovering.Geometry.CentralPatch.CentralBlockContainment
public import DiskCovering.Geometry.Radial.BoundaryFaceCount

@[expose] public section

namespace DiskCovering.N28.Lower.Classification.ActualCentral
open Geometry.UnitDiskVoronoi (unitBoundaryCells)
open Geometry.UnitDiskVoronoi Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open Geometry.CentralPatch.CentralRootBlock Geometry.CentralPatch.CentralPatchEuler Geometry.Rod.TwoLayerBoundaryCount Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open scoped Classical BigOperators
noncomputable section
variable {n : ℕ} {d : Fin n → Point} {σ : ℝ} {C : BoundaryCycle d} (A : Frame d σ C)

def Frame.outside := interiorSites d \ originalBlock A.root

theorem Frame.unique_attachment {x : Fin n} (hx : x∈A.outside) :
    ((neighbors d x) ∩ originalBlock A.root).card≤1 := by
  have hh := Finset.mem_sdiff.mp hx
  let v : InteriorVertex d := ⟨x,hh.1⟩
  have hout : v∉Combinatorics.RootBlock.block (adj d) A.root := by
    intro hv
    exact hh.2 ((mem_originalBlock A.root v).mpr hv)
  apply Finset.card_le_one.mpr
  intro a ha b hb
  obtain ⟨hea,hqa⟩ := Finset.mem_inter.mp ha
  obtain ⟨heb,hqb⟩ := Finset.mem_inter.mp hb
  let va : InteriorVertex d := ⟨a,originalBlock_subset A.root hqa⟩
  let vb : InteriorVertex d := ⟨b,originalBlock_subset A.root hqb⟩
  have hh : va=vb := Combinatorics.RootBlock.outside_neighbor_unique (adj d) (adj_symm d) hout
    ((mem_originalBlock A.root va).mp hqa) ((mem_originalBlock A.root vb).mp hqb)
    (mem_neighbors.mp hea) (mem_neighbors.mp heb)
  exact congrArg Subtype.val hh

/-- Edges off the central block either use two actual exterior interior labels or
one attachment edge at their unique central neighbor. -/
theorem Frame.interior_edge_bound :
    (edges d (interiorSites d)).card ≤ (edges d (originalBlock A.root)).card +
      A.outside.card.choose 2 + A.outside.card := by
  let Q := originalBlock A.root
  let X := A.outside
  let star (x : Fin n) := ((neighbors d x)∩Q).image (fun y => ({x,y}:Finset (Fin n)))
  have mixed {x y : Fin n} (hx : x∈X) (hy : y∈Q) (h : VoronoiAdjacent d x y) :
      ({x,y}:Finset (Fin n))∈X.biUnion star :=
    Finset.mem_biUnion.mpr ⟨x,hx,Finset.mem_image.mpr ⟨y,Finset.mem_inter.mpr ⟨mem_neighbors.mpr h,hy⟩,rfl⟩⟩
  have hs : edges d (interiorSites d) ⊆ ((edges d Q)∪X.powersetCard 2) ∪ X.biUnion star := by
    intro e he
    have pair := Finset.card_eq_two.mp (edge_card_two he)
    obtain ⟨a,b,hab,rfl⟩ := pair
    obtain ⟨hedge,hI⟩ := Finset.mem_filter.mp he
    have h := (pair_mem_voronoiEdges_iff d a b).mp hedge
    have haI := hI (by simp : a∈({a,b}:Finset (Fin n)))
    have hbI := hI (by simp : b∈({a,b}:Finset (Fin n)))
    by_cases ha : a∈Q <;> by_cases hb : b∈Q
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨hedge,Finset.insert_subset_iff.mpr
          ⟨ha, Finset.singleton_subset_iff.mpr hb⟩⟩))
    · apply Finset.mem_union_right
      rw [Finset.pair_comm]
      exact mixed (Finset.mem_sdiff.mpr ⟨hbI,hb⟩) ha ((pair_mem_voronoiEdges_iff d b a).mp
        (by rwa [Finset.pair_comm]))
    · exact Finset.mem_union_right _ (mixed (Finset.mem_sdiff.mpr ⟨haI,ha⟩) hb h)
    · apply Finset.mem_union_left
      apply Finset.mem_union_right
      exact Finset.mem_powersetCard.mpr ⟨Finset.insert_subset_iff.mpr
        ⟨Finset.mem_sdiff.mpr ⟨haI,ha⟩,Finset.singleton_subset_iff.mpr (Finset.mem_sdiff.mpr ⟨hbI,hb⟩)⟩,Finset.card_pair hab⟩
  have hsmall (x : Fin n) (hx : x∈X) : (star x).card≤1 :=
    Finset.card_image_le.trans (A.unique_attachment hx)
  have hsum := (Finset.card_biUnion_le (s:=X) (t:=star)).trans (Finset.sum_le_sum hsmall)
  have hstar : (X.biUnion star).card ≤ X.card := by simpa using hsum
  have h1 := Finset.card_union_le (edges d Q) (X.powersetCard 2)
  have h2 := Finset.card_union_le ((edges d Q)∪X.powersetCard 2) (X.biUnion star)
  rw [Finset.card_powersetCard] at h1
  exact (Finset.card_le_card hs).trans (by change _≤(edges d Q).card+X.card.choose 2+X.card; omega)

private theorem degree_edge_bound {x : Fin n} :
    (neighbors d x).card ≤ ((voronoiEdges d).filter (fun e => x∈e)).card := by
  let p (y : Fin n) : Finset (Fin n) := {x,y}
  have inj : Set.InjOn p (neighbors d x) := by
    intro a ha b hb he
    have hm : a∈p b := he ▸ (by simp [p] : a∈p a)
    simpa [p,(mem_neighbors.mp ha).1.symm] using hm
  rw [←Finset.card_image_of_injOn inj]
  apply Finset.card_le_card
  rintro e he
  obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp he
  exact Finset.mem_filter.mpr ⟨(pair_mem_voronoiEdges_iff d _ _).mpr (mem_neighbors.mp hv),by simp [p]⟩

/-- Interior degrees count a mixed edge once, an interior edge twice, and
an owner edge zero times. All selected owner edges are charged explicitly. -/
theorem degree_budget_for (O : Finset (Finset (Fin n))) (ho : O ⊆ voronoiEdges d)
    (owner : ∀ e ∈ O,e ⊆ unitBoundaryCells d) :
    (∑ x∈interiorSites d,(neighbors d x).card)+O.card ≤
      (voronoiEdges d).card+(edges d (interiorSites d)).card := by
  let I := interiorSites d
  let E := voronoiEdges d
  have hd := Finset.sum_le_sum (s:=I) (fun x _ => degree_edge_bound (d:=d) (x:=x))
  have heq : (∑ x∈I,(E.filter (fun e => x∈e)).card)=∑ e∈E,(I.filter fun x => x∈e).card := by
    simp only [Finset.card_filter]
    rw [Finset.sum_comm]
  change _≤∑ x∈I,(E.filter (fun e => x∈e)).card at hd
  rw [heq] at hd
  have H (e : Finset (Fin n)) (he : e∈E) :
      (I.filter fun x => x∈e).card+(if e∈O then 1 else 0) ≤ 1+(if e⊆I then 1 else 0) := by
    have hc := ((mem_voronoiEdges_iff d e).mp he).1
    have hfi : (I.filter fun x => x∈e)=e∩I := by ext x; simp [and_comm]
    rw [hfi]
    by_cases hr : e∈O
    · have hz : e ∩ I = ∅ := by
        apply Finset.disjoint_iff_inter_eq_empty.mp
        apply Finset.disjoint_left.mpr
        intro x hx hi
        exact (mem_interiorSites.mp hi) (owner e hr hx)
      rw [hz,Finset.card_empty,ite_eq_left hr]
      omega
    · have hcard := Finset.card_sdiff_add_card_inter e I
      rw [ite_eq_right hr]
      by_cases hsub : e⊆I
      · rw [ite_eq_left hsub]; omega
      · have hv := Finset.card_pos.mpr (Finset.sdiff_nonempty.mpr hsub)
        rw [ite_eq_right hsub]; omega
  have hh := Finset.sum_le_sum H
  simp only [Finset.sum_add_distrib,Finset.sum_boole,Finset.filter_mem_eq_inter,
    Finset.sum_const,nsmul_eq_mul,mul_one] at hh
  rw [Finset.inter_eq_right.mpr (show O ⊆ E from ho)] at hh
  simp only [Finset.filter_mem_eq_inter] at hd
  exact (Nat.add_le_add_right hd O.card).trans hh

theorem degree_budget {d : Fin n → Point} (C : BoundaryCycle d) (hB : 3≤C.count) :
    (∑ x∈interiorSites d,(neighbors d x).card)+C.count ≤
      (voronoiEdges d).card+(edges d (interiorSites d)).card := by
  rw [← (Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdges_card C) hB]
  apply degree_budget_for (Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdges C) ((Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdges_subset C) (by omega))
  intro e he x hx
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp he
  rcases Finset.mem_insert.mp hx with rfl|hx
  · exact C.owner_boundary j
  · simpa only [Finset.mem_singleton.mp hx] using C.owner_boundary (C.next j)

end
end DiskCovering.N28.Lower.Classification.ActualCentral
