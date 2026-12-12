module

public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceCoefficients
public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiWalkChains
public import DiskCovering.N28.Lower.Minimality.ChainBoundary

@[expose] public section

namespace DiskCovering.N28.Lower.Minimality.ThreeChain
open Geometry.UnitDiskVoronoi Geometry.Radial.RadialNormalization DiskCovering.N28.Lower.Minimality.TwoSideCapacity Geometry.FiniteComplex.FiniteBoundaryIntegral Geometry.FiniteComplex.FiniteDirectedCycles Geometry.Rod.FiniteDirectedCycles
open Geometry.UnitDiskVoronoi.VoronoiFaceCoefficients Geometry.UnitDiskVoronoi.VoronoiCycleFilling Geometry.UnitDiskVoronoi.VoronoiWalkChains Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
open Classification.OwnerCycleRotation (shifted next_shift)
open scoped BigOperators Classical
noncomputable section
variable {n : ℕ} {d : Fin n → Point} {r : ℝ}

private theorem boundary_coefficient (hn : NormalizedCover d r) (q : VoronoiFace d → ZMod 2)
    {u v : Fin n} (edge : VoronoiAdjacent d u v) :
    let S := Finset.univ.filter (fun f => q f≠0)
    edgeCoefficient q (edgeOfAdjacent edge)≠0 ↔
      (u,v)∈boundaryEdges S sides ∨ (v,u)∈boundaryEdges S sides := by
  let S := Finset.univ.filter (fun f => q f≠0)
  let e := edgeOfAdjacent edge
  let V := S.filter (fun f => touch f e)
  let T (z : Fin n×Fin n) := S.filter (fun f => z∈sides f)
  have hq : ∀ b : ZMod 2,b≠0 → b=1 := by decide
  have co : edgeCoefficient q e=(V.card:ZMod 2) := by
    unfold edgeCoefficient
    rw [show (V.card:ZMod 2)=∑ _∈V,(1:ZMod 2) by simp]
    simp only [V,S,Finset.sum_filter,faceBoundary]
    apply Finset.sum_congr rfl
    intro f _
    by_cases hf : q f=0
    · simp [hf]
    · have one := hq _ hf
      by_cases ht : touch f e <;> simp [one,ht]
  have ve : V=T (u,v)∪T (v,u) := by
    ext f
    have alt := directed_or_swap_iff (Geometry.UnitDiskVoronoi.VoronoiInteriorLink.siteGraph d) (positiveTriangle f)
      (positiveTriangle_valid hn f) u v
    rw [positiveTriangle_vertices] at alt
    simp only [V,T,Finset.mem_union,Finset.mem_filter,touch,e,edgeOfAdjacent,Finset.insert_subset_iff,
      Finset.singleton_subset_iff]
    change _ ↔ (_∧(u,v)∈directedEdges (positiveTriangle f))∨(_∧(v,u)∈directedEdges (positiveTriangle f))
    have ne := edge.1
    tauto
  have dis : Disjoint (T (u,v)) (T (v,u)) := Finset.disjoint_left.mpr fun f hx hy =>
    Geometry.CentralPatch.CentralPatchIncidence.positive_no_reverse hn f (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2
  have ht (z : Fin n×Fin n) : (T z).card=if z∈allEdges S sides then 1 else 0 := by
    have le1 : (T z).card≤1 := Finset.card_le_one.mpr fun f hf g hg =>
      directed_edge_unique hn f g z (Finset.mem_filter.mp hf).2 (Finset.mem_filter.mp hg).2
    have nf : (T z).Nonempty ↔ z∈allEdges S sides := by
      constructor
      · rintro ⟨f,hf⟩
        exact Finset.mem_biUnion.mpr ⟨f,(Finset.mem_filter.mp hf).1,(Finset.mem_filter.mp hf).2⟩
      · intro h
        obtain ⟨f,hf,hv⟩ := Finset.mem_biUnion.mp h
        exact ⟨f,Finset.mem_filter.mpr ⟨hf,hv⟩⟩
    by_cases h : z∈allEdges S sides
    · have := Finset.card_pos.mpr (nf.mpr h)
      rw [ite_eq_left h]; omega
    · rw [ite_eq_right h,Finset.card_eq_zero,Finset.not_nonempty_iff_eq_empty.mp (fun hh => h (nf.mp hh))]
  change edgeCoefficient q e≠0 ↔ _∈boundaryEdges S sides ∨ _∈boundaryEdges S sides
  rw [co,ve,Finset.card_union_of_disjoint dis,ht,ht]
  by_cases p : (u,v)∈allEdges S sides <;> by_cases s : (v,u)∈allEdges S sides <;>
    simp [p,s,boundaryEdges]; decide

/-- Every simple cycle using a directed outer edge is the positively oriented
reduced boundary of an original face set. Orientation propagates by exact
in-degree/out-degree balance; the F₂ filling only supplies unordered support. -/
theorem original_cycle {k : ℕ} [NeZero k] (hn : NormalizedCover d r) (v : Fin k ↪ Fin n)
    (step : ∀ i,VoronoiAdjacent d (v i) (v (finRotate k i)))
    (separated : ∀ i,finRotate k (finRotate k i)≠i)
    (free : (v (finRotate k 0),v 0)∉allEdges (Finset.univ : Finset (VoronoiFace d)) sides) :
    ∃ S : Finset (VoronoiFace d), boundaryEdges S sides=Finset.univ.image (fun i => (v i,v (finRotate k i))) := by
  let t := finRotate k
  let E (i : Fin k) := edgeOfAdjacent (step i)
  let zig := fun i : Fin k => (v i,v (t i))
  have inj : Function.Injective E := by
    intro i j he
    rcases Geometry.CentralPatch.CentralPatchBoundary.edge_eq_or_swap (step i) (step j) he with H|H
    · exact v.injective H.1
    · have a := v.injective H.1
      have b := v.injective H.2
      exact (separated i (by change t (t i)=i; rw [b,←a])).elim
  let chain : Edge d→ZMod 2 := ∑ i,atom (E i)
  have closed : (Geometry.FiniteComplex.FiniteCycleFilling.incidence Geometry.UnitDiskVoronoi.VoronoiCycleFilling.Edge.src Geometry.UnitDiskVoronoi.VoronoiCycleFilling.Edge.dst).mulVecLin chain=0 := by
    rw [show chain=∑ i,atom (edgeOfAdjacent (step i)) from rfl,map_sum]
    simp_rw [incidence_atom]
    funext u
    simp only [Finset.sum_apply,Pi.add_apply,Pi.zero_apply,Finset.sum_add_distrib]
    rw [Equiv.sum_comp (finRotate k) (fun j => endpoint (v j) u),zmodTwo_add_self]
  obtain ⟨q,fill,_⟩ := existsUnique_actual_filling hn chain closed
  let S := Finset.univ.filter (fun f => q f≠0)
  let B := boundaryEdges S sides
  have pair {x y : Fin n} (near : VoronoiAdjacent d x y) :
      (x,y)∈B ∨ (y,x)∈B ↔ ∃ i, (x=v i ∧ y=v (t i)) ∨ (x=v (t i) ∧ y=v i) := by
    have coefficient : edgeCoefficient q (edgeOfAdjacent near)≠0 ↔ (x,y)∈B ∨ (y,x)∈B :=
      boundary_coefficient hn q near
    rw [←coefficient,edgeCoefficient_of_filling q chain fill]
    constructor
    · intro h
      by_contra no
      apply h
      have diff (i : Fin k) : edgeOfAdjacent near≠E i := fun eq =>
        no ⟨i,Geometry.CentralPatch.CentralPatchBoundary.edge_eq_or_swap near (step i) eq⟩
      simp [chain,atom,diff]
    · rintro ⟨i,how⟩
      have he : edgeOfAdjacent near=E i := by
        apply Subtype.ext
        change ({x,y} : Finset (Fin n)) = {v i,v (t i)}
        rcases how with ⟨u,w⟩|⟨u,w⟩
        · rw [u,w]
        · rw [u,w,Finset.pair_comm]
      rw [he]
      simp [chain,atom,inj.eq_iff]
  have arc (i : Fin k) : zig i∈B ∨ (zig i).swap∈B := (pair (step i)).mpr ⟨i,Or.inl ⟨rfl,rfl⟩⟩
  have no_rev (z : Fin n×Fin n) (hz : z∈B) : z.swap∉B := fun h => (Finset.mem_filter.mp hz).2 (Finset.mem_filter.mp h).1
  have near {z : Fin n×Fin n} (hz : z∈B) : VoronoiAdjacent d z.1 z.2 := by
    obtain ⟨f,_,hf⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp hz).1
    obtain ⟨_,_,ha,hb,ne,_,_,_⟩ := directed_edge_owners hn f hf
    exact ⟨ne,f.witness,f.witness_mem hn.no_three_collinear _ ha,f.witness_mem hn.no_three_collinear _ hb⟩
  have support (z : Fin n×Fin n) (hz : z∈B) : ∃ i,z=zig i ∨ z=(zig i).swap := by
    obtain ⟨i,H|H⟩ := (pair (near hz)).mp (Or.inl hz)
    · exact ⟨i,Or.inl (Prod.ext H.1 H.2)⟩
    · exact ⟨i,Or.inr (Prod.ext H.1 H.2)⟩
  have bal := boundaryEdges_balanced S sides (fun f _ => Geometry.CentralPatch.CentralPatchBoundary.positive_edges_balanced hn f)
    (fun f _ g _ e hf hg => directed_edge_unique hn f g e hf hg)
  have base : zig 0∈B := (arc 0).resolve_right fun h => free (by
    obtain ⟨f,_,hf⟩ := Finset.mem_biUnion.mp (Finset.mem_filter.mp h).1
    exact Finset.mem_biUnion.mpr ⟨f,Finset.mem_univ _,hf⟩)
  have advance (i : Fin k) (forward : zig i∈B) : zig (t i)∈B := by
    have incoming₀ : (incoming B (v (t i))).Nonempty :=
      ⟨zig i,Finset.mem_filter.mpr ⟨forward,rfl⟩⟩
    obtain ⟨z,hz⟩ := Finset.card_pos.mp (show 0<(Geometry.FiniteComplex.FiniteDirectedCycles.outgoing B (v (t i))).card by
      rw [bal]; exact Finset.card_pos.mpr incoming₀)
    obtain ⟨inB,src⟩ := Finset.mem_filter.mp hz
    obtain ⟨j,he|he⟩ := support z inB
    · rw [he] at src
      have jj : j=t i := v.injective src
      simpa [he,jj] using inB
    · rw [he] at src
      have jj : j=i := t.injective (v.injective src)
      subst j
      exact (no_rev _ forward (he ▸ inB)).elim
  have every (i : Fin k) : zig i∈B := by
    have it (l : ℕ) : zig (t^[l] 0)∈B := by
      induction l with
      | zero => exact base
      | succ j ih => rw [Function.iterate_succ_apply']; exact advance _ ih
    have ident : t^[i.val] 0=i := by
      apply Fin.ext
      rw [Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_iterate_val]
      simp [Nat.mod_eq_of_lt i.isLt]
    simpa only [ident] using it i.val
  refine ⟨S,Finset.Subset.antisymm ?_ ?_⟩
  · intro z hz
    obtain ⟨j,he|he⟩ := support z hz
    · exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,he.symm⟩
    · exact (no_rev _ (every j) (he ▸ hz)).elim
  · intro z hz
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hz
    exact every i

end
end DiskCovering.N28.Lower.Minimality.ThreeChain
