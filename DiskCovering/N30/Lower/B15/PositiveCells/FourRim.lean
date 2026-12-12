module

public import DiskCovering.N30.Lower.B15.PositiveCells.FourCensus

@[expose] public section

namespace DiskCovering.N30.Lower.B15.PositiveCells.FourCensus
open DiskCovering.N30.Lower.Classification Classification.B17Profile.SeventeenProfile DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralBarrier
open DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open scoped BigOperators Classical
noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
variable (v : Fin 4 ↪ Fin M.diagram.m) (A : Profile M.diagram v) (sz : P.size=11)

private theorem endpoints (i : Fin P.size) : P.vertex i∈(P.insideFace i).val ∧
    P.vertex (finRotate P.size i)∈(P.insideFace i).val := by
  obtain ⟨_,_,h₁,h₂,_⟩:=directed_edge_owners M.diagram.normalizedCover _ (P.inside_edge i)
  exact ⟨h₁,h₂⟩

include A sz in
private theorem rim_face (f : M.diagram.Face) :
    (Finset.univ.filter (fun i=>P.insideFace i=f)).card≤
      2*(if multiplicity (onFace M.diagram v f)=0 then 1 else 0)+
        (if multiplicity (onFace M.diagram v f)=1 then 1 else 0) := by
  let T:=Finset.univ.filter (fun i=>P.insideFace i=f)
  let S:=Finset.univ.filter (fun i=>P.vertex i∈f.val)
  let H:=Finset.univ.filter (fun i=>v i∈f.val)
  have deep (i : Fin 4) : v i∈deepSites M.diagram.center:=
    A.whole ▸ Finset.mem_image_of_mem v (Finset.mem_univ i)
  have dis : Disjoint (S.image P.vertex) (H.image v):=by
    apply Finset.disjoint_left.mpr
    intro z h g
    obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp h
    obtain ⟨j,_,eqn⟩:=Finset.mem_image.mp g
    exact (Finset.mem_sdiff.mp (deep j)).2 (eqn.symm ▸ (Finset.mem_inter.mp (P.vertex_mem i)).2)
  have subset : S.image P.vertex ∪ H.image v⊆f.val:=by
    intro x hx
    rcases Finset.mem_union.mp hx with a|b
    · obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp a;exact (Finset.mem_filter.mp hi).2
    · obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp b;exact (Finset.mem_filter.mp hi).2
  have bound:=Finset.card_le_card subset
  rw [Finset.card_union_of_disjoint dis,Finset.card_image_of_injective _ P.vertex.injective,
    Finset.card_image_of_injective _ v.injective,M.diagram.face_card] at bound
  have count : H.card=multiplicity (onFace M.diagram v f):=by
    simp only [H,Finset.card_filter,multiplicity,onFace,decide_eq_true_eq]
  rw [count] at bound
  have incident (i : Fin P.size) (h : i∈T) : i∈S ∧ finRotate P.size i∈S:=by
    have eqn:=(Finset.mem_filter.mp h).2
    have both:=endpoints M P i
    rw [eqn] at both
    exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,both.1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,both.2⟩⟩
  change T.card≤_
  by_cases nil : T=∅
  · simp [nil]
  obtain ⟨i,hi⟩:=Finset.nonempty_iff_ne_empty.mpr nil
  have sub : T⊆S:=fun i h=>(incident i h).1
  have drop : T.card<S.card:=by
    by_contra! h
    have eq:=Finset.eq_of_subset_of_card_le sub h
    have next (j : Fin P.size) (hj : j∈S) : finRotate P.size j∈S:=(incident j (eq.symm ▸ hj)).2
    have reach : ∀ i j : Fin P.size,∃ a : Fin P.size,(finRotate P.size)^[a.val] i=j:=by
      rw [sz];decide +kernel
    have full : S=Finset.univ:=by
      apply Finset.eq_univ_of_forall
      intro j
      obtain ⟨a,e⟩:=reach i j
      have path (k : ℕ) : (finRotate P.size)^[k] i∈S:=by
        induction k with
        | zero => exact sub hi
        | succ k ih => simpa only [Function.iterate_succ_apply'] using next _ ih
      exact e ▸ path a.val
    rw [full,Finset.card_univ,Fintype.card_fin,sz] at bound
    omega
  split_ifs <;> omega

include A sz in
/-- An inner rim edge has one true inside face. A face with one deep
vertex can occur once, and a face with no deep vertex can occur twice. -/
theorem rim_budget : 11≤2*count M.diagram v 0+count M.diagram v 1 := by
  let D:=M.diagram
  have mem (i : Fin P.size) : P.insideFace i∈core D:=
    (core_iff D _).mpr ((P.inside_subset i).trans (originalBlock_subset M.root))
  have paid:=Finset.sum_le_sum (s:=core D) (fun f _=>rim_face M P v A sz f)
  have sum : (∑ f∈core D,(Finset.univ.filter (fun i=>P.insideFace i=f)).card)=P.size:=by
    rw [Finset.sum_card_fiberwise_eq_card_filter]
    simp [mem]
  rw [sum,sz,Finset.sum_add_distrib,←Finset.mul_sum] at paid
  simpa only [count,Finset.card_filter] using paid

include A sz in
theorem has_triangle : 0<count M.diagram v 3 := by
  have rim:=rim_budget M P v A sz
  have high : 24≤∑ i,(neighbors M.diagram.center (v i)).card:=by
    simpa using Finset.sum_le_sum (s:=Finset.univ) (fun i _=>A.high i)
  have h:=A.face_balance
  have g:=A.incidence
  obtain ⟨lo,hi⟩:=A.edge_count
  omega

end
end DiskCovering.N30.Lower.B15.PositiveCells.FourCensus
