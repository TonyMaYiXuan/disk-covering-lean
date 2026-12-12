module

public import DiskCovering.N12.Lower.Classification.ComplexTable
public import DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler

@[expose] public section

/-! The two Euler formulas for an actual finite triangular face system.
Double counting literal unordered face edges gives `3 F + B = 2 E`.
Combining this with skeleton Euler gives the exact face count required by
`ComplexTable.legal`; neither face injectivity nor planarity is assumed
for the double-counting identity. -/

namespace DiskCovering.N12.Lower.Classification.ComplexEuler
open DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler
open DiskCovering.N12.Lower.Geometry.FiniteComplexGlue
open scoped BigOperators Classical
noncomputable section

variable {B I : ℕ} {F : Type*}
  (s : F → Finset (Fin (B+I))) (hs : ∀ f, (s f).card = 3)

def triangle (f : F) : Triangle (Fin (B+I)) :=
  ⟨DiskCovering.N12.Lower.Classification.ComplexTable.labels s hs f 0,DiskCovering.N12.Lower.Classification.ComplexTable.labels s hs f 1,
    DiskCovering.N12.Lower.Classification.ComplexTable.labels s hs f 2⟩

theorem triangle_mem (f : F) (v : Fin (B+I)) :
    v ∈ (triangle s hs f).vertices ↔ v ∈ s f := by
  rw [DiskCovering.N12.Lower.Classification.ComplexTable.mem_labels s hs f v]
  simp only [triangle,DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices,Finset.mem_insert,Finset.mem_singleton]

theorem triangle_valid (f : F) :
    (triangle s hs f).Valid (DiskCovering.N12.Lower.Geometry.FiniteComplexGlue.siteGraph s) := by
  have h01 : DiskCovering.N12.Lower.Classification.ComplexTable.labels s hs f 0 < DiskCovering.N12.Lower.Classification.ComplexTable.labels s hs f 1 :=
    (DiskCovering.N12.Lower.Classification.ComplexTable.labels s hs f).strictMono (by decide)
  have h12 : DiskCovering.N12.Lower.Classification.ComplexTable.labels s hs f 1 < DiskCovering.N12.Lower.Classification.ComplexTable.labels s hs f 2 :=
    (DiskCovering.N12.Lower.Classification.ComplexTable.labels s hs f).strictMono (by decide)
  refine ⟨⟨ne_of_lt h01,f,DiskCovering.N12.Lower.Classification.ComplexTable.labels_mem s hs f 0,
    DiskCovering.N12.Lower.Classification.ComplexTable.labels_mem s hs f 1⟩,
    ⟨ne_of_lt h12,f,DiskCovering.N12.Lower.Classification.ComplexTable.labels_mem s hs f 1,
      DiskCovering.N12.Lower.Classification.ComplexTable.labels_mem s hs f 2⟩,
    ⟨(ne_of_lt (h01.trans h12)).symm,f,DiskCovering.N12.Lower.Classification.ComplexTable.labels_mem s hs f 2,
      DiskCovering.N12.Lower.Classification.ComplexTable.labels_mem s hs f 0⟩⟩

theorem triangle_edge_iff (f : F) (u v : Fin (B+I)) (hne : u ≠ v) :
    s(u,v) ∈ (triangle s hs f).edges ↔ u ∈ s f ∧ v ∈ s f := by
  constructor
  · intro he
    exact ⟨(triangle_mem s hs f u).1
      ((triangle s hs f).edge_endpoint_mem he (by simp)),
      (triangle_mem s hs f v).1
      ((triangle s hs f).edge_endpoint_mem he (by simp))⟩
  · rintro ⟨hu,hv⟩
    have hu' := (triangle_mem s hs f u).2 hu
    have hv' := (triangle_mem s hs f v).2 hv
    simp only [DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices,Finset.mem_insert,Finset.mem_singleton] at hu' hv'
    rcases hu' with rfl | rfl | rfl <;> rcases hv' with rfl | rfl | rfl <;>
      simp_all [DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler.Triangle.edges,Sym2.eq_swap]

variable [Fintype F] in
theorem triangle_edge_count (u v : Fin (B+I)) (hne : u ≠ v) :
    (Finset.univ.filter (fun f : F => s(u,v) ∈ (triangle s hs f).edges)).card =
      pairCount s u v := by
  simp only [triangle_edge_iff s hs _ u v hne,pairCount]

theorem triangle_edges_card (f : F) : (triangle s hs f).edges.card = 3 := by
  have ht := triangle_valid s hs f
  have hab := ht.1.ne
  have hbc := ht.2.1.ne
  have hca := ht.2.2.ne
  simp [DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler.Triangle.edges,hab,hbc,hca,Ne.symm hab,Ne.symm hca]

def boundaryNext (B : ℕ) (hB : 3 ≤ B) (i : Fin B) : Fin B :=
  ⟨if i.val+1 < B then i.val+1 else 0,by split_ifs <;> omega⟩

theorem boundaryNext_val (hB : 3 ≤ B) (i : Fin B) :
    (boundaryNext B hB i).val = (i.val+1)%B := by
  dsimp [boundaryNext]
  split_ifs with hi
  · exact (Nat.mod_eq_of_lt hi).symm
  · have he : i.val+1 = B := by omega
    simp [he]

def boundaryEdge (B I : ℕ) (hB : 3 ≤ B) (i : Fin B) : Sym2 (Fin (B+I)) :=
  s(⟨i.val,by omega⟩,
    ⟨(boundaryNext B hB i).val,by have h := (boundaryNext B hB i).isLt; omega⟩)

def boundaryEdges (B I : ℕ) (hB : 3 ≤ B) : Finset (Sym2 (Fin (B+I))) :=
  Finset.univ.image (boundaryEdge B I hB)

theorem boundaryEdge_injective (hB : 3 ≤ B) :
    Function.Injective (boundaryEdge B I hB) := by
  intro i j he
  rcases Sym2.eq_iff.mp he with ⟨he,_⟩ | ⟨he,hf⟩
  · exact Fin.ext (congrArg (fun x : Fin (B+I) => x.val) he)
  · have ha := congrArg Fin.val he
    have hb := congrArg Fin.val hf
    change i.val = (boundaryNext B hB j).val at ha
    change (boundaryNext B hB i).val = j.val at hb
    dsimp [boundaryNext] at ha hb
    split_ifs at ha hb <;> omega

theorem boundaryEdges_card (hB : 3 ≤ B) : (boundaryEdges B I hB).card = B := by
  rw [boundaryEdges,Finset.card_image_of_injective _ (boundaryEdge_injective hB)]
  simp

theorem boundaryEdges_mem_iff (hB : 3 ≤ B) (u v : Fin (B+I)) :
    s(u,v) ∈ boundaryEdges B I hB ↔ boundaryPair B u.val v.val := by
  constructor
  · intro he
    obtain ⟨i,_,he⟩ := Finset.mem_image.mp he
    rcases Sym2.eq_iff.mp he with ⟨hu,hv⟩ | ⟨hu,hv⟩
    · have hu' := congrArg Fin.val hu
      have hv' := congrArg Fin.val hv
      change i.val = u.val at hu'
      change (boundaryNext B hB i).val = v.val at hv'
      refine ⟨?_,?_,Or.inl ?_⟩
      · omega
      · have h := (boundaryNext B hB i).isLt; omega
      · rw [← hu',← hv',boundaryNext_val]
    · have hu' := congrArg Fin.val hu
      have hv' := congrArg Fin.val hv
      change i.val = v.val at hu'
      change (boundaryNext B hB i).val = u.val at hv'
      refine ⟨?_,?_,Or.inr ?_⟩
      · have h := (boundaryNext B hB i).isLt; omega
      · omega
      · rw [← hu',← hv',boundaryNext_val]
  · rintro ⟨hu,hv,hstep⟩
    rcases hstep with hstep | hstep
    · refine Finset.mem_image.mpr ⟨⟨u.val,hu⟩,Finset.mem_univ _,?_⟩
      apply Sym2.eq_iff.mpr
      left
      refine ⟨Fin.ext rfl,Fin.ext ?_⟩
      simpa only [boundaryNext_val] using hstep
    · refine Finset.mem_image.mpr ⟨⟨v.val,hv⟩,Finset.mem_univ _,?_⟩
      apply Sym2.eq_iff.mpr
      right
      refine ⟨Fin.ext rfl,Fin.ext ?_⟩
      simpa only [boundaryNext_val] using hstep

variable [Fintype F] (hB : 3 ≤ B)
  (hpair : ∀ u v : Fin (B+I), u ≠ v → pairCount s u v =
    if boundaryPair B u.val v.val then 1 else if SiteAdj s u v then 2 else 0)

include hpair

theorem boundaryEdges_subset :
    boundaryEdges B I hB ⊆ (DiskCovering.N12.Lower.Geometry.FiniteComplexGlue.siteGraph s).edgeFinset := by
  intro e he
  obtain ⟨u,v⟩ := e
  have hb := (boundaryEdges_mem_iff hB u v).1 he
  have hne : u ≠ v := by
    intro huv
    subst v
    have hs : (u.val+1)%B = u.val := hb.2.2.elim id id
    have hub := hb.1
    by_cases hh : u.val+1 < B
    · rw [Nat.mod_eq_of_lt hh] at hs
      omega
    · have he : u.val+1 = B := by omega
      rw [he,Nat.mod_self] at hs
      omega
  have hc := hpair u v hne
  rw [ite_eq_left hb] at hc
  have hp : 0 < (Finset.univ.filter (fun f : F => u ∈ s f ∧ v ∈ s f)).card := by
    change 0 < pairCount s u v
    omega
  obtain ⟨f,hf⟩ := Finset.card_pos.mp hp
  have hadj : SiteAdj s u v := ⟨hne,f,(Finset.mem_filter.mp hf).2⟩
  exact SimpleGraph.mem_edgeFinset.mpr
    ((SimpleGraph.mem_edgeSet (DiskCovering.N12.Lower.Geometry.FiniteComplexGlue.siteGraph s)).mpr hadj)

omit hpair in
theorem triangle_incidence_sum :
    (∑ e ∈ (DiskCovering.N12.Lower.Geometry.FiniteComplexGlue.siteGraph s).edgeFinset,
      (Finset.univ.filter (fun f : F => e ∈ (triangle s hs f).edges)).card) =
        3*Fintype.card F := by
  calc
    _ = ∑ e ∈ (DiskCovering.N12.Lower.Geometry.FiniteComplexGlue.siteGraph s).edgeFinset,
        ∑ f : F, if e ∈ (triangle s hs f).edges then 1 else 0 := by
          simp only [Finset.card_eq_sum_ones,Finset.sum_filter]
    _ = ∑ f : F, ∑ e ∈ (DiskCovering.N12.Lower.Geometry.FiniteComplexGlue.siteGraph s).edgeFinset,
        if e ∈ (triangle s hs f).edges then 1 else 0 := by rw [Finset.sum_comm]
    _ = ∑ f : F, (triangle s hs f).edges.card := by
      apply Finset.sum_congr rfl
      intro f hf
      have heq : (DiskCovering.N12.Lower.Geometry.FiniteComplexGlue.siteGraph s).edgeFinset.filter
          (fun e => e ∈ (triangle s hs f).edges) = (triangle s hs f).edges := by
        ext e
        simp only [Finset.mem_filter]
        constructor
        · exact fun h => h.2
        · intro he
          have hg := ((triangle s hs f).valid_iff_edges_subset _).1
            (triangle_valid s hs f) e he
          exact ⟨by simpa only [SimpleGraph.mem_edgeFinset] using hg,he⟩
      rw [← Finset.sum_filter,heq]
      simp
    _ = 3*Fintype.card F := by simp [triangle_edges_card,Nat.mul_comm]

theorem edge_incidence_plus_boundary (e : Sym2 (Fin (B+I)))
    (he : e ∈ (DiskCovering.N12.Lower.Geometry.FiniteComplexGlue.siteGraph s).edgeFinset) :
    (Finset.univ.filter (fun f : F => e ∈ (triangle s hs f).edges)).card +
      (if e ∈ boundaryEdges B I hB then 1 else 0) = 2 := by
  obtain ⟨u,v⟩ := e
  have hadj : SiteAdj s u v := by
    exact (SimpleGraph.mem_edgeSet (DiskCovering.N12.Lower.Geometry.FiniteComplexGlue.siteGraph s)).mp
      (SimpleGraph.mem_edgeFinset.mp he)
  rw [triangle_edge_count s hs u v hadj.1,hpair u v hadj.1]
  by_cases hb : boundaryPair B u.val v.val
  · simp [hb,(boundaryEdges_mem_iff hB u v).2 hb]
  · have hn : s(u,v) ∉ boundaryEdges B I hB :=
      fun h => hb ((boundaryEdges_mem_iff hB u v).1 h)
    simp [hb,hn,hadj]

include hs hB
theorem edge_incidence :
    3*Fintype.card F+B = 2*(DiskCovering.N12.Lower.Geometry.FiniteComplexGlue.siteGraph s).edgeFinset.card := by
  have hcount :
      (∑ e ∈ (DiskCovering.N12.Lower.Geometry.FiniteComplexGlue.siteGraph s).edgeFinset,
        ((Finset.univ.filter (fun f : F => e ∈ (triangle s hs f).edges)).card +
          (if e ∈ boundaryEdges B I hB then 1 else 0))) =
      ∑ _e ∈ (DiskCovering.N12.Lower.Geometry.FiniteComplexGlue.siteGraph s).edgeFinset, 2 :=
    Finset.sum_congr rfl (edge_incidence_plus_boundary s hs hB hpair)
  have hboundary : (∑ e ∈ (DiskCovering.N12.Lower.Geometry.FiniteComplexGlue.siteGraph s).edgeFinset,
      if e ∈ boundaryEdges B I hB then 1 else 0) = B := by
    rw [← Finset.sum_filter]
    have heq : (DiskCovering.N12.Lower.Geometry.FiniteComplexGlue.siteGraph s).edgeFinset.filter
        (fun e => e ∈ boundaryEdges B I hB) = boundaryEdges B I hB := by
      ext e
      simp only [Finset.mem_filter]
      exact ⟨fun h => h.2,fun h => ⟨boundaryEdges_subset s hB hpair h,h⟩⟩
    rw [heq]
    simpa using boundaryEdges_card (I := I) hB
  rw [Finset.sum_add_distrib,triangle_incidence_sum s hs,hboundary] at hcount
  simpa [Nat.mul_comm] using hcount

/-- The exact Euler field consumed by the actual child face-table adapter. -/
theorem face_euler
    (he : (B+I)+Fintype.card F =
      Nat.card (DiskCovering.N12.Lower.Geometry.FiniteComplexGlue.siteGraph s).edgeSet+1) :
    Fintype.card F+B+2 = 2*(B+I) := by
  have hi := edge_incidence s hs hB hpair
  have hec : Nat.card (DiskCovering.N12.Lower.Geometry.FiniteComplexGlue.siteGraph s).edgeSet =
      (DiskCovering.N12.Lower.Geometry.FiniteComplexGlue.siteGraph s).edgeFinset.card := by
    simp [Nat.card_eq_fintype_card,SimpleGraph.edgeFinset_card]
  rw [hec] at he
  omega

end
end DiskCovering.N12.Lower.Classification.ComplexEuler
