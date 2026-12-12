module

public import DiskCovering.N18.Lower.Classification.PhysicalCapsBBB
public import DiskCovering.N18.Lower.Classification.PhysicalCapsFinite
public import DiskCovering.N18.Lower.Classification.PhysicalOwnerTurns

@[expose] public section

/-! Real short owner cycles and their complete cap triangulations. -/

namespace DiskCovering.N18.Lower.Classification.ActualDisk
open Geometry.Basic (length)

open scoped BigOperators Classical
open Geometry.UnitDiskVoronoi DiskCovering.N18.Lower.Classification.InnerDiskChains Geometry.FiniteComplex.FiniteDirectedCycles
noncomputable section

variable {R : ℝ} (P : StrictInput R)

/-- Only a finite list of distinct actual vertices and its genuine edges.
No filled region, cap, or planar topology is part of this input. -/
structure ActualRing where
  length : Nat
  three_le : 3≤length
  vertex : Fin length → Vertex P
  injective : Function.Injective vertex
  adjacent : ∀ i, (graph P).Adj (vertex i) (vertex (finRotate length i))

namespace ActualRing

variable (C : ActualRing P)

def vertices : Finset (Vertex P) := Finset.univ.image C.vertex

def edge (i : Fin C.length) : Edge P :=
  ⟨s(C.vertex i,C.vertex (finRotate C.length i)),
    by simpa only [SimpleGraph.mem_edgeSet] using C.adjacent i⟩

def chain : Edge P → ZMod 2 := ∑ i, edgeUnit (C.edge P i)

private theorem rotate_twice_ne {n : Nat} (hn : 3≤n) (i : Fin n) :
    finRotate n (finRotate n i)≠i := by
  intro h
  have hv := congrArg Fin.val h
  rw [finRotate_val,finRotate_val] at hv
  have heq : ((i.val+1)%n+1)%n=(i.val+2)%n := by
    rw [Nat.mod_add_mod]
  rw [heq] at hv
  by_cases hi : i.val+2<n
  · rw [Nat.mod_eq_of_lt hi] at hv
    omega
  · rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)] at hv
    omega

theorem edge_injective : Function.Injective (C.edge P) := by
  intro i j hij
  have hp := congrArg Subtype.val hij
  rcases Sym2.eq_iff.mp hp with ⟨h0,_⟩ | ⟨h0,h1⟩
  · exact C.injective h0
  · have hi : i=finRotate C.length j := C.injective h0
    have hj : finRotate C.length i=j := C.injective h1
    have htwice : finRotate C.length (finRotate C.length j)=j := by rw [← hi,hj]
    exact False.elim (rotate_twice_ne C.three_le j htwice)

theorem chain_closed :
    (Geometry.FiniteComplex.FiniteCycleFilling.incidence (src P) (dst P)).mulVecLin (C.chain P)=0 := by
  rw [chain,map_sum]
  simp_rw [incidence_edgeUnit (src P) (dst P) (fun e => (edge_adj P e).ne)]
  have hend (i : Fin C.length) :
      vertexUnit (src P (C.edge P i))+vertexUnit (dst P (C.edge P i))=
        vertexUnit (C.vertex i)+vertexUnit (C.vertex (finRotate C.length i)) := by
    have h := edge_endpoints P (C.edge P i)
    rcases Sym2.eq_iff.mp h with ⟨hs,ht⟩ | ⟨hs,ht⟩
    · rw [hs,ht]
    · rw [hs,ht,add_comm]
  simp_rw [hend]
  rw [Finset.sum_add_distrib]
  have hs : (∑ i, vertexUnit (C.vertex (finRotate C.length i))) =
      ∑ i, vertexUnit (C.vertex i) :=
    Equiv.sum_comp (finRotate C.length) (fun i => vertexUnit (C.vertex i))
  rw [hs]
  funext v
  exact f2_add_self _

theorem chain_edge (i : Fin C.length) : C.chain P (C.edge P i)=1 := by
  rw [chain,Finset.sum_apply,Finset.sum_eq_single i]
  · simp [edgeUnit]
  · intro j _ hji
    have hn : C.edge P i≠C.edge P j := by
      intro h
      exact hji ((C.edge_injective P) h).symm
    simp [edgeUnit,hn]
  · intro h
    exact False.elim (h (Finset.mem_univ _))

theorem chain_support (e : Edge P) (he : C.chain P e≠0) : ∃ i, e=C.edge P i := by
  by_contra! hn
  apply he
  simp [chain,Finset.sum_apply,edgeUnit,hn]

theorem chain_supportedOn : SupportedOn P (C.chain P) (C.vertices P) := by
  intro e he v hv
  obtain ⟨i,rfl⟩ := C.chain_support P e he
  rcases Sym2.mem_iff.mp hv with rfl | rfl
  · exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
  · exact Finset.mem_image.mpr ⟨finRotate C.length i,Finset.mem_univ _,rfl⟩

theorem lifted_chain_pair (a b : Fin C.length) :
    liftChain P (C.chain P) s(C.vertex a,C.vertex b)=
      if (∃ i : Fin C.length, s(a,b)=s(i,finRotate C.length i)) then 1 else 0 := by
  by_cases hcyc : ∃ i : Fin C.length, s(a,b)=s(i,finRotate C.length i)
  · rw [ite_eq_left hcyc]
    obtain ⟨i,hi⟩ := hcyc
    have hp : s(C.vertex a,C.vertex b)=s(C.vertex i,C.vertex (finRotate C.length i)) :=
      congrArg (Sym2.map C.vertex) hi
    rw [hp]
    have hedge := (C.edge P i).property
    change (if he : (C.edge P i).val∈(graph P).edgeSet then
      C.chain P ⟨(C.edge P i).val,he⟩ else 0)=1
    rw [dite_eq_left hedge]
    exact C.chain_edge P i
  · rw [ite_eq_right hcyc]
    by_cases hedge : s(C.vertex a,C.vertex b)∈(graph P).edgeSet
    · rw [liftChain,dite_eq_left hedge]
      by_contra hn
      obtain ⟨i,hi⟩ := C.chain_support P ⟨s(C.vertex a,C.vertex b),hedge⟩ hn
      have hp := congrArg Subtype.val hi
      apply hcyc
      refine ⟨i,?_⟩
      rcases Sym2.eq_iff.mp hp with ⟨h0,h1⟩ | ⟨h0,h1⟩
      · rw [C.injective h0,C.injective h1]
      · rw [C.injective h0,C.injective h1]
        exact Sym2.eq_swap
    · simp [liftChain,hedge]

def selectedFaces (coeff : Face P → ZMod 2) : Finset (Face P) :=
  Finset.univ.filter (fun f => coeff f≠0)

def codeFace (f : Face P) : Finset (Fin C.length) :=
  Finset.univ.filter (fun i => C.vertex i∈f.val)

def codedFaces (coeff : Face P → ZMod 2) : Finset (Finset (Fin C.length)) :=
  (selectedFaces P coeff).image (C.codeFace P)

@[simp] theorem mem_codeFace (f : Face P) (i : Fin C.length) :
    i∈C.codeFace P f ↔ C.vertex i∈f.val := by simp [codeFace]

theorem codeFace_image (f : Face P) (hf : f.val ⊆ C.vertices P) :
    (C.codeFace P f).image C.vertex=f.val := by
  ext v
  constructor
  · intro h
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
    exact (C.mem_codeFace P f i).1 hi
  · intro hv
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp (hf hv)
    exact Finset.mem_image.mpr ⟨i,(C.mem_codeFace P f i).2 hv,rfl⟩

theorem codeFace_card (f : Face P) (hf : f.val ⊆ C.vertices P) :
    (C.codeFace P f).card=3 := by
  have himage := Finset.card_image_of_injective (C.codeFace P f) C.injective
  rw [C.codeFace_image P f hf] at himage
  have hface : f.val.card=3 := by
    rw [← vertices_eq P f]
    exact (triangle P f).card_vertices (graph P) (triangle_valid P f)
  omega

theorem codeFace_injective_on (coeff : Face P → ZMod 2)
    (hvertices : ∀ f, coeff f≠0 → f.val ⊆ C.vertices P) :
    Set.InjOn (C.codeFace P) (selectedFaces P coeff) := by
  intro f hf g hg hfg
  apply Subtype.ext
  have h := congrArg (fun s : Finset (Fin C.length) => s.image C.vertex) hfg
  rw [C.codeFace_image P f (hvertices f (Finset.mem_filter.mp hf).2),
    C.codeFace_image P g (hvertices g (Finset.mem_filter.mp hg).2)] at h
  exact h

theorem coded_pair_count (coeff : Face P → ZMod 2)
    (hvertices : ∀ f, coeff f≠0 → f.val ⊆ C.vertices P)
    (a b : Fin C.length) (hab : a≠b) :
    ((C.codedFaces P coeff).filter (fun f => a∈f ∧ b∈f)).card=
      ((selectedFaces P coeff).filter
        (fun f => incident P f s(C.vertex a,C.vertex b))).card := by
  have hfilter : (C.codedFaces P coeff).filter (fun f => a∈f ∧ b∈f)=
      ((selectedFaces P coeff).filter
        (fun f => incident P f s(C.vertex a,C.vertex b))).image (C.codeFace P) := by
    ext q
    constructor
    · intro hq
      obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hq).1
      have hp := (Finset.mem_filter.mp hq).2
      refine Finset.mem_image.mpr ⟨f,Finset.mem_filter.mpr ⟨hf,?_⟩,rfl⟩
      exact (pair_incident_iff P f _ _).2
        ⟨C.injective.ne hab,(C.mem_codeFace P f a).1 hp.1,(C.mem_codeFace P f b).1 hp.2⟩
    · intro hq
      obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp hq
      have hp := (pair_incident_iff P f _ _).1 (Finset.mem_filter.mp hf).2
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_image.mpr ⟨f,(Finset.mem_filter.mp hf).1,rfl⟩,?_,?_⟩
      · exact (C.mem_codeFace P f a).2 hp.2.1
      · exact (C.mem_codeFace P f b).2 hp.2.2
  rw [hfilter]
  exact Finset.card_image_of_injOn
    (fun f hf g hg h => C.codeFace_injective_on P coeff hvertices
      (Finset.mem_filter.mp hf).1 (Finset.mem_filter.mp hg).1 h)

theorem rawBoundary_selected_count (coeff : Face P → ZMod 2) (e : Sym2 (Vertex P)) :
    rawBoundary P coeff e=
      (((selectedFaces P coeff).filter (fun f => incident P f e)).card : ZMod 2) := by
  have hcoeff (f : Face P) : coeff f=if coeff f≠0 then 1 else 0 := by
    generalize coeff f=x
    fin_cases x <;> split_ifs with hx
    · exact (hx rfl).elim
    · rfl
    · rfl
    · exact False.elim (hx one_ne_zero)
  unfold rawBoundary DiskCovering.N18.Lower.Classification.InnerDiskChains.boundary
  calc
    _ = ∑ f ∈ (selectedFaces P coeff).filter (fun f => incident P f e), (1 : ZMod 2) := by
      rw [selectedFaces,Finset.filter_filter,Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro f _
      rw [hcoeff f]
      by_cases hi : incident P f e <;> by_cases hc : coeff f≠0 <;> simp [hi,hc]
    _ = _ := by simp

/-- Every selected actual triangle is retained in the local cap table;
the two possible quadrilateral triangulations remain distinct. -/
theorem small_filling_dissection (coeff : Face P → ZMod 2)
    (hfill : (∑ f, coeff f • faceBoundary P f)=C.chain P)
    (hvertices : ∀ f, coeff f≠0 → f.val ⊆ C.vertices P)
    (hsmall : C.length≤4) :
    DiskCovering.N18.Lower.Classification.Census.PolygonDissection (List.range C.length)
      (DiskCovering.N18.Lower.Classification.Census.finFaceTable (C.codedFaces P coeff)) := by
  apply DiskCovering.N18.Lower.Classification.Census.finite_cap_dissection (by have := C.three_le; omega)
  · intro q hq
    obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp hq
    exact C.codeFace_card P f (hvertices f (Finset.mem_filter.mp hf).2)
  · intro a b hab
    rw [C.coded_pair_count P coeff hvertices a b hab]
    let count := ((selectedFaces P coeff).filter
      (fun f => incident P f s(C.vertex a,C.vertex b))).card
    have hle : count≤2 := by
      calc
        count ≤ (incidentFaces (incident P) s(C.vertex a,C.vertex b)).card := by
          apply Finset.card_le_card
          intro f hf
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hf).2⟩
        _ ≤ 2 := incident_card_le_two P _
    refine ⟨hle,?_⟩
    change count % 2 = _
    have heq := congrFun (rawBoundary_eq_lift P coeff (C.chain P) hfill)
      s(C.vertex a,C.vertex b)
    rw [rawBoundary_selected_count P coeff,C.lifted_chain_pair P] at heq
    change (count : ZMod 2)=_ at heq
    have hcases : count=0 ∨ count=1 ∨ count=2 := by omega
    have htwo : ((2 : ℕ) : ZMod 2)=0 := ZMod.natCast_self 2
    by_cases hc : ∃ i : Fin C.length, s(a,b)=s(i,finRotate C.length i)
    · rw [ite_eq_left hc] at heq ⊢
      rcases hcases with h | h | h
      · rw [h] at heq
        exact (zero_ne_one heq).elim
      · rw [h]
      · rw [h] at heq
        exact (zero_ne_one (htwo.symm.trans heq)).elim
    · rw [ite_eq_right hc] at heq ⊢
      rcases hcases with h | h | h
      · rw [h]
      · rw [h] at heq
        exact (one_ne_zero heq).elim
      · rw [h]

theorem BBB_filling_supported_vertices (coeff : Face P → ZMod 2)
    (hfill : (∑ f, coeff f • faceBoundary P f)=C.chain P)
    (hBBB : ∀ f, coeff f≠0 → BBB P f) :
    ∀ f, coeff f≠0 → f.val ⊆ C.vertices P := by
  intro f hf v hv
  by_contra hn
  have hinner := selected_nonboundary_vertex_inner P coeff (C.chain P) hfill
    (C.vertices P) (C.chain_supportedOn P) v hn
    ((mem_fillingVertices _ _ _).2 ⟨f,hf,hv⟩)
  exact hinner (hBBB f hf hv)

end ActualRing

end
end DiskCovering.N18.Lower.Classification.ActualDisk
