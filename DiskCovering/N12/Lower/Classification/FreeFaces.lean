module

public import DiskCovering.N12.Lower.Classification.InteriorRoot
public import DiskCovering.N12.Lower.Classification.RootFace
public import DiskCovering.N12.Lower.Geometry.FiniteFaceElimination

@[expose] public section

/-! Free edges and the edge form of Euler's identity, derived from the
literal `LegalDisk` incidence records. These results apply to every selected
subfamily of the original face IDs; deleting a face does not postulate a new
free-edge hypothesis. -/

namespace DiskCovering.N12.Lower.Classification.LegalDisk
open DiskCovering.Geometry.Basic (length)
open DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler
open DiskCovering.N12.Lower.Energy.Metric
open scoped BigOperators
noncomputable section
attribute [local instance] Classical.propDecidable
variable {B I : ℕ} {fs : List Face} (D : LegalDisk B I fs)
include D

/-- A triangle contains exactly its three unordered pairs of distinct
vertices. The claim concerns the original face, not only its skeleton. -/
theorem triangle_edge_iff (f : Fin fs.length) (u v : Fin (B+I)) (hne : u ≠ v) :
    s(u,v) ∈ (D.triangle f).edges ↔
      containsVertex fs f u.val ∧ containsVertex fs f v.val := by
  constructor
  · intro he
    exact ⟨(D.triangle_mem f u).1 ((D.triangle f).edge_endpoint_mem he (by simp)),
      (D.triangle_mem f v).1 ((D.triangle f).edge_endpoint_mem he (by simp))⟩
  · rintro ⟨hu,hv⟩
    have hu' := (D.triangle_mem f u).2 hu
    have hv' := (D.triangle_mem f v).2 hv
    simp only [DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices,Finset.mem_insert,Finset.mem_singleton] at hu' hv'
    rcases hu' with rfl | rfl | rfl <;> rcases hv' with rfl | rfl | rfl <;>
      simp_all [DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler.Triangle.edges,Sym2.eq_swap]

theorem triangle_edge_count (u v : Fin (B+I)) (hne : u ≠ v) :
    (Finset.univ.filter (fun f : Fin fs.length => s(u,v) ∈ (D.triangle f).edges)).card =
      pairFaceCount fs u.val v.val := by
  simp only [D.triangle_edge_iff _ u v hne,pairFaceCount]

theorem pair_count_le_two (u v : Fin (B+I)) (hne : u ≠ v) :
    pairFaceCount fs u.val v.val ≤ 2 := by
  rw [D.pair_incidence u v hne]
  split_ifs <;> omega

/-- Connected dual adjacency and incidence at most two force every
nonempty selected face family to have an edge used by exactly one selected
face. The boundary edge `(0,B-1)` rules out a closed selected component. -/
theorem faces_have_free_edge (s : Finset (Fin fs.length)) (hs : s.Nonempty) :
    ∃ e : Sym2 (Fin (B+I)),
      (s.filter (fun f => e ∈ (D.triangle f).edges)).card = 1 := by
  classical
  by_contra hnone
  push Not at hnone
  have hclosed : ∀ f g : Fin fs.length,
      f ∈ s → (faceGraph fs).Adj f g → g ∈ s := by
    intro f g hf hfg
    by_contra hg
    obtain ⟨hneq,u,v,huv,huf,hug,hvf,hvg⟩ := D.face_adj_iff.mp hfg
    let a : Fin (B+I) := ⟨u,D.contains_lt f u huf⟩
    let b : Fin (B+I) := ⟨v,D.contains_lt f v hvf⟩
    have hab : a ≠ b := fun he => huv (congrArg Fin.val he)
    let p : Finset (Fin fs.length) := Finset.univ.filter
      (fun j => s(a,b) ∈ (D.triangle j).edges)
    have hfP : f ∈ p := by
      simp only [p,Finset.mem_filter,Finset.mem_univ,true_and]
      exact (D.triangle_edge_iff f a b hab).2 ⟨huf,hvf⟩
    have hgP : g ∈ p := by
      simp only [p,Finset.mem_filter,Finset.mem_univ,true_and]
      exact (D.triangle_edge_iff g a b hab).2 ⟨hug,hvg⟩
    have hp : p = {f,g} := by
      apply (Finset.eq_of_subset_of_card_le ?_ ?_).symm
      · intro j hj
        simp only [Finset.mem_insert,Finset.mem_singleton] at hj
        rcases hj with rfl | rfl <;> assumption
      · have hcard : p.card ≤ 2 := by
          dsimp only [p]
          rw [D.triangle_edge_count a b hab]
          exact D.pair_count_le_two a b hab
        simpa [hneq] using hcard
    have hfilter : s.filter (fun j => s(a,b) ∈ (D.triangle j).edges) = {f} := by
      ext j
      constructor
      · intro hj
        have hjp : j ∈ p := Finset.mem_filter.mpr
          ⟨Finset.mem_univ _,(Finset.mem_filter.mp hj).2⟩
        rw [hp] at hjp
        simp only [Finset.mem_insert,Finset.mem_singleton] at hjp
        rcases hjp with rfl | rfl
        · simp
        · exact False.elim (hg (Finset.mem_filter.mp hj).1)
      · intro hj
        have hje : j=f := by simpa using hj
        subst j
        exact Finset.mem_filter.mpr ⟨hf,(Finset.mem_filter.mp hfP).2⟩
    exact hnone s(a,b) (by rw [hfilter]; simp)
  obtain ⟨f,hf⟩ := hs
  have hall : ∀ g : Fin fs.length, g ∈ s := by
    intro g
    have hr := D.faces_connected.preconnected f g
    rw [SimpleGraph.reachable_iff_reflTransGen] at hr
    induction hr with
    | refl => exact hf
    | @tail g k hgk hadj ih => exact hclosed g k ih hadj
  have hsall : s=Finset.univ := Finset.ext (fun f => by simp [hall f])
  have hroot : pairFaceCount fs D.rootLeft.val D.rootRight.val = 1 := by
    rw [D.pair_incidence D.rootLeft D.rootRight D.root_endpoints_ne,
      ite_eq_left D.root_boundary_pair]
  exact hnone s(D.rootLeft,D.rootRight) (by
    rw [hsall,D.triangle_edge_count D.rootLeft D.rootRight D.root_endpoints_ne]
    exact hroot)

theorem triangle_edges_card (f : Fin fs.length) : (D.triangle f).edges.card = 3 := by
  have ht := D.triangle_valid f
  have hab := ht.1.ne
  have hbc := ht.2.1.ne
  have hca := ht.2.2.ne
  simp [DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler.Triangle.edges,hab,hbc,hca,Ne.symm hab,Ne.symm hca]

/-- Every original face and selected free edge is recorded in a genuine
elimination order; this is useful after restrictions and relabellings. -/
theorem exists_free_elimination (s : Finset (Fin fs.length)) :
    Nonempty (DiskCovering.N12.Lower.Geometry.FiniteFaceElimination.Plan
      (fun f e => e ∈ (D.triangle f).edges) s) := by
  classical
  apply DiskCovering.N12.Lower.Geometry.FiniteFaceElimination.exists_plan
  intro t ht hne
  exact D.faces_have_free_edge t hne

/-- Directed cyclic successor, used only to count the actual unordered
boundary edge set. -/
def cyclicNext (i : Fin B) : Fin B :=
  ⟨if i.val+1<B then i.val+1 else 0,by
    have hB := D.boundary_ge_three
    split_ifs <;> omega⟩

theorem cyclicNext_val (i : Fin B) : (D.cyclicNext i).val = (i.val+1)%B := by
  dsimp [cyclicNext]
  split_ifs with hi
  · exact (Nat.mod_eq_of_lt hi).symm
  · have he : i.val+1=B := by omega
    simp [he]

def boundaryEdge (i : Fin B) : Sym2 (Fin (B+I)) :=
  s(⟨i.val,by omega⟩,⟨(D.cyclicNext i).val,by have h := (D.cyclicNext i).isLt; omega⟩)

def boundaryEdges : Finset (Sym2 (Fin (B+I))) := Finset.univ.image D.boundaryEdge

theorem boundaryEdge_injective : Function.Injective D.boundaryEdge := by
  intro i j he
  rcases Sym2.eq_iff.mp he with ⟨he,_⟩ | ⟨he,hf⟩
  · exact Fin.ext (congrArg (Fin.val : Fin (B+I) → ℕ) he)
  · have ha := congrArg Fin.val he
    have hb := congrArg Fin.val hf
    change i.val=(D.cyclicNext j).val at ha
    change (D.cyclicNext i).val=j.val at hb
    have hB := D.boundary_ge_three
    dsimp [cyclicNext] at ha hb
    split_ifs at ha hb <;> omega

theorem boundaryEdges_card : D.boundaryEdges.card = B := by
  rw [boundaryEdges,Finset.card_image_of_injective _ D.boundaryEdge_injective]
  simp

theorem boundaryEdges_mem_iff (u v : Fin (B+I)) :
    s(u,v) ∈ D.boundaryEdges ↔ boundaryPair B u.val v.val := by
  constructor
  · intro he
    obtain ⟨i,_,he⟩ := Finset.mem_image.mp he
    rcases Sym2.eq_iff.mp he with ⟨hu,hv⟩ | ⟨hu,hv⟩
    · have hu' := congrArg Fin.val hu
      have hv' := congrArg Fin.val hv
      change i.val=u.val at hu'
      change (D.cyclicNext i).val=v.val at hv'
      refine ⟨?_,?_,Or.inl ?_⟩
      · omega
      · have h := (D.cyclicNext i).isLt; omega
      · rw [← hu',← hv',D.cyclicNext_val]
    · have hu' := congrArg Fin.val hu
      have hv' := congrArg Fin.val hv
      change i.val=v.val at hu'
      change (D.cyclicNext i).val=u.val at hv'
      refine ⟨?_,?_,Or.inr ?_⟩
      · have h := (D.cyclicNext i).isLt; omega
      · omega
      · rw [← hu',← hv',D.cyclicNext_val]
  · rintro ⟨hu,hv,hstep⟩
    rcases hstep with hstep | hstep
    · refine Finset.mem_image.mpr ⟨⟨u.val,hu⟩,Finset.mem_univ _,?_⟩
      apply Sym2.eq_iff.mpr
      left
      refine ⟨Fin.ext rfl,Fin.ext ?_⟩
      simpa only [D.cyclicNext_val] using hstep
    · refine Finset.mem_image.mpr ⟨⟨v.val,hv⟩,Finset.mem_univ _,?_⟩
      apply Sym2.eq_iff.mpr
      right
      refine ⟨Fin.ext rfl,Fin.ext ?_⟩
      simpa only [D.cyclicNext_val] using hstep

theorem boundaryEdges_subset : D.boundaryEdges ⊆ (siteGraph (B+I) fs).edgeFinset := by
  intro e he
  obtain ⟨u,v⟩ := e
  have hb := (D.boundaryEdges_mem_iff u v).1 he
  have huB := hb.1
  have hne : u ≠ v := by
    intro huv
    subst v
    have hB := D.boundary_ge_three
    have hs : (u.val+1)%B=u.val := hb.2.2.elim id id
    by_cases hh : u.val+1<B
    · rw [Nat.mod_eq_of_lt hh] at hs
      omega
    · have he : u.val+1=B := by omega
      rw [he,Nat.mod_self] at hs
      omega
  have hc := D.pair_incidence u v hne
  rw [ite_eq_left hb] at hc
  have hp : 0<pairFaceCount fs u.val v.val := by omega
  obtain ⟨f,hf⟩ := Finset.card_pos.mp hp
  have hadj : siteAdj (B+I) fs u v := ⟨hne,f,(Finset.mem_filter.mp hf).2⟩
  exact SimpleGraph.mem_edgeFinset.mpr
    ((SimpleGraph.mem_edgeSet (siteGraph (B+I) fs)).mpr hadj)

/-- Counting each triangle's three literal pairs against the boundary
incidence one and internal incidence two gives the edge form of Euler. -/
theorem triangle_incidence_sum :
    (∑ e ∈ (siteGraph (B+I) fs).edgeFinset,
      (Finset.univ.filter (fun f : Fin fs.length => e ∈ (D.triangle f).edges)).card) =
        3*fs.length := by
  classical
  calc
    _ = ∑ e ∈ (siteGraph (B+I) fs).edgeFinset,
        ∑ f : Fin fs.length, if e ∈ (D.triangle f).edges then 1 else 0 := by
          simp only [Finset.card_eq_sum_ones,Finset.sum_filter]
    _ = ∑ f : Fin fs.length,
        ∑ e ∈ (siteGraph (B+I) fs).edgeFinset,
          if e ∈ (D.triangle f).edges then 1 else 0 := by rw [Finset.sum_comm]
    _ = ∑ f : Fin fs.length, (D.triangle f).edges.card := by
      apply Finset.sum_congr rfl
      intro f hf
      have heq : (siteGraph (B+I) fs).edgeFinset.filter
          (fun e => e ∈ (D.triangle f).edges) = (D.triangle f).edges := by
        ext e
        simp only [Finset.mem_filter]
        constructor
        · exact fun h => h.2
        · intro he
          have hg := ((D.triangle f).valid_iff_edges_subset _).1 (D.triangle_valid f) e he
          exact ⟨by simpa only [SimpleGraph.mem_edgeFinset] using hg,he⟩
      rw [← Finset.sum_filter,heq]
      simp
    _ = 3*fs.length := by simp [D.triangle_edges_card,Nat.mul_comm]

theorem edge_incidence_plus_boundary (e : Sym2 (Fin (B+I)))
    (he : e ∈ (siteGraph (B+I) fs).edgeFinset) :
    (Finset.univ.filter (fun f : Fin fs.length => e ∈ (D.triangle f).edges)).card +
      (if e ∈ D.boundaryEdges then 1 else 0) = 2 := by
  obtain ⟨u,v⟩ := e
  have hadj : siteAdj (B+I) fs u v := by
    exact (SimpleGraph.mem_edgeSet (siteGraph (B+I) fs)).mp
      (SimpleGraph.mem_edgeFinset.mp he)
  rw [D.triangle_edge_count u v hadj.1,D.pair_incidence u v hadj.1]
  by_cases hb : boundaryPair B u.val v.val
  · simp [hb,(D.boundaryEdges_mem_iff u v).2 hb]
  · have hn : s(u,v) ∉ D.boundaryEdges := fun h => hb ((D.boundaryEdges_mem_iff u v).1 h)
    simp [hb,hn,hadj]

theorem site_edge_incidence :
    3*fs.length+B = 2*(siteGraph (B+I) fs).edgeFinset.card := by
  classical
  have hcount :
      (∑ e ∈ (siteGraph (B+I) fs).edgeFinset,
        ((Finset.univ.filter (fun f : Fin fs.length => e ∈ (D.triangle f).edges)).card +
          (if e ∈ D.boundaryEdges then 1 else 0))) =
      ∑ _e ∈ (siteGraph (B+I) fs).edgeFinset, 2 :=
    Finset.sum_congr rfl (D.edge_incidence_plus_boundary)
  have hboundary : (∑ e ∈ (siteGraph (B+I) fs).edgeFinset,
      if e ∈ D.boundaryEdges then 1 else 0) = B := by
    rw [← Finset.sum_filter]
    have heq : (siteGraph (B+I) fs).edgeFinset.filter
        (fun e => e ∈ D.boundaryEdges) = D.boundaryEdges := by
      ext e
      simp only [Finset.mem_filter]
      exact ⟨fun h => h.2,fun h => ⟨D.boundaryEdges_subset h,h⟩⟩
    rw [heq]
    simpa using D.boundaryEdges_card
  rw [Finset.sum_add_distrib,D.triangle_incidence_sum,hboundary] at hcount
  simpa [Nat.mul_comm] using hcount

theorem site_euler : (B+I)+fs.length = Nat.card (siteGraph (B+I) fs).edgeSet+1 := by
  have hi := D.site_edge_incidence
  have hf := D.euler_faces
  have he : Nat.card (siteGraph (B+I) fs).edgeSet =
      (siteGraph (B+I) fs).edgeFinset.card := by
    simp [Nat.card_eq_fintype_card,SimpleGraph.edgeFinset_card]
  rw [he]
  omega

/-- The incidence graph used by the common Euler lemmas is the actual
face adjacency graph, with no loss or identification of face IDs. -/
theorem faceGraph_eq_edgeGraph : faceGraph fs =
    DiskCovering.Geometry.FiniteComplex.FiniteLinkGraph.faceGraph (fun f e => e ∈ (D.triangle f).edges) := by
  ext f g
  constructor
  · intro hfg
    obtain ⟨hne,u,v,huv,huf,hug,hvf,hvg⟩ := D.face_adj_iff.mp hfg
    let a : Fin (B+I) := ⟨u,D.contains_lt f u huf⟩
    let b : Fin (B+I) := ⟨v,D.contains_lt f v hvf⟩
    have hab : a ≠ b := fun h => huv (congrArg Fin.val h)
    exact ⟨hne,s(a,b),(D.triangle_edge_iff f a b hab).2 ⟨huf,hvf⟩,
      (D.triangle_edge_iff g a b hab).2 ⟨hug,hvg⟩⟩
  · rintro ⟨hne,e,hef,heg⟩
    obtain ⟨u,v⟩ := e
    have hg := ((D.triangle f).valid_iff_edges_subset _).1 (D.triangle_valid f) _ hef
    have huv : u ≠ v := (show (siteGraph (B+I) fs).Adj u v from hg).ne
    obtain ⟨huf,hvf⟩ := (D.triangle_edge_iff f u v huv).1 hef
    obtain ⟨hug,hvg⟩ := (D.triangle_edge_iff g u v huv).1 heg
    exact D.face_adj_of_pair hne (fun h => huv (Fin.ext h)) huf hug hvf hvg

theorem site_connected : (siteGraph (B+I) fs).Connected := by
  apply connected_skeleton_of_faces D.triangle (siteGraph (B+I) fs) D.triangle_valid
  · intro v
    obtain ⟨f,hf⟩ := D.all_vertices v
    exact ⟨f,(D.triangle_mem f v).2 hf⟩
  · rw [← D.faceGraph_eq_edgeGraph]
    exact D.faces_connected

end
end DiskCovering.N12.Lower.Classification.LegalDisk
