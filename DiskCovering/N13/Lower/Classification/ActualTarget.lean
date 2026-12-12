module

public import DiskCovering.N13.Lower.Classification.ActualChart
public import DiskCovering.N13.Lower.Residual.Search.FacetSearch
public import DiskCovering.N13.Lower.Combinatorics.ImageIndex
meta import DiskCovering.N13.Lower.Residual.Search.FacetSearch
meta import DiskCovering.N13.Lower.Energy.Physical
meta import DiskCovering.N13.Lower.Combinatorics.Checker
meta import DiskCovering.N13.Lower.Energy.Partition
meta import DiskCovering.N13.Lower.Classification.ActualChart
meta import DiskCovering.N13.Lower.Combinatorics.ImageIndex

@[expose] public section

namespace DiskCovering.N13.Lower.Classification.ActualTarget
open Geometry.Basic (length)

open DiskCovering.N13.Lower.Classification.ActualChart DiskCovering.N13.Lower.Energy.Metric Residual.Search.FacetSearch
open scoped Classical

def decode (n : Nat) : Triple := DiskCovering.N13.Lower.Combinatorics.Orbit.triples.getD n (13,13,13)

def encode (f : Triple) : Nat :=
  ((List.range 286).find? (fun i => decode i == f)).getD 286

def facets (fs : List Triple) : Facets := (fs.map encode).toFinset

def ids (s : Facets) : List Nat := (List.range 286).filter (fun n => decide (n ∈ s))

private theorem dictionary : ∀ a b c : Fin 13, a < b → b < c →
    let f := (a.val,b.val,c.val)
    encode f < 286 ∧ decode (encode f) = f := by native_decide

theorem edge_unique : ∀ a b x y : Fin 13,
    edgeCode a.val b.val = edgeCode x.val y.val ↔
      (a = x ∧ b = y) ∨ (a = y ∧ b = x) := by native_decide

theorem edge_dictionary : ∀ n : Fin 286, ∀ a b : Fin 13, a ≠ b →
    (edgeCode a.val b.val ∈ facetEdges n.val ↔
      a.val ∈ vertices (decode n.val) ∧ b.val ∈ vertices (decode n.val)) := by native_decide

theorem edge_has_ends : ∀ n : Fin 286, ∀ k : Fin 3,
    ∃ a b : Fin 13, a ≠ b ∧ edgeCode a.val b.val = (facetEdges n.val).getD k.val 169 := by native_decide

private theorem ends {n t : Nat} (hn : n < 286) (ht : t ∈ facetEdges n) :
    ∃ a b : Fin 13, a ≠ b ∧ edgeCode a.val b.val = t := by
  obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp ht
  have hlen : (facetEdges n).length = 3 := by simp [facetEdges]
  let k : Fin 3 := ⟨i, by omega⟩
  obtain ⟨a,b,hab,h⟩ := edge_has_ends ⟨n,hn⟩ k
  have hget : (facetEdges n).getD i 169 = t := (List.getD_eq_getElem (facetEdges n) 169 hi).trans he
  exact ⟨a,b,hab,h.trans hget⟩

def Good (f : Triple) : Prop := encode f < 286 ∧ decode (encode f) = f

private theorem good {b : Nat} {fs : List Triple} (S : StandardComplex b fs)
    {f : Triple} (hf : f ∈ fs) : Good f := by
  obtain ⟨h₁,h₂⟩ := S.sorted f hf
  have h₃ : f.2.2 < 13 := S.bounded f hf _ (by simp [vertices])
  exact dictionary ⟨f.1,by omega⟩ ⟨f.2.1,by omega⟩ ⟨f.2.2,h₃⟩ h₁ h₂

private theorem mem_facets {fs : List Triple} {n : Nat} :
    n ∈ facets fs ↔ ∃ f ∈ fs, encode f = n := by simp only [facets,List.mem_toFinset,List.mem_map]

private theorem mem_orig {fs : List Triple} (h : ∀ f ∈ fs, Good f) {n : Nat} (hn : n ∈ facets fs) :
    n < 286 ∧ decode n ∈ fs := by
  obtain ⟨f,hf,rfl⟩ := mem_facets.mp hn
  exact ⟨(h f hf).1, (h f hf).2.symm ▸ hf⟩

private theorem new_id {f : Triple} {fs : List Triple} (hf : Good f) (hn : f ∉ fs)
    (hg : ∀ x ∈ fs, Good x) : encode f ∉ facets fs := by
  intro h
  obtain ⟨g,hm,he⟩ := mem_facets.mp h
  have hgf : g = f := (hg g hm).2.symm.trans ((congrArg decode he).trans hf.2)
  exact hn (hgf ▸ hm)

private theorem facets_card (fs : List Triple) (hd : fs.Nodup) (h : ∀ f ∈ fs, Good f) :
    (facets fs).card = fs.length := by
  induction fs with
  | nil => simp [facets]
  | cons f fs ih =>
    obtain ⟨hn,ht⟩ := List.nodup_cons.mp hd
    have htail (x : Triple) (hx : x ∈ fs) := h x (List.mem_cons_of_mem _ hx)
    have hf := new_id (h f List.mem_cons_self) hn htail
    simp only [facets,List.map_cons,List.toFinset_cons,List.length_cons]
    change (insert (encode f) (facets fs)).card = fs.length+1
    rw [Finset.card_insert_of_notMem hf,ih ht htail]

private theorem multiplicity_eq (fs : List Triple) (hd : fs.Nodup) (h : ∀ f ∈ fs, Good f)
    (x y : Fin 13) (hne : x ≠ y) : Residual.Search.FacetSearch.multiplicity (facets fs) (edgeCode x.val y.val) =
      cofaceCount fs x.val y.val := by
  induction fs with
  | nil => simp [facets,Residual.Search.FacetSearch.multiplicity,meeting,cofaceCount]
  | cons f fs ih =>
    obtain ⟨hn,ht⟩ := List.nodup_cons.mp hd
    have htail (z : Triple) (hz : z ∈ fs) := h z (List.mem_cons_of_mem _ hz)
    have hf := h f List.mem_cons_self
    have fresh := new_id hf hn htail
    have hmember : edgeCode x.val y.val ∈ facetEdges (encode f) ↔
        x.val ∈ vertices f ∧ y.val ∈ vertices f := by
      simpa only [hf.2] using edge_dictionary ⟨encode f,hf.1⟩ x y hne
    have noRepeat : encode f ∉ (facets fs).filter
        (fun i => edgeCode x.val y.val ∈ facetEdges i) :=
      fun he => fresh (Finset.mem_filter.mp he).1
    have tailEq := ih ht htail
    unfold Residual.Search.FacetSearch.multiplicity meeting at tailEq
    simp only [Residual.Search.FacetSearch.multiplicity,meeting,facets,List.map_cons,List.toFinset_cons,
      cofaceCount,List.sum_cons]
    change ((insert (encode f) (facets fs)).filter
      (fun i => edgeCode x.val y.val ∈ facetEdges i)).card =
      (if x.val ∈ vertices f ∧ y.val ∈ vertices f then 1 else 0) + cofaceCount fs x.val y.val
    by_cases hm : x.val ∈ vertices f ∧ y.val ∈ vertices f
    · rw [Finset.filter_insert,ite_eq_left (hmember.mpr hm),ite_eq_left hm]
      rw [Finset.card_insert_of_notMem noRepeat,tailEq,Nat.add_comm]
    · rw [Finset.filter_insert,ite_eq_right (fun he => hm (hmember.mp he)),ite_eq_right hm,zero_add]
      exact tailEq

private theorem boundary_iff (b : Nat) (hb : b ≤ 13) (x y : Fin 13) :
    boundaryEdge b (edgeCode x.val y.val) = true ↔ rim b x y := by
  simp only [boundaryEdge,List.any_eq_true,List.mem_range,beq_iff_eq]
  constructor
  · rintro ⟨k,hk,he⟩
    have hb' : 0 < b := by omega
    let i : Fin 13 := ⟨k,by omega⟩
    let j : Fin 13 := ⟨(k+1)%b,lt_of_lt_of_le (Nat.mod_lt _ hb') hb⟩
    have same := (edge_unique i j x y).mp he
    rcases same with ⟨hx,hy⟩ | ⟨hx,hy⟩
    · exact ⟨⟨k,hk⟩,Or.inl ⟨congrArg Fin.val hx,congrArg Fin.val hy⟩⟩
    · exact ⟨⟨k,hk⟩,Or.inr ⟨congrArg Fin.val hx,congrArg Fin.val hy⟩⟩
  · rintro ⟨k,hk⟩
    refine ⟨k.val,k.isLt,?_⟩
    rcases hk with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · rw [h₂,h₁]
    · rw [h₂,h₁]
      simp [edgeCode,min_comm,max_comm]

theorem full_target {b : Nat} {fs : List Triple} (hlo : 2 ≤ b) (hhi : b ≤ 13)
    (S : StandardComplex b fs) : Target b (fun _ => true) (facets fs) := by
  have hg : ∀ f ∈ fs, Good f := fun _ hf => good S hf
  refine ⟨fun _ hn => (mem_orig hg hn).1,fun _ _ => rfl,?_⟩
  intro t hop
  by_cases hr : boundaryEdge b t = true
  · obtain ⟨i,hi,he⟩ : ∃ i < b, edgeCode i ((i+1)%b) = t := by
      simpa only [boundaryEdge,List.any_eq_true,List.mem_range,beq_iff_eq] using hr
    let x : Fin 13 := ⟨i,by omega⟩
    let y : Fin 13 := ⟨(i+1)%b,lt_of_lt_of_le (Nat.mod_lt _ (by omega)) hhi⟩
    have hne : x ≠ y := by
      intro e
      have h : i = (i+1)%b := congrArg Fin.val e
      by_cases hn : i+1 < b
      · rw [Nat.mod_eq_of_lt hn] at h
        omega
      · have eq : i+1 = b := by omega
        rw [eq,Nat.mod_self] at h
        omega
    unfold capacity
    have he' : edgeCode x.val y.val = t := he
    rw [ite_eq_left hr,← he',multiplicity_eq fs S.nodup hg x y hne]
    exact S.rimCount ⟨i,hi⟩
  · obtain ⟨n,hn⟩ := Finset.card_pos.mp (hop.resolve_left hr)
    obtain ⟨hm,hed⟩ := Finset.mem_filter.mp hn
    have horig := mem_orig hg hm
    obtain ⟨x,y,hxy,he⟩ := ends horig.1 hed
    have hverts := (edge_dictionary ⟨n,horig.1⟩ x y hxy).mp (he.symm ▸ hed)
    have ha : adjacent fs x y := ⟨hxy,decode n,horig.2,hverts⟩
    have hnr : ¬ rim b x y := fun h => hr (he ▸ (boundary_iff b hhi x y).mpr h)
    change Residual.Search.FacetSearch.multiplicity _ t = if boundaryEdge b t then 1 else 2
    rw [ite_eq_right hr,← he,multiplicity_eq fs S.nodup hg x y hxy,S.regular x y ha,
      ite_eq_right hnr]

theorem same_faces {b : Nat} {fs : List Triple} (S : StandardComplex b fs) (f : Triple) :
    f ∈ DiskCovering.N13.Lower.Combinatorics.ImageIndex.faces (ids (facets fs)) ↔ f ∈ fs := by
  change f ∈ ((List.range 286).filter (fun i => decide (i ∈ facets fs))).map decode ↔ f ∈ fs
  simp only [List.mem_map,List.mem_filter,List.mem_range,decide_eq_true_eq]
  constructor
  · rintro ⟨n,⟨_,hn⟩,rfl⟩
    exact (mem_orig (fun _ h => good S h) hn).2
  · intro hf
    have h := good S hf
    exact ⟨encode f,⟨h.1,mem_facets.mpr ⟨f,hf,rfl⟩⟩,h.2⟩

def canonicalPhysical {b : Nat} {fs : List Triple} (S : StandardComplex b fs) (P : Physical b fs) :
    Physical b (DiskCovering.N13.Lower.Combinatorics.ImageIndex.faces (ids (facets fs))) where
  rho := P.rho
  small := P.small
  turn := P.turn
  zero := P.zero
  close := P.close
  monotone := P.monotone
  gapCap := P.gapCap
  center := P.center
  witness := P.witness
  boundaryRod := P.boundaryRod
  witnessRod := fun f h => P.witnessRod f ((same_faces S f).mp h)

theorem actual_target {r : ℝ} {c : Fin 13 → Point} (hc : covers 13 c r) (hr : r < radius) :
    ∃ (b : Nat) (s : Facets) (P : Physical b (DiskCovering.N13.Lower.Combinatorics.ImageIndex.faces (ids s))),
      (b = 9 ∨ b = 10 ∨ b = 11 ∨ b = 12) ∧ s.card = 24-b ∧
      Target b (fun _ => true) s ∧
      (∀ v : Fin 13, ∃ n ∈ s, v.val ∈ vertices (decode n)) ∧
      r < P.rho ∧ P.rho < radius := by
  obtain ⟨b,fs,P,hl,hu,hb,S⟩ := actual_standard_chart hc hr
  refine ⟨b,facets fs,canonicalPhysical S P,hb,?_,full_target (by omega) (by omega) S,?_,hl,hu⟩
  · rw [facets_card fs S.nodup (fun _ h => good S h),S.faceCount]
  · intro v
    obtain ⟨f,hf,hv⟩ := S.uses v
    exact ⟨encode f,mem_facets.mpr ⟨f,hf,rfl⟩,(good S hf).2.symm ▸ hv⟩

/-- These list-based predicates refer to the very same ascending dictionary
IDs passed to the recursive search. -/
structure Topology (s : Facets) : Prop where
  uses : ∀ v : Fin 13, ∃ f ∈ DiskCovering.N13.Lower.Combinatorics.ImageIndex.faces (ids s), v.val ∈ vertices f
  links : ∀ v x y, adjacent (DiskCovering.N13.Lower.Combinatorics.ImageIndex.faces (ids s)) v x →
    adjacent (DiskCovering.N13.Lower.Combinatorics.ImageIndex.faces (ids s)) v y →
    Relation.ReflTransGen (linkEdge (DiskCovering.N13.Lower.Combinatorics.ImageIndex.faces (ids s)) v) x y
  connected : ∀ x y, Relation.ReflTransGen (adjacent (DiskCovering.N13.Lower.Combinatorics.ImageIndex.faces (ids s))) x y

theorem topology {b : Nat} {fs : List Triple} (S : StandardComplex b fs) : Topology (facets fs) := by
  have adj (x y : Fin 13) : adjacent (DiskCovering.N13.Lower.Combinatorics.ImageIndex.faces (ids (facets fs))) x y ↔ adjacent fs x y := by
    simp only [adjacent,same_faces S]
  have edge (v x y : Fin 13) : linkEdge (DiskCovering.N13.Lower.Combinatorics.ImageIndex.faces (ids (facets fs))) v x y ↔
      linkEdge fs v x y := by simp only [linkEdge,same_faces S]
  refine ⟨?_,?_,?_⟩
  · intro v
    obtain ⟨f,hf,hv⟩ := S.uses v
    exact ⟨f,(same_faces S f).mpr hf,hv⟩
  · intro v x y hx hy
    have path := S.links v x y ((adj v x).mp hx) ((adj v y).mp hy)
    clear hx hy
    induction path with
    | refl => exact .refl
    | tail _ h ih => exact ih.tail ((edge v _ _).mpr h)
  · intro x y
    have path := S.connected x y
    induction path with
    | refl => exact .refl
    | tail _ h ih => exact ih.tail ((adj _ _).mpr h)

theorem actual_target_topology {r : ℝ} {c : Fin 13 → Point} (hc : covers 13 c r) (hr : r < radius) :
    ∃ (b : Nat) (s : Facets) (P : Physical b (DiskCovering.N13.Lower.Combinatorics.ImageIndex.faces (ids s))),
      (b = 9 ∨ b = 10 ∨ b = 11 ∨ b = 12) ∧ s.card = 24-b ∧
      Target b (fun _ => true) s ∧ Topology s ∧ r < P.rho ∧ P.rho < radius := by
  obtain ⟨b,fs,P,hl,hu,hb,S⟩ := actual_standard_chart hc hr
  exact ⟨b,facets fs,canonicalPhysical S P,hb,
    (facets_card fs S.nodup (fun _ h => good S h)).trans S.faceCount,
    full_target (by omega) (by omega) S,topology S,hl,hu⟩

end DiskCovering.N13.Lower.Classification.ActualTarget
