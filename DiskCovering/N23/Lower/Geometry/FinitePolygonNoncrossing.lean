module

public import DiskCovering.Geometry.FiniteComplex.FinitePolygonArc

@[expose] public section

/-!
A chord and one boundary interval have a genuine face filling.  At every
other vertex, the filling coefficient is constant throughout the entire
incident star.  Its value is determined by that vertex's boundary edge.
An edge with alternating endpoints would belong simultaneously to stars
of coefficient one and zero.  Thus noncrossing is a conclusion of the
finite complex data, rather than an extra planar-embedding premise.
-/

namespace DiskCovering.N23.Lower.Geometry.FinitePolygonComplex.Data
open DiskCovering.Geometry.FiniteComplex.FinitePolygonComplex.Data (Edge boundaryEdge boundaryEdge_mem_rim boundary_step edgeOfAdj exists_filling faceBoundary graph incident_count intervalCycle intervalCycle_boundary_value intervalCycle_closed intervalCycle_nonrim_at_vertex link_connected pair_mem_rim rim touch valid)
open DiskCovering.Geometry.FiniteComplex.FinitePolygonComplex (Data mem_ring)

open DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
open scoped Classical BigOperators
noncomputable section

variable {n : ℕ} {F : Type*} [Fintype F] [DecidableEq F] (C : Data n F)

theorem coefficient_sum (coeff : F→ZMod 2) (cycle : C.Edge→ZMod 2)
    (hfill : (∑ f,coeff f • C.faceBoundary f)=cycle) (e : C.Edge) :
    (∑ f ∈ Finset.univ.filter (fun f => C.touch f e),coeff f)=cycle e := by
  have hh := congrFun hfill e
  simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,faceBoundary,
    mul_ite,mul_one,mul_zero,Finset.sum_filter] using hh

theorem shared_coefficient (coeff : F→ZMod 2) (cycle : C.Edge→ZMod 2)
    (hfill : (∑ f,coeff f • C.faceBoundary f)=cycle)
    (v x : Fin n) (hx : x≠v)
    (hzero : ∀ e : C.Edge,v∈e.val→e.val∉C.rim→cycle e=0)
    (f g : F) (hvf : v∈(C.tri f).vertices) (hxf : x∈(C.tri f).vertices)
    (hvg : v∈(C.tri g).vertices) (hxg : x∈(C.tri g).vertices) : coeff f=coeff g := by
  by_cases hfg : f=g
  · exact congrArg coeff hfg
  let e : C.Edge := C.edgeOfAdj ⟨hx.symm,f,hvf,hxf⟩
  let S : Finset F := Finset.univ.filter (fun k => C.touch k e)
  have hf : f∈S := by
    simp only [S,Finset.mem_filter,Finset.mem_univ,true_and,touch,e,edgeOfAdj,
      Finset.insert_subset_iff,Finset.singleton_subset_iff]
    exact ⟨hvf,hxf⟩
  have hg : g∈S := by
    simp only [S,Finset.mem_filter,Finset.mem_univ,true_and,touch,e,edgeOfAdj,
      Finset.insert_subset_iff,Finset.singleton_subset_iff]
    exact ⟨hvg,hxg⟩
  have hsub : ({f,g} : Finset F)⊆S := by
    simp [Finset.insert_subset_iff,Finset.singleton_subset_iff,hf,hg]
  have hS : S = Finset.univ.filter (fun k => e.val ⊆ (C.tri k).vertices) :=
    Finset.filter_congr (fun _ _ => Iff.rfl)
  have hinc : S.card=if e.val∈C.rim then 1 else 2 := by
    rw [hS]; exact C.incident_count e.property
  have hcard : 2≤S.card := by
    have hh := Finset.card_le_card hsub
    simpa [hfg] using hh
  have hr : e.val∉C.rim := by
    intro hr
    rw [ite_eq_left hr] at hinc
    omega
  have hs : S={f,g} := by
    apply (Finset.eq_of_subset_of_card_le hsub ?_).symm
    rw [hinc,ite_eq_right hr]
    simp [hfg]
  have hsum := (coefficient_sum C) coeff cycle hfill e
  change (∑ k∈S,coeff k)=cycle e at hsum
  rw [hs,hzero e (by simp [e,edgeOfAdj]) hr] at hsum
  have hz : coeff f+coeff g=0 := by simpa [hfg] using hsum
  have he := eq_neg_of_add_eq_zero_left hz
  simpa only [ZMod.neg_eq_self_mod_two] using he

theorem star_coefficient (coeff : F→ZMod 2) (cycle : C.Edge→ZMod 2)
    (hfill : (∑ f,coeff f • C.faceBoundary f)=cycle)
    (v : Fin n) (hzero : ∀ e : C.Edge,v∈e.val→e.val∉C.rim→cycle e=0)
    (f g : F) (hvf : v∈(C.tri f).vertices) (hvg : v∈(C.tri g).vertices) :
    coeff f=coeff g := by
  obtain ⟨a,a',_,hva,_,hfa⟩ := (C.tri f).exists_other_two C.graph (C.valid f) v hvf
  obtain ⟨b,b',_,hvb,_,hgb⟩ := (C.tri g).exists_other_two C.graph (C.valid g) v hvg
  have haf : a∈(C.tri f).vertices := by rw [hfa]; simp
  have hbg : b∈(C.tri g).vertices := by rw [hgb]; simp
  obtain ⟨p⟩ := C.link_connected v a b hva hvb
  have htransport {x y : Fin n} (p : (triangleLinkGraph C.tri v).Walk x y) :
      (∀ k,v∈(C.tri k).vertices→x∈(C.tri k).vertices→coeff k=coeff f) →
      ∀ k,v∈(C.tri k).vertices→y∈(C.tri k).vertices→coeff k=coeff f := by
    induction p with
    | nil => exact fun hh => hh
    | @cons x z y hxz p ih =>
      intro hh
      apply ih
      intro k hvk hzk
      obtain ⟨_,hxv,hzv,m,hvm,hxm,hzm⟩ := hxz
      exact ((shared_coefficient C) coeff cycle hfill v z hzv hzero
        m k hvm hzm hvk hzk).symm.trans (hh m hvm hxm)
  have hstart : ∀ k,v∈(C.tri k).vertices→a∈(C.tri k).vertices→coeff k=coeff f := by
    intro k hvk hak
    exact (shared_coefficient C) coeff cycle hfill v a hva.ne.symm hzero k f hvk hak hvf haf
  exact (htransport p hstart g hvg hbg).symm

theorem boundary_coefficient (coeff : F→ZMod 2) (cycle : C.Edge→ZMod 2)
    (hfill : (∑ f,coeff f • C.faceBoundary f)=cycle) (v : Fin n)
    (f : F) (hv : v∈(C.tri f).vertices) (hn : finRotate n v∈(C.tri f).vertices) :
    coeff f=cycle (C.boundaryEdge v) := by
  let e := C.boundaryEdge v
  let S : Finset F := Finset.univ.filter (fun g => C.touch g e)
  have hf : f∈S := by
    simp only [S,Finset.mem_filter,Finset.mem_univ,true_and,touch,e,boundaryEdge,edgeOfAdj,
      Finset.insert_subset_iff,Finset.singleton_subset_iff]
    exact ⟨hv,hn⟩
  have hS : S = Finset.univ.filter (fun k => e.val ⊆ (C.tri k).vertices) :=
    Finset.filter_congr (fun _ _ => Iff.rfl)
  have hc : S.card=1 := by
    have hh := C.incident_count e.property
    have hmem : e.val ∈ C.rim := C.boundaryEdge_mem_rim v
    rw [hS,hh,ite_eq_left hmem]
  have hs : S={f} := (Finset.eq_of_subset_of_card_le
    (by simpa only [Finset.singleton_subset_iff] using hf)
    (by simpa only [Finset.card_singleton] using hc.le)).symm
  have hh := (coefficient_sum C) coeff cycle hfill e
  change (∑ g∈S,coeff g)=cycle e at hh
  rw [hs,Finset.sum_singleton] at hh
  exact hh

theorem vertex_coefficient (coeff : F→ZMod 2) (cycle : C.Edge→ZMod 2)
    (hfill : (∑ f,coeff f • C.faceBoundary f)=cycle)
    (v : Fin n) (hzero : ∀ e : C.Edge,v∈e.val→e.val∉C.rim→cycle e=0)
    (f : F) (hvf : v∈(C.tri f).vertices) : coeff f=cycle (C.boundaryEdge v) := by
  obtain ⟨_,g,hvg,hng⟩ := C.boundary_step v
  exact ((star_coefficient C) coeff cycle hfill v hzero f g hvf hvg).trans
    ((boundary_coefficient C) coeff cycle hfill v g hvg hng)

/-- Two actual edges cannot have alternating endpoints in the boundary
order.  The proof uses the unique actual face filling, not a drawing of an
abstract polygon. -/
theorem no_alternating_edges (a b c d : Fin n)
    (hab : a.val<b.val) (hbc : b.val<c.val) (hcd : c.val<d.val)
    (hac : C.graph.Adj a c) (hbd : C.graph.Adj b d) : False := by
  have hchord : ({a,c} : Finset (Fin n))∉C.rim := by
    intro hr
    rcases (C.pair_mem_rim hac.ne).mp hr with hr | hr
    · have he := congrArg Fin.val ((mem_ring a c).mp hr)
      rw [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val,Nat.mod_eq_of_lt (by omega)] at he
      omega
    · have he := congrArg Fin.val ((mem_ring c a).mp hr)
      rw [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val,Nat.mod_eq_of_lt (by omega)] at he
      omega
  let cycle := C.intervalCycle a c hac
  obtain ⟨coeff,hfill⟩ := C.exists_filling cycle (C.intervalCycle_closed hac (by omega))
  obtain ⟨_,f,hbf,hdf⟩ := hbd
  have hb0 (e : C.Edge) (hbe : b∈e.val) (he : e.val∉C.rim) : cycle e=0 :=
    C.intervalCycle_nonrim_at_vertex hac
      (fun hh => by have := congrArg Fin.val hh; omega)
      (fun hh => by have := congrArg Fin.val hh; omega) e he hbe
  have hd0 (e : C.Edge) (hde : d∈e.val) (he : e.val∉C.rim) : cycle e=0 :=
    C.intervalCycle_nonrim_at_vertex hac
      (fun hh => by have := congrArg Fin.val hh; omega)
      (fun hh => by have := congrArg Fin.val hh; omega) e he hde
  have hbf' := (vertex_coefficient C) coeff cycle hfill b hb0 f hbf
  have hdf' := (vertex_coefficient C) coeff cycle hfill d hd0 f hdf
  have hbval : cycle (C.boundaryEdge b)=1 := by
    rw [show cycle=C.intervalCycle a c hac from rfl,
      C.intervalCycle_boundary_value hac (by omega) hchord]
    exact ite_eq_left (by omega)
  have hdval : cycle (C.boundaryEdge d)=0 := by
    rw [show cycle=C.intervalCycle a c hac from rfl,
      C.intervalCycle_boundary_value hac (by omega) hchord]
    exact ite_eq_right (by omega)
  rw [hbval] at hbf'
  rw [hdval] at hdf'
  have hh : (1 : ZMod 2)=0 := hbf'.symm.trans hdf'
  norm_num at hh

end
end DiskCovering.N23.Lower.Geometry.FinitePolygonComplex.Data
