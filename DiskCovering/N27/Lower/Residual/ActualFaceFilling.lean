module

public import DiskCovering.N27.Lower.Residual.MixedCycle

@[expose] public section

/-!
# Local support of an arbitrary actual face filling

This module uses the original F₂ edge coordinates and the original actual
face family.  The filling equation is the one supplied by
`actualCycle_existsUnique_filling`.  Local zero boundary coefficients are
transported through the proved physical links; they are not supplied as a
planar-region assumption.

For an owner-supported chain, one zero mixed face forces all mixed faces
to vanish when the actual mixed incidence graph is connected.  Free-edge
elimination then removes every pure nonowner face as well.  This is the
support argument needed for short owner chords and their actual ears.
-/
namespace DiskCovering.N27.Lower.Residual

open DiskCovering.N27.Lower.Classification DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi Classification.ActualFaceGeometry DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 0

structure ActualFaceFilling {R : ℝ} (C : ActualCompetitor R) where
  chain : ActualEdge C.centers → ZMod 2
  coeff : C.Face → ZMod 2
  filling : (∑ f, coeff f • actualEdgeFaceBoundary f) = chain

namespace ActualFaceFilling
variable {R : ℝ} {C : ActualCompetitor R} (F : ActualFaceFilling C)

def ofCycle (chain : ActualEdge C.centers → ZMod 2)
    (hcycle : C.edgeBoundary chain = 0) : ActualFaceFilling C where
  chain := chain
  coeff := (C.actualCycle_existsUnique_filling chain hcycle).choose
  filling := (C.actualCycle_existsUnique_filling chain hcycle).choose_spec.1

theorem edge_equation (e : ActualEdge C.centers) :
    (∑ f ∈ Finset.univ.filter (fun f : C.Face => e.val ∈ f.linkTriangle.edges),
      F.coeff f) = F.chain e := by
  have he := congrFun F.filling e
  simpa only [Finset.sum_apply, Pi.smul_apply, actualEdgeFaceBoundary,
    smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_filter] using he

theorem coeff_eq_of_shared_zero_edge (e : ActualEdge C.centers)
    (f g : C.Face) (hf : e.val ∈ f.linkTriangle.edges)
    (hg : e.val ∈ g.linkTriangle.edges) (hz : F.chain e = 0) :
    F.coeff f = F.coeff g := by
  by_cases hfg : f = g
  · simp only [hfg]
  have he := F.edge_equation e
  rw [C.actualEdge_faces_eq_pair e f g hfg hf hg,hz] at he
  have hh : F.coeff f + F.coeff g = 0 := by simpa [hfg] using he
  simpa only [ZMod.neg_eq_self_mod_two] using eq_neg_of_add_eq_zero_left hh

theorem coeff_eq_of_shared_zero_pair {v a : Fin C.siteCount}
    (hzero : ∀ e : ActualEdge C.centers, v ∈ e.val → F.chain e = 0)
    (hva : v ≠ a) (f g : C.Face)
    (hvf : v ∈ f.val) (haf : a ∈ f.val)
    (hvg : v ∈ g.val) (hag : a ∈ g.val) : F.coeff f = F.coeff g := by
  let e := C.actualPairEdge v a (C.face_adjacency f hvf haf hva)
  exact F.coeff_eq_of_shared_zero_edge e f g
    ((f.linkTriangle_edge v a).mpr ⟨hva,hvf,haf⟩)
    ((g.linkTriangle_edge v a).mpr ⟨hva,hvg,hag⟩)
    (hzero e (by simp [e,Classification.ActualCompetitor.actualPairEdge]))

/-- The full actual link transports any coefficient equality supplied on
shared physical pairs.  Boundary pairs may be handled by uniqueness of
their original incident face, even when their chain coefficient is one. -/
theorem coeff_constant_at_of_pair_rule (v : Fin C.siteCount)
    (hpair : ∀ (a : Fin C.siteCount),v≠a → ∀ f g : C.Face,
      v∈f.val → a∈f.val → v∈g.val → a∈g.val → F.coeff f=F.coeff g)
    (f g : C.Face) (hvf : v ∈ f.val) (hvg : v ∈ g.val) :
    F.coeff f = F.coeff g := by
  let value : Fin C.siteCount → ZMod 2 := fun a =>
    if h : (actualLinkSkeleton C.centers).Adj v a then
      F.coeff (C.actualLink_edge_has_face v a h).choose else 0
  have hvalue (a : Fin C.siteCount) (q : C.Face)
      (hva : v ≠ a) (hvq : v ∈ q.val) (haq : a ∈ q.val) :
      value a = F.coeff q := by
    have hadj : (actualLinkSkeleton C.centers).Adj v a := C.face_adjacency q hvq haq hva
    simp only [value, dite_eq_left hadj]
    have hs := C.actualLink_chosen_face_members v a hadj
    exact hpair a hva _ q hs.1 hs.2 hvq haq
  have hstep {a b : Fin C.siteCount}
      (hab : (triangleLinkGraph (fun q : C.Face => q.linkTriangle) v).Adj a b) :
      value a = value b := by
    obtain ⟨_hab,hav,hbv,q,hvq,haq,hbq⟩ := hab
    simp only [Classification.ActualFaceGeometry.Face.linkTriangle_vertices] at hvq haq hbq
    exact (hvalue a q hav.symm hvq haq).trans (hvalue b q hbv.symm hvq hbq).symm
  have hconstant {a b : Fin C.siteCount}
      (hreach : (triangleLinkGraph (fun q : C.Face => q.linkTriangle) v).Reachable a b) :
      value a = value b := by
    obtain ⟨p⟩ := hreach
    induction p with
    | nil => rfl
    | cons hadj p ih => exact (hstep hadj).trans ih
  obtain ⟨a,haf,hav,_⟩ := face_exists_third_label f v v
  obtain ⟨b,hbg,hbv,_⟩ := face_exists_third_label g v v
  have hreach := C.actualLink_connected v a b
    (C.face_adjacency f hvf haf hav.symm)
    (C.face_adjacency g hvg hbg hbv.symm)
  exact (hvalue a f hav.symm hvf haf).symm.trans
    ((hconstant hreach).trans (hvalue b g hbv.symm hvg hbg))

/-- The actual full link transports a filling coefficient at any vertex
whose incident chain coordinates vanish. -/
theorem coeff_constant_at (v : Fin C.siteCount)
    (hzero : ∀ e : ActualEdge C.centers, v∈e.val → F.chain e=0)
    (f g : C.Face) (hvf : v∈f.val) (hvg : v∈g.val) : F.coeff f=F.coeff g := by
  apply F.coeff_constant_at_of_pair_rule v ?_ f g hvf hvg
  intro a hva p q hvp hap hvq haq
  exact F.coeff_eq_of_shared_zero_pair hzero hva p q hvp hap hvq haq

/-- A boundary pair has only one actual face, so it need not have zero
chain coefficient in the local star argument. -/
theorem coeff_constant_at_except_boundary (v : Fin C.siteCount)
    (hzero : ∀ (a : Fin C.siteCount)
      (hadj : (actualLinkSkeleton C.centers).Adj v a),
      ({v,a} : Finset (Fin C.siteCount))∉C.ownerBoundaryPairs →
        F.chain (C.actualPairEdge v a hadj)=0)
    (f g : C.Face) (hvf : v∈f.val) (hvg : v∈g.val) : F.coeff f=F.coeff g := by
  apply F.coeff_constant_at_of_pair_rule v ?_ f g hvf hvg
  intro a hva p q hvp hap hvq haq
  have hadj := C.face_adjacency p hvp hap hva
  by_cases hb : ({v,a} : Finset (Fin C.siteCount))∈C.ownerBoundaryPairs
  · obtain ⟨x,hx,hxv,hxa⟩ := (C.pair_mem_ownerBoundaryPairs_iff hva).mp hb
    have hpq := DiskCovering.Geometry.Radial.UnitDiskVoronoi.BoundaryFaceIncidence.boundary_pair_face_unique C.prepared.normalizedCover
      hva hx hxv hxa p q hvp hap hvq haq
    rw [hpq]
  · exact F.coeff_eq_of_shared_zero_edge (C.actualPairEdge v a hadj) p q
      ((p.linkTriangle_edge v a).mpr ⟨hva,hvp,hap⟩)
      ((q.linkTriangle_edge v a).mpr ⟨hva,hvq,haq⟩)
      (hzero a hadj hb)

theorem boundaryFace_coeff (i : Fin C.ownerCycle.count) :
    F.coeff (C.actualLink_boundaryFace i) = F.chain
      (C.actualPairEdge (C.ownerCycle.owner i)
        (C.ownerCycle.owner (C.ownerCycle.next i)) (C.ownerCycle_step_adjacent i)) := by
  let e := C.actualPairEdge (C.ownerCycle.owner i)
    (C.ownerCycle.owner (C.ownerCycle.next i)) (C.ownerCycle_step_adjacent i)
  have hset : Finset.univ.filter (fun f : C.Face => e.val ∈ f.linkTriangle.edges) =
      {C.actualLink_boundaryFace i} := by
    ext f
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
    constructor
    · exact (C.actualLink_boundary_face_unique i).choose_spec.2 f
    · rintro rfl
      exact C.actualLink_boundaryFace_incident i
  have he := F.edge_equation e
  rw [hset,Finset.sum_singleton] at he
  exact he

/-- An owner absent from every chain edge is absent from every selected
actual face.  Its original boundary edge supplies the zero coefficient. -/
theorem coeff_zero_at_owner {o : Fin C.siteCount} (ho : o ∈ C.owners)
    (hzero : ∀ e : ActualEdge C.centers, o ∈ e.val → F.chain e = 0)
    (f : C.Face) (hof : o ∈ f.val) : F.coeff f = 0 := by
  obtain ⟨i,hi⟩ := (C.ownerCycle_exact o).mp ho
  let g := C.actualLink_boundaryFace i
  have hp := (g.linkTriangle_edge (C.ownerCycle.owner i)
    (C.ownerCycle.owner (C.ownerCycle.next i))).mp (C.actualLink_boundaryFace_incident i)
  have hog : o ∈ g.val := hi ▸ hp.2.1
  rw [F.coeff_constant_at o hzero f g hof hog,F.boundaryFace_coeff i]
  apply hzero
  simp only [Classification.ActualCompetitor.actualPairEdge,Sym2.mem_iff]
  exact Or.inl hi.symm

/-- Every transition uses the same original OI edge in the filling
equation.  A closed actual collar therefore carries one coefficient. -/
theorem coeff_constant_on_mixed
    (hconn : (DiskCovering.N27.Lower.Residual.MixedIncidence.system C).graph.Connected)
    (hzero : ∀ (e : ActualEdge C.centers) (v : Fin C.siteCount),
      v ∉ C.owners → v ∈ e.val → F.chain e = 0)
    (f g : DiskCovering.N27.Lower.Residual.MixedIncidence.Face C) : F.coeff f.val = F.coeff g.val := by
  have hstep {p q : DiskCovering.N27.Lower.Residual.MixedIncidence.Face C}
      (hpq : (DiskCovering.N27.Lower.Residual.MixedIncidence.system C).graph.Adj p q) :
      F.coeff p.val = F.coeff q.val := by
    obtain ⟨_hpq,e,hep,heq⟩ := hpq
    have hp := (DiskCovering.N27.Lower.Residual.MixedIncidence.mem_incident C p e).mp hep
    have hq := (DiskCovering.N27.Lower.Residual.MixedIncidence.mem_incident C q e).mp heq
    let d := C.actualPairEdge e.val.1 e.val.2 e.property.2.2
    exact F.coeff_eq_of_shared_zero_edge d p.val q.val
      ((p.val.linkTriangle_edge _ _).mpr ⟨e.property.2.2.1,hp⟩)
      ((q.val.linkTriangle_edge _ _).mpr ⟨e.property.2.2.1,hq⟩)
      (hzero d e.val.2 e.property.2.1 (by simp [d,Classification.ActualCompetitor.actualPairEdge]))
  obtain ⟨p⟩ := hconn.preconnected f g
  induction p with
  | nil => rfl
  | cons hadj p ih => exact (hstep hadj).trans ih

def faces : Finset C.Face := Finset.univ.filter (fun f => F.coeff f ≠ 0)

theorem coeff_cases (f : C.Face) : F.coeff f=0 ∨ F.coeff f=1 := by
  have h : ∀ z : ZMod 2,z=0 ∨ z=1 := by decide
  exact h (F.coeff f)

/-- Exact parity of the selected actual incident faces. -/
theorem edge_parity (e : ActualEdge C.centers) :
    ((F.faces.filter (fun f => e.val∈f.linkTriangle.edges)).card : ZMod 2)=F.chain e := by
  rw [← F.edge_equation e]
  have hval (f : C.Face) : F.coeff f=if f∈F.faces then 1 else 0 := by
    rcases F.coeff_cases f with hz|hone
    · simp [faces,hz]
    · simp [faces,hone]
  simp_rw [hval]
  simp only [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
  congr 2
  ext f
  simp [faces,and_comm]

/-- After all actual mixed faces vanish, a chain on owner pairs cannot
have a selected pure nonowner component.  The free edge is selected from
the complete original actual face set, not from a proposed triangulation. -/
theorem coeff_zero_of_nonowner
    (hzero : ∀ (e : ActualEdge C.centers) (v : Fin C.siteCount),
      v ∉ C.owners → v ∈ e.val → F.chain e = 0)
    (hmixed : ∀ f : DiskCovering.N27.Lower.Residual.MixedIncidence.Face C, F.coeff f.val = 0)
    (f : C.Face) {v : Fin C.siteCount} (hv : v ∉ C.owners) (hvf : v ∈ f.val) :
    F.coeff f = 0 := by
  by_contra hn
  let bad := F.faces.filter (fun q => ∃ a ∈ q.val, a ∉ C.owners)
  have hbad : bad.Nonempty :=
    ⟨f,Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩,v,hvf,hv⟩⟩
  have hpure {q : C.Face} (hq : q ∈ bad) {a : Fin C.siteCount}
      (ha : a ∈ q.val) : a ∉ C.owners := by
    intro hao
    obtain ⟨b,hb,hbi⟩ := (Finset.mem_filter.mp hq).2
    let mixed : DiskCovering.N27.Lower.Residual.MixedIncidence.Face C := ⟨q,
      ⟨a,Finset.mem_inter.mpr ⟨ha,hao⟩⟩,
      ⟨b,Finset.mem_sdiff.mpr ⟨hb,hbi⟩⟩⟩
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2 (hmixed mixed)
  obtain ⟨pair,hcard⟩ := actualLink_faces_free C.prepared.general_position.injective
    C.prepared.general_position.no_three C.prepared.general_position.no_four
    C.prepared.general_position.no_boundary_three bad hbad
  obtain ⟨q,hset⟩ := Finset.card_eq_one.mp hcard
  have hqmem : q ∈ bad.filter (fun p => pair ∈ p.linkTriangle.edges) := by
    rw [hset]
    exact Finset.mem_singleton_self _
  have hqbad := (Finset.mem_filter.mp hqmem).1
  have hqe := (Finset.mem_filter.mp hqmem).2
  obtain ⟨a,b⟩ := pair
  have hpair := (q.linkTriangle_edge a b).mp hqe
  let e := C.actualPairEdge a b (C.face_adjacency q hpair.2.1 hpair.2.2 hpair.1)
  have haI := hpure hqbad hpair.2.1
  have hsum : (∑ p ∈ Finset.univ.filter
      (fun p : C.Face => e.val ∈ p.linkTriangle.edges), F.coeff p) = F.coeff q := by
    apply Finset.sum_eq_single q
    · intro p hp hpq
      by_contra hpn
      have hpe := (Finset.mem_filter.mp hp).2
      have hpp := (p.linkTriangle_edge a b).mp hpe
      have hpbad : p ∈ bad := Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,hpn⟩,a,hpp.2.1,haI⟩
      have hpm : p ∈ bad.filter (fun t => s(a,b) ∈ t.linkTriangle.edges) :=
        Finset.mem_filter.mpr ⟨hpbad,hpe⟩
      rw [hset,Finset.mem_singleton] at hpm
      exact hpq hpm
    · intro hqnot
      exact False.elim (hqnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hqe⟩))
  have he := F.edge_equation e
  rw [hsum,hzero e a haI (by simp [e,Classification.ActualCompetitor.actualPairEdge])] at he
  exact (Finset.mem_filter.mp (Finset.mem_filter.mp hqbad).1).2 he

/-- A connected actual collar and one actual support outside the finite
chain vertex set place every selected filling face inside that set. -/
theorem support_inside (S : Finset (Fin C.siteCount))
    (hS : S ⊆ C.owners)
    (hzero : ∀ (e : ActualEdge C.centers) (v : Fin C.siteCount),
      v ∉ S → v ∈ e.val → F.chain e = 0)
    (hconn : (DiskCovering.N27.Lower.Residual.MixedIncidence.system C).graph.Connected)
    (escape : DiskCovering.N27.Lower.Residual.MixedIncidence.Face C) (o : Fin C.siteCount)
    (ho : o ∈ C.owners) (hof : o ∈ escape.val.val) (hout : o ∉ S) :
    ∀ f ∈ F.faces, f.val ⊆ S := by
  have hnonowner : ∀ (e : ActualEdge C.centers) (v : Fin C.siteCount),
      v ∉ C.owners → v ∈ e.val → F.chain e = 0 := by
    intro e v hv he
    exact hzero e v (fun hs => hv (hS hs)) he
  have hescape : F.coeff escape.val = 0 :=
    F.coeff_zero_at_owner ho (fun e he => hzero e o hout he) escape.val hof
  have hmixed (f : DiskCovering.N27.Lower.Residual.MixedIncidence.Face C) : F.coeff f.val = 0 :=
    (F.coeff_constant_on_mixed hconn hnonowner f escape).trans hescape
  intro f hf v hvf
  by_contra hvS
  have hcoeff : F.coeff f = 0 := by
    by_cases ho : v ∈ C.owners
    · exact F.coeff_zero_at_owner ho (fun e he => hzero e v hvS he) f hvf
    · exact F.coeff_zero_of_nonowner hnonowner hmixed f ho hvf
  exact (Finset.mem_filter.mp hf).2 hcoeff


end ActualFaceFilling
end
end DiskCovering.N27.Lower.Residual
