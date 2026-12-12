module

public import DiskCovering.N27.Lower.Classification.Bundle04
public import DiskCovering.Geometry.FiniteComplex.FiniteLinkDegree

@[expose] public section

/-!
All closed chains supported on original nonowner edges have fillings with
no owner-containing face.  The coefficients and actual edge coordinates
are retained for local parity and block-topology arguments.
-/

namespace DiskCovering.N27.Lower.Classification

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.N27.Lower.Classification.ActualFaceGeometry DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler DiskCovering.Geometry.FiniteComplex.FiniteCycleFilling
open scoped BigOperators Classical
noncomputable section
set_option maxHeartbeats 0

structure NonownerFilling {R : ℝ} (C : ActualCompetitor R) where
  chain : ActualEdge C.centers → ZMod 2
  coeff : C.Face → ZMod 2
  filling : (∑ f, coeff f • actualEdgeFaceBoundary f) = chain
  owner_zero : ∀ (e : ActualEdge C.centers) (o : Fin C.siteCount),
    o ∈ C.owners → o ∈ e.val → chain e = 0

namespace ActualCompetitor

variable {R : ℝ} (C : ActualCompetitor R)

def fillNonownerChain (chain : ActualEdge C.centers → ZMod 2)
    (hcycle : (incidence (@actualEdgeSrc C.siteCount C.centers)
      (@actualEdgeDst C.siteCount C.centers)).mulVecLin chain = 0)
    (howner : ∀ (e : ActualEdge C.centers) (o : Fin C.siteCount),
      o ∈ C.owners → o ∈ e.val → chain e = 0) : NonownerFilling C where
  chain := chain
  coeff := (C.actualCycle_existsUnique_filling chain hcycle).choose
  filling := (C.actualCycle_existsUnique_filling chain hcycle).choose_spec.1
  owner_zero := howner

end ActualCompetitor

namespace NonownerFilling

variable {R : ℝ} {C : ActualCompetitor R} (F : NonownerFilling C)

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

theorem coeff_eq_of_shared_owner_edge {o a : Fin C.siteCount}
    (ho : o ∈ C.owners) (hoa : o ≠ a) (f g : C.Face)
    (hof : o ∈ f.val) (haf : a ∈ f.val) (hog : o ∈ g.val) (hag : a ∈ g.val) :
    F.coeff f = F.coeff g := by
  let e := C.actualPairEdge o a (C.face_adjacency f hof haf hoa)
  apply F.coeff_eq_of_shared_zero_edge e f g
  · exact (f.linkTriangle_edge o a).mpr ⟨hoa,hof,haf⟩
  · exact (g.linkTriangle_edge o a).mpr ⟨hoa,hog,hag⟩
  · exact F.owner_zero e o ho (by simp [e,DiskCovering.N27.Lower.Classification.ActualCompetitor.actualPairEdge])

theorem coeff_constant_on_owner_faces {o : Fin C.siteCount}
    (ho : o ∈ C.owners) (f g : C.Face) (hof : o ∈ f.val) (hog : o ∈ g.val) :
    F.coeff f = F.coeff g := by
  let value : Fin C.siteCount → ZMod 2 := fun a =>
    if h : (actualLinkSkeleton C.centers).Adj o a then
      F.coeff (C.actualLink_edge_has_face o a h).choose else 0
  have hvalue (a : Fin C.siteCount) (h : C.Face)
      (hoa : o ≠ a) (hoh : o ∈ h.val) (hah : a ∈ h.val) :
      value a = F.coeff h := by
    have hadj : (actualLinkSkeleton C.centers).Adj o a := C.face_adjacency h hoh hah hoa
    simp only [value, dite_eq_left hadj]
    have hs := C.actualLink_chosen_face_members o a hadj
    exact F.coeff_eq_of_shared_owner_edge ho hoa _ h hs.1 hs.2 hoh hah
  have hstep {a b : Fin C.siteCount}
      (hab : (triangleLinkGraph (fun h : C.Face => h.linkTriangle) o).Adj a b) :
      value a = value b := by
    obtain ⟨_hab,hao,hbo,h,hoh,hah,hbh⟩ := hab
    rw [ActualFaceGeometry.Face.linkTriangle_vertices] at hoh hah hbh
    exact (hvalue a h hao.symm hoh hah).trans (hvalue b h hbo.symm hoh hbh).symm
  have hconstant {a b : Fin C.siteCount}
      (hreach : (triangleLinkGraph (fun h : C.Face => h.linkTriangle) o).Reachable a b) :
      value a = value b := by
    obtain ⟨walk⟩ := hreach
    induction walk with
    | nil => rfl
    | cons hedge walk ih => exact (hstep hedge).trans ih
  obtain ⟨a,haf,hao,_⟩ := face_exists_third_label f o o
  obtain ⟨b,hbg,hbo,_⟩ := face_exists_third_label g o o
  have hadj := C.face_adjacency f hof haf hao.symm
  have hbadj := C.face_adjacency g hog hbg hbo.symm
  have hab := C.actualLink_connected o a b hadj hbadj
  exact (hvalue a f hao.symm hof haf).symm.trans
    ((hconstant hab).trans (hvalue b g hbo.symm hog hbg))

theorem boundaryFace_zero (i : Fin C.ownerCycle.count) :
    F.coeff (C.actualLink_boundaryFace i) = 0 := by
  let e := C.actualPairEdge (C.ownerCycle.owner i)
    (C.ownerCycle.owner (C.ownerCycle.next i)) (C.ownerCycle_step_adjacent i)
  have hset : Finset.univ.filter (fun f : C.Face => e.val ∈ f.linkTriangle.edges) =
      {C.actualLink_boundaryFace i} := by
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · exact (C.actualLink_boundary_face_unique i).choose_spec.2 f
    · rintro rfl
      exact C.actualLink_boundaryFace_incident i
  have he := F.edge_equation e
  rw [hset] at he
  have hz := F.owner_zero e (C.ownerCycle.owner i) (C.ownerCycle.owner_boundary i)
    (by simp [e,DiskCovering.N27.Lower.Classification.ActualCompetitor.actualPairEdge])
  simpa only [Finset.sum_singleton,hz] using he

/-- No original owner occurs in any nonzero filling face. -/
theorem coeff_zero_of_owner (f : C.Face) {o : Fin C.siteCount}
    (ho : o ∈ C.owners) (hof : o ∈ f.val) : F.coeff f = 0 := by
  obtain ⟨i,hi⟩ := (C.ownerCycle_exact o).mp ho
  let g := C.actualLink_boundaryFace i
  have hp := (g.linkTriangle_edge (C.ownerCycle.owner i)
    (C.ownerCycle.owner (C.ownerCycle.next i))).mp (C.actualLink_boundaryFace_incident i)
  have hog : o ∈ g.val := hi ▸ hp.2.1
  exact (F.coeff_constant_on_owner_faces ho f g hof hog).trans (F.boundaryFace_zero i)

theorem coeff_cases (f : C.Face) : F.coeff f = 0 ∨ F.coeff f = 1 := by
  have hall : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  exact hall (F.coeff f)

def faces : Finset C.Face := Finset.univ.filter (fun f => F.coeff f = 1)

theorem faces_nonowners {f : C.Face} (hf : f ∈ F.faces) : f.val ⊆ C.nonowners := by
  intro o hof
  apply DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.mem_interiorSites.mpr
  intro ho
  have hz := F.coeff_zero_of_owner f ho hof
  have hone := (Finset.mem_filter.mp hf).2
  rw [hz] at hone
  exact zero_ne_one hone

/-- At an original edge the F₂ boundary value is exactly the parity of
its selected actual incident faces. -/
theorem edge_parity (e : ActualEdge C.centers) :
    ((F.faces.filter (fun f => e.val ∈ f.linkTriangle.edges)).card : ZMod 2) = F.chain e := by
  rw [← F.edge_equation e]
  have hval (f : C.Face) : F.coeff f = if f ∈ F.faces then 1 else 0 := by
    rcases F.coeff_cases f with hz | hone
    · simp [faces,hz]
    · simp [faces,hone]
  simp_rw [hval]
  simp only [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
  have hs : F.faces.filter (fun f => e.val ∈ f.linkTriangle.edges) =
      (Finset.univ.filter (fun f : C.Face => e.val ∈ f.linkTriangle.edges)).filter
        (fun f => f ∈ F.faces) := by
    ext f
    simp [and_comm]
  exact congrArg (fun s : Finset C.Face => (s.card : ZMod 2)) hs



end NonownerFilling
end
end DiskCovering.N27.Lower.Classification
