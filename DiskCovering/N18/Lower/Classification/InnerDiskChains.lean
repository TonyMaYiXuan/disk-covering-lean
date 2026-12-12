module

public import DiskCovering.Geometry.FiniteComplex.FiniteCycleFilling
public import DiskCovering.Geometry.FiniteComplex.FiniteLink

@[expose] public section

/-!
Finite-chain lemmas for the genuine inner disk.

The outer-link argument forces an II edge chain's unique filling to use
only III faces.  A second argument replaces the usual exterior-pocket
Jordan argument: if a connected filling already contains every inner
vertex and no outside III face touches one of its edges, an additional II
edge would project a closed chain to a path with two odd endpoints.

Neither result enumerates graphs or assumes the desired normal form.
-/

namespace DiskCovering.N18.Lower.Classification.InnerDiskChains

open scoped BigOperators
open SimpleGraph

noncomputable section

variable {V E F : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] [Fintype F] [DecidableEq F]

def faceBoundary (incident : F → E → Prop) [DecidableRel incident]
    (f : F) : E → ZMod 2 := fun e => if incident f e then 1 else 0

def boundary (incident : F → E → Prop) [DecidableRel incident]
    (coeff : F → ZMod 2) : E → ZMod 2 := fun e =>
  ∑ f, if incident f e then coeff f else 0

def incidentFaces (incident : F → E → Prop) [DecidableRel incident]
    (e : E) : Finset F := Finset.univ.filter (fun f => incident f e)

omit [Fintype E] [DecidableEq E] [DecidableEq F] in
theorem boundary_eq_face_sum (incident : F → E → Prop) [DecidableRel incident]
    (coeff : F → ZMod 2) :
    boundary incident coeff = ∑ f, coeff f • faceBoundary incident f := by
  funext e
  simp only [boundary,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,faceBoundary,
    mul_ite,mul_one,mul_zero]

omit [Fintype E] [DecidableEq E] [DecidableEq F] in
theorem boundary_eq_incident_sum (incident : F → E → Prop) [DecidableRel incident]
    (coeff : F → ZMod 2) (e : E) :
    boundary incident coeff e = ∑ f ∈ incidentFaces incident e, coeff f := by
  simp only [boundary,incidentFaces,Finset.sum_filter]

omit [Fintype E] [DecidableEq E] [DecidableEq F] in
theorem boundary_single (incident : F → E → Prop) [DecidableRel incident]
    (coeff : F → ZMod 2) {e : E} {f : F}
    (h : incidentFaces incident e = {f}) : boundary incident coeff e = coeff f := by
  rw [boundary_eq_incident_sum,h]
  simp

omit [Fintype E] [DecidableEq E] in
theorem boundary_pair (incident : F → E → Prop) [DecidableRel incident]
    (coeff : F → ZMod 2) {e : E} {f g : F} (hfg : f ≠ g)
    (h : incidentFaces incident e = {f,g}) :
    boundary incident coeff e = coeff f + coeff g := by
  rw [boundary_eq_incident_sum,h]
  simp [hfg]

omit [Fintype E] [DecidableEq E] in
theorem incidentFaces_eq_pair (incident : F → E → Prop) [DecidableRel incident]
    {e : E} {f g : F} (hfg : f ≠ g) (hf : incident f e) (hg : incident g e)
    (hcount : (incidentFaces incident e).card ≤ 2) :
    incidentFaces incident e = {f,g} := by
  have hsub : ({f,g} : Finset F) ⊆ incidentFaces incident e := by
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl | ha
    · simp [incidentFaces,hf]
    · have heq : a = g := Finset.mem_singleton.mp ha
      subst a
      simp [incidentFaces,hg]
  exact (Finset.eq_of_subset_of_card_le hsub (by simpa [hfg] using hcount)).symm

omit [Fintype E] [DecidableEq E] in
theorem coefficients_equal_across_uncut_edge
    (incident : F → E → Prop) [DecidableRel incident]
    (coeff : F → ZMod 2) {e : E} {f g : F} (hfg : f ≠ g)
    (hf : incident f e) (hg : incident g e)
    (hcount : (incidentFaces incident e).card ≤ 2)
    (hzero : boundary incident coeff e = 0) : coeff f = coeff g := by
  rw [boundary_pair incident coeff hfg
    (incidentFaces_eq_pair incident hfg hf hg hcount)] at hzero
  have h := eq_neg_of_add_eq_zero_left hzero
  simpa only [ZMod.neg_eq_self_mod_two] using h

omit [Fintype V] [DecidableEq V] in
omit [Fintype E] [DecidableEq E] in
/-- Coefficients are constant along any actual face-link path whose shared
edges do not occur in the prescribed boundary chain. -/
theorem coefficients_equal_on_local_path
    (near : E → Prop) (incident : F → E → Prop) [DecidableRel incident]
    (coeff : F → ZMod 2)
    (hcount : ∀ e, (incidentFaces incident e).card ≤ 2)
    (hzero : ∀ e, near e → boundary incident coeff e = 0)
    {f g : F}
    (hpath : (Geometry.FiniteComplex.FiniteLinkIncidence.localFaceGraph near incident).Reachable f g) :
    coeff f = coeff g := by
  obtain ⟨p⟩ := hpath
  induction p with
  | nil => rfl
  | cons h p ih =>
      obtain ⟨hne,e,hnear,hfirst,hlast⟩ := h
      exact (coefficients_equal_across_uncut_edge incident coeff hne hfirst hlast
        (hcount e) (hzero e hnear)).trans ih

omit [Fintype E] [DecidableEq E] in
/-- An outer link reaches a globally boundary face. Since an II chain has
zero coefficient on every edge at that outer vertex, every incident face
has zero filling coefficient. -/
theorem coefficients_zero_on_outer_link
    (near : E → Prop) (incident : F → E → Prop) [DecidableRel incident]
    (coeff : F → ZMod 2)
    (hcount : ∀ e, (incidentFaces incident e).card ≤ 2)
    (hzero : ∀ e, near e → boundary incident coeff e = 0)
    (e₀ : E) (f₀ : F) (hnear : near e₀)
    (hboundary : incidentFaces incident e₀ = {f₀})
    {f : F}
    (hpath : (Geometry.FiniteComplex.FiniteLinkIncidence.localFaceGraph near incident).Reachable f₀ f) :
    coeff f = 0 := by
  have hstart : coeff f₀ = 0 := by
    rw [← boundary_single incident coeff hboundary]
    exact hzero e₀ hnear
  exact (coefficients_equal_on_local_path near incident coeff hcount hzero hpath).symm.trans
    hstart

omit [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E] in
/-- This is the finite II-only filling theorem. The supplied local paths
are the genuine outer links of the original disk, not links of a freely
chosen auxiliary rod graph. -/
theorem filling_uses_only_inner_faces
    (vertices : F → Finset V) (near : V → E → Prop)
    (incident : F → E → Prop) [DecidableRel incident]
    (outer : Finset V) (coeff : F → ZMod 2) (chain : E → ZMod 2)
    (hfill : boundary incident coeff = chain)
    (hcount : ∀ e, (incidentFaces incident e).card ≤ 2)
    (hinner : ∀ v ∈ outer, ∀ e, near v e → chain e = 0)
    (hlinks : ∀ v ∈ outer, ∃ e₀ f₀,
      near v e₀ ∧ incidentFaces incident e₀ = {f₀} ∧
      ∀ f, v ∈ vertices f →
        (Geometry.FiniteComplex.FiniteLinkIncidence.localFaceGraph (near v) incident).Reachable f₀ f) :
    ∀ f, coeff f ≠ 0 → Disjoint (vertices f) outer := by
  intro f hf
  apply Finset.disjoint_left.mpr
  intro v hv hout
  obtain ⟨e₀,f₀,hnear,hboundary,hreach⟩ := hlinks v hout
  apply hf
  apply coefficients_zero_on_outer_link (near v) incident coeff hcount
    (fun e he => by rw [hfill]; exact hinner v hout e he)
    e₀ f₀ hnear hboundary (hreach f hv)

theorem f2_add_self (x : ZMod 2) : x+x=0 := by
  calc
    x+x = x+ -x := congrArg (x+·) (ZMod.neg_eq_self_mod_two x).symm
    _ = 0 := add_neg_cancel x

def edgeUnit (e : E) : E → ZMod 2 := fun a => if a=e then 1 else 0
def vertexUnit (v : V) : V → ZMod 2 := fun a => if a=v then 1 else 0

def project (part : E → Prop) [DecidablePred part] :
    (E → ZMod 2) →ₗ[ZMod 2] (E → ZMod 2) where
  toFun c := fun e => if part e then c e else 0
  map_add' c d := by
    funext e
    by_cases h : part e <;> simp [h]
  map_smul' a c := by
    funext e
    by_cases h : part e <;> simp [h]

omit [Fintype E] [DecidableEq E] in
theorem project_eq_self (part : E → Prop) [DecidablePred part]
    (c : E → ZMod 2) (hsupport : ∀ e, ¬part e → c e=0) :
    project part c = c := by
  funext e
  by_cases he : part e
  · simp [project,he]
  · simp [project,he,hsupport e he]

omit [Fintype E] in
theorem project_unit_eq_zero (part : E → Prop) [DecidablePred part]
    {e : E} (he : ¬part e) : project part (edgeUnit e) = 0 := by
  funext a
  by_cases hae : a=e
  · subst a
    simp [project,he]
  · simp [project,edgeUnit,hae]

def edgeGraph (part : E → Prop) (src dst : E → V) : SimpleGraph V where
  Adj u v := u ≠ v ∧ ∃ e, part e ∧
    ((src e=u ∧ dst e=v) ∨ (src e=v ∧ dst e=u))
  symm := ⟨by
    rintro u v ⟨hne,e,he,h | h⟩
    · exact ⟨hne.symm,e,he,Or.inr h⟩
    · exact ⟨hne.symm,e,he,Or.inl h⟩⟩
  loopless := ⟨by intro u h; exact h.1 rfl⟩

omit [Fintype V] in
theorem incidence_edgeUnit (src dst : E → V) (hne : ∀ e, src e ≠ dst e)
    (e : E) :
    (Geometry.FiniteComplex.FiniteCycleFilling.incidence src dst).mulVecLin (edgeUnit e) =
      vertexUnit (src e) + vertexUnit (dst e) := by
  funext v
  simp only [Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct,
    Geometry.FiniteComplex.FiniteCycleFilling.incidence,edgeUnit,mul_ite,mul_one,mul_zero,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true,Pi.add_apply]
  by_cases hs : v=src e <;> by_cases ht : v=dst e
  · exact False.elim ((hne e) (hs.symm.trans ht))
  all_goals simp [vertexUnit, hs, ht, hne e, (hne e).symm]

omit [Fintype V] in
theorem vertexUnit_add_self (v : V) : vertexUnit v + vertexUnit v = 0 := by
  funext a
  exact f2_add_self _

omit [Fintype V] in
/-- A walk produces a supported mod-two chain with precisely its endpoint
boundary. Repeated edges cancel automatically, so no simple-path choice is
needed in the later saturation argument. -/
theorem walk_chain (part : E → Prop) (src dst : E → V)
    (hne : ∀ e, src e ≠ dst e) {u v : V}
    (p : (edgeGraph part src dst).Walk u v) :
    ∃ c : E → ZMod 2,
      (∀ e, ¬part e → c e=0) ∧
      (Geometry.FiniteComplex.FiniteCycleFilling.incidence src dst).mulVecLin c =
        vertexUnit u + vertexUnit v := by
  induction p with
  | nil =>
      refine ⟨0,by simp,?_⟩
      rw [LinearMap.map_zero,vertexUnit_add_self]
  | @cons u v w h p ih =>
      obtain ⟨_,e,he,horientation⟩ := h
      obtain ⟨c,hc,hboundary⟩ := ih
      have heBoundary :
          (Geometry.FiniteComplex.FiniteCycleFilling.incidence src dst).mulVecLin (edgeUnit e) =
            vertexUnit u + vertexUnit v := by
        rw [incidence_edgeUnit src dst hne]
        rcases horientation with ⟨hs,ht⟩ | ⟨hs,ht⟩
        · rw [hs,ht]
        · rw [hs,ht,add_comm]
      refine ⟨edgeUnit e+c,?_,?_⟩
      · intro a ha
        have hneae : a ≠ e := by intro h; subst a; exact ha he
        simp only [Pi.add_apply,edgeUnit,ite_eq_right hneae,hc a ha,add_zero]
      · rw [LinearMap.map_add,heBoundary,hboundary]
        calc
          vertexUnit u + vertexUnit v + (vertexUnit v + vertexUnit w) =
              vertexUnit u + (vertexUnit v + vertexUnit v) + vertexUnit w := by abel
          _ = _ := by rw [vertexUnit_add_self]; simp

omit [Fintype V] in
/-- A projection that preserves every closed chain cannot discard an edge
whose endpoints are already joined by retained edges. -/
theorem edge_saturation (part : E → Prop) [DecidablePred part]
    (src dst : E → V) (hne : ∀ e, src e ≠ dst e)
    (hconnected : (edgeGraph part src dst).Connected)
    (hcycles : ∀ c : E → ZMod 2,
      (Geometry.FiniteComplex.FiniteCycleFilling.incidence src dst).mulVecLin c=0 →
      (Geometry.FiniteComplex.FiniteCycleFilling.incidence src dst).mulVecLin (project part c)=0) :
    ∀ e, part e := by
  intro e
  by_contra he
  obtain ⟨p⟩ := hconnected.preconnected (src e) (dst e)
  obtain ⟨c,hc,hboundary⟩ := walk_chain part src dst hne p
  have hcycle : (Geometry.FiniteComplex.FiniteCycleFilling.incidence src dst).mulVecLin (edgeUnit e+c)=0 := by
    rw [LinearMap.map_add,incidence_edgeUnit src dst hne,hboundary]
    funext v
    exact f2_add_self _
  have hproject : project part (edgeUnit e+c)=c := by
    rw [LinearMap.map_add,project_unit_eq_zero part he,project_eq_self part c hc,zero_add]
  have hzero := hcycles (edgeUnit e+c) hcycle
  rw [hproject,hboundary] at hzero
  have hv := congrFun hzero (src e)
  simp [vertexUnit, hne e] at hv

omit [Fintype V] [DecidableEq E] [DecidableEq F] in
/-- It is enough to check projection on the actual face boundaries: every
closed edge chain is a linear combination of these genuine boundaries. -/
theorem projection_preserves_cycles_of_filling
    (part : E → Prop) [DecidablePred part] (src dst : E → V)
    (faces : F → E → ZMod 2)
    (hfill : ∀ c : E → ZMod 2,
      (Geometry.FiniteComplex.FiniteCycleFilling.incidence src dst).mulVecLin c=0 →
      ∃ coeff : F → ZMod 2, (∑ f, coeff f • faces f)=c)
    (hfaces : ∀ f,
      (Geometry.FiniteComplex.FiniteCycleFilling.incidence src dst).mulVecLin (project part (faces f))=0) :
    ∀ c : E → ZMod 2,
      (Geometry.FiniteComplex.FiniteCycleFilling.incidence src dst).mulVecLin c=0 →
      (Geometry.FiniteComplex.FiniteCycleFilling.incidence src dst).mulVecLin (project part c)=0 := by
  intro c hc
  obtain ⟨coeff,hcoeff⟩ := hfill c hc
  rw [← hcoeff]
  simp only [map_sum,LinearMap.map_smul,hfaces,smul_zero,
    Finset.sum_const_zero]

omit [Fintype V] [DecidableEq F] in
/-- The complete inner-edge theorem, stated independently of topology.
The first hypothesis is supplied by the II-only filling theorem; the
second says that an III face either belongs to the retained filled disk or
does not use any of its edges. -/
theorem all_edges_of_connected_filled_subdisk
    (part : E → Prop) [DecidablePred part] (src dst : E → V)
    (hne : ∀ e, src e ≠ dst e) (faces : F → E → ZMod 2)
    (hclosed : ∀ f, (Geometry.FiniteComplex.FiniteCycleFilling.incidence src dst).mulVecLin (faces f)=0)
    (hfill : ∀ c : E → ZMod 2,
      (Geometry.FiniteComplex.FiniteCycleFilling.incidence src dst).mulVecLin c=0 →
      ∃ coeff : F → ZMod 2, (∑ f, coeff f • faces f)=c)
    (hface_parts : ∀ f, project part (faces f)=faces f ∨ project part (faces f)=0)
    (hconnected : (edgeGraph part src dst).Connected) : ∀ e, part e := by
  apply edge_saturation part src dst hne hconnected
  apply projection_preserves_cycles_of_filling part src dst faces hfill
  intro f
  rcases hface_parts f with h | h
  · rw [h]
    exact hclosed f
  · rw [h,LinearMap.map_zero]

end
end DiskCovering.N18.Lower.Classification.InnerDiskChains
