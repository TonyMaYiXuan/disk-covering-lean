module

public import DiskCovering.N20.Lower.Classification.SupportedCycle.InnerFilling

@[expose] public section

/-! No extra actual II edge can lie outside the complete III disk.  A path
through the disk plus the putative extra edge is a closed F₂ chain supported
only on inner labels.  Its unique actual face filling is therefore all III;
the complete III table cannot supply the allegedly missing edge coefficient.
This uses neither a Jordan-curve premise nor a triangle-completion heuristic.
-/

namespace DiskCovering.N20.Lower.Classification.NormalForms.InnerEdgeClosure
open Geometry.Basic (PreparedCover)
open Geometry.UnitDiskVoronoi (unitBoundaryCells)

open Geometry.UnitDiskVoronoi DiskCovering.N20.Lower.Classification.SupportedCycle Geometry.FiniteComplex.FiniteLinkEuler Geometry.FiniteComplex.FiniteCycleFilling
open scoped BigOperators Classical
noncomputable section

def graph {m : ℕ} {centers : Fin m → Point} (S : Finset (ActualFace centers)) :
    SimpleGraph (Fin m) where
  Adj a b := a ≠ b ∧ ∃ f ∈ S,a ∈ f.val ∧ b ∈ f.val
  symm := ⟨by
    rintro a b ⟨hab,f,hf,ha,hb⟩
    exact ⟨hab.symm,f,hf,hb,ha⟩⟩
  loopless := ⟨by intro a h; exact h.1 rfl⟩

def single {m : ℕ} {centers : Fin m → Point} (edge : ActualEdge centers) :
    ActualEdge centers → ZMod 2 := fun e => if e=edge then 1 else 0

def ends {m : ℕ} (a b : Fin m) : Fin m → ZMod 2 :=
  fun v => (if v=a then 1 else 0)+(if v=b then 1 else 0)

theorem add_self_two (x : ZMod 2) : x+x=0 := by
  calc
    x+x=x+ -x := congrArg (x+·) (ZMod.neg_eq_self_mod_two x).symm
    _=0 := add_neg_cancel x

theorem single_boundary {m : ℕ} {centers : Fin m → Point} (edge : ActualEdge centers) :
    (incidence (@actualEdgeSrc m centers) (@actualEdgeDst m centers)).mulVecLin (single edge)=
      ends (actualEdgeSrc edge) (actualEdgeDst edge) := by
  classical
  funext v
  simp only [Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct,single,mul_ite,mul_one,mul_zero]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  have hne := actualEdge_ne edge
  by_cases ha : v=actualEdgeSrc edge <;> by_cases hb : v=actualEdgeDst edge
  · exact False.elim (hne (ha.symm.trans hb))
  · simp [incidence,ends,ha,hne]
  · simp [incidence,ends,hb,hne.symm]
  · simp [incidence,ends,ha,hb]

theorem ends_of_pair {m : ℕ} {centers : Fin m → Point} (edge : ActualEdge centers)
    (a b : Fin m) (h : edge.val=s(a,b)) :
    ends (actualEdgeSrc edge) (actualEdgeDst edge)=ends a b := by
  have he := (actualEdge_endpoints edge).trans h
  rcases Sym2.eq_iff.mp he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · rfl
  · funext v
    exact add_comm _ _

def Supported {m : ℕ} {centers : Fin m → Point} (S : Finset (ActualFace centers))
    (chain : ActualEdge centers → ZMod 2) : Prop :=
  ∀ e,chain e ≠ 0 → ∃ f ∈ S,e.val ∈ f.linkTriangle.edges

theorem chain_of_reachable {N : ℕ} {r : ℝ} (C : PreparedCover N r)
    (S : Finset (ActualFace C.center)) {a b : Fin C.m}
    (hpath : (graph S).Reachable a b) :
    ∃ chain : ActualEdge C.center → ZMod 2,
      (incidence (@actualEdgeSrc C.m C.center)
        (@actualEdgeDst C.m C.center)).mulVecLin chain=ends a b ∧ Supported S chain := by
  classical
  rw [SimpleGraph.reachable_iff_reflTransGen] at hpath
  induction hpath with
  | refl =>
    refine ⟨0,?_,?_⟩
    · rw [map_zero]
      funext v
      dsimp [ends]
      by_cases hv : v=a <;> simp only [hv, ite_true, ite_false, zero_add]
      exact (add_self_two (1 : ZMod 2)).symm
    · intro e he
      exact False.elim (he rfl)
  | @tail b c path hadj ih =>
    obtain ⟨old,hboundary,hsupport⟩ := ih
    obtain ⟨hbc,f,hf,hbf,hcf⟩ := hadj
    let e := edgeOfFacePair C f b c hbc hbf hcf
    have he : e.val=s(b,c) := rfl
    have hsingle : (incidence (@actualEdgeSrc C.m C.center)
        (@actualEdgeDst C.m C.center)).mulVecLin (single e)=ends b c :=
      (single_boundary e).trans (ends_of_pair e b c he)
    refine ⟨old+single e,?_,?_⟩
    · rw [map_add,hboundary,hsingle]
      funext v
      change ends a b v+ends b c v=ends a c v
      dsimp [ends]
      have hz := add_self_two (if v=b then 1 else 0)
      linear_combination hz
    · intro edge hnonzero
      by_cases hold : old edge=0
      · have hnew : single e edge ≠ 0 := by
          intro hz
          exact hnonzero (by simp [hold,hz])
        have heq : edge=e := by
          by_contra h
          exact hnew (by simp [single,h])
        subst edge
        exact ⟨f,hf,(f.linkTriangle_edge b c).2 ⟨hbc,hbf,hcf⟩⟩
      · exact hsupport edge hold

theorem supported_zero_at_outer {m : ℕ} {centers : Fin m → Point}
    (S : Finset (ActualFace centers)) (chain : ActualEdge centers → ZMod 2)
    (hs : Supported S chain)
    (hinner : ∀ f ∈ S,∀ v ∈ f.val,v ∉ unitBoundaryCells centers)
    (edge : ActualEdge centers) (v : Fin m) (hv : v ∈ edge.val)
    (houter : v ∈ unitBoundaryCells centers) : chain edge=0 := by
  by_contra hn
  obtain ⟨f,hf,he⟩ := hs edge hn
  have hmem := f.linkTriangle.edge_endpoint_mem he hv
  rw [f.linkTriangle_vertices] at hmem
  exact hinner f hf v hmem houter

/-- A complete actual III family containing an inner edge path also
contains every actual edge joining its two path endpoints. -/
theorem actual_inner_edge_in_complete_filling {R : ℝ} (D : Data R)
    (hRU : R ≤ radiusUpper) (S : Finset (ActualFace D.prepared.center))
    (hinner : ∀ f ∈ S,∀ v ∈ f.val,v ∉ unitBoundaryCells D.prepared.center)
    (hcomplete : ∀ f : ActualFace D.prepared.center,
      (∀ v ∈ f.val,v ∉ unitBoundaryCells D.prepared.center) → f ∈ S)
    (edge : ActualEdge D.prepared.center)
    (hsrc : actualEdgeSrc edge ∉ unitBoundaryCells D.prepared.center)
    (hdst : actualEdgeDst edge ∉ unitBoundaryCells D.prepared.center)
    (hpath : (graph S).Reachable (actualEdgeSrc edge) (actualEdgeDst edge)) :
    ∃ f ∈ S,edge.val ∈ f.linkTriangle.edges := by
  classical
  by_contra hmissing
  obtain ⟨path,hpathBoundary,hpathSupport⟩ :=
    chain_of_reachable D.prepared.toPreparedCover S hpath
  have hpathZero : path edge=0 := by
    by_contra hn
    exact hmissing (hpathSupport edge hn)
  let cycle := path+single edge
  have hclosed : (incidence (@actualEdgeSrc D.prepared.m D.prepared.center)
      (@actualEdgeDst D.prepared.m D.prepared.center)).mulVecLin cycle=0 := by
    unfold cycle
    rw [map_add,hpathBoundary,single_boundary]
    funext v
    exact add_self_two _
  obtain ⟨coeff,hfill,_⟩ := actual_cycle_existsUnique_filling D.prepared.toPreparedCover cycle hclosed
  have hzero : ∀ e : ActualEdge D.prepared.center,∀ v : Fin D.prepared.m,
      v ∈ e.val → v ∈ unitBoundaryCells D.prepared.center → cycle e=0 := by
    intro e v hv houter
    have hp := supported_zero_at_outer S path hpathSupport hinner e v hv houter
    have hne : e ≠ edge := by
      intro heq
      subst e
      rcases (actualEdge_mem edge v).2 hv with he | he
      · exact hsrc (he ▸ houter)
      · exact hdst (he ▸ houter)
    simp [cycle,hp,single,hne]
  have hsub : selectedFilling coeff ⊆ S := by
    intro f hf
    exact hcomplete f (selectedFilling_all_inner D hRU coeff cycle hfill hzero hf)
  have heq := congrFun ((selectedFilling_boundary coeff).trans hfill) edge
  have hleft : (∑ f ∈ selectedFilling coeff,actualEdgeFaceBoundary f edge)=0 := by
    apply Finset.sum_eq_zero
    intro f hf
    have hn : edge.val ∉ f.linkTriangle.edges := fun he => hmissing ⟨f,hsub hf,he⟩
    simp [actualEdgeFaceBoundary,hn]
  have hcycle : cycle edge=1 := by simp [cycle,hpathZero,single]
  simp only [Finset.sum_apply,hleft,hcycle,zero_ne_one] at heq

end
end DiskCovering.N20.Lower.Classification.NormalForms.InnerEdgeClosure
