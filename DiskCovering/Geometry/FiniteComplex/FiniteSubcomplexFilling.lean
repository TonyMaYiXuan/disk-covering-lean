module

public import DiskCovering.Geometry.FiniteComplex.FiniteCycleFilling

@[expose] public section

/-! Euler equality for a vertex/edge/face restriction whose cycles fill
inside the restriction.  The proof uses dimensions of the actual F₂ chain
spaces, so it does not need a separate deletion-to-a-tree construction.
-/

namespace DiskCovering.Geometry.FiniteComplex.FiniteCycleFilling

open scoped BigOperators

noncomputable section

variable {V E F : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] [Fintype F] [DecidableEq F]

/-- A finite sum over a predicate subtype, retaining the original labels. -/
theorem sum_predicate {A K : Type*} [Fintype A] [DecidableEq A]
    [AddCommMonoid K] (p : A → Prop) [DecidablePred p] (f : A → K) :
    (∑ a : {a // p a}, f a.val) = ∑ a ∈ Finset.univ.filter p, f a := by
  classical
  simpa only [Finset.subtype_univ] using
    (Finset.sum_subtype_eq_sum_filter (s := Finset.univ) (p := p) f)

theorem sum_predicate_of_zero {A K : Type*} [Fintype A] [DecidableEq A]
    [AddCommMonoid K] (p : A → Prop) [DecidablePred p] (f : A → K)
    (hz : ∀ a, ¬ p a → f a = 0) :
    (∑ a : {a // p a}, f a.val) = ∑ a, f a := by
  rw [sum_predicate,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro a _
  by_cases ha : p a
  · simp [ha]
  · simp [ha,hz a ha]

def extendChain (p : E → Prop) [DecidablePred p]
    (x : {e // p e} → ZMod 2) : E → ZMod 2 :=
  fun e => if h : p e then x ⟨e,h⟩ else 0

def restrictedSrc (src dst : E → V) (pv : V → Prop) (pe : E → Prop)
    (hends : ∀ e, pe e → pv (src e) ∧ pv (dst e)) (e : {e // pe e}) : {v // pv v} :=
  ⟨src e.val,(hends e.val e.property).1⟩

def restrictedDst (src dst : E → V) (pv : V → Prop) (pe : E → Prop)
    (hends : ∀ e, pe e → pv (src e) ∧ pv (dst e)) (e : {e // pe e}) : {v // pv v} :=
  ⟨dst e.val,(hends e.val e.property).2⟩

omit [Fintype V] in
theorem restricted_incidence_apply
    (src dst : E → V) (pv : V → Prop) (pe : E → Prop)
    [DecidablePred pv] [DecidablePred pe]
    (hends : ∀ e, pe e → pv (src e) ∧ pv (dst e))
    (x : E → ZMod 2) (hx : ∀ e, ¬ pe e → x e = 0)
    (v : {v // pv v}) :
    ((incidence (restrictedSrc src dst pv pe hends)
      (restrictedDst src dst pv pe hends)).mulVecLin (fun e => x e.val)) v =
      ((incidence src dst).mulVecLin x) v.val := by
  simp only [Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct]
  have hsum := sum_predicate_of_zero pe
    (fun e => (incidence src dst v.val e) * x e)
    (fun e he => by rw [hx e he]; exact mul_zero _)
  convert hsum using 1
  apply Finset.sum_congr rfl
  intro e _
  simp only [incidence,restrictedSrc,restrictedDst,Subtype.ext_iff]

omit [Fintype V] in
theorem extendChain_closed
    (src dst : E → V) (pv : V → Prop) (pe : E → Prop)
    [DecidablePred pv] [DecidablePred pe]
    (hends : ∀ e, pe e → pv (src e) ∧ pv (dst e))
    (x : {e // pe e} → ZMod 2)
    (hx : (incidence (restrictedSrc src dst pv pe hends)
      (restrictedDst src dst pv pe hends)).mulVecLin x = 0) :
    (incidence src dst).mulVecLin (extendChain pe x) = 0 := by
  funext v
  by_cases hv : pv v
  · have heq := restricted_incidence_apply src dst pv pe hends (extendChain pe x)
      (fun e he => by simp [extendChain,he]) (⟨v,hv⟩ : {v // pv v})
    have hrestricted : (fun e : {e // pe e} => extendChain pe x e.val) = x := by
      funext e
      simp [extendChain,e.property]
    rw [hrestricted,hx] at heq
    exact heq.symm
  · simp only [Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct,Pi.zero_apply]
    apply Finset.sum_eq_zero
    intro e _
    by_cases he : pe e
    · have hs : v ≠ src e := fun h => hv (h.symm ▸ (hends e he).1)
      have hd : v ≠ dst e := fun h => hv (h.symm ▸ (hends e he).2)
      simp [incidence,hs,hd]
    · simp [extendChain,he]

/-- A connected actual subcomplex with independent closed face boundaries
has Euler characteristic one when every one of its cycles fills by those
same faces in the ambient complex. -/
theorem restricted_euler
    (src dst : E → V) (hne : ∀ e, src e ≠ dst e)
    (boundary : F → E → ZMod 2)
    (hindep : LinearIndependent (ZMod 2) boundary)
    (hclosed : ∀ f, (incidence src dst).mulVecLin (boundary f) = 0)
    (pv : V → Prop) (pe : E → Prop) (pf : F → Prop)
    [DecidablePred pv] [DecidablePred pe] [DecidablePred pf]
    [Nonempty {v // pv v}]
    (hends : ∀ e, pe e → pv (src e) ∧ pv (dst e))
    (hface : ∀ f, pf f → ∀ e, ¬ pe e → boundary f e = 0)
    (hconn : LabelConnected (restrictedSrc src dst pv pe hends)
      (restrictedDst src dst pv pe hends))
    (hfill : ∀ z : E → ZMod 2, (incidence src dst).mulVecLin z = 0 →
      (∀ e, ¬ pe e → z e = 0) →
      ∃ c : F → ZMod 2, (∑ f, c f • boundary f) = z ∧ ∀ f, ¬ pf f → c f = 0) :
    Fintype.card {f // pf f} + Fintype.card {v // pv v} =
      Fintype.card {e // pe e} + 1 := by
  classical
  let bs : {f // pf f} → {e // pe e} → ZMod 2 := fun f e => boundary f.val e.val
  let srcs := restrictedSrc src dst pv pe hends
  let dsts := restrictedDst src dst pv pe hends
  have hnes : ∀ e, srcs e ≠ dsts e := by
    intro e heq
    exact hne e.val (congrArg Subtype.val heq)
  have hind : LinearIndependent (ZMod 2) bs := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have ha : (∑ f : {f // pf f}, c f • boundary f.val) = 0 := by
      funext e
      by_cases he : pe e
      · have h := congrFun hc (⟨e,he⟩ : {e // pe e})
        simpa only [Finset.sum_apply,Pi.smul_apply,Pi.zero_apply,bs] using h
      · simp only [Finset.sum_apply,Pi.smul_apply,Pi.zero_apply]
        apply Finset.sum_eq_zero
        intro f _
        rw [hface f.val f.property e he,smul_zero]
    have hi := hindep.comp (fun f : {f // pf f} => f.val) Subtype.val_injective
    exact Fintype.linearIndependent_iff.mp hi c ha
  have hcl : ∀ f, (incidence srcs dsts).mulVecLin (bs f) = 0 := by
    intro f
    funext v
    have h := restricted_incidence_apply src dst pv pe hends (boundary f.val)
      (hface f.val f.property) v
    simpa only [hclosed f.val,Pi.zero_apply,srcs,dsts,bs] using h
  have hsurj : ∀ z : {e // pe e} → ZMod 2,
      (incidence srcs dsts).mulVecLin z = 0 →
      ∃ c : {f // pf f} → ZMod 2, (∑ f, c f • bs f) = z := by
    intro z hz
    have hzfull := extendChain_closed src dst pv pe hends z hz
    obtain ⟨c,hc,hcz⟩ := hfill (extendChain pe z) hzfull
      (fun e he => by simp [extendChain,he])
    refine ⟨fun f => c f.val,?_⟩
    funext e
    have h := congrFun hc e.val
    simp only [Finset.sum_apply,Pi.smul_apply] at h ⊢
    have hsum := sum_predicate_of_zero pf (fun f => c f • boundary f e.val)
      (fun f hf => by rw [hcz f hf,zero_smul])
    change (∑ f : {f // pf f}, c f.val • boundary f.val e.val) = z e
    rw [hsum]
    simpa [extendChain,e.property] using h
  let S := Submodule.span (ZMod 2) (Set.range bs)
  have hle : S ≤ LinearMap.ker (incidence srcs dsts).mulVecLin := by
    apply Submodule.span_le.mpr
    rintro _ ⟨f,rfl⟩
    exact LinearMap.mem_ker.mpr (hcl f)
  have hge : LinearMap.ker (incidence srcs dsts).mulVecLin ≤ S := by
    intro z hz
    obtain ⟨c,hc⟩ := hsurj z (LinearMap.mem_ker.mp hz)
    exact (Submodule.mem_span_range_iff_exists_fun (ZMod 2)).mpr ⟨c,hc⟩
  have hEq : S = LinearMap.ker (incidence srcs dsts).mulVecLin := le_antisymm hle hge
  have hdim : Module.finrank (ZMod 2) S = Fintype.card {f // pf f} :=
    finrank_span_eq_card hind
  have hcycle := incidence_cycle_finrank srcs dsts hnes hconn
  rw [← hEq,hdim] at hcycle
  exact hcycle

end
end DiskCovering.Geometry.FiniteComplex.FiniteCycleFilling
