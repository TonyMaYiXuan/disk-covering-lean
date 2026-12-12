module

public import DiskCovering.N20.Lower.Classification.NormalForms.ForwardWord
public import DiskCovering.N20.Lower.Classification.NormalForms.ActualCaps
public import DiskCovering.N20.Lower.Classification.NormalForms.WordRuns
public import DiskCovering.N20.Lower.Classification.NormalForms.ModelExpansion

@[expose] public section

/-! Attach the complete actual short cap to every outer step of the
literal mixed word.  The indexing equivalence below is onto all original
BBI faces, so no cap is dropped or counted twice. -/

namespace DiskCovering.N20.Lower.Classification.NormalForms.CappedWord
open Geometry.UnitDiskVoronoi (unitBoundaryCells)

open Geometry.UnitDiskVoronoi DiskCovering.N20.Lower.Classification.SupportedCycle DiskCovering.N20.Lower.Classification.NormalForms.MixedWord DiskCovering.N20.Lower.Classification.NormalForms.ActualCaps
open Geometry.FiniteComplex.FiniteDirectedCycles DiskCovering.N20.Lower.Classification.CoreEnumeration
noncomputable section

variable {R : ℝ} {D : DiskCovering.N20.Lower.Classification.Data R}

def OuterStep (W : DiskCovering.N20.Lower.Classification.NormalForms.MixedWord.Order (D:=D)) (i : Fin W.count) : Prop :=
  W.outer (W.next.symm i) ≠ W.outer i

def bbiMixed (f : BBIFace D) : DiskCovering.N20.Lower.Classification.NormalForms.MixedFaces.Face D.prepared.center := by
  refine ⟨f.val,?_,?_⟩
  · obtain ⟨a,b,v,hab,hv,hf⟩ := f.property
    refine ⟨D.cycle.owner a,?_,(D.cycle.owner_range _).2 ⟨a,rfl⟩⟩
    rw [hf]
    simp
  · obtain ⟨a,b,v,hab,hv,hf⟩ := f.property
    refine ⟨v,?_,hv⟩
    rw [hf]
    simp

theorem bbi_inner_unique (f : BBIFace D) (v w : Fin D.prepared.m)
    (hv : v ∈ f.val.val) (hw : w ∈ f.val.val)
    (hvi : v ∉ unitBoundaryCells D.prepared.center)
    (hwi : w ∉ unitBoundaryCells D.prepared.center) : v=w := by
  obtain ⟨a,b,z,hab,hz,hf⟩ := f.property
  have houta := (D.cycle.owner_range _).2 ⟨a,rfl⟩
  have houtb := (D.cycle.owner_range _).2 ⟨b,rfl⟩
  have one (v : Fin D.prepared.m) (hv : v ∈ f.val.val)
      (hvi : v ∉ unitBoundaryCells D.prepared.center) : v=z := by
    rw [hf] at hv
    simp only [Finset.mem_insert,Finset.mem_singleton] at hv
    rcases hv with he | he | he
    · exact False.elim (hvi (he.symm ▸ houta))
    · exact False.elim (hvi (he.symm ▸ houtb))
    · exact he
  exact (one v hv hvi).trans (one w hw hwi).symm

namespace Order
open Geometry.UnitDiskVoronoi (unitBoundaryCells)

variable (W : DiskCovering.N20.Lower.Classification.NormalForms.MixedWord.Order (D:=D)) (hRU : R ≤ radiusUpper)

def bbiAt (i : Fin W.count) (hi : OuterStep W i) : BBIFace D := by
  have hm := W.endpoint_members i
  refine ⟨(W.face i).val,W.outerIndex (W.next.symm i),W.outerIndex i,W.inner i,?_,
    (W.endpoints i).2.2,?_⟩
  · intro he
    exact hi (by rw [←W.outerIndex_owner,←W.outerIndex_owner,he])
  · rw [W.outerIndex_owner,W.outerIndex_owner]
    exact DiskCovering.N20.Lower.Classification.NormalForms.MixedWord.face_eq_three (W.face i).val _ _ _ hi
      (W.outer_ne_inner _ _) (W.outer_ne_inner _ _)
      hm.1 hm.2.2.1 hm.2.2.2

include hRU in
theorem outerStep_of_bbi (i : Fin W.count) (f : BBIFace D)
    (hf : (W.face i).val=f.val) : OuterStep W i := by
  have hm := W.endpoint_members i
  have hi : W.inner (W.next.symm i)=W.inner i :=
    bbi_inner_unique f _ _ (hf ▸ hm.2.1) (hf ▸ hm.2.2.2)
      (W.endpoints (W.next.symm i)).2.2 (W.endpoints i).2.2
  rcases W.change_one hRU i with h | h
  · exact False.elim (h.2 hi)
  · exact h.2

include hRU in
theorem outerStep_iff_inner_stays (i : Fin W.count) :
    OuterStep W i ↔ W.inner (W.next.symm i)=W.inner i := by
  rcases W.change_one hRU i with h | h
  · constructor
    · intro hn; exact False.elim (hn h.1)
    · intro he; exact False.elim (h.2 he)
  · exact ⟨fun _ => h.1,fun _ => h.2⟩

def bbiEquiv : {i : Fin W.count // OuterStep W i} ≃ BBIFace D := by
  apply Equiv.ofBijective (fun i => bbiAt W i.val i.property)
  constructor
  · intro i j he
    apply Subtype.ext
    apply W.face.injective
    apply Subtype.ext
    exact congrArg (fun f : BBIFace D => f.val) he
  · intro f
    obtain ⟨i,hi⟩ := W.face.surjective (bbiMixed f)
    have hf : (W.face i).val=f.val := congrArg Subtype.val hi
    refine ⟨⟨i,outerStep_of_bbi W hRU i f hf⟩,?_⟩
    exact Subtype.ext hf

theorem bbiAt_inner (E : GuardedCycle D) (i : Fin W.count) (hi : OuterStep W i) :
    (shortRoot E hRU (bbiAt W i hi)).inner=W.inner i := by
  let s := shortRoot E hRU (bbiAt W i hi)
  have hs : s.inner ∈ (bbiAt W i hi).val.val := by rw [s.face_eq]; simp
  exact bbi_inner_unique (bbiAt W i hi) _ _ hs (W.endpoint_members i).2.2.2
    s.inner_not_outer (W.endpoints i).2.2

/-- The short cap's positive original-owner orientation is one of the
two actual outer endpoint orders in the word. -/
theorem bbiAt_endpoints (E : GuardedCycle D) (i : Fin W.count) (hi : OuterStep W i) :
    let s := shortRoot E hRU (bbiAt W i hi)
    (s.start=W.outerIndex (W.next.symm i) ∧ s.finish=W.outerIndex i) ∨
    (s.start=W.outerIndex i ∧ s.finish=W.outerIndex (W.next.symm i)) := by
  let s := shortRoot E hRU (bbiAt W i hi)
  have hm := W.endpoint_members i
  have one (v : Fin D.prepared.m) (hv : v ∈ (bbiAt W i hi).val.val)
      (ho : v ∈ unitBoundaryCells D.prepared.center) :
      v=D.cycle.owner s.start ∨ v=D.cycle.owner s.finish := by
    rw [s.face_eq] at hv
    simp only [Finset.mem_insert,Finset.mem_singleton] at hv
    rcases hv with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact False.elim (s.inner_not_outer (h ▸ ho))
  have hp := one _ hm.1 (W.endpoints (W.next.symm i)).2.1
  have hq := one _ hm.2.2.1 (W.endpoints i).2.1
  rcases hp with hp | hp <;> rcases hq with hq | hq
  · exact False.elim (hi (hp.trans hq.symm))
  · left
    constructor
    · apply D.cycle.owner_injective; rw [W.outerIndex_owner]; exact hp.symm
    · apply D.cycle.owner_injective; rw [W.outerIndex_owner]; exact hq.symm
  · right
    constructor
    · apply D.cycle.owner_injective; rw [W.outerIndex_owner]; exact hq.symm
    · apply D.cycle.owner_injective; rw [W.outerIndex_owner]; exact hp.symm
  · exact False.elim (hi (hp.trans hq.symm))

def capAt (E : GuardedCycle D) (i : Fin W.count) : Cap := by
  classical
  exact if hi : OuterStep W i then (shortRoot E hRU (bbiAt W i hi)).localCap hRU
    else DiskCovering.N20.Lower.Classification.NormalForms.SmallCapFilling.emptyCap

theorem capAt_presented (E : GuardedCycle D) (i : Fin W.count) :
    CapPresented (D.cycle.count-12) (capAt W hRU E i) := by
  classical
  unfold capAt
  split_ifs with hi
  · exact (shortRoot E hRU (bbiAt W i hi)).localCap_presented E hRU
  · exact DiskCovering.N20.Lower.Classification.NormalForms.SmallCapFilling.emptyCap_presented _

theorem capAt_span (E : GuardedCycle D) (i : Fin W.count) (hi : OuterStep W i) :
    (capAt W hRU E i).removed+1=(shortRoot E hRU (bbiAt W i hi)).span := by
  rw [capAt,dite_eq_left hi,(shortRoot E hRU (bbiAt W i hi)).localCap_removed]
  have hp := (shortRoot E hRU (bbiAt W i hi)).span_pos
  omega

end Order
end
end DiskCovering.N20.Lower.Classification.NormalForms.CappedWord

namespace DiskCovering.N20.Lower.Classification.NormalForms.MixedWord.Order

/- Field-notation aliases keep consumers on the actual `MixedWord.Order`
type while the cap implementation remains in its own namespace. -/
export CappedWord.Order (bbiAt outerStep_of_bbi outerStep_iff_inner_stays bbiEquiv bbiAt_inner bbiAt_endpoints capAt capAt_presented capAt_span)

end DiskCovering.N20.Lower.Classification.NormalForms.MixedWord.Order
