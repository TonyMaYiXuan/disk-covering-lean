module

public import DiskCovering.N20.Lower.Classification.NormalForms.CappedWord
public import DiskCovering.N20.Lower.Classification.NormalForms.ActualCapChains

@[expose] public section

/-! Construct the actual cap word in every inner fan.  The original
mixed-face order, its explicit inner reversal, its unique cut, and every
original BBB cap face are kept in the construction. -/

namespace DiskCovering.N20.Lower.Classification.NormalForms.FanAssembly
open Geometry.Basic (length)

open Geometry.UnitDiskVoronoi DiskCovering.N20.Lower.Classification.SupportedCycle DiskCovering.N20.Lower.Classification.NormalForms.MixedWord DiskCovering.N20.Lower.Classification.NormalForms.CappedWord DiskCovering.N20.Lower.Classification.NormalForms.ActualCaps
open Geometry.FiniteComplex.FiniteDirectedCycles DiskCovering.N20.Lower.Classification.CoreEnumeration
open scoped BigOperators
noncomputable section

variable {R : ℝ} {D : DiskCovering.N20.Lower.Classification.Data R}

structure Normalization (W : DiskCovering.N20.Lower.Classification.NormalForms.MixedWord.Order (D:=D)) (E : GuardedCycle D)
    (hRU : R ≤ radiusUpper) where
  reflected : Bool
  data : DiskCovering.N20.Lower.Classification.NormalForms.ForwardWord.Data W.count E.k
  word_eq : ∀ i,data.word i=if reflected then
    DiskCovering.N20.Lower.Classification.NormalForms.ForwardWord.reversal E.k (W.innerIndex E hRU i) else W.innerIndex E hRU i

theorem normalization_exists (W : DiskCovering.N20.Lower.Classification.NormalForms.MixedWord.Order (D:=D)) (E : GuardedCycle D)
    (hRU : R ≤ radiusUpper) : Nonempty (Normalization W E hRU) := by
  obtain ⟨reflected,data,h⟩ := DiskCovering.N20.Lower.Classification.NormalForms.ForwardWord.actual_exists W E hRU
  exact ⟨⟨reflected,data,h⟩⟩

namespace Normalization
open Geometry.Basic (length)

variable {W : DiskCovering.N20.Lower.Classification.NormalForms.MixedWord.Order (D:=D)} {E : GuardedCycle D} {hRU : R ≤ radiusUpper}
  (N : Normalization W E hRU)

def innerLabels : Fin E.k ≃ Fin E.k :=
  if N.reflected then DiskCovering.N20.Lower.Classification.NormalForms.ForwardWord.reversal E.k else Equiv.refl _

theorem word_label (i : Fin W.count) : N.data.word i=N.innerLabels (W.innerIndex E hRU i) := by
  rw [N.word_eq]
  cases h : N.reflected <;> simp [innerLabels,h]

theorem word_eq_iff (i j : Fin W.count) :
    N.data.word i=N.data.word j ↔ W.inner i=W.inner j := by
  rw [N.word_label,N.word_label]
  constructor
  · intro he
    have hi := N.innerLabels.injective he
    rw [←W.innerIndex_vertex E hRU i,←W.innerIndex_vertex E hRU j,hi]
  · intro he
    congr 1
    apply E.cycle.vertex_injective
    exact (W.innerIndex_vertex E hRU i).trans (he.trans (W.innerIndex_vertex E hRU j).symm)

def capCount (j : Fin E.k) : ℕ := DiskCovering.N20.Lower.Classification.NormalForms.WordRuns.runLength N.data.ordered j-1

def capPosition (j : Fin E.k) (t : Fin (N.capCount j)) : Fin W.count :=
  N.data.index (DiskCovering.N20.Lower.Classification.NormalForms.WordRuns.capIndex N.data.ordered N.data.ordered_monotone
    N.data.ordered_surjective j t)

def guardPosition (j : Fin E.k) : Fin W.count :=
  N.data.index (DiskCovering.N20.Lower.Classification.NormalForms.WordRuns.first N.data.ordered N.data.ordered_monotone
    N.data.ordered_surjective j)

theorem capPosition_outerStep (j : Fin E.k) (t : Fin (N.capCount j)) :
    OuterStep W (N.capPosition j t) := by
  apply (CappedWord.Order.outerStep_iff_inner_stays W hRU _).2
  apply (N.word_eq_iff _ _).1
  let i := DiskCovering.N20.Lower.Classification.NormalForms.WordRuns.capIndex N.data.ordered N.data.ordered_monotone
    N.data.ordered_surjective j t
  have hh := DiskCovering.N20.Lower.Classification.NormalForms.WordRuns.capIndex_labels N.data.ordered N.data.ordered_monotone
    N.data.ordered_surjective j t
  change N.data.word (W.next.symm (N.data.index i))=N.data.word (N.data.index i)
  rw [←N.data.previous_ordered]
  exact hh.2.trans hh.1.symm

theorem guardPosition_not_outerStep (j : Fin E.k) : ¬ OuterStep W (N.guardPosition j) := by
  intro ho
  have hi := (CappedWord.Order.outerStep_iff_inner_stays W hRU _).1 ho
  have he := (N.word_eq_iff _ _).2 hi
  let p := DiskCovering.N20.Lower.Classification.NormalForms.WordRuns.first N.data.ordered N.data.ordered_monotone N.data.ordered_surjective j
  have hp : N.data.ordered p=j := DiskCovering.N20.Lower.Classification.NormalForms.WordRuns.word_first _ _ _ _
  have hchange := (DiskCovering.N20.Lower.Classification.NormalForms.WordRuns.predecessor_changes_iff_first N.data.ordered
    N.data.ordered_monotone N.data.ordered_surjective
    (by have := E.k_lower; omega) p).2 (by rw [hp])
  apply hchange
  change N.data.word (N.data.index ((finRotate W.count).symm p))=N.data.word (N.data.index p)
  rw [N.data.previous_ordered]
  exact he

def capPositionEquiv : (Σ j : Fin E.k,Fin (N.capCount j)) ≃
    {i : Fin W.count // OuterStep W i} := by
  apply Equiv.ofBijective (fun jt => ⟨N.capPosition jt.1 jt.2,N.capPosition_outerStep jt.1 jt.2⟩)
  constructor
  · rintro ⟨j,t⟩ ⟨l,u⟩ he
    have hpos := N.data.index_injective (congrArg Subtype.val he)
    have hj : j=l := by
      have hh := congrArg N.data.ordered hpos
      rw [(DiskCovering.N20.Lower.Classification.NormalForms.WordRuns.capIndex_labels N.data.ordered N.data.ordered_monotone
        N.data.ordered_surjective j t).1,
        (DiskCovering.N20.Lower.Classification.NormalForms.WordRuns.capIndex_labels N.data.ordered N.data.ordered_monotone
        N.data.ordered_surjective l u).1] at hh
      exact hh
    subst l
    have ht := DiskCovering.N20.Lower.Classification.NormalForms.WordRuns.capIndex_injective N.data.ordered N.data.ordered_monotone
      N.data.ordered_surjective j hpos
    exact congrArg (Sigma.mk j) ht
  · intro i
    let p := N.data.indexEquiv.symm i.val
    have hindex : N.data.index p=i.val := N.data.indexEquiv.apply_symm_apply i.val
    rcases DiskCovering.N20.Lower.Classification.NormalForms.WordRuns.position_cases N.data.ordered N.data.ordered_monotone
      N.data.ordered_surjective p with hp | ⟨t,ht⟩
    · have he : N.guardPosition (N.data.ordered p)=i.val := by
        unfold guardPosition
        rw [←hp,hindex]
      exact False.elim ((N.guardPosition_not_outerStep (N.data.ordered p)) (he.symm ▸ i.property))
    · refine ⟨⟨N.data.ordered p,t⟩,?_⟩
      apply Subtype.ext
      change N.data.index (DiskCovering.N20.Lower.Classification.NormalForms.WordRuns.capIndex N.data.ordered N.data.ordered_monotone
        N.data.ordered_surjective (N.data.ordered p) t)=i.val
      rw [ht,hindex]

def capEquiv : (Σ j : Fin E.k,Fin (N.capCount j)) ≃ BBIFace D :=
  N.capPositionEquiv.trans (CappedWord.Order.bbiEquiv W hRU)

def fan (j : Fin E.k) : Fan := List.ofFn (fun t : Fin (N.capCount j) =>
  CappedWord.Order.capAt W hRU E (N.capPosition j t))

def fans : FanRow := List.ofFn N.fan

@[simp] theorem fan_length (j : Fin E.k) : (N.fan j).length=N.capCount j := by
  simp [fan]

@[simp] theorem fans_length : N.fans.length=E.k := by simp [fans]

@[simp] theorem fans_get (j : Fin E.k) :
    N.fans.get (Fin.cast N.fans_length.symm j)=N.fan j := by
  simp only [fans,List.get_ofFn]
  exact congrArg N.fan (Fin.ext rfl)

@[simp] theorem fan_get (j : Fin E.k) (t : Fin (N.capCount j)) :
    (N.fan j).get (Fin.cast (N.fan_length j).symm t)=
      CappedWord.Order.capAt W hRU E (N.capPosition j t) := by
  simp only [fan,List.get_ofFn]
  exact congrArg (fun u => CappedWord.Order.capAt W hRU E (N.capPosition j u)) (Fin.ext rfl)

theorem fanPresented_of_all (maximum : ℕ) (fan : Fan)
    (hall : ∀ cap ∈ fan,CapPresented maximum cap) : FanPresented maximum fan := by
  induction fan with
  | nil => exact .nil
  | cons cap fan ih => exact .cons (hall cap (by simp)) (ih (fun c hc => hall c (by simp [hc])))

theorem fan_presented (j : Fin E.k) : FanPresented (D.cycle.count-12) (N.fan j) := by
  apply fanPresented_of_all
  intro cap hcap
  obtain ⟨t,ht⟩ := List.mem_ofFn.mp hcap
  subst cap
  exact CappedWord.Order.capAt_presented W hRU E (N.capPosition j t)

theorem fans_presented : ∀ fan ∈ N.fans,FanPresented (D.cycle.count-12) fan := by
  intro fan hfan
  obtain ⟨j,hj⟩ := List.mem_ofFn.mp hfan
  subst fan
  exact N.fan_presented j

theorem weight_eq_sum (fan : Fan) : weight fan=(fan.map (fun c => c.removed+1)).sum := by
  induction fan with
  | nil => rfl
  | cons c fan ih => simp [weight,ih]

theorem rowWeight_eq_sum : rowWeight N.fans=
    ∑ jt : (Σ j : Fin E.k,Fin (N.capCount j)),
      ((record E hRU (N.capEquiv jt)).cap.removed+1) := by
  classical
  unfold rowWeight fans
  simp only [List.map_ofFn,List.sum_ofFn]
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro j _
  change weight (N.fan j)=_
  rw [weight_eq_sum,fan,List.map_ofFn,List.sum_ofFn]
  apply Finset.sum_congr rfl
  intro t _
  have hi := N.capPosition_outerStep j t
  change (CappedWord.Order.capAt W hRU E (N.capPosition j t)).removed+1=
    (record E hRU (CappedWord.Order.bbiAt W (N.capPosition j t) hi)).cap.removed+1
  simp only [CappedWord.Order.capAt,dite_eq_left hi,record]

/-- All original owner responsibility steps occur exactly once in the
assembled cap words. The equality uses the actual cap/BBI bijection. -/
theorem fullCycle : rowWeight N.fans=D.cycle.count := by
  classical
  rw [N.rowWeight_eq_sum]
  calc
    _ = ∑ f : BBIFace D,((record E hRU f).cap.removed+1) :=
      Equiv.sum_comp N.capEquiv (fun f => (record E hRU f).cap.removed+1)
    _ = D.cycle.count := records_full_weight E hRU

def guardFace (j : Fin E.k) : ActualFace D.prepared.center := (W.face (N.guardPosition j)).val

def rootFace (j : Fin E.k) (t : Fin (N.capCount j)) : ActualFace D.prepared.center :=
  (W.face (N.capPosition j t)).val

def capFaces (j : Fin E.k) (t : Fin (N.capCount j)) : Finset (ActualFace D.prepared.center) :=
  (shortRoot E hRU (N.capEquiv ⟨j,t⟩)).capFaces hRU

def actualFaces : Finset (ActualFace D.prepared.center) :=
  Finset.univ.image N.guardFace ∪
    Finset.univ.biUnion (fun j : Fin E.k =>
      Finset.univ.biUnion (fun t : Fin (N.capCount j) => insert (N.rootFace j t) (N.capFaces j t)))

theorem guard_mem_actualFaces (j : Fin E.k) : N.guardFace j ∈ N.actualFaces :=
  Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩)

theorem root_mem_actualFaces (j : Fin E.k) (t : Fin (N.capCount j)) :
    N.rootFace j t ∈ N.actualFaces :=
  Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,
    Finset.mem_biUnion.mpr ⟨t,Finset.mem_univ _,Finset.mem_insert_self _ _⟩⟩)

theorem cap_mem_actualFaces (j : Fin E.k) (t : Fin (N.capCount j))
    (f : ActualFace D.prepared.center) (hf : f ∈ N.capFaces j t) : f ∈ N.actualFaces :=
  Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,
    Finset.mem_biUnion.mpr ⟨t,Finset.mem_univ _,Finset.mem_insert_of_mem hf⟩⟩)

theorem mixed_mem_actualFaces (f : DiskCovering.N20.Lower.Classification.NormalForms.MixedFaces.Face D.prepared.center) : f.val ∈ N.actualFaces := by
  obtain ⟨i,hi⟩ := W.face.surjective f
  let p := N.data.indexEquiv.symm i
  have hp : N.data.index p=i := N.data.indexEquiv.apply_symm_apply i
  rcases DiskCovering.N20.Lower.Classification.NormalForms.WordRuns.position_cases N.data.ordered N.data.ordered_monotone
    N.data.ordered_surjective p with hg | ⟨t,ht⟩
  · have he : N.guardFace (N.data.ordered p)=f.val := by
      unfold guardFace guardPosition
      rw [←hg,hp,hi]
    rw [←he]
    exact N.guard_mem_actualFaces _
  · have he : N.rootFace (N.data.ordered p) t=f.val := by
      unfold rootFace capPosition
      rw [ht,hp,hi]
    rw [←he]
    exact N.root_mem_actualFaces _ _

theorem cap_family_mem_actualFaces (f : BBIFace D) (g : ActualFace D.prepared.center)
    (hg : g ∈ (shortRoot E hRU f).capFaces hRU) : g ∈ N.actualFaces := by
  obtain ⟨⟨j,t⟩,hjt⟩ := N.capEquiv.surjective f
  apply N.cap_mem_actualFaces j t g
  change g ∈ (shortRoot E hRU (N.capEquiv ⟨j,t⟩)).capFaces hRU
  rwa [hjt]

/-- Complete original-face identity, before translating any label to a
finite catalogue index.  This includes every original BBB cap diagonal. -/
theorem all_actual_faces : (Finset.univ : Finset (ActualFace D.prepared.center))=
    E.filling ∪ N.actualFaces := by
  classical
  apply Finset.Subset.antisymm
  · intro f hf
    rw [actual_faces_partition E hRU] at hf
    rcases Finset.mem_union.mp hf with hf | hf
    · rcases Finset.mem_union.mp hf with hf | hf
      · exact Finset.mem_union_left _ hf
      · exact Finset.mem_union_right _ (N.mixed_mem_actualFaces ⟨f,(Finset.mem_filter.mp hf).2⟩)
    · obtain ⟨g,_,hg⟩ := Finset.mem_biUnion.mp hf
      exact Finset.mem_union_right _ (N.cap_family_mem_actualFaces g f hg)
  · exact Finset.subset_univ _

/-- Every original BII guard is exactly the first face of one run. -/
theorem original_guard_is_run_guard (q : Fin E.k) : ∃ j : Fin E.k,N.guardFace j=E.face q := by
  obtain ⟨i,hi⟩ := W.face.surjective (DiskCovering.N20.Lower.Classification.NormalForms.MixedFaces.guardFace E q)
  have hface : (W.face i).val=E.face q := congrArg Subtype.val hi
  have hm := W.endpoint_members i
  have hp := MixedWord.Order.guard_outer_member E q (W.outer (W.next.symm i))
    (hface ▸ hm.1) (W.endpoints (W.next.symm i)).2.1
  have hc := MixedWord.Order.guard_outer_member E q (W.outer i)
    (hface ▸ hm.2.2.1) (W.endpoints i).2.1
  have hnot : ¬ OuterStep W i := fun hn => hn (hp.trans hc.symm)
  let p := N.data.indexEquiv.symm i
  have hindex : N.data.index p=i := N.data.indexEquiv.apply_symm_apply i
  rcases DiskCovering.N20.Lower.Classification.NormalForms.WordRuns.position_cases N.data.ordered N.data.ordered_monotone
    N.data.ordered_surjective p with hg | ⟨t,ht⟩
  · refine ⟨N.data.ordered p,?_⟩
    unfold guardFace guardPosition
    rw [←hg,hindex,hface]
  · have he : N.capPosition (N.data.ordered p) t=i := by
      unfold capPosition
      rw [ht,hindex]
    exact False.elim (hnot (he ▸ N.capPosition_outerStep _ _))

end Normalization
end
end DiskCovering.N20.Lower.Classification.NormalForms.FanAssembly
