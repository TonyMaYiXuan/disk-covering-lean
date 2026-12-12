module

public import DiskCovering.N20.Lower.Classification.NormalForms.FanAssembly
public import DiskCovering.N20.Lower.Classification.NormalForms.OuterOrientation
public import DiskCovering.N20.Lower.Classification.SupportedCycle.CycleLabels
public import DiskCovering.N20.Lower.Classification.NormalForms.FanPositions

@[expose] public section

/-! The actual fan word and the complete literal finite face model have
the same faces under one site bijection.  Core faces, BII guards, BBI roots,
and every BBB cap face are all transported through that same bijection. -/

namespace DiskCovering.N20.Lower.Classification.NormalForms.FanAssembly.Normalization
open Geometry.Basic (length)

open Geometry.UnitDiskVoronoi DiskCovering.N20.Lower.Classification.SupportedCycle DiskCovering.N20.Lower.Classification.NormalForms.MixedWord DiskCovering.N20.Lower.Classification.NormalForms.CappedWord DiskCovering.N20.Lower.Classification.NormalForms.ActualCaps
open Geometry.FiniteComplex.FiniteDirectedCycles DiskCovering.N20.Lower.Classification.CoreEnumeration
open scoped BigOperators
noncomputable section

variable {R : ℝ} {D : DiskCovering.N20.Lower.Classification.Data R}
  {W : DiskCovering.N20.Lower.Classification.NormalForms.MixedWord.Order (D:=D)} {E : GuardedCycle D} {hRU : R ≤ radiusUpper}
  (N : Normalization W E hRU)

def outerStart : Fin D.cycle.count := W.outerIndex N.data.start

def labels : Fin D.prepared.m ≃ Fin 20 := E.cycleLabels hRU N.outerStart N.reflected

def label (v : Fin D.prepared.m) : ℕ := (N.labels v).val

def labelFace (f : ActualFace D.prepared.center) : DiskCovering.N20.Lower.Classification.CoreEnumeration.Face := f.val.image N.label

def parameter : Parameter := ⟨E.cycleCore N.reflected,N.fans⟩

@[simp] theorem parameter_core : N.parameter.core=E.cycleCore N.reflected := rfl
@[simp] theorem parameter_fans : N.parameter.fans=N.fans := rfl

@[simp] theorem labels_owner (i : Fin D.cycle.count) :
    N.label (D.cycle.owner i)=(E.cycleOwners N.outerStart i).val :=
  E.cycleLabels_owner hRU N.outerStart N.reflected i

theorem label_outer (i : Fin W.count) :
    N.label (W.outer i)=(E.cycleOwners N.outerStart (W.outerIndex i)).val := by
  rw [←W.outerIndex_owner i,N.labels_owner]

theorem label_inner (i : Fin W.count) :
    N.label (W.inner i)=D.cycle.count+(N.data.word i).val := by
  rw [←W.innerIndex_vertex E hRU i]
  change (E.cycleLabels hRU N.outerStart N.reflected
    (E.vertex (W.innerIndex E hRU i))).val=D.cycle.count+(N.data.word i).val
  rw [E.cycleLabels_cycle,N.word_eq]
  cases N.reflected <;> simp [DiskCovering.N20.Lower.Classification.NormalForms.ForwardWord.reversal]

theorem owners_iterate (i : Fin D.cycle.count) : ∀ t : ℕ,
    E.cycleOwners N.outerStart ((finRotate D.cycle.count)^[t] i)=
      (finRotate D.cycle.count)^[t] (E.cycleOwners N.outerStart i) := by
  intro t
  induction t with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply',E.cycleOwners_next,ih,Function.iterate_succ_apply']

theorem label_arcSite (i : Fin D.cycle.count) (t : ℕ) :
    N.label (arcSite i t)=((E.cycleOwners N.outerStart i).val+t)%D.cycle.count := by
  rw [arcSite,N.labels_owner]
  have hindex : arcIndex i t=(finRotate D.cycle.count)^[t] i := by
    apply Fin.ext
    rw [finRotate_iterate_val]
    rfl
  rw [hindex,N.owners_iterate,finRotate_iterate_val]

theorem previous_val {k : ℕ} (j : Fin k) :
    ((finRotate k).symm j).val=(j.val+k-1)%k := by
  have hk : 0<k := Nat.zero_lt_of_lt j.isLt
  by_cases hj : j.val=0
  · rw [DiskCovering.N20.Lower.Classification.NormalForms.WordRuns.previous_of_zero j hj]
    simp only [hj,zero_add]
    rw [Nat.mod_eq_of_lt (by omega)]
  · rw [DiskCovering.N20.Lower.Classification.NormalForms.WordRuns.previous_of_pos j (by omega)]
    have he : j.val+k-1=(j.val-1)+k := by omega
    rw [he,Nat.add_mod_right,Nat.mod_eq_of_lt (by have := j.isLt; omega)]

theorem guard_labels (hForward : DiskCovering.N20.Lower.Classification.NormalForms.OuterOrientation.Forward W E hRU) (j : Fin E.k) :
    N.labelFace (N.guardFace j)=
      triangle (rowStart N.fans j.val%D.cycle.count)
        (D.cycle.count+(j.val+E.k-1)%E.k) (D.cycle.count+j.val) := by
  classical
  let i := N.guardPosition j
  have hm := W.endpoint_members i
  have hstep := W.change_one hRU i
  have hout : W.outer (W.next.symm i)=W.outer i := by
    by_contra hn
    exact N.guardPosition_not_outerStep j hn
  have hin : W.inner (W.next.symm i) ≠ W.inner i := by
    rcases hstep with h | h
    · exact h.2
    · exact False.elim (h.2 hout)
  have hf : (N.guardFace j).val={W.outer i,W.inner (W.next.symm i),W.inner i} :=
    DiskCovering.N20.Lower.Classification.NormalForms.MixedWord.face_eq_three (W.face i).val _ _ _
      (W.outer_ne_inner _ _) (W.outer_ne_inner _ _) hin
      hm.2.2.1 hm.2.1 hm.2.2.2
  have hcurrent : N.data.word i=j := DiskCovering.N20.Lower.Classification.NormalForms.WordRuns.word_first N.data.ordered
    N.data.ordered_monotone N.data.ordered_surjective j
  have hprevious : N.data.word (W.next.symm i)=(finRotate E.k).symm j := by
    change N.data.word (W.next.symm (N.data.index
      (DiskCovering.N20.Lower.Classification.NormalForms.WordRuns.first N.data.ordered N.data.ordered_monotone N.data.ordered_surjective j)))=_
    rw [←N.data.previous_ordered]
    exact DiskCovering.N20.Lower.Classification.NormalForms.WordRuns.word_first_predecessor N.data.ordered N.data.ordered_monotone
      N.data.ordered_surjective j
  have ho := DiskCovering.N20.Lower.Classification.NormalForms.FanPositions.guard_position_value N hForward j
  unfold labelFace
  rw [hf]
  simp only [Finset.image_insert,Finset.image_singleton,N.label_outer,N.label_inner,
    hcurrent,hprevious,previous_val]
  change triangle ((E.cycleOwners N.outerStart (W.outerIndex i)).val)
    (D.cycle.count+(j.val+E.k-1)%E.k) (D.cycle.count+j.val)=_
  change (E.cycleOwners N.outerStart (W.outerIndex i)).val=
    rowStart N.fans j.val%D.cycle.count at ho
  rw [ho]

theorem root_labels (hForward : DiskCovering.N20.Lower.Classification.NormalForms.OuterOrientation.Forward W E hRU)
    (j : Fin E.k) (t : Fin (N.capCount j)) :
    N.labelFace (N.rootFace j t)=
      triangle ((rowStart N.fans j.val+capStart (N.fan j) t.val)%D.cycle.count)
        ((rowStart N.fans j.val+capStart (N.fan j) t.val+
          (CappedWord.Order.capAt W hRU E (N.capPosition j t)).removed+1)%D.cycle.count)
        (D.cycle.count+j.val) := by
  classical
  let i := N.capPosition j t
  have hi := N.capPosition_outerStep j t
  have hm := W.endpoint_members i
  have hf : (N.rootFace j t).val={W.outer (W.next.symm i),W.outer i,W.inner i} :=
    DiskCovering.N20.Lower.Classification.NormalForms.MixedWord.face_eq_three (W.face i).val _ _ _ hi
      (W.outer_ne_inner _ _) (W.outer_ne_inner _ _)
      hm.1 hm.2.2.1 hm.2.2.2
  have hcurrent : N.data.word i=j :=
    (DiskCovering.N20.Lower.Classification.NormalForms.WordRuns.capIndex_labels N.data.ordered N.data.ordered_monotone N.data.ordered_surjective j t).1
  have hs := DiskCovering.N20.Lower.Classification.NormalForms.FanPositions.cap_position_start N hForward j t
  have ht := DiskCovering.N20.Lower.Classification.NormalForms.FanPositions.cap_position_finish N hForward j t
  unfold labelFace
  rw [hf]
  simp only [Finset.image_insert,Finset.image_singleton,N.label_outer,N.label_inner,hcurrent]
  change triangle ((E.cycleOwners N.outerStart (W.outerIndex (W.next.symm i))).val)
    ((E.cycleOwners N.outerStart (W.outerIndex i)).val) (D.cycle.count+j.val)=_
  change (E.cycleOwners N.outerStart (W.outerIndex (W.next.symm i))).val=_ at hs
  change (E.cycleOwners N.outerStart (W.outerIndex i)).val=_ at ht
  rw [hs,ht]

/-- The complete local cap filling is transported point by point through
the same outer rotation, including its internal diagonal. -/
theorem cap_labels (hForward : DiskCovering.N20.Lower.Classification.NormalForms.OuterOrientation.Forward W E hRU)
    (j : Fin E.k) (t : Fin (N.capCount j)) :
    (N.capFaces j t).image N.labelFace=
      outerCap D.cycle.count (rowStart N.fans j.val+capStart (N.fan j) t.val)
        (CappedWord.Order.capAt W hRU E (N.capPosition j t)) := by
  classical
  let i := N.capPosition j t
  have hi := N.capPosition_outerStep j t
  let f := CappedWord.Order.bbiAt W i hi
  let s := shortRoot E hRU f
  have hcap : N.capEquiv ⟨j,t⟩=f := rfl
  have hstart := (hForward i hi).1
  have hpos : (E.cycleOwners N.outerStart s.start).val=
      (rowStart N.fans j.val+capStart (N.fan j) t.val)%D.cycle.count := by
    rw [hstart]
    exact DiskCovering.N20.Lower.Classification.NormalForms.FanPositions.cap_position_start N hForward j t
  have hpoint (v : ℕ) : N.label (arcSite s.start v)=
      (rowStart N.fans j.val+capStart (N.fan j) t.val+v)%D.cycle.count := by
    rw [N.label_arcSite,hpos,Nat.mod_add_mod]
  have hb := congrArg
    (fun F : Finset (Finset (Fin D.prepared.m)) => F.image (fun q => q.image N.label))
    (s.localCap_binding E hRU)
  simp only [Finset.image_image,Function.comp_def,hpoint] at hb
  change (s.localCap hRU).filling.image
    (fun q => q.image (fun v => (rowStart N.fans j.val+capStart (N.fan j) t.val+v)%D.cycle.count))=
      (s.capFaces hRU).image N.labelFace at hb
  change ((shortRoot E hRU (N.capEquiv ⟨j,t⟩)).capFaces hRU).image N.labelFace=_
  rw [hcap]
  have hc : CappedWord.Order.capAt W hRU E i=s.localCap hRU := by
    rw [CappedWord.Order.capAt,dite_eq_left hi]
  rw [hc]
  exact hb.symm

theorem guard_label_mem_annulus (hForward : DiskCovering.N20.Lower.Classification.NormalForms.OuterOrientation.Forward W E hRU)
    (j : Fin E.k) : N.labelFace (N.guardFace j) ∈
      (annulusRun D.cycle.count E.k 0 0 N.fans).1 := by
  apply (annulusRun_mem _ _ _ _ _ _).2
  refine ⟨Fin.cast N.fans_length.symm j,Or.inl ?_⟩
  simpa only [Fin.val_cast,zero_add,add_zero] using N.guard_labels hForward j

private theorem get_eq_of_list_eq {xs ys : List Cap} (h : xs=ys)
    (i : Fin xs.length) (j : Fin ys.length) (hij : i.val=j.val) :
    xs.get i=ys.get j := by
  subst ys
  rw [Fin.ext hij]

theorem root_label_mem_annulus (hForward : DiskCovering.N20.Lower.Classification.NormalForms.OuterOrientation.Forward W E hRU)
    (j : Fin E.k) (t : Fin (N.capCount j)) : N.labelFace (N.rootFace j t) ∈
      (annulusRun D.cycle.count E.k 0 0 N.fans).1 := by
  apply (annulusRun_mem _ _ _ _ _ _).2
  let i := Fin.cast N.fans_length.symm j
  have hget : N.fans.get i=N.fan j := N.fans_get j
  let u : Fin (N.fans.get i).length :=
    Fin.cast ((N.fan_length j).symm.trans (congrArg List.length hget.symm)) t
  have hcap := (get_eq_of_list_eq hget u (Fin.cast (N.fan_length j).symm t) rfl).trans
    (N.fan_get j t)
  refine ⟨i,Or.inr ⟨u,Or.inl ?_⟩⟩
  rw [hcap,congrArg (fun fan => capStart fan u.val) hget]
  simpa only [i,u,Fin.val_cast,zero_add,add_zero] using N.root_labels hForward j t

theorem cap_label_mem_annulus (hForward : DiskCovering.N20.Lower.Classification.NormalForms.OuterOrientation.Forward W E hRU)
    (j : Fin E.k) (t : Fin (N.capCount j)) (f : ActualFace D.prepared.center)
    (hf : f ∈ N.capFaces j t) : N.labelFace f ∈
      (annulusRun D.cycle.count E.k 0 0 N.fans).1 := by
  apply (annulusRun_mem _ _ _ _ _ _).2
  let i := Fin.cast N.fans_length.symm j
  have hget : N.fans.get i=N.fan j := N.fans_get j
  let u : Fin (N.fans.get i).length :=
    Fin.cast ((N.fan_length j).symm.trans (congrArg List.length hget.symm)) t
  have hcap := (get_eq_of_list_eq hget u (Fin.cast (N.fan_length j).symm t) rfl).trans
    (N.fan_get j t)
  refine ⟨i,Or.inr ⟨u,Or.inr ?_⟩⟩
  rw [hcap,congrArg (fun fan => capStart fan u.val) hget]
  simp only [i,u,Fin.val_cast,zero_add]
  rw [←N.cap_labels hForward j t]
  exact Finset.mem_image.mpr ⟨f,hf,rfl⟩

theorem annulus_labels (hForward : DiskCovering.N20.Lower.Classification.NormalForms.OuterOrientation.Forward W E hRU) :
    N.actualFaces.image N.labelFace=(annulusRun D.cycle.count E.k 0 0 N.fans).1 := by
  classical
  apply Finset.Subset.antisymm
  · intro f hf
    obtain ⟨g,hg,rfl⟩ := Finset.mem_image.mp hf
    rcases Finset.mem_union.mp hg with hg | hg
    · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hg
      exact N.guard_label_mem_annulus hForward j
    · obtain ⟨j,_,hg⟩ := Finset.mem_biUnion.mp hg
      obtain ⟨t,_,hg⟩ := Finset.mem_biUnion.mp hg
      rcases Finset.mem_insert.mp hg with rfl | hg
      · exact N.root_label_mem_annulus hForward j t
      · exact N.cap_label_mem_annulus hForward j t g hg
  · intro f hf
    obtain ⟨i,hi⟩ := (annulusRun_mem D.cycle.count E.k 0 0 N.fans f).1 hf
    let j : Fin E.k := ⟨i.val,by rw [←N.fans_length]; exact i.isLt⟩
    have hget : N.fans.get i=N.fan j := by
      have he : i=Fin.cast N.fans_length.symm j := Fin.ext rfl
      rw [he,N.fans_get]
    rcases hi with hi | ⟨t,ht⟩
    · refine Finset.mem_image.mpr ⟨N.guardFace j,N.guard_mem_actualFaces j,?_⟩
      rw [N.guard_labels hForward j]
      simpa only [j,Fin.val_mk,zero_add,add_zero] using hi.symm
    · let u : Fin (N.capCount j) := ⟨t.val,
        t.isLt.trans_eq ((congrArg List.length hget).trans (N.fan_length j))⟩
      have hcap := (get_eq_of_list_eq hget t (Fin.cast (N.fan_length j).symm u) rfl).trans
        (N.fan_get j u)
      rcases ht with ht | ht
      · refine Finset.mem_image.mpr ⟨N.rootFace j u,N.root_mem_actualFaces j u,?_⟩
        rw [N.root_labels hForward j u]
        rw [hcap,congrArg (fun fan => capStart fan t.val) hget] at ht
        simpa only [j,u,Fin.val_mk,zero_add,add_zero] using ht.symm
      · have hmem : f ∈ (N.capFaces j u).image N.labelFace := by
          rw [N.cap_labels hForward j u]
          rw [hcap,congrArg (fun fan => capStart fan t.val) hget] at ht
          simpa only [j,u,Fin.val_mk,zero_add,add_zero] using ht
        obtain ⟨g,hg,hgf⟩ := Finset.mem_image.mp hmem
        exact Finset.mem_image.mpr ⟨g,N.cap_mem_actualFaces j u g hg,hgf⟩

theorem core_labels : E.filling.image N.labelFace=
    shiftCore D.cycle.count N.parameter.core := by
  rw [E.filling_eq_innerFaces hRU]
  exact E.cycleLabels_inner_faces hRU N.outerStart N.reflected

/-- Complete literal model identity under one actual twenty-site
bijection. All geometry and all original face witnesses are preserved.
The three position formulas used above are actual theorems, so this exit
has no supplied face identity, window success, or census premise. -/
theorem actual_model_eq (hForward : DiskCovering.N20.Lower.Classification.NormalForms.OuterOrientation.Forward W E hRU) :
    DiskCovering.N20.Lower.Classification.NormalForms.ActualModel.faces D N.labels=model D.cycle.count E.k N.parameter := by
  change (Finset.univ.image N.labelFace)=_
  rw [N.all_actual_faces,Finset.image_union,N.core_labels,N.annulus_labels hForward]
  rfl

end
end DiskCovering.N20.Lower.Classification.NormalForms.FanAssembly.Normalization
