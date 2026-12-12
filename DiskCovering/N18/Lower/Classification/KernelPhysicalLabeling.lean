module

public import DiskCovering.N18.Lower.Classification.CapFanLabeling
public import DiskCovering.N18.Lower.Classification.KernelRelabeling
meta import DiskCovering.N18.Lower.Classification.CapFanLabeling
meta import DiskCovering.N18.Lower.Classification.KernelRelabeling

@[expose] public section

/-! Canonicalize the actual inner labels before cutting the annulus.
The same III face family and the same physical circle are retained.  A
reflection changes the direction of the label cycle and is carried to the
outer-owner order by the subsequent annulus extraction. -/

namespace DiskCovering.N18.Lower.Classification
open scoped BigOperators
open Geometry.FiniteComplex.FiniteDirectedCycles

namespace SupportedCircle
noncomputable section

def reindex {R : ℝ} {P : StrictInput R} {k l : Nat}
    (C : SupportedCircle P k) (e : Fin l ≃ Fin k) : SupportedCircle P l where
  vertex := C.vertex ∘ e
  injective := C.injective.comp e.injective
  next := e.trans (C.next.trans e.symm)
  next_ne := by
    intro i hi
    apply C.next_ne (e i)
    have h := congrArg e hi
    simpa only [Equiv.trans_apply,Equiv.apply_symm_apply] using h
  connected := by
    intro i j
    obtain ⟨n,hn⟩ := C.connected (e i) (e j)
    refine ⟨n, e.injective ?_⟩
    have hc : ∀ n i,
        e (((e.trans (C.next.trans e.symm) : Equiv.Perm (Fin l)) : Fin l → Fin l)^[n] i) =
          (C.next : Fin k → Fin k)^[n] (e i) := by
      intro n
      induction n with
      | zero => intro i; rfl
      | succ n ih =>
          intro i
          rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
          simp only [Equiv.trans_apply,Equiv.apply_symm_apply]
          rw [ih]
    exact (hc n i).trans hn
  guard := C.guard ∘ e
  face := C.face ∘ e
  first_mem := fun i => C.first_mem (e i)
  second_mem := by intro i; simpa only [Function.comp_apply,Equiv.trans_apply,
      Equiv.apply_symm_apply] using C.second_mem (e i)
  owner_mem := fun i => C.owner_mem (e i)
  inner := fun i => C.inner (e i)
  covers_directions := by
    have hs := Equiv.sum_comp e (fun i => P.edgeShadow (C.vertex i) (C.vertex (C.next i)))
    simpa only [Function.comp_apply,Equiv.trans_apply,Equiv.apply_symm_apply,hs] using C.covers_directions

theorem reindex_rayCover {R : ℝ} {P : StrictInput R} {k l : Nat}
    (C : SupportedCircle P k) (e : Fin l ≃ Fin k) (hRay : C.RayCover) :
    (C.reindex e).RayCover := by
  intro q hq
  obtain ⟨i,t,s,ht0,ht1,hs,hpoint⟩ := hRay q hq
  refine ⟨e.symm i,t,s,ht0,ht1,hs,?_⟩
  simpa only [reindex,Function.comp_apply,Equiv.trans_apply,
    Equiv.apply_symm_apply] using hpoint

end
end SupportedCircle

namespace Census

def tableSets (fs : Faces) : Finset (Finset Nat) := fs.toFinset.image List.toFinset

theorem tableSets_faceCode (fs : Faces) : tableSets (faceCode fs) = tableSets fs := by
  ext s
  simp only [tableSets,Finset.mem_image,List.mem_toFinset,faceCode,List.mem_mergeSort,List.mem_map]
  constructor
  · rintro ⟨f,⟨g,hg,rfl⟩,hs⟩
    have he : (g.mergeSort (fun a b => decide (a≤b))).toFinset = g.toFinset := by
      ext i; simp only [List.mem_toFinset,List.mem_mergeSort]
    exact ⟨g,hg,he ▸ hs⟩
  · rintro ⟨g,hg,hg'⟩
    refine ⟨g.mergeSort (fun a b => decide (a≤b)),⟨g,hg,rfl⟩,?_⟩
    have he : (g.mergeSort (fun a b => decide (a≤b))).toFinset = g.toFinset := by
      ext i; simp only [List.mem_toFinset,List.mem_mergeSort]
    exact he.trans hg'

theorem tableSets_finiteFaceTable (s : Finset (Finset Nat)) :
    tableSets (finiteFaceTable s) = s := by
  rw [finiteFaceTable_eq,tableSets_faceCode]
  ext f
  simp only [tableSets,Finset.mem_image,List.mem_toFinset,List.mem_map,Finset.mem_toList]
  constructor
  · rintro ⟨g,⟨h,hh,rfl⟩,hf⟩
    have he : (h.sort (·≤·)).toFinset = h := by ext i; simp
    rw [he] at hf
    simpa only [← hf] using hh
  · intro hf
    refine ⟨f.sort (·≤·),⟨f,hf,rfl⟩,?_⟩
    ext i; simp

def circleMap (k : Nat) (a : DihedralAction) (i : Fin k) : Fin k :=
  ⟨actVertex k a i.val,by
    have hk : 0<k := lt_of_le_of_lt (Nat.zero_le _) i.isLt
    unfold actVertex
    rw [ite_eq_left i.isLt]
    split <;> exact Nat.mod_lt _ hk⟩

def circleMapCheck (b : Branch) (a : DihedralAction) : Bool :=
  decide (Function.Bijective (circleMap b.k a)) &&
  decide (∀ i : Fin b.k, circleMap b.k a (finRotate b.k i) =
    (if a.reflect then (finRotate b.k).symm else finRotate b.k) (circleMap b.k a i))

def allCircleMapsCheck : Bool := branches.all fun b => (actions b.k).all (circleMapCheck b)

theorem allCircleMapsCheck_ok : allCircleMapsCheck=true := by native_decide

def allKernelTablesCheck : Bool := branches.all fun b =>
  (diskGenerate b.k b.deep).all fun fs => kernels.all fun ker =>
    (actions b.k).all fun a => if ker.branch=b ∧ actFaces b.k a fs=ker.faces then
      decide (finiteFaceTable ((tableSets fs).image (fun f => f.image (actVertex b.k a)))=ker.faces)
    else true

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem allKernelTablesCheck_ok : allKernelTablesCheck=true := by native_decide

namespace InnerRelabel
variable {b : Branch} {fs : Faces} (t : InnerRelabel b fs) (hb : b∈branches)

private theorem circle_map_data (hb : b∈branches) : Function.Bijective (circleMap b.k t.action) ∧
    ∀ i : Fin b.k, circleMap b.k t.action (finRotate b.k i) =
      (if t.action.reflect then (finRotate b.k).symm else finRotate b.k)
        (circleMap b.k t.action i) := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp allCircleMapsCheck_ok b hb) t.action t.action_mem
  simpa only [circleMapCheck,Bool.and_eq_true,decide_eq_true_eq] using h

noncomputable def circleEquiv (t : InnerRelabel b fs) (hb : b∈branches) : Equiv.Perm (Fin b.k) :=
  Equiv.ofBijective (circleMap b.k t.action) (by exact (circle_map_data t hb).1)

theorem circleEquiv_val (i : Fin b.k) :
    (t.circleEquiv hb i).val = actVertex b.k t.action i.val := rfl

theorem circleEquiv_rotate (i : Fin b.k) :
    t.circleEquiv hb (finRotate b.k i) =
      (if t.action.reflect then (finRotate b.k).symm else finRotate b.k) (t.circleEquiv hb i) :=
  (circle_map_data t hb).2 i

theorem inverse_circle_embedding (i : Fin b.k) :
    t.vertexEquiv.symm ⟨i.val,by omega⟩ =
      ⟨((t.circleEquiv hb).symm i).val,by have := ((t.circleEquiv hb).symm i).isLt; omega⟩ := by
  apply t.vertexEquiv.injective
  apply Fin.ext
  simp only [Equiv.apply_symm_apply,t.vertexEquiv_val]
  change i.val = (t.circleEquiv hb ((t.circleEquiv hb).symm i)).val
  rw [Equiv.apply_symm_apply]

theorem transported_table (hb : b∈branches) (h : DiskDissection b.k b.deep fs) :
    finiteFaceTable ((tableSets fs).image (fun f => f.image (actVertex b.k t.action))) =
      t.kernel.faces := by
  have h1 := List.all_eq_true.mp allKernelTablesCheck_ok b hb
  have h2 := List.all_eq_true.mp h1 fs (disk_complete t.circle_pos h)
  have h3 := List.all_eq_true.mp h2 t.kernel t.kernel_mem
  have h4 := List.all_eq_true.mp h3 t.action t.action_mem
  have hc : t.kernel.branch=b ∧ actFaces b.k t.action fs=t.kernel.faces :=
    ⟨t.branch_eq,t.transformed⟩
  simpa only [ite_eq_left hc,decide_eq_true_eq] using h4

end InnerRelabel
end Census

namespace ActualDisk
noncomputable section
open scoped Classical
variable {R : ℝ} {P : StrictInput R}

private theorem circle_edge_iff_successor {k : Nat} (C : SupportedCircle P k)
    (hnext : C.next=finRotate k ∨ C.next=(finRotate k).symm) (e : Sym2 (Vertex P)) :
    (∃ i, e=s(C.vertex i,C.vertex (finRotate k i))) ↔
      ∃ i, e=s(C.vertex i,C.vertex (C.next i)) := by
  rcases hnext with hn | hn
  · rw [hn]
  · rw [hn]
    constructor
    · rintro ⟨i,hi⟩
      refine ⟨finRotate k i,?_⟩
      rw [Equiv.symm_apply_apply]
      simpa only [Sym2.eq_swap] using hi
    · rintro ⟨i,hi⟩
      refine ⟨(finRotate k).symm i,?_⟩
      rw [Equiv.apply_symm_apply]
      simpa only [Sym2.eq_swap] using hi

private theorem reindex_circle_orientation {k : Nat} (C : SupportedCircle P k)
    (hnext : C.next=finRotate k ∨ C.next=(finRotate k).symm)
    (e : Equiv.Perm (Fin k)) (reflected : Bool)
    (he : ∀ i, e (finRotate k i) =
      (if reflected then (finRotate k).symm else finRotate k) (e i)) :
    (C.reindex e.symm).next=finRotate k ∨ (C.reindex e.symm).next=(finRotate k).symm := by
  let S : Equiv.Perm (Fin k) := if reflected then (finRotate k).symm else finRotate k
  have hf (i : Fin k) : e (finRotate k (e.symm i)) = S i := by
    simpa only [S,Equiv.apply_symm_apply] using he (e.symm i)
  have hi (i : Fin k) : e ((finRotate k).symm (e.symm i)) = S.symm i := by
    have h := he ((finRotate k).symm (e.symm i))
    simp only [Equiv.apply_symm_apply] at h
    have hh := congrArg S.symm h
    simpa only [S,Equiv.symm_apply_apply] using hh.symm
  rcases hnext with hn | hn
  · have hn' : (C.reindex e.symm).next = S := by
      apply Equiv.ext
      intro i
      change e (C.next (e.symm i))=S i
      rw [hn]
      exact hf i
    cases hr : reflected
    · left; simpa [S,hr] using hn'
    · right; simpa [S,hr] using hn'
  · have hn' : (C.reindex e.symm).next = S.symm := by
      apply Equiv.ext
      intro i
      change e (C.next (e.symm i))=S.symm i
      rw [hn]
      exact hi i
    cases hr : reflected
    · right; simpa [S,hr] using hn'
    · left; simpa [S,hr] using hn'

namespace RawInnerLabeling
variable (L : RawInnerLabeling P) (t : DiskCovering.N18.Lower.Classification.Census.InnerRelabel L.branch (L.core P))

def kernelLabels : Fin (L.branch.k+L.branch.deep) ≃ InnerVertex P :=
  t.vertexEquiv.symm.trans L.innerLabel

def kernelCircle (t : DiskCovering.N18.Lower.Classification.Census.InnerRelabel L.branch (L.core P)) : SupportedCircle P L.branch.k :=
  L.circle.reindex (t.circleEquiv L.branch_mem).symm

theorem kernelCircle_orientation : (L.kernelCircle t).next=finRotate L.branch.k ∨
    (L.kernelCircle t).next=(finRotate L.branch.k).symm :=
  reindex_circle_orientation L.circle L.circle_next (t.circleEquiv L.branch_mem)
    t.action.reflect (t.circleEquiv_rotate L.branch_mem)

theorem kernelLabels_circle (i : Fin L.branch.k) :
    (L.kernelLabels t ⟨i.val,by omega⟩).val = (L.kernelCircle t).vertex i := by
  change (L.innerLabel (t.vertexEquiv.symm ⟨i.val,by omega⟩)).val =
    L.circle.vertex ((t.circleEquiv L.branch_mem).symm i)
  rw [t.inverse_circle_embedding L.branch_mem]
  exact L.circle_label _

theorem kernelLabelValue (v : Vertex P) (hv : v∈P.innerSites) :
    innerLabelValue P (L.kernelLabels t) v =
      DiskCovering.N18.Lower.Classification.Census.actVertex L.branch.k t.action (innerLabelValue P L.innerLabel v) := by
  simp only [innerLabelValue,dite_eq_left hv,kernelLabels,Equiv.symm_trans,
    Equiv.trans_apply,Equiv.symm_symm]
  exact t.vertexEquiv_val _

theorem kernelFaceSets : actualInnerFaceSets P (L.kernelLabels t) =
    (actualInnerFaceSets P L.innerLabel).image
      (fun f => f.image (DiskCovering.N18.Lower.Classification.Census.actVertex L.branch.k t.action)) := by
  unfold actualInnerFaceSets
  rw [Finset.image_image]
  apply Finset.image_congr
  intro f hf
  have hIII := (Finset.mem_filter.mp hf).2
  simp only [Function.comp_apply]
  rw [Finset.image_image]
  apply Finset.image_congr
  intro v hv
  have hn : v∉P.diagram.toPreparedCover.boundaryOwners := fun hh =>
    Finset.disjoint_left.mp hIII hv hh
  exact L.kernelLabelValue t v (by simp [DiskCovering.N18.Lower.Classification.StrictInput.innerSites,hn])

theorem kernel_core_eq : DiskCovering.N18.Lower.Classification.Census.finiteFaceTable (actualInnerFaceSets P (L.kernelLabels t)) =
    t.kernel.faces := by
  rw [L.kernelFaceSets t]
  have ht := t.transported_table L.branch_mem L.dissection
  change DiskCovering.N18.Lower.Classification.Census.finiteFaceTable ((DiskCovering.N18.Lower.Classification.Census.tableSets (DiskCovering.N18.Lower.Classification.Census.finiteFaceTable
    (actualInnerFaceSets P L.innerLabel))).image _) = _ at ht
  rw [DiskCovering.N18.Lower.Classification.Census.tableSets_finiteFaceTable] at ht
  exact ht

theorem kernel_boundary_edges (e : Edge P) :
    (∃ i : Fin L.branch.k,
      e.val=s((L.kernelCircle t).vertex i,(L.kernelCircle t).vertex (finRotate L.branch.k i))) ↔
    ∃ i : Fin L.branch.k, e.val=s(L.circle.vertex i,L.circle.vertex (finRotate L.branch.k i)) := by
  rw [circle_edge_iff_successor (L.kernelCircle t) (L.kernelCircle_orientation t),
    circle_edge_iff_successor L.circle L.circle_next]
  constructor
  · rintro ⟨i,hi⟩
    refine ⟨(t.circleEquiv L.branch_mem).symm i,?_⟩
    simpa only [kernelCircle,DiskCovering.N18.Lower.Classification.SupportedCircle.reindex,Function.comp_apply,
      Equiv.trans_apply,Equiv.symm_symm,Equiv.symm_apply_apply] using hi
  · rintro ⟨i,hi⟩
    refine ⟨t.circleEquiv L.branch_mem i,?_⟩
    simpa only [kernelCircle,DiskCovering.N18.Lower.Classification.SupportedCircle.reindex,Function.comp_apply,
      Equiv.trans_apply,Equiv.apply_symm_apply,Equiv.symm_apply_apply] using hi

def normalizeKernel : RawInnerLabeling P where
  branch := L.branch
  branch_mem := L.branch_mem
  actual_count := L.actual_count
  boundary_count := L.boundary_count
  innerLabel := L.kernelLabels t
  circle := L.kernelCircle t
  circle_ray := L.circle.reindex_rayCover _ L.circle_ray
  circle_next := L.kernelCircle_orientation t
  circle_label := L.kernelLabels_circle t
  dissection := by
    rw [L.kernel_core_eq t]
    have hc := List.all_eq_true.mp DiskCovering.N18.Lower.Classification.Census.kernelMembershipCheck_ok t.kernel t.kernel_mem
    have hm : t.kernel.faces ∈ DiskCovering.N18.Lower.Classification.Census.diskGenerate L.branch.k L.branch.deep := by
      simpa only [List.contains_iff_mem,t.branch_eq] using hc
    exact DiskCovering.N18.Lower.Classification.Census.diskGenerate_sound hm
  connected := L.connected
  boundary_exact := by
    intro e
    simpa only [L.kernel_boundary_edges t] using L.boundary_exact e

theorem normalizeKernel_mem :
    (⟨(L.normalizeKernel t).branch,(L.normalizeKernel t).core P⟩ : DiskCovering.N18.Lower.Classification.Census.Kernel)∈DiskCovering.N18.Lower.Classification.Census.kernels := by
  have heq : (⟨(L.normalizeKernel t).branch,(L.normalizeKernel t).core P⟩ : DiskCovering.N18.Lower.Classification.Census.Kernel) = t.kernel := by
    calc
      _ = ⟨t.kernel.branch,t.kernel.faces⟩ :=
        congrArg₂ Census.Kernel.mk t.branch_eq.symm (L.kernel_core_eq t)
      _ = t.kernel := by cases t.kernel; rfl
  rw [heq]
  exact t.kernel_mem

end RawInnerLabeling

/-- Every actual labelled inner disk has a normalized actual labelled disk;
the existence of the original disk remains supplied by the geometric chain. -/
theorem normalize_actual_inner_disk (L : RawInnerLabeling P) :
    ∃ K : RawInnerLabeling P, (⟨K.branch,K.core P⟩ : DiskCovering.N18.Lower.Classification.Census.Kernel)∈DiskCovering.N18.Lower.Classification.Census.kernels := by
  have hk : 0<L.branch.k := by
    have hb := L.branch_mem
    simp only [DiskCovering.N18.Lower.Classification.Census.branches,List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with h | h | h | h | h <;> rw [h] <;> norm_num
  obtain ⟨t⟩ := DiskCovering.N18.Lower.Classification.Census.inner_relabel_exists L.branch_mem hk L.dissection
  exact ⟨L.normalizeKernel t,L.normalizeKernel_mem t⟩

end
end ActualDisk
end DiskCovering.N18.Lower.Classification
