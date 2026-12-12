module

public import DiskCovering.N26.Lower.B16.K9.Stars.Model

@[expose] public section

namespace DiskCovering.N26.Lower.B16.K9.Stars.Residual.B16NineStars
open DiskCovering.N26.Lower.Exact (workingUpper)
open DiskCovering.Geometry.Basic (length length_nonneg length_vsub_swap sqNorm vsub)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)

open DiskCovering.N26.Lower.Classification Classification.Uniform DiskCovering.N26.Lower.Candidate Caps.Residual.B16Caps.Fans DiskCovering.Geometry.UnitDiskVoronoi Ring.Residual.B16Ring Ring.Residual.B16Ring.Metric
open Uniform.Residual.B16Uniform Uniform.Residual.B16Uniform.Census B15.K10.Core.Residual.B15TenCore.PinEnvelope DiskCovering.N26.Lower.Exact.Kernels.TrialCurrent
open DiskCovering.Exact.Root.IntegerDifferenceClosure
open scoped Classical BigOperators
noncomputable section

private theorem adjacent_symm {fs : Faces} {i j : Center} :
    j∈adjacentLabels fs i ↔ i∈adjacentLabels fs j := by
  have one (a b : Center) (h : b∈adjacentLabels fs a) : a∈adjacentLabels fs b := by
    obtain ⟨ne,found⟩ := Bool.and_eq_true_iff.mp (Finset.mem_filter.mp h).2
    obtain ⟨f,hf,hit⟩ := List.any_eq_true.mp found
    obtain ⟨aIn,bIn⟩ := of_decide_eq_true hit
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,Bool.and_eq_true_iff.mpr
      ⟨decide_eq_true (of_decide_eq_true ne).symm,List.any_eq_true.mpr
        ⟨f,hf,decide_eq_true ⟨bIn,aIn⟩⟩⟩⟩
  exact ⟨one i j,one j i⟩

theorem angle_swap {R : ℝ} {D : RadialStrictVoronoiCover 26 R} {fs : Faces}
    (T : RealizationOf D fs) (i j : Center) : angle T j i=angle T i j := by
  have iff' : i∈adjacentLabels fs j ↔ j∈adjacentLabels fs i := adjacent_symm
  by_cases h : j∈adjacentLabels fs i
  · rw [angle,ite_eq_left (iff'.mpr h),angle,ite_eq_left h]
    simp only [scaledGap]
    rw [length_vsub_swap]
  · simp [angle,h,iff'.not.mpr h]


variable {R : ℝ} {D : RadialStrictVoronoiCover 26 R}
variable (s : System) (T : RealizationOf D s.faces)

def gap (e : EdgeIx) :=
  length (vsub (D.center (T.label (s.edge e).2)) (D.center (T.label (s.edge e).1)))
def footprint (e : EdgeIx) := angle T (s.edge e).1 (s.edge e).2
def offset (θ : Anchor → ℝ) (i : Anchor) := phase θ i-((s.band i).pin.mid:ℝ)

def fields (θ : Anchor → ℝ) (i : X) : ℝ :=
  if hc : i.val<152 then Spatial.Residual.B16Spatial.values (Spatial.Residual.B16Spatial.position s.packet T θ) ⟨i.val,hc⟩
  else if hz : i.val<168 then offset s θ ⟨i.val-152,by omega⟩
  else
    let e : EdgeIx := ⟨(i.val-168)/2,by omega⟩
    if (i.val-168)%2=0 then gap s T e else footprint s T e

@[simp] theorem field_x (θ : Anchor → ℝ) (v : Vertex) :
    fields s T θ (xCoord v)=(Spatial.Residual.B16Spatial.position s.packet T θ v).1 := by
  simp [fields,xCoord,Spatial.Residual.B16Spatial.values,show 2*v.val<152 by omega]
@[simp] theorem field_y (θ : Anchor → ℝ) (v : Vertex) :
    fields s T θ (yCoord v)=(Spatial.Residual.B16Spatial.position s.packet T θ v).2 := by
  have idx : (⟨(2*v.val+1)/2,by omega⟩ : Vertex)=v := Fin.ext (by
    change (2*v.val+1)/2=v.val
    omega)
  simp [fields,yCoord,Spatial.Residual.B16Spatial.values,show 2*v.val+1<152 by omega,idx]
@[simp] theorem field_z (θ : Anchor → ℝ) (i : Anchor) :
    fields s T θ (zCoord i)=offset s θ i := by
  simp [fields,zCoord,show ¬152+i.val<152 by omega,show 152+i.val<168 by omega]
@[simp] theorem field_d (θ : Anchor → ℝ) (e : EdgeIx) :
    fields s T θ (dCoord e)=gap s T e := by
  simp [fields,dCoord,show ¬168+2*e.val<152 by omega,
    show ¬168+2*e.val<168 by omega]
@[simp] theorem field_a (θ : Anchor → ℝ) (e : EdgeIx) :
    fields s T θ (aCoord e)=footprint s T e := by
  have idx : (⟨(2*e.val+1)/2,by omega⟩ : EdgeIx)=e := Fin.ext (by
    change (2*e.val+1)/2=e.val
    omega)
  simp [fields,aCoord,show ¬169+2*e.val<152 by omega,
    show ¬169+2*e.val<168 by omega,show 169+2*e.val-168=2*e.val+1 by omega,idx]
@[simp] theorem field_lift (θ : Anchor → ℝ) (i : Fin 152) :
    fields s T θ (liftCoord i)=Spatial.Residual.B16Spatial.values (Spatial.Residual.B16Spatial.position s.packet T θ) i := by
  simp [fields,liftCoord,i.isLt]

theorem rowEval {n : ℕ} (r : Row n) (x : Fin n → ℝ) :
    r.value x=(r.terms.map (fun z => (z.2:ℝ)*x z.1)).sum := by
  obtain ⟨l,b⟩ := r
  induction l with
  | nil => simp [DiskCovering.N26.Lower.Exact.Kernels.TrialCurrent.Row.value,DiskCovering.N26.Lower.Exact.Kernels.TrialCurrent.Row.coeff]
  | cons t l ih =>
    have step (i : Fin n) : ((⟨t::l,b⟩ : Row n).coeff i:ℝ)=
        (if t.1=i then (t.2:ℝ) else 0)+((⟨l,b⟩ : Row n).coeff i:ℝ) := by
      simp only [DiskCovering.N26.Lower.Exact.Kernels.TrialCurrent.Row.coeff,List.map_cons,List.sum_cons,Int.cast_add]
      split_ifs <;> simp
    simp only [DiskCovering.N26.Lower.Exact.Kernels.TrialCurrent.Row.value,step,add_mul,Finset.sum_add_distrib,ite_mul,zero_mul,Finset.sum_ite_eq,
      Finset.mem_univ,ite_true,List.map_cons,List.sum_cons] at ih ⊢
    exact congrArg ((t.2:ℝ)*x t.1+·) ih

def GoodBands (θ : Anchor → ℝ) := ∀i : Anchor,
  (s.band i).pin.check=true ∧ |offset s θ i|≤((s.band i).pin.width:ℝ)

theorem field_box (cap : R≤workingUpper) (θ : Anchor → ℝ) (good : GoodBands s θ)
    (bounds : s.edges.all (fun e => decide (e.2∈adjacentLabels s.faces e.1))=true)
    (i : X) : |fields s T θ i|≤1 := by
  unfold fields
  split
  · exact Spatial.Residual.B16Spatial.component_box s.packet T θ _
  split
  · rename_i hz
    let j : Anchor := ⟨i.val-152,by omega⟩
    have width := (of_decide_eq_true (Bool.and_eq_true_iff.mp (good j).1).1).2
    have wh : ((s.band j).pin.width:ℝ)≤1/2 := by
      simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using (Rat.cast_le (K:=ℝ)).mpr width
    exact (good j).2.trans (by linarith only [wh])
  dsimp only
  let e : EdgeIx := ⟨(i.val-168)/2,by omega⟩
  split
  · change |gap s T e|≤1
    rw [gap,abs_of_nonneg (length_nonneg _)]
    by_cases h : e.val<s.edges.size
    · have active : (s.edge e).2∈adjacentLabels s.faces (s.edge e).1 := by
        simpa only [System.edge,Array.getElem?_eq_getElem h,Option.getD_some] using
          (of_decide_eq_true (Array.all_eq_true_iff_forall_mem.mp bounds _
            (Array.getElem_mem h)) : s.edges[e.val].2∈adjacentLabels s.faces s.edges[e.val].1)
      obtain ⟨_,found⟩ := Bool.and_eq_true_iff.mp (Finset.mem_filter.mp active).2
      obtain ⟨f,hf,both⟩ := List.any_eq_true.mp found
      obtain ⟨a,b⟩ := of_decide_eq_true both
      have small := same_group T (List.mem_append_left _ hf) b a
      exact small.trans (by have hr:=D.rho_lt.trans_le cap; norm_num [workingUpper] at hr; linarith)
    · have oo : s.edge e=(0,0) := by simp [System.edge,h]
      simp [oo,vsub,length,sqNorm]
  · change |footprint s T e|≤1
    obtain ⟨lo,hi⟩ := angle_box T (s.edge e).1 (s.edge e).2
    rw [footprint,abs_of_nonneg lo]
    linarith only [hi]

end
end DiskCovering.N26.Lower.B16.K9.Stars.Residual.B16NineStars
