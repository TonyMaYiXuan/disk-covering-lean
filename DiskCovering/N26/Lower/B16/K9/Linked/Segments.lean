module

public import DiskCovering.N26.Lower.B16.K9.Linked.Original
public import DiskCovering.N26.Lower.B16.Caps.Windows

@[expose] public section

namespace DiskCovering.N26.Lower.B16.K9.Linked.Residual.B16NineLinked
open DiskCovering.N26.Lower.Exact (workingUpper)
open DiskCovering.Geometry.Basic (length length_vsub_swap)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N26.Lower.B16.K9.Residual.B16Nine DiskCovering.N26.Lower.B16.K9.Residual.B16Nine.OriginalWinding DiskCovering.N26.Lower.B16.K9.Residual.B16Nine.PocketTurns DiskCovering.N26.Lower.Classification Classification.ActualCentral
open DiskCovering.N26.Lower.Candidate DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock Ring.Residual.B16Ring B15.Macro.Residual.B15Macro
open scoped BigOperators Classical
noncomputable section
variable {R : ℝ} {D : RadialStrictVoronoiCover 26 R} (A : Frame D.center D.rho D.boundary)
  (s9 : A.rim.size=9) (hb : D.B=16) (cap : R≤workingUpper)

def checkWord (w : List Nat) (pos : Shell → Anchor) (width : Shell → Nat) :=
  decide (w.length=9 ∧ w.sum=16) &&
  (List.finRange 10).all (fun i => pos (at9 i.val)==at16 (mark w i.val)) &&
  (List.finRange 9).all (fun i => let a := mark w i.val
    let b := mark w (i.val+1)
    decide (a≤b ∧ b≤a+5) && (List.range (b+2-a)).all (fun j =>
      decide (leftPin (a+j)∈ordinaryPins (pos i) (width i))))

include cap in
theorem window_of_check {w : List Nat} (hm : D.m=26) (full : originalBlock A.root=DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.interiorSites D.center)
    (ok : checkWord w (position A s9 hb) (fun i => Ring.Residual.B16Ring.Winding.step D A hb (Fin.cast s9.symm i))=true) :
    Window A s9 hb w full := by
  obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨sz,owners⟩ := Bool.and_eq_true_iff.mp l
  obtain ⟨len,total⟩ := of_decide_eq_true sz
  refine ⟨len,total,fun i => beq_iff_eq.mp (List.all_eq_true.mp owners i (List.mem_finRange _)),fun i => ?_⟩
  have row := Bool.and_eq_true_iff.mp (List.all_eq_true.mp r i (List.mem_finRange _))
  obtain ⟨lo,hi⟩ := of_decide_eq_true row.1
  refine ⟨lo,hi,fun u a b => ?_⟩
  rw [Caps.Residual.B16Caps.Fans.all_pins D A hb s9 cap hm full]
  have j := of_decide_eq_true (List.all_eq_true.mp row.2 (u-mark w i.val) (List.mem_range.mpr (by omega)))
  simpa only [Nat.add_sub_of_le a] using j

include cap in
private theorem bounded_half (i : Shell) :
    |first A s9 i|≤1/12 ∧ |second A s9 i|≤1/12 := by
  have h := DiskCovering.N26.Lower.B16.K9.Residual.B16Nine.WindingLinear.real_line A s9 cap i .F 0
  have row : Energy.SupportCapacity.F workingUpper (share A s9 i)≤(18231:ℝ)/125000 := by
    simpa [DiskCovering.N26.Lower.B16.K9.Residual.B16Nine.WindingLinear.lineFor,Classification.SupportTangents.linesF] using h
  obtain ⟨a,b⟩ := half_bounds A s9 cap i
  constructor <;> linarith

include cap in
theorem anchor_site {w : List Nat} {full} (geo : Window A s9 hb w full) (i : Fin 10) :
    represents (site A s9 (at9 i.val)) (shellPhase A s9 hb w i.val) ∧
    0<length (site A s9 (at9 i.val)) ∧ |shellPhase A s9 hb w i.val-alpha A s9 hb (mark w i.val)|≤(sc:ℝ) := by
  have memb : leftPin (mark w i.val)∈pins (position A s9 hb) (at9 i.val) := by
    rw [leftPin,←geo.2.2.1 i]
    apply Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_,Finset.mem_insert_self _ _,rfl⟩)
  have h := near_pin A s9 hb (at9 i.val) memb
  rw [exact_anchors,length_vsub_swap] at h
  exact near_s (x:=site A s9 (at9 i.val)) (a:=alpha A s9 hb (mark w i.val))
    (h.trans (mul_le_mul_of_nonneg_left (D.rho_lt.le.trans cap) (by norm_num)))

include cap in
theorem increments {w : List Nat} {full} (geo : Window A s9 hb w full) (i : Shell) :
    first A s9 i=witnessPhase A s9 hb w i.val-shellPhase A s9 hb w i.val ∧
    second A s9 i=shellPhase A s9 hb w (i.val+1)-witnessPhase A s9 hb w i.val := by
  let m := mark w (i.val+1)
  let b := alpha A s9 hb m
  let u := witnessPhase A s9 hb w i.val
  let v := shellPhase A s9 hb w i.val
  let v' := shellPhase A s9 hb w (i.val+1)
  have fan := geo.2.2.2 i
  have s := shell_rows A s9 hb cap geo i m fan.1 (by omega)
  have w' := witness_rows A s9 hb cap geo i
  have t := anchor_site A s9 hb cap geo (⟨i.val+1,by omega⟩:Fin 10)
  have eq : at9 (i.val+1)=finRotate 9 i := by
    apply Fin.ext
    change (i.val+1)%9=(finRotate 9 i).val
    exact (DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val i).symm
  change represents (site A s9 (at9 (i.val+1))) v' ∧ 0<length (site A s9 (at9 (i.val+1))) ∧ |v'-b|≤(sc:ℝ) at t
  rw [eq] at t
  have hs : |v-b|≤(sc:ℝ) := s.2.2
  have hw : |u-b|≤(wc:ℝ) := w'.2.2.1
  have diff {x y : ℝ} (hx : |x-b|≤(sc:ℝ)) (hy : |y-b|≤(wc:ℝ)) : |x-y|≤(sc:ℝ)+wc :=
    (abs_sub_le x b y).trans (add_le_add hx (by simpa only [abs_sub_comm b y] using hy))
  obtain ⟨f₀,f₁⟩ := bounded_half A s9 cap i
  have small : (sc:ℝ)+wc+1/12<1 := by norm_num [sc,wc]
  refine ⟨signed_difference s.2.1 w'.2.1 s.1 w'.1 ?_,signed_difference w'.2.1 t.2.1 w'.1 t.1 ?_⟩
  · exact (add_le_add (diff hs hw) f₀).trans_lt small
  · rw [abs_sub_comm u v']
    exact (add_le_add (diff t.2.2 hw) f₁).trans_lt small

def startTurn (w : List Nat) := shellPhase A s9 hb w 0-origin A s9 hb
def prefixHalf (n : Nat) := ∑ j∈Finset.range n, if j%2=0 then first A s9 (at9 (j/2)) else second A s9 (at9 (j/2))

include cap in
theorem shell_prefix {w : List Nat} {full} (geo : Window A s9 hb w full) (k : Nat) (hk : k≤9) :
    startTurn A s9 hb w+prefixHalf A s9 (2*k)=shellPhase A s9 hb w k-origin A s9 hb := by
  induction k with
  | zero => simp [startTurn,prefixHalf]
  | succ k ih =>
    let i : Shell := ⟨k,by omega⟩
    obtain ⟨e,l⟩ := increments A s9 hb cap geo i
    have p : prefixHalf A s9 (2*(k+1))=prefixHalf A s9 (2*k)+first A s9 i+second A s9 i := by
      rw [show 2*(k+1)=2*k+1+1 by omega]
      simp [prefixHalf,Finset.sum_range_succ,at9,i,Nat.add_mod,
        Nat.mod_eq_of_lt (show k<9 by omega),show (2*k+1)/2=k by omega,show 2*k/2=k by omega]
    rw [p]
    change first A s9 i=_-shellPhase A s9 hb w k at e
    change second A s9 i=shellPhase A s9 hb w (k+1)-_ at l
    linarith only [ih (by omega),e,l]

include cap in
theorem witness_prefix {w : List Nat} {full} (geo : Window A s9 hb w full) (i : Shell) :
    startTurn A s9 hb w+prefixHalf A s9 (2*i.val+1)=witnessPhase A s9 hb w i.val-origin A s9 hb := by
  have h : prefixHalf A s9 (2*i.val+1)=prefixHalf A s9 (2*i.val)+first A s9 i := by
    simp [prefixHalf,Finset.sum_range_succ,at9,Nat.mod_eq_of_lt i.isLt]
  rw [h]
  linarith only [shell_prefix A s9 hb cap geo i.val i.isLt.le,(increments A s9 hb cap geo i).1]

include cap in
theorem start_small {w : List Nat} {full} (geo : Window A s9 hb w full) :
    |startTurn A s9 hb w|≤1/8 := by
  have h := (anchor_site A s9 hb cap geo 0).2.2
  change |shellPhase A s9 hb w 0-origin A s9 hb|≤_
  simp only [Fin.val_zero,mark,List.take_zero,List.sum_nil,alpha,Finset.range_zero,Finset.sum_empty,add_zero] at h
  exact h.trans (by norm_num [sc])

end
end DiskCovering.N26.Lower.B16.K9.Linked.Residual.B16NineLinked
