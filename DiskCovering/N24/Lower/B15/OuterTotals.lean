module

public import DiskCovering.N24.Lower.B15.OuterCapacity

@[expose] public section

namespace DiskCovering.N24.Lower.B15.OuterTotals
open DiskCovering.N24.Lower.Minimality (comparisonRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B14 B14.OwnerFan B16.CapRows B16.OriginalFacePrice DiskCovering.N24.Lower.B15.OuterPrices Circle.GuardAngles
open DiskCovering.Geometry.FiniteComplex.FiniteCyclicWindow DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink Minimality.B13OwnerArea
open scoped BigOperators Classical
noncomputable section
variable {R : ℝ} (D : RadialStrictVoronoiCover 24 R)

private theorem atForward (i j : Fin D.B) :
    D.boundary.next^[forward i j] i=j := by
  apply Fin.ext
  rw [DiskCovering.N24.Lower.Geometry.GuardPocket.step_val]
  have ib:=i.isLt
  unfold forward
  split_ifs with lower
  · rw [Nat.add_sub_of_le lower,Nat.mod_eq_of_lt j.isLt]
  · rw [show i.val+(D.B-i.val+j.val)=D.B+j.val by omega,Nat.add_mod_left,Nat.mod_eq_of_lt j.isLt]

private theorem add_arcs (i : Fin D.B) (m n : ℕ) :
    arcAngle D i (m+n)=arcAngle D i m+arcAngle D (D.boundary.next^[m] i) n := by
  unfold arcAngle
  rw [Finset.sum_range_add]
  congr 1
  apply Finset.sum_congr rfl;intro j _
  rw [Nat.add_comm m j,Function.iterate_add_apply]

variable (C : CentralGeometry D) (H : ActualLayer D C)

theorem sequence (hr : R≤comparisonRadius) (hb : D.B=15) (s : Fin C.rim.size) :
    (∑ k : Fin ((star D C s).length-3),DiskCovering.N24.Lower.B15.OuterPrices.span D C H ⟨s,k⟩)=B14.OwnerFan.span D C s ∧
    (∑ k : Fin ((star D C s).length-3),angle D C H ⟨s,k⟩)=
      polar D (guard D C (previous C.rim s)) (guard D C s) := by
  let P:=star D C s
  let d:=P.length-2
  let m:=P.length-3
  have long: 3≤P.length := (end_supports D C s).1
  have md : m+1=d := by dsimp [m,d];omega
  let o:=ownerAt D C s (DiskCovering.N24.Lower.B15.OriginalFans.no_attachment D C H)
  obtain ⟨b,small,mono,_,first,last⟩:=DiskCovering.N24.Lower.B15.OriginalFans.increasing_fan D hr hb C H s (DiskCovering.N24.Lower.B15.OriginalFans.no_attachment D C H)
  let idx (j : ℕ) : Fin d := ⟨min j m,by have :=min_le_right j m;omega⟩
  let W (j : ℕ) := forward b (o (idx j))
  let A (j : ℕ) := arcAngle D b (W j)
  have lift (j k : ℕ) (jk : j≤k) (km : k≤m) :
      W j+forward (o (idx j)) (o (idx k))=W k ∧
      A j+arcAngle D (o (idx j)) (forward (o (idx j)) (o (idx k)))=A k := by
    have ord : idx j ≤ idx k := by
      change min j m ≤ min k m
      exact min_le_min_right m jk
    have le:=mono.monotone ord
    have dist:=DiskCovering.N24.Lower.B15.OriginalFans.lift_difference D hb (small (idx j)) (small (idx k)) le
    change W j ≤ W k at le
    change forward (o (idx j)) (o (idx k)) = W k - W j at dist
    have eq : W j + forward (o (idx j)) (o (idx k)) = W k := by omega
    refine ⟨eq,?_⟩
    have glue:=add_arcs D b (W j) (forward (o (idx j)) (o (idx k)))
    rw [eq,show D.boundary.next^[W j] b=o (idx j) from atForward D _ _] at glue
    exact glue.symm
  have ends_at (k : Fin m) :
      ends D C H ⟨s,k⟩=(o (idx k.val),o (idx (k.val+1))) := by
    have hv := k.isLt
    have left : min k.val m = k.val := min_eq_left hv.le
    have right : min (k.val+1) m = k.val+1 := min_eq_left hv
    dsimp only [ends,label,idx,o]
    apply Prod.ext
    · apply congrArg (ownerAt D C s (DiskCovering.N24.Lower.B15.OriginalFans.no_attachment D C H))
      apply Fin.ext
      simp only [Bool.false_eq_true, ite_false, Nat.add_zero, left]
    · apply congrArg (ownerAt D C s (DiskCovering.N24.Lower.B15.OriginalFans.no_attachment D C H))
      apply Fin.ext
      simp only [ite_true, right]
  have start : o (idx 0)=guard D C (previous C.rim s) := first _ (by simp [idx])
  have stop : o (idx m)=guard D C s := last _ (by simpa [idx] using md)
  have strip:=lift 0 m (Nat.zero_le _) le_rfl
  rw [start,stop] at strip
  have delW (k : Fin m) : (DiskCovering.N24.Lower.B15.OuterPrices.span D C H ⟨s,k⟩:ℝ)=(W (k.val+1):ℝ)-(W k.val:ℝ) := by
    have eq:=(lift k.val (k.val+1) (by omega) (by have :=k.isLt;omega)).1
    have pos : ((W k.val:ℕ):ℝ)+(forward (o (idx k.val)) (o (idx (k.val+1))):ℝ)=(W (k.val+1):ℝ) := by exact_mod_cast eq
    rw [DiskCovering.N24.Lower.B15.OuterPrices.span,ends_at]
    linarith
  have delA (k : Fin m) : angle D C H ⟨s,k⟩=A (k.val+1)-A k.val := by
    have eq:=(lift k.val (k.val+1) (by omega) (by have :=k.isLt;omega)).2
    rw [arc D C H hr hb,DiskCovering.N24.Lower.B15.OuterPrices.span,ends_at]
    linarith
  have sw : (∑ k : Fin m,(DiskCovering.N24.Lower.B15.OuterPrices.span D C H ⟨s,k⟩:ℝ))=
      (W m:ℝ)-(W 0:ℝ) := by
    simp_rw [delW]
    rw [Fin.sum_univ_eq_sum_range (fun k => (W (k+1) : ℝ) - (W k : ℝ)) m]
    exact Finset.sum_range_sub (fun k => (W k : ℝ)) m
  have sa : (∑ k : Fin m,angle D C H ⟨s,k⟩)=A m-A 0 := by
    simp_rw [delA]
    rw [Fin.sum_univ_eq_sum_range (fun k=>A (k+1)-A k) m,Finset.sum_range_sub]
  have w : (W 0:ℝ)+(B14.OwnerFan.span D C s:ℝ)=(W m:ℝ) := by exact_mod_cast strip.1
  constructor
  · have res : (∑ k : Fin m,(DiskCovering.N24.Lower.B15.OuterPrices.span D C H ⟨s,k⟩:ℝ))=(B14.OwnerFan.span D C s:ℝ) := by linarith
    exact_mod_cast res
  · have range:=DiskCovering.N24.Lower.B15.OriginalFans.span_le D hr hb C H (DiskCovering.N24.Lower.B15.OriginalFans.no_attachment D C H) s
    have entire:=B16.CapRows.short_arc_angle D hr (guard D C (previous C.rim s)) (k:=B14.OwnerFan.span D C s) range
    rw [show D.boundary.next^[B14.OwnerFan.span D C s] (guard D C (previous C.rim s))=guard D C s from atForward D _ _] at entire
    change _=arcAngle D _ (forward _ _) at entire
    rw [entire]
    linarith only [strip.2,sa]

theorem both (hr : R≤comparisonRadius) (hb : D.B=15) :
    (∑ p : positions D C,DiskCovering.N24.Lower.B15.OuterPrices.span D C H p)=15 ∧
      (∑ p : positions D C,angle D C H p)=2*Real.pi := by
  constructor
  · rw [Fintype.sum_sigma]
    simp_rw [fun i=>(sequence D C H hr hb i).1]
    exact DiskCovering.N24.Lower.B15.OriginalWord.span_sum D C H hr hb
  · rw [Fintype.sum_sigma]
    simp_rw [fun i=>(sequence D C H hr hb i).2]
    have back (s : Fin C.rim.size) : polar D (guard D C (previous C.rim s)) (guard D C s)=
        step D C (previous C.rim s)*(2*Real.pi) := by
      rw [step,next_previous]
      unfold DiskCovering.Geometry.Basic.SignedAngle.turn
      rw [div_mul_cancel₀ _ (by positivity : 2*Real.pi≠0)]
      change DiskCovering.Geometry.Basic.SignedAngle.value (D.center (D.boundary.owner _)) (D.center (D.boundary.owner _))=_
      rw [guard_label,guard_label];rfl
    simp_rw [back]
    rw [←Finset.sum_mul,show (∑ s,step D C (previous C.rim s))=∑ s,step D C s from
       (finRotate C.rim.size).symm.sum_comp _,Circle.GuardAngles.winding D C (D.rho_lt.le.trans hr),one_mul]

end
end DiskCovering.N24.Lower.B15.OuterTotals
