module

public import DiskCovering.N24.Lower.B15.Rings.StrideSimplex

@[expose] public section

namespace DiskCovering.N24.Lower.B15.Rings.StrideGeometry
open DiskCovering.N24.Lower.Minimality (comparisonRadius)
open DiskCovering.Geometry.Basic (dot dot_self length length_sq)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N24.Lower.B14 B14.OwnerFan DiskCovering.N24.Lower.B15.Circle Circle.GuardAngles DiskCovering.N24.Lower.B15.Rings.ActualClock DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.Geometry.Basic.SignedAngle
open Minimality.B13OwnerArea DiskCovering.Geometry.FiniteComplex.FiniteCyclicWindow DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open scoped Classical BigOperators
noncomputable section
variable {R : ℝ} (D : RadialStrictVoronoiCover 24 R) (C : CentralGeometry D) (H : ActualLayer D C) (a : Action)

def width (j : Fin 8) := span D C (order D C H a j)
def fanGap (j : Fin 8) := Circle.GuardAngles.step D C (previous C.rim (order D C H a j))
def start (j : Fin 8) := DiskCovering.N24.Lower.B15.Rings.ActualClock.owner D C H a j 0 (Nat.zero_le _)
def finish (j : Fin 8) := DiskCovering.N24.Lower.B15.Rings.ActualClock.owner D C H a j (len D C H a j) le_rfl
def cap (n : ℕ) := min (Circle.GuardAngles.cap:ℝ) ((n:ℝ)*arcMax)

theorem raw_ends (hr : R≤comparisonRadius) (hb : D.B=15) (j : Fin 8) :
    let s:=order D C H a j
    if flip a then start D C H a j=guard D C s ∧ finish D C H a j=guard D C (previous C.rim s)
    else start D C H a j=guard D C (previous C.rim s) ∧ finish D C H a j=guard D C s := by
  let s:=order D C H a j
  obtain ⟨first,last⟩:=DiskCovering.N24.Lower.B15.Rings.ActualClock.ends D C H hb hr s
  by_cases rev : flip a=true
  · rw [ite_eq_left rev];exact ⟨last _ (by simp [rev,len,s,DiskCovering.N24.Lower.B15.OuterSizes.steps]),
      first _ (by simp [rev])⟩
  · rw [ite_eq_right rev];exact ⟨first _ (by simp [rev]),
      last _ (by simp [rev,len,s,DiskCovering.N24.Lower.B15.OuterSizes.steps])⟩

theorem nodup_guard_set (hr : R≤comparisonRadius) (hb : D.B=15) :
    Finset.univ.image (finish D C H a)=B14.SupportCircle.used D C.rim := by
  let Q:=DiskCovering.N24.Lower.B15.Rings.Wedges.order D C H a
  let o:=guard D C
  have image (E : Fin 8≃Fin C.rim.size) :
      Finset.univ.image (fun i=>o (E i))=B14.SupportCircle.used D C.rim := by
    change Finset.univ.image (fun i=>o (E i))=Finset.univ.image o
    ext j;simp only [Finset.mem_image,Finset.mem_univ,true_and]
    exact ⟨fun ⟨k,e⟩=>⟨E k,e⟩,fun ⟨k,e⟩=>⟨E.symm k,by simpa using e⟩⟩
  by_cases rev:flip a=true
  · let E:=Q.trans (finRotate C.rim.size).symm
    have e (j : Fin 8):finish D C H a j=o (E j) := by
      have p:=raw_ends D C H a hr hb j;rw [ite_eq_left rev] at p;exact p.2
    rw [funext e]
    exact image E
  · have e (j : Fin 8):finish D C H a j=o (Q j) := by
      have p:=raw_ends D C H a hr hb j;rw [ite_eq_right rev] at p;exact p.2
    rw [funext e]
    exact image Q

theorem cycle (hr : R≤comparisonRadius) :
    (∑ j,fanGap D C H a j)=1 := by
  let E:=(DiskCovering.N24.Lower.B15.Rings.Wedges.order D C H a).trans (finRotate C.rim.size).symm
  exact (Equiv.sum_comp E (Circle.GuardAngles.step D C)).trans (Circle.GuardAngles.winding D C (D.rho_lt.le.trans hr))

theorem fan_turn (hr : R≤comparisonRadius) (hb : D.B=15) (j : Fin 8) :
    turn (p D (start D C H a j)) (p D (finish D C H a j))=
      (if flip a then -1 else 1)*fanGap D C H a j := by
  let s:=order D C H a j
  let t:=previous C.rim s
  have n : finRotate C.rim.size t=s := next_previous _ _
  have pin (u) : p D (guard D C u)=Circle.GuardAngles.point D C u := congrArg D.center (guard_label D C u)
  have ends:=raw_ends D C H a hr hb j
  by_cases rev : flip a=true
  · rw [ite_eq_left rev] at ends ⊢
    rw [ends.1,ends.2,pin,pin,neg_one_mul]
    have backward := Circle.GuardAngles.reverse D C (D.rho_lt.le.trans hr) t
    rw [n] at backward
    exact backward
  · rw [ite_eq_right rev] at ends ⊢
    rw [ends.1,ends.2,pin,pin,one_mul]
    change _=turn _ (Circle.GuardAngles.point D C (finRotate _ t));rw [n]

theorem zero_ends (hr : R≤comparisonRadius) (hb : D.B=15) (j : Fin 8) (zero : width D C H a j=0) :
    start D C H a j=finish D C H a j ∧ fanGap D C H a j=0 := by
  let s:=order D C H a j
  let t:=previous C.rim s
  have raw : guard D C t=guard D C s := by
    have e:=B14.NoAttachment.run_forward D (guard D C t) (guard D C s)
    change B14.Footprint.run D _ (width D C H a j)=_ at e
    simpa only [zero,B14.Footprint.run,Function.iterate_zero_apply] using e
  have q:=raw_ends D C H a hr hb j
  have eq : start D C H a j=finish D C H a j := by
    by_cases rev : flip a=true
    · rw [ite_eq_left rev] at q;exact q.1.trans (raw.symm.trans q.2.symm)
    · rw [ite_eq_right rev] at q;exact q.1.trans (raw.trans q.2.symm)
  have nu:=fan_turn D C H a hr hb j
  rw [eq] at nu
  have small : turn (p D (finish D C H a j)) (p D (finish D C H a j))=0 := by
    let z:=p D (finish D C H a j)
    have hp:0<length z:=(range_of_owner D (D.rho_lt.le.trans hr) _).1
    have dp:0<dot z z := by simp only [dot_self,←length_sq];positivity
    have anti:=DiskCovering.Geometry.Basic.SignedAngle.turn_antisymm_of_halfPlane dp dp
    linarith
  rw [small] at nu
  refine ⟨eq,?_⟩
  split at nu <;> linarith

theorem fan_bounds (hr : R≤comparisonRadius) (hb : D.B=15) (j : Fin 8) (pos : 0<width D C H a j) :
    let n:=width D C H a j
    let gap:=fanGap D C H a j
    0≤gap ∧ gap≤cap n ∧ gap≤
      (share D (start D C H a j)+share D (finish D C H a j))/2+((n-1:ℕ):ℝ)*arcMax := by
  let s:=order D C H a j
  let t:=previous C.rim s
  let x:=guard D C t
  let y:=guard D C s
  let n:=width D C H a j
  have step : walk D x n=y := by
    have eq : D.boundary.next=fun i=>finRotate D.B i := funext (DiskCovering.N24.Lower.Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.next_eq_finRotate D.boundary)
    rw [walk,eq]
    exact B14.NoAttachment.run_forward D x y
  have short : n≤4 := DiskCovering.N24.Lower.B15.OriginalFans.span_le D hr hb C H (DiskCovering.N24.Lower.B15.OriginalFans.no_attachment D C H) s
  have bound:=arcSpanBound D hr x n pos short
  rw [step] at bound
  have value : turn (p D x) (p D y)=fanGap D C H a j := by
    change turn (D.center (D.boundary.owner (guard D C t))) (D.center (D.boundary.owner (guard D C s)))=_
    rw [guard_label,guard_label]
    change _=turn _ (Circle.GuardAngles.point D C (finRotate C.rim.size t))
    rw [next_previous];rfl
  rw [value] at bound
  have both:=raw_ends D C H a hr hb j
  have hu:=D.rho_lt.le.trans hr
  have X:=(owner D hu x).upper
  have Y:=(owner D hu y).upper
  have count : (n:ℝ)=((n-1:ℕ):ℝ)+1 := by exact_mod_cast (by omega : n=n-1+1)
  refine ⟨DiskCovering.N24.Lower.B15.OriginalWord.step_nonneg D C H hr hb t,le_min ((le_abs_self _).trans (Circle.GuardAngles.bounded D C hu t)) ?_,?_⟩
  · have half : (share D x + share D y) / 2 ≤ arcMax := by
      apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
      exact (add_le_add X Y).trans_eq (mul_two arcMax).symm
    change fanGap D C H a j ≤ (n : ℝ) * arcMax
    calc
      _ ≤ (share D x + share D y) / 2 + ((n - 1 : ℕ) : ℝ) * arcMax := bound
      _ ≤ arcMax + ((n - 1 : ℕ) : ℝ) * arcMax := add_le_add_left half _
      _ = _ := by rw [count]; ring
  · by_cases r : flip a = true
    · rw [ite_eq_left r] at both
      rw [both.1, both.2]
      change _ ≤ (share D y + share D x) / 2 + ((n - 1 : ℕ) : ℝ) * arcMax
      rw [add_comm (share D y) (share D x)]
      exact bound
    · rw [ite_eq_right r] at both
      rw [both.1, both.2]
      exact bound

end
end DiskCovering.N24.Lower.B15.Rings.StrideGeometry
