module

public import DiskCovering.N26.Lower.B16.K9.Linked.Expressions

@[expose] public section

namespace DiskCovering.N26.Lower.B16.K9.Linked.Residual.B16NineLinked
open DiskCovering.N26.Lower.Exact (workingUpper)
open DiskCovering.N26.Lower.Residual (price)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N26.Lower.B16.K9.Residual.B16Nine DiskCovering.N26.Lower.B16.K9.Residual.B16Nine.OriginalWinding DiskCovering.N26.Lower.B16.K9.Residual.B16Nine.WindingLinear DiskCovering.N26.Lower.Classification Classification.ActualCentral
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.N26.Lower.Candidate
open scoped BigOperators Classical
noncomputable section
variable {R : ℝ} {D : RadialStrictVoronoiCover 26 R} (A : Frame D.center D.rho D.boundary)
    (s9 : A.rim.size=9) (hb : D.B=16) (cap : R≤workingUpper)

def placement (w : List Nat) (i : T) : ℝ :=
  if h : i.val<18 then coord A s9 ⟨i.val,by omega⟩
  else if i.val<34 then arc A s9 hb (at16 (i.val-18)) else startTurn A s9 hb w

private theorem atHalf (w : List Nat) (j : Nat) (small : j<18) :
    placement A s9 hb w (hh j)=if j%2=0 then first A s9 (at9 (j/2)) else second A s9 (at9 (j/2)) := by
  simp [placement,hh,coord,coords,small,at9,Nat.mod_eq_of_lt small,Nat.mod_eq_of_lt (show j/2<9 by omega)]
private theorem atArc (w : List Nat) (j : Nat) :
    placement A s9 hb w (aa j)=arc A s9 hb (at16 j) := by
  have h : j%16<16 := Nat.mod_lt _ (by decide)
  simp [placement,aa,show ¬18+j%16<18 by omega,show 18+j%16<34 by omega,at16]

theorem map_coord {w : List Nat} {full} (geo : Window A s9 hb w full) (j : V) :
    placement A s9 hb w (moved w j)=coord A s9 j := by
  by_cases h : j.val<18
  · simp [moved,h,placement,hh,Nat.mod_eq_of_lt h]
  · let i : Shell := ⟨j.val-18,by omega⟩
    have own := owner_label A s9 hb geo i
    simp only [moved,h,ite_false,atArc,coord,coords]
    exact congrArg (Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.arcShare D.boundary) own

theorem half_sum (w : List Nat) (n : Nat) (hn : n≤18) :
    value (halfSum n) (placement A s9 hb w)=prefixHalf A s9 n := by
  rw [halfSum,total_real,List.map_map,←List.sum_toFinset _ List.nodup_range,List.toFinset_range]
  apply Finset.sum_congr rfl
  intro j hj
  simp only [Function.comp_def,unit_real,atHalf A s9 hb w j ((Finset.mem_range.mp hj).trans_le hn)]

theorem arc_sum (w : List Nat) (n : Nat) :
    value (arcSum n) (placement A s9 hb w)=alpha A s9 hb n-origin A s9 hb := by
  rw [arcSum,total_real,List.map_map,←List.sum_toFinset _ List.nodup_range,List.toFinset_range]
  simp only [Function.comp_def,unit_real,atArc,alpha,add_sub_cancel_left]

theorem disp (w : List Nat) (n a : Nat) (small : n≤18) :
    value (displacement n a) (placement A s9 hb w)=
      startTurn A s9 hb w+prefixHalf A s9 n-(alpha A s9 hb a-origin A s9 hb) := by
  rw [displacement,add_real,unit_real,add_real,mul_real,half_sum A s9 hb w n small,arc_sum]
  have finalCoord : placement A s9 hb w 34=startTurn A s9 hb w := by norm_num [placement]
  rw [finalCoord,Rat.cast_neg,Rat.cast_one]
  ring

private theorem signs (b : Bool) (x : ℝ) : (sg b:ℝ)*x≤|x| := by
  cases b <;> simp [sg,le_abs_self,neg_le_abs]

include cap in
private theorem all_owners (w : List Nat) :
    value (arcSum 16) (placement A s9 hb w)=1 := by
  rw [arc_sum,alpha,add_sub_cancel_left,←Fin.sum_univ_eq_sum_range (fun j => arc A s9 hb (at16 j)) 16]
  simpa [at16,Nat.mod_eq_of_lt] using (actual_arcs A s9 hb cap).2

include cap in
private theorem one_turn {w : List Nat} {full} (geo : Window A s9 hb w full) :
    value (halfSum 18) (placement A s9 hb w)=1 := by
  have arcs := all_owners A s9 hb cap w
  rw [arc_sum] at arcs
  have circ : alpha A s9 hb 16=origin A s9 hb+1 := by linarith
  have last : mark w 9=16 := by rw [mark,←geo.1,List.take_length,geo.2.1]
  have addone (p : Point) (a : ℝ) : localPhase p (a+1)=localPhase p a+1 := by
    unfold localPhase
    rw [mul_add,mul_one,DiskCovering.Geometry.Wheel.RelativeBoundaryAngle.angleLift_add_two_pi]
    field_simp [Real.pi_ne_zero]
  have phase : shellPhase A s9 hb w 9=shellPhase A s9 hb w 0+1 := by
    have initial : mark w 0=0 := by simp [mark]
    have originAtZero : alpha A s9 hb 0=origin A s9 hb := by simp [alpha]
    have sameSite : at9 9=at9 0 := rfl
    simp only [shellPhase,sameSite,last,circ,initial,originAtZero,addone]
  have walk := shell_prefix A s9 hb cap geo 9 le_rfl
  change startTurn A s9 hb w+prefixHalf A s9 18=_ at walk
  rw [half_sum A s9 hb w 18 le_rfl]
  dsimp only [startTurn] at walk
  linarith only [walk,phase]

include cap in
theorem valid {w : List Nat} {full} (geo : Window A s9 hb w full)
    {r : Role} (fit : (r.atCover A s9).fits A s9)
    (c : Constraint) (ok : c.ok w r=true) (actual : c.found (code (actualFaces A s9))=true) :
    value (c.form w r) (placement A s9 hb w)≤(c.cost r:ℝ) := by
  cases c with
  | localRow d =>
    rw [Constraint.form,mapped,show (fun j => placement A s9 hb w (moved w j))=coord A s9 from
      funext (map_coord A s9 hb geo)]
    exact actual_row_on A s9 cap hb r fit d (Bool.and_eq_true_iff.mp ok).1 (on_faces A s9 cap d actual)
  | turnTotal neg =>
    simp [Constraint.form,mul_real,one_turn A s9 hb cap geo,Constraint.cost]
  | arcTotal neg =>
    simp [Constraint.form,mul_real,all_owners A s9 hb cap,Constraint.cost]
  | shell i u neg =>
    obtain ⟨lo,hi⟩ := of_decide_eq_true ok
    have bound := (shell_rows A s9 hb cap geo i u lo hi).2.2
    have eq := shell_prefix A s9 hb cap geo i.val i.isLt.le
    have hor : 2*i.val≤18 := by have := i.isLt; omega
    rw [Constraint.form,Constraint.cost,mul_real,disp A s9 hb w (2*i.val) u hor,eq]
    have reduce : shellPhase A s9 hb w i.val-origin A s9 hb-(alpha A s9 hb u-origin A s9 hb)=
      shellPhase A s9 hb w i.val-alpha A s9 hb u := by ring
    rw [reduce]
    exact (signs neg _).trans bound
  | witness i u neg =>
    have two := (witness_rows A s9 hb cap geo i).2.2
    have bound : |witnessPhase A s9 hb w i.val-alpha A s9 hb u|≤(wc:ℝ) := by
      rcases of_decide_eq_true ok with rfl|rfl
      · exact two.1
      · exact two.2
    have hor : 2*i.val+1≤18 := by have := i.isLt; omega
    rw [Constraint.form,Constraint.cost,mul_real,disp A s9 hb w (2*i.val+1) u hor,
      witness_prefix A s9 hb cap geo i]
    rw [show witnessPhase A s9 hb w i.val-origin A s9 hb-(alpha A s9 hb u-origin A s9 hb)=
      witnessPhase A s9 hb w i.val-alpha A s9 hb u by ring]
    exact (signs neg _).trans bound
  | mid i k neg =>
    let a := mark w (i.val+1)
    let s := arc A s9 hb (at16 a)
    let z := witnessPhase A s9 hb w i.val-alpha A s9 hb a
    have own := owner_label A s9 hb geo i
    have shareEq : s=share A s9 i := congrArg (Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.arcShare D.boundary) own
    have price := real_line A s9 cap i .D k
    change Energy.SupportCapacity.D workingUpper (share A s9 i)+((Classification.SupportTangents.linesD k).price:ℝ)*_≤
      ((Classification.SupportTangents.linesD k).intercept:ℝ) at price
    rw [←shareEq] at price
    have mid := midpoint_row A s9 hb cap geo i
    have step : alpha A s9 hb (a+1)=alpha A s9 hb a+s := by simp [s,alpha,Finset.sum_range_succ,add_assoc]
    change |witnessPhase A s9 hb w i.val-(alpha A s9 hb a+alpha A s9 hb (a+1))/2|≤
      ((Classification.SupportTangents.arcCap:ℝ)-s)/2+Energy.SupportCapacity.D workingUpper s/2 at mid
    rw [step] at mid
    have bh : |z-s/2|≤((Classification.SupportTangents.arcCap:ℝ)-s)/2+Energy.SupportCapacity.D workingUpper s/2 := by
      have recenter : z-s/2=
          witnessPhase A s9 hb w i.val-(alpha A s9 hb a+(alpha A s9 hb a+s))/2 := by
        dsimp [z]
        ring
      simpa only [recenter] using mid
    have h := (signs neg _).trans bh
    rw [Constraint.form,add_real,mul_real,mul_real,unit_real,atArc,
      disp A s9 hb w _ _ (by have := i.isLt;omega),witness_prefix A s9 hb cap geo i]
    change (sg neg:ℝ)*(witnessPhase A s9 hb w i.val-origin A s9 hb-(alpha A s9 hb a-origin A s9 hb))+
      (((1-sg neg+(Classification.SupportTangents.linesD k).price)/2:ℚ):ℝ)*s≤_
    simp only [Constraint.cost]
    push_cast
    dsimp only [z] at h
    cases neg <;> simp only [sg] at h ⊢ <;> linarith only [h,price]

include cap in
theorem target (w : List Nat) (hm : D.m=26) :
    1≤value (halfSum 18) (placement A s9 hb w) := by
  have per (n : Nat) (hn : n≤9) : prefixHalf A s9 (2*n)=
      ∑i∈Finset.range n,(first A s9 (at9 i)+second A s9 (at9 i)) := by
    induction n with
    | zero => simp [prefixHalf]
    | succ i ih =>
      specialize ih (by omega)
      rw [Finset.sum_range_succ,←ih,show 2*(i+1)=2*i+1+1 by omega]
      simp [prefixHalf,Finset.sum_range_succ,show (2*i+1)/2=i by omega,show 2*i/2=i by omega,
        Nat.add_mod,add_assoc]
  rw [half_sum A s9 hb w 18 le_rfl,per 9 le_rfl,←Fin.sum_univ_eq_sum_range (fun i =>
    first A s9 (at9 i)+second A s9 (at9 i)) 9]
  have sameIndex (i : Fin 9) : at9 i.val=i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  simpa only [sameIndex] using signed_winding A s9 cap hm hb

end
end DiskCovering.N26.Lower.B16.K9.Linked.Residual.B16NineLinked
