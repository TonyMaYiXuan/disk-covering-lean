module

public import DiskCovering.N26.Lower.B16.K9.Linked.Physical

@[expose] public section

namespace DiskCovering.N26.Lower.B16.K9.Linked.Residual.B16NineLinked
open DiskCovering.N26.Lower.Exact (workingUpper)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N26.Lower.B16.K9.Residual.B16Nine DiskCovering.N26.Lower.B16.K9.Residual.B16Nine.WindingLinear DiskCovering.N26.Lower.B16.K9.Residual.B16Nine.OriginalWinding DiskCovering.N26.Lower.Classification Classification.ActualCentral
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock
open scoped BigOperators Classical
noncomputable section
variable {R : ℝ} {D : RadialStrictVoronoiCover 26 R} (A : Frame D.center D.rho D.boundary)
    (s9 : A.rim.size=9) (hb : D.B=16) (cap : R≤workingUpper)

include cap in
private theorem coord_box {w : List Nat} {full} (geo : Window A s9 hb w full) (i : T) (v : ℚ) :
    (v:ℝ)*placement A s9 hb w i≤(error i v:ℝ) := by
  by_cases half : i.val<18
  · let j : V := ⟨i.val,by omega⟩
    have h := DiskCovering.N26.Lower.B16.K9.Residual.B16Nine.WindingLinear.coordinate_bound A s9 cap j v
    simpa [placement,half,j,error,DiskCovering.N26.Lower.B16.K9.Residual.B16Nine.WindingLinear.correction] using h
  by_cases anchor : i.val<34
  · have range := (actual_arcs A s9 hb cap).1 (at16 (i.val-18))
    rw [placement,dite_eq_right half,ite_eq_left anchor,error,ite_eq_right half,ite_eq_left anchor]
    rcases le_total 0 v with pos|neg
    · rw [max_eq_right pos];push_cast
      exact mul_le_mul_of_nonneg_left range.2 (by exact_mod_cast pos)
    · rw [max_eq_left neg];push_cast;simp
      exact mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast neg) range.1
  · rw [placement,dite_eq_right half,ite_eq_right anchor,error,ite_eq_right half,ite_eq_right anchor]
    push_cast
    calc
      (v:ℝ)*startTurn A s9 hb w ≤ |(v:ℝ)*startTurn A s9 hb w| := le_abs_self _
      _ = |(v:ℝ)| * |startTurn A s9 hb w| := abs_mul _ _
      _ ≤ |(v:ℝ)| * (1/8) := mul_le_mul_of_nonneg_left (start_small A s9 hb cap geo) (abs_nonneg _)
      _ = _ := by ring

def Entry.active (e : Entry) (m : Nat) (pos : Shell → DiskCovering.N26.Lower.Candidate.Anchor) (width : Shell → Nat) : Bool :=
  checkWord e.word pos width && Winding.Residual.B16NineWinding.members e.role pos && e.rows.all (fun q => q.1.found m)

private theorem active_owners {r : Role}
    (ok : Winding.Residual.B16NineWinding.members r (position A s9 hb)=true) : (r.atCover A s9).fits A s9 := by
  have real (i : Shell) : pinMap A s9 hb (position A s9 hb (finRotate 9 i))=owner A s9 i := by
    rw [position,Equiv.apply_symm_apply]
    change A.supportOwner ((finRotate A.rim.size).symm (Fin.cast s9.symm (finRotate 9 i)))=
      A.supportOwner (Fin.cast s9.symm i)
    have turn : Fin.cast s9.symm (finRotate 9 i)=finRotate A.rim.size (Fin.cast s9.symm i) :=
      DiskCovering.Geometry.FiniteComplex.FiniteCyclicRecurrence.finCongr_rotate s9.symm i
    rw [turn,Equiv.symm_apply_apply]
  obtain ⟨same,distinct⟩ := Bool.and_eq_true_iff.mp ok
  refine ⟨rfl,fun i => ?_,fun i hi j hj eq => ?_⟩
  · rw [←real,←real]
    exact congrArg _ (beq_iff_eq.mp (List.all_eq_true.mp same i (List.mem_finRange _)))
  · apply of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp distinct i hi) j hj)
    apply (pinMap A s9 hb).injective
    simpa only [real] using eq

private theorem sum_upper (w : List Nat) (r : Role) (qs : List (Constraint × Nat)) (x : T → ℝ)
    (sound : ∀q∈qs,value (q.1.form w r) x≤(q.1.cost r:ℝ)) :
    value (Entry.vector ⟨w,r,qs⟩) x≤(Entry.cost ⟨w,r,qs⟩:ℝ) := by
  induction qs with
  | nil => simp [Entry.vector,Entry.cost,total,zero,value]
  | cons q qs ih =>
    have v := sound q (by simp)
    have t := ih (fun z h => sound z (List.mem_cons_of_mem q h))
    have scale := mul_le_mul_of_nonneg_left v (by positivity : 0≤(((q.2:ℚ)/1000000:ℚ):ℝ))
    rcases q with ⟨c,p⟩
    simp only [Entry.vector,Entry.cost,List.map_cons,total,List.foldr_cons,add_real,mul_real,
      List.sum_cons,Rat.cast_add,Rat.cast_mul] at t ⊢
    exact add_le_add scale t

include cap in
theorem excluded (hm : D.m=26)
    (full : originalBlock A.root=DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.interiorSites D.center) (e : Entry)
    (accept : e.checked=true) :
    e.active (code (actualFaces A s9)) (position A s9 hb) (fun i => Ring.Residual.B16Ring.Winding.step D A hb (Fin.cast s9.symm i))≠true := by
  intro h
  obtain ⟨entryOK,angular⟩ := Bool.and_eq_true_iff.mp accept
  obtain ⟨first,rows⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨word,owners⟩ := Bool.and_eq_true_iff.mp first
  have geom := window_of_check A s9 hb cap hm full word
  have fit := active_owners A s9 hb owners
  let x := placement A s9 hb e.word
  have pay : value e.vector x≤(e.cost:ℝ) := sum_upper e.word e.role e.rows x
    (fun q hq => valid A s9 hb cap geom fit q.1 (List.all_eq_true.mp entryOK q hq)
      (List.all_eq_true.mp rows q hq))
  let diff (i : T) := halfSum 18 i-e.vector i
  have strict : (e.cost:ℝ)+∑i,(error i (diff i):ℝ)<1 := by exact_mod_cast of_decide_eq_true angular
  have bound := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => coord_box A s9 hb cap geom i (diff i))
  have exp : value (halfSum 18) x-value e.vector x=∑i,(diff i:ℝ)*x i := by
    simp only [value,diff,Rat.cast_sub,sub_mul,Finset.sum_sub_distrib]
  have tgt : 1≤value (halfSum 18) x := target A s9 hb cap e.word hm
  change (∑i,(diff i:ℝ)*x i)≤_ at bound
  linarith

end
end DiskCovering.N26.Lower.B16.K9.Linked.Residual.B16NineLinked
