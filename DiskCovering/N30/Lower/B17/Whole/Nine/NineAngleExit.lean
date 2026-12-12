module

public import DiskCovering.N30.Lower.B17.Whole.Nine.NineAngleData
public import DiskCovering.N30.Lower.B17.Whole.Nine.NineAngleCircle

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Whole.Nine.NineAngleExit
open Root (radius_lt_upperRadius upperRadius upperRadiusQ)
open DiskCovering.Geometry.Basic (cross dot)
open DiskCovering.N30.Lower.B17.Whole.Nine.NineAnnulus NineAnnulus.Chart NineAnnulus.Prices DiskCovering.N30.Lower.B17.Whole.Nine.NineAnnulusWords DiskCovering.N30.Lower.B17.Whole.Nine.NineAnnulusFees DiskCovering.N30.Lower.B17.Whole.Nine.NineAngleProof DiskCovering.N30.Lower.B17.Whole.Nine.NineAngleCircle
open Energy.Analytic.QuadraticSimplex DiskCovering.N30.Lower.B17.Whole.Nine.NineAngleRange Exact.Interval
open scoped BigOperators

noncomputable section
private theorem sum_average {E : Type*} [Fintype E] (x : I→ℝ) (f : E→I→I→ℝ) :
    average x (fun i j=>∑e,f e i j)=∑e,average x (f e):=by
  unfold average
  simp_rw [Finset.mul_sum]
  calc
    _=∑i,∑e,∑j,x i*x j*f e i j:=Finset.sum_congr rfl (fun i _=>Finset.sum_comm)
    _=_:=Finset.sum_comm

theorem angular_floor (c : Certificate) (accepted : accept c=true) {r : ℝ}
    (T : Realized (word DiskCovering.N30.Lower.B17.Whole.Nine.NineResidual.angular) r) : (c.target:ℝ)≤
      Energy.Schur.Exact.HermitianSchur.eval (point T) (Classification.UnifiedKernels.OriginalTerms.blockTerms (entries c)):=by
  obtain ⟨_,angleOk⟩:=Bool.and_eq_true_iff.mp accepted
  obtain ⟨ranges,payment⟩:=Bool.and_eq_true_iff.mp angleOk
  obtain ⟨index,positive⟩:=Bool.and_eq_true_iff.mp payment
  have all:=of_decide_eq_true ranges
  obtain ⟨g,total,ranges⟩:=T.angles
  let x:=lambda g
  have dom:=geometry g total (fun i=>⟨(ranges i).1,by simpa [cap] using (ranges i).2.1⟩)
  let z:=zeta c
  let V (e : Pair):=2*eval (cosWeight c e) (sinWeight c e) (anchor c e)
  let W (e : Pair):=2*eval (sinWeight c e) (-(cosWeight c e)) (anchor c e)
  let polynomial (e : Pair):=polar (z e) (V e) (W e) (row c e).eta
  let lhs (e : Pair):=2*eval (cosWeight c e) (sinWeight c e) (angle g e)
  have envelope (e : Pair) : average x (polynomial e)≤lhs e:=by
    obtain ⟨range,tree⟩:=Bool.and_eq_true_iff.mp (all e)
    obtain ⟨lo,a,b,hi⟩:=of_decide_eq_true range
    have h:=quadratic (cosWeight c e) (sinWeight c e) (row c e).eta (anchor c e) (angle g e)
      ⟨by exact_mod_cast a,by exact_mod_cast b⟩ (dom.2.2 e).1 (fun u hu=>by
        simpa only [Rat.cast_neg] using sound _ _ _ _ _ _ ⟨lo,a.trans b,hi⟩ tree hu)
    rw [show average x (polynomial e)=V e+W e*(∑i,x i*z e i)+(row c e).eta*(∑i,x i*z e i)^2
      from polar_representation _ _ dom.2.1 _ _ _,(dom.2.2 e).2 c]
    exact h
  let m (i j : I):=(trace c:ℝ)-c.target+∑e,polynomial e i j
  have cmp (i j : I) : (matrix c i j:ℝ)≤m i j:=by
    apply (show (matrix c i j:ℝ)≤(coeff c i j:ℝ) by exact_mod_cast coeff_le c index i j).trans
    simp only [coeff,Rat.cast_add,Rat.cast_sub,Rat.cast_sum,m]
    apply add_le_add_right
    apply Finset.sum_le_sum
    intro e _
    have range:=of_decide_eq_true (Bool.and_eq_true_iff.mp (all e)).1
    have h:=polar_le c e (abs_le.mpr ⟨range.1.trans range.2.1,range.2.2.1.trans range.2.2.2⟩) i j (z e) (zeta_mem c e)
    simpa only [Rat.cast_neg] using h
  have pos:=Energy.Simplex.SimplexCopositive.check_sound (matrix c) _ positive x dom.1
  have lower:=average_mono x dom.1 (fun i j=>(matrix c i j:ℝ)) m cmp
  have rearrange : average x (fun i j=>(matrix c i j:ℝ))=Energy.Graph.JointQuadraticForm.qEval (matrix c) x:=by
    unfold average Energy.Graph.JointQuadraticForm.qEval
    apply Finset.sum_congr rfl;intro i _;apply Finset.sum_congr rfl;intro j _;ring
  rw [rearrange] at lower
  have sumEq : average x m=(trace c:ℝ)-c.target+∑e,average x (polynomial e):=by
    exact (average_add _ _ _).trans (congrArg₂ (·+·) (average_const x dom.2.1 _) (sum_average x polynomial))
  have near : ∀e:Pair,dot (T.pin e.val.1) (T.pin e.val.2)=Real.cos (angle g e) ∧
      cross (T.pin e.val.1) (T.pin e.val.2)=Real.sin (angle g e):=
    cos_sin T g (fun i=>(ranges i).2.2)
  have value : Energy.Schur.Exact.HermitianSchur.eval (point T) (Classification.UnifiedKernels.OriginalTerms.blockTerms (entries c))=
      (trace c:ℝ)+∑e,lhs e:=by
    rw [Classification.UnifiedKernels.OriginalTerms.eval_block,entries,List.map_append,List.sum_append]
    simp only [List.map_ofFn,List.sum_ofFn,List.map_map,Function.comp_apply,sum_list]
    apply congrArg₂ (·+·)
    · unfold trace;push_cast
      apply Finset.sum_congr rfl;intro i _
      simp only [Classification.UnifiedKernels.OriginalTerms.Entry.value,ite_true,pin_at,T.unit,mul_one]; push_cast; rfl
    · apply Finset.sum_congr rfl;intro e _
      have ne:pin e.val.1≠pin e.val.2:=fun h=>e.property.ne (Fin.ext (by have t:=congrArg Fin.val h;dsimp [pin] at t;omega))
      simp only [Classification.UnifiedKernels.OriginalTerms.Entry.value,ne,ite_false,pin_at,(near e).1,(near e).2,Rat.cast_neg,lhs,eval];ring
  rw [value]
  have upper:=Finset.sum_le_sum (s:=Finset.univ) (fun e _=>envelope e)
  linarith only [pos,lower,sumEq,upper]

theorem excludes {r : ℝ} (T : Realized (word DiskCovering.N30.Lower.B17.Whole.Nine.NineResidual.angular) r) (lo : 0≤r) (hi : r≤upperRadius) : False:=by
  let c:=DiskCovering.N30.Lower.B17.Whole.Nine.NineAngleData.data
  have ok:=DiskCovering.N30.Lower.B17.Whole.Nine.NineAngleData.paid
  apply Classification.UnifiedKernels.HermitianBudget.sound upperRadiusQ c.target (system _ (price c)) (Classification.UnifiedKernels.OriginalTerms.blockTerms (entries c))
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).2 (point T)
    (physical_rows _ T lo hi) (angular_floor c ok T)

open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.Outer.SeventeenProfile DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
theorem original {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
    (whole : originalBlock M.root=Q M.diagram) (hm : M.diagram.m=30) (hb : M.diagram.B=17) (hk : P.size=9)
    (S : Classification.OriginalShape.Shape M P) (four : (deepSites M.diagram.center).card=4) : False:=by
  obtain ⟨_,_,_,_,T,_⟩:=DiskCovering.N30.Lower.B17.Whole.Nine.NineResidual.only_angular M P whole hm hb hk S four
  exact excludes T M.diagram.radius_nonneg (M.diagram.rho_lt.trans radius_lt_upperRadius).le
end
end DiskCovering.N30.Lower.B17.Whole.Nine.NineAngleExit
