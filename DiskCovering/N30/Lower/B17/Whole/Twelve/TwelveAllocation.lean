module

public import DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveOwner

@[expose] public section

namespace DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveAllocation
open DiskCovering.Geometry.Basic (length sqNorm vsub)
open DiskCovering.N30.Lower.Classification Classification.TwoFanFootprints DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.N30.Lower.B17.OneDeep DiskCovering.Geometry.Circle.HarmonicCircleMass
open scoped BigOperators Classical
noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
variable (z : Fin M.diagram.m) (o : Fin M.diagram.B)

def shell (i : Fin P.size) := scaledSite M.diagram (P.vertex i)
def ownerRadius := length (scaledSite M.diagram (M.diagram.boundary.owner o))
def cap (i : Fin P.size) := capMass DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveMass.b DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveMass.c (OneDeep.Eleven.rad M P i)
  (length (vsub (shell M P i) (scaledSite M.diagram z))) (sqNorm (scaledSite M.diagram z))
def window := OneDeep.DiskMass.envelope DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveMass.b DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveMass.c 3 (ownerRadius M o)
  (length (vsub (scaledSite M.diagram (M.diagram.boundary.owner o)) (scaledSite M.diagram z))) OneDeep.Eleven.E
def leg (i : Fin P.size) : ℝ := OneDeep.GroupWindow.legs M.diagram P o i
def spoke (i : Fin P.size) : ℝ := OneDeep.GroupWindow.share M.diagram P z o i
def fee (i : Fin P.size) := OneDeep.Eleven.endpointFee (ownerRadius M o) (OneDeep.Eleven.rad M P i)

/-- One orientation of each true rim edge contributes its two labelled endpoint incidences. -/
theorem legs_sum (f : Fin P.size → ℝ) :
    (∑ i, leg M P o i*f i) =
      ∑ i∈B16.OneDeep.edges M.diagram P o, (f i+f (finRotate P.size i)) := by
  let p (i : Fin P.size) : ℝ := if owner M.diagram P i=o then 1 else 0
  let prev := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous P
  let rot := finRotate P.size
  have expand (i : Fin P.size) : leg M P o i=p i+p (prev i) := by
    change (((if owner M.diagram P i=o then 1 else 0) +
      (if owner M.diagram P (prev i)=o then 1 else 0) : ℕ) : ℝ) = p i+p (prev i)
    by_cases e : owner M.diagram P i=o <;> by_cases d : owner M.diagram P (prev i)=o <;>
      norm_num [p,e,d]
  have cancel (i : Fin P.size) : prev (rot i)=i := rot.symm_apply_apply i
  have shift : (∑ i,p (prev i)*f i)=∑ i,p i*f (rot i) := by
    have r := Equiv.sum_comp rot (fun i=>p (prev i)*f i)
    simpa only [cancel] using r.symm
  simp only [expand,add_mul,Finset.sum_add_distrib,shift,B16.OneDeep.edges,Finset.sum_filter]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro i _ <;>
    by_cases h : owner M.diagram P i=o <;> simp [p,h,rot]

theorem fee_sum : (∑ i,leg M P o i*fee M P o i)=2*OneDeep.MixedRim.totalFee M P o := by
  rw [legs_sum,OneDeep.MixedRim.totalFee,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have id := (Finset.mem_filter.mp hi).2
  have same : OneDeep.Eleven.outer M P i=ownerRadius M o := by
    rw [OneDeep.Eleven.outer,ownerRadius,←id,owner_id]
  rw [same]
  unfold fee
  ring

theorem total_legs : (∑ i,leg M P o i)=2*((B16.OneDeep.edges M.diagram P o).card:ℝ) := by
  have h := legs_sum M P o (fun _=>1)
  simp only [mul_one,one_add_one_eq_two,Finset.sum_const,nsmul_eq_mul] at h
  linarith only [h]

theorem total_spokes :
    (∑ i,spoke M P z o i)=2*(DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveOwner.count M P z o .neighbors:ℝ)+DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveOwner.count M P z o .mixed := by
  simp only [spoke,←Nat.cast_sum,DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveOwner.count]
  exact_mod_cast OneDeep.GroupWindow.ends_by_owner M.diagram P z o

/-- The upper bound for a named neighbor and the upper bound for an exterior endpoint
may both depend on this owner's radius. The source and the radius-three window keep
the same physical eccentricity and the same two field coefficients. -/
theorem owner_le {near far : ℝ}
    (loc : ∀ i : Fin P.size, 0 < leg M P o i →
       (DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveMass.w-DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveOwner.theta M P z o)*fee M P o i+DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveMass.shellPhi M P i+
       (if P.vertex i∈neighbors M.diagram.center z then
         (DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveMass.mu-DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveOwner.eta M P z o)*cap M P z i else 0) ≤
       (if P.vertex i∈neighbors M.diagram.center z then near else far)) :
    DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveMass.ownerBill M P z (DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveOwner.theta M P z) (DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveOwner.q M P z) o ≤
       OneDeep.Eleven.beta OneDeep.Eleven.Scalar.Q (ownerRadius M o)+DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveMass.ownerPhi M o+
       DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveOwner.theta M P z o*OneDeep.MixedRim.outerAngle M o+
       DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveOwner.eta M P z o/2*(OneDeep.GroupWindow.limit M.diagram P z o:ℝ)*window M z o+
       ((DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveOwner.count M P z o .neighbors:ℝ)+(DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveOwner.count M P z o .mixed:ℝ)/2)*near+
       ((DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveOwner.count M P z o .exterior:ℝ)+(DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveOwner.count M P z o .mixed:ℝ)/2)*far := by
  let th:=DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveOwner.theta M P z o
  let et:=DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveOwner.eta M P z o
  let W:=DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveMass.w
  let mu:=DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveMass.mu
  let l:=leg M P o
  let s:=spoke M P z o
  let f:=fee M P o
  let v:=DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveMass.shellPhi M P
  let c:=cap M P z
  have point (i : Fin P.size) :
      (W-th)*(l i*f i)+l i*v i+(mu-et)*(s i*c i) ≤ s i*near+(l i-s i)*far := by
    have n : 0≤l i := Nat.cast_nonneg _
    by_cases h : 0<l i
    · have charged := mul_le_mul_of_nonneg_left (loc i h) n
      by_cases hit : P.vertex i∈neighbors M.diagram.center z
      · have eq : s i=l i := by simp only [s,spoke,l,leg,OneDeep.GroupWindow.share,ite_eq_left hit]
        rw [eq]
        simp only [ite_eq_left hit] at charged
        change l i*((W-th)*f i+v i+(mu-et)*c i)≤l i*near at charged
        linarith only [charged]
      · have eq : s i=0 := by simp only [s,spoke,OneDeep.GroupWindow.share,ite_eq_right hit,Nat.cast_zero]
        rw [eq]
        simp only [ite_eq_right hit,add_zero] at charged
        change l i*((W-th)*f i+v i)≤l i*far at charged
        linarith only [charged]
    · have zero : l i=0 := le_antisymm (le_of_not_gt h) n
      have none : s i=0 := by
        by_cases e : P.vertex i∈neighbors M.diagram.center z
        · simpa only [s,spoke,l,leg,OneDeep.GroupWindow.share,ite_eq_left e] using zero
        · simp only [s,spoke,OneDeep.GroupWindow.share,ite_eq_right e,Nat.cast_zero]
      simp [zero,none]
  have total := Finset.sum_le_sum (s:=Finset.univ) (fun i _=>point i)
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.sum_mul,Finset.sum_sub_distrib] at total
  have inc := total_spokes M P z o
  have all := total_legs M P o
  have fsum := fee_sum M P o
  have cs := OneDeep.EdgeGroups.group_count M.diagram P z o
  have cc : ((B16.OneDeep.edges M.diagram P o).card:ℝ)=(DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveOwner.count M P z o .neighbors:ℝ)+
      (DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveOwner.count M P z o .exterior:ℝ)+(DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveOwner.count M P z o .mixed:ℝ) := by
    exact_mod_cast cs.symm
  change (∑i,s i)=_ at inc
  change (∑i,l i)=_ at all
  change (∑i,l i*f i)=_ at fsum
  change (W-th)*(∑i,l i*f i)+(∑i,l i*v i)+(mu-et)*(∑i,s i*c i)≤
    (∑i,s i)*near+((∑i,l i)-(∑i,s i))*far at total
  rw [fsum,inc,all,cc] at total
  have inv : mu≠0 := by norm_num [mu,DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveMass.mu]
  have qeq : mu*DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveOwner.q M P z o=mu-et := by
    change mu*(1-et/mu)=mu-et
    field_simp [inv]
  have rem : mu*(1-DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveOwner.q M P z o)=et := by linarith only [qeq]
  change OneDeep.Eleven.beta OneDeep.Eleven.Scalar.Q (ownerRadius M o)+DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveMass.ownerPhi M o+
    (∑i,l i*v i/2)+((W-th)*OneDeep.MixedRim.totalFee M P o+th*OneDeep.MixedRim.outerAngle M o)+
    (mu/2)*(DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveOwner.q M P z o*(∑i,s i*c i)+(1-DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveOwner.q M P z o)*
      (OneDeep.GroupWindow.limit M.diagram P z o:ℝ)*window M z o)≤_
  rw [←Finset.sum_div]
  have sep : (mu/2)*(DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveOwner.q M P z o*(∑i,s i*c i)+(1-DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveOwner.q M P z o)*
      (OneDeep.GroupWindow.limit M.diagram P z o:ℝ)*window M z o) =
      (mu-et)/2*(∑i,s i*c i)+et/2*(OneDeep.GroupWindow.limit M.diagram P z o:ℝ)*window M z o := by
    linear_combination (∑i,s i*c i)/2*qeq+((OneDeep.GroupWindow.limit M.diagram P z o:ℝ)*window M z o/2)*rem
  rw [sep]
  dsimp only [th,et,W,mu] at total ⊢
  linarith only [total]

end
end DiskCovering.N30.Lower.B17.Whole.Twelve.TwelveAllocation
