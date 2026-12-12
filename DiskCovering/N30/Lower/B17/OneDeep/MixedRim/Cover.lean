module

public import DiskCovering.N30.Lower.B17.OneDeep.MixedRim.UnitCap
public import DiskCovering.N30.Lower.Classification.NineRimChords
public import DiskCovering.N30.Lower.B16.OneDeep.Transfer

@[expose] public section

namespace DiskCovering.N30.Lower.B17.OneDeep.MixedRim
open Root (radius radius_lt_upperRadius upperRadius upperRadiusQ)
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N30.Lower.Classification Classification.PhysicalRim Classification.TwoFanFootprints
open DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open scoped BigOperators Classical
noncomputable section

/-- Each edge may use its own interval or the single cap of its owner.
All unused intervals have width zero. -/
theorem grouped {k : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (size : 0<k) (p : Fin k→Point) (id : Fin k→ι) (s : Fin k→Cap) (g : ι→Cap)
    (hp : ∀i,0<length (p i))
    (left : ∀i,sqDist (ray (p i)) (s i).point≤(s i).radius^2 ∧
      sqDist (ray (p (finRotate k i))) (s i).point≤(s i).radius^2)
    (right : ∀i,sqDist (ray (p i)) (g (id i)).point≤(g (id i)).radius^2 ∧
      sqDist (ray (p (finRotate k i))) (g (id i)).point≤(g (id i)).radius^2)
    (turn : ∀i,DiskCovering.Geometry.Basic.SignedAngle.value (p i) (p (finRotate k i))<Real.pi)
    (wind : 2*Real.pi≤∑ i,DiskCovering.Geometry.Basic.SignedAngle.value (p i) (p (finRotate k i))) :
    Real.pi≤∑ o,min (∑ i∈Finset.univ.filter (fun j=>id j=o),(s i).t) (g o).t := by
  let bill (o : ι):=∑ i∈Finset.univ.filter (fun j=>id j=o),(s i).t
  let localFee (o : ι):=bill o≤(g o).t
  let ix (n : ℕ):=(finRotate k)^[n] (⟨0,size⟩:Fin k)
  let C : Fin k⊕ι→Cap:=Sum.elim (fun i=>if localFee (id i) then s i else Cap.zero)
    (fun o=>if localFee o then Cap.zero else g o)
  let who (j : ℕ) : Fin k⊕ι:=if localFee (id (ix j)) then .inl (ix j) else .inr (id (ix j))
  let v (j : ℕ):=ray (p (ix j))
  have next (j : ℕ): ix (j+1)=finRotate k (ix j):=Function.iterate_succ_apply' _ _ _
  have base (j : Fin k) : ix j.val=j:=by
    apply Fin.ext
    simp only [ix,DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_iterate_val,zero_add,Nat.mod_eq_of_lt j.isLt]
  have step (j : ℕ) : DiskCovering.Geometry.Basic.AngleIncrement.signedIncrement (v j) (v (j+1))=
      DiskCovering.Geometry.Basic.SignedAngle.value (p (ix j)) (p (finRotate k (ix j))):=by
    change DiskCovering.Geometry.Basic.AngleIncrement.signedIncrement (ray (p (ix j))) (ray (p (ix (j+1))))=_
    rw [next,ray_increment (hp _) (hp _)]
  have both (j : ℕ) : sqDist (v j) (C (who j)).point≤(C (who j)).radius^2 ∧
      sqDist (v (j+1)) (C (who j)).point≤(C (who j)).radius^2:=by
    by_cases one : localFee (id (ix j))
    · simpa only [who,C,ite_eq_left one,Sum.elim_inl,v,next] using left (ix j)
    · simpa only [who,C,ite_eq_right one,Sum.elim_inr,v,next] using right (ix j)
  have W:=Energy.SupportCapacity.PolygonRayCover.one_le_sum_widths v who (fun l=>(C l).point) (fun l=>(C l).radius) k size
    (fun j _=>by change 0<length (ray _);rw [ray_length (hp _)];norm_num)
    (by rw [←Fin.sum_univ_eq_sum_range _ k];exact wind.trans_eq (Finset.sum_congr rfl (fun i _=>by rw [step,base])))
    (fun j _=>(step j).trans_lt (turn _))
    (fun l=>(C l).physical.1) (fun l=>(C l).physical.2.1)
    (fun j _=>(both j).1) (fun j _=>(both j).2)
  simp_rw [fun l=>(C l).physical.2.2] at W
  rw [←Finset.sum_div] at W
  have bound : Real.pi≤∑ l,(C l).t:=by simpa only [one_mul] using ((le_div_iff₀ Real.pi_pos).mp W)
  rw [Fintype.sum_sum_type] at bound
  let pay (i : Fin k):=if localFee (id i) then (s i).t else 0
  have split : (∑ i : Fin k,(C (.inl i)).t) =∑ o,if localFee o then bill o else 0 := by
    have eq : (∑ i : Fin k,(C (.inl i)).t)=∑ i,pay i:=by
      apply Finset.sum_congr rfl
      intro i _
      by_cases b : localFee (id i) <;> simp [C,pay,b,Cap.zero]
    rw [eq,←Finset.sum_fiberwise_of_maps_to (s:=Finset.univ) (t:=Finset.univ) (g:=id)
      (fun _ _=>Finset.mem_univ _) pay]
    apply Finset.sum_congr rfl
    intro o _
    by_cases b : localFee o
    · rw [ite_eq_left b]
      apply Finset.sum_congr rfl
      intro j hj
      simp [pay,(Finset.mem_filter.mp hj).2,b]
    · rw [ite_eq_right b]
      apply Finset.sum_eq_zero
      intro j hj
      simp [pay,(Finset.mem_filter.mp hj).2,b]
  rw [split,←Finset.sum_add_distrib] at bound
  refine bound.trans_eq (Finset.sum_congr rfl (fun o _=>?_))
  change (if localFee o then bill o else 0)+(C (.inr o)).t=min (bill o) (g o).t
  by_cases b : localFee o
  · simp [b,C,Cap.zero,min_eq_left (show bill o≤(g o).t from b)]
  · have le : (g o).t≤bill o:=le_of_not_ge b
    simp [b,C,min_eq_right le]

variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))

def totalFee (o : Fin M.diagram.B) : ℝ := ∑ i∈B16.OneDeep.edges M.diagram P o,
  (DiskCovering.N30.Lower.B17.OneDeep.Eleven.endpointFee (DiskCovering.N30.Lower.B17.OneDeep.Eleven.outer M P i) (DiskCovering.N30.Lower.B17.OneDeep.Eleven.rad M P i)+
    DiskCovering.N30.Lower.B17.OneDeep.Eleven.endpointFee (DiskCovering.N30.Lower.B17.OneDeep.Eleven.outer M P i) (DiskCovering.N30.Lower.B17.OneDeep.Eleven.rad M P (finRotate P.size i)))/2

def outerAngle (o : Fin M.diagram.B) : ℝ :=
  Real.arcsin (2/length (scaledSite M.diagram (M.diagram.boundary.owner o)))

def rimHalf (i : Fin P.size) : ℝ := DiskCovering.Geometry.Basic.VectorAngle.angle (M.diagram.center (P.vertex i))
    (M.diagram.center (P.vertex (finRotate P.size i)))/2

def groupHalf (o : Fin M.diagram.B) : ℝ := ∑ i∈B16.OneDeep.edges M.diagram P o,rimHalf M P i

theorem angular_cover (size : 0<P.size) (hw : (∑ i,DiskCovering.Geometry.Basic.SignedAngle.turn (carrier P i) (carrier P (finRotate P.size i)))=1) :
    Real.pi≤∑ o,min (groupHalf M P o) (outerAngle M o) := by
  let D:=M.diagram
  let p:=Classification.TwoFanSupportAngles.shell P
  let f:=owner D P
  let u:=upperRadius
  let radius:=2*u
  let O (o : Fin D.B):=D.center (D.boundary.owner o)
  have ru : D.rho<u:=D.rho_lt.trans radius_lt_upperRadius
  have low : u<1/3:=by norm_num [u,upperRadius,upperRadiusQ]
  have pos : 0<u:=DiskCovering.N30.Lower.B17.OneDeep.Eleven.u_pos
  have hp (i : Fin P.size) : 0<length (p i):=by
    have h:=DiskCovering.Geometry.CentralPatch.CentralBarrier.shell_far D.covering (Finset.mem_inter.mp (P.vertex_mem i)).2
    change 0<length (D.center (P.vertex i))
    linarith only [h,ru,low]
  have near (o : Fin D.B) : radius<length (O o):=by
    have h:=boundary_center_far D.covering (D.boundary.owner_boundary o)
    change 2*u<length (D.center (D.boundary.owner o))
    linarith only [h,ru,low]
  have small (i : Fin P.size) : DiskCovering.Geometry.Basic.VectorAngle.angle (p i) (p (finRotate P.size i))<Real.pi:=by
    have cap:=Classification.NineRimChords.boundary_step D ru P i
    rw [DiskCovering.Geometry.Basic.SignedAngle.abs_turn] at cap
    have t:=(div_le_iff₀ (show 0<2*Real.pi by positivity)).mp cap
    exact lt_of_le_of_lt t (by linarith only [Real.pi_pos])
  choose edge sizeE leg leg' using fun i=>edge_cap (hp i) (hp _) (small i)
  choose own sizeG rods using fun o=>owner_cap (show 0≤radius by dsimp only [radius];positivity) (near o)
  have groupRods (i : Fin P.size) :
      sqDist (ray (p i)) (own (f i)).point≤(own (f i)).radius^2 ∧
      sqDist (ray (p (finRotate P.size i))) (own (f i)).point≤(own (f i)).radius^2:=by
    have orig:=Classification.TwoFanSupportAngles.outer_rods P i
    have allowance : (2*D.rho)^2≤radius^2:=pow_le_pow_left₀ (by linarith only [D.radius_nonneg])
      (by dsimp only [radius];linarith only [ru]) 2
    have idO : O (f i)=D.center (P.support i):=congrArg D.center (owner_id D P i)
    exact ⟨rods (f i) (p i) (hp _) (idO.symm ▸ orig.1.trans allowance),
      rods (f i) (p (finRotate P.size i)) (hp _) (idO.symm ▸ orig.2.trans allowance)⟩
  have origWind:=Classification.TwoFanSupportAngles.total P ru hw
  have result:=grouped size p f edge own hp (fun i=>⟨leg i,leg' i⟩) groupRods
    (fun i=>(le_abs_self _).trans_lt ((DiskCovering.Geometry.Basic.SignedAngle.abs_value _ _).trans_lt (small i))) origWind.symm.le
  refine result.trans (Finset.sum_le_sum (fun o _=>min_le_min ?_ ?_))
  · exact (Finset.sum_congr rfl (fun i _=>sizeE i)).le
  · rw [sizeG]
    apply le_of_eq
    change Real.arcsin (2*u/length (O o))=Real.arcsin (2/length (scaledSite D (D.boundary.owner o)))
    rw [DiskCovering.N30.Lower.B17.OneDeep.Eleven.scaled_length]
    congr 1
    have op : 0<length (O o):=lt_trans (show 0<radius by dsimp only [radius];positivity) (near o)
    change 2*u/length (O o)=2/(length (O o)/u)
    field_simp [op.ne',pos.ne']

theorem cover (size : 0<P.size) (hw : (∑ i,DiskCovering.Geometry.Basic.SignedAngle.turn (carrier P i) (carrier P (finRotate P.size i)))=1) :
    Real.pi≤∑ o,min (totalFee M P o) (outerAngle M o) := by
  refine (angular_cover M P size hw).trans (Finset.sum_le_sum (fun o _=>min_le_min ?_ (le_refl _)))
  exact Finset.sum_le_sum (fun i _=>div_le_div_of_nonneg_right (DiskCovering.N30.Lower.B17.OneDeep.Eleven.rim_angle_fee M P i) (by norm_num))

theorem weighted (size : 0<P.size) (hw : (∑ i,DiskCovering.Geometry.Basic.SignedAngle.turn (carrier P i) (carrier P (finRotate P.size i)))=1)
    (w : ℝ) (nn : 0≤w) (theta : Fin M.diagram.B→ℝ) (ht : ∀o,theta o∈Set.Icc (0:ℝ) w) :
    w*Real.pi≤∑ o,((w-theta o)*totalFee M P o+theta o*outerAngle M o) := by
  have lo:=mul_le_mul_of_nonneg_left (cover M P size hw) nn
  rw [Finset.mul_sum] at lo
  apply lo.trans (Finset.sum_le_sum ?_)
  intro o _
  let a:=totalFee M P o
  let b:=outerAngle M o
  have x:=mul_le_mul_of_nonneg_left (min_le_left a b) (sub_nonneg.mpr (ht o).2)
  have y:=mul_le_mul_of_nonneg_left (min_le_right a b) (ht o).1
  change w*min a b≤(w-theta o)*a+theta o*b
  linarith only [x,y]

end
end DiskCovering.N30.Lower.B17.OneDeep.MixedRim
