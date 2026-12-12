module

public import DiskCovering.N30.Lower.B17.OneDeep.ElevenNumbers

@[expose] public section

namespace DiskCovering.N30.Lower.B17.OneDeep.Eleven
open Root (radius_lt_upperRadius upperRadius upperRadiusQ)
open DiskCovering.Geometry.Basic (length length_le_of_sq_le)
open DiskCovering.N30.Lower.Classification Classification.TwoFanFootprints DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open scoped BigOperators Classical
noncomputable section

namespace Scalar

theorem Qeq : (Q:ℝ)=upperRadius⁻¹:=by norm_num [Q,upperRadius,upperRadiusQ]

theorem amount_rings (t : ℝ) : amount rings t=phi t := by
  simp [amount,rings,phi,radii,weight,Fin.sum_univ_succ]

theorem amount_outer (t : ℝ) : amount outerRings t=outerWeight*beta Q t+phi t := by
  change ((60698321/20000000:ℚ):ℝ)*beta Q t+amount rings t=_
  rw [amount_rings]
  norm_num [outerWeight]

end Scalar

variable {ρ : ℝ} (M : StrictModel ρ)

theorem owner_range (o : Fin M.diagram.B) :
    length (scaledSite M.diagram (M.diagram.boundary.owner o))∈Set.Icc (((Scalar.Q-1:ℚ):ℝ)) (Scalar.Q:ℝ) := by
  let D:=M.diagram
  have mem:=(D.boundary.owner_range _).mpr ⟨o,rfl⟩
  have low:=boundary_center_far D.covering mem
  have hU:=D.rho_lt.trans radius_lt_upperRadius
  have high : length (D.center (D.boundary.owner o))≤1:=length_le_of_sq_le (by norm_num)
    (by linarith only [D.radial_wall (D.boundary.owner o),sq_nonneg D.rho])
  rw [scaled_length,Rat.cast_sub,Rat.cast_one,Scalar.Qeq]
  constructor
  · apply (le_div_iff₀ u_pos).mpr
    have id : (upperRadius⁻¹-1)*upperRadius=1-upperRadius:=by field_simp [u_pos.ne']
    rw [id]
    linarith only [low,hU]
  · exact (div_le_iff₀ u_pos).mpr ((inv_mul_cancel₀ u_pos.ne').symm ▸ high)

theorem actual_arc (o : Fin M.diagram.B) :
    M.diagram.halfArc o≤beta Scalar.Q (length (scaledSite M.diagram (M.diagram.boundary.owner o))) := by
  let D:=M.diagram
  let l:=length (D.center (D.boundary.owner o))
  have h:=B16.OneDeep.owner_product D o
  have cap:=pow_le_pow_left₀ D.radius_nonneg (D.rho_lt.trans radius_lt_upperRadius).le 2
  have lower:=boundary_center_far D.covering ((D.boundary.owner_range _).mpr ⟨o,rfl⟩)
  have lp : 0<l:=by
    have r:=D.rho_lt.trans radius_lt_upperRadius
    have s : upperRadius<1:=by norm_num [upperRadius,upperRadiusQ]
    linarith only [r,s,lower]
  have cost : (l^2+1-upperRadius^2)/(2*l)≤Real.cos (D.halfArc o) := by
    apply (div_le_iff₀ (show 0<2*l by positivity)).mpr
    dsimp only [l]
    nlinarith only [h,cap]
  have ok:=Real.arccos_le_arccos cost
  rw [Real.arccos_cos (D.halfArc_pos o).le (by linarith [D.halfArc_lt_pi_div_six o,Real.pi_pos])] at ok
  rw [Scalar.beta_formula,scaled_length,Scalar.Qeq]
  change D.halfArc o≤Real.arccos (((l/upperRadius)^2+(upperRadius⁻¹)^2-1)/(2*(l/upperRadius)*upperRadius⁻¹))
  have same : ((l/upperRadius)^2+(upperRadius⁻¹)^2-1)/(2*(l/upperRadius)*upperRadius⁻¹)=
      (l^2+1-upperRadius^2)/(2*l) := by field_simp [u_pos.ne',lp.ne']
  rwa [same]

theorem free_paid (o : Fin M.diagram.B) : ownerBill M o≤0.66735 := by
  let D:=M.diagram
  let t:=length (scaledSite D (D.boundary.owner o))
  have box:=owner_range M o
  have t0 : 0<t:=lt_of_lt_of_le (by norm_num [Scalar.Q] : 0<((Scalar.Q-1:ℚ):ℝ)) box.1
  have sum:=Scalar.check_sound t0 22 box Scalar.owner_checked
  rw [Scalar.amount_outer] at sum
  have localArc:=mul_le_mul_of_nonneg_left (actual_arc M o) (show 0≤outerWeight by norm_num [outerWeight])
  change outerWeight*D.halfArc o+phi t≤0.66735
  dsimp only [t,D] at sum ⊢
  norm_num at sum ⊢
  linarith only [localArc,sum]

theorem attachment_paid {i : Fin M.diagram.m} (hi : i∈Classification.ShortCaps.annex M)
    {z : Fin M.diagram.m} (single : deepSites M.diagram.center={z}) :
    sitePhi M i≤0.6506 := by
  let D:=M.diagram
  have zd : M.root.val∈deepSites D.center:=Finset.mem_sdiff.mpr ⟨M.root.property,M.deep⟩
  have ze : M.root.val=z:=by dsimp only [D] at zd;simpa [single] using zd
  have zIn : z∈DiskCovering.Geometry.CentralPatch.CentralRootBlock.originalBlock M.root:=ze ▸ DiskCovering.Geometry.CentralPatch.CentralRootBlock.origin_mem M.root
  have hs : i∈shellSites D.center:=by
    by_contra nope
    have deep : i∈deepSites D.center:=Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hi).1,nope⟩
    rw [single,Finset.mem_singleton] at deep
    exact (Finset.mem_sdiff.mp hi).2 (deep.symm ▸ zIn)
  have low:=shell_far D.covering hs
  have high : length (D.center i)≤1:=length_le_of_sq_le (by norm_num)
    (by linarith only [D.radial_wall i,sq_nonneg D.rho])
  let t:=length (scaledSite D i)
  have bx : t∈Set.Icc (((Scalar.Q-3:ℚ):ℝ)) (Scalar.Q:ℝ) := by
    dsimp only [t];rw [scaled_length,Rat.cast_sub,Rat.cast_ofNat,Scalar.Qeq]
    constructor
    · apply (le_div_iff₀ u_pos).mpr
      rw [sub_mul,inv_mul_cancel₀ u_pos.ne']
      linarith only [low,D.rho_lt.trans radius_lt_upperRadius]
    · apply (div_le_iff₀ u_pos).mpr
      rwa [inv_mul_cancel₀ u_pos.ne']
  have pos : 0<t:=lt_of_lt_of_le (by norm_num [Scalar.Q] : 0<((Scalar.Q-3:ℚ):ℝ)) bx.1
  have paid:=Scalar.check_sound pos 22 bx Scalar.outside_checked
  rw [Scalar.amount_rings] at paid
  dsimp only [t,D] at paid
  change sitePhi M i≤((6506/10000:ℚ):ℝ) at paid
  norm_num at paid ⊢
  exact paid

end
end DiskCovering.N30.Lower.B17.OneDeep.Eleven
