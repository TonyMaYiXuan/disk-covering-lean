module

public import DiskCovering.N30.Lower.B18.K10.Necessary
public import DiskCovering.N30.Lower.B17.OneDeep.ElevenCircles
public import DiskCovering.Proof.Obstruction.TwoCircleObstruction
public import DiskCovering.Exact.Interval.RationalTrigBounds

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBareCircles
open Root (radius_lt_upperRadius upperRadius upperRadiusQ)
open DiskCovering.Geometry.Basic (length length_le_of_sq_le length_nonneg length_sq sqNorm sqNorm_eq_zero_iff sqNorm_scale unitDisk_iff vsmul vsub)
open DiskCovering.Geometry.Circle (sqDist_scale)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.N30.Lower.Classification B16.Individual.Classification DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open B17.OneDeep B17.OneDeep.Eleven
open scoped BigOperators Classical
noncomputable section

/-- Half-angle on a nonempty test circle, including a disk centred at its origin. -/
def arc (q d : ℝ) := if d=0 then (if q≤1 then Real.pi else 0) else Proof.Obstruction.TwoCircleObstruction.halfAngle q d

theorem nonnegative (q d : ℝ) : 0≤arc q d:=by
  unfold arc
  split
  · split <;> positivity
  · exact Real.arccos_nonneg _

theorem empty {q d : ℝ} (pos : 0<q) (far : 1+q≤d) : arc q d=0:=by
  have hd:0<d:=by linarith
  rw [arc,ite_eq_right hd.ne']
  unfold Proof.Obstruction.TwoCircleObstruction.halfAngle Proof.Obstruction.TwoCircleObstruction.cosine
  apply Real.arccos_eq_zero.mpr
  apply (le_div_iff₀ (by positivity : 0<2*d*q)).mpr
  nlinarith only [sq_nonneg (d-q-1),mul_nonneg (by linarith : 0≤d-q-1) (by linarith : 0≤d-q+1)]

variable {ρ : ℝ} (M : StrictModel ρ)
local notation "D" => M.diagram

theorem served {q : ℝ} (pos : 0<q) (wall : q*upperRadius≤1) {p : Point} (on : length p=q) :
    ∃i,length (vsub p (scaledSite D i))≤1:=by
  have inside : inUnitDisk (vsmul upperRadius p):=by
    apply (unitDisk_iff _).mpr
    rw [sqNorm_scale,←length_sq,on,←mul_pow,mul_comm upperRadius q]
    simpa only [one_pow] using pow_le_pow_left₀ (mul_nonneg pos.le u_pos.le) wall 2
  obtain ⟨i,hit⟩:=M.diagram.covering.2 _ inside
  have center : vsmul upperRadius (scaledSite D i)=M.diagram.center i:=by
    ext <;> dsimp [scaledSite,vsmul] <;> field_simp [u_pos.ne']
  rw [←center,sqDist_scale] at hit
  have small:=pow_le_pow_left₀ M.diagram.radius_nonneg (M.diagram.rho_lt.trans radius_lt_upperRadius).le 2
  have bound:sqDist p (scaledSite D i)≤1:=by
    apply (mul_le_mul_iff_right₀ (sq_pos_of_pos u_pos)).mp
    simpa only [mul_one] using hit.trans small
  refine ⟨i,?_⟩
  exact length_le_of_sq_le zero_le_one (by simpa [sqDist,vsub,sqNorm] using bound)

/-- Coverage of the whole circle is charged to the actual sites, once each. -/
theorem payment {q : ℝ} (pos : 0<q) (wall : q*upperRadius≤1) :
    Real.pi≤∑i,arc q (length (scaledSite D i)):=by
  by_cases full : ∃i,length (scaledSite D i)=0 ∧ q≤1
  · obtain ⟨i,atZero,whole⟩:=full
    have bound:=Finset.single_le_sum (s:=Finset.univ) (fun (j : Fin M.diagram.m) _=>nonnegative q (length (scaledSite D j))) (Finset.mem_univ i)
    have h0 : arc q (length (scaledSite D i)) = Real.pi := by
      rw [atZero, arc, ite_eq_left rfl, ite_eq_left whole]
    rwa [h0] at bound
  · let A:Finset (Fin M.diagram.m):=Finset.univ.filter (fun i=>0<length (scaledSite D i))
    have active (i : Fin M.diagram.m) (hi:i∈A) : 0<length (scaledSite D i):=(Finset.mem_filter.mp hi).2
    have cover (p : Point) (on:length p=q):∃i∈A,length (vsub p (scaledSite D i))≤1:=by
      obtain ⟨i,hit⟩:=served M pos wall on
      refine ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,hit⟩
      by_contra! zero
      have z: length (scaledSite D i)=0:=le_antisymm zero (length_nonneg _)
      have e: scaledSite D i=(0,0):=(sqNorm_eq_zero_iff _).mp (by rw [←length_sq,z];norm_num)
      exact full ⟨i,z,by simpa only [e,length_vsub_zero,on] using hit⟩
    have h:=Proof.Obstruction.TwoCircleObstruction.sum_halfAngle A pos active cover
    calc Real.pi≤∑i∈A,Proof.Obstruction.TwoCircleObstruction.halfAngle q (length (scaledSite D i)):=h
         _ = ∑i∈A,arc q (length (scaledSite D i)):=by
           apply Finset.sum_congr rfl
           intro i mem
           rw [arc,ite_eq_right (active i mem).ne']
         _ ≤ _:=Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _=>nonnegative q _)

variable (T : DiskCovering.N30.Lower.B18.K10.B18Actual.TenNecessary.Remaining M) (hb : M.diagram.B=18)
local notation "I" => DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter.interpret M T.P T.ten hb T.x T.y

theorem actual {q : ℝ} (pos : 0<q) (short : q≤9/8) (hm : M.diagram.m=30) :
    Real.pi≤(∑i : Fin 10,arc q (length (scaledSite D (I (.inr (.inl i))))))+
      arc q (length (scaledSite D T.x))+arc q (length (scaledSite D T.y)):=by
  have wall:q*upperRadius≤1:=by
    have cap:(9/8:ℝ)*upperRadius≤1:=by norm_num [upperRadius,upperRadiusQ]
    exact (mul_le_mul_of_nonneg_right short u_pos.le).trans cap
  have inj:=Planar.Mesh.B18Actual.RawMesh.inj M T.P T.ten hb T.x T.y T.pair T.edge
  have bij: Function.Bijective I:=(Fintype.bijective_iff_injective_and_card I).mpr ⟨inj,by simp [DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter.Site,hm]⟩
  let e:=Equiv.ofBijective I bij
  have h:=payment M pos wall
  rw [←e.sum_comp (fun i=>arc q (length (scaledSite D i)))] at h
  change Real.pi≤∑i : DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter.Site,arc q (length (scaledSite D (I i))) at h
  have outside (j : Fin 18):arc q (length (scaledSite D (I (.inl j))))=0:=by
    apply empty pos
    rw [scaled_length]
    apply (le_div_iff₀ u_pos).mpr
    have far:=boundary_center_far M.diagram.covering (M.diagram.boundary.owner_boundary (DiskCovering.N30.Lower.B18.K10.B18Actual.TenNetwork.pinOrder M T.P hb j))
    have limit:(1+9/8:ℝ)*upperRadius≤1-upperRadius:=by norm_num [upperRadius,upperRadiusQ]
    change 1-M.diagram.rho≤length (M.diagram.center (I (.inl j))) at far
    linarith only [mul_le_mul_of_nonneg_right (add_le_add_left short 1) u_pos.le,limit,far,M.diagram.rho_lt.trans radius_lt_upperRadius]
  rw [Fintype.sum_sum_type] at h
  simp_rw [outside] at h
  simp only [Finset.sum_const_zero, zero_add, Fintype.sum_sum_type, Fintype.sum_bool,
    DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter.interpret, DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.BareGrammar.label] at h
  dsimp only [DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter.interpret, DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.BareGrammar.label]
  linarith only [h]

end
end DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBareCircles
