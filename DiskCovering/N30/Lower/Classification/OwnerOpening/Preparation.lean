module

public import DiskCovering.N30.Lower.Classification.OwnerOpening.Boundary

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.OwnerOpening
open Root (radius radius_lt_upperRadius upperRadius upperRadiusQ)
open DiskCovering.Geometry.Basic (SiteGeneralPosition covers_stable_under_center_moves exists_finite_general_position_perturbation length length_nonneg length_sq length_vsub_triangle sqNorm sqNorm_scale unitDisk_iff vsmul)
open DiskCovering.Geometry.UnitDiskVoronoi (unitBoundaryCells)
open Filter Set
open scoped Topology Classical
noncomputable section

theorem metric_bound (p q : Point) : dist p q≤length (DiskCovering.Geometry.Basic.vsub p q):=by
  rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq,max_le_iff]
  have sq : length (DiskCovering.Geometry.Basic.vsub p q)^2 = (p.1 - q.1)^2 + (p.2 - q.2)^2 := length_sq _
  have nn := length_nonneg (DiskCovering.Geometry.Basic.vsub p q)
  constructor
  · apply (sq_le_sq₀ (abs_nonneg _) nn).mp
    rw [sq_abs, sq]
    exact le_add_of_nonneg_right (sq_nonneg _)
  · apply (sq_le_sq₀ (abs_nonneg _) nn).mp
    rw [sq_abs, sq]
    exact le_add_of_nonneg_left (sq_nonneg _)

private theorem radial_room {r e : ℝ} (r0 : 0≤r) (r1 : r≤1/4) (ep : 0<e) (el : e≤1/10) :
    (1-e)^2*(1-r^2)<1-(r+2*e)^2:=by
  have r2:=pow_le_pow_left₀ r0 r1 2
  have f : 0<2-2*r^2-4*r-5*e:=by nlinarith only [r1,r2,el]
  nlinarith only [mul_pos ep f,mul_nonneg (sq_nonneg e) (sq_nonneg r)]

variable {ρ : ℝ} (M : StrictModel ρ)

/-- Generic prepared covers with the same number and original site labels.
Every boundary owner is already a strict boundary owner of this minimizer. -/
structure Approx (tol : ℝ) where
  r : ℝ
  low : optimalRadius M.count<r
  high : r<radius
  radius_close : r<optimalRadius M.count+tol
  c : Fin M.count→Point
  moves : ∀ i,length (DiskCovering.Geometry.Basic.vsub (M.minimizer i) (c i))<tol
  unit : ∀ i,inUnitDisk (c i)
  cover : covers M.count c r
  general : SiteGeneralPosition c
  wall : ∀ i,sqNorm (c i)<1-r^2
  owners : unitBoundaryCells c=strictOwners M.minimizer

def Approx.diagram {t : ℝ} (A : Approx M t) : DiskCovering.N30.Lower.Classification.LimitDiagram.Diagram M.count radius :=
  ⟨⟨A.r,A.high,A.high.trans (radius_lt_upperRadius.trans (by norm_num [upperRadius,upperRadiusQ])),
    { m:=M.count,positive:=M.same_count ▸ M.diagram.positive,within_budget:=le_rfl,
      center:=A.c,cover:=A.cover,private_points:=DiskCovering.N30.Lower.Classification.LimitDiagram.private_of_least M.least A.cover A.high,
      normalized:=A.unit,general_position:=A.general,radial_wall:=A.wall }⟩,rfl⟩

theorem approximate (tol : ℝ) (tpos : 0<tol) : Nonempty (Approx M tol) := by
  classical
  let c:=M.minimizer
  let r:=optimalRadius M.count
  have r0 : 0≤r:=M.attained.1
  have below : r<radius:=lt_of_le_of_lt (csInf_le (feasible_bddBelow M.count)
    ⟨_,DiskCovering.N30.Lower.Classification.LimitDiagram.sites_cover (M.trace 0)⟩) (M.trace 0).val.rho_lt
  have quarter : r≤1/4:=le_of_lt (below.trans (radius_lt_upperRadius.trans (by norm_num [upperRadius,upperRadiusQ])))
  let b:=min (1/10:ℝ) (min (tol/4) ((radius-r)/4))
  have bp : 0<b:=lt_min (by norm_num) (lt_min (by positivity) (by dsimp [r] at *;linarith only [below]))
  have near : ∀ᶠ s : ℝ in 𝓝[<] 1,1-b<s:=(lt_mem_nhds (by linarith only [bp] : 1-b<1)).filter_mono nhdsWithin_le_nhds
  obtain ⟨s,owners,lb,ub⟩:=((minimum_opening M).and (near.and (self_mem_nhdsWithin :
    ∀ᶠ s : ℝ in 𝓝[<] 1,s∈Iio 1))).exists
  let e:=1-s
  let R:=r+2*e
  have ep : 0<e:=sub_pos.mpr ub
  have eb : e<b:=by dsimp [e];linarith only [lb]
  have small : e≤1/10:=eb.le.trans (min_le_left _ _)
  have et:=eb.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have er:=eb.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  change e<tol/4 at et
  change e<(radius-r)/4 at er
  let inner:=shrink c s
  have strict (i) : sqNorm (inner i)<1-R^2:=by
    change sqNorm (vsmul s (c i))<1-(r+2*e)^2
    rw [sqNorm_scale]
    have eq : s=1-e:=by dsimp [e];ring
    exact (mul_le_mul_of_nonneg_left (DiskCovering.N30.Lower.Classification.LimitDiagram.minimum_wall M i).1 (sq_nonneg s)).trans_lt
      (by rw [eq];exact radial_room r0 quarter ep small)
  have unit (i) : inUnitDisk (inner i):=(unitDisk_iff _).mpr (by nlinarith only [strict i,sq_nonneg R])
  have slack (i) : ∀ᶠ d : Fin M.count→Point in 𝓝 inner,sqNorm (d i)<1-R^2:=
    (show Continuous (fun d : Fin M.count→Point=>sqNorm (d i)) by fun_prop [sqNorm]).continuousAt.eventually_lt
      continuousAt_const (strict i)
  have keep : {d : Fin M.count→Point | unitBoundaryCells d=strictOwners c ∧ ∀ i,sqNorm (d i)<1-R^2}∈𝓝 inner:=
    owners.and (eventually_all.mpr slack)
  obtain ⟨δ,dp,ball⟩:=Metric.mem_nhds_iff.mp keep
  obtain ⟨d,un,move,inj,t3,t4,bt⟩:=exists_finite_general_position_perturbation inner unit (min δ e) (lt_min dp ep)
  have nearD : d∈Metric.ball inner δ:=by
    apply (dist_pi_lt_iff dp).mpr
    intro i
    rw [dist_comm]
    exact (metric_bound _ _).trans_lt ((move i).trans_le (min_le_left _ _))
  obtain ⟨own,wall⟩:=ball nearD
  have shift (i) : length (DiskCovering.Geometry.Basic.vsub (c i) (inner i))≤e:=by
    have eq : DiskCovering.Geometry.Basic.vsub (c i) (inner i)=vsmul e (c i):=by apply Prod.ext <;> dsimp [inner,shrink,e,DiskCovering.Geometry.Basic.vsub,vsmul] <;> ring
    have u : sqNorm (c i)≤1:=(unitDisk_iff _).mp (M.normalized i)
    have sq:=length_sq (vsmul e (c i))
    rw [sqNorm_scale] at sq
    rw [eq]
    nlinarith only [sq,mul_le_mul_of_nonneg_left u (sq_nonneg e),ep,length_nonneg (vsmul e (c i))]
  have diff (i) : length (DiskCovering.Geometry.Basic.vsub (c i) (d i))≤2*e:=by
    have x:=(move i).trans_le (min_le_right _ _)
    linarith only [x,shift i,length_vsub_triangle (c i) (inner i) (d i)]
  have cov:=covers_stable_under_center_moves M.attained (show 0≤2*e by linarith only [ep]) diff
    (show r+2*e≤R from le_rfl)
  exact ⟨⟨R,by dsimp [R];linarith only [ep],by dsimp [R];linarith only [er,ep],
    by dsimp [R];linarith only [et,ep],d,fun i=>(diff i).trans_lt (by linarith only [et,ep]),
    un,cov,⟨inj,t3,t4,bt⟩,wall,own⟩⟩

end
end DiskCovering.N30.Lower.Classification.OwnerOpening
