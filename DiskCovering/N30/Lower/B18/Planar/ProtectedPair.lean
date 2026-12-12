module

public import DiskCovering.N30.Lower.B18.Planar.Mesh.Raw
public import DiskCovering.N30.Lower.B18.OneDeep.Physical
public import DiskCovering.N30.Lower.Classification.ProtectedCore

@[expose] public section
namespace DiskCovering.N30.Lower.B18.Planar.B18Actual.ProtectedPair
open Root (radius_lt_upperRadius upperRadius upperRadiusQ)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (Rotation length length_nonneg length_sq length_vsub_swap length_vsub_triangle sqNorm vsub)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile

def nearRadius : ℚ:=1766283/10000000
def farRadius : ℚ:=nearRadius+2*upperRadiusQ

noncomputable section
variable {n : Nat} {K : ℝ} (V : RadialStrictVoronoiCover n K)

/-- At the protected radius choose one of the two normals to the first
center so its scalar product with the second center is nonpositive.
Whichever original disk covers this point has the stated eccentricity. -/
theorem close {x y : Fin V.m} (deep : deepSites V.center={x,y}) (small : V.rho<upperRadius) :
    length (V.center x)≤(nearRadius:ℝ) ∨ length (V.center y)≤(nearRadius:ℝ) := by
  let r:=1-4*upperRadius
  have r0 : 0<r:=by norm_num [r,upperRadius,upperRadiusQ]
  obtain ⟨q,a,_,axis⟩:=Classification.TenDisk.alignment (V.center x)
  let t:=if 0≤(q.apply (V.center y)).2 then -r else r
  have t2 : t^2=r^2:=by unfold t;split <;> ring
  have sign : t*(q.apply (V.center y)).2≤0:=by
    unfold t
    split
    next h=>exact mul_nonpos_of_nonpos_of_nonneg (by linarith) h
    next h=>exact mul_nonpos_of_nonneg_of_nonpos r0.le (le_of_not_ge h)
  let witness:=q.inverse.apply (0,t)
  have length_w : length witness=r:=by
    unfold length witness
    rw [DiskCovering.Geometry.Basic.Rotation.sqNorm_apply]
    simp [sqNorm,t2,Real.sqrt_sq_eq_abs,abs_of_pos r0]
  obtain ⟨z,owned,covered⟩:=Classification.ProtectedCore.served_by_deep V small length_w.le
  have alternative : z=x ∨ z=y:=by simpa [deep] using owned
  have oriented : t*(q.apply (V.center z)).2≤0:=by
    rcases alternative with rfl|rfl
    · rw [axis];simp
    · exact sign
  have cost:=q.sqDist_apply witness (V.center z)
  rw [show q.apply witness=(0,t) from q.apply_inverse _] at cost
  have norm:=q.sqNorm_apply (V.center z)
  have rad:=length_sq (V.center z)
  have whole : r^2+(length (V.center z))^2≤V.rho^2:=by
    dsimp [sqNorm] at norm rad
    dsimp [sqDist] at cost covered
    nlinarith only [covered,cost,norm,rad,t2,oriented]
  have maxU:=pow_le_pow_left₀ V.radius_nonneg small.le 2
  have compare : upperRadius^2-r^2≤(nearRadius:ℝ)^2:=by norm_num [nearRadius,r,upperRadius,upperRadiusQ]
  have result : length (V.center z)≤(nearRadius:ℝ):=by
    apply (sq_le_sq₀ (length_nonneg _) (by norm_num [nearRadius])).mp
    linarith only [whole,maxU,compare]
  exact alternative.elim (fun e=>Or.inl (e ▸ result)) (fun e=>Or.inr (e ▸ result))

theorem bounds {x y : Fin V.m} (deep : deepSites V.center={x,y}) (small : V.rho<upperRadius)
    (path : length (vsub (V.center x) (V.center y))≤2*V.rho) :
    (length (V.center x)≤(nearRadius:ℝ) ∨ length (V.center y)≤(nearRadius:ℝ)) ∧
    length (V.center x)≤(farRadius:ℝ) ∧ length (V.center y)≤(farRadius:ℝ) := by
  have near:=close V deep small
  have lim : (farRadius:ℝ)=(nearRadius:ℝ)+2*upperRadius:=by norm_num [farRadius,upperRadius]
  have cost : length (vsub (V.center y) (V.center x))≤2*V.rho:=by rwa [length_vsub_swap]
  have one:=length_vsub_triangle (V.center x) (V.center y) (0,0)
  have two:=length_vsub_triangle (V.center y) (V.center x) (0,0)
  simp only [length_vsub_zero] at one two
  refine ⟨near,?_⟩
  rw [lim]
  have u : 0≤upperRadius:=by norm_num [upperRadius,upperRadiusQ]
  rcases near with a|a <;> constructor <;> linarith only [one,two,path,cost,a,small,u]

variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
local notation "D" => M.diagram
variable (hk : P.size=10) (whole : originalBlock M.root=Q M.diagram) (hb : M.diagram.B=18) (x y : Fin M.diagram.m)

include whole hb in
theorem original (hm : M.diagram.m=30) (pair : deepSites M.diagram.center={x,y}) (edge : VoronoiAdjacent M.diagram.center x y) :
    ∃T : K9.Shell.B18Actual.NineSource.Table D hb (Mesh.B18Actual.RawMesh.rows (K10.B18Actual.TenFaceMap.source M P hk whole x y)),
      T.point 46=M.diagram.center x ∧ T.point 47=M.diagram.center y ∧
      (length (T.point 46)≤(nearRadius:ℝ) ∨ length (T.point 47)≤(nearRadius:ℝ)) ∧
      length (T.point 46)≤(farRadius:ℝ) ∧ length (T.point 47)≤(farRadius:ℝ) := by
  obtain ⟨T,sites⟩:=K10.B18Actual.TenFaceMap.physical_mapped M P hk whole hb x y hm pair edge Mesh.B18Actual.RawMesh.zero _
    (Mesh.B18Actual.RawMesh.fits _ (Mesh.B18Actual.RawMesh.count M P hk whole hb x y hm pair edge))
  have first : T.point 46=M.diagram.center x:=by
    change M.diagram.center (T.site 46)=M.diagram.center x
    rw [sites];rfl
  have second : T.point 47=M.diagram.center y:=by
    change M.diagram.center (T.site 47)=M.diagram.center y
    rw [sites];rfl
  obtain ⟨_,_,dist⟩:=DiskCovering.N30.Lower.B18.OneDeep.two_physical M hm hb pair
  exact ⟨T,first,second,by rw [first,second];exact bounds D pair (M.diagram.rho_lt.trans radius_lt_upperRadius) dist⟩

end
end DiskCovering.N30.Lower.B18.Planar.B18Actual.ProtectedPair
