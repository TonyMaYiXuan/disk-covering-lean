module

public import DiskCovering.N30.Lower.B18.K10.Bare.Middle

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBareMiddleMount
open Root (radius_lt_upperRadius upperRadius upperRadiusQ)
open DiskCovering.Geometry.Basic (cross length)
open DiskCovering.Geometry.Radial (sqDist_swap)
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.ShortCaps Classification.ShortSeparator Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open Classification.EighteenFan.OuterPairs Classification.BoundaryFacePrices DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary
open DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount B15.PositiveCells.ShellFan K9.Shell.Ears.NinePath K9.Shell.Ears.NinePath.Ring DiskCovering.N30.Lower.B18.TwoEars
open K9.Shell.Ears.TwoEars.Fan TwoEars.Fan Fans.Three.B18Actual.ThreeFanOriginal Fans.Four.B18Actual.FourFanWalk Fans.Three.B18Actual.ThreeFanFeet Fans.Three.B18Actual.ThreeFanBounds ShellGeometry.B18Actual.TenShellProjection Ears.B18Actual.TenEarRealEdges
open scoped BigOperators Classical
noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
variable (whole : originalBlock M.root=Q M.diagram) (s : Fin P.size)
local notation "D" => M.diagram
local notation "i" => Planar.B18Actual.RunGeometry.first M P s
local notation "S" => norm (M.diagram.center (P.vertex s))

/-- Two opposite switch footprints and the actual middle owner gap of this three-step receiver. -/
theorem physical {r q : ℚ} (price : DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBareMiddle.book r q=true) (r0 : 0≤r) (r1 : r≤2.15)
    (small : length S≤(r:ℝ)) (few : ears D≤1) (cnt : Planar.B18Actual.RunGeometry.steps M P whole s=3)
    (ordinary : ∀j,jump M P whole s j=1) :
    let g:=Real.sqrt (length (norm (loc M P whole s 0))*length (norm (loc M P whole s 3)))
    ∃e : ℝ,K9.Shell.Ears.TwoEars.Fan.Single.Foot g e ∧ (∑j∈Finset.range 3,edgeTurn D (path D i j))≤2*e+(q:ℝ):=by
  let z:=fun j : ℕ=>point D i j
  let x:=length (norm (z 1));let y:=length (norm (z 2))
  have source (j : ℕ) (fit:j≤3) : loc M P whole s j=z j:=by
    dsimp only [loc,z,point];rw [owner_index M P whole s few cnt ordinary j fit]
  have U:=M.diagram.rho_lt.trans radius_lt_upperRadius
  have floor (j : ℕ) : 3.585≤length (norm (z j)):=by
    have a:=(K9.Shell.Ears.TwoEars.Fan.Double.region D U (path D i j)).1
    rw [scale_length];change (Classification.B17Profile.Switch.SeventeenProfile.q:ℝ)-1≤length (z j)/upperRadius at a
    exact (by norm_num [Classification.B17Profile.Switch.SeventeenProfile.q,upperRadiusQ] : (3.585:ℝ)≤Classification.B17Profile.Switch.SeventeenProfile.q-1).trans a
  have w:=Fans.Three.B18Actual.ThreeFanOriginal.three_width M P whole s cnt ordinary
  obtain ⟨W,atB,atC,atS⟩:=Ears.Mixed.B18Actual.TenEarMixedSites.witness M P whole s 1 (by omega)
  change sqDist W (norm (loc M P whole s 1))≤1 at atB
  change sqDist W (norm (loc M P whole s (1+1)))≤1 at atC
  rw [source 1 (by decide)] at atB
  rw [source 2 (by decide)] at atC
  have height:length W≤(r:ℝ)+1:=by
    have wz:=radial W S (by rw [sqDist_swap];exact atS)
    linarith only [wz,small]
  have xreg:=radial _ _ atB
  have yreg:=radial _ _ atC
  have rlo:=(Rat.cast_nonneg (K:=ℝ)).mpr r0
  have rhi:(r:ℝ)≤2.15:=le_of_le_of_eq ((Rat.cast_le (K:=ℝ)).mpr r1) (by norm_num)
  have maxRad : ((r:ℝ)+1)^2≤3.15^2:=pow_le_pow_left₀ (by linarith only [rlo]) (by linarith only [rhi]) 2
  have ample (j : ℕ) : 1+((r:ℝ)+1)^2≤length (norm (z j))^2:=by
    nlinarith only [maxRad,pow_le_pow_left₀ (by norm_num : (0:ℝ)≤3.585) (floor j) 2]
  have joined:=angle_pair (norm (z 1)) (norm (z 2)) W (by linarith only [rlo])
    (by linarith only [floor 1]) (by linarith only [floor 2]) height (ample 1) (ample 2) atB atC
  rw [ShellGeometry.B18Actual.TenShellBoundGeometry.scale_angle] at joined
  have positive:0<cross (z 1) (z 2):=by simpa [z,point,path_step] using Classification.OwnerEdgeGeometry.owner_gap_positive D (path D i 1)
  have angle:DiskCovering.Geometry.Basic.SignedAngle.value (z 1) (z 2)=DiskCovering.Geometry.Basic.VectorAngle.angle (z 1) (z 2):=ite_eq_left positive.le
  obtain ⟨e,u,v,a,b,c,box,full⟩:=DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBareMiddle.true_turn D i
  rw [←scale_mean] at a b c
  change K9.Shell.Ears.TwoEars.Fan.Single.Foot (Real.sqrt (x*y)) u at b
  change K9.Shell.Ears.TwoEars.Fan.Single.Foot (Real.sqrt (x*y)) v at c
  have paid:=DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBareMiddle.bound price r1 (floor 1) (floor 2)
    (by linarith only [xreg,height]) (by linarith only [yreg,height]) b c box (by rw [angle];exact joined)
  refine ⟨e,?_,?_⟩
  · rw [source 0 (by decide),source 3 (by decide)];exact a
  · have eq:(∑j∈Finset.range 3,edgeTurn D (path D i j))=
        DiskCovering.Geometry.Basic.SignedAngle.value (z 0) (z 1)+DiskCovering.Geometry.Basic.SignedAngle.value (z 1) (z 2)+DiskCovering.Geometry.Basic.SignedAngle.value (z 2) (z 3):=by
      simp only [Finset.sum_range_succ,Finset.range_zero,Finset.sum_empty,zero_add,z,point,path_step,edgeTurn]
    rw [eq];linarith only [full,paid]

end
end DiskCovering.N30.Lower.B18.K10.Bare.B18Actual.TenBareMiddleMount
