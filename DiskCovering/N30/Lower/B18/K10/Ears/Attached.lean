module

public import DiskCovering.N30.Lower.B18.K10.Ears.WordGain
public import DiskCovering.N30.Lower.B18.K10.Ears.Tall
public import DiskCovering.N30.Lower.B18.K10.Ears.Endpoint

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarAttached
open Root (radius_lt_upperRadius)
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.ShortCaps Classification.ShortSeparator Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open Classification.EighteenFan.OuterPairs DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open B17.Mothers.OneEar B15.PositiveCells.ShellFan K9.Shell.Ears.NinePath K9.Shell.Ears.NinePath.Ring DiskCovering.N30.Lower.B18.TwoEars B16.StarFaceGeometry
open DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarOriginal DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarRealEdges Fans.Four.B18Actual.FourFanWalk Fans.Three.B18Actual.ThreeFanOriginal
open scoped BigOperators Classical

noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
variable (whole : originalBlock M.root=Q M.diagram)
local notation "D" => M.diagram

/-- If a true ordinary triple touches the two-edge cut and its global budget is
still small, the very owner shared by those two original blocks has radius below 3.714. -/
theorem physical (hb : M.diagram.B=18) (plain : Book false) (marked : Book true)
    {span : MixedSpan D} (A : Cut D span) (s : Fin P.size) (few : ears D≤1)
    (cnt : Planar.B18Actual.RunGeometry.steps M P whole s=3) (ordinary : ∀j,jump M P whole s j=1)
    (n m : Nat) (parts : n+m=13) (touch : n=0 ∨ m=0)
    (start : Planar.B18Actual.RunGeometry.first M P s=path D A.i (2+n))
    (ceiling : DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarCenter.inside M (9/20)<8.30*(2*Real.pi)-16*1.6514-2.3345+0.179) :
    outerRadius D (if n=0 then N D (N D A.i) else A.i)<3.714:=by
  let t:=Planar.B18Actual.RunGeometry.first M P s
  let u:=path D t 3
  let l:=N D (N D A.i)
  let z:=if n=0 then l else A.i
  let price:=fun g=>∑k∈Finset.range 3,earned D (path D g k)
  have f : -4.698≤price t:=three M P whole s few cnt ordinary
  have charge (fee lcost rcost : ℝ) (p:fee≤price t)
      (L:V D 3 l-V D (DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarPaths.key n) l≤lcost) (R:V D 3 A.i-V D (DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarPaths.key m) A.i≤rcost) :
      13*(-1.65146)-2.3345+fee-lcost-rcost < -16*1.6514-2.3345+0.179:=by
    have e:=DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarPaths.between_at M P hb plain marked A s n m parts start fee lcost rcost p L R
    have b:=DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarPaths.settle M P whole A _ e
    change _≤DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarCenter.inside M 0.45 at b
    rw [show (9/20 : ℝ) = 0.45 by norm_num] at ceiling
    linarith only [ceiling,b]
  have expensive : 0.0762<V D 3 z:=by
    by_contra! no
    rcases touch with same|same
    · have other : m=13:=by omega
      have h:=charge (-4.698) 0.0762 0 f
        (by simpa [same,z,DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarPaths.key,V,DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarRadius.base] using no)
        (by simp [other,DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarPaths.key])
      norm_num at h
    · have other : n=13:=by omega
      have h:=charge (-4.698) 0 0.0762 f
        (by simp [other,DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarPaths.key])
        (by simpa [same,other,z,DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarPaths.key,V,DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarRadius.base] using no)
      norm_num at h
  have at0 : loc M P whole s 0=M.diagram.center (O D t):=by rw [loc,owner_index M P whole s few cnt ordinary 0 (by decide)]; rfl
  have at3 : loc M P whole s 3=M.diagram.center (O D u):=by rw [loc,owner_index M P whole s few cnt ordinary 3 (by decide)]
  have small : outerRadius D t*outerRadius D u≤3.75^2:=by
    by_contra! too
    have tall : 3.75≤Real.sqrt (outerRadius D t*outerRadius D u):=by
      have q:0≤outerRadius D t*outerRadius D u:=by linarith only [too]
      apply (sq_le_sq₀ (by norm_num : (0:ℝ)≤3.75) (Real.sqrt_nonneg _)).mp
      rw [Real.sq_sqrt q];exact too.le
    have h:=DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarTall.physical M P whole s few cnt ordinary
      (by rw [at0,at3,scale_length,scale_length];exact tall)
    have bound:=charge (-4.5527) (DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarPaths.loss n) (DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarPaths.loss m) h
      (DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarRadius.spill (DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarPaths.key n) _) (DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarRadius.spill (DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarPaths.key m) _)
    rcases touch with same|same
    · have other:m=13:=by omega
      norm_num [same,other,DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarPaths.loss,DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarPaths.key,DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarPotentials.loss] at bound
    · have other:n=13:=by omega
      norm_num [same,other,DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarPaths.loss,DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarPaths.key,DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarPotentials.loss] at bound
  have bound (i:Fin M.diagram.B): (Classification.B17Profile.Switch.SeventeenProfile.q:ℝ)-1≤outerRadius D i ∧ outerRadius D i≤(Classification.B17Profile.Switch.SeventeenProfile.q:ℝ):=
    (ordinary_edge D (M.diagram.rho_lt.trans radius_lt_upperRadius) i).xrange
  have first : n=0 → t=l:=by
    intro hn
    rw [show t=path D A.i (2+n) from start,hn,Nat.add_zero]
    unfold l
    rw [show path D A.i 2=N D (path D A.i 1) from path_step D A.i 1,
      show path D A.i 1=N D A.i from path_step D A.i 0]
  have last : m=0 → u=A.i:=by
    intro hm
    have hn:n=13:=by omega
    dsimp only [u,t]
    rw [start,hn,B15.PositiveCells.ShellFan.path_add]
    apply Fin.ext
    simp only [Classification.ShortSeparator.path,DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_iterate_val,hb]
    have valid : A.i.val < 18 := hb ▸ A.i.isLt
    omega
  change outerRadius D z<3.714
  rcases touch with hn|hm
  · have same : z=t:=by rw [first hn];simp [z,hn]
    rw [same] at expensive ⊢
    exact DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarEndpoint.physical (bound t).1 (bound t).2 (bound u).1 small expensive
  · have hn:n=13:=by omega
    have same : z=u:=by rw [last hm];simp [z,hn]
    rw [same] at expensive ⊢
    exact DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarEndpoint.physical (bound u).1 (bound u).2 (bound t).1 (by rwa [mul_comm]) expensive

end
end DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarAttached
