module

public import DiskCovering.N30.Lower.B18.Fans.Window.Mount
public import DiskCovering.N30.Lower.B18.Lenses.Disk

@[expose] public section

namespace DiskCovering.N30.Lower.B18.Fans.Window.B18Actual.FanMount
open Root (radius radius_lt_upperRadius)
open DiskCovering.Geometry.Circle (mirror)
open DiskCovering.Geometry.Basic (sqNorm unitDisk_iff)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.OwnerRealizations Classification.OwnerWindows

def residue (j : ℤ) : Fin 18:=⟨(j%18).toNat,by omega⟩
noncomputable def lifted (x : Fin 18→ℝ) (j : ℤ) := x (residue j)+((j/18:ℤ):ℝ)

theorem successor (j : ℤ) : residue (j+1)=residue j+1 := by
  apply Fin.ext
  change ((j+1)%18).toNat=((j%18).toNat+1)%18
  omega

theorem lifted_gap (x : Fin 18→ℝ) (j : ℤ) :
    lifted x (j+1)-lifted x j=Four.B18Actual.FourCircle.gaps x (residue j) := by
  unfold lifted Four.B18Actual.FourCircle.gaps Four.B18Actual.FourCircle.wrap
  rw [successor]
  by_cases h : residue j+1<residue j
  · have q : (j+1)/18=j/18+1:=by change ((j%18).toNat+1)%18<(j%18).toNat at h;omega
    rw [ite_eq_left h,q,Int.cast_add,Int.cast_one];ring
  · have q : (j+1)/18=j/18:=by change ¬((j%18).toNat+1)%18<(j%18).toNat at h;omega
    rw [ite_eq_right h,q];ring

noncomputable section
variable {n : Nat} {D : RadialStrictVoronoiCover n radius} {hb : D.B=18} {fs : List (List Nat)}

def actual (T : K9.Shell.B18Actual.NineSource.Table D hb fs) (x : Fin 18→ℝ) (pins : ∀i,T.point i.val=boundaryPoint (x i))
    (lo : ∀i,0≤Four.B18Actual.FourCircle.gaps x i) (hi : ∀i,Four.B18Actual.FourCircle.gaps x i≤(maxTurn:ℝ)) :
    Network 18 (K9.Shell.B18Actual.NineSource.wireRows fs) where
  point:=T.point
  disk i:=by
    change sqNorm (T.node i).point≤1
    cases T.node i with
    | pin j=>exact (D.boundary.switch_unit j).le
    | site j=>exact (D.radial_wall j).le.trans (by nlinarith [sq_nonneg D.rho])
    | joint f=>exact (unitDisk_iff _).mp (D.base.faceWitness_in_disk f)
  phase:=lifted x
  pin j:=by rw [lifted,boundaryPoint_int_shift];exact pins (residue j)
  gaps j:=by rw [lifted_gap];exact ⟨lo _,hi _⟩
  rods a b edge:=(T.wire_bound _ edge).trans (pow_le_pow_left₀ D.radius_nonneg (D.rho_lt.trans radius_lt_upperRadius).le _)
  ties a b c first last:=tied (T.wire_incident _ first) (T.wire_incident _ last)

/-- The same original table supplies the equal-distance rows of the local
fan and all the scalar and path measurements of the global 18-anchor frame. -/
theorem network_original (T : K9.Shell.B18Actual.NineSource.Table D hb fs) :
    ∃F : Lenses.B18Actual.LensWindows.Frame D.rho fs,∃N : Network 18 (K9.Shell.B18Actual.NineSource.wireRows fs),
    (∀i,F.measure.point i=T.point i) ∧ (∀i,N.point i=F.measure.point i) ∧ (∀i,N.phase i=lifted F.phase i) := by
  obtain ⟨x,real,low,high⟩:=Planar.B18Actual.OriginalAngle.ordered_max D hb T.start false
  have pins (i : Fin 18) : T.point i.val=boundaryPoint (x i):=by
    rw [T.pin_point]
    simpa only [Planar.B18Actual.OriginalAngle.mirror,Planar.B18Actual.OriginalAngle.shift,Bool.false_eq_true,ite_false,K9.Shell.B18Actual.NineSource.Table.pinIndex] using real i
  let F : Lenses.B18Actual.LensWindows.Frame D.rho fs:=⟨Caps.B18Actual.CapRodPrice.measurements T,x,pins,low,high⟩
  exact ⟨F,actual T x pins low high,fun _=>rfl,fun _=>rfl,fun _=>rfl⟩

theorem network (T : K9.Shell.B18Actual.NineSource.Table D hb fs) :
    ∃F : Lenses.B18Actual.LensWindows.Frame D.rho fs,∃N : Network 18 (K9.Shell.B18Actual.NineSource.wireRows fs),
    (∀i,N.point i=F.measure.point i) ∧ (∀i,N.phase i=lifted F.phase i) := by
  obtain ⟨F,N,_,point,phase⟩:=network_original T
  exact ⟨F,N,point,phase⟩

end
end DiskCovering.N30.Lower.B18.Fans.Window.B18Actual.FanMount
