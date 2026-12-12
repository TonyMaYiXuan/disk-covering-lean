module

public import DiskCovering.N30.Lower.B17.Leaves.K9.LeafNinePatterns
public import DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineMount
public import DiskCovering.N30.Lower.B16.Individual.ReflectedSlack

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineSoft
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)

open DiskCovering.N30.Lower.Classification DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineTariff DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineMount DiskCovering.N30.Lower.B17.Leaves.K9.LeafNinePatterns Energy.Schur.Exact.HermitianSchur
noncomputable section

/-- Transport the inverse-radius surcharge to a fixed upper radius. The switch leg remains at
its actual squared length throughout the comparison. -/
theorem radius_transfer {r u F L c : ℝ} (rp : 0<r) (upper : r≤u) (leg0 : 0≤L)
    (leg : L≤r^2) (paid : r*(F-r^2)≤r^2-L) (price : 1≤c*u) :
    F+c*L≤(1+c)*u^2 := by
  have ru : 0<u:=rp.trans_le upper
  have r2:=pow_le_pow_left₀ rp.le upper 2
  have old : L≤r*(r^2+r-F):=by linarith only [paid]
  have pos : 0≤r^2+r-F:=nonneg_of_mul_nonneg_right (leg0.trans old) rp
  have newBound : L≤u*(u^2+u-F):=old.trans (mul_le_mul upper
    (by linarith only [upper,r2] : r^2+r-F≤u^2+u-F) pos ru.le)
  apply (mul_le_mul_iff_left₀ ru).mp
  nlinarith only [newBound,mul_nonneg (sub_nonneg.mpr price) (sub_nonneg.mpr (leg.trans r2))]

variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)

/-- A true SOO (or OOO) incident face with its two owner endpoints and the original switch. -/
theorem physical (hU : D.rho≤(U:ℝ)) (i : Fin D.B) (f : D.Face) {v : Fin D.m}
    (a : D.boundary.owner i∈f.val) (b : D.boundary.owner (D.boundary.next i)∈f.val)
    (c : v∈f.val) (na : v≠D.boundary.owner i) (nb : v≠D.boundary.owner (D.boundary.next i)) :
    let A:=D.center (D.boundary.owner i)
    let B:=D.center (D.boundary.owner (D.boundary.next i))
    let q:=D.boundary.switch i
    sqDist (D.center v) (B16.Individual.ReflectedSlack.other A B q)+
      (23/10 : ℝ)*(sqDist q A+sqDist q B)≤(28/5 : ℝ)*(U:ℝ)^2 := by
  have up : (U:ℝ)≤1/3:=by norm_num [U]
  have rp:=Classification.OwnerAreaBudget.positive_radius D
  have paid:=B16.Individual.ReflectedSlack.physical D rp (by linarith only [up,hU]) i f a b c na nb
  dsimp only at paid ⊢
  rw [←D.boundary.switch_equidistant i]
  have leg0 : 0≤sqDist (D.boundary.switch i) (D.center (D.boundary.owner i)):=by
    unfold sqDist; positivity
  have cap:=radius_transfer rp hU leg0 (D.anchor_rods i).2 paid
    (show 1≤(23/5:ℝ)*(U:ℝ) by norm_num [U])
  linarith only [cap]

/-- Exact six-rod polarization of the reflected four-point price, valid in either orientation. -/
theorem value (z : Fin 88→Point) (q v a b : ℕ) :
    eval z (softBlock q v a b).1 =
      sqDist (z (node v)) (B16.Individual.ReflectedSlack.other (z (node a)) (z (node b)) (z (node q)))+
      23/10*(sqDist (z (node q)) (z (node a))+sqDist (z (node q)) (z (node b))) := by
  norm_num [softBlock,eval,Energy.Schur.Exact.HermitianSchur.Atom.eval,sqDist,B16.Individual.ReflectedSlack.other]
  ring

/-- The same physical cap holds after reflecting every point in the chart. -/
theorem reflected (q v a b : Point) (back : Bool) :
    sqDist (DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineMount.mirror back v) (B16.Individual.ReflectedSlack.other
      (DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineMount.mirror back a) (DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineMount.mirror back b) (DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineMount.mirror back q))
      =sqDist v (B16.Individual.ReflectedSlack.other a b q) := by
  cases back
  · rfl
  · dsimp [DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineMount.mirror,B16.Individual.ReflectedSlack.other,sqDist]
    ring

end
end DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineSoft
