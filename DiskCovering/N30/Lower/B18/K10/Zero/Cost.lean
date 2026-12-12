module

public import DiskCovering.N30.Lower.B18.K10.Zero.Rates
public import DiskCovering.N30.Lower.B18.K10.Pairs.Geometry

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.Zero.B18Actual.TenZeroCost
open Root (radius upperRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi B16.StarFaceGeometry
open scoped BigOperators Classical
noncomputable section
variable {n : Nat} (D : RadialStrictVoronoiCover n radius)

/-- Charge all four cells with the same area and per-vertex prices used in
`TenPairExit.account_at`. The two unchanged side-shell prices and hub price vanish. -/
theorem actual (z : Fin D.m) (u : Fin 4→Fin D.m) (f : Fin 4→D.Face)
    (unique : Function.Injective u) (separate : ∀j,z≠u j) (named : ∀j,(f j).val={z,u j,u (j+1)})
    (g : Fin D.m→ℝ) (q c : ℚ) {d : Nat} (checked : K9.Shell.Zero.B18Actual.NineZeroTurns.check q c d 0 6.2832=true)
    (hub : g z=0) (deep : g (u 0)=(q:ℝ)) (left : g (u 1)=0) (owner : g (u 2)= -1/2) (right : g (u 3)=0) :
    (∑i,Pairs.B18Actual.TenPairGeometry.cost D g (f i))≤(c:ℝ)+1.277634:=by
  have different : ∀i:Fin 4,i≠i+1:=by decide
  have expand (i : Fin 4) : Pairs.B18Actual.TenPairGeometry.cost D g (f i)=area (f i) upperRadius+
      g (u i)*angleAt (u i) (f i)+g (u (i+1))*angleAt (u (i+1)) (f i):=by
    rw [Pairs.B18Actual.TenPairGeometry.cost,named,Finset.sum_insert (by simp [separate]),Finset.sum_pair (unique.ne (different i)),hub]
    ring
  have charge:=DiskCovering.N30.Lower.B18.K10.Zero.B18Actual.TenZeroCorner.physical D z u f unique separate named q c checked
  have total : (∑i,Pairs.B18Actual.TenPairGeometry.cost D g (f i))=DiskCovering.N30.Lower.B18.K10.Zero.B18Actual.TenZeroCorner.bill D u f q:=by
    simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero,expand,DiskCovering.N30.Lower.B18.K10.Zero.B18Actual.TenZeroCorner.bill]
    change area (f 0) upperRadius+g (u 0)*angleAt (u 0) (f 0)+g (u 1)*angleAt (u 1) (f 0)+
      (area (f 1) upperRadius+g (u 1)*angleAt (u 1) (f 1)+g (u 2)*angleAt (u 2) (f 1)+
      (area (f 2) upperRadius+g (u 2)*angleAt (u 2) (f 2)+g (u 3)*angleAt (u 3) (f 2)+
      (area (f 3) upperRadius+g (u 3)*angleAt (u 3) (f 3)+g (u 0)*angleAt (u 0) (f 3))))=_
    rw [deep,left,owner,right];ring
  exact total.trans_le charge

end
end DiskCovering.N30.Lower.B18.K10.Zero.B18Actual.TenZeroCost
