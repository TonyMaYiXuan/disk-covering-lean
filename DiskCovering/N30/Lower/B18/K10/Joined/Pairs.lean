module

public import DiskCovering.N30.Lower.B18.K10.Joined.Frame
public import DiskCovering.N30.Lower.B18.K10.Joined.Data

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.Joined.B18Actual.TenJoined
open Root (radius radius_lt_upperRadius upperRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open Classification.BoundaryFacePrices B16.StarFaceGeometry K9.Shell.Ears.NinePath.Ring
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter DiskCovering.N30.Lower.B18.K10.Joined.B18Actual.TenJoinedData
open scoped BigOperators Classical
noncomputable section
variable {n : Nat} (D : RadialStrictVoronoiCover n radius)

def charge (x y : Fin D.m) (f : D.Face) :=
  area f upperRadius+0.21*angleAt x f-1.08*angleAt y f
def exterior (f : D.Face) := area f upperRadius-(1/2)*sector D (Finset.univ\Q D) f

private theorem three_distinct (f : D.Face) (a b c : Fin D.m) (fEq : f.val={a,b,c}) :
    a≠b ∧ a≠c ∧ b≠c:=by
  have low (u v : Fin D.m) : ({u,v} : Finset (Fin D.m)).card≤2:=by
    simpa only [Finset.card_singleton] using Finset.card_insert_le u ({v}:Finset (Fin D.m))
  have n:=f.card
  refine ⟨?_,?_,?_⟩ <;> intro eq
  · subst b
    have sub : f.val⊆{a,c}:=by simp [fEq]
    have z:=(Finset.card_le_card sub).trans (low a c);omega
  · subst c
    have sub : f.val⊆{a,b}:=by rw [fEq];intro t h;simpa [or_comm,or_left_comm,or_assoc] using h
    have z:=(Finset.card_le_card sub).trans (low a b);omega
  · subst c
    have sub : f.val⊆{a,b}:=by simp [fEq]
    have z:=(Finset.card_le_card sub).trans (low a b);omega

private theorem paid (r : Fin 5) (f : D.Face) (a b c : Fin D.m) (fEq : f.val={a,b,c}) :
    area f upperRadius+rate (row r).wx*angleAt a f+rate (row r).wy*angleAt b f+rate (row r).wz*angleAt c f+
      (rate (row r).kx*TwoEars.Fan.Zero.sideSq D c b+rate (row r).ky*TwoEars.Fan.Zero.sideSq D a c+
        rate (row r).kz*TwoEars.Fan.Zero.sideSq D b a)/4≤(DiskCovering.N30.Lower.B18.K10.Joined.B18Actual.TenJoinedData.cap r:ℝ):=by
  obtain ⟨ab,ac,bc⟩:=three_distinct D f a b c fEq
  have h:=K9.Shell.Ears.NinePath.Ring.Faces.paid D (D.rho_lt.trans radius_lt_upperRadius) (row r) (DiskCovering.N30.Lower.B18.K10.Joined.B18Actual.TenJoinedData.paid r)
    f (x:=a) (y:=b) (z:=c) (by simp [fEq]) (by simp [fEq]) (by simp [fEq]) ab ac bc
  simpa [DiskCovering.N30.Lower.B18.K10.Joined.B18Actual.TenJoinedData.cap] using h

theorem bonded (x y a b o : Fin D.m) (f g : D.Face) (kind : Bool)
    (inner : f.val={if kind then y else x,a,b}) (outer : g.val={o,a,b})
    (unique : (if kind then x else y)∉f.val)
    (shellA : a∈Q D) (shellB : b∈Q D) (owner : o∉Q D) :
    charge D x y f+exterior D g≤ if kind then (DiskCovering.N30.Lower.B18.K10.Joined.B18Actual.TenJoinedData.cap 1+DiskCovering.N30.Lower.B18.K10.Joined.B18Actual.TenJoinedData.cap 3:ℚ) else (DiskCovering.N30.Lower.B18.K10.Joined.B18Actual.TenJoinedData.cap 0+DiskCovering.N30.Lower.B18.K10.Joined.B18Actual.TenJoinedData.cap 2:ℚ):=by
  have subset : g.val∩(Finset.univ\Q D)={o}:=by
    ext j
    simp only [outer,Finset.mem_inter,Finset.mem_sdiff,Finset.mem_insert,Finset.mem_singleton,
      Finset.mem_univ,true_and]
    constructor
    · rintro ⟨eq|eq|eq,out⟩
      · exact eq
      · exact (out (eq.symm ▸ shellA)).elim
      · exact (out (eq.symm ▸ shellB)).elim
    · rintro rfl;exact ⟨Or.inl rfl,owner⟩
  have sectorEq : sector D (Finset.univ\Q D) g=angleAt o g:=by rw [sector_on,subset,Finset.sum_singleton]
  cases kind
  · change f.val={x,a,b} at inner
    change y∉f.val at unique
    have h:=paid D 0 f x a b inner
    have k:=paid D 2 g o a b outer
    have absent : angleAt y f=0:=by simp [angleAt,unique]
    simp only [charge,exterior,sectorEq,absent,Bool.false_eq_true,ite_false]
    norm_num [row,DiskCovering.N30.Lower.B18.K10.Joined.B18Actual.TenJoinedData.cap,rate] at h k ⊢
    linarith only [h,k]
  · change f.val={y,a,b} at inner
    change x∉f.val at unique
    have h:=paid D 1 f y a b inner
    have k:=paid D 3 g o a b outer
    have absent : angleAt x f=0:=by simp [angleAt,unique]
    simp only [charge,exterior,sectorEq,absent,ite_true]
    norm_num [row,DiskCovering.N30.Lower.B18.K10.Joined.B18Actual.TenJoinedData.cap,rate] at h k ⊢
    linarith only [h,k]

theorem bridge (x y k : Fin D.m) (f : D.Face) (source : f.val={x,y,k}) :
    charge D x y f≤(DiskCovering.N30.Lower.B18.K10.Joined.B18Actual.TenJoinedData.cap 4:ℝ):=by
  have h:=paid D 4 f x y k source
  norm_num [charge,row,DiskCovering.N30.Lower.B18.K10.Joined.B18Actual.TenJoinedData.cap,rate] at h ⊢
  linarith only [h]

end
end DiskCovering.N30.Lower.B18.K10.Joined.B18Actual.TenJoined
