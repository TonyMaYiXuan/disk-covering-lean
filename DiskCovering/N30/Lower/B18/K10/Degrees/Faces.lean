module

public import DiskCovering.N30.Lower.B18.K10.Degrees.Data
public import DiskCovering.N30.Lower.B18.K9.Shell.Annulus
public import DiskCovering.N30.Lower.B18.K10.Ports

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.Degrees.B18Actual.TenDegreeFaces
open Root (radius radius_lt_upperRadius upperRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.UnitDiskVoronoi B16.Individual.Classification DiskCovering.N30.Lower.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open Classification.BoundaryFacePrices B16.StarFaceGeometry K9.Shell.Ears.NinePath.Ring
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.N30.Lower.B18.K10.Degrees.B18Actual.TenDegreeData
open scoped BigOperators Classical
noncomputable section
variable {n : Nat} (D : RadialStrictVoronoiCover n radius)

private theorem fresh (f : D.Face) (x y : Fin D.m) : ∃z∈f.val,z≠x ∧ z≠y:=by
  by_contra! none
  have sub : f.val⊆{x,y}:=by
    intro t ht
    by_cases q:t=x
    · simp [q]
    · simp [none t ht q]
  have card:=Finset.card_le_card sub
  have upper:=Finset.card_insert_le x ({y}:Finset (Fin D.m))
  rw [f.card] at card;rw [Finset.card_singleton] at upper;omega

theorem triangle (p : Profile) (k : Fin 5) (f : D.Face) (a b c : Fin D.m)
    (af : a∈f.val) (bf : b∈f.val) (cf : c∈f.val) (ab : a≠b) (ac : a≠c) (bc : b≠c) :
    area f upperRadius+rate (![0,px p,py p,px p,-5000] k)*angleAt a f+
      rate (if k=3 then py p else 0)*angleAt b f ≤ ((rows p k).fare:ℝ)/1000000:=by
  have h:=K9.Shell.Ears.NinePath.Ring.Faces.paid D (D.rho_lt.trans radius_lt_upperRadius) (rows p k)
    (certified p k) f af bf cf ab ac bc
  obtain ⟨x,y,z,kx,ky,kz⟩:=lanes p k
  simpa only [x,y,z,kx,ky,kz,show rate 0=0 by norm_num [rate],zero_mul,add_zero,zero_div] using h

def fee (p : Profile) (insideX insideY : Bool) : ℝ :=
  if insideX then (if insideY then (rows p 3).fare else (rows p 1).fare)
  else if insideY then (rows p 2).fare else (rows p 0).fare
theorem central (p : Profile) (x y : Fin D.m) (xy : x≠y) (f : D.Face) :
    area f upperRadius+rate (px p)*angleAt x f+rate (py p)*angleAt y f≤fee p (decide (x∈f.val)) (decide (y∈f.val))/1000000:=by
  by_cases X:x∈f.val <;> by_cases Y:y∈f.val
  · obtain ⟨z,zf,zx,zy⟩:=fresh D f x y
    have h:=triangle D p 3 f x y z X Y zf xy zx.symm zy.symm
    simp [X,Y,fee,rate] at h ⊢;linarith only [h]
  · obtain ⟨b,bf,bx,_⟩:=fresh D f x x
    obtain ⟨c,cf,cx,cb⟩:=fresh D f x b
    have h:=triangle D p 1 f x b c X bf cf bx.symm cx.symm cb.symm
    have absent : angleAt y f=0:=by simp [angleAt,Y]
    simp [X,Y,fee,rate,absent] at h ⊢;linarith only [h]
  · obtain ⟨b,bf,by',_⟩:=fresh D f y y
    obtain ⟨c,cf,cy,cb⟩:=fresh D f y b
    have h:=triangle D p 2 f y b c Y bf cf by'.symm cy.symm cb.symm
    have absent : angleAt x f=0:=by simp [angleAt,X]
    simp [X,Y,fee,rate,absent] at h ⊢;linarith only [h]
  · let a:=f.labels 0
    obtain ⟨b,bf,ba,_⟩:=fresh D f a a
    obtain ⟨c,cf,ca,cb⟩:=fresh D f a b
    have h:=triangle D p 0 f a b c (f.labels_mem 0) bf cf ba.symm ca.symm cb.symm
    have sx : angleAt x f=0:=by simp [angleAt,X]
    have sy : angleAt y f=0:=by simp [angleAt,Y]
    simpa [X,Y,fee,rate,sx,sy] using h

theorem rim (p : Profile) (f : D.Face) (rim : f∈layer D (Q D) 2) :
    area f upperRadius-(1/2)*sector D (Finset.univ\Q D) f≤((rows p 4).fare:ℝ)/1000000:=by
  have inside : (f.val∩Q D).card=2:=(Finset.mem_filter.mp rim).2
  have complement : (f.val\Q D).card=1:=by
    have count:=Finset.card_sdiff_add_card_inter f.val (Q D)
    rw [inside,f.card] at count;omega
  obtain ⟨a,only⟩:=Finset.card_eq_one.mp complement
  have singleton : a∈f.val\Q D:=by rw [only];simp
  have af : a∈f.val:=(Finset.mem_sdiff.mp singleton).1
  obtain ⟨b,bf,ba,_⟩:=fresh D f a a
  obtain ⟨c,cf,ca,cb⟩:=fresh D f a b
  have charge:=triangle D p 4 f a b c af bf cf ba.symm ca.symm cb.symm
  have one : f.val∩(Finset.univ\Q D)={a}:=by
    rw [←only];ext j;simp
  rw [sector_on,one,Finset.sum_singleton]
  norm_num [rate] at charge ⊢;linarith only [charge]

end
end DiskCovering.N30.Lower.B18.K10.Degrees.B18Actual.TenDegreeFaces
