module

public import DiskCovering.N30.Lower.B18.K10.Degrees.Faces
public import DiskCovering.N30.Lower.B18.K10.Dss

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.Degrees.B18Actual.TenDegreeBill
open Root (upperRadius)
open DiskCovering.Geometry.UnitDiskVoronoi B16.Individual.Classification DiskCovering.N30.Lower.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open Classification.BoundaryFacePrices B16.StarFaceGeometry K9.Shell.Ears.NinePath.Ring DiskCovering.N30.Lower.B18.K10.Degrees.B18Actual.TenDegreeFaces
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open DiskCovering.N30.Lower.B18.K10.Degrees.B18Actual.TenDegreeData
open scoped BigOperators Classical
noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
variable (hk : P.size=10) (whole : originalBlock M.root=interiorSites M.diagram.center)
local notation "D" => M.diagram
local notation "F" => layer D (Q D) 3

def mass {R : Type} [Field R] (p : Profile) (dx dy : Nat) : R :=
  let c:=fun i : Fin 5=>(rows p i).fare
  (12*(c 0:R)+(((c 1):R)-c 0)*(dx:R)+(((c 2):R)-c 0)*(dy:R)+
    2*((c 3:R)-c 1-c 2+c 0)+10*(c 4:R))/1000000
def total (dx dy : Nat) : ℝ := mass 2 dx dy

private theorem counted {ι : Type} [DecidableEq ι] (S X : Finset ι) (sx : X⊆S) (q : ℝ) :
    (∑i∈S,(if i∈X then q else 0))=(X.card:ℝ)*q:=by
  simp [Finset.sum_ite_mem,Finset.inter_eq_right.mpr sx,nsmul_eq_mul]

theorem central_angles (z : Fin M.diagram.m) (zd : z∈deepSites M.diagram.center) :
    (∑f∈F,angleAt z f)=2*Real.pi:=by
  calc
    _=∑f : M.diagram.Face,angleAt z f:=Finset.sum_subset (Finset.subset_univ _) (fun f _ no=>by
      have absent : z∉f.val:=fun h=>no (at_deep D zd h)
      simp [angleAt,absent])
    _=_:=all_angles M.diagram.normalizedCover (mem_interiorSites.mp (Finset.mem_sdiff.mp zd).1) (Finset.subset_univ _)

include P hk whole in
theorem account (p : Profile) (hm : M.diagram.m=30) (hb : M.diagram.B=18) {x y : Fin M.diagram.m}
    (pair : deepSites M.diagram.center={x,y}) (edge : VoronoiAdjacent M.diagram.center x y) :
    (∑f∈F,area f upperRadius)+(∑f∈layer D (Q D) 2,(area f upperRadius-(1/2)*sector D (Finset.univ\Q D) f))+
      (rate (px p)+rate (py p))*(2*Real.pi)≤mass p (neighbors M.diagram.center x).card (neighbors M.diagram.center y).card:=by
  let X:=B16.StarFaceGeometry.star M.diagram.center x
  let Y:=B16.StarFaceGeometry.star M.diagram.center y
  have xd : x∈deepSites M.diagram.center:=by rw [pair];simp
  have yd : y∈deepSites M.diagram.center:=by rw [pair];simp
  have sx : X⊆F:=fun f h=>at_deep D xd ((mem_star f x).mp h)
  have sy : Y⊆F:=fun f h=>at_deep D yd ((mem_star f y).mp h)
  have sxy : X∩Y⊆F:=fun f h=>sx (Finset.mem_inter.mp h).1
  have cx : X.card=(neighbors M.diagram.center x).card:=star_card M.diagram.normalizedCover (mem_interiorSites.mp (Finset.mem_sdiff.mp xd).1)
  have cy : Y.card=(neighbors M.diagram.center y).card:=star_card M.diagram.normalizedCover (mem_interiorSites.mp (Finset.mem_sdiff.mp yd).1)
  have both : X∩Y=DiskCovering.N30.Lower.B18.TwoEars.bothDeep D x y:=by ext f;simp [X,Y,DiskCovering.N30.Lower.B18.TwoEars.bothDeep]
  have xy : x≠y:=edge.1
  have cut : (X∩Y).card=2:=by rw [both];exact (DiskCovering.N30.Lower.B18.TwoEars.both_card D xy pair).trans (ite_eq_left edge)
  have core:=DiskCovering.N30.Lower.B18.TwoEars.ten_faces M P hm hb whole hk
  have rimCount : (layer D (Q D) 2).card=10:=by
    have c:=two_count M P whole
    rw [hk] at c; rw [whole] at c; exact c
  let k:=fun i : Fin 5=>((rows p i).fare:ℝ)
  have each (f : M.diagram.Face) : fee p (decide (x∈f.val)) (decide (y∈f.val))=
      k 0+(if f∈X then k 1-k 0 else 0)+(if f∈Y then k 2-k 0 else 0)+
      (if f∈X∩Y then k 3-k 1-k 2+k 0 else 0):=by
    by_cases a:x∈f.val <;> by_cases b:y∈f.val <;> simp [fee,k,X,Y,mem_star,a,b]
    ring
  have hi:=Finset.sum_le_sum (s:=F) (fun f _=>DiskCovering.N30.Lower.B18.K10.Degrees.B18Actual.TenDegreeFaces.central D p x y xy f)
  have out:=Finset.sum_le_sum (s:=layer D (Q D) 2) (fun f on=>DiskCovering.N30.Lower.B18.K10.Degrees.B18Actual.TenDegreeFaces.rim D p f on)
  simp only [each,Finset.sum_add_distrib,←Finset.mul_sum,←Finset.sum_div,
    counted _ _ sx,counted _ _ sy,counted _ _ sxy,cx,cy,cut,central_angles M x xd,central_angles M y yd,
    Finset.sum_const,nsmul_eq_mul,core,Nat.cast_ofNat] at hi
  simp only [Finset.sum_const,nsmul_eq_mul,rimCount,Nat.cast_ofNat] at out
  dsimp only [mass,k] at *
  linarith only [hi,out]

include P hk whole in
theorem physical (hm : M.diagram.m=30) (hb : M.diagram.B=18) {x y : Fin M.diagram.m}
    (pair : deepSites M.diagram.center={x,y}) (edge : VoronoiAdjacent M.diagram.center x y) :
    (7.46:ℝ)*(2*Real.pi)-18*1.5968+0.5636*(ears D:ℝ) ≤ total (neighbors M.diagram.center x).card (neighbors M.diagram.center y).card:=by
  have upper:=account M P hk whole 2 hm hb pair edge
  have lower:=K9.Shell.B18Actual.NineAnnulus.inner_lower M P whole hm hb
  dsimp only [total]
  have xrate : rate (px 2)=0.27:=by rw [show px 2=2700 by decide +kernel];norm_num [rate]
  have yrate : rate (py 2)= -0.90:=by rw [show py 2= -9000 by decide +kernel];norm_num [rate]
  rw [xrate,yrate] at upper
  linarith only [lower,upper]

def openDegrees (a b e : Nat) := decide (¬(a=1 ∧ 6≤b ∨ (a=2 ∧ b=6 ∧ e=1)))

theorem filter {a b e : Nat} (room : a+b≤8) (e1 : e≤1)
    (physicalBill : 7.46*(2*Real.pi)-18*1.5968+0.5636*(e:ℝ) ≤ total (a+3) (b+3)) :
    openDegrees a b e=true:=by
  apply decide_eq_true
  have pi:=Real.pi_gt_d6
  have hr2 : rows 2=prices2:=funext fun k=>by fin_cases k <;> decide +kernel
  rintro (⟨rfl,six⟩|⟨rfl,rfl,rfl⟩)
  · have cases : b=6 ∨ b=7:=by omega
    rcases cases with rfl|rfl <;> interval_cases e <;> norm_num [total,mass,hr2,prices2] at physicalBill <;> linarith only [physicalBill,pi]
  · norm_num [total,mass,hr2,prices2] at physicalBill;linarith only [physicalBill,pi]

end
end DiskCovering.N30.Lower.B18.K10.Degrees.B18Actual.TenDegreeBill
