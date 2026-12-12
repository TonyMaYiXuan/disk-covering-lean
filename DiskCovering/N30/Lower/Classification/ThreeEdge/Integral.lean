module

public import DiskCovering.N30.Lower.Classification.ThreeEdge.Filling
public import DiskCovering.N30.Lower.Classification.ShortCapsDouble

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.ThreeEdge
open Root (upperRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (cross)

open DiskCovering.Geometry.UnitDiskVoronoi
open DiskCovering.N30.Lower.Classification.ShortSeparator hiding Bridge no_jump short_span endpoint_angle
open DiskCovering.N30.Lower.Classification.ShortCaps hiding capFaces cap_integral outsideFaces outside_flux remaining_turn
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation DiskCovering.Geometry.FiniteComplex.FiniteBoundaryIntegral B16.Individual.PhysicalFloor
open scoped BigOperators Classical
noncomputable section
variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)

theorem cap_integral {i : Fin D.B} {k : ℕ} (h0 : 0<k) (hk : k<D.B) (P : Cut D i (path D i k))
    (w : Fin D.m × Fin D.m→ℝ) (skew : ∀ a b,w (a,b)+w (b,a)=0) :
    (∑ f∈capFaces D P,∑ e∈directedEdges (positiveTriangle f),w e)=
      (∑ j∈steps D i k,w (outerPair D j))-w (D.boundary.owner i,P.p)-w (P.p,P.s)-
        w (P.s,D.boundary.owner (path D i k)) := by
  let a:=D.boundary.owner i
  let b:=D.boundary.owner (path D i k)
  have ab : a≠b:=by
    intro e
    have hp : path D i 0=path D i k:=D.boundary.owner_injective e
    have bad:=path_injOn D i (show k+1≤D.B by omega)
      (show 0∈Finset.range (k+1) by simp) (show k∈Finset.range (k+1) by simp) hp
    omega
  let g:=fun x : Fin D.m=>if x=a then -(w (a,P.p)+w (P.p,P.s)) else if x=P.p then -w (P.p,P.s)
      else if x=b then w (P.s,b) else 0
  have ga : g a= -(w (a,P.p)+w (P.p,P.s)):=by simp [g]
  have gb : g b=w (P.s,b):=by simp [g,ab.symm,show b≠P.p from (nonowner_ne D P.p_inside _).symm]
  have gp : g P.p= -w (P.p,P.s):=by simp [g,show P.p≠a from nonowner_ne D P.p_inside _]
  have gs : g P.s=0:=by simp [g,show P.s≠a from nonowner_ne D P.s_inside _,P.middle.1.symm,
    show P.s≠b from nonowner_ne D P.s_inside _]
  let wt:=fun e : Fin D.m × Fin D.m=>w e+(g e.1-g e.2)
  have hsk (x y : Fin D.m) : wt (x,y)+wt (y,x)=0:=by dsimp [wt]; linarith only [skew x y]
  have l : wt (a,P.p)=0:=by simp only [wt,ga,gp]; ring
  have m : wt (P.p,P.s)=0:=by simp [wt,gp,gs]
  have rr : wt (P.s,b)=0:=by simp [wt,gs,gb]
  have S:=stokes D hk.le P wt hsk l m rr
  have face (f : D.Face) : (∑ e∈directedEdges (positiveTriangle f),wt e)=
      ∑ e∈directedEdges (positiveTriangle f),w e := by
    simp only [wt,Finset.sum_add_distrib,face_potential D f g,add_zero]
  simp_rw [face] at S
  simp only [wt,Finset.sum_add_distrib,arc_potential D hk.le g] at S
  change (∑ f∈capFaces D P,∑ e∈directedEdges (positiveTriangle f),w e)=
    (∑ j∈steps D i k,w (outerPair D j))+(g a-g b) at S
  rw [ga,gb] at S
  linarith only [S]

def outsideFaces {i : Fin D.B} {k : ℕ} (P : Cut D i (path D i k)) := Finset.univ\capFaces D P

theorem outside_flux {i : Fin D.B} {k l : ℕ} (ht : k+l=D.B) (h0 : 0<k) (hk : k<D.B)
    (P : Cut D i (path D i k)) :
    arcCross D i k l+cross (point D i 0) (D.center P.p)+cross (D.center P.p) (D.center P.s)+
      cross (D.center P.s) (point D i k)=∑f∈outsideFaces D P, faceFlux D f := by
  let φ:=faceFlux D
  have split:=Finset.sum_sdiff (Finset.subset_univ (capFaces D P)) (f:=φ)
  change (∑f∈outsideFaces D P,φ f)+(∑f∈capFaces D P,φ f)=∑f,φ f at split
  have cap:=cap_integral D h0 hk P (edgeFlux D) (fun a b=>by dsimp [edgeFlux,cross]; ring)
  change (∑ f∈capFaces D P,φ f)=(∑ t∈steps D i k,edgeCross D t)-
    cross (point D i 0) (D.center P.p)-cross (D.center P.p) (D.center P.s)-cross (D.center P.s) (point D i k) at cap
  rw [arc_cross_sum D hk.le] at cap
  have full:=DiskCovering.N30.Lower.Classification.ShortCaps.full_flux D
  have I : steps D i D.B=Finset.univ:=Finset.eq_univ_of_card _ (by rw [steps_card D i le_rfl,Fintype.card_fin])
  have s:=arc_cross_sum D (i:=i) (k:=D.B) le_rfl
  rw [I] at s
  have dis : arcCross D i 0 D.B=arcCross D i 0 k+arcCross D i k l:=by
    calc
      _ = arcCross D i 0 (k+l):=congrArg (arcCross D i 0) ht.symm
      _ = _:=by simp only [arcCross,zero_add,Finset.sum_range_add]
  rw [dis] at s
  change (∑ f,φ f)=∑ t,edgeCross D t at full
  change _=∑ f∈outsideFaces D P,φ f
  linarith only [split,cap,full,s]

theorem remaining_turn {i : Fin D.B} {k l : ℕ} (ht : k+l=D.B) (hk : k≤9)
    (P : Chain D i (path D i k)) (hU : D.rho<upperRadius) :
    arcTurn D i k l=2*Real.pi-DiskCovering.Geometry.Basic.SignedAngle.value (point D i 0) (point D i k) := by
  have J:=no_jump D hU hk P
  unfold DiskCovering.Geometry.Basic.PrincipalAngleLift.«prefix» DiskCovering.Geometry.Basic.SignedAngle.turn at J
  rw [←Finset.sum_div] at J
  have short:=(div_left_inj₀ (by positivity : 2*Real.pi≠0)).mp J
  have cycle: arcTurn D i 0 (k+l)=2*Real.pi:=ht.symm ▸ full_angle D i
  simp only [arcTurn,zero_add,Finset.sum_range_add] at cycle ⊢
  linarith only [cycle,short]

end
end DiskCovering.N30.Lower.Classification.ThreeEdge
