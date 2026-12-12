module

public import DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.PrivateReceivers

@[expose] public section

namespace DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Retained
open Root (upperRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (cross vsub)
open DiskCovering.N30.Lower.Classification Classification.ShortCaps Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open B16.StarFaceGeometry DiskCovering.N30.Lower.B18.TwoEars DiskCovering.N30.Lower.B18.K9.Shell.Ears.TwoEars.Fan DiskCovering.N30.Lower.B18.TwoEars.Fan DiskCovering.Geometry.UnitDiskVoronoi.VoronoiBoundaryLink DiskCovering.Geometry.Basic.VectorAngle DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
open scoped BigOperators Classical
noncomputable section
variable {n : ℕ} {r : ℝ} (D : RadialStrictVoronoiCover n r)

def right {span : MixedSpan D} (A : TwoCuts D span) (z : Fin D.B) : Fin D.B:=
  if z=A.i then N D (N D A.i) else if z=A.j then N D (N D A.j) else N D z

def left {span : MixedSpan D} (A : TwoCuts D span) (z : Fin D.B) : Fin D.B:=
  if N D (N D A.i)=z then A.i else if N D (N D A.j)=z then A.j else prev D.boundary z

def incoming (z a : Fin D.B) : Real.Angle:=if N D (N D a)=z then
  (ray D (O D z) (O D (prev D.boundary z)):Real.Angle)-(ray D (O D z) (O D a):Real.Angle) else 0
def outgoing (z a : Fin D.B) : Real.Angle:=if z=a then
  (ray D (O D z) (O D (N D (N D a))):Real.Angle)-(ray D (O D z) (O D (N D z)):Real.Angle) else 0

private theorem removed (f : Subscribers D) (a z : Fin D.B) (ear : Ear D f.val a) (survives : z≠N D a) :
    (angleAt (O D z) (Classification.BoundaryFacePrices.face D a):Real.Angle)=incoming D z a+outgoing D z a:=by
  have di : a≠N D (N D a):=fun e=>ear.distinct (congrArg (O D) e)
  by_cases h : z=a
  · subst z
    simpa only [incoming,outgoing,ite_eq_right di.symm,ite_true,zero_add] using (ear_directions D ear).1
  by_cases b : N D (N D a)=z
  · have back : prev D.boundary z=N D a:=(eq_prev_of_next D.boundary b).symm
    simp only [incoming,outgoing,ite_eq_left b,ite_eq_right h,add_zero,back]
    simpa only [b] using (ear_directions D ear).2
  obtain ⟨ha,hb,ab⟩:=boundary_labels D a
  obtain ⟨_,hc,bc⟩:=boundary_labels D (N D a)
  rw [ear.same] at hc
  have labels:=face_vertices_of_three D.normalizedCover (Classification.BoundaryFacePrices.face D a) ab ear.distinct bc ha hb hc
  have absent : O D z∉(Classification.BoundaryFacePrices.face D a).val:=by
    rw [labels];simp only [Finset.mem_insert,Finset.mem_singleton,D.boundary.owner_injective.eq_iff]
    exact fun q=>q.elim h (fun q'=>q'.elim survives (Ne.symm b))
  simp [angleAt,absent,incoming,outgoing,b,h]

/-- Every retained boundary owner has its whole incident angle, including
a reflex corner, measured against the very two rays of the retained ring. -/
theorem original (hU : D.rho<upperRadius) {span : MixedSpan D} (A : TwoCuts D span) (z : Fin D.B)
    (zx : z≠N D A.i) (zy : z≠N D A.j) :
    (∑ f∈(Finset.univ : Finset D.Face)\layer D (Q D) 0,angleAt (O D z) f)=
      eta D z (left D A z)+eta D z (right D A z):=by
  let S:=(Finset.univ : Finset D.Face)\layer D (Q D) 0
  let a:=O D z
  let o:=vsub (0,0) (D.center a)
  let l:=vsub (D.center (O D (left D A z))) (D.center a)
  let t:=vsub (D.center (O D (right D A z))) (D.center a)
  let angleF:=angleAt (c:=D.center) a
  have starts : A.i≠A.j:=fun e=>A.distinct (congrArg (Classification.BoundaryFacePrices.face D) e)
  have ends : N D (N D A.i)≠N D (N D A.j):=D.boundary.next_injective.ne (D.boundary.next_injective.ne starts)
  have lin : 0<cross (D.center (O D (left D A z))) (D.center a):=by
    unfold left
    split
    next e=>simpa only [a,e] using positive_cut D hU A.first
    next _=>
      split
      next e=>simpa only [a,e] using positive_cut D hU A.second
      next _=>simpa only [a,N,next_prev] using Classification.OwnerEdgeGeometry.owner_gap_positive D (prev D.boundary z)
  have rout : 0<cross (D.center a) (D.center (O D (right D A z))):=by
    unfold right
    split
    next e=>simpa only [a,e] using positive_cut D hU A.first
    next _=>
      split
      next e=>simpa only [a,e] using positive_cut D hU A.second
      next _=>exact Classification.OwnerEdgeGeometry.owner_gap_positive D z
  have lp : 0<cross o l:=by dsimp only [o,l,cross,vsub] at *;linarith only [lin]
  have rp : 0<cross t o:=by dsimp only [o,t,cross,vsub] at *;linarith only [rout]
  have base:=full_mod D (prev D.boundary z) z (next_prev D.boundary z)
  have total:=Finset.sum_sdiff (Finset.subset_univ (layer D (Q D) 0)) (f:=angleF)
  change (∑f∈S,angleF f)+(∑f∈layer D (Q D) 0,angleF f)=∑f,angleF f at total
  rw [A.original,Finset.sum_pair A.distinct] at total
  have bound:=sum_angle_cap D a
  apply lift_mod (Finset.sum_nonneg (fun f _=>lower_angle D a f))
    (by linarith only [total,bound,lower_angle D a (Classification.BoundaryFacePrices.face D A.i),lower_angle D a (Classification.BoundaryFacePrices.face D A.j)])
  · change 0<angle o l+angle o t
    rw [angle_symm o t];exact add_pos (angle_pos_lt_pi_of_cross_pos lp).1 (angle_pos_lt_pi_of_cross_pos rp).1
  · change angle o l+angle o t<2*Real.pi
    rw [angle_symm o t];linarith only [(angle_pos_lt_pi_of_cross_pos lp).2,(angle_pos_lt_pi_of_cross_pos rp).2]
  · let u:=fun j : Fin D.B=>(ray D a (O D j):Real.Angle)
    have subL : incoming D z A.i+incoming D z A.j=u (prev D.boundary z)-u (left D A z):=by
      by_cases i : N D (N D A.i)=z
      · have j : N D (N D A.j)≠z:=fun d=>ends (i.trans d.symm)
        simp only [incoming,left,ite_eq_left i,ite_eq_right j,add_zero,u,a]
      · by_cases j : N D (N D A.j)=z <;> simp [incoming,left,i,j,u,a]
    have subR : outgoing D z A.i+outgoing D z A.j=u (right D A z)-u (N D z):=by
      by_cases i : z=A.i
      · have j : z≠A.j:=fun d=>starts (i.symm.trans d)
        simp only [outgoing,right,ite_eq_left i,ite_eq_right j,add_zero,u,a]
      · by_cases j : z=A.j <;> simp [outgoing,right,i,j,starts.symm,u,a]
    have pay:=congrArg Real.Angle.coeHom total
    change (((∑f∈S,angleF f:ℝ):Real.Angle)+((angleF (Classification.BoundaryFacePrices.face D A.i):Real.Angle)+(angleF (Classification.BoundaryFacePrices.face D A.j):Real.Angle)))=
      ((∑f,angleAt (O D z) f:ℝ):Real.Angle) at pay
    rw [base] at pay
    have first:=removed D A.x A.i z A.first zx
    have last:=removed D A.y A.j z A.second zy
    change (angleF (Classification.BoundaryFacePrices.face D A.i):Real.Angle)=_ at first
    change (angleF (Classification.BoundaryFacePrices.face D A.j):Real.Angle)=_ at last
    rw [first,last] at pay
    have cost : incoming D z A.i+outgoing D z A.i+(incoming D z A.j+outgoing D z A.j)=
        (u (prev D.boundary z)-u (left D A z))+(u (right D A z)-u (N D z)):=by
      rw [←subL,←subR];abel
    rw [cost] at pay
    change ((∑f∈S,angleF f:ℝ):Real.Angle)+(u (prev D.boundary z)-u (left D A z)+(u (right D A z)-u (N D z)))=
      u (prev D.boundary z)-u (N D z) at pay
    change ((∑f∈S,angleF f:ℝ):Real.Angle)=((angle o l+angle o t:ℝ):Real.Angle)
    rw [angle_symm o t,Real.Angle.coe_add,positive_mod lp,positive_mod rp]
    calc
      _ = (((∑f∈S,angleF f:ℝ):Real.Angle)+(u (prev D.boundary z)-u (left D A z)+(u (right D A z)-u (N D z))))-
        (u (prev D.boundary z)-u (left D A z)+(u (right D A z)-u (N D z))):=by abel
      _ = _:=by rw [pay];dsimp only [u,ray,l,t,a];abel

end
end DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Retained
