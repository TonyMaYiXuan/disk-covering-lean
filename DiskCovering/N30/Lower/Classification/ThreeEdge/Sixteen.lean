module

public import DiskCovering.N30.Lower.Classification.ThreeEdge.Rows
public import DiskCovering.N30.Lower.Classification.ThreeEdge.Count

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.ThreeEdge
open Root (upperRadius upperRadiusQ)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (cross length length_nonneg sqNorm vsub)

open DiskCovering.N30.Lower.Classification.ShortSeparator (path point)
open DiskCovering.N30.Lower.Classification.ShortCaps (arcCross arcTurn)
open scoped BigOperators Classical
noncomputable section
variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)

def physical_price {i : Fin D.B} {k : ℕ} (P : Chain D i (path D i k))
    (hU : D.rho<upperRadius) (hk : 1≤k ∧ k≤9) (w : DiskCovering.N30.Lower.Classification.ShortCaps.RodPrice) (ws : w.span=k) :
    let a:=point D i 0
    let b:=point D i k
    Price.Geometry w (DiskCovering.Geometry.Basic.SignedAngle.value a b) (length (vsub b a))
      (cutArea a (D.center P.p) (D.center P.s) b) (cross a b) := by
  let a:=point D i 0
  let b:=point D i k
  let d:=DiskCovering.Geometry.Basic.SignedAngle.value a b
  let h:=Real.sqrt (length a*length b)
  have H:=footprint D P hU hk
  have dn : 0≤d:=H.1
  have hn : 0≤h:=Real.sqrt_nonneg _
  have hs : h^2=length a*length b:=Real.sq_sqrt (mul_nonneg (length_nonneg _) (length_nonneg _))
  have up : 0≤upperRadius:=by norm_num [upperRadius,upperRadiusQ]
  have inc : (2*D.rho)^2≤(2*upperRadius)^2:=
    pow_le_pow_left₀ (by linarith only [D.radius_nonneg]) (by linarith only [hU]) 2
  refine ⟨h,hn,by simpa only [ws] using H.2,?_,?_,
    envelope up ((DiskCovering.N30.Lower.Classification.ShortCaps.rod D P.left).trans inc) ((DiskCovering.N30.Lower.Classification.ShortCaps.rod D P.middle).trans inc) ((DiskCovering.N30.Lower.Classification.ShortCaps.rod D P.right).trans inc)⟩
  · have trig:=Real.sin_two_mul (d/2)
    rw [show 2*(d/2)=d by ring] at trig
    rw [DiskCovering.Geometry.Basic.SignedAngle.cross_value,hs]
    change length a*length b*Real.sin d=_
    rw [trig]
  · have pos : 0<length a:=by
      have far : 1-D.rho≤length a:=DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.boundary_center_far D.covering (D.boundary.owner_boundary i)
      have hi:=DiskCovering.N30.Lower.Classification.EightRim.radius_le D hU
      unfold DiskCovering.N30.Lower.Classification.EightRim.cap at hi
      linarith only [far,hi]
    have chord:=DiskCovering.N30.Lower.Classification.EightRim.chord (q:=b) pos
    have abs:=DiskCovering.Geometry.Basic.SignedAngle.abs_value a b
    rw [abs_of_nonneg dn] at abs
    rw [←abs] at chord
    have am : 2*h≤length a+length b:=by
      apply (sq_le_sq₀ (by linarith only [hn]) (add_nonneg (length_nonneg _) (length_nonneg _))).mp
      nlinarith only [hs,sq_nonneg (length a-length b)]
    have nonneg:=Real.sin_nonneg_of_nonneg_of_le_pi (show 0≤d/2 by linarith only [dn])
      (show d/2≤Real.pi by have:=endpoint_angle D P hU; change |d|<2 at this; linarith [(abs_lt.mp this).2,Real.pi_gt_three])
    have symm : length (vsub b a)=length (vsub a b):=by
      unfold length; congr 1; dsimp [sqNorm,vsub]; ring
    rw [symm]
    exact (mul_le_mul_of_nonneg_right am nonneg).trans chord

/-- Prices use the real two endpoints, all ordinary edges in their complementary arc,
and the three oriented rods. The bound applies for each of the six short spans. -/
theorem residual_faces {i : Fin D.B} {k : ℕ} (P : Cut D i (path D i k))
    (hB : D.B=16) (hU : D.rho<upperRadius) (h0 : 1≤k) (hk : k≤6) :
    35-k<(outsideFaces D P).card := by
  let j : Fin 6:=⟨k-1,by omega⟩
  let r:=Price.rows j
  obtain ⟨m0,q0,sk,faceNum,ord,cap⟩:=Price.verified j
  have ws : r.span=k:=by change r.span=j.val+1 at sk; dsimp [j] at sk; omega
  let l:=16-k
  have sum : k+l=D.B:=by omega
  let a:=point D i 0
  let b:=point D i k
  let d:=DiskCovering.Geometry.Basic.SignedAngle.value a b
  let K:=cutArea a (D.center P.p) (D.center P.s) b
  have geo:=physical_price D P.toChain hU ⟨h0,by omega⟩ r.cut ws
  have dn:=(footprint D P.toChain hU ⟨h0,by omega⟩).1
  have d2:=endpoint_angle D P.toChain hU
  change |d|<2 at d2
  have cut : -2*K<(r.cut.loss:ℝ)-(r.slope:ℝ)*d+cross a b := by
    exact Price.sound geo (show 0≤r.slope by linarith only [m0]) 17 cap (by decide) (by decide)
      (by simpa using dn) (by simpa using (abs_lt.mp d2).2.le)
  have each (v : ℕ) : (r.slope:ℝ)*DiskCovering.Geometry.Basic.SignedAngle.value (point D i (k+v)) (point D i (k+v+1))≤
      cross (point D i (k+v)) (point D i (k+v+1))+(r.intercept:ℝ) := by
    obtain ⟨hg,hh,h₁,hgeo,hcross⟩:=switch_angle_budget D hU (path D i (k+v))
    simp only [point,DiskCovering.N30.Lower.Classification.ShortCaps.path_step]
    exact (DiskCovering.N30.Lower.Classification.AngleSupport.affine_support ord m0 q0 hg hh h₁ hgeo).trans_eq
      (congrArg (fun v : ℝ=>v+(r.intercept:ℝ)) hcross.symm)
  have ordinary:=Finset.sum_le_sum (s:=Finset.range l) (fun v _=>each v)
  rw [←Finset.mul_sum,Finset.sum_add_distrib] at ordinary
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at ordinary
  change (r.slope:ℝ)*arcTurn D i k l≤arcCross D i k l+(l:ℝ)*(r.intercept:ℝ) at ordinary
  rw [remaining_turn D sum (by omega) P.toChain hU] at ordinary
  have flow:=outside_flux D sum h0 (by omega) P
  have bound:=Finset.sum_le_sum (s:=outsideFaces D P) (fun f _=>DiskCovering.N30.Lower.Classification.ShortCaps.face_charge_le D hU f)
  change (∑ f∈outsideFaces D P,DiskCovering.N30.Lower.Classification.ShortCaps.faceFlux D f)≤_ at bound
  simp only [Finset.sum_const,nsmul_eq_mul] at bound
  have calcLoss : (r.cut.loss:ℝ)=(r.slope:ℝ)*(2*3.141592:ℝ)-(l:ℝ)*(r.intercept:ℝ)-
      (r.faces:ℝ)*(DiskCovering.N30.Lower.Classification.AngleSupport.charge:ℝ) := by
    simp only [Price.Row.cut,ws,l,Rat.cast_sub,Rat.cast_mul,Rat.cast_ofNat,Rat.cast_natCast]
    norm_num
  rw [calcLoss] at cut
  have pi := mul_le_mul_of_nonneg_left (show 2*(3.141592:ℝ)≤2*Real.pi by linarith only [Real.pi_gt_d6])
    (show 0≤(r.slope:ℝ) from Rat.cast_nonneg.mpr (by linarith only [m0]))
  dsimp only [d,a,b,cutArea,K] at cut
  have physical : (r.faces:ℝ)*(DiskCovering.N30.Lower.Classification.AngleSupport.charge:ℝ)<((outsideFaces D P).card:ℝ)*(DiskCovering.N30.Lower.Classification.AngleSupport.charge:ℝ):=by
    linarith only [pi,cut,ordinary,flow,bound]
  have lt : r.faces<(outsideFaces D P).card:=by exact_mod_cast (lt_of_mul_lt_mul_right physical (by norm_num [DiskCovering.N30.Lower.Classification.AngleSupport.charge,upperRadiusQ]))
  change 35≤r.faces+r.span at faceNum
  omega

/-- A short three-edge cap on a 29-site B16 diagram has at most one original
interior label besides its two internal path vertices. -/
theorem one_site {i : Fin D.B} {k : ℕ} (P : Cut D i (path D i k)) (hm : D.m=29)
    (hB : D.B=16) (hU : D.rho<upperRadius) (h0 : 1≤k) (hk : k≤6) :
    (insideSites D P).card≤1 := by
  apply Finset.card_le_one.mpr
  intro x hx y hy
  by_contra ne
  have count:=two_inside_count D h0 (by omega) P hx hy ne
  have other:=residual_faces D P hB hU h0 hk
  have total : (outsideFaces D P).card+(capFaces D P).card=D.faces.card:=by
    rw [outsideFaces,Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _),Finset.card_univ]
    exact Fintype.card_coe _
  have all:=(diagram_faces D).2
  omega

end
end DiskCovering.N30.Lower.Classification.ThreeEdge
