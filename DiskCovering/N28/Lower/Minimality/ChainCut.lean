module

public import DiskCovering.N28.Lower.Minimality.ChainPrice

@[expose] public section

namespace DiskCovering.N28.Lower.Minimality.ThreeChain
open Root (upperRadius upperRadiusQ)
open Geometry.Basic (cross length sqDist_eq)
open Geometry.Radial (sqDist_swap)
open Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open DiskCovering.N28.Lower.Minimality.OwnerEdgeTax DiskCovering.N28.Lower.Minimality.TwoSideCapacity Classification.OwnerJensen
open Geometry.Radial.BoundaryFaceOrientation Geometry.Wheel.PolarChordDistance
open Classification.OwnerCycleRotation (shifted next_shift)
open scoped BigOperators Classical
noncomputable section
variable {d : Fin 27 → Point} {C : BoundaryCycle d} {h16 : C.count=16}

def endIndex (m : Fin 6) : Fin 16 :=
  ⟨count m, (Nat.succ_le_of_lt m.isLt).trans_lt (by decide : 6 < 16)⟩
def sector (m : Fin 6) := Finset.univ.filter (fun j : Fin 16 => j.val<count m)

private theorem arc_count (m : Fin 6) : (sector m).card=count m := by fin_cases m <;> decide

theorem turn_le {n : ℕ} {d : Fin n → Point} {C : BoundaryCycle d} (hn : NormalizedCover d upperRadius) (j : Fin C.count) :
    delta C j≤DiskCovering.N28.Lower.Minimality.ThreeFan.beta j+DiskCovering.N28.Lower.Minimality.ThreeFan.beta (C.next j) := by
  have hu : 0<upperRadius := by norm_num [upperRadius,upperRadiusQ]
  have hs : upperRadius<1/2 := by norm_num [upperRadius,upperRadiusQ]
  have h := mul_le_mul_of_nonneg_left (edge_le_mean C hn hu hs j) Real.pi_pos.le
  have hb (k : Fin C.count) : Real.pi*footprint upperRadius C k=DiskCovering.N28.Lower.Minimality.ThreeFan.beta k := Energy.SupportCapacity.UnitCircleFootprint.pi_share _ _
  change 2*Real.pi*edgeTurn C j≤_
  rw [←hb,←hb]
  linarith only [h]

private theorem chain_product (hn : NormalizedCover d upperRadius) (a : Fin 16) (m : Fin 6) :
    (DiskCovering.N28.Lower.Minimality.ThreeFan.M:ℝ)^2+129/10*(max 0 (anglePrefix (C:=C) (h16:=h16) a (count m)-(m.val:ℝ)*(capAngle:ℝ)))^2≤
      DiskCovering.N28.Lower.Minimality.ThreeFan.R (shifted h16 a 0)*DiskCovering.N28.Lower.Minimality.ThreeFan.R (shifted h16 a (endIndex m)) := by
  let e := shifted h16 a
  let angle := fun j : Fin 16 => delta C (e j)
  let β := fun j : Fin 16 => DiskCovering.N28.Lower.Minimality.ThreeFan.beta (e j)
  have bound (j : Fin 16) : angle j≤β j+β (j+1) := by
    simpa only [angle,β,e,next_shift] using turn_le hn (e j)
  have pre (v : Fin 6) : DiskCovering.N28.Lower.Minimality.OwnerChords15.pref angle (count v) ≤ β 0+β (endIndex v)+(v.val:ℝ)*(capAngle:ℝ) := by
    induction v using Fin.induction with
    | zero =>
      have h : DiskCovering.N28.Lower.Minimality.OwnerChords15.pref angle 1 = angle 0 := by
        calc
          _ = DiskCovering.N28.Lower.Minimality.OwnerChords15.pref angle 0 + angle 0 := DiskCovering.N28.Lower.Minimality.OwnerChords15.step angle (0 : Fin 16)
          _ = _ := by simp [DiskCovering.N28.Lower.Minimality.OwnerChords15.pref]
      rw [show count (0 : Fin 6) = 1 by decide,
        show endIndex (0 : Fin 6) = (0 : Fin 16) + 1 by decide, h]
      simpa only [Fin.val_zero,Nat.cast_zero,zero_mul,add_zero] using bound 0
    | succ i ih =>
      have eq : endIndex i.succ=endIndex i.castSucc+1 := by fin_cases i <;> decide
      have k := DiskCovering.N28.Lower.Minimality.OwnerChords15.step angle (endIndex i.castSucc)
      have upper := (DiskCovering.N28.Lower.Minimality.ThreeFan.from_owner hn (e (endIndex i.castSucc))).2.1
      change β (endIndex i.castSucc)≤911/4000 at upper
      change DiskCovering.N28.Lower.Minimality.OwnerChords15.pref angle ((endIndex i.castSucc).val+1)≤_
      rw [k,eq]
      have vb : (i.succ.val:ℝ)=(i.castSucc.val:ℝ)+1 := by simp
      rw [vb]
      change DiskCovering.N28.Lower.Minimality.OwnerChords15.pref angle (endIndex i.castSucc).val ≤
        β 0 + β (endIndex i.castSucc) + (i.castSucc.val : ℝ) * (capAngle : ℝ) at ih
      norm_num [capAngle] at ih ⊢
      linarith only [ih,bound (endIndex i.castSucc),upper]
  let j := endIndex m
  let x := anglePrefix (C:=C) (h16:=h16) a (count m)
  have u := DiskCovering.N28.Lower.Minimality.ThreeFan.from_owner hn (e 0)
  have v := DiskCovering.N28.Lower.Minimality.ThreeFan.from_owner hn (e j)
  have h : max 0 (x-(m.val:ℝ)*(capAngle:ℝ)) ≤ β 0+β j :=
    max_le (add_nonneg u.1 v.1) (by have hp := pre m; change x≤β 0+β j+_ at hp; linarith only [hp])
  have mul := mul_le_mul u.2.2 v.2.2 (by dsimp [DiskCovering.N28.Lower.Minimality.ThreeFan.M]; positivity)
    (by norm_num [DiskCovering.N28.Lower.Minimality.ThreeFan.M] at u; nlinarith only [u.2.2,sq_nonneg (β 0)])
  have sq := pow_le_pow_left₀ (le_max_left ..) h 2
  change (DiskCovering.N28.Lower.Minimality.ThreeFan.M:ℝ)^2+129/10*(max 0 (x-(m.val:ℝ)*(capAngle:ℝ)))^2≤
    DiskCovering.N28.Lower.Minimality.ThreeFan.R (e 0)*DiskCovering.N28.Lower.Minimality.ThreeFan.R (e j)
  change ((DiskCovering.N28.Lower.Minimality.ThreeFan.M:ℝ)+151/20*(β 0)^2)*((DiskCovering.N28.Lower.Minimality.ThreeFan.M:ℝ)+151/20*(β j)^2)≤_ at mul
  norm_num [DiskCovering.N28.Lower.Minimality.ThreeFan.M] at mul ⊢
  nlinarith only [mul,sq,sq_nonneg (β 0-β j),sq_nonneg (β 0*β j),sq_nonneg (β 0),sq_nonneg (β j)]

/-- A directed three-edge path in scaled coordinates. The face sum records the
orientation of the original triangles bounded by the path and the owner arc. -/
structure Filling (h16 : C.count=16) (a : Fin 16) (m : Fin 6) where
  p : Fin 27
  s : Fin 27
  face : Finset (VoronoiFace d)
  left : sqDist (pa h16 a 0) (point (d p))≤4
  middle : sqDist (point (d p)) (point (d s))≤4
  right : sqDist (point (d s)) (pa h16 a (endIndex m))≤4
  area : (∑ f∈face,value f)=(∑ j∈sector m,ownerCost C (shifted h16 a j))-
    cross (pa h16 a 0) (pa h16 a (endIndex m))/2+
    (faceArea (pa h16 a (endIndex m)) (point (d s)) (point (d p))+
      faceArea (pa h16 a (endIndex m)) (point (d p)) (pa h16 a 0))

theorem diameter3 {o p s z : Point} (l : sqDist o p≤4) (m : sqDist p s≤4) (r : sqDist s z≤4) : sqDist o z≤36 := by
  have along (a b c d : ℝ) : (a-d)^2≤3*((a-b)^2+(b-c)^2+(c-d)^2) := by
    nlinarith only [sq_nonneg ((a-b)-(b-c)),sq_nonneg ((a-b)-(c-d)),sq_nonneg ((b-c)-(c-d))]
  dsimp only [sqDist] at l m r ⊢
  linarith only [l,m,r,along o.1 p.1 s.1 z.1,along o.2 p.2 s.2 z.2]

theorem Filling.small {a : Fin 16} {m : Fin 6} (F : Filling h16 a m) (hn : NormalizedCover d upperRadius) :
    F.face.card≤count m+4 := by
  let e := shifted h16 a
  let p := pa h16 a
  let k := endIndex m
  let angle := fun j : Fin 16 => delta C (e j)
  let cost := fun j : Fin 16 => ownerCost C (e j)
  let x := ∑ j∈sector m,angle j
  let rest := ∑ j∈(sector m)ᶜ,cost j
  have ac := arc_count m
  have ac' : (sector m)ᶜ.card=16-count m := by rw [Finset.card_compl,Fintype.card_fin,ac]
  have nr : count m≤6 := by unfold count; omega
  have cast : ((16-count m:Nat):ℝ)=16-(count m:ℝ) := by rw [Nat.cast_sub (by omega : count m≤16)]; norm_num
  have hh : upperRadius<1/2 := by norm_num [upperRadius,upperRadiusQ]
  have x0 : 0≤x := Finset.sum_nonneg fun i _ =>
    mul_nonneg (by positivity) (Classification.OwnerPositive.turn_pos C hn hh _).le
  have hard (j : Fin 16) : angle j≤(capAngle:ℝ) := by
    have h := turn_le hn (e j)
    have l := (DiskCovering.N28.Lower.Minimality.ThreeFan.from_owner hn (e j)).2.1
    have r := (DiskCovering.N28.Lower.Minimality.ThreeFan.from_owner hn (C.next (e j))).2.1
    norm_num [angle,capAngle]; linarith only [h,l,r]
  have front := Finset.sum_le_sum (s:=sector m) (fun j _ => hard j)
  have back := Finset.sum_le_sum (s:=(sector m)ᶜ) (fun j _ => hard j)
  rw [Finset.sum_const,ac,nsmul_eq_mul] at front
  rw [Finset.sum_const,ac',nsmul_eq_mul,cast] at back
  change x≤_ at front
  have full : (∑ j,angle j)=2*Real.pi := by
    have hw : ∑ j, edgeTurn C j = 1 := Geometry.Radial.BoundaryCenterWinding.boundary_centers_turn_one C hn hh
    rw [show (∑ j,angle j)=∑ j,delta C j from e.sum_comp (delta C)]
    simp only [delta,←Finset.mul_sum,hw,mul_one]
  have arcs := (Finset.sum_add_sum_compl (sector m) angle).trans full
  change x+_=2*Real.pi at arcs
  obtain ⟨phase,R,lens,lo,P⟩ := phase_data (h16:=h16) hn a
  have base : p 0=polarPoint (R 0) phase := by simpa [p,anglePrefix] using P 0
  have px : anglePrefix (C:=C) (h16:=h16) a (count m)=x := by simp only [x,angle,e,anglePrefix,sector,Finset.sum_filter]
  have endp : p k=polarPoint (R k) (phase+x) := by
    rw [←px]
    exact P k
  have dia := diameter3 F.left F.middle F.right
  change sqDist (p 0) (p k)≤36 at dia
  have far : x≤2*Real.pi-213/100 := by
    have small : (count m:ℝ)≤6 := by exact_mod_cast nr
    norm_num [capAngle] at front
    linarith only [front,small,Real.pi_gt_three]
  have short : x≤213/100 := by
    by_contra! large
    have bad := sqDist_gt_of_radial_sum base endp (eta:=x) (congrArg Real.cos (by ring))
      (r:=3) (by norm_num) (H:=343/100) (by norm_num) (by linarith only [lo 0,lo k])
      (angleMin:=213/100) (by norm_num) (by linarith [Real.pi_gt_three]) ⟨large.le,far⟩ (by
        have h := DiskCovering.N28.Lower.Minimality.ThreeFan.sine_at (a:=213/200) (v:=213/100/2) (by norm_num) (by norm_num) (by norm_num)
        norm_num [DiskCovering.N28.Lower.Minimality.ThreeFan.L] at h ⊢; linarith only [h])
    norm_num at bad
    exact (not_lt_of_ge dia) bad
  have area : cross (p 0) (p k)=R 0*R k*Real.sin x := by rw [base,endp,Geometry.FiniteComplex.FiniteSectorPacking.cross_polar,add_sub_cancel_left]
  have chord : sqDist (p 0) (p k)=(R 0-R k)^2+4*R 0*R k*Real.sin (x/2)^2 := by
    rw [base,endp,sqDist_eq,sqNorm_polarPoint,sqNorm_polarPoint,dot_polarPoint,add_sub_cancel_left]
    have cc := Real.cos_two_mul (x/2)
    rw [show 2*(x/2)=x by ring] at cc
    rw [show Real.cos x=1-2*Real.sin (x/2)^2 by nlinarith only [cc,Real.sin_sq_add_cos_sq (x/2)]]
    ring
  let K := faceArea (p k) (point (d F.s)) (point (d F.p))+faceArea (p k) (point (d F.p)) (p 0)
  have radius := chain_product (h16:=h16) hn a m
  rw [px] at radius
  have outer (i : Fin 5) : (t i:ℝ)*(2*Real.pi-x)-(16-(count m:ℝ))*(c i:ℝ)≤rest := by
    have priced (j : Fin 16) : (t i:ℝ)*angle j≤(c i:ℝ)+cost j := by
      fin_cases i
      · simpa [t,c,rates,FiveStar.Secant.row,angle,cost,ownerCost,point] using DiskCovering.N28.Lower.Minimality.FiveStar.price_row 0 C hn (e j)
      · simpa [t,c,rates,FiveStar.Secant.row,angle,cost,ownerCost,point] using DiskCovering.N28.Lower.Minimality.FiveStar.price_row 2 C hn (e j)
      · simpa [t,c,rates,DiskCovering.N28.Lower.Minimality.ThreeFanSecant16.priceData,angle,cost,ownerCost,point] using DiskCovering.N28.Lower.Minimality.ThreeFanSecant16.price 0 C hn (e j)
      · simpa [t,c,rates,DiskCovering.N28.Lower.Minimality.ThreeFanSecant16.priceData,angle,cost,ownerCost,point] using DiskCovering.N28.Lower.Minimality.ThreeFanSecant16.price 2 C hn (e j)
      · simpa [t,c,rates,DiskCovering.N28.Lower.Minimality.ThreeFanSecant16.priceData,angle,cost,ownerCost,point] using DiskCovering.N28.Lower.Minimality.ThreeFanSecant16.price 3 C hn (e j)
    have z := Finset.sum_le_sum (s:=(sector m)ᶜ) (fun j _ => priced j)
    rw [←Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,ac',nsmul_eq_mul,cast] at z
    have outsideAngle : (∑ j∈(sector m)ᶜ,angle j)=2*Real.pi-x := by linarith only [arcs]
    rw [outsideAngle] at z
    change _≤_+rest at z
    linarith only [z]
  let D : Actual m := {
    gap := x
    prod := R 0*R k
    chord := sqDist (p 0) (p k)
    quad := K
    rest := rest
    nonneg := x0
    short := short
    first := front
    last := by linarith only [arcs,back]
    diameter := dia
    length := by rw [lens 0,lens k]; exact radius
    chordLower := by rw [chord]; nlinarith only [sq_nonneg (R 0-R k)]
    quadUpper := fun j => by
      have h := local_area (A:=p k) (P:=point (d F.s)) (S:=point (d F.p)) (D:=p 0)
        (by rw [sqDist_swap]; exact F.right) (by rw [sqDist_swap]; exact F.middle)
        (by rw [sqDist_swap]; exact F.left) j
      rwa [sqDist_swap (p k) (p 0)] at h
    outside := outer }
  have contradiction := excluded D
  change (31-(count m:ℝ))*A<rest+(R 0*R k)*Real.sin x/2-K at contradiction
  rw [←area] at contradiction
  have all := (Finset.sum_add_sum_compl (sector m) cost).trans ((e.sum_comp (ownerCost C)).trans (total C hn))
  have partition := Finset.sum_add_sum_compl F.face (value (d:=d))
  have face := F.area
  change (∑ f∈F.face,value f)=(∑ j∈sector m,cost j)-cross (p 0) (p k)/2+K at face
  change (∑ j∈sector m,cost j)+rest=_ at all
  have bound := Finset.sum_le_sum (s:=F.faceᶜ) (fun f _ => face_max hn f)
  have fc : (voronoiFaces d).card=36 := by have := face_count C hn hh; omega
  rw [Finset.sum_const,nsmul_eq_mul] at bound
  by_contra! bad
  have outside : F.faceᶜ.card≤31-count m := by rw [Finset.card_compl,Fintype.card_coe,fc]; omega
  have outsideR : (F.faceᶜ.card:ℝ)≤31-(count m:ℝ) := by
    have h : (F.faceᶜ.card : ℝ) ≤ ((31 - count m : Nat) : ℝ) := by exact_mod_cast outside
    simpa only [Nat.cast_sub (by omega : count m ≤ 31),Nat.cast_ofNat] using h
  have cap := mul_le_mul_of_nonneg_right outsideR (by dsimp [A]; positivity : 0≤A)
  linarith only [contradiction,all,partition,face,bound,cap]

def Small (h16 : C.count=16) : Prop := ∀ (a : Fin 16) (m : Fin 6) (F : Filling h16 a m), F.face.card≤count m+4

theorem original_small (hn : NormalizedCover d upperRadius) (h16 : C.count=16) : Small h16 :=
  fun _ _ F => F.small hn

end
end DiskCovering.N28.Lower.Minimality.ThreeChain
