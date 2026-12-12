module

public import DiskCovering.N28.Lower.Classification.BoundaryRotation
public import DiskCovering.N28.Lower.B15.CapPrices
public import DiskCovering.N28.Lower.Minimality.ChainBoundary

@[expose] public section

namespace DiskCovering.N28.Lower.B15.CapContour
open DiskCovering.N28.Lower.Classification (boundary_next_eq_finRotate)
open Root (upperRadius upperRadiusQ)
open Geometry.Basic (cross length sqDist_eq vsmul)
open Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open Minimality.OwnerEdgeTax Minimality.TwoSideCapacity Minimality.FiveStar Classification.OwnerJensen
open Geometry.Wheel.PolarChordDistance Geometry.Radial.BoundaryCenterWinding Geometry.Radial.BoundaryFaceOrientation
open Minimality.ThreeChain (count capAngle)
open scoped BigOperators Classical
noncomputable section
variable {d : Fin 28→Point} {C : BoundaryCycle d} {h15 : C.count=15}

def ow (h15 : C.count=15) (a : Fin 15) : Fin 15 ↪ Fin 28 :=
  (DiskCovering.N28.Lower.B15.FanRuns.shift h15 a).map.toEmbedding.trans ⟨C.owner,C.owner_injective⟩
def pa (h15 : C.count=15) (a j : Fin 15) := point (d (ow h15 a j))
def endIndex (m : Fin 6) : Fin 15 := ⟨Minimality.ThreeChain.count m, (Nat.succ_le_of_lt m.isLt).trans_lt (by decide)⟩
def sector (m : Fin 6) := Finset.univ.filter (fun j : Fin 15 => j.val<count m)
def anglePrefix (h15 : C.count=15) (a : Fin 15) (n : Nat) := Minimality.OwnerChords15.pref
  (fun j => delta C ((DiskCovering.N28.Lower.B15.FanRuns.shift h15 a).map j)) n
theorem next_shift (h15 : C.count=15) (a j : Fin 15) :
    C.next ((DiskCovering.N28.Lower.B15.FanRuns.shift h15 a).map j)=(DiskCovering.N28.Lower.B15.FanRuns.shift h15 a).map (j+1) := by
  rw [(boundary_next_eq_finRotate C)]
  simpa only [finRotate_apply] using ((DiskCovering.N28.Lower.B15.FanRuns.shift h15 a).step j).symm

private theorem arc_count (m : Fin 6) : (sector m).card=count m := by fin_cases m <;> decide
theorem phase_data (hn : NormalizedCover d upperRadius) (a : Fin 15) :
    ∃ t : ℝ, ∃ R : Fin 15 → ℝ, (∀ j,R j=upperRadius⁻¹*length (d (ow h15 a j))) ∧
      (∀ j,343/100≤R j) ∧ ∀ j,
      pa (C:=C) h15 a j=polarPoint (R j) (t+anglePrefix (C:=C) (h15:=h15) a j.val) := by
  let e := (DiskCovering.N28.Lower.B15.FanRuns.shift h15 a).map
  let p (j : Fin 15) := d (ow h15 a j)
  let R (j : Fin 15) := upperRadius⁻¹*length (p j)
  have hh : upperRadius<1/2 := by norm_num [upperRadius,upperRadiusQ]
  have hu : 0<upperRadius := by norm_num [upperRadius,upperRadiusQ]
  have len (j : Fin 15) : 0<length (p j) := (owner_bounds C hn hu hh (e j)).1
  have val (j : Fin 15) : Geometry.Basic.SignedAngle.value (p j) (p (j+1))=delta C (e j) := by
    change Geometry.Basic.SignedAngle.value _ (d (C.owner ((DiskCovering.N28.Lower.B15.FanRuns.shift h15 a).map (j+1))))=_
    rw [←next_shift]
    dsimp [delta,edgeTurn,Geometry.Basic.SignedAngle.turn,p,e,ow]
    field_simp [Real.pi_ne_zero]
  obtain ⟨t,_,ht⟩ := Geometry.FiniteComplex.FiniteSectorPacking.exists_phase (len 0)
  refine ⟨t,R,fun _ => rfl,?_,?_⟩
  · intro j
    have he := mul_le_mul_of_nonneg_left
      (Geometry.Rod.TwoLayerBoundaryCount.boundary_center_far hn.covering (C.owner_boundary (e j))) (inv_pos.mpr hu).le
    exact (by norm_num [upperRadius,upperRadiusQ] : (343/100:ℝ)≤upperRadius⁻¹*(1-upperRadius)).trans he
  · have raw (j : Fin 15) : p j=polarPoint (length (p j)) (t+anglePrefix (C:=C) (h15:=h15) a j.val) := by
      induction j using Fin.induction with
      | zero => simpa [anglePrefix,Minimality.OwnerChords15.pref] using ht
      | succ j ih =>
        have hnext : j.castSucc+1=j.succ := by
          apply Fin.ext
          change (j.val+1)%15=j.val+1
          exact Nat.mod_eq_of_lt (by omega)
        have H := Geometry.Basic.SignedAngle.second_endpoint_phase (q:=p j.succ) (len j.castSucc) ih
        rw [←hnext,val,hnext] at H
        convert H using 2
        change t+Minimality.OwnerChords15.pref (fun i => delta C (e i)) (j.castSucc.val+1) = _
        rw [Minimality.OwnerChords15.step]
        dsimp only [anglePrefix,e]
        ring
    intro j
    change vsmul upperRadius⁻¹ (p j)=polarPoint _ _
    conv_lhs => rw [raw j]
    dsimp [vsmul,polarPoint,R]
    apply Prod.ext <;> ring

private theorem chain_product (hn : NormalizedCover d upperRadius) (a : Fin 15) (m : Fin 6) :
    (Minimality.ThreeFan.M:ℝ)^2+129/10*(max 0 (anglePrefix (C:=C) (h15:=h15) a (count m)-(m.val:ℝ)*(capAngle:ℝ)))^2≤
      Minimality.ThreeFan.R (C:=C) ((DiskCovering.N28.Lower.B15.FanRuns.shift h15 a).map 0)*Minimality.ThreeFan.R (C:=C) ((DiskCovering.N28.Lower.B15.FanRuns.shift h15 a).map (endIndex m)) := by
  let e := (DiskCovering.N28.Lower.B15.FanRuns.shift h15 a).map
  let angle := fun j : Fin 15 => delta C (e j)
  let β := fun j : Fin 15 => Minimality.ThreeFan.beta (e j)
  have bound (j : Fin 15) : angle j≤β j+β (j+1) := by
    simpa only [angle,β,e,next_shift] using Minimality.ThreeChain.turn_le hn (e j)
  have pre (v : Fin 6) : Minimality.OwnerChords15.pref angle (count v) ≤ β 0+β (endIndex v)+(v.val:ℝ)*(capAngle:ℝ) := by
    induction v using Fin.induction with
    | zero =>
      have h := Minimality.OwnerChords15.step angle (0:Fin 15)
      simpa [count,endIndex,Minimality.OwnerChords15.pref] using
        (show Minimality.OwnerChords15.pref angle 1≤β 0+β (0+1) by
          change Minimality.OwnerChords15.pref angle ((0:Fin 15).val+1)≤_
          rw [h]
          simpa [Minimality.OwnerChords15.pref] using bound 0)
    | succ i ih =>
      have eq : endIndex i.succ=endIndex i.castSucc+1 := by fin_cases i <;> decide
      have k := Minimality.OwnerChords15.step angle (endIndex i.castSucc)
      have upper := (Minimality.ThreeFan.from_owner hn (e (endIndex i.castSucc))).2.1
      change β (endIndex i.castSucc)≤911/4000 at upper
      change Minimality.OwnerChords15.pref angle ((endIndex i.castSucc).val+1)≤_
      rw [k,eq]
      have vb : (i.succ.val:ℝ)=(i.castSucc.val:ℝ)+1 := by simp
      rw [vb]
      change Minimality.OwnerChords15.pref angle (endIndex i.castSucc).val≤
        β 0+β (endIndex i.castSucc)+(i.castSucc.val:ℝ)*(capAngle:ℝ) at ih
      norm_num [capAngle] at ih ⊢
      linarith only [ih,bound (endIndex i.castSucc),upper]
  let j := endIndex m
  let x := anglePrefix (C:=C) (h15:=h15) a (count m)
  have u := Minimality.ThreeFan.from_owner hn (e 0)
  have v := Minimality.ThreeFan.from_owner hn (e j)
  have h : max 0 (x-(m.val:ℝ)*(capAngle:ℝ)) ≤ β 0+β j :=
    max_le (add_nonneg u.1 v.1) (by have hp := pre m; change x≤β 0+β j+_ at hp; linarith only [hp])
  have mul := mul_le_mul u.2.2 v.2.2 (by dsimp [Minimality.ThreeFan.M]; positivity)
    (by norm_num [Minimality.ThreeFan.M] at u; nlinarith only [u.2.2,sq_nonneg (β 0)])
  have sq := pow_le_pow_left₀ (le_max_left ..) h 2
  change (Minimality.ThreeFan.M:ℝ)^2+129/10*(max 0 (x-(m.val:ℝ)*(capAngle:ℝ)))^2≤
    Minimality.ThreeFan.R (C:=C) (e 0)*Minimality.ThreeFan.R (C:=C) (e j)
  change ((Minimality.ThreeFan.M:ℝ)+151/20*(β 0)^2)*((Minimality.ThreeFan.M:ℝ)+151/20*(β j)^2)≤_ at mul
  norm_num [Minimality.ThreeFan.M] at mul ⊢
  nlinarith only [mul,sq,sq_nonneg (β 0-β j),sq_nonneg (β 0*β j),sq_nonneg (β 0),sq_nonneg (β j)]

def width (r : DiskCovering.N28.Lower.B15.CapPrices.Row) : Fin 6 := ⟨DiskCovering.N28.Lower.B15.CapPrices.m r-1,by fin_cases r <;> decide⟩
theorem width_count (r : DiskCovering.N28.Lower.B15.CapPrices.Row) : count (width r)=DiskCovering.N28.Lower.B15.CapPrices.m r := by fin_cases r <;> decide
theorem width_val (r : DiskCovering.N28.Lower.B15.CapPrices.Row) : ((width r).val:ℝ)=(DiskCovering.N28.Lower.B15.CapPrices.m r:ℝ)-1 := by
  fin_cases r <;> norm_num [width,DiskCovering.N28.Lower.B15.CapPrices.m]

/-- A signed cut in scaled original coordinates. Its faces are an actual
subset of the 39 Voronoi triangles. -/
structure Cut (h15 : C.count=15) (a : Fin 15) (r : DiskCovering.N28.Lower.B15.CapPrices.Row) where
  faces : Finset (VoronoiFace d)
  cutArea : ℝ
  diameter : sqDist (pa (C:=C) h15 a 0) (pa (C:=C) h15 a (endIndex (width r)))≤4*(DiskCovering.N28.Lower.B15.CapPrices.k r:ℝ)^2
  estimates (j : Fin 20) : cutArea≤(DiskCovering.N28.Lower.B15.CapPrices.ordinate r j:ℝ)-
    (DiskCovering.N28.Lower.B15.CapPrices.slope r j:ℝ)*sqDist (pa (C:=C) h15 a 0) (pa (C:=C) h15 a (endIndex (width r)))
  area : (∑ f∈faces,value f)=(∑ j∈sector (width r),ownerCost C ((DiskCovering.N28.Lower.B15.FanRuns.shift h15 a).map j))-
    cross (pa (C:=C) h15 a 0) (pa (C:=C) h15 a (endIndex (width r)))/2+cutArea

theorem Cut.count_bound {a : Fin 15} {r : DiskCovering.N28.Lower.B15.CapPrices.Row} (F : CapContour.Cut (C:=C) h15 a r)
    (hn : NormalizedCover d upperRadius) : F.faces.card<39-DiskCovering.N28.Lower.B15.CapPrices.outsideCount r := by
  let m := width r
  let e := (DiskCovering.N28.Lower.B15.FanRuns.shift h15 a).map
  let p := pa (C:=C) h15 a
  let k := endIndex m
  let angle := fun j : Fin 15 => delta C (e j)
  let cost := fun j : Fin 15 => ownerCost C (e j)
  let x := ∑ j∈sector m,angle j
  let rest := ∑ j∈(sector m)ᶜ,cost j
  have ac := arc_count m
  have ac' : (sector m)ᶜ.card=15-count m := by rw [Finset.card_compl,Fintype.card_fin,ac]
  have nr : count m≤5 := by change count (width r)≤5; rw [width_count]; fin_cases r <;> decide
  have cast : ((15-count m:Nat):ℝ)=15-(count m:ℝ) := by rw [Nat.cast_sub (by omega : count m≤15)]; norm_num
  have hh : upperRadius<1/2 := by norm_num [upperRadius,upperRadiusQ]
  have x0 : 0≤x := Finset.sum_nonneg fun i _ =>
    mul_nonneg (by positivity) (Classification.OwnerPositive.turn_pos C hn hh _).le
  have hard (j : Fin 15) : angle j≤(capAngle:ℝ) := by
    have h := Minimality.ThreeChain.turn_le hn (e j)
    have l := (Minimality.ThreeFan.from_owner hn (e j)).2.1
    have r := (Minimality.ThreeFan.from_owner hn (C.next (e j))).2.1
    norm_num [angle,capAngle]; linarith only [h,l,r]
  have front := Finset.sum_le_sum (s:=sector m) (fun j _ => hard j)
  have back := Finset.sum_le_sum (s:=(sector m)ᶜ) (fun j _ => hard j)
  rw [Finset.sum_const,ac,nsmul_eq_mul] at front
  rw [Finset.sum_const,ac',nsmul_eq_mul,cast] at back
  change x≤_ at front
  have full : (∑ j,angle j)=2*Real.pi := by
    have hw := Geometry.Radial.BoundaryCenterWinding.boundary_centers_turn_one C hn hh
    rw [show (∑ j,angle j)=∑ j,delta C j from e.sum_comp (delta C)]
    simp only [delta,edgeTurn,←Finset.mul_sum,hw,mul_one]
  have arcs := (Finset.sum_add_sum_compl (sector m) angle).trans full
  change x+_=2*Real.pi at arcs
  obtain ⟨phase,R,lens,lo,P⟩ := phase_data (h15:=h15) hn a
  have base : p 0=polarPoint (R 0) phase := by simpa [p,anglePrefix,Minimality.OwnerChords15.pref] using P 0
  have px : anglePrefix (C:=C) (h15:=h15) a (count m)=x := by simp only [x,angle,e,anglePrefix,Minimality.OwnerChords15.pref,sector,Finset.sum_filter]
  have endp : p k=polarPoint (R k) (phase+x) := by simpa only [p,k,endIndex,px] using P k
  have short : x≤57/25 := by
    have bound : (count m:ℝ)≤5 := by exact_mod_cast nr
    norm_num [capAngle] at front
    linarith only [front,bound]
  have area : cross (p 0) (p k)=R 0*R k*Real.sin x := by rw [base,endp,Geometry.FiniteComplex.FiniteSectorPacking.cross_polar,add_sub_cancel_left]
  have chord : sqDist (p 0) (p k)=(R 0-R k)^2+4*R 0*R k*Real.sin (x/2)^2 := by
    rw [base,endp,sqDist_eq,sqNorm_polarPoint,sqNorm_polarPoint,dot_polarPoint,add_sub_cancel_left]
    have cc := Real.cos_two_mul (x/2)
    rw [show 2*(x/2)=x by ring] at cc
    rw [show Real.cos x=1-2*Real.sin (x/2)^2 by nlinarith only [cc,Real.sin_sq_add_cos_sq (x/2)]]
    ring
  have radius := chain_product (h15:=h15) hn a m
  rw [px] at radius
  have outer (i : Fin 6) : (DiskCovering.N28.Lower.B15.CapPrices.t i:ℝ)*(2*Real.pi-x)-(15-(count m:ℝ))*(DiskCovering.N28.Lower.B15.CapPrices.c i:ℝ)≤rest := by
    have priced (j : Fin 15) : (DiskCovering.N28.Lower.B15.CapPrices.t i:ℝ)*angle j≤(DiskCovering.N28.Lower.B15.CapPrices.c i:ℝ)+cost j := by
      fin_cases i
      · simpa [DiskCovering.N28.Lower.B15.CapPrices.t,DiskCovering.N28.Lower.B15.CapPrices.c,DiskCovering.N28.Lower.B15.CapPrices.rates,Minimality.FiveStar.Secant.row,angle,cost,ownerCost,point] using Minimality.FiveStar.price_row 0 C hn (e j)
      · simpa [DiskCovering.N28.Lower.B15.CapPrices.t,DiskCovering.N28.Lower.B15.CapPrices.c,DiskCovering.N28.Lower.B15.CapPrices.rates,Minimality.FiveStar.Secant.row,angle,cost,ownerCost,point] using Minimality.FiveStar.price_row 2 C hn (e j)
      · simpa [DiskCovering.N28.Lower.B15.CapPrices.t,DiskCovering.N28.Lower.B15.CapPrices.c,DiskCovering.N28.Lower.B15.CapPrices.rates,Minimality.ThreeFanSecant16.priceData,angle,cost,ownerCost,point] using Minimality.ThreeFanSecant16.price 0 C hn (e j)
      · simpa [DiskCovering.N28.Lower.B15.CapPrices.t,DiskCovering.N28.Lower.B15.CapPrices.c,DiskCovering.N28.Lower.B15.CapPrices.rates,Minimality.ThreeFanSecant16.priceData,angle,cost,ownerCost,point] using Minimality.ThreeFanSecant16.price 2 C hn (e j)
      · simpa [DiskCovering.N28.Lower.B15.CapPrices.t,DiskCovering.N28.Lower.B15.CapPrices.c,DiskCovering.N28.Lower.B15.CapPrices.rates,Minimality.ThreeFanSecant16.priceData,angle,cost,ownerCost,point] using Minimality.ThreeFanSecant16.price 3 C hn (e j)
      · simpa [DiskCovering.N28.Lower.B15.CapPrices.t,DiskCovering.N28.Lower.B15.CapPrices.c,DiskCovering.N28.Lower.B15.CapPrices.rates,angle,cost,ownerCost,point] using DiskCovering.N28.Lower.B15.CapSecant.price C hn (e j)
    have z := Finset.sum_le_sum (s:=(sector m)ᶜ) (fun j _ => priced j)
    rw [←Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,ac',nsmul_eq_mul,cast] at z
    have outsideAngle : (∑ j∈(sector m)ᶜ,angle j)=2*Real.pi-x := by linarith only [arcs]
    rw [outsideAngle] at z
    change _≤_+rest at z
    linarith only [z]
  let D : DiskCovering.N28.Lower.B15.CapPrices.Actual r := {
    gap := x
    prod := R 0*R k
    chord := sqDist (p 0) (p k)
    quad := F.cutArea
    rest := rest
    nonneg := x0
    short := short
    first := by simpa only [m,width_count] using front
    last := by rw [←width_count r]; change 2*Real.pi-x≤(15-(count m:ℝ))*(capAngle:ℝ); linarith only [arcs,back]
    diameter := F.diameter
    length := by
      rw [lens 0,lens k]
      have h := radius
      change _ ≤ upperRadius⁻¹ * length (d (ow h15 a 0)) *
        (upperRadius⁻¹ * length (d (ow h15 a k))) at h
      simpa only [m,width_val] using h
    chordLower := by rw [chord]; nlinarith only [sq_nonneg (R 0-R k)]
    quadUpper := F.estimates
    outside := fun i => by simpa only [m,width_count] using outer i }
  have contradiction := DiskCovering.N28.Lower.B15.CapPrices.excluded D
  change (DiskCovering.N28.Lower.B15.CapPrices.outsideCount r:ℝ)*A<rest+(R 0*R k)*Real.sin x/2-F.cutArea at contradiction
  rw [←area] at contradiction
  have all := (Finset.sum_add_sum_compl (sector m) cost).trans ((e.sum_comp (ownerCost C)).trans (total C hn))
  have partition := Finset.sum_add_sum_compl F.faces (value (d:=d))
  have face := F.area
  change (∑ f∈F.faces,value f)=(∑ j∈sector m,cost j)-cross (p 0) (p k)/2+F.cutArea at face
  change (∑ j∈sector m,cost j)+rest=_ at all
  have bound := Finset.sum_le_sum (s:=F.facesᶜ) (fun f _ => face_max hn f)
  have fc : (voronoiFaces d).card=39 := by have := face_count C hn hh; omega
  rw [Finset.sum_const,nsmul_eq_mul] at bound
  by_contra! bad
  have outerCount : F.facesᶜ.card≤DiskCovering.N28.Lower.B15.CapPrices.outsideCount r := by rw [Finset.card_compl,Fintype.card_coe,fc]; omega
  have outsideR : (F.facesᶜ.card:ℝ)≤(DiskCovering.N28.Lower.B15.CapPrices.outsideCount r:ℝ) := by exact_mod_cast outerCount
  have cap := mul_le_mul_of_nonneg_right outsideR (by dsimp [A]; positivity : 0≤A)
  linarith only [contradiction,all,partition,face,bound,cap]

end
end DiskCovering.N28.Lower.B15.CapContour
