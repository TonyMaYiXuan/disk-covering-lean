module

public import DiskCovering.N28.Lower.B17.OneEar.MomentGrid

@[expose] public section

namespace DiskCovering.N28.Lower.B17.OneEar.Moment
open Root (upperRadius upperRadiusQ)
open Geometry.Basic (cross)
open Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization Geometry.CentralPatch.CentralRootBlock
open Classification.ActualCentral B16.Classification.ActualCentral Classification.OwnerJensen
open B16.OwnerCaps.Radial (rad)
open DiskCovering.N28.Lower.B17.FanSpan (rotate rotate_next)
open Geometry.Rod.TwoLayerBoundaryCount Geometry.CentralPatch.CentralBarrier Minimality.TwoSideCapacity Minimality.FiveStar Minimality.OwnerEdgeTax
open DiskCovering.N28.Lower.B17.FourCut (row row_edge)
open Geometry.Radial.BoundaryCenterWinding
open scoped Classical BigOperators
noncomputable section

def bonus (x : ℝ):ℝ:=(mu:ℝ)/2*max 0 (min (limit:ℝ) (x^2-(base:ℝ)^2))

theorem local_bonus (i : Cell) {u : ℝ} (h : (r i:ℝ)≤u) : (H i:ℝ)≤bonus u :=by
  have pos:(0:ℝ)<r i:=by exact_mod_cast (valid_radius i).1
  have square:=pow_le_pow_left₀ pos.le h 2
  have piece:=max_le_max_left (0:ℝ) (min_le_min_left (limit:ℝ) (sub_le_sub_right square ((base:ℝ)^2)))
  have cert : H i≤mu/2*max 0 (min limit ((r i)^2-base^2)):=by
    unfold H B18.K8.EightShell.Price.rounded
    exact (div_le_iff₀ (by norm_num)).mpr (Int.floor_le _)
  unfold bonus
  exact (by exact_mod_cast cert : (H i:ℝ)≤(mu:ℝ)/2*max 0 (min (limit:ℝ) ((r i:ℝ)^2-(base:ℝ)^2))).trans
    (mul_le_mul_of_nonneg_left piece (by norm_num [mu]))
theorem scalar (i j : Cell) (leg : DiskCovering.N28.Lower.B17.FourCut.Leg) {u v x : ℝ}
    (ru : (r i:ℝ)≤u ∧ u≤(R i:ℝ)) (rv : (r j:ℝ)≤v ∧ v≤(R j:ℝ))
    (x0 : 0≤x) (x1 : x≤5/4) (xc : x≤(S i:ℝ)+S j+456/1000)
    (chord : leg.squared=(u-v)^2+4*(u*v)*(Real.sin (x/2))^2) :
    36*Minimality.OwnerEdgeTax.A+880112/10^6 < ((V 7 i:ℝ)+H i)+((V 8 j:ℝ)+H j)+u*v*Real.sin x/2+
      (Minimality.OwnerEdgeTax.A-leg.area)+(rate:ℝ)*(2*Real.pi-x) :=by
  obtain ⟨b,l₀,r₀,bl,bu,bs,cl,cu,ce,θ⟩:=select i j
  have l : (lowL b:ℝ)≤u:= (by exact_mod_cast bl : (lowL b:ℝ)≤r i).trans ru.1
  have h : u≤(highL b:ℝ):=ru.2.trans (by exact_mod_cast bu)
  have k : (lowR b:ℝ)≤v:= (by exact_mod_cast cl : (lowR b:ℝ)≤r j).trans rv.1
  have g : v≤(highR b:ℝ):=rv.2.trans (by exact_mod_cast cu)
  have l0:(0:ℝ)≤lowL b:=by exact_mod_cast l₀
  have r0:(0:ℝ)≤lowR b:=by exact_mod_cast r₀
  obtain ⟨a,al,ah,zl',zh',tax,snm⟩:=box_envelope leg _ _ _ _ l0 r0 l h k g x0 x1 chord
  change (zl b a:ℝ)≤leg.squared at zl'
  change (fee b a:ℝ)≤Minimality.OwnerEdgeTax.A-leg.area at tax
  rcases accepted b a with outside|impossible|margin
  · have qt : (S i:ℝ)+S j+456/1000≤(cap b:ℝ) := by
      have h := (Rat.cast_le (K := ℝ)).2 θ
      simpa only [Rat.cast_add, Rat.cast_div, Rat.cast_ofNat] using h
    have dead : (cap b:ℝ)<(t a:ℝ):=by exact_mod_cast outside
    linarith only [dead,qt,xc,al]
  · have dead : (4:ℝ)<(zl b a:ℝ):=by exact_mod_cast impossible
    linarith only [leg.cap,zl',dead]
  have cash : 36*(B16.OwnerCaps.Radial.Grid.upperA:ℝ)+880112/10^6 < (seven b:ℝ)+eight b+
      (lowL b:ℝ)*lowR b*sn a/2+fee b a+(rate:ℝ)*(2*(3141592/10^6)-(next a:ℝ)) := by
    have h := (Rat.cast_lt (K := ℝ)).2 margin
    simpa only [Rat.cast_add, Rat.cast_sub, Rat.cast_mul, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat] using h
  have up : Minimality.OwnerEdgeTax.A≤(B16.OwnerCaps.Radial.Grid.upperA:ℝ):=B16.OwnerCaps.Radial.A_hi
  have l7 : (seven b:ℝ)≤(V 7 i:ℝ)+H i:=by exact_mod_cast bs
  have l8 : (eight b:ℝ)≤(V 8 j:ℝ)+H j:=by exact_mod_cast ce
  norm_num only [rate,Rat.cast_div,Rat.cast_ofNat] at cash ⊢
  linarith only [cash,tax,snm,l7,l8,up,Real.pi_gt_d6,ah]

def retained (f : Fin 17→ℝ):=∑ i∈Finset.univ.erase 1,f i

theorem endpoints (f : Fin 17→ℝ):
    out (fun i=>f i+f (i+1))+f 0+f 2=2*retained f :=by
  have all :=Finset.sum_erase_add Finset.univ f (show (1:Fin 17)∈Finset.univ from Finset.mem_univ _)
  change retained f+f 1=∑ i,f i at all
  have eq : out (fun i=>f i+f (i+1))+f 0+f 2+2*f 1=2*∑ i,f i:=by
    simp [out,forward,right,Fin.sum_univ_succ,Finset.sum_range_succ,Fin.ofNat]; ring
  linarith only [all,eq]

variable {d : Fin 28→Point} {σ : ℝ} {C : BoundaryCycle d}
variable {A : Frame d σ C} {Q : originalBlock A.root=interiorSites d} {E : OwnerFace d} (T : Classification.OuterEar.Reading A Q E)

theorem retained_budget (h17 : C.count=17) (one : Fintype.card (OwnerFace d)=1) (hn : NormalizedCover d upperRadius)
    : (∑ f∈unpaid T h17 hn,(Minimality.OwnerEdgeTax.A-value f))< -(880112/10^6)+2*retained (fun i=>bonus (rad C (rotate h17 T.start i))) :=by
  let e:=rotate h17 T.start
  let rho:=fun j=>rad C (e j)
  let δ:=fun j=>delta C (e j)
  let b:=fun j=>ownerCost C (e j)
  let f:=face T h17 hn
  let a:=Minimality.OwnerEdgeTax.A
  let price (j : Fin 17):=b j+a-value (f j)
  have hu : 0<upperRadius:=by norm_num [upperRadius,upperRadiusQ]
  choose v lo hi angle using fun j:Fin 17=>cells (C:=C) hn (e j)
  have radial (i : Fin 17) : (r (v i):ℝ)≤rho i ∧ rho i≤(R (v i):ℝ):=⟨lo i,hi i⟩
  have w (i : Fin 17) : δ i≤(width (v i) (v (i+1)):ℝ) :=by
    have base:=B16.OwnerCaps.Radial.footprint_edge hn (e i)
    rw [rotate_next h17 T.start i] at base
    unfold width; push_cast; linarith only [base,angle i,angle (i+1)]
  let credit:=fun i=>bonus (rho i)
  have paid:=walk_pair edge (V 7) (V 8) symmetric (path (by decide)) (path (by decide))
    v (fun i=>price i-(rate:ℝ)*δ i+(credit i+credit (i+1))) (by
      intro i i0 i1
      have reg:=regular_price rate hn (e i) _ (DiskCovering.N28.Lower.B17.FourCut.row_edge hn (e i)) (v i) (v (i+1))
        (radial i) (by rw [rotate_next h17 T.start i]; exact radial (i+1)) (w i)
      have l: (H (v i):ℝ)≤credit i:=local_bonus _ (lo i)
      have r: (H (v (i+1)):ℝ)≤credit (i+1):=local_bonus _ (lo (i+1))
      change _≤b i+a-value (f i)-(rate:ℝ)*δ i+_
      dsimp only [f]
      rw [face,ite_eq_right i0,ite_eq_right i1]
      unfold edge; push_cast
      linarith only [reg,l,r])
  have total:=ledger T h17 one hn
  have full : (∑ i,price i)+(∑ f∈unpaid T h17 hn,(a-value f))=37*a :=by
    simpa only [price,Finset.sum_add_distrib,Finset.sum_sub_distrib,sub_eq_add_neg,add_assoc,b,e,f,a] using total
  have turns : ∑ i,δ i=2*Real.pi :=by
    rw [e.sum_comp (delta C)]
    simp only [delta, ←Finset.mul_sum]
    have winding : (∑ i, edgeTurn C i) = 1 :=
      boundary_centers_turn_one C hn (by norm_num [upperRadius, upperRadiusQ])
    rw [winding, mul_one]
  have cut:=ear_area T h17 hn
  have a0:=start T h17
  have ar : price 0+price 1=2*a+cross (point (d (site T h17 0))) (point (d (site T h17 2)))/2-value (seam T) :=by
    have eo : e 0=T.start:=rotate_zero h17 T.start
    have eo1 : e 1=C.next T.start :=(rotate_next h17 T.start 0).symm.trans (congrArg C.next eo)
    change b 0+a-value E.val+(b 1+a-value (seam T))=_
    dsimp only [b]; rw [eo,eo1]; linarith only [cut]
  let θ:=δ 0+δ 1
  obtain ⟨t,pt0,pt2⟩:=phase2 hn h17 T.start
  obtain ⟨cr,sq⟩:=B16.OwnerCaps.Radial.pair_polar pt0 pt2
  change cross (point (d (site T h17 0))) (point (d (site T h17 2)))=rho 0*rho 2*Real.sin θ at cr
  change sqDist (point (d (site T h17 0))) (point (d (site T h17 2)))=(rho 0-rho 2)^2+4*rho 0*rho 2*(Real.sin (θ/2))^2 at sq
  have θ0 : 0≤θ:=by
    have h (i : Fin 17): 0≤δ i:=mul_nonneg (by positivity) (Classification.OwnerPositive.turn_pos C hn (by norm_num [upperRadius,upperRadiusQ]) (e i)).le
    exact add_nonneg (h 0) (h 1)
  have lim (i : Fin 17) : (S (v i):ℝ)≤228/1000:=by
    obtain ⟨_,_,_,_,q,_⟩:=valid_radius (v i)
    have h := (Rat.cast_le (K := ℝ)).2 q
    simpa only [Rat.cast_div, Rat.cast_ofNat] using h
  have xc : θ≤(S (v 0):ℝ)+S (v 2)+456/1000:=by
    have w0:=w 0; have w1:=w 1
    unfold width at w0 w1; push_cast at w0 w1
    change δ 0≤(S (v 0):ℝ)+S (v 1) at w0
    change δ 1≤(S (v 1):ℝ)+S (v 2) at w1
    dsimp only [θ]; linarith only [w0,w1,lim 1]
  have θ1 : θ≤5/4 :=by linarith only [xc,lim 0,lim 2]
  have sets:=seam_vertices T h17
  obtain ⟨leg,len,area⟩:=DiskCovering.N28.Lower.B17.FourCut.from_members hn (seam T) (u:=site T h17 0) (v:=site T h17 2)
    (by rw [sets];simp) (by rw [sets];simp) ((ids T h17).ne (by decide))
  have hard:=scalar (v 0) (v 2) leg (radial 0) (radial 2) θ0 θ1 xc (by rw [len, sq]; ring)
  rw [area] at hard
  rw [partition,ar,cr] at full
  rw [partition] at turns
  have cash : out (fun i=>price i-(rate:ℝ)*δ i+(credit i+credit (i+1)))=
      out price-(rate:ℝ)*out δ+out (fun i=>credit i+credit (i+1)):=by
    simp only [out,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum]; ring
  rw [cash] at paid
  change θ+out δ=2*Real.pi at turns
  have l: (H (v 0):ℝ)≤credit 0:=local_bonus _ (lo 0)
  have r: (H (v 2):ℝ)≤credit 2:=local_bonus _ (lo 2)
  have sums:=endpoints credit
  change 36*a+880112/10^6<_ at hard
  change _ < -(880112/10^6)+2*retained credit
  nlinarith only [paid,full,hard,congrArg (fun x:ℝ=>(rate:ℝ)*x) turns,l,r,sums]

end
end DiskCovering.N28.Lower.B17.OneEar.Moment
