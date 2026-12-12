module

public import DiskCovering.N28.Lower.B17.OneEar.Octagon.Support
public import DiskCovering.N28.Lower.B17.OneEar.Budget

@[expose] public section

namespace DiskCovering.N28.Lower.B17.OneEar.Octagon
open Root (upperRadius upperRadiusQ)
open Geometry.Basic (cross)
open Geometry.UnitDiskVoronoi DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization Geometry.CentralPatch.CentralRootBlock
open Classification.ActualCentral B16.Classification.ActualCentral Classification.OwnerJensen
open B16.OwnerCaps.Radial (rad)
open DiskCovering.N28.Lower.B17.FanSpan (rotate rotate_next)
open Geometry.Rod.TwoLayerBoundaryCount Geometry.CentralPatch.CentralBarrier Minimality.TwoSideCapacity Minimality.FiveStar Minimality.OwnerEdgeTax

open DiskCovering.N28.Lower.B17.OneEar (partition out site start ear_area seam seam_vertices ids face phase2 rotate_zero)
open Geometry.Radial.BoundaryCenterWinding
open scoped Classical BigOperators
noncomputable section
variable {d : Fin 28→Point} {σ : ℝ} {C : BoundaryCycle d} {A : Frame d σ C}
  {Q : originalBlock A.root=interiorSites d} {E : OwnerFace d} (T : Classification.OuterEar.Reading A Q E)

theorem credit_sum (w : Fin 17→ℝ) : out (fun i=>w i+w (i+1))+w 0+w 2=2*∑ i∈kept,w i :=by
  have sum : (∑ i,w (i+1))=∑ i,w i:=Equiv.sum_comp (Equiv.addRight (1:Fin 17)) w
  have split:=partition (fun i=>w i+w (i+1))
  rw [Finset.sum_add_distrib,sum] at split
  have win:=(Finset.sum_erase_add Finset.univ w (Finset.mem_univ (1:Fin 17)))
  change (∑ i∈kept,w i)+w 1=∑ i,w i at win
  change _=(w 0+w 1)+(w 1+w 2)+_ at split
  linarith only [split,win]

open B18.K8.EightShell.Price in
private theorem symmetry (i j : B18.K8.EightShell.Price.Cell) : step i j=step j i :=by
    have symm : edgeAt 24 i j=edgeAt 24 j i:=by
      have ea : s i j=s j i:=add_comm _ _
      have eb : dist i j=dist j i:=max_comm _ _
      have ec : g i j=g j i:=by unfold g; rw [ea,eb]; ring
      have ed : tag i j=tag j i:=by
        apply Fin.ext
        simp only [tag, ec]
      unfold edgeAt; rw [ea,eb,ec,ed,mul_comm (B18.K8.EightShell.Price.r i) (B18.K8.EightShell.Price.r j)]
    change edgeAt 24 i j+credit i+credit j=edgeAt 24 j i+credit j+credit i
    rw [symm]; ring

include T in
theorem excludes (h17 : C.count=17) (one : Fintype.card (OwnerFace d)=1) (h8 : A.rim.size=8)
    (hs : σ<upperRadius) (hn : NormalizedCover d upperRadius) : False :=by
  let e:=rotate h17 T.start
  let R:=fun j=>rad C (e j)
  let δ:=fun j=>delta C (e j)
  let b:=fun j=>ownerCost C (e j)
  let f:=face T h17 hn
  let a:=Minimality.OwnerEdgeTax.A
  let price (j : Fin 17):=b j+a-value (f j)
  have hu : 0<upperRadius:=by norm_num [upperRadius,upperRadiusQ]
  choose v lo hi angle using fun j:Fin 17=>B18.K8.EightShell.Price.cells (C:=C) hn (e j)
  have radial (i) : (B18.K8.EightShell.Price.r (v i):ℝ)≤R i ∧ R i≤(B18.K8.EightShell.Price.R (v i):ℝ) :=
    ⟨(le_div_iff₀ hu).mpr (lo i),(div_le_iff₀ hu).mpr (hi i)⟩
  have width (i : Fin 17) : δ i≤(B18.K8.EightShell.Price.s (v i) (v (i+1)):ℝ) :=by
    have base:=B16.OwnerCaps.Radial.footprint_edge hn (e i)
    rw [rotate_next h17 T.start i] at base
    unfold B18.K8.EightShell.Price.s; push_cast; linarith only [base,angle i,angle (i+1)]
  let w (j : Fin 17):ℝ:=credit (v j)
  have paid:=DiskCovering.N28.Lower.B17.OneEar.walk_pair step (V 7) (V 8) symmetry (path (n:=7) (by decide)) (path (n:=8) le_rfl) v
    (fun i=>price i-24*δ i+(w i+w (i+1))) (by
    intro i i0 i1
    have s:=DiskCovering.N28.Lower.B17.FourCut.row_edge hn (e i)
    have reg:=B18.K8.EightShell.Price.regular_at 24 hn (e i) _ s (v i) (v (i+1)) (radial i)
      (by rw [rotate_next];exact radial _) (width i)
    change (step (v i) (v (i+1)):ℝ)≤b i+a-value (f i)-24*δ i+(w i+w (i+1))
    simp only [step,Rat.cast_add]
    have eq:f i=DiskCovering.N28.Lower.B17.FourCut.row hn (e i):=by simp [f,face,i0,i1,e]
    rw [eq]; dsimp only [w,b,δ,a,e] at *; push_cast at reg; linarith only [reg])
  have full : (∑ i,price i)≤37*a:=by
    have ledger:=DiskCovering.N28.Lower.B17.OneEar.ledger T h17 one hn
    have rest:=Finset.sum_nonneg (s:=DiskCovering.N28.Lower.B17.OneEar.unpaid T h17 hn) (fun j _=>sub_nonneg.mpr (face_max hn j))
    change _≤37*Minimality.OwnerEdgeTax.A
    simp only [price,Finset.sum_sub_distrib,Finset.sum_add_distrib] at ledger ⊢
    simp only [Finset.sum_sub_distrib] at rest
    dsimp only [b,a,f,e] at *
    linarith only [ledger,rest]
  have turns : ∑ i,δ i=2*Real.pi :=by
    rw [e.sum_comp (delta C)]
    simp only [delta, ←Finset.mul_sum]
    have wind : (∑ i, Classification.OwnerJensen.edgeTurn C i) = 1 :=
      boundary_centers_turn_one C hn (by norm_num [upperRadius,upperRadiusQ])
    rw [wind, mul_one]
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
  change cross (point (d (site T h17 0))) (point (d (site T h17 2)))=R 0*R 2*Real.sin θ at cr
  change sqDist (point (d (site T h17 0))) (point (d (site T h17 2)))=(R 0-R 2)^2+4*R 0*R 2*(Real.sin (θ/2))^2 at sq
  have θ0 : 0≤θ:=by
    have h (i : Fin 17): 0≤δ i:=mul_nonneg (by positivity) (Classification.OwnerPositive.turn_pos C hn (by norm_num [upperRadius,upperRadiusQ]) (e i)).le
    exact add_nonneg (h 0) (h 1)
  have θ1 : θ≤5/4 :=by
    have b1 (i : Fin 17) : (B18.K8.EightShell.Price.S (v i):ℝ) < 1/4 := by
      have h := (B18.K8.EightShell.Price.radial (v i)).2.2.2.2.2
      simpa only [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using (Rat.cast_lt (K := ℝ)).2 h
    have w0:=width 0; have w1:=width 1
    unfold B18.K8.EightShell.Price.s at w0 w1; push_cast at w0 w1
    dsimp only [θ]; linarith only [w0,w1,b1 0,b1 1,b1 2]
  have sets:=seam_vertices T h17
  obtain ⟨leg,len,area⟩:=DiskCovering.N28.Lower.B17.FourCut.from_members hn (seam T) (u:=site T h17 0) (v:=site T h17 2)
    (by rw [sets];simp) (by rw [sets];simp) ((ids T h17).ne (by decide))
  have pos (i : Fin 17) : 0≤(B18.K8.EightShell.Price.r (v i):ℝ) :=by
    have hi: (3:ℝ)<(B18.K8.EightShell.Price.r (v i):ℝ) :=by exact_mod_cast (B18.K8.EightShell.Price.radial _).2.2.1
    linarith only [hi]
  have mass:=mul_le_mul (radial 0).1 (radial 2).1 (pos 2) ((pos 0).trans (radial 0).1)
  have hard:=scalar (v 0) (v 2) leg θ0 θ1 mass (by rw [len,sq]; nlinarith only [sq_nonneg (R 0-R 2)])
  rw [area] at hard
  have shell:=shell_paid T h17 h8 hs hn v lo
  rw [partition,ar,cr] at full
  rw [partition] at turns
  have cash : out (fun i=>price i-24*δ i+(w i+w (i+1)))=
      out price-24*out δ+out (fun i=>w i+w (i+1)) :=by
    simp only [out,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum]; ring
  rw [cash] at paid
  change θ+out δ=2*Real.pi at turns
  have pair:=credit_sum w
  change 2*(∑ j∈kept,w j)+16*(mu:ℝ)+(231/10)*(2*Real.pi)≤(66/5)*a at shell
  change (246/5)*a<(V 7 (v 0):ℝ)+(V 8 (v 2):ℝ)+w 0+w 2+
      R 0*R 2*Real.sin θ/2+(a-value (seam T))+16*(mu:ℝ)+(471/10)*(2*Real.pi)-24*θ at hard
  linarith only [paid,full,hard,shell,pair,turns]

end
end DiskCovering.N28.Lower.B17.OneEar.Octagon
