module

public import DiskCovering.N28.Lower.B18.OneEar.EightSupport

@[expose] public section

namespace DiskCovering.N28.Lower.B18.OneEar.Eight
open Root (upperRadius upperRadiusQ)
open Geometry.Basic (cross)
open Geometry.UnitDiskVoronoi DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization Geometry.CentralPatch.CentralRootBlock
open Classification.ActualCentral B16.Classification.ActualCentral Classification.OwnerJensen
open DiskCovering.N28.Lower.B18.FourFan (rotate rotate_zero rotated_next rad)
open Geometry.Rod.TwoLayerBoundaryCount Geometry.CentralPatch.CentralBarrier Minimality.TwoSideCapacity Minimality.FiveStar Minimality.OwnerEdgeTax
open DiskCovering.N28.Lower.B18.OneEar.Budget (partition out site start ear_area seam seam_vertices ids face phase2)
open Geometry.Radial.BoundaryCenterWinding
open scoped Classical BigOperators
noncomputable section
variable {d : Fin 28→Point} {σ : ℝ} {C : BoundaryCycle d} {A : Frame d σ C}
  {Q : originalBlock A.root=interiorSites d} {E : OwnerFace d} (T : Classification.OuterEar.Reading A Q E)

theorem credit_sum (w : Fin 18→ℝ) : out (fun i=>w i+w (i+1))+w 0+w 2=2*∑ i∈kept,w i :=by
  have sum : (∑ i,w (i+1))=∑ i,w i:=Equiv.sum_comp (Equiv.addRight (1:Fin 18)) w
  have split:=partition (fun i=>w i+w (i+1))
  rw [Finset.sum_add_distrib,sum] at split
  have win:=(Finset.sum_erase_add Finset.univ w (Finset.mem_univ (1:Fin 18)))
  change (∑ i∈kept,w i)+w 1=∑ i,w i at win
  change _=(w 0+w 1)+(w 1+w 2)+_ at split
  linarith only [split,win]

open K8.EightShell.Price in
private theorem symmetry (i j : K8.EightShell.Price.Cell) : step i j=step j i :=by
    have symm : K8.EightShell.Price.E i j=K8.EightShell.Price.E j i:=by
      have ea : s i j=s j i:=add_comm _ _
      have eb : dist i j=dist j i:=max_comm _ _
      have ec : g i j=g j i:=by unfold g; rw [ea,eb]; ring
      have ed : tag i j=tag j i:=by
        apply Fin.ext
        change min 149 ((50 * g i j + 1 / 2).floor.toNat - 1) =
          min 149 ((50 * g j i + 1 / 2).floor.toNat - 1)
        rw [ec]
      unfold K8.EightShell.Price.E; rw [ea,eb,ec,ed,mul_comm (r i) (r j)]
    change K8.EightShell.Price.E i j+credit i+credit j=K8.EightShell.Price.E j i+credit j+credit i
    rw [symm]; ring

include T in
theorem excludes (h18 : C.count=18) (one : Fintype.card (OwnerFace d)=1) (h8 : A.rim.size=8)
    (hs : σ<upperRadius) (hn : NormalizedCover d upperRadius) : False :=by
  let e:=rotate h18 T.start
  let R:=fun j=>rad C (e j)
  let δ:=fun j=>delta C (e j)
  let b:=fun j=>ownerCost C (e j)
  let f:=face T h18 hn
  let a:=Minimality.OwnerEdgeTax.A
  let price (j : Fin 18):=b j+a-value (f j)
  have hu : 0<upperRadius:=by norm_num [upperRadius,upperRadiusQ]
  choose v lo hi angle using fun j:Fin 18=>K8.EightShell.Price.cells (C:=C) hn (e j)
  have radial (i) : (K8.EightShell.Price.r (v i):ℝ)≤R i ∧ R i≤(K8.EightShell.Price.R (v i):ℝ) :=
    ⟨(le_div_iff₀ hu).mpr (lo i),(div_le_iff₀ hu).mpr (hi i)⟩
  have width (i : Fin 18) : δ i≤(K8.EightShell.Price.s (v i) (v (i+1)):ℝ) :=by
    have base:=B16.OwnerCaps.Radial.footprint_edge hn (e i)
    rw [rotated_next h18 T.start i] at base
    unfold K8.EightShell.Price.s; push_cast; linarith only [base,angle i,angle (i+1)]
  let w (j : Fin 18):ℝ:=credit (v j)
  have paid:=DiskCovering.N28.Lower.B18.OneEar.Budget.pathPair (V 8) step symmetry (path (n:=8) le_rfl) v
    (fun i=>price i-12*δ i+(w i+w (i+1))) (by
    intro i i0 i1
    have s:=B17.FourCut.row_edge hn (e i)
    have reg:=K8.EightShell.Price.regular_at 12 hn (e i) _ s (v i) (v (i+1)) (radial i)
      (by rw [rotated_next];exact radial _) (width i)
    change (step (v i) (v (i+1)):ℝ)≤b i+a-value (f i)-12*δ i+(w i+w (i+1))
    simp only [step,Rat.cast_add]
    have eq:f i=B17.FourCut.row hn (e i):=by simp [f,face,i0,i1,e]
    rw [eq]; dsimp only [w,b,δ,a,e] at *; push_cast at reg; linarith only [reg])
  have full : (∑ i,price i)≤36*a:=DiskCovering.N28.Lower.B18.OneEar.Subfan.budget T h18 one hn
  have turns : ∑ i,δ i=2*Real.pi :=by
    rw [e.sum_comp (delta C)]
    simp only [delta, ← Finset.mul_sum]
    have winding : (∑ i, edgeTurn C i) = 1 :=
      boundary_centers_turn_one C hn (by norm_num [upperRadius, upperRadiusQ])
    rw [winding, mul_one]
  have cut:=ear_area T h18 hn
  have a0:=start T h18
  have ar : price 0+price 1=2*a+cross (point (d (site T h18 0))) (point (d (site T h18 2)))/2-value (seam T) :=by
    have eo : e 0=T.start:=rotate_zero h18 T.start
    have eo1 : e 1=C.next T.start :=(rotated_next h18 T.start 0).symm.trans (congrArg C.next eo)
    change b 0+a-value E.val+(b 1+a-value (seam T))=_
    dsimp only [b]; rw [eo,eo1]; linarith only [cut]
  let θ:=δ 0+δ 1
  obtain ⟨t,pt0,pt2⟩:=phase2 hn h18 T.start
  obtain ⟨cr,sq⟩:=B16.OwnerCaps.Radial.pair_polar pt0 pt2
  change cross (point (d (site T h18 0))) (point (d (site T h18 2)))=R 0*R 2*Real.sin θ at cr
  change sqDist (point (d (site T h18 0))) (point (d (site T h18 2)))=(R 0-R 2)^2+4*R 0*R 2*(Real.sin (θ/2))^2 at sq
  have θ0 : 0≤θ:=by
    have h (i : Fin 18): 0≤δ i:=mul_nonneg (by positivity) (Classification.OwnerPositive.turn_pos C hn (by norm_num [upperRadius,upperRadiusQ]) (e i)).le
    exact add_nonneg (h 0) (h 1)
  have θ1 : θ≤5/4 :=by
    have b1 (i : Fin 18):(K8.EightShell.Price.S (v i):ℝ)<1/4 :=by
      simpa only [Rat.cast_div, Rat.cast_ofNat, Rat.cast_one] using
        (Rat.cast_lt (K := ℝ)).2 (K8.EightShell.Price.radial (v i)).2.2.2.2.2
    have w0:=width 0; have w1:=width 1
    unfold K8.EightShell.Price.s at w0 w1; push_cast at w0 w1
    dsimp only [θ]; linarith only [w0,w1,b1 0,b1 1,b1 2]
  have sets:=seam_vertices T h18
  obtain ⟨leg,len,area⟩:=B17.FourCut.from_members hn (seam T) (u:=site T h18 0) (v:=site T h18 2)
    (by rw [sets];simp) (by rw [sets];simp) ((ids T h18).ne (by decide))
  have pos (i : Fin 18) : 0≤(K8.EightShell.Price.r (v i):ℝ) :=by
    have hi: (3:ℝ)<(K8.EightShell.Price.r (v i):ℝ) :=by exact_mod_cast (K8.EightShell.Price.radial _).2.2.1
    linarith only [hi]
  have mass:=mul_le_mul (radial 0).1 (radial 2).1 (pos 2) ((pos 0).trans (radial 0).1)
  have hard:=scalar (v 0) (v 2) leg θ0 θ1 mass (by rw [len,sq,mul_assoc 4]; linarith only [sq_nonneg (R 0-R 2)])
  rw [area] at hard
  have shell:=shell_paid T h18 h8 hs hn v lo
  rw [partition,ar,cr] at full
  rw [partition] at turns
  have cash : out (fun i=>price i-12*δ i+(w i+w (i+1)))=
      out price-12*out δ+out (fun i=>w i+w (i+1)) :=by
    simp only [out,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum]; ring
  rw [cash] at paid
  change θ+out δ=2*Real.pi at turns
  have pair:=credit_sum w
  change 2*(∑ j∈kept,w j)+16*(mu:ℝ)+(45/4)*(2*Real.pi)≤(25/2)*a at shell
  change (95/2)*a<(V 8 (v 0):ℝ)+(V 8 (v 2):ℝ)+w 0+w 2+
      R 0*R 2*Real.sin θ/2+(a-value (seam T))+16*(mu:ℝ)+(93/4)*(2*Real.pi)-12*θ at hard
  linarith only [paid,full,hard,shell,pair,turns]

end
end DiskCovering.N28.Lower.B18.OneEar.Eight
