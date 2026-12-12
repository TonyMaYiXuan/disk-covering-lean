module

public import DiskCovering.N28.Lower.B18.OneEar.FanCosts

@[expose] public section

namespace DiskCovering.N28.Lower.B18.OneEar.Subfan
open Root (upperRadius upperRadiusQ)
open Geometry.Basic (cross)
open Geometry.Rod (orient)
open Classification.ActualCentral B16.Classification.ActualCentral Geometry.UnitDiskVoronoi DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open Geometry.CentralPatch.CentralRootBlock Geometry.Rod.TwoLayerBoundaryCount Geometry.CentralPatch.CentralBarrier B16.OwnerCaps.RadialChain Classification.EarFanLedger
open DiskCovering.N28.Lower.B18.FourFan (rotate rotated_next rotate_zero rad)
open Minimality.TwoSideCapacity Minimality.FiveStar Minimality.OwnerEdgeTax
open FourFan.Grid (P)
open scoped Classical BigOperators
noncomputable section
variable {d : Fin 28→Point} {σ : ℝ} {C : BoundaryCycle d} {A : Frame d σ C}
  {Q : originalBlock A.root=interiorSites d} {E : OwnerFace d} (T : Classification.OuterEar.Reading A Q E)

private theorem mass (hn : NormalizedCover d upperRadius) (j k : Fin C.count) :
    (DiskCovering.N28.Lower.B18.OneEar.FourPrices.mass:ℝ)≤rad C j*rad C k :=by
  have h:=mul_le_mul (B16.OwnerCaps.Radial.posrad hn j) (B16.OwnerCaps.Radial.posrad hn k) (by norm_num)
    (by linarith only [B16.OwnerCaps.Radial.posrad hn j])
  simpa [DiskCovering.N28.Lower.B18.OneEar.FourPrices.mass,pow_two] using h

def cost (h18 : C.count=18) (hn : NormalizedCover d upperRadius) (j : Fin 18) :=
  price T h18 hn j-(P:ℝ)*deltaAt T h18 j

theorem ordinary_lower (h18 : C.count=18) (hn : NormalizedCover d upperRadius)
    (j : Fin 18) (j0 : j≠0) (j1 : j≠1) : -(474/1000:ℝ)≤cost T h18 hn j :=by
  let a:=rotate h18 T.start j
  have u : 0<upperRadius:=by norm_num [upperRadius,upperRadiusQ]
  obtain ⟨v,lo,hi,ang⟩:=K8.EightShell.Price.cells (C:=C) hn a
  obtain ⟨w,low,high,width⟩:=K8.EightShell.Price.cells (C:=C) hn (C.next a)
  have paid:=K8.EightShell.Price.regular_at P hn a _ (B17.FourCut.row_edge hn a) v w
    ⟨(le_div_iff₀ u).mpr lo,(div_le_iff₀ u).mpr hi⟩
    ⟨(le_div_iff₀ u).mpr low,(div_le_iff₀ u).mpr high⟩
    (by unfold K8.EightShell.Price.s; push_cast; exact (B16.OwnerCaps.Radial.footprint_edge hn a).trans (add_le_add ang width))
  have fee : -(474/1000:ℝ)≤(K8.EightShell.Price.edgeAt P v w:ℝ) := by
    simpa only [Rat.cast_neg, Rat.cast_div, Rat.cast_ofNat] using
      (Rat.cast_le (K := ℝ)).2 (DiskCovering.N28.Lower.B18.OneEar.FourPrices.edge v w)
  exact fee.trans (by simpa [cost,price,DiskCovering.N28.Lower.B18.OneEar.Budget.face,j0,j1,deltaAt,a] using paid)

theorem seam_lower (h18 : C.count=18) (hn : NormalizedCover d upperRadius) :
    Minimality.OwnerEdgeTax.A-161/100≤cost T h18 hn 0+cost T h18 hn 1 :=by
  let e:=rotate h18 T.start
  let x:=deltaAt T h18 0+deltaAt T h18 1
  let m:=rad C (e 0)*rad C (e 2)
  let U:=point (d (DiskCovering.N28.Lower.B18.OneEar.Budget.site T h18 0))
  let V:=point (d (DiskCovering.N28.Lower.B18.OneEar.Budget.site T h18 2))
  obtain ⟨_,l,r⟩:=DiskCovering.N28.Lower.B18.OneEar.Budget.phase2 hn h18 T.start
  obtain ⟨crossed,dist⟩:=B16.OwnerCaps.Radial.pair_polar l r
  change cross U V=m*Real.sin x at crossed
  have length_eq : sqDist U V = (rad C (e 0)-rad C (e 2))^2 + 4*m*(Real.sin (x/2))^2 := by
    change sqDist U V = (rad C (e 0)-rad C (e 2))^2 + 4*rad C (e 0)*rad C (e 2)*(Real.sin (x/2))^2 at dist
    rw [dist]
    dsimp only [m]
    ring
  obtain ⟨leg,len,val⟩:=B17.FourCut.from_members hn (DiskCovering.N28.Lower.B18.OneEar.Budget.seam T) (u:=DiskCovering.N28.Lower.B18.OneEar.Budget.site T h18 0) (v:=DiskCovering.N28.Lower.B18.OneEar.Budget.site T h18 2)
    (by rw [DiskCovering.N28.Lower.B18.OneEar.Budget.seam_vertices T h18];simp) (by rw [DiskCovering.N28.Lower.B18.OneEar.Budget.seam_vertices T h18];simp)
    ((DiskCovering.N28.Lower.B18.OneEar.Budget.ids T h18).ne (by decide))
  have w0:=gap hn (e 0)
  have w1:=gap hn (e 1)
  have upper : DiskCovering.N28.Lower.Energy.Area.AnchorGaps.gapCap≤1/2:=by unfold DiskCovering.N28.Lower.Energy.Area.AnchorGaps.gapCap; linarith only [Real.pi_lt_d2]
  have low:=DiskCovering.N28.Lower.B18.OneEar.FourPrices.seam leg (show 0≤x from add_nonneg w0.1 w1.1)
    (show x≤5/4 by dsimp only [x,deltaAt,e] at *; linarith only [w0.2,w1.2,upper]) (mass hn (e 0) (e 2))
    (by change leg.squared = _ at len; rw [len]; change _ ≤ sqDist U V; rw [length_eq]; linarith only [sq_nonneg (rad C (e 0)-rad C (e 2))])
  rw [val,←crossed] at low
  have cut:=DiskCovering.N28.Lower.B18.OneEar.Budget.ear_area T h18 hn
  have a0 : e 0=T.start:=rotate_zero h18 T.start
  have a1 : e 1=C.next T.start:=(rotated_next h18 T.start 0).symm.trans (congrArg C.next a0)
  change ownerCost C T.start+ownerCost C (C.next T.start)-value E.val=cross U V/2 at cut
  change Minimality.OwnerEdgeTax.A-161/100≤
    (ownerCost C (e 0)+_-value E.val-(P:ℝ)*deltaAt T h18 0)+
    (ownerCost C (e 1)+_-value (DiskCovering.N28.Lower.B18.OneEar.Budget.seam T)-(P:ℝ)*deltaAt T h18 1)
  rw [a0,a1]; dsimp only [x] at low
  linarith only [low,cut]

variable {i : Fin A.rim.size} (W : Window T i)
theorem fan_lower (h18 : C.count=18) (hn : NormalizedCover d upperRadius) :
    4*Minimality.OwnerEdgeTax.A-578/100<win (offset T W h18) (cost T h18 hn) :=by
  let a:=start T W
  let s:=point (d (A.rim.vertex i))
  let x:=turn a 4
  obtain ⟨first,last⟩:=rods T W hn
  obtain ⟨bound,sag⟩:=B16.OwnerCaps.Radial.lens first last
  obtain ⟨u,orient⟩:=B16.OwnerCaps.RadialChain.phase hn a
  have l:=orient 0
  simp only [visit,Function.iterate_zero_apply,turn,Finset.range_zero,Finset.sum_empty,add_zero] at l
  obtain ⟨crossed,dist⟩:=B16.OwnerCaps.Radial.pair_polar l (orient 4)
  obtain ⟨x0,x1⟩:=angle T W hn
  change 0 ≤ x at x0
  change x ≤ 5/4 at x1
  change sqDist (node a 0) (node a 4) =
    (rad C a-rad C (visit a 4))^2 + 4*rad C a*rad C (visit a 4)*(Real.sin (x/2))^2 at dist
  have low:=DiskCovering.N28.Lower.B18.OneEar.FourPrices.fan x0 x1 (mass hn a (visit a 4))
    (by
      change _ ≤ sqDist (node a 0) (node a 4)
      nlinarith only [dist, sq_nonneg (rad C a-rad C (visit a 4))]) bound sag
  change cross (node a 0) (node a 4)=rad C a*rad C (visit a 4)*Real.sin x at crossed
  have paid:=window_cost T W h18 hn
  change win _ _=4*Minimality.OwnerEdgeTax.A+cross (node a 0) (node a 4)/2-faceArea (node a 0) (node a 4) s at paid
  rw [crossed] at paid
  have debit : win (offset T W h18) (cost T h18 hn)=win (offset T W h18) (price T h18 hn)-
      (P:ℝ)*win (offset T W h18) (deltaAt T h18) :=by dsimp only [win,DiskCovering.N28.Lower.B18.FourFan.head4,cost]; ring
  rw [debit,four_turn]
  linarith only [paid,low]

end
end DiskCovering.N28.Lower.B18.OneEar.Subfan
