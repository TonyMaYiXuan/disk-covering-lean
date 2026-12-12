module

public import DiskCovering.N28.Lower.B16.LowDegree.ElevenShell.StarExclusion
public import DiskCovering.N28.Lower.B15.K12.Windows

@[expose] public section

namespace DiskCovering.N28.Lower.B15.K12.TwelveAreas
open Root (upperRadius)
open Geometry.Basic (cross)
open Geometry.UnitDiskVoronoi (PrivateWitnesses)
open Classification.AnnularReading
open Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization DiskCovering.N28.Lower.Classification
open Classification.ActualCentral B16.Classification.ActualCentral Geometry.CentralPatch.CentralBarrier Geometry.CentralPatch.CentralRootBlock Geometry.Rod.TwoLayerBoundaryCount
open B16.LowDegree.UnmarkedRing Classification.OneDeepPatch DiskCovering.N28.Lower.B15.K12.TwelveWindows Windows.TwelveWindows
open DiskCovering.N28.Lower.Energy.Area.Network
open Classification.OrientedPatch (corners edges)
open scoped BigOperators Classical
noncomputable section
variable {d : Fin 28→Point} {σ : ℝ} {C : BoundaryCycle d} {A : Frame d σ C} {rev : Bool}
variable (S : Reading 12 A.rim.size rev) (D : deepSites d={A.root.val})
variable (Z : Site→Point) (coord : ∀ i,Z (site i)=Classification.OrientedPatch.point S D i)

include coord in
private theorem paidTrace {t : Tile} (ht : t∈(chart S D).patch)
    (B : Classification.OrientedPatch.Balanced (chart S D).patch (form (mask (chart S D).patch))) :
    area (trace (form (mask (chart S D).patch) t) 1) Z=Geometry.UnitDiskVoronoi.VoronoiStarArea.area (Classification.OrientedPatch.original S D ht) := by
  rw [←Classification.OrientedPatch.positive S D _ B ht]
  let T:=form (mask (chart S D).patch) t
  obtain ⟨_,ab,ac,bc⟩:=B.1 t ht
  have a : (T.1,T.2.1)≠(T.2.1,T.2.2):=fun h=>ab (congrArg Prod.fst h)
  have b : (T.1,T.2.1)≠(T.2.2,T.1):=fun h=>ac (congrArg Prod.fst h)
  have c : (T.2.1,T.2.2)≠(T.2.2,T.1):=fun h=>bc (congrArg Prod.fst h)
  change area (trace T 1) Z=(∑ e∈edges T,cross _ _)/2
  simp only [area,trace,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.cast_one,one_mul,add_zero,
    edges,Finset.sum_insert,Finset.mem_insert,Finset.mem_singleton,a,b,c,or_self,not_false_eq_true,Finset.sum_singleton,coord]

private theorem plain (hn : NormalizedCover d upperRadius) (F : Finset (VoronoiFace d)) :
    (∑ f∈F,Geometry.UnitDiskVoronoi.VoronoiStarArea.area f)≤F.card*(DiskCovering.N28.Lower.Energy.Area.Annulus.Weak.triangleCap:ℝ)*upperRadius^2 := by
  have h (f : VoronoiFace d) : Geometry.UnitDiskVoronoi.VoronoiStarArea.area f≤(DiskCovering.N28.Lower.Energy.Area.Annulus.Weak.triangleCap:ℝ)*upperRadius^2 := by
    have cap:=Classification.FaceBudget.face_bound hn f
    have estimate : 3 * Real.sqrt 3 / 4 * upperRadius^2 ≤
        (DiskCovering.N28.Lower.Energy.Area.Annulus.Weak.triangleCap : ℝ) * upperRadius^2 :=
      mul_le_mul_of_nonneg_right B16.LowDegree.ElevenShell.StarExclusion.sharp_le_triangleCap (sq_nonneg upperRadius)
    dsimp [Geometry.UnitDiskVoronoi.VoronoiStarArea.area]; linarith
  simpa only [Finset.sum_const,nsmul_eq_mul,mul_assoc] using Finset.sum_le_sum (s:=F) (fun f _=>h f)

include coord in
theorem source_bound (h15 : C.count=15) (hu : σ≤upperRadius) (hn : NormalizedCover d upperRadius) (hp : PrivateWitnesses d σ)
    (H : Good (chart S D).patch) (i : Fin 4) :
    let w:=chooseWindow (mask (chart S D).patch)
    area (source w i) Z≤(capacity w i:ℝ)*upperRadius^2 := by
  let T:=chart S D
  let X:=T.patch
  let m:=mask X
  let w:=chooseWindow m
  let Y:=region X w i
  obtain ⟨mc,off,taxle,B,_,_,_,_,_,costs⟩:=H
  obtain ⟨sub,card,pos,charged,agree⟩:=costs i
  change Y.card = Windows.TwelveWindows.count w i at card
  change 0 < Y.card at pos
  change chargeTax w i = 0 ∨ ∀ f ∈ X, 12 ∈ f → f ∈ Y at charged
  let real (t : ↥Y) : VoronoiFace d:=Classification.OrientedPatch.original S D (sub t.property)
  have inj : Function.Injective real:=fun a b e=>Subtype.ext (T.push_inj (congrArg Subtype.val e))
  let F:=Y.attach.image real
  have countF : F.card=Y.card:=by simp [F,Finset.card_image_of_injective _ inj]
  let val (t : Tile):=area (trace (form m t) 1) Z
  have evaluate (l : List Tile) : area (l.flatMap (fun f=>trace (form m f) 1)) Z=(l.map val).sum:=by
    induction l with
    | nil=>simp [area]
    | cons f l ih=>simp only [List.flatMap_cons,B16.LowDegree.PortBalance.area_append,List.map_cons,List.sum_cons,ih,val]
  have physical : (∑ f∈F,Geometry.UnitDiskVoronoi.VoronoiStarArea.area f)=area (source w i) Z:=by
    rw [B16.LowDegree.PortBalance.sound _ _ agree Z,evaluate,←List.sum_toFinset val (series_nodup Y),series_set]
    change (∑ f∈Y.attach.image real,_) = _
    rw [Finset.sum_image (fun a _ b _ h=>inj h),←Finset.sum_attach Y val]
    apply Finset.sum_congr rfl
    intro t _
    exact (paidTrace S D Z coord (sub t.property) B).symm
  change area (source w i) Z ≤ (capacity w i:ℝ)*upperRadius^2
  rw [←physical]
  rcases charged with zero|contains
  · rw [capacity, zero]
    simpa only [Rat.cast_sub, Rat.cast_mul, Rat.cast_natCast, Rat.cast_div, Rat.cast_ofNat,
      Nat.cast_zero, zero_div, sub_zero, countF, card] using plain hn F
  · have hz : A.root.val∈deepSites d:=Finset.mem_sdiff.mpr ⟨A.root.property,A.rootDeep⟩
    have allStar (f : VoronoiFace d) (hf : A.root.val∈f.val) : f∈F:=by
      have ins:=B16.LowDegree.DeepPayment.deep_subset A hz f hf
      let g:=(Classification.OrientedPatch.correspond S D).symm ⟨f,ins⟩
      have pair : Classification.OrientedPatch.original S D g.property=f:=
        congrArg Subtype.val ((Classification.OrientedPatch.correspond S D).apply_symm_apply ⟨f,ins⟩)
      have inc : (12:Node)∈g.val:=by
        have v : T.node 12∈T.push g.val:=by
          change T.node 12∈(Classification.OrientedPatch.original S D g.property).val
          rw [pair,show T.node 12=A.root.val by simp [T,chart]]
          exact hf
        obtain ⟨x,hx,eq⟩:=Finset.mem_map.mp v
        exact T.node.injective eq ▸ hx
      exact Finset.mem_image.mpr ⟨⟨g.val,contains _ g.property inc⟩,Finset.mem_attach _ _,pair⟩
    have leTax : chargeTax w i≤tax w:=by unfold chargeTax; split <;> omega
    have small : tax w≤1000:=by unfold tax; split <;> decide
    have amount : chargeTax w i≤B16.LowDegree.DeepPayment.amount (Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors d A.root.val).card:=by
      change tax w≤B16.LowDegree.DeepPayment.amount m.card at taxle
      rw [mc,show Classification.OneDeepPatch.internal X 12=(Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors d A.root.val).card from Classification.OneDeepPatch.original_degree S D] at taxle
      exact leTax.trans taxle
    have bound : (chargeTax w i:ℚ)/1000≤1 :=by
      have n : (chargeTax w i:ℚ)≤1000:=by exact_mod_cast leTax.trans small
      linarith
    have loses : (chargeTax w i:ℚ)/1000≤(B16.LowDegree.DeepPayment.amount (Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors d A.root.val).card:ℚ)/1000:=
      div_le_div_of_nonneg_right (by exact_mod_cast amount) (by norm_num)
    have nonempty : 0 < F.card := countF.symm ▸ pos
    have pay:=DiskCovering.N28.Lower.B15.DeepPrice.paid A hz h15 hu hp F nonempty allStar bound loses
    simpa only [capacity,Rat.cast_sub,Rat.cast_mul,Rat.cast_natCast,Rat.cast_div,Rat.cast_ofNat,countF,card] using pay

end
end DiskCovering.N28.Lower.B15.K12.TwelveAreas
