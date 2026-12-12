module

public import DiskCovering.N28.Lower.B17.OneEar.Joint

@[expose] public section

namespace DiskCovering.N28.Lower.B17.OneEar.Core
open Root (upperRadius)
open Geometry.Basic (length sqNorm)
open Classification.ActualCentral B16.Classification.ActualCentral Geometry.Rod.TwoLayerBoundaryCount Geometry.CentralPatch.CentralRootBlock Geometry.CentralPatch.CentralBarrier
open Geometry.UnitDiskVoronoi DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open Classification.AnnularReading DiskCovering.N28.Lower.Energy.Area.Network
open B16.LowDegree.DeepPayment (outerArea)
open Geometry.UnitDiskVoronoi.VoronoiStarArea (area)
open scoped BigOperators Classical
noncomputable section
variable {d : Fin 28→Point} {σ : ℝ} {C : BoundaryCycle d} {A : Frame d σ C} (M : Model A)

private theorem upper_zero (z : Site→Point) (a : Site) (v : Nat) (hz:z a=(0,0)):
    energy (Charge.upperNorm a v 0).terms z≤4*((Charge.upperNorm a v 0).budget:ℝ):=by
  apply DiskCovering.N28.Lower.Energy.Area.Network.Charge.paid _ z _ rfl
  simp [DiskCovering.N28.Lower.Energy.Area.Network.Charge.Realized,hz,sqNorm]

private theorem tail_paid (s : Spec) (qs : List Charge) (same:s.body.faces=M.body.faces)
    (sm:s.J.card≤4) (_join:Equal M s.J) (ht:tail s qs=true) (ok:∀q∈qs,q.lowerOK=true)
    (plain:s.moment=false → DiskCovering.N28.Lower.Energy.Area.Network.area (arcList M.body s.J) (points M s.J)≤((s.gap-20*floorA:ℚ):ℝ)*upperRadius^2)
    (moment:s.moment=true → DiskCovering.N28.Lower.Energy.Area.Network.area (arcList M.body s.J) (points M s.J)+
      (3/50)*((moments s.J).map (score (points M s.J))).sum≤
        ((s.gap-20*floorA+(3/50)*subcap s.J:ℚ):ℝ)*upperRadius^2):
    energy (qs.flatMap DiskCovering.N28.Lower.Energy.Area.Network.Charge.terms) (points M s.J)≤4*((qs.map DiskCovering.N28.Lower.Energy.Area.Network.Charge.budget).sum:ℝ):=by
  have ar:arcList s.body s.J=arcList M.body s.J:=by simp only [arcList,same]
  have zero:points M s.J (ground s.J)=(0,0):=(witness_at M s.J sm 0).2.2
  unfold tail at ht
  split at ht
  next as p c a w h =>
    obtain ⟨hm,rfl,rfl,rfl,rfl⟩:=of_decide_eq_true ht
    have hi:=plain hm
    have pri:=DiskCovering.N28.Lower.Energy.Area.Network.Charge.paid (Charge.upperArea (arcList s.body s.J) p (s.gap-20*floorA)) (points M s.J)
      (by change DiskCovering.N28.Lower.Energy.Area.Network.area _ _≤_;rwa [ar]) rfl
    have gr:=upper_zero (points M s.J) _ w zero
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,Rat.cast_add,energy_append]
    linarith only [pri,gr]
  next as w c es as' v c' a g h =>
    obtain ⟨hm,rfl,edges,rfl,rate,rfl,rfl,rfl,rfl⟩:=of_decide_eq_true ht
    let z:=points M s.J
    have lo:es.all (DiskCovering.N28.Lower.Energy.Area.Network.WeightedEdge.ok w)=true:=ok _ List.mem_cons_self
    have esc:=compulsory es w z (List.all_eq_true.mp lo)
    rw [score_eq,edges] at esc
    have a:=moment hm
    have joint:=mul_le_mul_of_nonneg_left a (show 0≤4*(v:ℝ) by positivity)
    have e:50*(w:ℝ)=3*(v:ℝ):=by exact_mod_cast rate
    have rat:(w:ℝ)=(3/50)*(v:ℝ):=by linarith only [e]
    have gr:=upper_zero z _ g zero
    have null:turns [] (w:Int)=[]:=rfl
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,Rat.cast_add,energy_append,
      DiskCovering.N28.Lower.Energy.Area.Network.Charge.terms,null,List.nil_append,turns_energy,DiskCovering.N28.Lower.Energy.Area.Network.Charge.budget,ar,Rat.cast_mul,Rat.cast_pow,Rat.cast_sub,Rat.cast_natCast,Int.cast_natCast,Rat.cast_ofNat,
      Rat.cast_zero,mul_zero,zero_mul,add_zero] at gr ⊢
    simp only [Rat.cast_sub,Rat.cast_add,Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat] at joint
    have radius : (U : ℝ) = upperRadius := rfl
    rw [rat, radius]
    rw [rat] at esc
    dsimp only [z] at esc gr
    nlinarith only [esc,gr,joint]
  next => contradiction

theorem reject (s : Spec) (r : Row) (gram : check r=true) (shape : inspect s r=true)
    (F : Origin M) (hn : NormalizedCover d upperRadius) (same:s.body.faces=M.body.faces) (join:Equal M s.J)
    (loc:s.located=true → s.face=F.triangle ∧ K10.TenGrid.Contains (mesh s.path) F.cell.u F.cell.v)
    (plain:s.moment=false → DiskCovering.N28.Lower.Energy.Area.Network.area (arcList M.body s.J) (points M s.J)≤((s.gap-20*floorA:ℚ):ℝ)*upperRadius^2)
    (moment:s.moment=true → DiskCovering.N28.Lower.Energy.Area.Network.area (arcList M.body s.J) (points M s.J)+
      (3/50)*((moments s.J).map (score (points M s.J))).sum≤
      ((s.gap-20*floorA+(3/50)*subcap s.J:ℚ):ℝ)*upperRadius^2):False:=by
  let L:=r.charges.take (r.charges.length-chargeCount s)
  let R:=r.charges.drop (r.charges.length-chargeCount s)
  have cut:L++R=r.charges:=List.take_append_drop _ _
  obtain ⟨hs,info⟩:=Bool.and_eq_true_iff.mp shape
  obtain ⟨primary,extra⟩:=Bool.and_eq_true_iff.mp hs
  obtain ⟨sm,rad⟩:=of_decide_eq_true info
  have ok:∀q∈L++R,q.lowerOK=true:=by rw [cut];exact List.all_eq_true.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp gram).1).2
  have p:=paid L (points M s.J) (fun q h=>simple_paid M s F hn same sm join loc rad q (List.all_eq_true.mp primary q h))
    (fun q h=>ok _ (List.mem_append_left _ h))
  have e:=tail_paid M s R same sm join extra (fun q h=>ok _ (List.mem_append_right _ h)) plain moment
  apply excludes_total r gram (points M s.J)
  rw [←cut,List.flatMap_append,energy_append,List.map_append,List.sum_append,Rat.cast_add]
  linarith only [p,e]

end
end DiskCovering.N28.Lower.B17.OneEar.Core
