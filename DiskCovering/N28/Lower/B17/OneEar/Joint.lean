module

public import DiskCovering.N28.Lower.B17.OneEar.Payments
meta import DiskCovering.N28.Lower.B17.OneEar.Payments

@[expose] public section

namespace DiskCovering.N28.Lower.B17.OneEar.Core
open Root (upperRadius upperRadiusQ)
open Geometry.Basic (length_sq sqNorm)
open Classification.ActualCentral B16.Classification.ActualCentral Geometry.Rod.TwoLayerBoundaryCount Geometry.CentralPatch.CentralRootBlock Geometry.CentralPatch.CentralBarrier
open Geometry.UnitDiskVoronoi DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization Geometry.Basic.OrthogonalPhase
open Classification.AnnularReading
open B16.LowDegree.DeepPayment (outerArea)
open DiskCovering.N28.Lower.Energy.Area.Network
open Geometry.UnitDiskVoronoi.VoronoiStarArea (area)
open Minimality.TwoSideCapacity (value)
open scoped Classical BigOperators
noncomputable section
variable {d : Fin 28→Point} {σ : ℝ} {C : BoundaryCycle d} {A : Frame d σ C} (M : Model A)
variable {Q : originalBlock A.root=interiorSites d} {E : OwnerFace d} (T : Classification.OuterEar.Reading A Q E)
def count : Nat := (Finset.univ.image (fun i : Fin 10=>A.supportOwner (M.S.edge i))).card

private theorem keep_size : ∀J:Marks,(DiskCovering.N28.Lower.B17.OneEar.Moment.keep J).card+J.card=10:=by native_decide
private theorem moment_score (J : Marks) (sm:J.card≤4) (join:Equal M J) (h17 : C.count=17) :
    ((moments J).map (score (points M J))).sum=
    -(DiskCovering.N28.Lower.B17.OneEar.Moment.normSum (DiskCovering.N28.Lower.B17.OneEar.Moment.observed T M.S h17) J (fun i=>B16.OwnerCaps.Radial.rad C (DiskCovering.N28.Lower.B17.FanSpan.rotate h17 T.start i))-
      (J.card:ℝ)*(DiskCovering.N28.Lower.B17.OneEar.Moment.base:ℝ)^2)*upperRadius^2:=by
  let f:=fun i : Fin 10=>B16.OwnerCaps.Radial.rad C (A.supportOwner (M.S.edge i))
  have z:= (witness_at M J sm 0).2.2
  have eval (i : Fin 10):score (points M J) (port J i,ground J,-1)= -(f i)^2*upperRadius^2:=by
    have hu:upperRadius≠0:=by norm_num [upperRadius,upperRadiusQ]
    simp only [score,port_at M J sm join,z,sqDist,sub_zero,Rat.cast_neg,Rat.cast_one,neg_one_mul]
    change -sqNorm (supporter M i)=_
    rw [←length_sq,supporter,reflected_length]
    simp only [f,B16.OwnerCaps.Radial.rad,A.supportOwner_eq]
    field_simp [hu]
  let l:=(List.finRange 10).filter (fun i=>i-1∉J)
  have nodup:l.Nodup:=List.Nodup.filter _ (List.nodup_finRange _)
  have kept:l.toFinset=DiskCovering.N28.Lower.B17.OneEar.Moment.keep J:=by ext i; simp [l,DiskCovering.N28.Lower.B17.OneEar.Moment.keep]
  have n:10-((DiskCovering.N28.Lower.B17.OneEar.Moment.keep J).card:ℝ)=(J.card:ℝ):=by
    have h:((DiskCovering.N28.Lower.B17.OneEar.Moment.keep J).card:ℝ)+(J.card:ℝ)=10:=by exact_mod_cast keep_size J
    linarith only [h]
  have turn (i):DiskCovering.N28.Lower.B17.FanSpan.rotate h17 T.start (DiskCovering.N28.Lower.B17.OneEar.Moment.observed T M.S h17 i)=A.supportOwner (M.S.edge i):=(DiskCovering.N28.Lower.B17.FanSpan.rotate h17 T.start).apply_symm_apply _
  simp only [moments, List.map_map, DiskCovering.N28.Lower.B17.OneEar.Moment.normSum, n, turn, add_sub_cancel_right]
  have scores : (score (points M J) ∘ fun i => (port J i, ground J, -1)) =
      fun i => -(f i)^2 * upperRadius^2 := funext eval
  rw [scores]
  change (l.map (fun i=> -(f i)^2*upperRadius^2)).sum=_
  rw [←List.sum_toFinset _ nodup,kept,←Finset.sum_mul,Finset.sum_neg_distrib]

include T in
theorem jointly (J : Marks) (sm:J.card≤4) (join:Equal M J) (h17 : C.count=17) (h10 : A.rim.size=10)
    (one : Fintype.card (OwnerFace d)=1) (hn : NormalizedCover d upperRadius) :
    DiskCovering.N28.Lower.Energy.Area.Network.area (arcList M.body J) (points M J)+(3/50)*((moments J).map (score (points M J))).sum≤
      ((DiskCovering.N28.Lower.B17.OneEar.Moment.cutoff (count M)-20*floorA+(3/50)*subcap J:ℚ):ℝ)*upperRadius^2:=by
  let e:=DiskCovering.N28.Lower.B17.FanSpan.rotate h17 T.start
  let o:=DiskCovering.N28.Lower.B17.OneEar.Moment.observed T M.S h17
  have co:(Finset.univ.image o).card=count M:=by
    have image:(Finset.univ.image o)=(Finset.univ.image (fun i:Fin 10=>A.supportOwner (M.S.edge i))).image e.symm:=by ext; simp [o,DiskCovering.N28.Lower.B17.OneEar.Moment.observed,Finset.image_image,e,Function.comp_def]
    rw [image,Finset.card_image_of_injective _ e.symm.injective]; rfl
  have adjusted:=DiskCovering.N28.Lower.B17.OneEar.Moment.adjusted T h17 h10 one hn M.S J (by omega) join
  change _-(DiskCovering.N28.Lower.B17.OneEar.Moment.mu:ℝ)*(DiskCovering.N28.Lower.B17.OneEar.Moment.normSum o J (fun i=>B16.OwnerCaps.Radial.rad C (e i))-130)<(DiskCovering.N28.Lower.B17.OneEar.Moment.cutoff (Finset.univ.image o).card:ℝ) at adjusted
  rw [co] at adjusted
  have scaled:=mul_lt_mul_of_pos_right adjusted (sq_pos_of_pos (show 0<upperRadius by norm_num [upperRadius,upperRadiusQ]))
  rw [sub_mul,area_balance T h17 one hn] at scaled
  have floorB : (floorA:ℝ)*upperRadius^2≤Geometry.UnitDiskVoronoi.VoronoiStarArea.A*upperRadius^2:=mul_le_mul_of_nonneg_right B18.PortArea.lower_area (sq_nonneg _)
  rw [arc_area M J sm join,moment_score M T J sm join h17]
  have base:(DiskCovering.N28.Lower.B17.OneEar.Moment.base:ℝ)^2=((ratio:ℝ)-1)^2:=by norm_num [DiskCovering.N28.Lower.B17.OneEar.Moment.base,ratio,U,DiskCovering.N28.Lower.Energy.Area.AnchorGaps.nominal,upperRadiusQ]
  simp only [DiskCovering.N28.Lower.B17.OneEar.Moment.mu,Rat.cast_div,Rat.cast_ofNat] at scaled
  simp only [subcap,Rat.cast_sub,Rat.cast_neg,Rat.cast_pow,Rat.cast_add,Rat.cast_mul,Rat.cast_div,Rat.cast_ofNat,Rat.cast_natCast,Rat.cast_one]
  rw [base]
  dsimp only [o,e] at scaled
  nlinarith only [scaled,floorB]

theorem ordinary (J : Marks) (sm:J.card≤4) (joins:Equal M J) (u : ℚ)
    (paid : (20*Geometry.UnitDiskVoronoi.VoronoiStarArea.A-(u:ℝ))*upperRadius^2<outerArea A+∑i,area (A.rim.outsideFace i)) :
    DiskCovering.N28.Lower.Energy.Area.Network.area (arcList M.body J) (points M J)≤((u-20*floorA:ℚ):ℝ)*upperRadius^2:=by
  rw [arc_area M J sm joins]; push_cast
  have h:=(mul_le_mul_of_nonneg_right B18.PortArea.lower_area (sq_nonneg upperRadius))
  change (floorA:ℝ)*upperRadius^2≤Geometry.UnitDiskVoronoi.VoronoiStarArea.A*upperRadius^2 at h
  nlinarith only [paid,h]

end
end DiskCovering.N28.Lower.B17.OneEar.Core
