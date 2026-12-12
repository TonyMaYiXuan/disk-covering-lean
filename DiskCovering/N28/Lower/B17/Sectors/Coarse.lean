module

public import DiskCovering.N28.Lower.B16.OwnerCaps.Price
public import DiskCovering.N28.Lower.B15.CapFaces
public import DiskCovering.N28.Lower.B17.Several.Chord
meta import DiskCovering.N28.Lower.B17.Several.Chord

@[expose] public section

namespace DiskCovering.N28.Lower.B17.Sectors
open Root (upperRadius upperRadiusQ)
open Geometry.Radial (sqDist_swap)
open Geometry.UnitDiskVoronoi DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open B16.OwnerCaps.Radial.Grid B16.OwnerCaps.Radial Classification.OwnerJensen
open Minimality.FiveStar Minimality.OwnerEdgeTax DiskCovering.N28.Lower.B17.FanSpan
open Geometry.Radial.BoundaryCenterWinding B16.OwnerCaps
open Minimality.TwoSideCapacity (point value ownerCost)
open scoped Classical BigOperators
noncomputable section
variable {d : Fin 28→Point} {C : BoundaryCycle d}

def outside (a : Fin C.count) (m : Nat) (x : Fin 28) :=
  fee (visit a m) (17-m)+edge a m-faceArea (point (d (C.owner (visit a m)))) (point (d x)) (point (d (C.owner a)))

theorem all_fees (hn : NormalizedCover d upperRadius) (h17 : C.count=17) (a : Fin C.count) :
    fee a 17=∑f:VoronoiFace d,value f:=by
  rw [fee,←Fin.sum_univ_eq_sum_range]
  simp_rw [DiskCovering.N28.Lower.B17.FanSpan.visit_rotate h17 a]
  exact ((DiskCovering.N28.Lower.B17.FanSpan.rotate h17 a).sum_comp (ownerCost C)).trans (Minimality.TwoSideCapacity.total C hn)

theorem face_count (hn : NormalizedCover d upperRadius) (h17 : C.count=17) :
    Fintype.card (VoronoiFace d)=37:=by
  rw [Fintype.card_coe]
  have h:=Geometry.Radial.BoundaryFaceOrientation.face_count C hn (by norm_num [upperRadius,upperRadiusQ]);omega

theorem short_side (hn : NormalizedCover d upperRadius) (h17 : C.count=17) {a b : Fin C.count}
    (ab : a≠b) {x : Fin 28} (ha : VoronoiAdjacent d (C.owner a) x) (hb : VoronoiAdjacent d (C.owner b) x) :
    ∃ m,1≤m ∧ m≤5 ∧ (visit a m=b ∨ visit b m=a) := by
  let j:=(DiskCovering.N28.Lower.B17.FanSpan.rotate h17 a).symm b
  let u:=j.val
  have uv : u<17:=j.isLt
  have hit : visit a u=b:=(DiskCovering.N28.Lower.B17.FanSpan.visit_rotate h17 a j).trans ((DiskCovering.N28.Lower.B17.FanSpan.rotate h17 a).apply_symm_apply _)
  have ret : visit b (17-u)=a:=by rw [←hit,visits,Nat.add_sub_of_le uv.le,DiskCovering.N28.Lower.B17.Several.return_to_start h17]
  by_cases left : u≤5
  · refine ⟨u,?_,left,Or.inl hit⟩
    by_contra! h
    rw [show u=0 by omega] at hit
    exact ab hit
  by_cases right : 17-u≤5
  · exact ⟨17-u,by omega,right,Or.inr ret⟩
  have gap11 (v : Fin C.count) (m : Nat) (sz : m≤11) : turn v m≤11*DiskCovering.N28.Lower.Energy.Area.AnchorGaps.gapCap := by
    have h : turn v m≤m*DiskCovering.N28.Lower.Energy.Area.AnchorGaps.gapCap:=(Finset.sum_le_sum (fun k _=>(gap hn (visit v k)).2)).trans_eq (by simp)
    exact h.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast sz) (by unfold DiskCovering.N28.Lower.Energy.Area.AnchorGaps.gapCap;positivity))
  have α:=gap11 a u (by omega)
  have β:=gap11 b (17-u) (by omega)
  have full:=(splits a u (17-u)).2
  rw [Nat.add_sub_of_le uv.le,hit,DiskCovering.N28.Lower.B17.FanSpan.turn_all hn h17] at full
  obtain ⟨w,at'⟩:=phase hn a
  have p:=at' 0
  simp only [visit,Function.iterate_zero_apply,turn,Finset.range_zero,Finset.sum_empty,add_zero] at p
  have q:=at' u
  rw [hit] at q
  have span : turn a u∈Set.Icc (5/4:ℝ) (2*Real.pi-5/4):=by
    unfold DiskCovering.N28.Lower.Energy.Area.AnchorGaps.gapCap at α β
    constructor <;> linarith only [α,β,full,Real.pi_gt_d6]
  have far:=Geometry.Wheel.PolarChordDistance.sqDist_gt_of_radial_sum p q (eta:=turn a u) (congrArg Real.cos (by ring))
    (r:=2) (by norm_num) (H:=343/100) (by norm_num) (by linarith only [posrad hn a,posrad hn b])
    (angleMin:=5/4) (by norm_num) (by linarith only [Real.pi_gt_three]) span
    (by have sn:=Real.sin_ge_sub_cube (show (0:ℝ)≤5/8 by norm_num); norm_num at sn ⊢;linarith only [sn])
  have cap:=(lens (Minimality.ThreeChain.scaled_adjacent hn ha) (Minimality.ThreeChain.scaled_adjacent hn hb)).1
  linarith only [cap,far]

private theorem price_check (m : Nat) (lo : 1≤m) (hi : m≤5) :
    29*upperA<lb 3 8+lb 3 (9-m)+energy 0 0 (shortLimit m) 11+22*(3141592/10^6)-2:=by
  interval_cases m <;> native_decide

theorem outside_all (hn : NormalizedCover d upperRadius) (h17 : C.count=17) (a : Fin C.count)
    (x : Fin 28) (m : Nat) (lo : 1≤m) (hi : m≤5)
    (h : VoronoiAdjacent d (C.owner a) x) (h' : VoronoiAdjacent d (C.owner (visit a m)) x) :
    29*Minimality.OwnerEdgeTax.A<outside a m x := by
  let b:=visit a m
  have p:=Minimality.ThreeChain.scaled_adjacent hn h;have q:=Minimality.ThreeChain.scaled_adjacent hn h'
  have cut : faceArea (point (d (C.owner b))) (point (d x)) (point (d (C.owner a)))≤2:=by
    simpa using B15.CapFaces.two_piece 0 p (by rw [sqDist_swap];exact q)
  have init (i : Fin C.count) : (r 0:ℝ)≤rad C i:=
    (show (r 0:ℝ)≤r (radiusCell hn i) by exact_mod_cast (unanchored _).2).trans (cell_for C hn i).choose_spec.1
  have size : turn a m≤(shortLimit m:ℝ):=by
    unfold shortLimit;push_cast
    refine le_min (short hn a (by omega) x p q) ?_
    have bound : turn a m≤m*DiskCovering.N28.Lower.Energy.Area.AnchorGaps.gapCap:=(Finset.sum_le_sum (fun k _=>(gap hn (visit a k)).2)).trans_eq (by simp)
    exact bound.trans (mul_le_mul_of_nonneg_left (by unfold DiskCovering.N28.Lower.Energy.Area.AnchorGaps.gapCap;linarith only [Real.pi_lt_d6]) (by positivity))
  have segment8 (v : Fin C.count) (k : Nat) (le : k≤15) : (lb 3 k:ℝ)≤fee v k-11*turn v k:=by
    have q:=segment hn v k 3 (by change k≤15;exact le)
    rw [(unanchored _).1,(unanchored _).1] at q
    change _≤(0:ℚ)+fee v k-11*turn v k+(0:ℚ) at q
    simpa only [Rat.cast_zero,zero_add,add_zero] using q
  have left:=segment8 b 8 (by decide)
  have right:=segment8 (visit b 8) (9-m) (by omega)
  have pieces:=splits b 8 (9-m)
  rw [show 8+(9-m)=17-m by omega] at pieces
  obtain ⟨u,at'⟩:=phase hn a
  have start:=at' 0
  simp only [visit,Function.iterate_zero_apply,turn,Finset.range_zero,Finset.sum_empty,add_zero] at start
  have eq:=congrArg (·/2) (pair_polar start (at' m)).1
  change edge a m=rad C a*rad C b*Real.sin (turn a m)/2 at eq
  have low : 0≤turn a m:=Finset.sum_nonneg (fun j _=>(gap hn _).1)
  have val:=B16.OwnerCaps.term 11 (shortLimit m) (init a) (init b) low size (show turn a m≤Real.pi by linarith only [short hn a (by omega) x p q,Real.pi_gt_three])
  rw [←eq] at val
  have full:=(splits a m (17-m)).2
  rw [Nat.add_sub_of_le (by omega),DiskCovering.N28.Lower.B17.FanSpan.turn_all hn h17] at full
  have floor : 29*(upperA:ℝ)<(lb 3 8:ℝ)+lb 3 (9-m)+(energy 0 0 (shortLimit m) 11:ℝ)+22*(3141592/10^6)-2:=by
    have h := (Rat.cast_lt (K := ℝ)).2 (price_check m lo hi)
    simpa only [Rat.cast_add, Rat.cast_sub, Rat.cast_mul, Rat.cast_div, Rat.cast_pow, Rat.cast_ofNat] using h
  norm_num only [Rat.cast_zero,Rat.cast_ofNat] at val
  change 29*Minimality.OwnerEdgeTax.A<fee b (17-m)+edge a m-faceArea _ _ _
  change 2*Real.pi=turn a m+turn b (17-m) at full
  linarith only [floor,cut,left,right,val,full,pieces.1,pieces.2,Real.pi_gt_d6,B16.OwnerCaps.Radial.A_hi]

end
end DiskCovering.N28.Lower.B17.Sectors
