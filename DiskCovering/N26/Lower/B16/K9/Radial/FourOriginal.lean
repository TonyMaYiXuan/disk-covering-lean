module

public import DiskCovering.N26.Lower.B16.K9.Radial.FourOwners
public import DiskCovering.N26.Lower.B16.K9.Radial.FourData
public import DiskCovering.N26.Lower.B16.K9.Radial.Original

@[expose] public section

namespace DiskCovering.N26.Lower.B16.K9.Radial.Residual.B16NineRadial
open DiskCovering.N26.Lower.Exact (workingUpper)
open DiskCovering.N26.Lower.Residual (edge price)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (length length_nonneg length_sq)

open DiskCovering.N26.Lower.Classification Classification.ActualCentral DiskCovering.N26.Lower.Residual.Star DiskCovering.N26.Lower.Residual.ShellTurns DiskCovering.Geometry.Basic.VectorAngle DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open Ring.Residual.B16Ring.AttachmentCosts (ownerCost piLower weight)
open DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open scoped BigOperators Classical
noncomputable section

variable {D : RadialStrictVoronoiCover 26 workingUpper} (C : (DiskCovering.Geometry.UnitDiskVoronoi.RadialStrictVoronoiCover.ActualAngularCycle D))

private theorem each_four (g : Four) (ok : FourBounds g) {z : Fin D.m}
    (single : deepSites D.center={z}) (hx : length (scaledSite D.center z)∈Set.Icc (g.row.lo:ℝ) (g.row.hi:ℝ))
    (i : Fin C.cycle.length) (d : Bool) (m : Nat) (hm : m∈[1,2,3]) :
    let j := shellSlot C i d
    1000000*angle (witness C i) (site C j)+charge C g.row z j+
      ownerCost g.row.price (ownerRadius (D:=D) (ownerLabel C i))/(m:ℝ) ≤
      g.row.limit (nearFlag C z j)+(g.fee m:ℝ)/(m:ℝ) := by
  have bound := ok.cellBound (originalAssociation C single i d) hx m hm
  dsimp only [Four.localCost,originalAssociation,charge,DiskCovering.N26.Lower.Residual.Star.Six.Row.mass,Row.starRow,deepDist,
    shellRadius,nearFlag] at bound ⊢
  rw [length_sq] at bound
  have h : m=1 ∨ m=2 ∨ m=3 := by simpa using hm
  rcases h with rfl|rfl|rfl <;>
    simp only [decide_eq_true_eq,Nat.cast_one,Nat.cast_ofNat,one_mul,div_one] at bound ⊢ <;> linarith only [bound]

/-- Every support fiber of the original cover pays its own circle cost
exactly once, including a triply used owner. -/
theorem four_excludes (g : Four) (ok : FourBounds g) (nine : C.cycle.length=9) (hb : D.B=16)
    {z : Fin D.m} (single : deepSites D.center={z}) (wall : Finset.univ.image C.cycle.vertex=shellSites D.center)
    (four : (neighbors D.center z).card≤4)
    (hx : length (scaledSite D.center z)∈Set.Icc (g.row.lo:ℝ) (g.row.hi:ℝ)) : False := by
  let O := ownerLabel C
  let U := used O
  let V := repeatedOwners C
  let f := fun o : Fin D.B => ownerCost g.row.price (ownerRadius (D:=D) o)
  let fee := fun o => (g.fee (multiplicity O o):ℝ)
  let H := fun i => g.row.limit (nearFlag C z i)
  obtain ⟨prof,has,fees⟩ := four_owner_book C g nine hb
  have both (i : Fin C.cycle.length) :
      1000000*(angle (witness C i) (site C i)+angle (witness C i) (site C (finRotate _ i)))+
      (charge C g.row z i+charge C g.row z (finRotate _ i))+2*(f (O i)/(multiplicity O (O i):ℝ)) ≤
      (H i+H (finRotate _ i))+2*(fee (O i)/(multiplicity O (O i):ℝ)) := by
    have hm := has (O i) (used_mem O i)
    have l := each_four C g ok single hx i false (multiplicity O (O i)) hm
    have h := each_four C g ok single hx i true (multiplicity O (O i)) hm
    simp only [shellSlot,Bool.false_eq_true,ite_false,ite_true] at l h
    dsimp only [O,H,f,fee]
    linarith only [l,h]
  have sums := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => both i)
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,Equiv.sum_comp,split_owner_cost O f,split_owner_cost O fee] at sums
  have low := paid C g.row ok.toCircleInputs single wall hx
  change _≤(∑ o,f o)+_ at low
  have winding := endpoint_winding C
  rw [Finset.sum_add_distrib] at winding
  have shell := limit_count C g.row ok.higher nine 4 four
  norm_num1 at shell
  change (∑ i,H i)≤_ at shell
  have kk : U.card≤16 := by
    have c := Finset.card_le_card (Finset.subset_univ U)
    simpa only [Finset.card_univ,Fintype.card_fin,hb] using c
  have unused : (∑ o∈Finset.univ \ U,f o)≤(16-(U.card:ℝ))*(g.row.unused:ℝ) := by
    calc
      _ ≤ ∑ _o∈Finset.univ \ U,(g.row.unused:ℝ) := Finset.sum_le_sum (fun o _ => ok.owner _ (original_owner_range (D:=D) o))
      _ = _ := by simp [Finset.card_sdiff_of_subset (Finset.subset_univ U),hb,Nat.cast_sub kk]
  have partition := Finset.sum_sdiff (f:=f) (Finset.subset_univ U)
  let w := 1000000+g.row.price.outer+g.row.price.star+weight g.row.price.circles
  have raw : 4*(g.row.near:ℝ)+5*(g.row.far:ℝ)+(g.debit U.card V.card:ℝ)<(piLower:ℝ)*(w:ℝ) := by
    dsimp [w]
    exact_mod_cast ok.gap (U.card,V.card) prof
  have b := raw.trans_le (mul_le_mul_of_nonneg_right
    (show (piLower:ℝ)≤Real.pi by norm_num [piLower]; linarith only [Real.pi_gt_d20]) (Nat.cast_nonneg w))
  have ww : (w:ℝ)=1000000+(g.row.price.outer:ℝ)+(g.row.price.star:ℝ)+
      (g.row.price.circles.map (fun q => (q.2:ℝ))).sum := by simp [w,weight_cast]
  rw [ww] at b
  simp only [Four.debit,Rat.cast_add,Rat.cast_mul,Rat.cast_sub,Rat.cast_ofNat,Rat.cast_natCast,Rat.cast_intCast] at b
  change (∑ o∈U,fee o)=(V.card:ℝ)*(g.second:ℝ)+(9-(U.card:ℝ)-V.card)*((g.third:ℝ)-(g.second:ℝ)) at fees
  change (∑ o ∈ Finset.univ \ U,f o) + (∑ o ∈ U,f o) = ∑ o,f o at partition
  dsimp only [U] at fees unused partition b
  nlinarith only [sums,low,winding,shell,unused,partition,fees,b]

theorem four_original {R : ℝ} (D : RadialStrictVoronoiCover 26 R) (A : Frame D.center D.rho D.boundary)
    (cap : R≤workingUpper) (hm : D.m=26) (hb : D.B=16) (s9 : A.rim.size=9) :
    4<(neighbors D.center A.root.val).card := by
  obtain ⟨C⟩ := original_cycle D cap
  obtain ⟨nine,single,wall⟩ := actual_sites D A cap C hm hb s9
  have upper := deep_radius D cap single
  have eq : (Ring.Residual.B16Ring.AttachmentCosts.edge:ℝ)=5-1/workingUpper := by
    norm_num [Ring.Residual.B16Ring.AttachmentCosts.edge,DiskCovering.N26.Lower.Residual.Star.Envelope.Q,workingUpper]
  rw [←eq] at upper
  obtain ⟨j,hx⟩ := FourData.slice (length_nonneg _) upper
  by_contra! small
  exact four_excludes C (FourData.row j) (FourData.accepted j) nine hb single wall small hx

theorem four_chart {R : ℝ} (D : RadialStrictVoronoiCover 26 R) (A : Frame D.center D.rho D.boundary)
    (cap : R≤workingUpper) (hm : D.m=26) (hb : D.B=16) (s9 : A.rim.size=9)
    (ten : (DiskCovering.Geometry.CentralPatch.CentralRootBlock.originalBlock A.root).card=10)
    (full : DiskCovering.Geometry.CentralPatch.CentralRootBlock.originalBlock A.root=interiorSites D.center) :
    4<(DiskCovering.N26.Lower.B16.K9.Residual.B16Nine.TwoEars.spokeIndices (DiskCovering.N26.Lower.B16.K9.Residual.B16Nine.neighborMask (DiskCovering.N26.Lower.B16.K9.Residual.B16Nine.actualFaces A s9))).card := by
  rw [DiskCovering.N26.Lower.B16.K9.Residual.B16Nine.TwoEars.actual_degree A s9 ten full]
  exact four_original D A cap hm hb s9

end
end DiskCovering.N26.Lower.B16.K9.Radial.Residual.B16NineRadial
