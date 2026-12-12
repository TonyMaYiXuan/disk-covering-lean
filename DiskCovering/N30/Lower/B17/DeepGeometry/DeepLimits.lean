module

public import DiskCovering.N30.Lower.B17.Mothers.OneEarFloor
public import DiskCovering.N30.Lower.Classification.B17Profile.TipPrice
public import DiskCovering.N30.Lower.Classification.Quadrilateral.FourStars
public import DiskCovering.N30.Lower.Classification.B17Profile.Ten.ChordPrices
public import DiskCovering.N30.Lower.B17.Ears.Two.DoubleEars
public import DiskCovering.N30.Lower.B17.Whole.Eleven.ElevenInstall
meta import DiskCovering.N30.Lower.B17.Mothers.OneEarFloor
meta import DiskCovering.N30.Lower.Classification.B17Profile.TipPrice
meta import DiskCovering.N30.Lower.Classification.Quadrilateral.FourStars
meta import DiskCovering.N30.Lower.Classification.B17Profile.Ten.ChordPrices
meta import DiskCovering.N30.Lower.B17.Ears.Two.DoubleEars
meta import DiskCovering.N30.Lower.B17.Whole.Eleven.ElevenInstall

@[expose] public section

namespace DiskCovering.N30.Lower.B17.DeepGeometry.DeepLimits.Zero
open Root (radius radius_lt_upperRadius upperRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.ShortCaps Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile B18.TwoEars
open DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralRootBlock B16.StarFaceGeometry Classification.BoundaryFacePrices
open scoped BigOperators
noncomputable section

def tariff : Classification.B17Profile.Switch.SeventeenProfile.Tariff:=⟨7.96,1.7715,0.54⟩

theorem regular_checked : Classification.B17Profile.Switch.SeventeenProfile.checkAt (fine:=true) (t:=tariff) 30 true ⟨0,32768,0,32768⟩=true:=by native_decide

variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)

theorem boundary (D : RadialStrictVoronoiCover n Root.radius) (hm : D.m≤30) (hb : D.B=17) (empty : ears D=0) :
    7.96*(2*Real.pi)-17*1.7715+(∑ f∈layer D (Q D) 1,dueAt D 0.54 f)+
    (∑ f∈layer D (Q D) 0,area f upperRadius)≤∑ f : D.Face,area f upperRadius:=by
  let hU:=D.rho_lt.trans radius_lt_upperRadius
  have single:=Classification.B17Profile.SeventeenProfile.TipPrice.singles_of_no_ear D hm hb empty hU
  have h (i : Fin D.B) : 7.96*edgeTurn D i-1.7715≤edgeCross D i/(2*upperRadius^2)-dueAt D 0.54 (face D i):=by
    have mem : face D i∈layer D (Q D) 1:=single ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)
    obtain ⟨a,b,ne⟩:=boundary_labels D i
    rw [dueAt,chord_of_pair D (Finset.mem_filter.mp mem).2 ne a b (out D _) (out D _) upperRadius]
    have pair:=Classification.B17Profile.Switch.SeventeenProfile.affine_at_check true tariff (by norm_num [tariff]) (by norm_num [tariff]) regular_checked (Classification.B17Profile.Switch.SeventeenProfile.physical D i hU).some
    simpa only [tariff,Rat.cast_ofScientific,edgeTurn,edgeCross,Classification.B17Profile.Switch.SeventeenProfile.chord] using pair
  have all:=Finset.sum_le_sum (s:=Finset.univ) fun i _=>h i
  have hB : (D.B : ℝ) = 17 := by exact_mod_cast hb
  rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,full_turns,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,hB,←Finset.sum_div] at all
  rw [←single,Finset.sum_image (Classification.ThreeEdge.no_ears_injective D empty).injOn,
    show layer D (Q D) 0=∅ from Finset.card_eq_zero.mp empty,Finset.sum_empty,Classification.B17Profile.Outer.SeventeenProfile.total]
  have hflux : (∑ i : Fin D.B, edgeCross D i) = Classification.OwnerAreaBudget.flux D := by
    simp only [edgeCross, Classification.OwnerAreaBudget.flux]
  rw [hflux] at all
  norm_num only [Nat.cast_ofNat, Rat.cast_ofScientific] at all ⊢
  linarith only [all]

end
end DiskCovering.N30.Lower.B17.DeepGeometry.DeepLimits.Zero

namespace DiskCovering.N30.Lower.B17.DeepGeometry.DeepLimits
open Root (radius_lt_upperRadius upperRadius upperRadiusQ)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)

open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile B18.TwoEars
open DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralBarrier B16.StarFaceGeometry B16.TwoFiveStars
open DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open scoped BigOperators
noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))

private theorem collar_support (x : ℝ) (hx : x∈Set.Icc 0 Real.pi) :
    B16.StarAngleSupport.faceSupport x-0.54*x≤0.7882:=by
  have h:=Classification.B17Profile.Ten.SeventeenProfile.ChordPrices.scalar (q:=-0.54) (C:=0.7882) (s:=-0.54) (cap:=0.7882)
    (by norm_num) (by norm_num) (by native_decide) hx
  linarith only [h]

theorem limits (hm : M.diagram.m=30) (hb : M.diagram.B=17)
    (whole : originalBlock M.root=Q M.diagram) (shape : Classification.OriginalShape.Shape M P)
    (size : P.size=10 ∨ P.size=11) :
    (ears M.diagram=0 → coreTax M.diagram < (if P.size=10 then 2.778 else 2.267)) ∧
    (ears M.diagram=1 → coreTax M.diagram < (if P.size=10 then 1.727 else 1.250)):=by
  let D:=M.diagram
  have hU:=D.rho_lt.trans radius_lt_upperRadius
  have parts:=owner_partition M.diagram
  have hQ : (Q D).card = 13 := by
    change (interiorSites M.diagram.center).card = 13
    omega
  have block : (originalBlock M.root).card=13:=by rw [whole, hQ]
  have h:=shape.faces
  have fc : (layer D (Q D) 3).card+P.size=24:=by rw [core_card,←whole]; dsimp only [D]; omega
  have tax:=tax_area D hU
  constructor
  · intro no
    have pay:=Zero.boundary D hm.le hb no
    have ann:=annulus_at M 0.54 0.7882 collar_support (by norm_num [upperRadius,upperRadiusQ] : 0<upperRadius) hU.le P whole
    dsimp only at ann
    have hl1 : layer M.diagram (originalBlock M.root) 1 = layer D (Q D) 1 := by rw [whole]
    have hl2 : layer M.diagram (originalBlock M.root) 2 = layer D (Q D) 2 := by rw [whole]
    have hnc : ∀ f, normalizedChord M.diagram upperRadius (originalBlock M.root) f = normalizedChord D upperRadius (Q D) f :=
      fun f => by rw [whole]
    simp only [hl1,hl2,hnc] at ann
    change _≤(∑f∈layer D (Q D) 1,dueAt D 0.54 f)+(P.size:ℝ)*0.7882-0.54*(2*Real.pi) at ann
    rcases size with sz|sz <;> rw [sz] at fc ann ⊢ <;>
      first | rw [show (layer D (Q D) 3).card=14 by omega] at tax | rw [show (layer D (Q D) 3).card=13 by omega] at tax
    all_goals
      norm_num at ann tax ⊢
      linarith only [ann,tax,pay,layers D (fun f=>area f upperRadius),Real.pi_gt_d6]
  · intro one
    have budget:=Mothers.OneEar.core_floor M P hm.le hb one whole
    rcases size with sz|sz <;> rw [sz] at fc budget ⊢ <;>
      first | rw [show (layer D (Q D) 3).card=14 by omega] at tax | rw [show (layer D (Q D) 3).card=13 by omega] at tax
    all_goals
      norm_num at budget tax ⊢
      linarith only [budget,tax]

variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
local notation "credit" => Classification.B16.Individual.StarPayments.credit

/-- Separate original deep stars pay disjoint normalized face deficits. -/
theorem separate {x y : Fin D.m} (dx : x∈deepSites D.center) (dy : y∈deepSites D.center)
    (ne : x≠y) (nonedge : ¬VoronoiAdjacent D.center x y) :
    ((credit (neighbors D.center x).card:ℝ)+(credit (neighbors D.center y).card:ℝ))/1000≤coreTax D:=by
  let F:=layer D (Q D) 3
  have subset (z : Fin D.m) (hz : z∈deepSites D.center) : B16.StarFaceGeometry.star D.center z⊆F:=
    fun f hf=>at_deep D hz ((mem_star f z).mp hf)
  have dis : Disjoint (B16.StarFaceGeometry.star D.center x) (B16.StarFaceGeometry.star D.center y):=by
    apply Finset.disjoint_left.mpr
    exact fun f a b=>nonedge (Classification.NineShellEars.face_adjacent D f ne ((mem_star f x).mp a) ((mem_star f y).mp b))
  have all:=Finset.sum_le_sum_of_subset_of_nonneg (f:=tax D.rho)
    (Finset.union_subset (subset x dx) (subset y dy)) (fun f _ _=>tax_nonneg D.normalizedCover (Classification.OwnerAreaBudget.positive_radius D) f)
  rw [Finset.sum_union dis] at all
  change _≤coreTax D at all
  have xpay:=Classification.B16.Individual.StarPayments.star_credit D (mem_interiorSites.mp (Finset.mem_sdiff.mp dx).1)
  have ypay:=Classification.B16.Individual.StarPayments.star_credit D (mem_interiorSites.mp (Finset.mem_sdiff.mp dy).1)
  linarith only [xpay,ypay,all]

structure Constraints (k : ℕ) : Prop where
  zero_limit : ears D=0 → k=11 → ∀ z∈deepSites D.center,(neighbors D.center z).card≤9
  one_limit : ears D=1 → ∀ z∈deepSites D.center,(neighbors D.center z).card≤ if k=11 then 8 else 9
  one_four : ears D=1 → ((deepSites D.center).filter fun z=>(neighbors D.center z).card=4).card≤1

private theorem nine_of_tax (small : coreTax D<2.356) {z : Fin D.m} (hz : z∈deepSites D.center) :
    (neighbors D.center z).card≤9:=by
  let k:=(neighbors D.center z).card
  by_contra! high
  have big : 10≤k:=by omega
  have gen : ∀ m : ℕ, 10≤m → Classification.B16.Individual.StarPayments.credit m=2356:=fun m hm'=>by
    unfold Classification.B16.Individual.StarPayments.credit;split <;> first | omega | simp [hm']
  have eq : credit k=2356:=gen k big
  have paid:=star_le_core D hz
  change (credit k:ℝ)/1000≤coreTax D at paid
  rw [eq] at paid
  norm_num at paid
  linarith only [paid,small]

theorem physical (hm : M.diagram.m=30) (hb : M.diagram.B=17)
    (whole : originalBlock M.root=Q M.diagram) (shape : Classification.OriginalShape.Shape M P)
    (sz : P.size=10 ∨ P.size=11) : Constraints M.diagram P.size:=by
  let D:=M.diagram
  obtain ⟨zero,one⟩:=limits M P hm hb whole shape sz
  constructor
  · intro empty eleven z hz
    have H:=zero empty
    rw [ite_eq_right (by omega)] at H
    exact nine_of_tax D (by linarith only [H]) hz
  · intro oneEar z hz
    have H:=one oneEar
    have small : coreTax D<2.356:=by split at H <;> linarith only [H]
    have nine:=nine_of_tax D small hz
    split
    next eleven=>
      rw [ite_eq_right (by omega)] at H
      by_contra! lo
      have eq : (neighbors D.center z).card=9:=by change 8 < (neighbors D.center z).card at lo; omega
      have paid:=star_le_core D hz
      rw [eq] at paid;norm_num [Classification.B16.Individual.StarPayments.credit] at paid
      linarith only [H,paid]
    next=>exact nine
  · intro oneEar
    have H:=one oneEar
    have small : coreTax D<1.932:=by split at H <;> linarith only [H]
    apply Finset.card_le_one.mpr
    intro x hx y hy
    by_contra ne
    obtain ⟨dx,kx⟩:=Finset.mem_filter.mp hx
    obtain ⟨dy,ky⟩:=Finset.mem_filter.mp hy
    have nonedge:=Classification.Quadrilateral.no_adjacent_four M (Finset.mem_sdiff.mp dx).1 (Finset.mem_sdiff.mp dy).1 kx ky
    have paid:=separate D dx dy ne nonedge
    rw [kx,ky] at paid
    norm_num [Classification.B16.Individual.StarPayments.credit] at paid
    linarith only [paid,small]

end
end DiskCovering.N30.Lower.B17.DeepGeometry.DeepLimits

namespace DiskCovering.N30.Lower.B17.DeepGeometry.DeepLimits
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)

open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.Outer.SeventeenProfile DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open Whole.Eleven.ElevenGraph Whole.Eleven.ElevenCatalog
/-- The degree restriction of the finite census follows from the original zero- or one-ear
area account. All thirteen named central faces therefore have actual witnesses. -/
theorem eleven_chart {ρ : ℝ} (M : StrictModel ρ)
    (P : Data M.diagram.center (originalBlock M.root)) (hk : P.size=11)
    (hm : M.diagram.m=30) (hb : M.diagram.B=17) (whole : originalBlock M.root=Q M.diagram)
    (S : Classification.OriginalShape.Shape M P) :
    ∃ (two : (deepSites M.diagram.center).card=2) (a : Fin P.size) (p : Placement),
      let C:=rebase P a
      Placed (g M C hk two) p ∧
      (triangles (base p.model)).image (Finset.image (name M C hk two p))=
        DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets M.diagram.center (Q M.diagram) := by
  have emp : Classification.ShortCaps.annex M=∅ := by
    have hsub : Q M.diagram ⊆ M.diagram.interiorSites := whole ▸ originalBlock_subset M.root
    have hp := owner_partition M.diagram
    have hc : M.diagram.interiorSites.card = M.diagram.m - M.diagram.B := by
      simp [DiskCovering.Geometry.Radial.RadialStrictVoronoiCover.interiorSites, M.diagram.boundary_count, Finset.card_sdiff]
    have heq : Q M.diagram = M.diagram.interiorSites := by
      have hp' : M.diagram.B + (Q M.diagram).card = M.diagram.m := hp
      exact Finset.eq_of_subset_of_card_le hsub (by omega)
    simp [Classification.ShortCaps.annex, whole, heq]
  have count := S.total
  rw [hb,hk,emp,Finset.card_empty] at count
  have two : (deepSites M.diagram.center).card=2 := by omega
  have restrict := physical M P hm hb whole S (Or.inr hk)
  have few := Ears.Two.DoubleEars.eleven_no_two M P whole hm hb hk S
  have limit (v) (hz : v∈deepSites M.diagram.center) : (neighbors M.diagram.center v).card≤9 := by
    rcases (show ears M.diagram=0 ∨ ears M.diagram=1 by omega) with zero|one
    · exact restrict.zero_limit zero hk v hz
    · have b:=restrict.one_limit one v hz
      rw [ite_eq_left hk] at b
      omega
  exact ⟨two,actual_installation M P hk two hm hb whole limit⟩

end DiskCovering.N30.Lower.B17.DeepGeometry.DeepLimits
