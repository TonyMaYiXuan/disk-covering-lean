module

public import DiskCovering.N30.Lower.Classification.B17Profile.Ten.ChordPrices
public import DiskCovering.N30.Lower.Classification.B17Profile.Path.Exclusion

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.B17Profile.Ten.SeventeenProfile.ChordPrices
open DiskCovering.N30.Lower.Classification.B17Profile.SeventeenProfile (chordCapacity chord_of_pair flux layer one_face physical sector)
open Root (radius_lt_upperRadius upperRadius upperRadiusQ)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)

open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.N30.Lower.Classification.BoundaryFacePrices Outer.SeventeenProfile DiskCovering.N30.Lower.B16.StarFaceGeometry
open scoped BigOperators Classical
noncomputable section

variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)

def centralBill (f : D.Face) := area f upperRadius+0.234*sector D (deepSites D.center) f
def collarBill (f : D.Face) := area f upperRadius-0.55*sector D (Finset.univ\Q D) f

def InnerBudget : Prop :=
  (∑ f∈layer D (Q D) 3,centralBill D f)+(∑ f∈layer D (Q D) 2,collarBill D f)≤
    6*2.278+2*2.052+2*0.780+2*1.5555+2*(0.234*Real.pi+1.065)

private theorem outside_charge (hn : D.m=29) (hb : D.B=17) (none : ears D=0) (hU : D.rho<upperRadius) :
    (∑ f∈layer D (Q D) 1,(area f upperRadius+0.55*sector D (Q D) f))+8.1*(2*Real.pi)≤
      DiskCovering.N30.Lower.Classification.OwnerAreaBudget.flux D/(2*upperRadius^2)+17*1.833 := by
  have U : 0<upperRadius:=by norm_num [upperRadius,upperRadiusQ]
  have single:=DiskCovering.N30.Lower.Classification.B17Profile.SeventeenProfile.TipPrice.singles_of_empty D hn hb none hU
  have price:=Switch.SeventeenProfile.boundary_price_at D tariff (by norm_num [tariff]) (by norm_num [tariff]) accepted hU
  have hbR : (D.B:ℝ)=17:=by exact_mod_cast hb
  rw [hbR] at price
  have g (i : Fin D.B) : area (face D i) upperRadius+0.55*sector D (Q D) (face D i)≤
      chordCapacity 0.55 (Switch.SeventeenProfile.chord D i) := by
    have mem : face D i∈layer D (Q D) 1:=single ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)
    obtain ⟨a,b,ne⟩:=boundary_labels D i
    have H:=one_face D 0.55 U hU.le mem
    rw [chord_of_pair D (Finset.mem_filter.mp mem).2 ne a b (out D _) (out D _) upperRadius] at H
    exact H
  rw [←single,Finset.sum_image (DiskCovering.N30.Lower.Classification.ThreeEdge.no_ears_injective D none).injOn]
  have all:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>g i)
  norm_num [tariff] at price
  linarith only [price,all]

variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))

/-- The 17 original SOO sectors and the two complete deep angle sums cancel the
opposite sectors on these very same 22 interior and collar faces. -/
theorem overspent (hn : M.diagram.m=29) (hb : M.diagram.B=17) (size : P.size=10)
    (charges : InnerBudget M.diagram) : False := by
  let D:=M.diagram
  let hU:=D.rho_lt.trans radius_lt_upperRadius
  have whole:=(physical M hn hb).1
  obtain ⟨T,nine|ten⟩:=Outer.SeventeenProfile.classified M hn hb
  · have eq:=T.size_eq_shell_card.trans P.size_eq_shell_card.symm
    have sz:=nine.1; omega
  have empty : layer D (Q D) 0=∅:=Finset.card_eq_zero.mp ten.2.2.1
  have two:=ten.2.1
  have outer:=outside_charge D hn hb ten.2.2.1 hU
  have scale:=Outer.SeventeenProfile.layers D (fun f=>area f upperRadius)
  rw [empty,Finset.sum_empty,zero_add,Outer.SeventeenProfile.total] at scale
  have turns:=flux M P whole
  dsimp only at turns
  rw [whole] at turns
  have deep:=Path.SeventeenProfile.full_deep_angles D
  rw [two] at deep
  dsimp only [InnerBudget,centralBill,collarBill] at charges
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum] at charges outer
  norm_num only [Nat.cast_ofNat] at deep
  linarith only [charges,outer,scale,turns,deep,strict]

end
end DiskCovering.N30.Lower.Classification.B17Profile.Ten.SeventeenProfile.ChordPrices
