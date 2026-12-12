module

public import DiskCovering.N30.Lower.B18.K10.Marked.Zero
public import DiskCovering.N30.Lower.B18.K10.Marked.Quote
meta import DiskCovering.N30.Lower.B18.K9.Shell.Zero.Turns
meta import DiskCovering.N30.Lower.B18.K10.Marked.Zero
meta import DiskCovering.N30.Lower.B18.K10.Marked.Quote

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.Bare.Ports.B18Actual.TenBarePortCorner
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.N30.Lower.Classification B16.Individual.Classification DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter Stars.B18Actual.TenStarGeometry Zero.B18Actual.TenZeroMount Ears.B18Actual.TenEarCenter
open scoped BigOperators

/-- The first link is the deep neighbor of the two actual DSS faces. Link
two is the single boundary owner shared by the two SSO faces. -/
def witness (Z : Finset (Fin 10)) (i : Fin 10) (second : Bool) : Corner :=
  ⟨shell i,![.inr (.inr second),shell (i-1),own (Marked.B18Actual.TenMarkedMesh.previous Z 10 i).val,shell (i+1)]⟩

def eligible (F : Finset Tile) (r : Tariff) (P : Finset (Fin 10)) (z : Corner) :=
  z.valid F && decide ((Marked.B18Actual.TenMarkedZero.localName z z.hub ∧ ∀i,Marked.B18Actual.TenMarkedZero.localName z (z.link i)) ∧
    Function.Injective z.row ∧ Marked.B18Actual.TenMarkedQuote.axis r P z.hub=0 ∧ Marked.B18Actual.TenMarkedQuote.axis r P (z.link 0)= -45000 ∧
    Marked.B18Actual.TenMarkedQuote.axis r P (z.link 1)=0 ∧ Marked.B18Actual.TenMarkedQuote.axis r P (z.link 2)= -50000 ∧
    Marked.B18Actual.TenMarkedQuote.axis r P (z.link 3)=0)

def tiles (z : Corner) := (Finset.univ : Finset (Fin 4)).image z.row

set_option maxRecDepth 50000 in
theorem price : K9.Shell.Zero.B18Actual.NineZeroTurns.check (-9/20) 1.344184 16 0 6.2832=true:=by native_decide

theorem four {F : Finset Tile} {r : Tariff} {P : Finset (Fin 10)} {z : Corner} (ok : eligible F r P z=true) :
    (tiles z).card=4 ∧ tiles z⊆F:=by
  obtain ⟨row,rates⟩:=Bool.and_eq_true_iff.mp ok
  obtain ⟨_,inj,_⟩:=of_decide_eq_true rates
  have bounded:=(of_decide_eq_true row).2.2
  refine ⟨by rw [tiles,Finset.card_image_of_injective _ inj];decide,?_⟩
  intro t member
  obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp member
  exact bounded i

noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (T : DiskCovering.N30.Lower.B18.K10.B18Actual.TenNecessary.Remaining M) (hb : M.diagram.B=18)
local notation "D" => M.diagram
local notation "J" => Pairs.B18Actual.TenPairChart.actual M T hb

theorem physical (F : Finset Tile) (node : Tile→M.diagram.Face) (src : ∀t∈F,(node t).val=t.image J)
    (r : Tariff) (P : Finset (Fin 10)) (z : Corner) (good : eligible F r P z=true) :
    (∑i : Fin 4,Pairs.B18Actual.TenPairGeometry.cost D (Marked.B18Actual.TenMarkedQuote.coeff M T hb r P) (node (z.row i)))≤2.621818:=by
  obtain ⟨valid,rates⟩:=Bool.and_eq_true_iff.mp good
  obtain ⟨localIds,_,hub,deep,prev,owner,next⟩:=of_decide_eq_true rates
  obtain ⟨inj,away,present⟩:=of_decide_eq_true valid
  have exactFaces (i : Fin 4) : (node (z.row i)).val={J z.hub,J (z.link i),J (z.link (i+1))}:=by
    simpa only [Zero.B18Actual.TenZeroMount.Corner.row,Finset.image_insert,Finset.image_singleton] using src _ (present i)
  have backed:=Zero.B18Actual.TenZeroCost.actual D (J z.hub) (J ∘ z.link) (node ∘ z.row)
    (fun i j eq=>inj (Marked.B18Actual.TenMarkedZero.local_inj M T hb z _ _ (localIds.2 i) (localIds.2 j) eq))
    (fun i eq=>away i (Marked.B18Actual.TenMarkedZero.local_inj M T hb z _ _ localIds.1 (localIds.2 i) eq))
    exactFaces (Marked.B18Actual.TenMarkedQuote.coeff M T hb r P) (-9/20) 1.344184 price
    (by rw [Marked.B18Actual.TenMarkedQuote.named,hub];norm_num)
    (by simp only [Function.comp_apply,Marked.B18Actual.TenMarkedQuote.named,deep];norm_num)
    (by simp only [Function.comp_apply,Marked.B18Actual.TenMarkedQuote.named,prev];norm_num)
    (by simp only [Function.comp_apply,Marked.B18Actual.TenMarkedQuote.named,owner];norm_num)
    (by simp only [Function.comp_apply,Marked.B18Actual.TenMarkedQuote.named,next];norm_num)
  norm_num only [Rat.cast_ofScientific,Function.comp_apply] at backed
  linarith only [backed]

theorem sum (F : Finset Tile) (node : Tile→M.diagram.Face) (src : ∀t∈F,(node t).val=t.image J)
    (r : Tariff) (P : Finset (Fin 10)) (z : Corner) (good : eligible F r P z=true) :
    (∑t∈tiles z,Pairs.B18Actual.TenPairGeometry.cost D (Marked.B18Actual.TenMarkedQuote.coeff M T hb r P) (node t))≤2.621818:=by
  have proofRow:=of_decide_eq_true (Bool.and_eq_true_iff.mp good).2
  have inj:Function.Injective z.row:=proofRow.2.1
  rw [tiles,Finset.sum_image (fun i _ j _ h=>inj h)]
  exact physical M T hb F node src r P z good

end
end DiskCovering.N30.Lower.B18.K10.Bare.Ports.B18Actual.TenBarePortCorner
