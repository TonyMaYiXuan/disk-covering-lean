module

public import DiskCovering.N30.Lower.B18.K10.Ears.Deep
public import DiskCovering.N30.Lower.B18.K10.Ears.CenterGate

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarDeepGate
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.N30.Lower.Classification B16.Individual.Classification DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter Stars.B18Actual.TenStarGeometry DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarCenter DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarCenterRates DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarCenterGate
open scoped Classical

def maxSq (b : Nat) : ℚ:=if b=3 then (1.24:ℚ)^2 else (1.30:ℚ)^2
def books (b : Nat) : List (Tariff×Int):=if b=3 then threeShort else if b=4 then twoShort else []
def separated (C : Finset Tile) (w : Word) (b : Nat) (low : ℚ) :=
  (books b).any fun v=>v.1.owner==45000 && (marks w 1).checkAny fun zs=>
    (DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarDeep.quote C w v.1 zs v.2 (maxSq b)).any (fun c=>decide (c<low))

noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (T : DiskCovering.N30.Lower.B18.K10.B18Actual.TenNecessary.Remaining M) (hb : M.diagram.B=18)
local notation "W" => originalWord M T.P T.ten T.whole

include hb in
theorem physical (hm : M.diagram.m=30) (C : Finset Tile)
    (src : C=Caps.B18Actual.CapBalanced.originalCenter M T.P T.ten T.x T.y) (l : ℚ)
    (lower : (l:ℝ)≤ DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarCenter.inside M (9/20)) (sep : separated C W T.b l=true) :
    (maxSq T.b:ℝ)<TwoEars.Fan.Zero.sideSq M.diagram T.x T.y:=by
  by_contra! short
  obtain ⟨op,_,used⟩:=List.any_eq_true.mp sep
  obtain ⟨owner,one⟩:=Bool.and_eq_true_iff.mp used
  obtain ⟨zs,_,accepted⟩:=(Finset.checkAny_eq_true _ _).mp one
  cases cash:DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarDeep.quote C W op.1 zs op.2 (maxSq T.b) with
  | none=>simp [cash] at accepted
  | some r=>
    have exactPrice:=DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarDeep.bound M T hb hm C src op.1 zs op.2 (maxSq T.b) r short cash
    have id:op.1.owner=45000:=eq_of_beq owner
    rw [id] at exactPrice
    have total:(l:ℝ)≤(r:ℝ):=lower.trans (by convert exactPrice using 1; norm_num)
    have strict:r<l:=of_decide_eq_true (by simpa [cash] using accepted)
    exact (not_lt_of_ge total) (by exact_mod_cast strict)

include hb in
theorem original_of_books (hm : M.diagram.m=30) (one : Classification.B17Profile.Outer.SeventeenProfile.ears M.diagram=1) (C : Finset Tile)
    (src : C=Caps.B18Actual.CapBalanced.originalCenter M T.P T.ten T.x T.y)
    (plain : DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarOriginal.Book false) (marked : DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarOriginal.Book true) (hit : separated C W T.b plainBase=true) :
    (maxSq T.b:ℝ)<TwoEars.Fan.Zero.sideSq M.diagram T.x T.y:=by
  apply physical M T hb hm C src plainBase _ hit
  have outer:=DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarOuter.physical_of_books M T.P T.whole hb one plain marked
  have turn:=Stars.B18Actual.TenStarZero.lower_price 830000
  unfold plainBase DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarCenter.inside
  push_cast
  norm_num at turn
  linarith only [outer,turn]

end
end DiskCovering.N30.Lower.B18.K10.Ears.B18Actual.TenEarDeepGate
