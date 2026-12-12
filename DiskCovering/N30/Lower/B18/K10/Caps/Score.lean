module

public import DiskCovering.N30.Lower.B18.K10.Marked.Zero
public import DiskCovering.N30.Lower.B18.K10.Necessary

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.Caps.B18Actual.TenCapScore
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.N30.Lower.Classification B16.Individual.Classification DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter Stars.B18Actual.TenStarGeometry

/-- Scores at which a four-step block or several ordinary triples change the
receiver grammar. Every cutoff is tested on the twelve central and ten rim
faces of the given disk, with all ten rim owners still separately labelled. -/
def levels (a b : Nat) : List Nat :=
  if a=2 then [9496,10384,11870,12462]
  else if a=3 ∧ (b=3 ∨ b=4) then [14244,14836,15132] else []

def lowerLimit (C : Finset Tile) (ordinary : Int) : List Nat → Int
  | []=>ordinary
  | gain::later=>if Marked.B18Actual.TenMarkedZero.paid C ∅ gain then min ordinary (gain:Int)
    else lowerLimit C ordinary later

def limit (a b : Nat) (C : Finset Tile) :=
  lowerLimit C (Degrees.B18Actual.TenDegreeData.limit a b) (levels a b)

noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (T : DiskCovering.N30.Lower.B18.K10.B18Actual.TenNecessary.Remaining M) (hb : M.diagram.B=18)
local notation "D" => M.diagram
local notation "W" => originalWord M T.P T.ten T.whole

include hb in
theorem original (hm : M.diagram.m=30) (C : Finset Tile)
    (src : C=DiskCovering.N30.Lower.B18.Caps.B18Actual.CapBalanced.originalCenter M T.P T.ten T.x T.y) :
    (Degrees.B18Actual.TenDegreeScore.score W:Int)<limit T.a T.b C:=by
  unfold limit
  have all (ls : List Nat) : (Degrees.B18Actual.TenDegreeScore.score W:Int)<lowerLimit C (Degrees.B18Actual.TenDegreeData.limit T.a T.b) ls:=by
    induction ls with
    | nil=>exact T.score_ok
    | cons k rest ih=>
      unfold lowerLimit
      split
      next checked=>
        have small:Degrees.B18Actual.TenDegreeScore.score W<k:=by
          by_contra! large
          exact Marked.B18Actual.TenMarkedZero.physical M T hb hm C src ∅ (by simp) k large checked
        exact lt_min T.score_ok (by exact_mod_cast small)
      next _=>exact ih
  exact all _

end
end DiskCovering.N30.Lower.B18.K10.Caps.B18Actual.TenCapScore
