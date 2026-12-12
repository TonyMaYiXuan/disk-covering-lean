module

public import DiskCovering.N30.Lower.B17.FullStars.FullStarLedger
public import DiskCovering.N30.Lower.B18.Caps.Quad.Ledger

@[expose] public section
namespace DiskCovering.N30.Lower.B17.FullStars.FullStarAccount
open Root (upperRadius)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open Classification.ShortCaps B16.StarFaceGeometry DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary
open B18.Caps.Quad.B18Actual.QuadLedger DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree DiskCovering.N30.Lower.B17.FullStars.FullStarLedger
open scoped Classical BigOperators
noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
local notation "D" => M.diagram

def turn (v:ℝ) (f:M.diagram.Face) : ℝ:=
  (if f∈layer D (Q D) 1 then v*sector D (Q D) f else 0)-
    (if f∈layer D (Q D) 2 then v*sector D (Finset.univ\Q D) f else 0)

include P in
theorem turns (whole:originalBlock M.root=Q D) (v:ℝ) : ∑f:M.diagram.Face,turn M v f=v*(2*Real.pi):=by
  have actual:=Classification.B17Profile.SeventeenProfile.flux M P whole
  dsimp only at actual
  rw [whole] at actual
  simp only [turn,Finset.sum_sub_distrib,←Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,
    ←Finset.mul_sum,←mul_sub,actual]

def faceCost (named : Fin 13→Fin M.diagram.m) (a u b : Fin 13→ℝ) (flux:ℝ) (f:M.diagram.Face) :=
  area f upperRadius+turn M flux f+∑v,DiskCovering.N30.Lower.B17.FullStars.FullStarLedger.line D (named v) (a v) (u v) (b v) f

def edgeCost (τ:ℝ) (i : Fin M.diagram.B) := τ*edgeTurn D i-wedge D i

include P in
/-- This is the common thirteen-star budget before local face and owner-edge tariffs are substituted.
It uses the full winding of the true owner polygon and every original triangle in the area flux. -/
theorem lower (whole:originalBlock M.root=Q D)
    (named:Fin 13→Fin M.diagram.m) (inside:∀i,named i∈Q D)
    (k:Fin 13→DiskCovering.N30.Lower.B17.FullStars.FullStarPolygon.Key)
    (deg:∀i,(neighbors M.diagram.center (named i)).card=DiskCovering.N30.Lower.B17.FullStars.FullStarPolygon.degree (k i))
    (a u b:Fin 13→ℝ) (nonneg:∀i,0≤u i)
    (side:∀i,u i*((DiskCovering.N30.Lower.B17.FullStars.FullStarPolygon.coefficient (k i):ℝ)/100000)≤b i) (flux τ:ℝ) :
    (flux+τ+∑i,a i)*(2*Real.pi)≤
      (∑f:M.diagram.Face,faceCost M named a u b flux f)+∑i,edgeCost M τ i:=by
  have star:=all_stars D named inside k deg a u b nonneg side
  simp only [faceCost,edgeCost,Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.mul_sum,
    turns M P whole,full_turns,B18.Caps.Quad.B18Actual.QuadLedger.flux]
  linarith only [star,add_mul (flux+τ) (∑i,a i) (2*Real.pi),add_mul flux τ (2*Real.pi)]

/-- A signed side transfer can be attached to any two real face charges. -/
def transfer (l r:M.diagram.Face) (c:ℝ) (f:M.diagram.Face):ℝ :=
  (if f=l then c else 0)-(if f=r then c else 0)

theorem cancel (l r:M.diagram.Face) (c:ℝ) : ∑f:M.diagram.Face,transfer M l r c f=0:=by
  simp [transfer,Finset.sum_sub_distrib]

end
end DiskCovering.N30.Lower.B17.FullStars.FullStarAccount
