module

public import DiskCovering.N30.Lower.B17.Curvature.CurvaturePhysical
meta import DiskCovering.N30.Lower.B17.Curvature.CurvatureOwners
meta import DiskCovering.N30.Lower.B17.Curvature.CurvaturePhysical

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Curvature.CurvatureMass
open FullStars.FullStarRates FullStars.FullStarPolygon DiskCovering.N30.Lower.B17.Curvature.CurvatureOwners
open scoped BigOperators

def unit (k:Key):ℚ:=((Faces.CurvatureFaceBank.credit.getD k.val 0:ℤ):ℚ)/FullStars.Faces.FullFaceGrid.den
def deviation (k:Key):ℤ:=(degree k:ℤ)-6
def energy (K:Fin 13→Key):ℤ:=∑i,deviation (K i)^2
def basePrices (kind:Fin 3):ℚ:=price kind 0-unit 0
def tileBase:ℚ:=13*(Faces.CurvatureFaceBank.coreMaximum:ℚ)/FullStars.Faces.FullFaceGrid.den+
  11*(Faces.CurvatureFaceBank.rimMaximum:ℚ)/FullStars.Faces.FullFaceGrid.den+11*(rate.span:ℚ)/100000
def boundaryBase:ℚ:=13*basePrices 0+2*basePrices 1+basePrices 2
def shared:ℚ:=tileBase+boundaryBase

theorem single_credit:∀k:Key,k.val<9→
    (degree k:ℚ)*unit k+((3:ℚ)/50)*(deviation k:ℚ)^2-
    (1543/50000:ℚ)*(deviation k:ℚ)≤FullStars.FullStarZero.lowerQ (Fee rate k):=by native_decide

theorem edge_credit:∀(i:Fin 3) (k:Key),k.val<9→price i k=basePrices i+unit k:=by native_decide

private theorem parity_credit:∀k:Key,deviation k^2=
    2*((deviation k^2-deviation k)/2)+deviation k:=by native_decide

private theorem strict_margin:shared<
    FullStars.FullStarZero.lowerQ (rate.turn+rate.flux)+(3/50:ℚ)*23+1543/50000:=by native_decide

/-- Sum the 13 full stars before using parity. Each credit belongs to a single original
vertex and is charged once for every incident actual Voronoi face. -/
theorem at_most (K:Fin 13→Key) (range:∀i,(K i).val<9)
    (turn:∑i,deviation (K i)= -1)
    (budget:FullStars.FullStarZero.lowerQ (rate.turn+rate.flux)+∑i,FullStars.FullStarZero.lowerQ (Fee rate (K i))≤
      shared+∑i,(degree (K i):ℚ)*unit (K i)):energy K≤21:=by
  have creditSum:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>single_credit (K i) (range i))
  have H:(∑i:Fin 13,(deviation (K i):ℚ))= -1:=by exact_mod_cast turn
  have E:(energy K:ℚ)=∑i,(deviation (K i):ℚ)^2:=by simp only [energy,Int.cast_sum,Int.cast_pow]
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.mul_sum,H,←E] at creditSum
  have small:(energy K:ℚ)<23:=by linarith only [budget,creditSum,strict_margin]
  have bound:energy K<23:=by exact_mod_cast small
  have odd:energy K=2*(∑i,(deviation (K i)^2-deviation (K i))/2)-1:=by
    unfold energy
    calc
      _ = ∑i,(2*((deviation (K i)^2-deviation (K i))/2)+deviation (K i)) :=
        Finset.sum_congr rfl fun i _=>parity_credit (K i)
      _ = _ := by rw [Finset.sum_add_distrib,←Finset.mul_sum,turn];ring
  omega

end DiskCovering.N30.Lower.B17.Curvature.CurvatureMass
