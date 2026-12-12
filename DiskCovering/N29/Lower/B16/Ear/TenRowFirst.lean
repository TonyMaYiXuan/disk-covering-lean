module

public import DiskCovering.N29.Lower.B16.Ear.QuietDeficit
meta import DiskCovering.N29.Lower.B16.Ear.QuietDeficit

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Ten.Census.Curve
open Exact.Interval Geometry.Circle.HarmonicCapTree
noncomputable section
theorem row0 : run (table 0) (domain 0) 24=true:=by native_decide
end
end DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Ten.Census.Curve
namespace DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Ten.Census.Supply

def passes (r : Row) :=
  decide (∀ W : Finset (Fin 3),(24264/1000:ℚ)<rowPrice r.closed r.p r.n r.w W)

/-- Canonical real path-count row: 2, 2, 6 DSSs, each with its actual mate. -/
theorem source_first :
    let r : Row:=⟨false,0,0,0,2,2,6,2,2,6⟩
    rowPrice r.closed r.p r.n r.w {0}=(2364241/100000:ℚ) ∧ passes r=false := by native_decide

end DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Ten.Census.Supply
namespace DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Ten.Census.Curve
open Exact.Interval Geometry.Circle.HarmonicCapTree
noncomputable section
theorem row1 : run (table 1) (domain 1) 24=true:=by native_decide
theorem row2 : run (table 2) (domain 2) 24=true:=by native_decide
theorem row3 : run (table 3) (domain 3) 24=true:=by native_decide

theorem charges {x : ℝ} (non : 0≤x) (top : x≤Real.pi) :
    Real.sin x+Real.sin (2*x)/2+5*x/8≤20342/10000 ∧
    Real.sin x+Real.sin (2*x)/2+5*(Real.pi-x)/8≤26811/10000 ∧
    (x≤Real.pi/2 → 2*Real.sin x+Real.sin (2*x)+(5/8-16/25)*x≤25825/10000 ∧
      2*Real.sin x-(5/8+16/25)*x+5*Real.pi/8≤25825/10000) := by
  have piR : Real.pi≤(piUp:ℝ):=by norm_num [piUp];linarith only [Real.pi_lt_d6]
  have all (j : Fin 4) (ok : run (table j) (domain j) 24=true)
      (r : x≤(if j.val<2 then (piUp:ℝ) else piUp/2)) : curve (table j) x≤(table j).u :=
    sound 24 ok ⟨by simpa [domain] using non,by by_cases small : j.val<2 <;> simpa [domain,small] using r⟩
  have plain:=all 0 row0 (by simpa using top.trans piR)
  have two:=all 1 row1 (by simpa using top.trans piR)
  norm_num [curve,table,piUp] at plain two piR
  refine ⟨by linarith only [plain],by linarith only [two,piR],?_⟩
  intro hh;have small : x≤(piUp:ℝ)/2:=by norm_num [piUp];linarith only [hh,piR]
  have ac:=all 2 row2 (by simpa using small);have ob:=all 3 row3 (by simpa using small)
  norm_num [table,curve,piUp] at ac ob
  exact ⟨by linarith only [ac],by linarith only [ob,piR]⟩
end
end DiskCovering.N29.Lower.B16.Ear.Classification.SixteenSingleEar.Ten.Census.Curve
