module

public import DiskCovering.N30.Lower.B15.Annulus.Catalog
public import DiskCovering.N30.Lower.B15.HighDeep.Catalog
meta import DiskCovering.N30.Lower.B15.Annulus.Catalog
meta import DiskCovering.N30.Lower.B15.HighDeep.Catalog

@[expose] public section

namespace DiskCovering.N30.Lower.B15.PositiveCells.LooseRows
open Geometry.Basic (length sqNorm)
open DiskCovering.N30.Lower.B15.Annulus
open B16.Individual.Hermitian
open scoped BigOperators

def remaining (w : List ℕ) : ℕ :=
  if full w then 28-w.length else 43-(w.sum+w.length-1)

def triangleLimit : ℚ := 12990382/10^7
def outerLimit : ℚ := 43*triangleLimit
def cutLimit (w : List ℕ) : ℚ := remaining w*triangleLimit

def affordable (r : Row) : Bool :=
  decide (radiusCap^2*((r.rods.map (fun e => (e.weight : ℚ))).sum/4 +
      outerLimit*r.outerPrice+cutLimit r.word*r.cutPrice)+(r.diag.sum : ℚ)<(den : ℚ)*floorArea)

/-- Only original prices and the two charges are tested here. The positive
integer Gram witnesses were accepted and stored in the original tables. -/
theorem high_affordable : ∀ i : Fin 99, affordable (DiskCovering.N30.Lower.B15.HighDeep.entry i).physical=true := by
  native_decide

theorem annulus_affordable : ∀ i : Fin 176, affordable (DiskCovering.N30.Lower.B15.Annulus.entry i)=true := by
  native_decide

noncomputable section

theorem exclude (r : Row) (check : checkRow r=true) (paid : affordable r=true)
    (z : Site→Point) (rods : ∀ e∈r.rods,e.cost z≤(radiusCap:ℝ)^2)
    (pins : ∀ j∈r.diag.zipIdx,sqNorm (z (site j.2))=1)
    (outer : area outerCycle z≤(outerLimit:ℝ)*(radiusCap:ℝ)^2)
    (cut : area (cutCycle r.word) z≤(cutLimit r.word:ℝ)*(radiusCap:ℝ)^2)
    (floor : (floorArea:ℝ)≤area anchorCycle z) : False := by
  obtain ⟨hd,hg⟩:=Bool.and_eq_true_iff.mp check
  obtain ⟨_,_,_,_,_,_,hpos,_⟩:=of_decide_eq_true hd
  have hp:=physical_nonneg_schur 1024 r.system hg z
  simp only [Annulus.Row.system,List.map_append,List.sum_append,area_sum,anchor_sum r z pins] at hp
  have hr:=weighted_le r.rods z ((radiusCap:ℝ)^2) (fun e he=>
    ⟨of_decide_eq_true (List.all_eq_true.mp hpos e he),rods e he⟩)
  have rat := of_decide_eq_true paid
  have hb : (radiusCap:ℝ)^2*((r.rods.map (fun e=>(e.weight:ℝ))).sum/4+
      (outerLimit:ℝ)*r.outerPrice+(cutLimit r.word:ℝ)*r.cutPrice)+(r.diag.sum:ℝ)<(den:ℝ)*(floorArea:ℝ) := by
    have lifted := (Rat.cast_lt (K := ℝ)).mpr rat
    push_cast at lifted ⊢
    simpa only [List.map_map, Function.comp_def, Rat.cast_intCast] using lifted
  push_cast at hp
  have ho:=mul_le_mul_of_nonneg_left outer (by positivity : 0≤(r.outerPrice:ℝ))
  have hc:=mul_le_mul_of_nonneg_left cut (by positivity : 0≤(r.cutPrice:ℝ))
  norm_num [den] at hp hb
  nlinarith only [hp,hr,hb,ho,hc,floor]

end
end DiskCovering.N30.Lower.B15.PositiveCells.LooseRows
