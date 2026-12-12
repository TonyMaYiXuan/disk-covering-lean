module

public import DiskCovering.N29.Lower.B17.Fan.CoarsePath
meta import DiskCovering.N29.Lower.B17.Fan.CoarsePath

@[expose] public section

section
namespace DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanCoarse
def verifiedCounts : Array Nat := #[0, 222, 0, 251, 0, 242, 561, 467, 152]
end DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanCoarse
end

namespace DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanCoarse
open Geometry.Basic (length)
open DiskCovering.N29.Lower.Classification Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi DiskCovering.N29.Lower.B17.B17Unit22.TipChain DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanSample DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanLedger DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanProduct DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanDual DiskCovering.N29.Lower.B17.B17Unit22.SwitchMatrix

def jointOrd := compose ordMat ordMat
def tariffs : Array (DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanProduct.Matrix 31) := #[ordMat,jmpMat,jointOrd,compose ordMat jointOrd]
def ids : Array Nat := #[2,0,3,2,3,2,1,0,0]
def cached (i : Fin 9) : DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanProduct.Matrix 31 := tariffs[ids[i.val]!]!

theorem original_tariffs (i : Fin 9) (a b : Fin 32) :
    value (cached i) a b=estimate (route.getD i.val default) a b := by fin_cases i <;> rfl

def paid (i : Fin 9) (a b : Fin 32) : Bool := decide (fee (i.val+1) b-fee i.val a≤value (cached i) a b)

def count (i : Fin 9) : Nat := ((List.finRange 32).map fun a => ((List.finRange 32).filter (paid i a)).length).sum

theorem counts_checked : verifiedCounts.toList=(List.finRange 9).map count ∧
    verifiedCounts.toList.sum=1895 ∧ 9*32^2-verifiedCounts.toList.sum=7321 := by native_decide

theorem funded_on_original {n : Nat} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {K : DiagramLabels n}
    {label : Fin 29 ↪ Fin n} {t : TurnBox 17} (L : CappedMinimum 29 n r d) (freq : Recurs d mark r K)
    (coarse : (10/49:ℝ)≤r) (cap : r≤(Root.cap:ℝ)) (order : Listed (positiveOwners d) K.2 (rimOrder label))
    (H : StrictArcFamily (rimOrder label) d t) (real : ∀ j : Fin 39,labelledTriangle label (fs word j.val)∈K.1)
    (i : Fin 9) (a b : Fin 32) (ok : paid i a b=true) : let s := route.getD i.val default
    DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanDual.band (length (scaled d label (owner s.first).val)) a →
    DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanDual.band (length (scaled d label (owner s.last).val)) b →
    (fee (i.val+1) b:ℝ)-(fee i.val a:ℝ)≤(unit:ℝ)*charge word (scaled d label) s := by
  dsimp only
  intro left right
  have members : ∀ j : Fin 9,route.getD j.val default∈steps := by native_decide
  have lower : fee (i.val+1) b-fee i.val a≤value (cached i) a b := of_decide_eq_true ok
  rw [original_tariffs] at lower
  have realLow : (fee (i.val+1) b:ℝ)-(fee i.val a:ℝ)≤(estimate (route.getD i.val default) a b:ℝ) := by exact_mod_cast lower
  exact realLow.trans (real_path L freq coarse cap order H real _ (members i) a b left right)

theorem remaining {n : Nat} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {K : DiagramLabels n}
    {label : Fin 29 ↪ Fin n} {t : TurnBox 17} (L : CappedMinimum 29 n r d) (freq : Recurs d mark r K)
    (coarse : (10/49:ℝ)≤r) (cap : r≤(Root.cap:ℝ)) (order : Listed (positiveOwners d) K.2 (rimOrder label))
    (H : StrictArcFamily (rimOrder label) d t) (real : ∀ j : Fin 39,labelledTriangle label (fs word j.val)∈K.1)
    (rest : ∀ i : Fin 9, let s := route.getD i.val default
       ∀ a b : Fin 32, paid i a b=false → band (length (scaled d label (owner s.first).val)) a →
         band (length (scaled d label (owner s.last).val)) b →
         (fee (i.val+1) b:ℝ)-(fee i.val a:ℝ)≤(unit:ℝ)*charge word (scaled d label) s) : False := by
  apply actual_contradiction L freq coarse cap H real
  intro i
  dsimp only
  intro a b left right
  cases verdict : paid i a b with
  | true => exact funded_on_original L freq coarse cap order H real i a b verdict left right
  | false => exact rest i a b verdict left right

end DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanCoarse
