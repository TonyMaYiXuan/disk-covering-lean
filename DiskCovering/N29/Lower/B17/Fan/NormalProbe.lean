module

public import DiskCovering.N29.Lower.B17.Fan.NormalWalk
meta import DiskCovering.N29.Lower.B17.Fan.NormalWalk

@[expose] public section

section
namespace DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanOrdinary
def checkedDepth : Nat := 29
def checkedNodes : Nat := 13523
def normalCounts : Array Nat := #[401, 687, 429, 755, 463, 741, 561, 702, 638]
end DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanOrdinary
end

namespace DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanOrdinary
open Geometry.Basic (length)
open DiskCovering.N29.Lower.Classification Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi DiskCovering.N29.Lower.B17.B17Unit22.SwitchMatrix DiskCovering.N29.Lower.B17.B17Unit22.TipChain DiskCovering.N29.Lower.B17.B17Unit22.TipArea DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanSample DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanLedger DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanProduct DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanDual

theorem audit : walk checkedDepth angular radial=checkedNodes ∧ checkedNodes=13523 ∧ checkedDepth=29 := by native_decide

theorem floor_of_word {n : Nat} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {K : DiagramLabels n}
    {label : Fin 29 ↪ Fin n} {t : TurnBox 17} {w : List Int} (good : DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanOuter.outerRows w=true) (L : CappedMinimum 29 n r d) (freq : Recurs d mark r K)
    (coarse : (10/49:ℝ)≤r) (cap : r≤(Root.cap:ℝ)) (order : Listed (positiveOwners d) K.2 (rimOrder label))
    (H : StrictArcFamily (rimOrder label) d t) (real : ∀ j : Fin 39,labelledTriangle label (fs w j.val)∈K.1)
    (j : Nat) (jm : j∈ordinary) : -(231/100:ℝ)≤net w (scaled d label) j := by
  obtain ⟨x,N,br,capx,Nb,positive,charge⟩ := reduction_of_word good L freq coarse cap order H real j jm
  have xt : angular.has (x/Real.pi) := ⟨by simpa [angular] using div_nonneg br.1.le Real.pi_pos.le,
      (div_le_iff₀ Real.pi_pos).mpr (by simpa [angular,div_eq_mul_inv,mul_comm] using capx)⟩
  have nt : radial.has N := by simpa [radial,FanScalar.Band.has] using Nb
  have lo := walk_sound (show walk checkedDepth angular radial≠0 by rw [audit.1,audit.2.1];decide) xt nt
  have eq : Real.pi*(x/Real.pi)=x := by field_simp
  simp only [actual,eq] at lo
  exact lo.trans charge

theorem ordinary_floor {n : Nat} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {K : DiagramLabels n}
    {label : Fin 29 ↪ Fin n} {t : TurnBox 17} (L : CappedMinimum 29 n r d) (freq : Recurs d mark r K)
    (coarse : (10/49:ℝ)≤r) (cap : r≤(Root.cap:ℝ)) (order : Listed (positiveOwners d) K.2 (rimOrder label))
    (H : StrictArcFamily (rimOrder label) d t) (real : ∀ j : Fin 39,labelledTriangle label (fs word j.val)∈K.1)
    (j : Nat) (jm : j∈ordinary) : -(231/100:ℝ)≤net word (scaled d label) j :=
  floor_of_word DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanOuter.outerRows_checked L freq coarse cap order H real j jm

def ordinaryMat : DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanProduct.Matrix 31 := Vector.ofFn fun a => Vector.ofFn fun b =>
  max (-23100000) (value DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanCoarse.ordMat a b)
def rates (j : Nat) := if j=1 then DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanCoarse.jmpMat else ordinaryMat
def twice := compose ordinaryMat ordinaryMat
def table : Array (DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanProduct.Matrix 31) := #[ordinaryMat,DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanCoarse.jmpMat,twice,compose ordinaryMat twice]
def gridMat (i : Fin 9) := table[DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanCoarse.ids[i.val]!]!

theorem prices (i : Fin 9) (a b : Fin 32) : value (gridMat i) a b=
    DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanCoarse.estimateFor rates (route.getD i.val default) a b := by fin_cases i <;> rfl

def paid (i : Fin 9) (a b : Fin 32) : Bool :=
  decide (fee (i.val+1) b-fee i.val a≤max (value (gridMat i) a b) (value DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanPort.portMatrix a b))

def rowCount (i : Fin 9) := ((List.finRange 32).map fun a => ((List.finRange 32).filter (paid i a)).length).sum

theorem counts : normalCounts.toList=(List.finRange 9).map rowCount ∧ normalCounts.toList.sum=5377 ∧
    9*32^2-normalCounts.toList.sum=3839 := by native_decide

private theorem get_ofFn {α : Type*} (f : Fin 32→α) (k : Fin 32) :
    (Vector.ofFn f).get k=f k := by
  change (Vector.ofFn f)[k.val]=f k
  exact Vector.getElem_ofFn k.isLt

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
  | false => exact rest i a b verdict left right
  | true =>
    have members : ∀ j : Fin 9,route.getD j.val default∈steps := by native_decide
    unfold paid at verdict
    have hi : (fee (i.val+1) b:ℝ)-(fee i.val a:ℝ)≤
        max (value (gridMat i) a b:ℝ) (value DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanPort.portMatrix a b:ℝ) := by exact_mod_cast of_decide_eq_true verdict
    apply hi.trans;apply max_le
    · rw [prices]
      apply DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanCoarse.weighted_path L freq coarse cap order H real rates _ _ (members i) a b left right
      intro j good x y hx hy
      have cheap := (DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanCoarse.tariff_le j x y).trans (mul_le_mul_of_nonneg_left
          (DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanCoarse.physical_edge L freq cap order H real x y good hx hy) (by norm_num [unit]))
      by_cases jump : j=1
      · simpa [rates,DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanCoarse.tariff,jump] using cheap
      · have ord := (List.mem_cons.mp good).resolve_left jump
        have special := mul_le_mul_of_nonneg_left (ordinary_floor L freq coarse cap order H real j ord)
          (show 0≤(unit:ℝ) by norm_num [unit])
        simp only [DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanCoarse.tariff,ite_eq_right jump] at cheap
        have same : value ordinaryMat x y=max (-23100000) (value DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanCoarse.ordMat x y) := by
          unfold ordinaryMat value
          rw [get_ofFn,get_ofFn]
        rw [rates,ite_eq_right jump,same,Int.cast_max]
        refine max_le ?_ cheap
        norm_num [unit] at special ⊢
        linarith only [special]
    · exact DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanPort.same_shell_bound L freq coarse cap order H real _ (members i) a b left right

end DiskCovering.N29.Lower.B17.Fan.B17Unit22.FanOrdinary
