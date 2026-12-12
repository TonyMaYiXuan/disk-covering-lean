module

public import DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineTariff
import DiskCovering.N30.Lower.B17.Leaves.K10.OrderedSchur

@[expose] public section

namespace DiskCovering.N30.Lower.B17.Leaves.K10.LeafTenTariff
open Geometry.Basic (length)

open K9.LeafNineTariff Classification.UnifiedKernels.HermitianBudget Energy.Schur.Exact.HermitianSchur

@[no_expose] def accepts (s : Source) (p : Price) : Bool :=
  let rows := p.rows s
  decide (p.rods.length = s.edges.length ∧ p.pins.length = 17) &&
    ((signs rows && decide (fee U rows < DiskCovering.N30.Lower.B17.FourDeep.anchorFloor)) &&
      DiskCovering.N30.Lower.B17.Leaves.K10.LeafTenOrderedSchur.check (charged rows ++ scale (-1) objective))

@[no_expose] def receipts (prices : Array Price) : List ℕ→List Source→Bool
  | [],[] => true
  | i::is,s::ss => (prices[i]?.any (accepts s)) && receipts prices is ss
  | _,_ => false

theorem lookup {prices : Array Price} {ids : List ℕ} {sources : List Source} (ok : receipts prices ids sources=true)
    {s : Source} (mem : s∈sources) : ∃p,accepts s p = true := by
  induction ids generalizing sources with
  | nil =>
    cases sources <;> simp_all [receipts]
  | cons i is ih =>
    cases sources with
    | nil => simp at mem
    | cons head tail =>
      have h:=Bool.and_eq_true_iff.mp ok
      rcases List.mem_cons.mp mem with e|e
      · subst s
        cases atIdx : prices[i]? with
        | none => simp [atIdx] at h
        | some p => exact ⟨p,by simpa only [atIdx,Option.any_some] using h.1⟩
      · exact ih h.2 e

noncomputable section

theorem eliminates {s : Source} (p : Price) (h : accepts s p = true) (M : Mount s) : False := by
  obtain ⟨lengths, positive⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨_, pins⟩ := (of_decide_eq_true lengths :
    p.rods.length = s.edges.length ∧ p.pins.length = 17)
  obtain ⟨legalBudget, matrix⟩ := Bool.and_eq_true_iff.mp positive
  obtain ⟨legal, budget⟩ := Bool.and_eq_true_iff.mp legalBudget
  have psd := DiskCovering.N30.Lower.B17.Leaves.K10.LeafTenOrderedSchur.sound _ matrix M.point
  rw [eval_append, eval_scale] at psd
  norm_num only [Rat.cast_neg, Rat.cast_one, neg_one_mul] at psd
  have strict : (fee U (p.rows s) : ℝ) < (DiskCovering.N30.Lower.B17.FourDeep.anchorFloor : ℝ) := by
    exact_mod_cast (of_decide_eq_true (by exact budget) :
      fee U (p.rows s) < DiskCovering.N30.Lower.B17.FourDeep.anchorFloor)
  have floor := M.floor
  have upper := charged_le_fee U M.point (p.rows s) legal ?_
  · linarith only [psd, upper, floor, strict]
  · intro r mem
    rw [K9.LeafNineTariff.Price.rows] at mem
    rcases List.mem_append.mp mem with upper|singleton
    · rcases List.mem_append.mp upper with rod|pin
      · obtain ⟨⟨e,w⟩,hit,rfl⟩:=List.mem_map.mp rod
        have bound:=M.rods e (List.of_mem_zip hit).1
        simp [Realizes, rodRow, Classification.UnifiedKernels.HermitianBudget.Row.ceiling, eval, Energy.Schur.Exact.HermitianSchur.Atom.eval, bound]
      · obtain ⟨⟨d,i⟩,hit,rfl⟩:=List.mem_map.mp pin
        apply pin_at_unit
        exact M.pins i (by simpa only [←pins] using (List.mem_zipIdx' hit).1)
    · have eq:=List.mem_singleton.mp singleton
      subst r
      simpa [Realizes, Classification.UnifiedKernels.HermitianBudget.Row.ceiling] using M.area

end
end DiskCovering.N30.Lower.B17.Leaves.K10.LeafTenTariff
