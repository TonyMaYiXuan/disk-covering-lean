module

public import DiskCovering.N29.Lower.B17.VariableCycles

@[expose] public section

namespace DiskCovering.N29.Lower.B17.B17Unit22.VariableRadius
open Geometry.Basic (length_vsub_swap)
open DiskCovering.N29.Lower.Classification DiskCovering.N29.Lower.B17.B17Unit22.DeepCircle
structure Family where
  original : Nat
  legs : List (Nat×Nat)
  cycle : List Edge
  deriving Inhabited
def supports (w : List Int) (f : Family) : Bool := decide
    (∀ e∈f.legs,e∈rods faces w ∨ (e.2,e.1)∈rods faces w)
theorem restrict {w : List Int} (M : Original (rods faces w)) {f : Family} (topology : supports w f=true) :
    Nonempty (Original f.legs) := by
  refine ⟨⟨M.point,M.phase,M.winding,?_⟩⟩
  intro e mem
  rcases of_decide_eq_true topology e mem with straight|reverse
  · exact M.rodsOK e straight
  · rw [length_vsub_swap];exact M.rodsOK (e.2,e.1) reverse

theorem whole_word {n : Nat} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
    (T : Unit22Placement D) (L : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ)) (valid : DiskCovering.N29.Lower.B17.B17Unit22.SwitchMatrix.validFaces T.word=true)
    {f : Family} (topology : supports T.word f=true) (cycle : cycleTest f.legs f.cycle=true) : False := by
  obtain ⟨M⟩ := actual T L cap valid
  obtain ⟨Z⟩ := restrict M topology
  exact impossible Z f.cycle cycle
end DiskCovering.N29.Lower.B17.B17Unit22.VariableRadius
