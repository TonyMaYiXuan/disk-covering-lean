module

public import DiskCovering.N29.Lower.Residual.Bridge.RealCases
meta import DiskCovering.N29.Lower.Residual.Bridge.RealCases
import DiskCovering.N29.Lower.Residual.Bridge.RealSlices.Block000
import DiskCovering.N29.Lower.Residual.Bridge.RealSlices.Front001
import DiskCovering.N29.Lower.Residual.Bridge.RealSlices.Front002
import DiskCovering.N29.Lower.Residual.Bridge.RealSlices.Front003
import DiskCovering.N29.Lower.Residual.Bridge.RealSlices.Front004
import DiskCovering.N29.Lower.Residual.Bridge.RealSlices.Front005
import DiskCovering.N29.Lower.Residual.Bridge.RealSlices.Front006
import DiskCovering.N29.Lower.Residual.Bridge.RealSlices.Front007
import DiskCovering.N29.Lower.Residual.Bridge.RealSlices.Front008
import DiskCovering.N29.Lower.Residual.Bridge.RealSlices.Front009
import DiskCovering.N29.Lower.Residual.Bridge.RealSlices.Front010
import DiskCovering.N29.Lower.Residual.Bridge.RealSlices.Front011
import DiskCovering.N29.Lower.Residual.Bridge.RealSlices.Front012
import DiskCovering.N29.Lower.Residual.Bridge.RealSlices.Front013
import DiskCovering.N29.Lower.Residual.Bridge.RealSlices.Front014
import DiskCovering.N29.Lower.Residual.Bridge.RealSlices.Front015
import DiskCovering.N29.Lower.Residual.Bridge.RealSlices.Block001
import DiskCovering.N29.Lower.Residual.Bridge.RealSlices.Block002
import DiskCovering.N29.Lower.Residual.Bridge.RealSlices.Block003
import DiskCovering.N29.Lower.Residual.Bridge.RealSlices.Block004
import DiskCovering.N29.Lower.Residual.Bridge.RealSlices.Block005
import DiskCovering.N29.Lower.Residual.Bridge.RealSlices.Block006
import DiskCovering.N29.Lower.Residual.Bridge.RealSlices.Block007
import DiskCovering.N29.Lower.Residual.Bridge.RealSlices.Block008
import DiskCovering.N29.Lower.Residual.Bridge.RealSlices.Block009
import DiskCovering.N29.Lower.Residual.Bridge.RealSlices.Block010
import DiskCovering.N29.Lower.Residual.Bridge.RealSlices.Block011
import DiskCovering.N29.Lower.Residual.Bridge.RealSlices.Block012
import DiskCovering.N29.Lower.Residual.Bridge.RealSlices.Block013
import DiskCovering.N29.Lower.Residual.Bridge.RealSlices.Block014
import DiskCovering.N29.Lower.Residual.Bridge.RealSlices.Block015
import DiskCovering.N29.Lower.Residual.Bridge.RealSlices.Block016
import DiskCovering.N29.Lower.Residual.Bridge.RealSlices.Block017
import DiskCovering.N29.Lower.Residual.Bridge.RealSlices.Block018
import DiskCovering.N29.Lower.Residual.Bridge.RealSlices.Block019
import DiskCovering.N29.Lower.Residual.Bridge.RealSlices.Block020
import DiskCovering.N29.Lower.Residual.Bridge.RealSlices.Block021
import DiskCovering.N29.Lower.Residual.Bridge.RealSlices.Block022
import DiskCovering.N29.Lower.Residual.Bridge.RealSlices.Block023
import DiskCovering.N29.Lower.Residual.Bridge.RealSlices.Block024
import DiskCovering.N29.Lower.Residual.Bridge.RealSlices.Block025
import DiskCovering.N29.Lower.Residual.Bridge.RealSlices.Block026
import DiskCovering.N29.Lower.Residual.Bridge.RealSlices.Block027
import DiskCovering.N29.Lower.Residual.Bridge.RealSlices.Block028
import DiskCovering.N29.Lower.Residual.Bridge.RealSlices.Block029
import DiskCovering.N29.Lower.Residual.Bridge.RealSlices.Block030
import DiskCovering.N29.Lower.Residual.Bridge.RealSlices.Block031
import DiskCovering.N29.Lower.Residual.Bridge.RealSlices.Block032

@[expose] public section

namespace DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.RealBank
open RealSlices.Receiver.BridgeLeaf.Trace.RunBook.RealBank (plainBlock001 plainBlock002 plainBlock003 plainBlock004 plainBlock005 plainBlock006 plainBlock007 plainBlock008 plainBlock009 plainBlock010 plainBlock011 plainBlock012 plainBlock013 plainBlock014 plainBlock015 plainBlock016 plainBlock017 plainBlock018 plainBlock019 plainBlock020 plainBlock021 plainBlock022 plainBlock023 plainBlock024 plainBlock025 plainBlock026 plainBlock027 plainBlock028 plainBlock029 plainBlock030 plainBlock031 plainBlock032 plainFront000 plainFront001 plainFront002 plainFront003 plainFront004 plainFront005 plainFront006 plainFront007 plainFront008 plainFront009 plainFront010 plainFront011 plainFront012 plainFront013 plainFront014 plainFront015)
open DiskCovering.N29.Lower.Classification
open scoped Classical
noncomputable section

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem verified : allPlain=true := by
  apply all_of_slices
  intro i
  fin_cases i
  · apply first_of_slices
    intro front
    fin_cases front
    · exact plainFront000
    · exact plainFront001
    · exact plainFront002
    · exact plainFront003
    · exact plainFront004
    · exact plainFront005
    · exact plainFront006
    · exact plainFront007
    · exact plainFront008
    · exact plainFront009
    · exact plainFront010
    · exact plainFront011
    · exact plainFront012
    · exact plainFront013
    · exact plainFront014
    · exact plainFront015
  · exact plainBlock001
  · exact plainBlock002
  · exact plainBlock003
  · exact plainBlock004
  · exact plainBlock005
  · exact plainBlock006
  · exact plainBlock007
  · exact plainBlock008
  · exact plainBlock009
  · exact plainBlock010
  · exact plainBlock011
  · exact plainBlock012
  · exact plainBlock013
  · exact plainBlock014
  · exact plainBlock015
  · exact plainBlock016
  · exact plainBlock017
  · exact plainBlock018
  · exact plainBlock019
  · exact plainBlock020
  · exact plainBlock021
  · exact plainBlock022
  · exact plainBlock023
  · exact plainBlock024
  · exact plainBlock025
  · exact plainBlock026
  · exact plainBlock027
  · exact plainBlock028
  · exact plainBlock029
  · exact plainBlock030
  · exact plainBlock031
  · exact plainBlock032

def RemainingCodes {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} (D : PhysicalDiagram d mark r) (x : Fin n) : Prop := ∃ g : Run→ℕ,(∑ j,g j)=17 ∧
  2≤g 1 ∧ (Finset.univ.filter (fun e : Fin 8 => g (ordinary e)=0)).card≤1 ∧ Nonempty (Physical D x g) ∧
  ∀ i : Id,sameOrbit g (wordAt i) → signed i

theorem remaining_codes {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
    {x : Fin n} (M : MeasuredWord D x) (hr : 0≤r) (hu : r≤(Root.cap:ℝ)) : RemainingCodes D x := by
  obtain ⟨g,a,b,c,_,⟨physical⟩⟩ := M
  exact ⟨g,a,b,c,⟨physical⟩,uncaptured verified physical hr hu⟩

end
end DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook.RealBank
