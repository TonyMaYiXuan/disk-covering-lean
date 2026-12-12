module

public import DiskCovering.N29.Lower.Residual.Bridge.WordRods
public import DiskCovering.N29.Lower.Residual.Candidate
meta import DiskCovering.N29.Lower.Residual.Bridge.WordRods
meta import DiskCovering.N29.Lower.Residual.Candidate

@[expose] public section

namespace DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook
open DiskCovering.N29.Lower.Residual.Receiver (ordered_phases)
open DiskCovering.N29.Lower.Classification DiskCovering.N29.Lower.Residual.Receiver00
open scoped BigOperators Classical
noncomputable section

def firstWord (j : Run) := DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Ring.word.get j
theorem first_faces : centers firstWord=DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Ring.sourceRows := by native_decide

variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {hb : (positiveOwners d).card=17}

/-- Original source survivor zero is excluded for every physical labeling, origin and
choice of shell traversal. The 17 handovers refer to the same original row labeling. -/
theorem first_impossible {x : Fin n} (R : Physical D x firstWord) (hc : covers n d r) (hu : r≤(Root.cap:ℝ)) : False := by
  obtain ⟨base,phase⟩ := ordered_phases R.ordered
  apply DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Ring.physical_impossible hc.1 hu R.hand (fun i => d (R.label i)) R.gap base R.ordered.degree_one
    (fun i => ⟨R.ordered.nonnegative i,R.ordered.capped i⟩) phase
  · intro a
    have m : DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Ring.tri a∈centers firstWord := by
      rw [first_faces];exact Finset.mem_image_of_mem _ (Finset.mem_univ a)
    obtain ⟨w,_,pay,_⟩ := R.rods _ m
    exact ⟨w,fun i hi => pay _ (Finset.mem_image_of_mem _ hi)⟩
  · intro k;obtain ⟨pa,eq⟩ := R.seam k;exact ⟨pa,eq.trans_le pa⟩

def MeasuredWord (D : PhysicalDiagram d mark r) (x : Fin n) := ∃ g : Run→ℕ,(∑ j,g j)=17 ∧
  2≤g 1 ∧ (Finset.univ.filter (fun e : Fin 8 => g (ordinary e)=0)).card≤1 ∧ g≠firstWord ∧
  Nonempty (Physical D x g)

theorem measured {x : Fin n} (R : Remaining D Q hb x)
    (P : ShellPatch (positiveOwners d) Q D.labels.1) (hs : P.size=9) (hc : covers n d r) (hu : r≤(Root.cap:ℝ)) :
    MeasuredWord D x := by
  obtain ⟨g,sum,leaf,zeros,⟨physical⟩⟩ := original_rods R P hs hc
  exact ⟨g,sum,leaf,zeros,fun hit => first_impossible (hit ▸ physical) hc hu,⟨physical⟩⟩

end
end DiskCovering.N29.Lower.Residual.Bridge.Receiver.BridgeLeaf.Trace.RunBook
