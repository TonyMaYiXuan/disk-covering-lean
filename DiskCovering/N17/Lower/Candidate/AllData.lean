module

public import DiskCovering.Energy.Graph.SparseGramData
meta import DiskCovering.Energy.Graph.SparseGramData
public import DiskCovering.N17.Lower.Candidate.AllData.Block000
meta import DiskCovering.N17.Lower.Candidate.AllData.Block000
public import DiskCovering.N17.Lower.Candidate.AllData.Block001
meta import DiskCovering.N17.Lower.Candidate.AllData.Block001
public import DiskCovering.N17.Lower.Candidate.AllData.Block002
meta import DiskCovering.N17.Lower.Candidate.AllData.Block002
public import DiskCovering.N17.Lower.Candidate.AllData.Block003
meta import DiskCovering.N17.Lower.Candidate.AllData.Block003

@[expose] public section

/-! All 26 original localization systems, preserving the full 49-node
trace budget and all twelve independent gaps. No reduced anchor trace
or same-realization symmetry equation is substituted. -/

namespace DiskCovering.N17.Lower.Candidate.AllData

open Energy.Graph.Exact.SparseGram

def rowKinds : Array String := #["anchor_unit", "centered_lower", "centered_upper", "cos_lower", "cos_upper", "fan_arc", "gap_lower", "gap_upper", "inside_target", "objective", "phase_lower", "phase_upper", "rod", "short_arc", "whole_circle"]
def sourceIds : Array String := #["stage0_centered_1_lower", "stage0_centered_1_upper", "stage0_centered_2_lower", "stage0_centered_2_upper", "stage0_centered_3_lower", "stage0_centered_3_upper", "stage0_centered_4_lower", "stage0_centered_4_upper", "stage0_centered_5_lower", "stage0_centered_5_upper", "stage0_u11_11_lower", "stage0_u11_11_upper", "stage1_centered_1_lower", "stage1_centered_1_upper", "stage1_centered_2_lower", "stage1_centered_2_upper", "stage1_centered_3_lower", "stage1_centered_3_upper", "stage1_centered_4_lower", "stage1_centered_4_upper", "stage1_centered_5_lower", "stage1_centered_5_upper", "stage1_u11_11_lower", "stage1_u11_11_upper", "stage2_u11_11_lower", "stage2_u11_11_upper"]
def parentStages : Array Nat := #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 2, 2]
def faces : Array (Array Nat) := #[#[0, 1, 16], #[0, 11, 16], #[1, 2, 15], #[1, 15, 16], #[2, 3, 15], #[3, 4, 15], #[4, 5, 14], #[4, 14, 15], #[5, 6, 14], #[6, 7, 13], #[6, 13, 14], #[7, 8, 13], #[8, 9, 12], #[8, 12, 13], #[9, 10, 12], #[10, 11, 12], #[11, 12, 16], #[12, 13, 16], #[13, 14, 16], #[14, 15, 16]]


def payloads : Array Exact.Certificate.CompactData.Payload :=
  payloads0 ++ payloads1 ++ payloads2 ++ payloads3

def sourceId (i : Fin 26) : String := sourceIds.getD i.val ""
def decoded : Array (Option Input) := payloads.map (decodeInput rowKinds)
def raw (i : Fin 26) : Input := (decoded.getD i.val none).getD Energy.Graph.Exact.SparseGram.Input.empty
def input (i : Fin 26) : Input := (raw i).withDimensions 49 12

set_option maxRecDepth 100000 in
theorem input_formats : payloads.size = 26 ∧ sourceIds.size = 26 ∧
    parentStages.size = 26 ∧ ∀ i : Fin 26,
      (decoded.getD i.val none).isSome = true ∧ (raw i).n = 49 ∧ (raw i).b = 12 := by
  native_decide

theorem input_binding (i : Fin 26) : input i = raw i :=
  Energy.Graph.Exact.SparseGram.Input.withDimensions_eq _ _ _ (input_formats.2.2.2 i).2.1
    (input_formats.2.2.2 i).2.2

end DiskCovering.N17.Lower.Candidate.AllData
