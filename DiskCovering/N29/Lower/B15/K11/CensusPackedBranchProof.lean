module

public import DiskCovering.N29.Lower.B15.K11.CensusPackedBranches

@[expose] public section

namespace DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus.Packed

open DiskCovering.N29.Lower.Classification.CensusBits

set_option maxHeartbeats 15000
set_option maxRecDepth 4096

attribute [local irreducible] pool two forced choices available edgeAt shape
  smallest availableMasks spent seen adjacent

private theorem encoded_filter (faces : List Face) (i : EdgeIndex) :
    (faces.map encoded).filter (fun f => f.2.testBit i.val) =
      (faces.filter (fun f => decide (edgeAt i ⊆ f))).map encoded := by
  rw [List.filter_map]
  apply congrArg (List.map encoded)
  apply List.filter_congr
  intro f _
  change (shape f).testBit i.val = decide (edgeAt i ⊆ f)
  rw [shape,bit_pack_fin]
  apply Bool.eq_iff_iff.mpr
  simp only [indices,decide_eq_true_eq,Finset.mem_powersetCard,edgeTwo,and_true]

private theorem row_eq (s : Complex) (i : EdgeIndex) :
    (adjacent.get i).filter (canUse s (spent s)) =
      ((choices s).filter (fun f => decide (edgeAt i ⊆ f))).map encoded :=
  (adjacent_available s (spent s) i).trans
    ((congrArg (fun rows => rows.filter (fun f : FaceMask => f.2.testBit i.val))
      (availableMasks_eq s)).trans (encoded_filter (choices s) i))

private theorem rows_normalized (use : List Face) (p : Face → Bool) (edges : List EdgeIndex) :
    ((edges.filter (p ∘ edgeAt)).map (fun i =>
      ((use.filter (fun f => decide (edgeAt i ⊆ f))).map encoded))) =
      (((edges.map edgeAt).filter p).map (fun e =>
        use.filter (fun f => decide (e ⊆ f)))).map (List.map encoded) := by
  rw [List.filter_map]
  simp only [List.map_map,Function.comp_def]

private theorem rows_eq (s : Complex) :
    ((debts (seen s) (spent s)).map fun i => (adjacent.get i).filter (canUse s (spent s))) =
      ((shortfalls s).map (fun e => (choices s).filter (fun f => decide (e ⊆ f)))).map
        (List.map encoded) := by
  have head : debts (seen s) (spent s) = (List.finRange 69).filter (isDebt s ∘ edgeAt) :=
    debts_eq_filter s
  have shift := congrArg
    (fun es => (es.map (fun e => (choices s).filter (fun f => decide (e ⊆ f)))).map
      (List.map encoded))
    (congrArg (List.filter (isDebt s)) edgeOrder)
  rw [head]
  exact (List.map_congr_left (fun i _ => row_eq s i)).trans
    ((rows_normalized (choices s) (isDebt s) (List.finRange 69)).trans shift)

private theorem first_eq (s : Complex) (f : Face) (hf : f ∈ pool) :
    (if canUse s (spent s) (encoded f) then [encoded f] else []) =
      (if f ∈ choices s then [f] else []).map encoded := by
  rw [canUse_available s hf]
  have ready : f ∈ choices s ↔ available s f = true := by
    simp only [choices,List.mem_filter,hf,true_and]
  by_cases h : available s f = true
  · rw [ite_eq_left h,ite_eq_left (ready.mpr h)]
    rfl
  · rw [ite_eq_right h,ite_eq_right (fun hit => h (ready.mp hit))]
    rfl

private def packedHead (s : Complex) (visible filled : Nat) (head : Option FaceMask) : List FaceMask :=
  match head with
  | some f => if canUse s filled f then [f] else []
  | none => smallest (availableMasks s filled)
      ((debts visible filled).map fun i => (adjacent.get i).filter (canUse s filled))

private theorem match_eq (s : Complex) (head : Option Face)
    (inPool : ∀ f, head = some f → f ∈ pool) :
    packedHead s (seen s) (spent s) (head.map encoded) = (branchesFromHead s head).map encoded := by
  cases head with
  | some f => exact first_eq s f (inPool f rfl)
  | none => exact (congrArg₂ smallest (availableMasks_eq s) (rows_eq s)).trans (smallest_map _ _)

private theorem first_read (s : Complex) :
    (forcedMasks s (seen s)).head? = (forced s).head?.map encoded :=
  (congrArg List.head? (forcedMasks_eq s)).trans (List.head?_map (f := encoded) (l := forced s))

private theorem first_present (s : Complex) (f : Face)
    (head : (forced s).head? = some f) : f ∈ pool := by
  have fromForced := List.mem_of_head? head
  unfold forced at fromForced
  exact (List.mem_filter.mp fromForced).1

private theorem packed_by_head (s : Complex) (visible filled : Nat) (forcing : List FaceMask) :
    branching s visible filled forcing = packedHead s visible filled forcing.head? := rfl

private theorem original_by_head (s : Complex) :
    branches s = branchesFromHead s (forced s).head? := rfl

private theorem branching_eq (s : Complex) :
    branching s (seen s) (spent s) (forcedMasks s (seen s)) = (branches s).map encoded :=
  (packed_by_head s _ _ _).trans
    ((congrArg (packedHead s (seen s) (spent s)) (first_read s)).trans
      ((match_eq s (forced s).head? (first_present s)).trans
        (congrArg (List.map encoded) (original_by_head s).symm)))

theorem branchingFast_closed (s : Complex) :
    branchingFast s (seen s) (spent s) (forcedMasks s (seen s)) = (branches s).map encoded :=
  (branchingFast_eq _ _ _ _).trans (branching_eq s)

end DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CoreCensus.Packed
