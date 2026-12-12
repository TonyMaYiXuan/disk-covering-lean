module

public import DiskCovering.N30.Lower.B17.MarkedEars.MarkedPreparedFast
meta import DiskCovering.N30.Lower.B17.MarkedEars.MarkedPreparedFast
public import DiskCovering.N30.Lower.B17.MarkedEars.MarkedExactFast
meta import DiskCovering.N30.Lower.B17.MarkedEars.MarkedExactFast

@[expose] public section
namespace DiskCovering.N30.Lower.B17.MarkedEars.MarkedOneExitChecks.Part33

open DiskCovering.N30.Lower.B17.FullStars
open DiskCovering.N30.Lower.B17.Curvature
open DiskCovering.N30.Lower.B17.DeepGeometry.Flux.DeepFlux
open DiskCovering.N30.Lower.B17.Unmarked
open DiskCovering.N30.Lower.B17.Unmarked.Eleven
open DiskCovering.N30.Lower.B17.Whole.Eleven
open Caps.MarkedCapMarket
open MarkedPreparedFast MarkedExactFast

def fastModels : List Nat := [614, 617, 619, 620, 621, 624, 625]
def exactModels : List Nat := [612, 623]
def models : List Nat := [612, 614, 617, 619, 620, 621, 623, 624, 625]

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem checkFast : fastModels.all (fun k =>
    if h : k < 664 then closedModelFast ⟨k, h⟩ buckets11 else true) = true := by
  native_decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem checkExact : exactModels.all (fun k =>
    if h : k < 664 then closedModelExact ⟨k, h⟩ buckets11 else true) = true := by
  native_decide

theorem shard (m : Fin 664) (hm : m.val ∈ models) :
    MarkedPreparedFast.modelOk m := by
  have hm_sub : models.all (fun k => k ∈ fastModels || k ∈ exactModels) = true := by decide
  have hm' := Bool.or_eq_true_iff.mp (List.all_eq_true.mp hm_sub m.val hm)
  rcases hm' with hfast | hexact
  · have hfast' : m.val ∈ fastModels := of_decide_eq_true hfast
    have hc := List.all_eq_true.mp checkFast m.val hfast'
    simp only [m.isLt, ↓reduceDIte] at hc
    have hfin : (⟨m.val, m.isLt⟩ : Fin 664) = m := Fin.ext rfl
    rw [hfin] at hc
    exact closedModelFast_sound m hc
  · have hexact' : m.val ∈ exactModels := of_decide_eq_true hexact
    have hc := List.all_eq_true.mp checkExact m.val hexact'
    simp only [m.isLt, ↓reduceDIte] at hc
    have hfin : (⟨m.val, m.isLt⟩ : Fin 664) = m := Fin.ext rfl
    rw [hfin] at hc
    exact closedModelExact_sound m hc

end DiskCovering.N30.Lower.B17.MarkedEars.MarkedOneExitChecks.Part33
