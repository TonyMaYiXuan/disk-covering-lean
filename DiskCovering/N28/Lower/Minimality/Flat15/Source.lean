module

public import DiskCovering.N28.Lower.Minimality.Flat15.Data
public import Mathlib.Tactic
meta import DiskCovering.N28.Lower.Minimality.Flat15.Data

@[expose] public section

/-! Exact incidence of the original six-sided flat lattice disk. -/
namespace DiskCovering.N28.Lower.Minimality.Flat15

namespace Source
set_option maxHeartbeats 80000

def triangle (k : Fin 37) : Finset (Fin 27) := {corners k 0,corners k 1,corners k 2}

def unitEdge (i j : Fin 27) : Prop :=
  let x := (lattice i).1-(lattice j).1
  let y := (lattice i).2-(lattice j).2
  x*x + x*y + y*y=1

instance (i j : Fin 27) : Decidable (unitEdge i j) := by unfold unitEdge; infer_instance

private def neighbors (a : Fin 27) : List (Fin 27) :=
  (List.finRange 27).filter (fun b => decide (unitEdge a b))

private def has_triangle (a b c : Fin 27) : Bool :=
  if unitEdge b c then (List.finRange 37).any (fun k => decide (triangle k = {a,b,c}))
  else true

private theorem triangles_checked : (List.finRange 27).all (fun a =>
    let adj := neighbors a
    adj.all fun b => adj.all (has_triangle a b)) = true := by
  native_decide

theorem unit_faces (a b c : Fin 27) (ab : unitEdge a b) (ac : unitEdge a c)
    (bc : unitEdge b c) : ∃ k : Fin 37, triangle k={a,b,c} := by
  have mb : b ∈ neighbors a := List.mem_filter.mpr ⟨List.mem_finRange _,decide_eq_true ab⟩
  have mc : c ∈ neighbors a := List.mem_filter.mpr ⟨List.mem_finRange _,decide_eq_true ac⟩
  have ha : (neighbors a).all (fun b => (neighbors a).all (has_triangle a b)) = true :=
    List.all_eq_true.mp triangles_checked a (List.mem_finRange _)
  have hb : (neighbors a).all (has_triangle a b) = true := List.all_eq_true.mp ha b mb
  have hc : has_triangle a b c = true := List.all_eq_true.mp hb c mc
  have all_faces : (List.finRange 37).any (fun k => decide (triangle k = {a,b,c})) = true := by
    simpa only [has_triangle,bc,ite_true] using hc
  obtain ⟨k,_,hk⟩ := List.any_eq_true.mp all_faces
  exact ⟨k,of_decide_eq_true hk⟩

theorem corner_mem (k : Fin 37) (i : Fin 3) : corners k i ∈ triangle k := by
  fin_cases i <;> simp [triangle]

end Source

end DiskCovering.N28.Lower.Minimality.Flat15
