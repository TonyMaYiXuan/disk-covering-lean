module

public import DiskCovering.Combinatorics.RootBlockClosure
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

@[expose] public section

/-!
Original paths inside the deletion-defined root block.  Every simple path
between two block vertices stays in the block.  If the root is a noncut,
the induced block is connected and every one of its vertices is a noncut.
No external block decomposition is used.
-/

namespace DiskCovering.Combinatorics.RootBlock

open Relation SimpleGraph
open scoped Classical
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
theorem walk_rtc (G : SimpleGraph V) {x y : V} (p : G.Walk x y) :
    ReflTransGen G.Adj x y := by
  induction p with
  | nil => exact .refl
  | cons h p ih => exact (ReflTransGen.single h).trans ih

omit [Fintype V] [DecidableEq V] in
theorem exists_walk_of_rtc (G : SimpleGraph V) {x y : V}
    (h : ReflTransGen G.Adj x y) : Nonempty (G.Walk x y) := by
  induction h with
  | refl => exact ⟨.nil⟩
  | tail hp he ih =>
    obtain ⟨p⟩ := ih
    exact ⟨p.concat he⟩

omit [Fintype V] [DecidableEq V] in
theorem walk_avoid (G : SimpleGraph V) {s x y : V} (p : G.Walk x y)
    (hs : s∉p.support) : Avoid G.Adj s x y := by
  revert hs
  induction p with
  | nil =>
    intro hs
    exact avoid_refl G.Adj (by simpa [eq_comm] using hs)
  | @cons x z y h p ih =>
    intro hs
    have hx : x≠s := fun he=>hs (by simp [he])
    have hs' : s∉p.support := fun hh=>hs (by simp [hh])
    have ht := ih hs'
    exact (avoid_single G.Adj hx ht.1 h).trans G.Adj ht

omit [Fintype V] [DecidableEq V] in
theorem exists_walk_of_avoid (G : SimpleGraph V) {s x y : V}
    (h : Avoid G.Adj s x y) : ∃ p : G.Walk x y, s∉p.support := by
  have hx := h.1
  have hp := h.2.2
  clear h
  induction hp with
  | refl => exact ⟨.nil,by simpa using hx.symm⟩
  | tail hp he ih =>
    obtain ⟨p,hp⟩ := ih
    exact ⟨p.concat he.2.2,by simp [hp,he.2.1.symm]⟩

/-- Simplicity prevents the same deleted vertex from occurring in both
halves of the path.  The available half can be attached to the root through
the corresponding block endpoint. -/
theorem path_support_in_block (G : SimpleGraph V) (root : V)
    {x y : V} (hx : x∈block G.Adj root) (hy : y∈block G.Adj root)
    (p : G.Walk x y) (hp : p.IsPath) :
    ∀ w∈p.support, w∈block G.Adj root := by
  have hx' := (mem_block G.Adj).mp hx
  have hy' := (mem_block G.Adj).mp hy
  intro w hw
  obtain ⟨q,t,_,_,hpt⟩ := hp.mem_support_iff_exists_append.mp hw
  have hsimple : (q.append t).IsPath := by simpa only [hpt] using hp
  apply (mem_block G.Adj).mpr
  refine ⟨hx'.1.trans (walk_rtc G q),?_⟩
  intro s hsroot hsw
  by_cases hsq : s∈q.support
  · have hst : s∉t.support := by
      intro hh
      exact (hsimple.ne_of_mem_support_of_append hsw hsq hh) rfl
    have ht := walk_avoid G t hst
    exact (hy'.2 s hsroot ht.2.1.symm).trans G.Adj
      (ht.symm G.Adj (fun _ _ hh=>hh.symm))
  · have hq := walk_avoid G q hsq
    exact (hx'.2 s hsroot hq.1.symm).trans G.Adj hq

omit [Fintype V] [DecidableEq V] in
/-- A walk whose vertices lie in a chosen set lifts to that induced graph
without choosing fresh vertices or rebuilding its edges. -/
theorem walk_lift_rtc (G : SimpleGraph V) (S : Set V) {x y : V}
    (p : G.Walk x y) (hS : ∀ z∈p.support, z∈S) :
    ReflTransGen (G.induce S).Adj
      ⟨x,hS x p.start_mem_support⟩ ⟨y,hS y p.end_mem_support⟩ := by
  revert hS
  induction p with
  | nil => intro hS; exact .refl
  | @cons x z y h p ih =>
    intro hS
    have hS' : ∀ w∈p.support, w∈S := fun w hw=>hS w (by simp [hw])
    have hstep : (G.induce S).Adj
        ⟨x,hS x (by simp)⟩ ⟨z,hS' z p.start_mem_support⟩ := h
    exact (ReflTransGen.single hstep).trans (ih hS')

omit [Fintype V] [DecidableEq V] in
theorem walk_lift_avoid (G : SimpleGraph V) (S : Set V) (s : S) {x y : V}
    (p : G.Walk x y) (hS : ∀ z∈p.support, z∈S) (hs : s.val∉p.support) :
    Avoid (G.induce S).Adj s
      ⟨x,hS x p.start_mem_support⟩ ⟨y,hS y p.end_mem_support⟩ := by
  have hne (z : V) (hz : z∈p.support) : z≠s.val := fun he=>hs (he ▸ hz)
  let T : Set V := {z | z∈S ∧ z≠s.val}
  have hT : ∀ z∈p.support, z∈T := fun z hz=>⟨hS z hz,hne z hz⟩
  have hp := walk_lift_rtc G T p hT
  let lift : T → S := fun z=>⟨z.val,z.property.1⟩
  have hmap := reachable_map (G.induce T).Adj (edgeWithout (G.induce S).Adj s) lift
    (fun a b hab=>show edgeWithout (G.induce S).Adj s (lift a) (lift b) from
      ⟨fun he=>a.property.2 (congrArg Subtype.val he),
        fun he=>b.property.2 (congrArg Subtype.val he),hab⟩) hp
  exact ⟨fun he=>hne x p.start_mem_support (congrArg Subtype.val he),
    fun he=>hne y p.end_mem_support (congrArg Subtype.val he),hmap⟩

abbrev Vertex (G : SimpleGraph V) (root : V) := ↥(block G.Adj root)

def inducedGraph (G : SimpleGraph V) (root : V) : SimpleGraph (Vertex G root) :=
  G.induce (↑(block G.Adj root) : Set V)

theorem inducedGraph_connected (G : SimpleGraph V) (root : V) :
    (inducedGraph G root).Connected := by
  let : Nonempty (Vertex G root) := ⟨⟨root,root_mem G.Adj root⟩⟩
  refine ⟨?_⟩
  intro x y
  have hxy := (reachable_symm G.Adj (fun _ _ hh=>hh.symm)
    ((mem_block G.Adj).mp x.property).1).trans ((mem_block G.Adj).mp y.property).1
  obtain ⟨p⟩ := exists_walk_of_rtc G hxy
  have hmem := path_support_in_block G root x.property y.property p.bypass p.bypass_isPath
  have hlift := walk_lift_rtc G (↑(block G.Adj root) : Set V) p.bypass hmem
  exact exists_walk_of_rtc (inducedGraph G root) hlift

/-- Deleting any induced-block vertex preserves reachability when the
original root is a noncut.  Every avoiding original path is shortened to a
simple path before it is transported, so its entire support is in the block. -/
theorem inducedGraph_avoid (G : SimpleGraph V) (root : V)
    (hroot : NonCut G.Adj root) (s x y : Vertex G root)
    (hx : x≠s) (hy : y≠s) : Avoid (inducedGraph G root).Adj s x y := by
  have hxs : x.val≠s.val := fun he=>hx (Subtype.ext he)
  have hys : y.val≠s.val := fun he=>hy (Subtype.ext he)
  have hxB := (mem_block G.Adj).mp x.property
  have hyB := (mem_block G.Adj).mp y.property
  have hav : Avoid G.Adj s.val x.val y.val := by
    by_cases hs : s.val=root
    · rw [hs]
      apply hroot x.val y.val (by simpa [hs] using hxs) (by simpa [hs] using hys)
      exact (reachable_symm G.Adj (fun _ _ hh=>hh.symm) hxB.1).trans hyB.1
    · exact ((hxB.2 s.val hs hxs.symm).symm G.Adj (fun _ _ hh=>hh.symm)).trans G.Adj
        (hyB.2 s.val hs hys.symm)
  obtain ⟨p,hp⟩ := exists_walk_of_avoid G hav
  have hpb : s.val∉p.bypass.support := fun hh=>hp (p.support_bypass_subset_support hh)
  have hmem := path_support_in_block G root x.property y.property p.bypass p.bypass_isPath
  exact walk_lift_avoid G (↑(block G.Adj root) : Set V) s p.bypass hmem hpb

theorem inducedGraph_noncut (G : SimpleGraph V) (root : V)
    (hroot : NonCut G.Adj root) (s : Vertex G root) :
    NonCut (inducedGraph G root).Adj s := by
  intro x y hx hy _
  exact inducedGraph_avoid G root hroot s x y hx hy


end
end DiskCovering.Combinatorics.RootBlock
