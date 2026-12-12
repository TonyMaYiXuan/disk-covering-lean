module

public import DiskCovering.Geometry.CentralPatch.CentralRootBlock
public import DiskCovering.Combinatorics.RootBlockPaths

@[expose] public section

/-! Paths in the actual central root block, retaining the original labels. -/

namespace DiskCovering.Geometry.CentralPatch.CentralBlockGraph

open DiskCovering.Geometry.UnitDiskVoronoi Radial.RadialNormalization DiskCovering.Geometry.CentralPatch.CentralRootBlock UnitDiskVoronoi.VoronoiInteriorLink
open Relation
open scoped Classical
noncomputable section

def interiorGraph {n : ℕ} (c : Fin n → Point) : SimpleGraph (InteriorVertex c) where
  Adj := adj c
  symm := ⟨adj_symm c⟩
  loopless := ⟨by intro a ha; exact ha.1 rfl⟩

def graph {n : ℕ} (c : Fin n → Point) (Q : Finset (Fin n)) : SimpleGraph ↥Q :=
  (siteGraph c).induce (↑Q : Set (Fin n))

def lift {n : ℕ} {c : Fin n → Point} (root : InteriorVertex c)
    (x : ↥(originalBlock root)) : Combinatorics.RootBlock.Vertex (interiorGraph c) root :=
  ⟨⟨x.val, originalBlock_subset root x.property⟩,
    (mem_originalBlock root ⟨x.val, originalBlock_subset root x.property⟩).mp x.property⟩

def lower {n : ℕ} {c : Fin n → Point} (root : InteriorVertex c)
    (x : Combinatorics.RootBlock.Vertex (interiorGraph c) root) : ↥(originalBlock root) :=
  ⟨x.val.val, (mem_originalBlock root x.val).mpr x.property⟩

@[simp] theorem lower_lift {n : ℕ} {c : Fin n → Point} (root : InteriorVertex c)
    (x : ↥(originalBlock root)) : lower root (lift root x) = x := by
  apply Subtype.ext
  rfl

theorem connected {n : ℕ} {c : Fin n → Point} (root : InteriorVertex c) :
    (graph c (originalBlock root)).Connected := by
  let : Nonempty ↥(originalBlock root) := ⟨⟨root.val, origin_mem root⟩⟩
  refine ⟨?_⟩
  intro x y
  obtain ⟨p⟩ := (Combinatorics.RootBlock.inducedGraph_connected (interiorGraph c) root).preconnected
    (lift root x) (lift root y)
  have hp := Combinatorics.RootBlock.walk_rtc _ p
  have hm := Combinatorics.RootBlock.reachable_map
    (Combinatorics.RootBlock.inducedGraph (interiorGraph c) root).Adj
    (graph c (originalBlock root)).Adj (lower root)
    (fun _ _ hh => hh) hp
  simp only [lower_lift] at hm
  exact Combinatorics.RootBlock.exists_walk_of_rtc _ hm

theorem avoid {n : ℕ} {c : Fin n → Point} {r : ℝ}
    (h : NormalizedCover c r) (root : InteriorVertex c)
    (hroot : root.val ∉ DiskCovering.Geometry.CentralPatch.CentralBarrier.shellSites c)
    (s x y : ↥(originalBlock root)) (hx : x ≠ s) (hy : y ≠ s) :
    Combinatorics.RootBlock.Avoid (graph c (originalBlock root)).Adj s x y := by
  have hxs : lift root x ≠ lift root s := by
    intro he
    exact hx (by simpa using congrArg (lower root) he)
  have hys : lift root y ≠ lift root s := by
    intro he
    exact hy (by simpa using congrArg (lower root) he)
  have ha := Combinatorics.RootBlock.inducedGraph_avoid (interiorGraph c) root
    (deep_bypass h root hroot) (lift root s) (lift root x) (lift root y) hxs hys
  have hm := Combinatorics.RootBlock.reachable_map
    (Combinatorics.RootBlock.edgeWithout (Combinatorics.RootBlock.inducedGraph (interiorGraph c) root).Adj (lift root s))
    (Combinatorics.RootBlock.edgeWithout (graph c (originalBlock root)).Adj s) (lower root)
    (fun a b hab => by
      refine ⟨?_, ?_, hab.2.2⟩
      · intro he
        have hval : a.val.val = s.val := congrArg Subtype.val he
        apply hab.1
        apply Subtype.ext
        apply Subtype.ext
        exact hval
      · intro he
        have hval : b.val.val = s.val := congrArg Subtype.val he
        apply hab.2.1
        apply Subtype.ext
        apply Subtype.ext
        exact hval) ha.2.2
  refine ⟨hx, hy, ?_⟩
  simpa only [lower_lift] using hm

/-- Forgetting the induced-graph subtype does not lose the support or the
deleted-label condition of the original avoiding walk. -/
theorem lift_walk {n : ℕ} {c : Fin n → Point} (Q : Finset (Fin n))
    {x y : ↥Q} (p : (graph c Q).Walk x y) :
    ∃ q : (siteGraph c).Walk x.val y.val,
      ∀ z ∈ q.support, ∃ w ∈ p.support, w.val = z := by
  let f : graph c Q →g siteGraph c :=
    (SimpleGraph.Embedding.induce (G := siteGraph c) (↑Q : Set (Fin n))).toHom
  refine ⟨p.map f, ?_⟩
  intro z hz
  have hsupport := SimpleGraph.Walk.support_map f p
  have hz' : z ∈ p.support.map f := hsupport ▸ hz
  obtain ⟨w, hw, he⟩ := List.mem_map.mp hz'
  exact ⟨w, hw, he⟩

theorem exists_avoiding_original_walk {n : ℕ} {c : Fin n → Point} {r : ℝ}
    (h : NormalizedCover c r) (root : InteriorVertex c)
    (hroot : root.val ∉ DiskCovering.Geometry.CentralPatch.CentralBarrier.shellSites c)
    {s x y : Fin n} (hs : s ∈ originalBlock root)
    (hx : x ∈ originalBlock root) (hy : y ∈ originalBlock root)
    (hxs : x ≠ s) (hys : y ≠ s) :
    ∃ p : (siteGraph c).Walk x y,
      (∀ z ∈ p.support, z ∈ originalBlock root) ∧ s ∉ p.support := by
  have ha := avoid h root hroot ⟨s, hs⟩ ⟨x, hx⟩ ⟨y, hy⟩
    (fun he => hxs (congrArg Subtype.val he))
    (fun he => hys (congrArg Subtype.val he))
  obtain ⟨p, hp⟩ := Combinatorics.RootBlock.exists_walk_of_avoid _ ha
  obtain ⟨q, hq⟩ := lift_walk (originalBlock root) p
  refine ⟨q, ?_, ?_⟩
  · intro z hz
    obtain ⟨w, _, rfl⟩ := hq z hz
    exact w.property
  · intro hs'
    obtain ⟨w, hw, he⟩ := hq s hs'
    have hwEq : w = ⟨s, hs⟩ := Subtype.ext he
    exact hp (hwEq ▸ hw)


end
end DiskCovering.Geometry.CentralPatch.CentralBlockGraph
