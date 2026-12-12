module

public import DiskCovering.N30.Lower.Geometry.FiniteGraphDeletion

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.ShortCaps

open SimpleGraph
open scoped Classical
noncomputable section

private theorem internal_pair {V : Type*} {G : SimpleGraph V} {x y z : V}
    (w : G.Walk x y) (hw : w.IsPath) (hz : z∈w.support) (hx : z≠x) (hy : z≠y) :
    ∃ a∈w.support,∃ b∈w.support,a≠b ∧ G.Adj z a ∧ G.Adj z b := by
  induction w with
  | nil => exact (hx (List.mem_singleton.mp hz)).elim
  | @cons x v y e w ih =>
    have H := (Walk.cons_isPath_iff e w).mp hw
    have hz' : z∈w.support := (List.mem_cons.mp hz).resolve_left hx
    by_cases hv : z=v
    · subst z
      have hs : w.snd∈w.support := w.getVert_mem_support 1
      exact ⟨x,List.mem_cons_self,w.snd,List.mem_cons_of_mem _ hs,
        fun h=>H.2 (h.symm ▸ hs),e.symm,w.adj_snd (Walk.not_nil_of_ne hy)⟩
    · obtain ⟨a,ha,b,hb,hab,hza,hzb⟩ := ih H.1 hz' hv hy
      exact ⟨a,List.mem_cons_of_mem _ ha,b,List.mem_cons_of_mem _ hb,hab,hza,hzb⟩

/-- In a genuine finite degree-two connected link, the complement of any connected
set of vertices is preconnected. A path in the cycle opened at an arbitrary marked
vertex cannot visit any marked vertex: at every internal point its two distinct
neighbors in the path already exhaust the neighbors in the complete cycle. -/
theorem cycle_complement {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hG : G.Connected) (reg : ∀ z,G.degree z=2) (U : Set V)
    (hU : (G.induce U).Preconnected) : (G.induce Uᶜ).Preconnected := by
  intro x y
  by_cases non : U.Nonempty
  · obtain ⟨s,hs⟩ := non
    obtain ⟨t,est⟩ := (G.degree_pos_iff_exists_adj s).mp (by rw [reg]; decide)
    let H := G.deleteEdges {s(s,t)}
    have HC := DiskCovering.N30.Lower.Geometry.FiniteGraphDeletion.delete_edge_two_regular_connected G hG reg s t est
    obtain ⟨w,hw⟩ : ∃ w : H.Walk x.val y.val,w.IsPath := HC.exists_isPath _ _
    have orig {u v : V} (e : H.Adj u v) : G.Adj u v := (SimpleGraph.deleteEdges_adj.mp e).1
    have third {z a b g : V} (ha : G.Adj z a) (hb : G.Adj z b) (hg : G.Adj z g)
        (ab : a≠b) (ag : a≠g) (bg : b≠g) : False := by
      have sub : ({a,b,g}:Finset V)⊆G.neighborFinset z := by
        intro d hd
        rw [G.mem_neighborFinset]
        simp only [Finset.mem_insert,Finset.mem_singleton] at hd
        rcases hd with rfl|rfl|rfl <;> assumption
      have ct := Finset.card_le_card sub
      simp [ab,ag,bg,SimpleGraph.card_neighborFinset_eq_degree,reg] at ct
    have miss (u : V) (hu : u∈U) (v : V) (uv : G.Adj u v)
        (avoid : ∀ a∈w.support,H.Adj u a → a≠v) : u∉w.support := by
      intro h
      have neX : u≠x.val := fun eq=>x.property (eq ▸ hu)
      have neY : u≠y.val := fun eq=>y.property (eq ▸ hu)
      obtain ⟨a,ha,b,hb,ab,ua,ub⟩ := internal_pair w hw h neX neY
      exact third (orig ua) (orig ub) uv ab (avoid a ha ua) (avoid b hb ub)
    have seed : s∉w.support := by
      apply miss s hs t est
      rintro a _ e rfl
      exact (SimpleGraph.deleteEdges_adj.mp e).2 (Set.mem_singleton _)
    have all (u : U) : u.val∉w.support := by
      have path := (SimpleGraph.reachable_iff_reflTransGen _ _).mp (hU ⟨s,hs⟩ u)
      induction path with
      | refl => exact seed
      | @tail a b hp e ih =>
        exact miss b.val b.property a.val (show G.Adj a.val b.val from e).symm
          (fun c hc _ eq=>ih (eq ▸ hc))
    have keep (u : V) (hu : u∈w.support) : u∈Uᶜ := fun h=>all ⟨u,h⟩ hu
    let f : H.induce Uᶜ →g G.induce Uᶜ := ⟨id,fun e=>orig e⟩
    exact ⟨(w.induce Uᶜ keep).map f⟩
  · have keep (u : V) : u∈Uᶜ := fun hu=>non ⟨u,hu⟩
    obtain ⟨w⟩ := hG.preconnected x.val y.val
    exact ⟨w.induce Uᶜ (fun u _=>keep u)⟩

end
end DiskCovering.N30.Lower.Classification.ShortCaps
