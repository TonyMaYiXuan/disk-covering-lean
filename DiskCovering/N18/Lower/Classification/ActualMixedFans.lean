module

public import DiskCovering.N18.Lower.Classification.ActualMixedFanGraph

@[expose] public section

/-!
Canonical actual fan paths and their exhaustive BBI partition.

Each path starts at the preceding actual BII face and ends at the next
actual BII face.  Its interior is exactly the full collection of BBI
faces at that circle vertex, in their genuine BI adjacency order.  Empty
interiors are allowed.  The fan paths are constructed before any cap is
replaced by a finite label, so all their face identities remain physical.
-/

namespace DiskCovering.N18.Lower.Classification.ActualDisk
open Geometry.Basic (length)

open scoped BigOperators Classical
open Geometry.UnitDiskVoronoi DiskCovering.N18.Lower.Classification.InnerDiskChains
noncomputable section
set_option maxHeartbeats 0

variable {R : ℝ} (P : StrictInput R)

namespace RawInnerLabeling

variable (L : RawInnerLabeling P)

theorem fan_endpoints_reachable (i : Fin L.branch.k) :
    (L.fanGraph P i).Reachable (L.fanStart P i) (L.fanEnd P i) := by
  have hpath := L.consecutive_circleSupport_complement P i
  rw [SimpleGraph.reachable_iff_reflTransGen] at hpath
  have htransport : ∀ (x : Face P),
      Relation.ReflTransGen (complementLocalGraph P (L.circle.vertex i)).Adj
        (L.circleSupport P ((finRotate L.branch.k).symm i)).val x →
      ∀ q : L.FanFace P i, q.val.val=x →
        (L.fanGraph P i).Reachable (L.fanStart P i) q := by
    intro x hp
    induction hp with
    | refl =>
        intro q hq
        have heq : q=L.fanStart P i := Subtype.ext (Subtype.ext hq)
        subst q
        exact SimpleGraph.Reachable.rfl
    | @tail u w hprev hstep ih =>
        intro q hq
        obtain ⟨hne,e,hve,hu,hw⟩ := hstep
        have hvu : L.circle.vertex i∈u.val := incident_endpoint P u hu.2 hve
        let a : L.FanFace P i :=
          ⟨⟨u,mixed_of_inner_not_III P hvu (L.circle_vertex_inner P i) hu.1⟩,hvu⟩
        have hr : (L.fanGraph P i).Reachable (L.fanStart P i) a := ih a rfl
        obtain ⟨d,hd,hud,hwd⟩ := L.complement_adj_BI P (L.circle_vertex_inner P i)
          (show (complementLocalGraph P (L.circle.vertex i)).Adj u w from
            ⟨hne,e,hve,hu,hw⟩)
        apply hr.trans
        apply SimpleGraph.Adj.reachable
        refine ⟨?_,d,hd,hud,?_⟩
        · intro haq
          have heq := congrArg (fun x : MixedFace P => x.val) haq
          change u = q.val.val at heq
          exact hne (heq.trans hq)
        · change incident P q.val.val d
          rwa [hq]
  exact htransport (L.circleSupport P i).val hpath (L.fanEnd P i) rfl

/-- A component missing both BII endpoints consists entirely of BBI faces.
Every global BI neighbour then still contains the same inner vertex, so
that component would disconnect the already proved full mixed cycle. -/
theorem fan_connected (i : Fin L.branch.k) : (L.fanGraph P i).Connected := by
  apply (SimpleGraph.connected_iff_exists_forall_reachable _).2
  refine ⟨L.fanStart P i,?_⟩
  intro target
  by_contra hnot
  have hnot' : ¬(L.fanGraph P i).Reachable target (L.fanStart P i) :=
    fun h => hnot h.symm
  have hab := L.fan_endpoints_reachable P i
  have hpath := (L.mixed_connected P).preconnected target.val (L.fanStart P i).val
  rw [SimpleGraph.reachable_iff_reflTransGen] at hpath
  have htransport : ∀ (x : MixedFace P),
      Relation.ReflTransGen (mixedGraph P).Adj target.val x →
      ∃ q : L.FanFace P i, q.val=x ∧ (L.fanGraph P i).Reachable target q := by
    intro x hp
    induction hp with
    | refl => exact ⟨target,rfl,SimpleGraph.Reachable.rfl⟩
    | @tail u w hprev hstep ih =>
        obtain ⟨a,ha,haReach⟩ := ih
        have haBBI : ¬IsBII P a.val.val := by
          intro hBII
          rcases (L.fanFace_BII_iff P i a).1 hBII with he | he
          · exact hnot' (he ▸ haReach)
          · exact hnot' ((he ▸ haReach).trans hab.symm)
        have haw : (mixedGraph P).Adj a.val w := by rwa [ha]
        have hvw : L.circle.vertex i∈w.val.val := BBI_neighbor_contains_inner P
          a.val haBBI a.property (L.circle_vertex_inner P i) haw
        let b : L.FanFace P i := ⟨w,hvw⟩
        exact ⟨b,rfl,haReach.trans (SimpleGraph.Adj.reachable haw)⟩
  obtain ⟨q,hq,hreach⟩ := htransport (L.fanStart P i).val hpath
  have heq : q=L.fanStart P i := Subtype.ext hq
  exact hnot' (heq ▸ hreach)

end RawInnerLabeling

/-- The path includes its two BII endpoints.  Consequently its interior
can be empty without changing any identity or cyclic index. -/
structure ActualMixedFan (L : RawInnerLabeling P) (i : Fin L.branch.k) where
  path : List (L.FanFace P i)
  nodup : path.Nodup
  length_ge_two : 2≤path.length
  first : path.head?=some (L.fanStart P i)
  last : path.getLast?=some (L.fanEnd P i)
  complete : ∀ f : L.FanFace P i, f∈path
  adjacent : ∀ f g : L.FanFace P i,
    (L.fanGraph P i).Adj f g ↔
      s(f,g)∈(path.zip path.tail).map (fun ab => s(ab.1,ab.2))

theorem actualMixedFan_exists (L : RawInnerLabeling P) (i : Fin L.branch.k) :
    Nonempty (ActualMixedFan P L i) := by
  obtain ⟨xs,hn,hlen,hfirst,hlast,hall,hadj⟩ :=
    Geometry.FiniteComplex.FiniteLinkOrder.exists_ordered_path_of_endpoint_degrees (L.fanGraph P i)
      (L.fanStart P i) (L.fanEnd P i) (L.fanStart_ne_end P i) (L.fan_connected P i)
      (L.fan_BII_degree P i _ ((L.fanFace_BII_iff P i _).2 (Or.inl rfl)))
      (L.fan_BII_degree P i _ ((L.fanFace_BII_iff P i _).2 (Or.inr rfl)))
      (by
        intro f hstart hend
        apply L.fan_BBI_degree P i f
        intro hBII
        rcases (L.fanFace_BII_iff P i f).1 hBII with h | h
        · exact hstart h
        · exact hend h)
  exact ⟨⟨xs,hn,hlen,hfirst,hlast,hall,hadj⟩⟩

def actualMixedFan (L : RawInnerLabeling P) (i : Fin L.branch.k) : ActualMixedFan P L i :=
  Classical.choice (actualMixedFan_exists P L i)

namespace ActualMixedFan

variable {L : RawInnerLabeling P} {i : Fin L.branch.k} (A : ActualMixedFan P L i)

def bbiPath : List (L.FanFace P i) :=
  A.path.filter (fun f => decide (¬IsBII P f.val.val))

def bbi : List (MixedFace P) := (A.bbiPath P).map Subtype.val

theorem bbiPath_nodup : (A.bbiPath P).Nodup := A.nodup.filter _

theorem bbi_nodup : (A.bbi P).Nodup :=
  (A.bbiPath_nodup P).map (@Subtype.val_injective _ _)

theorem bbiPath_mem_iff (f : L.FanFace P i) :
    f∈A.bbiPath P ↔ ¬IsBII P f.val.val := by
  simp [bbiPath,A.complete f]

theorem bbi_mem_iff (f : MixedFace P) :
    f∈A.bbi P ↔ ¬IsBII P f.val ∧ L.circle.vertex i∈f.val.val := by
  constructor
  · intro hf
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hf
    exact ⟨(A.bbiPath_mem_iff P g).1 hg,g.property⟩
  · rintro ⟨hBBI,hmem⟩
    exact List.mem_map.mpr ⟨⟨f,hmem⟩,
      (A.bbiPath_mem_iff P ⟨f,hmem⟩).2 hBBI,rfl⟩

private theorem filter_except_last {α : Type*} [DecidableEq α]
    (xs : List α) (b : α) (hn : xs.Nodup) (hlast : xs.getLast?=some b) :
    xs.filter (fun x => decide (x≠b)) ++ [b]=xs := by
  induction xs with
  | nil => simp at hlast
  | cons a xs ih =>
      cases xs with
      | nil =>
          have hab : a=b := by simpa using hlast
          subst b
          simp
      | cons c xs =>
          have ht : (c::xs).getLast?=some b := by simpa using hlast
          have hi := ih hn.tail ht
          have hbm : b∈c::xs := by rw [← hi]; simp
          have hab : a≠b := by
            intro he
            subst a
            exact (List.nodup_cons.mp hn).1 hbm
          simpa [List.filter_cons,hab,List.cons_append] using congrArg (List.cons a) hi

/-- The literal path has exactly its two BII endpoints and the ordered
BBI run between them.  This also proves that filtering out BII faces does
not skip an intermediate face or create an artificial adjacency. -/
theorem path_decomposition :
    A.path=L.fanStart P i :: (A.bbiPath P ++ [L.fanEnd P i]) := by
  cases hpath : A.path with
  | nil =>
      have hf := A.first
      simp [hpath] at hf
  | cons a xs =>
      have ha : a=L.fanStart P i := by simpa only [hpath,List.head?_cons,Option.some.injEq] using A.first
      subst a
      have hn : (L.fanStart P i::xs).Nodup := hpath ▸ A.nodup
      have hxsne : xs≠[] := by
        intro he
        have hlen := A.length_ge_two
        simp only [hpath,he,List.length_cons,List.length_nil] at hlen
        omega
      have hlast : xs.getLast?=some (L.fanEnd P i) := by
        cases xs with
        | nil => exact False.elim (hxsne rfl)
        | cons b ys => simpa [hpath] using A.last
      have hfilter : A.bbiPath P=xs.filter (fun x => decide (x≠L.fanEnd P i)) := by
        rw [bbiPath,hpath,List.filter_cons]
        have hstartBII : IsBII P (L.fanStart P i).val.val :=
          (L.fanFace_BII_iff P i _).2 (Or.inl rfl)
        simp only [hstartBII,not_true_eq_false,decide_false,Bool.false_eq_true,ite_false]
        apply List.filter_congr
        intro f hf
        have hfstart : f≠L.fanStart P i := by
          intro h
          subst f
          exact (List.nodup_cons.mp hn).1 hf
        simp [L.fanFace_BII_iff P i f,hfstart]
      rw [hfilter,filter_except_last xs (L.fanEnd P i) hn.tail hlast]

theorem path_faces_decomposition :
    A.path.map Subtype.val = L.circleSupport P ((finRotate L.branch.k).symm i) ::
      (A.bbi P ++ [L.circleSupport P i]) := by
  rw [A.path_decomposition P]
  simp [bbi,DiskCovering.N18.Lower.Classification.ActualDisk.RawInnerLabeling.fanStart,DiskCovering.N18.Lower.Classification.ActualDisk.RawInnerLabeling.fanEnd]

/-- The ordered run has literal BI adjacency with both of its endpoint
faces.  Every pair refers to the same actual shared edge. -/
theorem adjacent_path_faces {f g : L.FanFace P i}
    (hfg : s(f,g)∈(A.path.zip A.path.tail).map (fun ab => s(ab.1,ab.2))) :
    ∃! e : Sym2 (Vertex P), IsBI P e ∧
      incident P f.val.val e ∧ incident P g.val.val e :=
  mixed_shared_edge_unique P ((A.adjacent f g).2 hfg)

end ActualMixedFan

namespace RawInnerLabeling

variable (L : RawInnerLabeling P)

theorem BBI_unique_fan (f : MixedFace P) (hf : ¬IsBII P f.val) :
    ∃! i : Fin L.branch.k, f∈(actualMixedFan P L i).bbi P := by
  obtain ⟨v,hvf,hvi⟩ := f.property.1
  obtain ⟨i,hi⟩ := L.mixed_inner_on_circle P f hvf hvi
  have hmem : f∈(actualMixedFan P L i).bbi P :=
    ((actualMixedFan P L i).bbi_mem_iff P f).2 ⟨hf,hi ▸ hvf⟩
  refine ⟨i,hmem,?_⟩
  intro j hj
  have hjv := ((actualMixedFan P L j).bbi_mem_iff P f).1 hj |>.2
  have hiv := ((actualMixedFan P L i).bbi_mem_iff P f).1 hmem |>.2
  exact L.circle.injective (mixed_not_BII_inner_unique P f hf hjv hiv
    (L.circle_vertex_inner P j) (L.circle_vertex_inner P i))

theorem mixed_faces_partition (f : MixedFace P) :
    (∃! i : Fin L.branch.k, f=L.circleSupport P i) ∨
      (∃! i : Fin L.branch.k, f∈(actualMixedFan P L i).bbi P) := by
  by_cases hf : IsBII P f.val
  · left
    obtain ⟨i,hi⟩ := (L.BII_iff_circleSupport P f).1 hf
    refine ⟨i,hi,?_⟩
    intro j hj
    exact L.circleSupport_injective P (hj.symm.trans hi)
  · exact Or.inr (L.BBI_unique_fan P f hf)

theorem fan_BBI_disjoint {i j : Fin L.branch.k} (hij : i≠j) :
    Disjoint ((actualMixedFan P L i).bbi P).toFinset
      ((actualMixedFan P L j).bbi P).toFinset := by
  apply Finset.disjoint_left.mpr
  intro f hfi hfj
  have hfi' := List.mem_toFinset.mp hfi
  have hfj' := List.mem_toFinset.mp hfj
  have hBBI := ((actualMixedFan P L i).bbi_mem_iff P f).1 hfi' |>.1
  obtain ⟨q,_,hu⟩ := L.BBI_unique_fan P f hBBI
  exact hij ((hu i hfi').trans (hu j hfj').symm)

theorem fan_BBI_ne_support (i j : Fin L.branch.k) :
    L.circleSupport P i∉(actualMixedFan P L j).bbi P := by
  intro h
  exact (((actualMixedFan P L j).bbi_mem_iff P _).1 h).1 (L.circleSupport_BII P i)

end RawInnerLabeling

end
end DiskCovering.N18.Lower.Classification.ActualDisk
