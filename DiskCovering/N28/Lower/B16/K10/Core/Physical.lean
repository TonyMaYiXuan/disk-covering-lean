module

public import DiskCovering.N28.Lower.B16.K10.Core.Inventory
public import DiskCovering.N28.Lower.B16.K10.Core.Placement
public import DiskCovering.N28.Lower.B16.K10.Core.Rows.Block000
public import DiskCovering.N28.Lower.B16.K10.Core.Rows.Block001
public import DiskCovering.N28.Lower.B16.K10.Core.Rows.Block002
public import DiskCovering.N28.Lower.B16.K10.Core.Rows.Block003
meta import DiskCovering.N28.Lower.B16.K10.Core.Inventory
meta import DiskCovering.N28.Lower.B16.K10.Core.Placement
meta import DiskCovering.N28.Lower.B16.K10.Core.Rows.Block000
meta import DiskCovering.N28.Lower.B16.K10.Core.Rows.Block001
meta import DiskCovering.N28.Lower.B16.K10.Core.Rows.Block002
meta import DiskCovering.N28.Lower.B16.K10.Core.Rows.Block003

@[expose] public section

namespace DiskCovering.N28.Lower.B16.K10.Core.TenCore
open Geometry.Basic.UnitDiskVoronoi Geometry.UnitDiskVoronoi DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open DiskCovering.N28.Lower.Classification.ActualCentral DiskCovering.N28.Lower.B16.Classification.ActualCentral K9.NineShellGraph
open Geometry.Rod.BoundaryPhase Geometry.Radial.BoundaryPhase DiskCovering.N28.Lower.B16.CandidateEdges
open scoped Classical BigOperators

def shellSite (i : Shell) : Fin 28 := ⟨16+i.val,by omega⟩
def deepSite (c : Fin 2) : Fin 28 := ⟨26+c.val,by omega⟩
def CoreGraph.advance (s : CoreGraph) (i : Shell) := 5-s.degree i
def CoreGraph.prefix (s : CoreGraph) (i : Shell) := ((List.ofFn s.advance).take i.val).sum

def CoreGraph.Edge (s : CoreGraph) (a b : Fin 28) : Prop :=
  (∃ i : Fin 16,K9.NineShellGraph.pair a b (outer i) (outer (finRotate 16 i))) ∨
  (∃ i j : Shell,shellAdj s.cs i j=true ∧ K9.NineShellGraph.pair a b (shellSite i) (shellSite j)) ∨
  (∃ (i : Shell) (c : Fin 2),has (s.mask c) i=true ∧ K9.NineShellGraph.pair a b (deepSite c) (shellSite i)) ∨
  (s.dd=true ∧ K9.NineShellGraph.pair a b (deepSite 0) (deepSite 1)) ∨
  ∃ (i : Shell) (j : Fin 6),j.val≤s.advance i ∧
    K9.NineShellGraph.pair a b (shellSite i) (outer (Fin.ofNat 16 (s.prefix i+j.val)))

private def CoreGraph.edges (s : CoreGraph) : List (Fin 28 × Fin 28) :=
  (List.finRange 16).map (fun i => (outer i,outer (finRotate 16 i))) ++
  (List.finRange 10).flatMap (fun i => ((List.finRange 10).filter (shellAdj s.cs i)).map
    fun j => (shellSite i,shellSite j)) ++
  (List.finRange 2).flatMap (fun c => ((List.finRange 10).filter (has (s.mask c))).map
    fun i => (deepSite c,shellSite i)) ++
  (if s.dd then [(deepSite 0,deepSite 1)] else []) ++
  (List.finRange 10).flatMap (fun i =>
    let advance := s.advance i
    let start := s.prefix i
    ((List.finRange 6).filter fun j => j.val≤advance).map
      fun j => (shellSite i,outer (Fin.ofNat 16 (start+j.val))))

private theorem CoreGraph.edges_sound {s : CoreGraph} {a b : Fin 28} {e : Fin 28 × Fin 28}
    (he : e∈s.edges) (h : K9.NineShellGraph.pair a b e.1 e.2) : s.Edge a b := by
  simp only [CoreGraph.edges,List.mem_append] at he
  rcases he with (((he|he)|he)|he)|he
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp he
    exact Or.inl ⟨i,h⟩
  · obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp he
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
    exact Or.inr (Or.inl ⟨i,j,(List.mem_filter.mp hj).2,h⟩)
  · obtain ⟨c,_,hc⟩ := List.mem_flatMap.mp he
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hc
    exact Or.inr (Or.inr (Or.inl ⟨i,c,(List.mem_filter.mp hi).2,h⟩))
  · cases hb : s.dd <;> simp [hb] at he
    subst e
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hb,h⟩)))
  · obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp he
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
    exact Or.inr (Or.inr (Or.inr (Or.inr ⟨i,j,of_decide_eq_true (List.mem_filter.mp hj).2,h⟩)))

def batches : List (Exact.Certificate.CompactData.Payload × List Nat) :=
  [(Rows.TenCore.Block000.payload,Rows.TenCore.Block000.keys),(Rows.TenCore.Block001.payload,Rows.TenCore.Block001.keys),
   (Rows.TenCore.Block002.payload,Rows.TenCore.Block002.keys),(Rows.TenCore.Block003.payload,Rows.TenCore.Block003.keys)]

private theorem checked (b) (hb : b∈batches) : DiskCovering.N28.Lower.B16.K10.Core.TenCore.Energy.accepts b.1 b.2=true := by
  simp only [batches,List.mem_cons,List.not_mem_nil,or_false] at hb
  rcases hb with rfl|rfl|rfl|rfl
  · exact Rows.TenCore.Block000.accepted
  · exact Rows.TenCore.Block001.accepted
  · exact Rows.TenCore.Block002.accepted
  · exact Rows.TenCore.Block003.accepted

private def available : List DiskCovering.N28.Lower.B16.K10.Core.TenCore.Energy.Witness := batches.flatMap fun b => (DiskCovering.N28.Lower.B16.K10.Core.TenCore.Energy.parse b.1).getD []

private theorem available_checked {r : Row} {w : DiskCovering.N28.Lower.B16.K10.Core.TenCore.Energy.Witness} (h : available.find? (fun v => v.key==r.graph)=some w) :
    DiskCovering.N28.Lower.B16.K10.Core.TenCore.Energy.acceptsRow w=true := by
  have member : w∈available := List.mem_of_find?_eq_some h
  unfold available at member
  obtain ⟨b,hb,hm⟩ := List.mem_flatMap.mp member
  cases hp : DiskCovering.N28.Lower.B16.K10.Core.TenCore.Energy.parse b.1 with
  | none => simp only [hp,Option.getD_none,List.not_mem_nil] at hm
  | some ws =>
    have hc := checked b hb
    rw [DiskCovering.N28.Lower.B16.K10.Core.TenCore.Energy.accepts,hp,Option.any_some] at hc
    exact List.all_eq_true.mp (Bool.and_eq_true_iff.mp hc).2 w (by simpa only [hp,Option.getD_some] using hm)

private def chosen (prices : List DiskCovering.N28.Lower.B16.K10.Core.TenCore.Energy.Witness) (r : Row) := prices.find? fun w => w.key==r.graph
private def lookup (readings : List Row) (s : CoreGraph) := readings.find? fun r => r.key==key s
private def Row.cut (r : Row) : CyclicMap 16 := ⟨r.shift,r.reverse⟩
private def Row.port (r : Row) (i : Fin 16) : Fin 16 := DiskCovering.N28.Lower.B16.FlatPlacement.index r.cut i

private def Fits (s : CoreGraph) (r : Row) (w : DiskCovering.N28.Lower.B16.K10.Core.TenCore.Energy.Witness) : Prop :=
  (∀ i : Fin 16, ({r.raw (DiskCovering.N28.Lower.B16.FlatPlacement.rim i),r.raw (DiskCovering.N28.Lower.B16.FlatPlacement.rim (finRotate 16 i))}:Finset (Fin 28))=
      {outer (r.port i),outer ((r.port i)+1)}) ∧
    ∀ f : Fin 38, let v:=fun j => r.raw (DiskCovering.N28.Lower.B16.K10.Core.TenCore.Energy.corners w f j)
    s.Edge (v 0) (v 1) ∧ s.Edge (v 1) (v 2) ∧ s.Edge (v 2) (v 0)
private def checkFits (s : CoreGraph) (r : Row) (w : DiskCovering.N28.Lower.B16.K10.Core.TenCore.Energy.Witness) : Bool :=
  let edges := s.edges
  let hasEdge (a b : Fin 28) := edges.any (fun e => decide (K9.NineShellGraph.pair a b e.1 e.2))
  (List.finRange 16).all (fun i => decide
    (({r.raw (DiskCovering.N28.Lower.B16.FlatPlacement.rim i),r.raw (DiskCovering.N28.Lower.B16.FlatPlacement.rim (finRotate 16 i))}:Finset (Fin 28))=
      {outer (r.port i),outer ((r.port i)+1)})) &&
  (List.finRange 38).all (fun f =>
    let v := fun j => r.raw (DiskCovering.N28.Lower.B16.K10.Core.TenCore.Energy.corners w f j)
    hasEdge (v 0) (v 1) && hasEdge (v 1) (v 2) && hasEdge (v 2) (v 0))

private theorem fits_of_check {s : CoreGraph} {r : Row} {w : DiskCovering.N28.Lower.B16.K10.Core.TenCore.Energy.Witness}
    (h : checkFits s r w=true) : Fits s r w := by
  obtain ⟨rim,faces⟩ := Bool.and_eq_true_iff.mp h
  refine ⟨fun i => of_decide_eq_true (List.all_eq_true.mp rim i (List.mem_finRange i)),fun f => ?_⟩
  obtain ⟨ab_bc,ca⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp faces f (List.mem_finRange f))
  obtain ⟨ab,bc⟩ := Bool.and_eq_true_iff.mp ab_bc
  have accepted {a b : Fin 28} (ok : s.edges.any (fun e => decide (K9.NineShellGraph.pair a b e.1 e.2))=true) :
      s.Edge a b := by
    obtain ⟨e,he,yes⟩ := List.any_eq_true.mp ok
    exact CoreGraph.edges_sound he (of_decide_eq_true yes)
  exact ⟨accepted ab,accepted bc,accepted ca⟩

private def checkMatch (readings : List Row) (prices : List DiskCovering.N28.Lower.B16.K10.Core.TenCore.Energy.Witness) (s : CoreGraph) : Bool :=
  (lookup readings s).any (fun r => (chosen prices r).any (checkFits s r))

private theorem checkMatch_sound {readings : List Row} {prices : List DiskCovering.N28.Lower.B16.K10.Core.TenCore.Energy.Witness} {s : CoreGraph}
    (h : checkMatch readings prices s=true) : ∃ r w, chosen prices r=some w ∧ Fits s r w := by
  obtain ⟨r,_,hr⟩ := (Option.any_eq_true _ (lookup readings s)).mp h
  obtain ⟨w,hw,ok⟩ := (Option.any_eq_true (checkFits s r) (chosen prices r)).mp hr
  exact ⟨r,w,hw,fits_of_check ok⟩

set_option maxRecDepth 65536 in
private theorem all_matched : allCores.all (checkMatch rows available)=true := by native_decide

attribute [local irreducible] allCores rows available lookup chosen checkFits

private theorem matched (s : CoreGraph) (h : admissible s) : ∃ r w, Fits s r w ∧ DiskCovering.N28.Lower.B16.K10.Core.TenCore.Energy.acceptsRow w=true := by
  have ok := (List.all_eq_true (l:=allCores) (p:=checkMatch rows available)).mp all_matched s (complete s h)
  obtain ⟨r,w,hw,fit⟩ := checkMatch_sound (readings:=rows) (prices:=available) (s:=s) ok
  unfold chosen at hw
  exact ⟨r,w,fit,available_checked (r:=r) hw⟩

noncomputable section
variable {d : Fin 28 → Point} {C : BoundaryCycle d}

structure IndexedChart (C : BoundaryCycle d) (edge : Fin 28 → Fin 28 → Prop) where
  read : Fin 16 ≃ Fin C.count
  next : ∀ i,read (i+1)=C.next (read i)
  label : Fin 28 → Fin 28
  owner : ∀ i,label (outer i)=C.owner (read i)
  neighbors : ∀ a b,edge a b → VoronoiAdjacent d (label a) (label b)

theorem match_chart (s : CoreGraph) (h : admissible s) (G : IndexedChart C s.Edge) (h16 : C.count=16) :
    ∃ w,DiskCovering.N28.Lower.B16.K10.Core.TenCore.Energy.acceptsRow w=true ∧ Nonempty (DiskCovering.N28.Lower.B16.FlatPlacement.Placement C (DiskCovering.N28.Lower.B16.K10.Core.TenCore.Energy.corners w)) := by
  obtain ⟨r,w,fit,accepted⟩ := matched s h
  refine ⟨w,accepted,⟨⟨h16,G.label ∘ r.raw,DiskCovering.N28.Lower.B16.FlatPlacement.rotateTo (G.read 0) r.cut,?_,?_⟩⟩⟩
  · intro i
    have he := congrArg (Finset.image G.label) (fit.1 i)
    simpa only [Function.comp_apply,Finset.image_insert,Finset.image_singleton,G.owner,G.next,
      Row.port,DiskCovering.N28.Lower.B16.FlatPlacement.rebased_owner h16 G.read G.next] using he
  · intro f
    obtain ⟨l,m,n⟩ := fit.2 f
    exact ⟨G.neighbors _ _ l,G.neighbors _ _ m,G.neighbors _ _ n⟩

end
end DiskCovering.N28.Lower.B16.K10.Core.TenCore
