module

public import DiskCovering.N28.Lower.B16.LowDegree.TenSearch.Chart

import DiskCovering.N28.Lower.Classification.ShortSpans

@[expose] public section

namespace DiskCovering.N28.Lower.B16.LowDegree.TenSearch
open Root (upperRadius)
open DiskCovering.N28.Lower.Classification.ActualCentral DiskCovering.N28.Lower.B16.Classification.ActualCentral Geometry.CentralPatch.CentralRootBlock Geometry.CentralPatch.CentralPatchEuler Geometry.CentralPatch.CentralBarrier
open Geometry.UnitDiskVoronoi DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization Geometry.Rod.TwoLayerBoundaryCount Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open DiskCovering.N28.Lower.Classification.OneDeepPatch
open DiskCovering.N28.Lower.B16.LowDegree.UnmarkedRing DiskCovering.N28.Lower.Classification.AnnularReading DiskCovering.N28.Lower.B16.LowDegree.CentralPorts DiskCovering.N28.Lower.B16.LowDegree.LocalPort DiskCovering.N28.Lower.B16.LowDegree.WideCore
open scoped BigOperators

def shortSide (f : Face) := decide (∀ i j : Fin 10,shell i∈f → shell j∈f → i.val<j.val →
  7≤j.val-i.val ∨ 7≤10+i.val-j.val)
def shortFace (f : Face) := decide (∀ i j l : Fin 10,shell i∈f → shell j∈f → shell l∈f →
  i.val<j.val → j.val<l.val → 7≤j.val-i.val ∨ 7≤l.val-j.val ∨ 7≤10+i.val-l.val)
@[no_expose] def shortSideCached (f : Face) : Bool := DiskCovering.N28.Lower.Classification.ShortSpans.side shell f
@[no_expose] def shortFaceCached (f : Face) : Bool := DiskCovering.N28.Lower.Classification.ShortSpans.face shell f

@[csimp] theorem shortSide_eq_cached : shortSide = shortSideCached := by
  funext f
  unfold shortSide shortSideCached
  rw [DiskCovering.N28.Lower.Classification.ShortSpans.side_eq]

@[csimp] theorem shortFace_eq_cached : shortFace = shortFaceCached := by
  funext f
  unfold shortFace shortFaceCached
  rw [DiskCovering.N28.Lower.Classification.ShortSpans.face_eq]

def ringEdge (e : Edge) := decide (∃ i : Fin 10,e={shell i,shell (i+1)})
def sameEdge (f : Face) (p : Port 10) := decide (shell p.start∈f ∧ shell (p.start+2)∈f)
def fanFace (z : Fin 2) (j : Fin 10) : Face:={shell j,shell (j+1),deep z}
def noFan (b : List (Port 10)) (X : Finset Face) := b.all fun p=>p.kind==0 ||
  decide (∀ z:Fin 2,!(p.steps.all (fun j=>decide (fanFace z j∈X)))=true)
def admissible (b : List (Port 10)) (f : Face) := decide (f.card=3) && shortSide f && shortFace f &&
    b.all (fun p=>p.kind != 0 || !sameEdge f p)
def space (b : List (Port 10)) : Space Face Edge :=
  ⟨allSubsets.filter (admissible b),allSubsets.filter (fun e=>decide (e.card=2)),
    fun e f=>decide (e⊆f),ringEdge,fun e=>if ringEdge e then 1 else 2,noFan b⟩

private def fanRows (p : Port 10) : Bool × List (List Face) :=
  (p.kind == 0, (List.finRange 2).map (fun z => p.steps.map (fanFace z)))

private def avoidsFans (X : Finset Face) (row : Bool × List (List Face)) : Bool :=
  row.1 || row.2.all (fun fs => !(fs.all (fun f => decide (f ∈ X))))

private theorem avoidsFans_eq (p : Port 10) (X : Finset Face) :
    avoidsFans X (fanRows p) =
      (p.kind == 0 || decide (∀ z : Fin 2, !(p.steps.all (fun j => decide (fanFace z j ∈ X))) = true)) := by
  unfold avoidsFans fanRows
  congr 1
  rw [Bool.eq_iff_iff]
  have check (z : Fin 2) : (p.steps.all (fun j => decide (fanFace z j ∈ X))) =
      decide (∀ j ∈ p.steps, fanFace z j ∈ X) := by
    rw [Bool.eq_iff_iff]
    simp only [List.all_eq_true, decide_eq_true_eq]
  simp only [List.all_map, Function.comp_def, List.all_eq_true, List.mem_finRange,
    true_implies, decide_eq_true_eq, check]

/-- Precompute the small fan tests shared by all branches of a single search. -/
@[no_expose] def cachedSpace (b : List (Port 10)) : Space Face Edge :=
  let rows := b.map fanRows
  {space b with allowed := fun X => rows.all (avoidsFans X)}

theorem cachedSpace_eq (b : List (Port 10)) : cachedSpace b = space b := by
  unfold cachedSpace
  have allowed : (fun X => (b.map fanRows).all (avoidsFans X)) = noFan b := by
    funext X
    simp only [List.all_map, Function.comp_def, avoidsFans_eq, noFan]
  dsimp only
  rw [allowed]
  rfl

noncomputable section
open scoped Classical
variable {d : Fin 28 → Point} {σ : ℝ} {C : BoundaryCycle d} {A : Frame d σ C}
variable {rev : Bool} (S : Reading 10 A.rim.size rev) (L : FrameSites S)

private theorem rim_map (e : Edge) : ringEdge e=true ↔
    L.T.push e∈boundaryPairs d (originalBlock A.root) := by
  let T:=L.T
  have eq (i : Fin 10) : T.push {shell i,shell (i+1)}={DiskCovering.N28.Lower.Classification.OneDeepPatch.label A S i,DiskCovering.N28.Lower.Classification.OneDeepPatch.label A S (i+1)} := by
    simp [T,DiskCovering.N28.Lower.Classification.OneDeepPatch.Chart.push,L.onShell]
  constructor
  · intro yes
    obtain ⟨i,rfl⟩:=of_decide_eq_true yes
    rw [eq]
    exact DiskCovering.N28.Lower.B16.LowDegree.EarTip.rim_pair S i
  · intro he
    obtain ⟨edge,hm,hh⟩:=Finset.mem_image.mp he
    rw [A.rim.rim_complete] at hm
    obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp hm
    cases rev
    · let i:=S.map.symm j
      have st : S.map (i+1)=finRotate _ j := by simpa only [finRotate_apply, i, Equiv.apply_symm_apply, Bool.false_eq_true, ite_false] using S.step i
      apply decide_eq_true
      refine ⟨i,T.push_inj ?_⟩
      rw [eq,←hh]
      have atI : S.map i = j := S.map.apply_symm_apply j
      simp only [DiskCovering.N28.Lower.Classification.OneDeepPatch.label, atI, st]
    · let i:=(finRotate 10).symm (S.map.symm j)
      have nx : S.map (i+1)=j := by
        rw [← finRotate_apply]
        change S.map ((finRotate 10) ((finRotate 10).symm (S.map.symm j))) = j
        rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      have st : finRotate _ j=S.map i := by simpa only [finRotate_apply, nx, ite_true] using S.step i
      apply decide_eq_true
      refine ⟨i,T.push_inj ?_⟩
      rw [eq,←hh]
      simp only [DiskCovering.N28.Lower.Classification.OneDeepPatch.label, nx, ←st]
      exact Finset.pair_comm _ _

private theorem edge_of_mem {t : Face} (ht : t∈L.T.patch) {u v : Vertex} (hu : u∈t) (hv : v∈t) (ne : u≠v) :
    VoronoiAdjacent d (L.T.node u) (L.T.node v) :=
  (L.T.adjacent_iff _ _).mp ⟨ne,t,ht,hu,hv⟩

set_option maxHeartbeats 800000 in
theorem original_spans (h10 : A.rim.size=10) (hu : σ<upperRadius) (hn : NormalizedCover d upperRadius)
    (t : Face) (ht : t∈L.T.patch) : shortSide t=true ∧ shortFace t=true := by
  change t ∈ ((Finset.univ : Finset Vertex).powersetCard 3).filter
    (fun t => L.T.push t ∈ faceSets d (originalBlock A.root)) at ht
  have hp := (Finset.mem_filter.mp ht).2
  change L.T.push t ∈ (voronoiFaces d).filter
    (fun vertices => vertices ⊆ originalBlock A.root) at hp
  let f : VoronoiFace d := ⟨L.T.push t, (Finset.mem_filter.mp hp).1⟩
  have on (i : Fin 10) (hi : shell i∈t) : DiskCovering.N28.Lower.Classification.OneDeepPatch.label A S i∈f.val:=Finset.mem_map.mpr ⟨shell i,hi,L.onShell i⟩
  unfold shortSide shortFace
  constructor
  · apply decide_eq_true
    intro i j hi hj ij
    exact DiskCovering.N28.Lower.Classification.OneDeepPatch.side_gap S h10 hu hn f (on i hi) (on j hj) ij
  · apply decide_eq_true
    intro i j l hi hj hl ij jl
    exact DiskCovering.N28.Lower.Classification.OneDeepPatch.span_gap S h10 hu hn f (on i hi) (on j hj) (on l hl) ij jl

theorem represents (h10 : A.rim.size=10) (hu : σ<upperRadius) (hn : NormalizedCover d upperRadius)
    (b : List (Port 10)) (forbidden : ∀ p∈b,¬Occurs S p) :
    (space b).Represents L.T.patch := by
  let T:=L.T
  have guard {e : Edge} (h : e.card=2) (active : ringEdge e=true ∨ 0<(DiskCovering.N28.Lower.Classification.OneDeepPatch.Chart.cofaces T.patch e).card) :
      (DiskCovering.N28.Lower.Classification.OneDeepPatch.Chart.cofaces T.patch e).card=if ringEdge e then 1 else 2 := by
    have cond : ringEdge e = true ↔ T.push e ∈ boundaryPairs d (originalBlock A.root) :=
      rim_map S L e
    have phys:=T.physical_edge e (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,h⟩)
      (active.imp cond.mp id)
    have incidence := T.incidence e phys
    by_cases ring : ringEdge e = true
    · rw [ite_eq_left (cond.mp ring)] at incidence
      rw [ite_eq_left ring]
      exact incidence
    · rw [ite_eq_right (mt cond.mpr ring)] at incidence
      rw [ite_eq_right ring]
      exact incidence
  refine ⟨?_,?_,?_,?_⟩
  · intro t ht
    apply List.mem_filter.mpr; refine ⟨DiskCovering.N28.Lower.B16.LowDegree.WideCore.listed t,?_⟩
    have spans:=original_spans S L h10 hu hn t ht
    have three:=(Finset.mem_powersetCard.mp (Finset.mem_filter.mp ht).1).2
    simp only [admissible,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
    refine ⟨⟨⟨three,spans.1⟩,spans.2⟩,fun p hb=>?_⟩
    by_cases ear : p.kind=0
    · simp only [ear,bne_self_eq_false,Bool.false_or,Bool.not_eq_true']
      apply Bool.eq_false_iff.mpr
      intro hit
      obtain ⟨a,c⟩:=of_decide_eq_true hit
      have ne : shell p.start≠shell (p.start+2) := by
        intro eq; have h:=congrArg Fin.val eq; have hi:=p.start.isLt
        simp only [shell,Fin.val_castLE,Fin.val_add,show (2:Fin 10).val=2 by decide] at h
        omega
      have adj := edge_of_mem S L ht a c ne
      rw [L.onShell, L.onShell] at adj
      apply forbidden p hb
      rw [Occurs, ite_eq_left ear]
      exact adj
    · simp [ear]
  · intro Y hY
    apply List.all_eq_true.mpr
    intro p hp
    by_cases ear : p.kind=0
    · simp [ear]
    · simp only [beq_eq_false_iff_ne.mpr ear,Bool.false_or,decide_eq_true_eq]
      intro z
      cases all : p.steps.all (fun j => decide (fanFace z j ∈ Y))
      · rfl
      · exfalso
        apply forbidden p hp
        rw [Occurs, ite_eq_right ear]
        refine ⟨T.node (deep z), L.inDeep _ (by simp [deep]), fun j hj => ?_⟩
        have seen : fanFace z j ∈ T.patch := hY (of_decide_eq_true (List.all_eq_true.mp all j hj))
        have neq (u : Fin 10) : shell u ≠ deep z := by
          intro h
          have v := congrArg Fin.val h
          have l := u.isLt
          simp [shell, deep] at v
          omega
        have a := edge_of_mem S L seen (show shell j ∈ fanFace z j by simp [fanFace])
          (show deep z ∈ fanFace z j by simp [fanFace]) (neq j)
        have c := edge_of_mem S L seen (show shell (j+1) ∈ fanFace z j by simp [fanFace])
          (show deep z ∈ fanFace z j by simp [fanFace]) (neq (j+1))
        rw [L.onShell] at a c
        exact ⟨a, c⟩
  · intro e he
    have h2 : e.card=2:=of_decide_eq_true (List.mem_filter.mp he).2
    by_cases pos : 0<(DiskCovering.N28.Lower.Classification.OneDeepPatch.Chart.cofaces T.patch e).card
    · exact (guard h2 (Or.inr pos)).le
    · have zero : (DiskCovering.N28.Lower.Classification.OneDeepPatch.Chart.cofaces T.patch e).card=0:=by omega
      change (DiskCovering.N28.Lower.Classification.OneDeepPatch.Chart.cofaces T.patch e).card≤_
      rw [zero]; exact Nat.zero_le _
  · intro e he active
    exact guard (of_decide_eq_true (List.mem_filter.mp he).2) active

end
end DiskCovering.N28.Lower.B16.LowDegree.TenSearch
