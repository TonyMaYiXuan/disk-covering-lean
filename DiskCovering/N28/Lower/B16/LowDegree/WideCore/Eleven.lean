module

public import DiskCovering.N28.Lower.B16.LowDegree.WideCore.Span

@[expose] public section

namespace DiskCovering.N28.Lower.B16.LowDegree.WideCore
open Root (upperRadius)
open DiskCovering.N28.Lower.Classification.ActualCentral DiskCovering.N28.Lower.B16.Classification.ActualCentral Geometry.CentralPatch.CentralRootBlock Geometry.CentralPatch.CentralPatchEuler Geometry.CentralPatch.CentralBarrier
open Geometry.UnitDiskVoronoi DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.N28.Lower.Classification.OneDeepPatch
open DiskCovering.N28.Lower.B16.LowDegree.UnmarkedRing DiskCovering.N28.Lower.Classification.AnnularReading DiskCovering.N28.Lower.B16.LowDegree.CentralPorts DiskCovering.N28.Lower.B16.LowDegree.LocalPort
open scoped BigOperators

def allSubsets := subsets (List.finRange 12)
theorem listed (f : Face) : f∈allSubsets:=subsets_complete (fun i _=>List.mem_finRange i)

def ringEdge (e : Edge) := decide (∃ i : Fin 11,e={shell i,shell (i+1)})
def sameEdge (f : Face) (p : Port 11) := decide (shell p.start∈f ∧ shell (p.start+2)∈f)
def fanFace (j : Fin 11) : Face:={shell j,shell (j+1),11}
def noFan (b : List (Port 11)) (X : Finset Face) := b.all fun p=>p.kind==0 ||
  !(p.steps.all (fun j=>decide (fanFace j∈X)))
def admissible (b : List (Port 11)) (f : Face) := decide (f.card=3) && shortSide f && shortFace f &&
    b.all (fun p=>p.kind != 0 || !sameEdge f p)
def space (b : List (Port 11)) : Space Face Edge :=
  ⟨allSubsets.filter (admissible b),allSubsets.filter (fun e=>decide (e.card=2)),
    fun e f=>decide (e⊆f),ringEdge,fun e=>if ringEdge e then 1 else 2,noFan b⟩

private def fanRow (p : Port 11) : Bool × List Face :=
  (p.kind == 0, p.steps.map fanFace)

private def avoidsFan (X : Finset Face) (row : Bool × List Face) : Bool :=
  row.1 || !(row.2.all (fun f => decide (f ∈ X)))

private theorem avoidsFan_eq (p : Port 11) (X : Finset Face) :
    avoidsFan X (fanRow p) =
      (p.kind == 0 || !(p.steps.all (fun j => decide (fanFace j ∈ X)))) := by
  simp only [avoidsFan, fanRow, List.all_map, Function.comp_def]

@[no_expose] def cachedSpace (b : List (Port 11)) : Space Face Edge :=
  let rows := b.map fanRow
  {space b with allowed := fun X => rows.all (avoidsFan X)}

theorem cachedSpace_eq (b : List (Port 11)) : cachedSpace b = space b := by
  unfold cachedSpace
  have allowed : (fun X => (b.map fanRow).all (avoidsFan X)) = noFan b := by
    funext X
    simp only [List.all_map, Function.comp_def, avoidsFan_eq, noFan]
  dsimp only
  rw [allowed]
  rfl

noncomputable section
open scoped Classical
variable {d : Fin 28 → Point} {σ : ℝ} {C : BoundaryCycle d} {A : Frame d σ C}
variable {rev : Bool} (S : Reading 11 A.rim.size rev) {z : Fin 28} (D : deepSites d={z})

private theorem placed (i : Fin 11) : (DiskCovering.N28.Lower.Classification.OneDeepPatch.chart S D).node (shell i)=DiskCovering.N28.Lower.Classification.OneDeepPatch.label A S i := by
  change (if h : i.val<11 then DiskCovering.N28.Lower.Classification.OneDeepPatch.label A S ⟨i.val,h⟩ else z)=DiskCovering.N28.Lower.Classification.OneDeepPatch.label A S i
  exact dite_eq_left i.isLt
private theorem last_node : (DiskCovering.N28.Lower.Classification.OneDeepPatch.chart S D).node 11=z := by simp [DiskCovering.N28.Lower.Classification.OneDeepPatch.chart]

private theorem rim_map (e : Edge) : ringEdge e=true ↔
    (DiskCovering.N28.Lower.Classification.OneDeepPatch.chart S D).push e∈boundaryPairs d (originalBlock A.root) := by
  let T:=DiskCovering.N28.Lower.Classification.OneDeepPatch.chart S D
  have eq (i : Fin 11) : T.push {shell i,shell (i+1)}={DiskCovering.N28.Lower.Classification.OneDeepPatch.label A S i,DiskCovering.N28.Lower.Classification.OneDeepPatch.label A S (i+1)} := by
    simp [T,DiskCovering.N28.Lower.Classification.OneDeepPatch.Chart.push,placed S D]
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
      have st : S.map (i+1)=finRotate _ j := by simpa only [Bool.false_eq_true,ite_false,finRotate_apply,i,Equiv.apply_symm_apply] using S.step i
      apply decide_eq_true
      refine ⟨i,T.push_inj ?_⟩
      rw [eq,←hh]
      simp only [DiskCovering.N28.Lower.Classification.OneDeepPatch.label,i,Equiv.apply_symm_apply,st]
    · let i:=(finRotate 11).symm (S.map.symm j)
      have nx : S.map (i+1)=j := by
        rw [←finRotate_apply]
        change S.map (finRotate 11 ((finRotate 11).symm (S.map.symm j))) = j
        rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply]
      have st : finRotate _ j=S.map i := by simpa only [ite_true,finRotate_apply,nx] using S.step i
      apply decide_eq_true
      refine ⟨i,T.push_inj ?_⟩
      rw [eq,←hh]
      simp only [DiskCovering.N28.Lower.Classification.OneDeepPatch.label,nx,←st,Finset.pair_comm]

private theorem edge_of_mem {t : Face} (ht : t∈(DiskCovering.N28.Lower.Classification.OneDeepPatch.chart S D).patch) {u v : Vertex} (hu : u∈t) (hv : v∈t) (ne : u≠v) :
    VoronoiAdjacent d ((DiskCovering.N28.Lower.Classification.OneDeepPatch.chart S D).node u) ((DiskCovering.N28.Lower.Classification.OneDeepPatch.chart S D).node v) := by
  let T:=DiskCovering.N28.Lower.Classification.OneDeepPatch.chart S D
  let f : VoronoiFace d:=⟨T.push t,(Finset.mem_filter.mp (Finset.mem_filter.mp ht).2).1⟩
  exact DiskCovering.N28.Lower.B16.LowDegree.InsideDegree.in_face A f (Finset.mem_map.mpr ⟨u,hu,rfl⟩) (Finset.mem_map.mpr ⟨v,hv,rfl⟩) (T.node.injective.ne ne)

theorem represents (h11 : A.rim.size=11) (hu : σ<upperRadius) (hn : NormalizedCover d upperRadius)
    (b : List (Port 11)) (forbidden : ∀ p∈b,¬Occurs S p) :
    (space b).Represents (DiskCovering.N28.Lower.Classification.OneDeepPatch.chart S D).patch := by
  let T:=DiskCovering.N28.Lower.Classification.OneDeepPatch.chart S D
  have guard {e : Edge} (h : e.card=2) (active : ringEdge e=true ∨ 0<(DiskCovering.N28.Lower.Classification.OneDeepPatch.Chart.cofaces T.patch e).card) :
      (DiskCovering.N28.Lower.Classification.OneDeepPatch.Chart.cofaces T.patch e).card=if ringEdge e then 1 else 2 := by
    have cond:=rim_map S D e
    have phys:=T.physical_edge e (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,h⟩)
      (active.imp cond.mp id)
    have count := T.incidence e phys
    change (DiskCovering.N28.Lower.Classification.OneDeepPatch.Chart.cofaces T.patch e).card = (if T.push e ∈ boundaryPairs d (originalBlock A.root) then 1 else 2) at count
    by_cases ring : ringEdge e = true
    · rw [ite_eq_left ring]
      exact count.trans (ite_eq_left (cond.mp ring))
    · rw [ite_eq_right ring]
      exact count.trans (ite_eq_right (mt cond.mpr ring))
  refine ⟨?_,?_,?_,?_⟩
  · intro t ht
    apply List.mem_filter.mpr; refine ⟨listed t,?_⟩
    have spans:=original_spans S D h11 hu hn t ht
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
        simp only [shell,Fin.val_castLE,Fin.val_add,show (2:Fin 11).val=2 by decide] at h
        omega
      exact forbidden p hb (by simpa only [Occurs,ear,ite_true,placed,DiskCovering.N28.Lower.Classification.OneDeepPatch.label,DiskCovering.N28.Lower.B16.LowDegree.CentralPorts.label] using edge_of_mem S D ht a c ne)
    · simp [ear]
  · intro Y hY
    apply List.all_eq_true.mpr
    intro p hp
    by_cases ear : p.kind=0
    · simp [ear]
    · simp only [beq_eq_false_iff_ne.mpr ear,Bool.false_or,Bool.not_eq_true']
      apply Bool.eq_false_iff.mpr
      intro all
      apply forbidden p hp
      rw [Occurs,ite_eq_right ear]
      refine ⟨z,by simp [D],fun j hj=>?_⟩
      have seen : fanFace j∈T.patch:=hY (of_decide_eq_true (List.all_eq_true.mp all j hj))
      have neq (u : Fin 11) : shell u≠11 := by intro h; have := congrArg Fin.val h; have l:=u.isLt; simp [shell] at this; omega
      have a:=edge_of_mem S D seen (show shell j∈fanFace j by simp [fanFace]) (show 11∈fanFace j by simp [fanFace]) (neq j)
      have c:=edge_of_mem S D seen (show shell (j+1)∈fanFace j by simp [fanFace]) (show 11∈fanFace j by simp [fanFace]) (neq (j+1))
      simpa only [placed,last_node,DiskCovering.N28.Lower.Classification.OneDeepPatch.label,DiskCovering.N28.Lower.B16.LowDegree.CentralPorts.label] using And.intro a c
  · intro e he
    have h2 : e.card=2:=of_decide_eq_true (List.mem_filter.mp he).2
    by_cases pos : 0<(DiskCovering.N28.Lower.Classification.OneDeepPatch.Chart.cofaces T.patch e).card
    · exact (guard h2 (Or.inr pos)).le
    · have zero : (DiskCovering.N28.Lower.Classification.OneDeepPatch.Chart.cofaces T.patch e).card=0:=by omega
      change (DiskCovering.N28.Lower.Classification.OneDeepPatch.Chart.cofaces T.patch e).card≤_
      rw [zero]; exact Nat.zero_le _
  · intro e he active
    exact guard (of_decide_eq_true (List.mem_filter.mp he).2) active

def bans (w : List Nat) := ((DiskCovering.N28.Lower.B16.LowDegree.PaidPorts.anchors 11).filter (fun a=>a.1==w)).map Prod.snd

end
end DiskCovering.N28.Lower.B16.LowDegree.WideCore
