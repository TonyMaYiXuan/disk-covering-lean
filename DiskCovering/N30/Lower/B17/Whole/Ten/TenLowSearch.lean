module

public import DiskCovering.N30.Lower.B17.Whole.Ten.TenLowShell
public import DiskCovering.N30.Lower.B17.Whole.Ten.TenContours
public import DiskCovering.N30.Lower.B17.Whole.Ten.TenHighSearch
meta import DiskCovering.N30.Lower.B17.Whole.Ten.TenLowShell
meta import DiskCovering.N30.Lower.B17.Whole.Ten.TenContours
meta import DiskCovering.N30.Lower.B17.Whole.Ten.TenHighSearch

@[expose] public section

namespace DiskCovering.N30.Lower.B17.Whole.Ten.TenLowSearch
open scoped Fin.NatCast
open DiskCovering.N30.Lower.B17.Whole.Ten.TenGraph DiskCovering.N30.Lower.B17.Whole.Ten.TenLowShell DiskCovering.N30.Lower.B17.Whole.Ten.TenContours
open DiskCovering.N30.Lower.B17.Whole.Ten.TenHighSearch (Color word readGraph restore setCell test schedules)

/-- Nonboundary edge bits use the same order as the masks of the actual
ten-shell graph. They serve only to find a candidate. The final check
compares all fourteen distinct triangles to edges of the supplied graph. -/
def edgeCode (a b : Nat) : Nat :=
  if a=b then 0
  else if a<10 ∧ b<10 then
    match slot (a:Rim) (b:Rim) with
    | some c=>2^(33+c.val)
    | none=>0
  else if 10≤a ∧ 10≤b then 2^(30+linkBit ((a-10:Nat):Deep) ((b-10:Nat):Deep))
  else 2^(min a b+10*(12-max a b))

def faceCode (p : Frame) (f : Face) : Nat :=
  let a:=index p f.1
  let b:=index p f.2.1
  let c:=index p f.2.2
  edgeCode a b ||| edgeCode b c ||| edgeCode c a

abbrev Mounted := Fin 1976 × Frame

def book : Std.HashMap Nat Mounted := Id.run do
  let mut table:= {}
  for i in List.finRange 1976 do
    let fs:=faces (seed i)
    for p in List.finRange 120 do
      let k:=fs.foldl (fun t f=>t ||| faceCode p f) 0
      table:=table.insert k (i,p)
  return table

def admissible (g : Graph) : Bool := decide (
  (∀d : Deep,4≤g.inner (.inr d) ∧ g.inner (.inr d)≤9) ∧
  (∀d e : Deep,dd g.links d e=true → ¬(g.inner (.inr d)=4 ∧ g.inner (.inr e)=4)) ∧
  g.chords.card+lower g=16+joins g.links ∧
  ∀a b : Vertex,g.adj a b=true → g.common a b=if boundary a b then 1 else 2)

def fits (g : Graph) (q : Mounted) : Bool :=
  let fs:=rows q.1 q.2
  decide (placed q.1 q.2=g) && (decide (fs.card=14) && fs.checkAll (fun t=>decide (t.card=3) && clique g t))

def terminal (g : Graph) : Bool :=
  if admissible g then (book[DiskCovering.N30.Lower.B17.Whole.Ten.TenHighSearch.key g]?).any (fits g) else true

def blocked (s : Chords) (i : Rim) := s.checkAny fun c=>decide (DiskCovering.N30.Lower.B17.Whole.Ten.TenLowCuts.skipped c i)

def options (s : Chords) (l : LowEdges) (i : Rim) : Finset Color :=
  if blocked s i then {0} else if l=7 then Finset.univ.erase 7 else Finset.univ

private theorem colors : ∀ a b c : Bool,
    (a=false → b=false → c=false → DiskCovering.N30.Lower.B17.Whole.Ten.TenHighSearch.ink a b c=0) ∧
    (DiskCovering.N30.Lower.B17.Whole.Ten.TenHighSearch.ink a b c=7 → a=true ∧ b=true ∧ c=true) := by decide +kernel

private theorem options_cover (g : Graph) (ok : Incidence g) (i : Rim) : word g i∈options g.chords g.links i := by
  unfold options
  by_cases h:blocked g.chords i=true
  · obtain ⟨c,hc,hj⟩:=(Finset.checkAny_eq_true _ _).mp h
    have zero:=ok.privateSites c hc i
    have edge (d : Deep) : g.adj (.inl i) (.inr d)=false:=zero d (of_decide_eq_true hj)
    have z0:decide (i∈g.left)=false:=edge 0
    have z1:decide (i∈g.middle)=false:=edge 1
    have z2:decide (i∈g.right)=false:=edge 2
    have zw:word g i=0:=(colors _ _ _).1 z0 z1 z2
    simp only [h,ite_true,Finset.mem_singleton]
    exact zw
  simp only [Bool.eq_false_iff.mpr h,Bool.false_eq_true,ite_false]
  split
  next tri =>
    apply Finset.mem_erase.mpr
    refine ⟨?_,Finset.mem_univ _⟩
    intro all
    obtain ⟨l,m,r⟩:=(colors _ _ _).2 all
    have ne:=ok.noClique 0 1 2 i (by rw [tri];decide) (by rw [tri];decide) (by rw [tri];decide)
      (by simpa [TenGraph.Graph.adj,TenGraph.Graph.mask] using l) (by simpa [TenGraph.Graph.adj,TenGraph.Graph.mask] using m)
    have yes:g.adj (.inl i) (.inr 2)=true:=by simpa [TenGraph.Graph.adj,TenGraph.Graph.mask] using r
    simp only [yes] at ne
    exact absurd ne (by decide)
  next=>exact Finset.mem_univ _

def scan (s : Chords) (l : LowEdges) (schedule : Nat→Finset (Vertex×Vertex)) :
    Nat→Nat→(Rim→Color)→Bool
  | 0,_,w=>terminal (readGraph s l w)
  | n+1,k,w=>(options s l (k:Rim)).checkAll fun q=>
    let next:=setCell w k q
    if (schedule (k+1)).checkAll (test (readGraph s l next)) then
      scan s l schedule n (k+1) next else true

def checked (s : Chords) (l : LowEdges) : Bool :=
  if 2≤joins l then
    let cache:=schedules s l
    scan s l (fun k=>cache.getD k ∅) 10 0 (fun _=>0) else true

/-- Every branch with a realizable prefix proceeds through the same finite
local-incidence gates as its completion. -/
private theorem survives (g : Graph) (ok : Incidence g) (n k : Nat) (w : Rim→Color)
    (total : n+k=10) (same : ∀i : Rim,i.val<k → w i=word g i)
    (run : scan g.chords g.links (fun j=>(schedules g.chords g.links).getD j ∅) n k w=true) :
    ∃q : Mounted,fits g q=true := by
  induction n generalizing k w with
  | zero =>
    have all:w=word g:=by funext i;exact same i (by have hi:=i.isLt;omega)
    have valid:admissible g=true:=decide_eq_true ⟨ok.degrees,ok.no44,ok.sparse,ok.faces⟩
    rw [scan,all,restore,terminal,valid] at run
    cases h:book[DiskCovering.N30.Lower.B17.Whole.Ten.TenHighSearch.key g]? with
    | none=>simp [h] at run
    | some q=>exact ⟨q,by simpa [h] using run⟩
  | succ n ih =>
    have bound:k<10:=by omega
    let i:Rim:=⟨k,bound⟩
    have idx:(k:Rim)=i:=by apply Fin.ext;simp [i,Fin.val_natCast,Nat.mod_eq_of_lt bound]
    let q:=word g i
    let next:=setCell w k q
    have more (j : Rim) (below : j.val<k+1) : next j=word g j := by
      by_cases eq:j.val=k
      · have e:j=i:=Fin.ext eq
        simp [next,setCell,q,e,i]
      · simp only [next,setCell,ite_eq_right eq];exact same j (by omega)
    have paid:=DiskCovering.N30.Lower.B17.Whole.Ten.TenHighSearch.pay_of_faces g ok.faces next (k+1) more
    change (DiskCovering.N30.Lower.B17.Whole.Ten.TenHighSearch.tasks g.chords g.links (k+1)).checkAll (test (readGraph g.chords g.links next))=true at paid
    have go:=(Finset.checkAll_eq_true _ _).mp run q (idx.symm ▸ options_cover g ok i)
    change (if ((schedules g.chords g.links).getD (k+1) ∅).checkAll (test (readGraph g.chords g.links next)) then
      scan _ _ _ n (k+1) next else true)=true at go
    rw [DiskCovering.N30.Lower.B17.Whole.Ten.TenHighSearch.cached _ _ _ (by omega),paid] at go
    exact ih (k+1) next (by omega) more (by simpa only [ite_true] using go)

set_option maxRecDepth 4000 in
theorem all_shells : shellList.checkAll (fun s=>(Finset.univ : Finset LowEdges).checkAll (checked s))=true := by
  native_decide

theorem coverage (g : Graph) (ok : Incidence g) (count : (triangles g).card=14) :
    ∃i : Fin 1976,∃p : Frame,placed i p=g ∧ rows i p=triangles g := by
  have row:=(Finset.checkAll_eq_true _ _).mp all_shells g.chords ok.shell
  have cell:=(Finset.checkAll_eq_true _ _).mp row g.links (Finset.mem_univ _)
  obtain ⟨⟨i,p⟩,pay⟩:=survives g ok 10 0 (fun _=>0) rfl (fun j h=>(Nat.not_lt_zero _ h).elim)
    (by simpa only [checked,ite_eq_left ok.links] using cell)
  obtain ⟨same,rest⟩:=Bool.and_eq_true_iff.mp pay
  obtain ⟨size,good⟩:=Bool.and_eq_true_iff.mp rest
  refine ⟨i,p,of_decide_eq_true same,Finset.eq_of_subset_of_card_le ?_ (by simp only [count,of_decide_eq_true size,le_refl])⟩
  intro f hf
  obtain ⟨three,edges⟩:=Bool.and_eq_true_iff.mp ((Finset.checkAll_eq_true _ _).mp good f hf)
  exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,of_decide_eq_true three⟩,edges⟩

open DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.Outer.SeventeenProfile DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree

theorem original {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
    (hk : P.size=10) (three : (deepSites M.diagram.center).card=3) (hm : M.diagram.m=30)
    (hb : M.diagram.B=17) (whole : originalBlock M.root=Q M.diagram)
    (shape : Classification.OriginalShape.Shape M P) (few : ears M.diagram≤1) :
    ∃i : Fin 1976,∃p : Frame,placed i p=raw M P hk three ∧ (rows i p).image (Finset.image (label M P hk three))=
      DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets M.diagram.center (Q M.diagram) := by
  obtain ⟨i,p,g,e⟩:=coverage _ (DiskCovering.N30.Lower.B17.Whole.Ten.TenLowShell.physical M P hk three hm hb whole few) (fourteen M P hk three hm hb whole shape)
  exact ⟨i,p,g,by rw [e,physical_triangles M P hk three hm hb whole]⟩

end DiskCovering.N30.Lower.B17.Whole.Ten.TenLowSearch
