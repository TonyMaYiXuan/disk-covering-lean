module

public import DiskCovering.N30.Lower.B17.Whole.Eleven.ElevenRules
public import DiskCovering.N30.Lower.B17.Shape
meta import DiskCovering.N30.Lower.B17.Whole.Eleven.ElevenRules
meta import DiskCovering.N30.Lower.B17.Shape

@[expose] public section

namespace DiskCovering.N30.Lower.B17.Whole.Ten.TenGraph
open Fin.NatCast
open scoped BigOperators

abbrev Rim := Fin 10
abbrev Deep := Fin 3
abbrev Vertex := Rim ⊕ Deep
abbrev Chord := Fin 20
abbrev RimSet := Finset Rim
abbrev Chords := Finset Chord

def ends (c : Chord) : Rim×Rim := (↑(c.val%10),↑(c.val%10+2+c.val/10))
def ring (i j : Rim) := decide (i+1=j ∨ j+1=i)
def slot (i j : Rim) : Option Chord :=
  if i+2=j then some (↑i.val : Chord) else if j+2=i then some (↑j.val : Chord) else
  if i+3=j then some (↑(10+i.val) : Chord) else if j+3=i then some (↑(10+j.val) : Chord) else none
def rimEdge (c : Chords) (i j : Rim) : Bool := ring i j || (slot i j).any fun a=>a∈c

def rimPair (i : Rim) : Finset Rim := {i,i+1}
def chordPair (t : Chord) : Finset Rim := {(ends t).1,(ends t).2}
theorem slot_rules : Function.Injective rimPair ∧ Function.Injective chordPair ∧
    (∀i t,rimPair i≠chordPair t) ∧
    (∀i j : Rim,ring i j=true ↔ ∃r : Rim,({i,j}:Finset _)=rimPair r) ∧
    (∀i j t,slot i j=some t ↔ ({i,j}:Finset _)=chordPair t) ∧
    ∀i j : Rim,i≠j → ring i j=false → slot i j=none → 4≤(j-i).val ∧ (j-i).val≤6:=by
  decide +kernel

abbrev LowEdges := Fin 8
def linkBit (d e : Deep) : ℕ := if d+e=1 then 0 else if d+e=2 then 1 else 2
def dd (l : LowEdges) (d e : Deep) := decide (d≠e) && l.val.testBit (linkBit d e)
def joins (l : LowEdges) := (Finset.univ.filter fun i : Fin 3=>l.val.testBit i.val).card

structure Graph where
  chords : Chords
  left : RimSet
  middle : RimSet
  right : RimSet
  links : LowEdges
  deriving DecidableEq
def Graph.mask (g : Graph) (d : Deep) := if d=0 then g.left else if d=1 then g.middle else g.right

def Graph.adj (g : Graph) : Vertex→Vertex→Bool
  | .inl i,.inl j=>rimEdge g.chords i j
  | .inl i,.inr d | .inr d,.inl i=>decide (i∈g.mask d)
  | .inr d,.inr e=>dd g.links d e
def boundary : Vertex→Vertex→Bool
  | .inl i,.inl j=>ring i j
  | _,_=>false
def Graph.inner (g : Graph) (v : Vertex) := (Finset.univ.filter (fun u=>g.adj v u=true)).card
def Graph.common (g : Graph) (a b : Vertex) := (Finset.univ.filter (fun t=>g.adj a t && g.adj b t)).card
def lower (g : Graph) := ∑d : Deep,g.inner (.inr d)

structure Valid (g : Graph) : Prop where
  six : ∀d : Deep,6≤g.inner (.inr d)
  sparse : g.chords.card + lower g = 16+joins g.links
  faces : ∀a b,g.adj a b=true → g.common a b=if boundary a b then 1 else 2
end DiskCovering.N30.Lower.B17.Whole.Ten.TenGraph

namespace DiskCovering.N30.Lower.B17.Whole.Ten.TenGraph
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.Outer.SeventeenProfile DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open scoped BigOperators Classical
noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
variable (hk : P.size=10) (two : (deepSites M.diagram.center).card=3)
abbrev shell (i : Rim) := P.vertex (i.cast hk.symm)
abbrev deep : Deep ↪ Fin M.diagram.m := ((deepSites M.diagram.center).orderEmbOfFin two).toEmbedding
def label : Vertex→Fin M.diagram.m := Sum.elim (shell M P hk) (deep M two)

theorem low_mem (d : Deep) : deep M two d∈deepSites M.diagram.center:=Finset.orderEmbOfFin_mem _ _ _
theorem shell_mem (i : Rim) : shell M P hk i∈shellSites M.diagram.center:=(Finset.mem_inter.mp (P.vertex_mem _)).2
theorem rim_step (i : Rim) : (i+1).cast hk.symm=finRotate P.size (i.cast hk.symm):=by
  apply Fin.ext
  simp only [Fin.val_cast,DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val,Fin.val_add,Fin.val_one,hk]
theorem owned (u : Vertex) : label M P hk two u∈Q M.diagram:=by
  cases u with
  | inl i=>exact (Finset.mem_filter.mp (shell_mem M P hk i)).1
  | inr d=>exact (Finset.mem_sdiff.mp (low_mem M two d)).1

theorem distinct : Function.Injective (label M P hk two):=by
  rintro (a|a) (b|b) eq
  · have h:=P.vertex.injective eq
    exact congrArg Sum.inl (Fin.ext (by simpa [Fin.val_cast] using congrArg Fin.val h))
  · dsimp only [label,Sum.elim] at eq
    exact ((Finset.mem_sdiff.mp (low_mem M two b)).2 (eq ▸ shell_mem M P hk a)).elim
  · dsimp only [label,Sum.elim] at eq
    exact ((Finset.mem_sdiff.mp (low_mem M two a)).2 (eq.symm ▸ shell_mem M P hk b)).elim
  · exact congrArg Sum.inr ((deep M two).injective eq)

theorem all_sites (hm : M.diagram.m=30) (hb : M.diagram.B=17) :
    Finset.univ.image (label M P hk two)=Q M.diagram:=by
  apply Finset.eq_of_subset_of_card_le
  · intro v h;obtain ⟨u,_,rfl⟩:=Finset.mem_image.mp h;exact owned M P hk two u
  · rw [Finset.card_image_of_injective _ (distinct M P hk two),Finset.card_univ,Fintype.card_sum,
      Fintype.card_fin,Fintype.card_fin]
    have ar:=owner_partition M.diagram
    change (interiorSites M.diagram.center).card≤10+3
    omega

theorem counts (hm : M.diagram.m=30) (hb : M.diagram.B=17) (pred : Fin M.diagram.m→Prop) [DecidablePred pred] :
    ((Q M.diagram).filter pred).card=(Finset.univ.filter (fun v=>pred (label M P hk two v))).card:=by
  let f:=label M P hk two
  have eq : (Q M.diagram).filter pred=(Finset.univ.filter (fun v=>pred (f v))).image f:=by
    rw [←all_sites M P hk two hm hb]
    ext v
    constructor
    · rintro h
      obtain ⟨m,yes⟩:=Finset.mem_filter.mp h
      obtain ⟨u,_,rfl⟩:=Finset.mem_image.mp m
      exact Finset.mem_image.mpr ⟨u,Finset.mem_filter.mpr ⟨Finset.mem_univ _,yes⟩,rfl⟩
    · intro h;obtain ⟨u,m,rfl⟩:=Finset.mem_image.mp h
      exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _),(Finset.mem_filter.mp m).2⟩
  rw [eq,Finset.card_image_of_injective _ (distinct M P hk two)]

def rawPairs : Finset (Finset Vertex) := Finset.univ.image fun i : Rim=>
  ({Sum.inl i,Sum.inl (i+1)} : Finset Vertex)

private theorem pair_test : ∀a b : Vertex,({a,b}:Finset _)∈rawPairs ↔ boundary a b=true:=by decide +kernel

theorem rim_pairs (whole : originalBlock M.root=Q M.diagram) (a b : Vertex) :
    {label M P hk two a,label M P hk two b}∈DiskCovering.Geometry.CentralPatch.CentralPatchEuler.boundaryPairs M.diagram.center (Q M.diagram) ↔
      boundary a b=true:=by
  let f:=label M P hk two
  have all : DiskCovering.Geometry.CentralPatch.CentralPatchEuler.boundaryPairs M.diagram.center (Q M.diagram)=rawPairs.image (Finset.image f):=by
    rw [←whole,DiskCovering.Geometry.CentralPatch.CentralPatchEuler.boundaryPairs,P.rim_complete,Finset.image_image,rawPairs,Finset.image_image]
    change Finset.univ.image (fun i=>({P.vertex i,P.vertex (finRotate P.size i)}:Finset _))=
      Finset.univ.image (fun i : Rim=>Finset.image f {Sum.inl i,Sum.inl (i+1)})
    ext e
    simp only [Finset.mem_image,Finset.mem_univ,true_and,Finset.image_insert,Finset.image_singleton,f,label,Sum.elim_inl]
    constructor
    · rintro ⟨i,rfl⟩
      refine ⟨i.cast hk,?_⟩
      dsimp only [shell]
      rw [rim_step M P hk (i.cast hk)]
      simp only [Fin.cast_cast,Fin.cast_eq_self]
    · rintro ⟨i,rfl⟩;exact ⟨i.cast hk.symm,by rw [←rim_step M P hk i]⟩
  rw [all,←pair_test]
  change ({f a,f b}:Finset _)∈rawPairs.image (Finset.image f) ↔ _
  constructor
  · intro m
    obtain ⟨e,he,eq⟩:=Finset.mem_image.mp m
    have same : e=({a,b}:Finset _):=Finset.image_injective (distinct M P hk two)
      (by simpa only [Finset.image_insert,Finset.image_singleton] using eq)
    exact same ▸ he
  · intro h
    exact Finset.mem_image.mpr ⟨{a,b},h,by simp⟩

end
end DiskCovering.N30.Lower.B17.Whole.Ten.TenGraph

namespace DiskCovering.N30.Lower.B17.Whole.Ten.TenGraph
open Root (radius_lt_upperRadius)
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.Outer.SeventeenProfile DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary
open DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open Fin.NatCast
open scoped BigOperators Classical
noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
variable (hk : P.size=10) (two : (deepSites M.diagram.center).card=3)
def encode (f : Deep→Deep→Bool) : LowEdges := ↑((if f 0 1 then 1 else 0)+(if f 0 2 then 2 else 0)+(if f 1 2 then 4 else 0))
private theorem restored : ∀f : Deep→Deep→Bool,(∀i j,f i j=f j i) → (∀i,f i i=false) →
    ∀i j,dd (encode f) i j=f i j:=by native_decide

def raw : Graph :=
  let adj:=VoronoiAdjacent M.diagram.center
  let S:=shell M P hk
  let T:=deep M two
  ⟨Finset.univ.filter (fun c=>adj (S (ends c).1) (S (ends c).2)),
    Finset.univ.filter (fun i=>adj (S i) (T 0)),
    Finset.univ.filter (fun i=>adj (S i) (T 1)),Finset.univ.filter (fun i=>adj (S i) (T 2)),
    encode (fun d e=>decide (adj (T d) (T e)))⟩

include hk in
theorem no_long (hm : M.diagram.m=30) (hb : M.diagram.B=17)
    (whole : originalBlock M.root=Q M.diagram) (a b : Fin P.size)
    (lo : 4 ≤ (b-a).val) (hi : (b-a).val ≤ P.size-4) :
    ¬ VoronoiAdjacent M.diagram.center (P.vertex a) (P.vertex b) := by
  let i : Rim := a.cast hk
  let j : Rim := b.cast hk
  let k : Rim := j-i
  have val : k.val=(b-a).val := by simp only [k,i,j,Fin.val_sub,Fin.val_cast,hk]
  have low : 4 ≤ k.val := val.symm ▸ lo
  have high : k.val ≤ 6 := by rw [val]; omega
  have excluded : ∀ k : Rim,4 ≤ k.val → k.val ≤ 6 →
      B18.K10.B18Actual.TenCuts.ProperChord k ∧ ¬(k=2 ∨ k=3) ∧ ¬(k= -2 ∨ k= -3) := by decide +kernel
  obtain ⟨proper,notLeft,notRight⟩ := excluded k low high
  intro edge
  have same : i+k=j := by dsimp [k]; abel
  have a0 : B18.K10.B18Actual.TenCuts.vertex M P hk i 0=P.vertex a := by
    simp [B18.K10.B18Actual.TenCuts.vertex,B18.K10.B18Actual.TenCuts.site,i]
  have bk : B18.K10.B18Actual.TenCuts.vertex M P hk i k=P.vertex b := by
    simp only [B18.K10.B18Actual.TenCuts.vertex,B18.K10.B18Actual.TenCuts.site,same,j,Fin.cast_cast,Fin.cast_eq_self]
  have span := Classification.ShortCaps.mixed_span_seventeen M.diagram hb hm.le
    (M.diagram.rho_lt.trans radius_lt_upperRadius)
  obtain ⟨W,_,short,_⟩ := B18.K10.B18Actual.TenCuts.actual_chord M P hk i (Or.inl rfl)
    hm (Or.inl hb) span whole k proper (a0.symm ▸ bk.symm ▸ edge)
  exact short.elim (fun a => notLeft a.1) (fun b => notRight b.1)

theorem physical_edges (hm : M.diagram.m=30) (hb : M.diagram.B=17) (whole : originalBlock M.root=Q M.diagram)
    (a b : Vertex) :
    (raw M P hk two).adj a b=true ↔ VoronoiAdjacent M.diagram.center (label M P hk two a) (label M P hk two b):=by
  classical
  let D:=M.diagram
  let S:=shell M P hk
  let T:=deep M two
  let g:=raw M P hk two
  let adj:=VoronoiAdjacent D.center
  have ringReal {i j : Rim} (ri : ring i j=true) : adj (S i) (S j):=by
    have pr:=(rim_pairs M P hk two whole (.inl i) (.inl j)).mpr ri
    exact (pair_mem_voronoiEdges_iff _ _ _).mp
      (Finset.mem_filter.mp (DiskCovering.Geometry.CentralPatch.CentralPatchEuler.boundaryPairs_subset D.normalizedCover _ pr)).1
  have ch (i j : Rim) (c : Chord) (id : slot i j=some c) : c∈g.chords ↔ adj (S i) (S j):=by
    have pair:=(slot_rules.2.2.2.2.1 i j c).mp id
    have yes : ({S i,S j}:Finset _)= {S (ends c).1,S (ends c).2}:=by
      simpa only [chordPair,Finset.image_insert,Finset.image_singleton] using congrArg (Finset.image S) pair
    simp only [g,raw,Finset.mem_filter,Finset.mem_univ,true_and]
    change adj (S (ends c).1) (S (ends c).2) ↔ adj (S i) (S j)
    exact (pair_mem_voronoiEdges_iff _ _ _).symm.trans
      ((Iff.of_eq (congrArg (fun p=>p∈voronoiEdges D.center) yes.symm)).trans (pair_mem_voronoiEdges_iff _ _ _))
  have ss (i j : Rim) : rimEdge g.chords i j=true ↔ adj (S i) (S j):=by
    cases ri:ring i j
    · cases se:slot i j with
      | some c=>simp only [rimEdge,ri,se,Option.any_some,Bool.false_or,decide_eq_true_eq];exact ch i j c se
      | none=>
        simp only [rimEdge,ri,se,Option.any_none,Bool.or_self,Bool.false_eq_true,false_iff]
        intro t
        obtain ⟨lo,hi⟩:=slot_rules.2.2.2.2.2 i j (fun e=>t.1 (congrArg S e)) ri se
        have sub : ∀i j : Rim,((j.cast hk.symm)-(i.cast hk.symm)).val=(j-i).val:=by
          intro u v;simp only [Fin.val_sub,Fin.val_cast,hk]
        exact no_long M P hk hm hb whole (i.cast hk.symm) (j.cast hk.symm)
          (by rw [sub];exact lo) (by rw [sub,hk];exact hi) t
    · simp only [rimEdge,ri,Bool.true_or,true_iff];exact ringReal ri
  have sd (i : Rim) (d : Deep) : i∈g.mask d ↔ adj (S i) (T d):=by
    fin_cases d <;> simp [g,Graph.mask,raw,adj,S,T,D]
  rcases a with i|d <;> rcases b with j|e
  · exact ss i j
  · simpa only [Graph.adj,decide_eq_true_eq,g,adj,S,T,D,label,Sum.elim] using sd i e
  · simpa only [Graph.adj,decide_eq_true_eq,g,adj,S,T,D,label,Sum.elim] using (sd j d).trans
      ⟨Classification.TwoDeepEdge.symmetry,Classification.TwoDeepEdge.symmetry⟩
  · let f (d e : Deep):=decide (adj (T d) (T e))
    have sym (d e : Deep) : f d e=f e d:=Bool.eq_iff_iff.mpr (by
      simp only [f,decide_eq_true_eq];exact ⟨Classification.TwoDeepEdge.symmetry,Classification.TwoDeepEdge.symmetry⟩)
    have free (d : Deep) : f d d=false:=decide_eq_false (fun h=>h.1 rfl)
    dsimp only [Graph.adj,raw]
    rw [restored f sym free d e]
    simp [f,adj,D,T,label,Sum.elim]

theorem geometry (hm : M.diagram.m=30) (hb : M.diagram.B=17) (whole : originalBlock M.root=Q M.diagram)
    :
    let g:=raw M P hk two
    (∀d : Deep,g.inner (.inr d)=(neighbors M.diagram.center (deep M two d)).card) ∧
    (∀i : Rim,g.inner (.inl i)+B15.PositiveCells.ShellFan.width M P whole (i.cast hk.symm)+1=
      (neighbors M.diagram.center (shell M P hk i)).card) ∧
    ∀a b,g.adj a b=true → g.common a b=if boundary a b then 1 else 2:=by
  classical
  let D:=M.diagram
  let name:=label M P hk two
  let g:=raw M P hk two
  have eq:=physical_edges M P hk two hm hb whole
  refine ⟨?_,?_,?_⟩
  · intro d
    have ct:=counts M P hk two hm hb (VoronoiAdjacent D.center (name (.inr d)))
    have mem:=low_mem M two d
    have all : (Q D).filter (VoronoiAdjacent D.center (name (.inr d)))=neighbors D.center (name (.inr d)):=by
      ext z
      simp only [Finset.mem_filter,mem_neighbors]
      exact ⟨And.right,fun h=>⟨deep_neighbor_interior (Finset.mem_sdiff.mp mem).1 (Finset.mem_sdiff.mp mem).2 h,h⟩⟩
    rw [all] at ct
    dsimp only [D] at ct
    dsimp only [Graph.inner]
    refine (congrArg Finset.card ?_).trans ct.symm
    ext x
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    rw [eq]
  · intro i
    let w:=shell M P hk i
    let A:=neighbors D.center w
    have sub : A.filter (·∈Q D)=(Q D).filter (VoronoiAdjacent D.center w):=by
      ext u; simp only [A,Finset.mem_filter,mem_neighbors,and_comm]
    have split:=Finset.card_filter_add_card_filter_not (s:=A) (·∈Q D)
    rw [sub,counts M P hk two hm hb,Eleven.ElevenCatalog.outer_count M P whole (i.cast hk.symm)] at split
    dsimp only [D,w,A] at split
    rw [Nat.add_assoc]
    dsimp only [Graph.inner]
    refine (congrArg (· + (B15.PositiveCells.ShellFan.width M P whole (i.cast hk.symm) + 1)) (congrArg Finset.card ?_)).trans split
    ext x
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    rw [eq]
    rfl
  · intro a b joined
    have third:=B15.HighCore.third_count M whole (owned M P hk two a) (owned M P hk two b) ((eq a b).mp joined)
    rw [counts M P hk two hm hb] at third
    simp only [rim_pairs M P hk two whole] at third
    dsimp only [Graph.common]
    refine (congrArg Finset.card ?_).trans third
    ext t
    rw [Finset.mem_filter,Finset.mem_filter]
    simp only [Finset.mem_univ,true_and,Bool.and_eq_true,B15.HighCore.third,eq]

def clique (g : Graph) (s : Finset Vertex) : Bool :=
  s.checkAll fun a=>s.checkAll fun b=>decide (a=b) || g.adj a b

def triangles (g : Graph) := (Finset.univ.powersetCard 3).filter (fun s=>clique g s=true)

theorem triangles_iff (g : Graph) (s : Finset Vertex) :
    s∈triangles g ↔ s.card=3 ∧ ∀a∈s,∀b∈s,a≠b → g.adj a b=true:=by
  simp only [triangles,Finset.mem_filter,Finset.mem_powersetCard,Finset.subset_univ,true_and,
    clique,Finset.checkAll_eq_true,Bool.or_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨l,edges⟩;exact ⟨l,fun a ha b hb ne=>(edges a ha b hb).resolve_left ne⟩
  · rintro ⟨l,edges⟩;exact ⟨l,fun a ha b hb=>(eq_or_ne a b).imp_right (edges a ha b hb)⟩

theorem physical_triangles (hm : M.diagram.m=30) (hb : M.diagram.B=17)
    (whole : originalBlock M.root=Q M.diagram) :
    (triangles (raw M P hk two)).image (Finset.image (label M P hk two))=
      DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets M.diagram.center (Q M.diagram) := by
  let D:=M.diagram;let v:=label M P hk two
  have inj : Function.Injective v:=distinct M P hk two
  have edge := physical_edges M P hk two hm hb whole
  have inside (a : Vertex) : v a ∈ Q D := owned M P hk two a
  have names {y : Fin D.m} (hy : y∈Q D) : ∃a : Vertex,v a=y:=by
    obtain ⟨a,_,e⟩:=Finset.mem_image.mp ((all_sites M P hk two hm hb).symm ▸ hy)
    exact ⟨a,e⟩
  ext f
  constructor
  · intro h
    obtain ⟨s,src,rfl⟩:=Finset.mem_image.mp h
    obtain ⟨sz,cl⟩:=(triangles_iff _ _).mp src
    obtain ⟨a,b,c,ab,ac,bc,rfl⟩:=Finset.card_eq_three.mp sz
    have e (x y : Vertex) (hx : x∈({a,b,c}:Finset _)) (hy : y∈({a,b,c}:Finset _)) (n : x≠y) :=
      (edge x y).mp (cl x hx y hy n)
    have face:=DiskCovering.Geometry.UnitDiskVoronoi.VoronoiNoSeparatingTriangle.normalized_three_cycle_mem_faces D.normalizedCover D.prepared.private_points
      (e a b (by simp) (by simp) ab) (e b c (by simp) (by simp) bc) (e c a (by simp) (by simp) ac.symm)
    change ({a,b,c}:Finset _).image v∈_
    simp only [Finset.image_insert,Finset.image_singleton]
    exact Finset.mem_filter.mpr ⟨face,by simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff,D,inside,and_self]⟩
  · intro h
    obtain ⟨raw,core⟩:=Finset.mem_filter.mp h
    let F : D.Face:=⟨f,raw⟩
    let s:=(Finset.univ : Finset Vertex).filter fun a=>v a∈f
    have image : s.image v=f:=by
      ext y;constructor
      · intro hm;obtain ⟨a,ha,rfl⟩:=Finset.mem_image.mp hm;exact (Finset.mem_filter.mp ha).2
      · intro hy;obtain ⟨a,e⟩:=names (core hy)
        exact Finset.mem_image.mpr ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,e.symm ▸ hy⟩,e⟩
    refine Finset.mem_image.mpr ⟨s,(triangles_iff _ _).mpr ⟨?_,?_⟩,image⟩
    · rw [←Finset.card_image_of_injective s inj,image];exact F.card
    · intro a ha b hb ne
      exact (edge a b).mpr (Classification.ShortCaps.original_pair D (f:=F) (inj.ne ne) (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2)

/-- The actual deep graph on these three vertices has no isolated vertex. -/
theorem deep_links (hm : M.diagram.m=30) (hb : M.diagram.B=17)
    (whole : originalBlock M.root=Q M.diagram) : 2≤joins (raw M P hk two).links := by
  let D:=M.diagram
  let v:=deep M two
  let G:=raw M P hk two
  have names : Finset.univ.image v=deepSites D.center :=
    (deepSites D.center).image_orderEmbOfFin_univ two
  have neighbor (i : Deep) : ∃j : Deep,dd G.links i j=true := by
    by_contra! no
    let A:Finset (Fin D.m):={v i}
    have h:=DeepGeometry.DeepGraph.connected M hm.le hb A
      (Finset.singleton_subset_iff.mpr (low_mem M two i)) (Finset.singleton_nonempty _)
      (by
        intro x hx y hy edge
        have eq:x=v i:=Finset.mem_singleton.mp hx
        obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp (names.symm ▸ hy)
        have hit:dd G.links i j=true :=
          (physical_edges M P hk two hm hb whole (.inr i) (.inr j)).mpr (by simpa only [label,Sum.elim,eq,D,v] using edge)
        exact False.elim (no j hit))
    have card := congrArg Finset.card h
    rw [Finset.card_singleton,two] at card
    omega
  have finite : ∀l : LowEdges,(∀i : Deep,∃j : Deep,dd l i j=true) → 2≤joins l := by decide +kernel
  exact finite G.links neighbor

theorem fourteen (hm : M.diagram.m=30) (hb : M.diagram.B=17)
    (whole : originalBlock M.root=Q M.diagram) (shape : Classification.OriginalShape.Shape M P) :
    (triangles (raw M P hk two)).card=14 := by
  have faces := DiskCovering.N30.Lower.B17.Shape.central_faces M shape
  have hfc : (DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets M.diagram.center (originalBlock M.root)).card =
      (DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets M.diagram.center (Q M.diagram)).card := by rw [whole]
  rw [hfc,hk,two,←physical_triangles M P hk two hm hb whole,
    Finset.card_image_of_injective _ (Finset.image_injective (distinct M P hk two))] at faces
  omega

end
end DiskCovering.N30.Lower.B17.Whole.Ten.TenGraph

namespace DiskCovering.N30.Lower.B17.Whole.Ten.TenGraph
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.Outer.SeventeenProfile DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary
open DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open scoped BigOperators

abbrev indicator := Eleven.ElevenCatalog.indicator

private theorem support_count :
    (∀i j : Rim,ring i j=true → slot i j=none) ∧
    (∀x : Chord,(∑i : Rim,∑j : Rim,indicator (decide (slot i j=some x)))=2) ∧
    (∑i : Rim,∑j : Rim,indicator (rimEdge ∅ i j))=20:=by
  decide +kernel

theorem arc_degrees (s : Chords) : (∑i : Rim,∑j : Rim,indicator (rimEdge s i j))=20+2*s.card:=by
  induction s using Finset.induction with
  | empty=>simpa only [Finset.card_empty,Nat.mul_zero,Nat.add_zero] using support_count.2.2
  | insert x s absent ih=>
    have single (i j : Rim) : indicator (rimEdge (insert x s) i j)=
        indicator (rimEdge s i j)+indicator (decide (slot i j=some x)):=by
      cases h:ring i j
      · cases sl:slot i j with
        | none=>simp [indicator,Eleven.ElevenCatalog.indicator,rimEdge,h,sl]
        | some y=>by_cases same : y=x <;> simp [indicator,Eleven.ElevenCatalog.indicator,rimEdge, *]
      · simp [indicator,Eleven.ElevenCatalog.indicator,rimEdge,h,support_count.1 i j h]
    simp only [single,Finset.sum_add_distrib,ih,support_count.2.1,Finset.card_insert_of_notMem absent]
    omega

theorem parts (g : Graph) (v : Vertex) : g.inner v=
    (∑i : Rim,indicator (g.adj v (.inl i)))+(∑d : Deep,indicator (g.adj v (.inr d))):=by
  change (Finset.univ.filter (fun t : Vertex=>g.adj v t=true)).card=_
  rw [Finset.card_filter,Fintype.sum_sum_type]; rfl

private theorem low_ends : ∀l : LowEdges,(∑d : Deep,∑e : Deep,indicator (dd l d e))=2*joins l:=by decide +kernel

theorem sparse_of_sum (g : Graph) (sum : (∑i : Rim,g.inner (.inl i))+lower g=52) :
    g.chords.card+lower g=16+joins g.links:=by
  let spokes:=∑i : Rim,∑d : Deep,indicator (g.adj (.inl i) (.inr d))
  have rim : (∑i : Rim,g.inner (.inl i))=(20+2*g.chords.card)+spokes:=by
    simp only [parts,Finset.sum_add_distrib]
    rw [show (∑i : Rim,∑j : Rim,indicator (g.adj (.inl i) (.inl j)))=20+2*g.chords.card from arc_degrees g.chords]
  have rev : (∑d : Deep,∑i : Rim,indicator (g.adj (.inr d) (.inl i)))=spokes:=by
    rw [Finset.sum_comm]; rfl
  have deep : lower g=spokes+2*joins g.links:=by
    simp only [lower,parts,Finset.sum_add_distrib,rev]
    rw [show (∑d : Deep,∑e : Deep,indicator (g.adj (.inr d) (.inr e)))=2*joins g.links from low_ends g.links]
  omega

noncomputable section
open Classification.EighteenFan.OuterPairs Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile
open B15.PositiveCells.ShellFan
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
variable (full : originalBlock M.root=Q M.diagram) (hk : P.size=10) (three : (deepSites M.diagram.center).card=3)

theorem width_total (hb : M.diagram.B=17) : (∑i : Fin P.size,width M P full i)+ears M.diagram=17:=by
  let D:=M.diagram
  have eq:=Fintype.card_congr (entries M P full)
  change Fintype.card ((i : Fin P.size) × Fin (width M P full i))=Fintype.card (layer D (Q D) 1) at eq
  simp only [Fintype.card_sigma,Fintype.card_fin,Fintype.card_coe] at eq
  have both:=count M P full
  have dis : Disjoint (layer D (Q D) 0) (layer D (Q D) 1):=by
    apply Finset.disjoint_left.mpr
    intro f a b;have x:=(Finset.mem_filter.mp a).2;have y:=(Finset.mem_filter.mp b).2;omega
  rw [Classification.EighteenFan.OuterPairs.family,Finset.card_union_of_disjoint dis] at both
  change _+(layer D (Q D) 0).card=17
  omega

theorem central_equation (hm : M.diagram.m=30) (hb : M.diagram.B=17) :
    let g:=raw M P hk three
    g.chords.card+lower g=16+joins g.links ∧ ∀i : Rim,g.inner (.inl i)+width M P full (i.cast hk.symm)+1=(neighbors M.diagram.center (shell M P hk i)).card:=by
  let D:=M.diagram
  let g:=raw M P hk three
  let deg (i : Fin D.m):=(neighbors D.center i).card
  let w (i : Rim):=width M P full (i.cast hk.symm)
  have tot:=Eleven.ElevenCatalog.tally M P hm hb full
  obtain ⟨low,shell,face⟩:=geometry M P hk three hm hb full
  have name : (∑u∈Q D,deg u)=∑j : Vertex,deg (label M P hk three j):=by
    rw [←all_sites M P hk three hm hb,Finset.sum_image (distinct M P hk three).injOn]
  change (∑u∈Q D,deg u)+ears D+P.size=89 at tot
  rw [name,Fintype.sum_sum_type] at tot
  have re (i : Rim) : deg (label M P hk three (.inl i))=g.inner (.inl i)+w i+1:=(shell i).symm
  have rd (d : Deep) : deg (label M P hk three (.inr d))=g.inner (.inr d):=(low d).symm
  simp only [re,rd,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,mul_one,Finset.card_univ,Fintype.card_fin] at tot
  have cash : (∑i : Rim,w i)+ears D=17:=by
    exact (congrArg (·+ears D) (Equiv.sum_comp (finCongr hk.symm) (width M P full))).trans (width_total M P full hb)
  have sum : (∑i : Rim,g.inner (.inl i))+lower g=52:=by unfold lower;omega
  exact ⟨sparse_of_sum g sum,shell⟩

include full in
/-- The only high-degree mother disks have at most one shell chord. -/
theorem high_sparse (hm : M.diagram.m=30) (hb : M.diagram.B=17)
    (six : ∀d : Deep,6≤(neighbors M.diagram.center (deep M three d)).card) :
    let g:=raw M P hk three
    Valid g ∧ g.chords.card≤1 := by
  let g:=raw M P hk three
  have eq:=(central_equation M P full hk three hm hb).1
  obtain ⟨low,_,face⟩:=geometry M P hk three hm hb full
  have six' (d : Deep) : 6≤g.inner (.inr d) := (six d).trans_eq (low d).symm
  have sum : 18≤lower g := by
    have h:=Finset.sum_le_sum (s:=Finset.univ) (fun (d : Deep) _=>six' d)
    simpa [lower] using h
  have bound : ∀ l : LowEdges,joins l≤3 := by decide +kernel
  have maxThree:=bound g.links
  exact ⟨⟨six',eq,face⟩,by dsimp only [g] at sum maxThree; omega⟩

end
end DiskCovering.N30.Lower.B17.Whole.Ten.TenGraph
