module

public import DiskCovering.N30.Lower.B18.K10.Cuts
public import DiskCovering.N30.Lower.B15.HighCore.Incidence
public import DiskCovering.N30.Lower.Classification.TwoDeepEdge
public import DiskCovering.Exact.Certificate.FinsetCheck

@[expose] public section

namespace DiskCovering.N30.Lower.B17.Whole.Eleven.ElevenGraph
open scoped BigOperators
open Fin.NatCast

abbrev Rim := Fin 11
abbrev Deep := Fin 2
abbrev Vertex := Rim ⊕ Deep
abbrev Chord := Fin 22
abbrev RimSet := Finset Rim
abbrev Chords := Finset Chord

def ends (c : Chord) : Rim×Rim := ((c.val%11:ℕ),(c.val%11+2+c.val/11:ℕ))
def ring (i j : Rim) := decide (i+1=j ∨ j+1=i)
def slot (i j : Rim) : Option Chord :=
  if i+2=j then some (i.val:Chord) else if j+2=i then some (j.val:Chord) else
  if i+3=j then some (11+i.val:ℕ) else if j+3=i then some (11+j.val:ℕ) else none
def rimEdge (c : Chords) (i j : Rim) : Bool := ring i j || (slot i j).any fun a=>a∈c

def rimPair (i : Rim) : Finset Rim := {i,i+1}
def chordPair (t : Chord) : Finset Rim := {(ends t).1,(ends t).2}
theorem slot_rules : Function.Injective rimPair ∧ Function.Injective chordPair ∧
    (∀i t,rimPair i≠chordPair t) ∧
    (∀i j : Rim,ring i j=true ↔ ∃r : Rim,({i,j}:Finset _)=rimPair r) ∧
    (∀i j t,slot i j=some t ↔ ({i,j}:Finset _)=chordPair t) ∧
    ∀i j : Rim,i≠j → ring i j=false → slot i j=none → 4≤(j-i).val ∧ (j-i).val≤7:=by
  decide +kernel

structure Graph where
  chords : Chords
  left : RimSet
  right : RimSet
  linked : Bool
  deriving DecidableEq

def Graph.mask (g : Graph) (d : Deep) := if d=0 then g.left else g.right
def Graph.adj (g : Graph) : Vertex→Vertex→Bool
  | .inl i,.inl j=>rimEdge g.chords i j
  | .inl i,.inr d | .inr d,.inl i=>decide (i∈g.mask d)
  | .inr d,.inr e=>g.linked && decide (d≠e)
def boundary : Vertex→Vertex→Bool
  | .inl i,.inl j=>ring i j
  | _,_=>false
def Graph.inner (g : Graph) (v : Vertex) := (Finset.univ.filter (fun u=>g.adj v u=true)).card
def Graph.word (g : Graph) (i : Rim) := 5-g.inner (.inl i)
def Graph.common (g : Graph) (a b : Vertex) := (Finset.univ.filter (fun t=>g.adj a t && g.adj b t)).card
end DiskCovering.N30.Lower.B17.Whole.Eleven.ElevenGraph

namespace DiskCovering.N30.Lower.B17.Whole.Eleven.ElevenGraph
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.Outer.SeventeenProfile DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open scoped Classical BigOperators
noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
variable (hk : P.size=11) (two : (deepSites M.diagram.center).card=2)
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
    exact congrArg Sum.inl (Fin.ext (congrArg (Fin.val : Fin P.size → ℕ) h))
  · exact ((Finset.mem_sdiff.mp (low_mem M two b)).2 (by dsimp only [label,Sum.elim] at eq; exact eq ▸ shell_mem M P hk a)).elim
  · exact ((Finset.mem_sdiff.mp (low_mem M two a)).2 (by dsimp only [label,Sum.elim] at eq; exact eq.symm ▸ shell_mem M P hk b)).elim
  · exact congrArg Sum.inr ((deep M two).injective eq)

theorem all_sites (hm : M.diagram.m=30) (hb : M.diagram.B=17) :
    Finset.univ.image (label M P hk two)=Q M.diagram:=by
  apply Finset.eq_of_subset_of_card_le
  · intro v h;obtain ⟨u,_,rfl⟩:=Finset.mem_image.mp h;exact owned M P hk two u
  · rw [Finset.card_image_of_injective _ (distinct M P hk two),Finset.card_univ,Fintype.card_sum,
      Fintype.card_fin,Fintype.card_fin]
    have ar:=owner_partition M.diagram
    change (interiorSites M.diagram.center).card≤11+2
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
      simp only [shell,rim_step M P hk,Fin.cast_cast,Fin.cast_eq_self]
    · rintro ⟨i,rfl⟩;exact ⟨i.cast hk.symm,by rw [←rim_step M P hk i]⟩
  rw [all,←pair_test]
  change ({f a,f b}:Finset _)∈rawPairs.image (Finset.image f) ↔ _
  constructor
  · intro m
    obtain ⟨e,he,eq⟩:=Finset.mem_image.mp m
    have same : e=({a,b}:Finset _):=Finset.image_injective (distinct M P hk two)
      (eq.trans (by simp only [Finset.image_insert,Finset.image_singleton,f]))
    exact same ▸ he
  · intro h
    exact Finset.mem_image.mpr ⟨{a,b},h,by simp⟩

end
end DiskCovering.N30.Lower.B17.Whole.Eleven.ElevenGraph

namespace DiskCovering.N30.Lower.B17.Whole.Eleven.ElevenGraph
open Root (radius_lt_upperRadius)
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.Outer.SeventeenProfile DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary
open DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open scoped Classical BigOperators
noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
variable (hk : P.size=11) (two : (deepSites M.diagram.center).card=2)
def raw : Graph :=
  let adj:=VoronoiAdjacent M.diagram.center
  let S:=shell M P hk
  let T:=deep M two
  ⟨Finset.univ.filter (fun c=>adj (S (ends c).1) (S (ends c).2)),
    Finset.univ.filter (fun i=>adj (S i) (T 0)),
    Finset.univ.filter (fun i=>adj (S i) (T 1)),decide (adj (T 0) (T 1))⟩

theorem actual_of_short (whole : originalBlock M.root=Q M.diagram)
    (short : ∀ i j : Fin P.size,4≤(j-i).val → (j-i).val≤P.size-4 →
      ¬VoronoiAdjacent M.diagram.center (P.vertex i) (P.vertex j)) (a b : Vertex) :
    (raw M P hk two).adj a b=true ↔ VoronoiAdjacent M.diagram.center (label M P hk two a) (label M P hk two b):=by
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
        exact short (i.cast hk.symm) (j.cast hk.symm) (by rw [sub];exact lo) (by rw [sub,hk];exact hi) t
    · simp only [rimEdge,ri,Bool.true_or,true_iff];exact ringReal ri
  have sd (i : Rim) (d : Deep) : i∈g.mask d ↔ adj (S i) (T d):=by
    fin_cases d <;> simp [g,Graph.mask,raw,adj,S,T,D]
  dsimp only [g,adj,S,T,D] at sd
  rcases a with i|d <;> rcases b with j|e
  · exact ss i j
  · dsimp only [label,Sum.elim]; simpa only [Graph.adj,decide_eq_true_eq] using sd i e
  · dsimp only [label,Sum.elim]; simpa only [Graph.adj,decide_eq_true_eq] using (sd j d).trans
      ⟨Classification.TwoDeepEdge.symmetry,Classification.TwoDeepEdge.symmetry⟩
  · change (decide (adj (T 0) (T 1)) && decide (d≠e))=true ↔ adj (T d) (T e)
    by_cases same : d=e
    · subst e;simp only [ne_self_iff_false,decide_false,Bool.and_false,Bool.false_eq_true,false_iff]
      exact fun h=>h.1 rfl
    have possibilities : ∀d e : Deep,d≠e → (d=0 ∧ e=1) ∨ (d=1 ∧ e=0):=by decide
    rcases possibilities d e same with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · simp only [decide_eq_true (by decide : (0:Deep)≠1),Bool.and_true,decide_eq_true_eq]
    · simp only [decide_eq_true (by decide : (1:Deep)≠0),Bool.and_true,decide_eq_true_eq]
      exact ⟨Classification.TwoDeepEdge.symmetry,Classification.TwoDeepEdge.symmetry⟩

include hk in
/-- A long proper chord on the original eleven-shell ring would put at least three
shell sites on each side of a two-site cut. -/
theorem no_long (hm : M.diagram.m=30) (hb : M.diagram.B=17)
    (whole : originalBlock M.root=Q M.diagram) (a b : Fin P.size)
    (lo : 4 ≤ (b-a).val) (hi : (b-a).val ≤ P.size-4) :
    ¬ VoronoiAdjacent M.diagram.center (P.vertex a) (P.vertex b) := by
  let i : Rim := a.cast hk
  let j : Rim := b.cast hk
  let k : Rim := j-i
  have val : k.val=(b-a).val := by simp only [k,i,j,Fin.val_sub,Fin.val_cast,hk]
  have low : 4 ≤ k.val := val.symm ▸ lo
  have high : k.val ≤ 7 := by rw [val]; omega
  have excluded : ∀ k : Rim,4 ≤ k.val → k.val ≤ 7 →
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
  obtain ⟨W,_,short,_⟩ := B18.K10.B18Actual.TenCuts.actual_chord M P hk i (Or.inr rfl)
    hm (Or.inl hb) span whole k proper (a0.symm ▸ bk.symm ▸ edge)
  exact short.elim (fun a => notLeft a.1) (fun b => notRight b.1)

theorem physical_edges (hm : M.diagram.m=30) (hb : M.diagram.B=17)
    (whole : originalBlock M.root=Q M.diagram) (a b : Vertex) :
    (raw M P hk two).adj a b=true ↔
      VoronoiAdjacent M.diagram.center (label M P hk two a) (label M P hk two b) :=
  actual_of_short M P hk two whole (no_long M P hk hm hb whole) a b

theorem physical_dd (hm : M.diagram.m=30) (hb : M.diagram.B=17) :
    (raw M P hk two).linked=true := by
  let x:=deep M two 0;let y:=deep M two 1
  have ne : x≠y := (deep M two).injective.ne (by decide : (0:Deep)≠1)
  have z : deepSites M.diagram.center={x,y} := by
    symm
    apply Finset.eq_of_subset_of_card_le (Finset.insert_subset (low_mem M two 0)
      (Finset.singleton_subset_iff.mpr (low_mem M two 1)))
    rw [two,Finset.card_pair ne]
  exact decide_eq_true (DeepGeometry.DeepGraph.two_adjacent M (DeepGeometry.DeepGraph.connected M hm.le hb) ne z)

theorem physical_common (hm : M.diagram.m=30) (hb : M.diagram.B=17)
    (whole : originalBlock M.root=Q M.diagram) (a b : Vertex)
    (hit : (raw M P hk two).adj a b=true) :
    (raw M P hk two).common a b = if boundary a b then 1 else 2 := by
  have edge := physical_edges M P hk two hm hb whole
  have third := B15.HighCore.third_count M whole (owned M P hk two a) (owned M P hk two b)
    ((edge a b).mp hit)
  simp only [counts M P hk two hm hb,rim_pairs M P hk two whole] at third
  rw [Graph.common]
  refine (congrArg Finset.card ?_).trans third
  ext t
  simp only [Finset.mem_filter,Finset.mem_univ,true_and,Bool.and_eq_true,edge]
  rfl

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
    exact Finset.mem_filter.mpr ⟨face,by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl|hz
      · exact inside a
      · rcases Finset.mem_insert.mp hz with rfl|hz
        · exact inside b
        · rw [Finset.mem_singleton.mp hz]; exact inside c⟩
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
    · rw [←Finset.card_image_of_injective s inj,image];exact DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFace.card F
    · intro a ha b hb ne
      exact (edge a b).mpr (Classification.ShortCaps.original_pair D (f:=F) (inj.ne ne) (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2)

end
end DiskCovering.N30.Lower.B17.Whole.Eleven.ElevenGraph
