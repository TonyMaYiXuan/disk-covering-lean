module

public import DiskCovering.N30.Lower.B17.Whole.Eleven.ElevenGraph
public import DiskCovering.N30.Lower.B18.Planar.Run
public import DiskCovering.N30.Lower.Classification.Quadrilateral.FourStars

@[expose] public section

namespace DiskCovering.N30.Lower.B17.Whole.Eleven.ElevenCatalog
open DiskCovering.N30.Lower.B17.Whole.Eleven.ElevenGraph

open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open scoped Classical
noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
variable (hk : P.size=11) (two : (deepSites M.diagram.center).card=2)

abbrev g := raw M P hk two
abbrev site := label M P hk two
structure Original : Prop where
  sites : Finset.univ.image (site M P hk two)=Q M.diagram
  edges : ∀ a b,(g M P hk two).adj a b=true ↔ VoronoiAdjacent M.diagram.center (site M P hk two a) (site M P hk two b)
  dd : (g M P hk two).linked=true
  faces : ∀ a b,(g M P hk two).adj a b=true → (g M P hk two).common a b=if boundary a b then 1 else 2
  degrees : ∀ d : Deep,(g M P hk two).inner (.inr d)=(neighbors M.diagram.center (deep M two d)).card
theorem physical (hm : M.diagram.m=30) (hb : M.diagram.B=17) (whole : originalBlock M.root=Q M.diagram) :
    Original M P hk two := by
  let D:=M.diagram
  have adj:=physical_edges M P hk two hm hb whole
  refine ⟨all_sites M P hk two hm hb,adj,physical_dd M P hk two hm hb,
    physical_common M P hk two hm hb whole,?_⟩
  intro d
  have ct:=counts M P hk two hm hb (VoronoiAdjacent D.center (deep M two d))
  have mem:=low_mem M two d
  have all : (Q D).filter (VoronoiAdjacent D.center (deep M two d))=neighbors D.center (deep M two d):=by
    ext z;simp only [Finset.mem_filter,mem_neighbors]
    exact ⟨And.right,fun h=>⟨deep_neighbor_interior (Finset.mem_sdiff.mp mem).1 (Finset.mem_sdiff.mp mem).2 h,h⟩⟩
  rw [all] at ct
  dsimp only [D] at ct
  dsimp only [ElevenGraph.Graph.inner]
  refine (congrArg Finset.card ?_).trans ct.symm
  ext x
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  rw [adj]
  rfl
end
end DiskCovering.N30.Lower.B17.Whole.Eleven.ElevenCatalog

namespace DiskCovering.N30.Lower.B17.Whole.Eleven.ElevenCatalog
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N30.Lower.B17.Whole.Eleven.ElevenGraph
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open B16.StarFaceGeometry
open scoped Classical BigOperators
noncomputable section

variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)

private theorem incidence :
    (∑v∈Q D,(neighbors D.center v).card)=∑f : D.Face,(f.val∩Q D).card:=by
  have load (f : D.Face) : (f.val∩Q D).card=∑v∈Q D,if v∈f.val then 1 else 0:=by
    have fil : (Q D).filter (fun v=>v∈f.val)=f.val∩Q D:=by ext v;simp [and_comm]
    rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one,fil,Nat.cast_id]
  simp_rw [load]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v hv
  rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one,←star_card D.normalizedCover (mem_interiorSites.mp hv)]
  rfl

private theorem partition (f : D.Face→ℕ) :
    (∑v∈layer D (Q D) 0,f v)+(∑v∈layer D (Q D) 1,f v)+
    (∑v∈layer D (Q D) 2,f v)+(∑v∈layer D (Q D) 3,f v)=∑v,f v:=by
  simp only [layer,Finset.sum_filter,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro v _
  have hi : (v.val∩Q D).card≤3:=(Finset.card_le_card Finset.inter_subset_left).trans v.card.le
  rcases (show (v.val∩Q D).card=0 ∨ (v.val∩Q D).card=1 ∨ (v.val∩Q D).card=2 ∨ (v.val∩Q D).card=3 by omega)
    with t|t|t|t <;> simp [t]

variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))

/-- Count the actual interior-face corners in two ways. A shell-only or deep
vertex is counted with its full original degree, including the annulus. -/
theorem tally (hm : M.diagram.m=30) (hb : M.diagram.B=17) (whole : originalBlock M.root=Q M.diagram) :
    (∑v∈Q M.diagram,(neighbors M.diagram.center v).card)+ears M.diagram+P.size=89:=by
  let G:=M.diagram
  have outer:=Classification.EighteenFan.OuterPairs.count M P whole
  have dis : Disjoint (layer G (Q G) 0) (layer G (Q G) 1):=by
    apply Finset.disjoint_left.mpr
    intro f a b
    have x:=(Finset.mem_filter.mp a).2;have y:=(Finset.mem_filter.mp b).2;omega
  rw [Classification.EighteenFan.OuterPairs.family,Finset.card_union_of_disjoint dis] at outer
  have two : (layer G (Q G) 2).card=P.size:=by rw [←whole];exact two_count M P whole
  have census:=partition G (fun _=>1)
  simp only [Finset.sum_const,smul_eq_mul,mul_one,Finset.card_univ] at census
  have nfaces : Fintype.card G.Face=G.faces.card:=Fintype.card_coe _
  have faces:=(diagram_faces G).2
  let deg (f : G.Face):=(f.val∩Q G).card
  have one (k : ℕ) : (∑f∈layer G (Q G) k,deg f)=(layer G (Q G) k).card*k:=by
    rw [← smul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_congr rfl (fun f h => show deg f=k from (Finset.mem_filter.mp h).2)
  have inc:=partition G deg
  simp only [one,Nat.mul_zero,Nat.mul_one,zero_add] at inc
  change (∑v∈Q G,(neighbors G.center v).card)+(layer G (Q G) 0).card+P.size=89
  rw [incidence]
  change (∑f : G.Face,deg f)+(layer G (Q G) 0).card+P.size=89
  dsimp only [G] at outer two census nfaces faces inc ⊢
  omega

end
end DiskCovering.N30.Lower.B17.Whole.Eleven.ElevenCatalog

namespace DiskCovering.N30.Lower.B17.Whole.Eleven.ElevenCatalog
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N30.Lower.B17.Whole.Eleven.ElevenGraph
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.Outer.SeventeenProfile Classification.EighteenFan.OuterPairs
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open B15.PositiveCells.ShellFan Classification.ShortCaps
open scoped Classical BigOperators
noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
variable (full : originalBlock M.root=Q M.diagram)

theorem outer_count (i : Fin P.size) :
    ((neighbors M.diagram.center (P.vertex i)).filter (fun u=>u∉Q M.diagram)).card=
      width M P full i+1:=by
  let D:=M.diagram
  let T:=star M P full i
  let A:=(neighbors D.center (P.vertex i)).filter (fun u=>u∉Q D)
  let s:=atOwner M P full i
  have inner (j : Fin P.size) : P.vertex j∈Q D:=full ▸ (Finset.mem_inter.mp (P.vertex_mem j)).1
  have hit : Finset.univ.image s=A:=by
    ext u
    constructor
    · rintro h;obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp h
      have a:=B18.Planar.B18Actual.RunGeometry.serial_edge M P full i j
      change VoronoiAdjacent D.center (P.vertex i) (O D (serial M P full i j)) at a
      rw [show O D (serial M P full i j)=s j from serial_eq M P full i j] at a
      exact Finset.mem_filter.mpr ⟨mem_neighbors.mpr a,fun h=>mem_interiorSites.mp h (owner_mem M P full i j)⟩
    · intro h
      obtain ⟨neigh,outside⟩:=Finset.mem_filter.mp h
      have adj:=mem_neighbors.mp neigh
      obtain ⟨f,center,atU⟩:=neighbor_has_face D.normalizedCover (mem_interiorSites.mp (inner i)) neigh
      have extFace : ¬f.val⊆originalBlock M.root:=fun h=>outside (full ▸ h atU)
      obtain ⟨j,eq⟩:=T.face_complete f extFace center
      rw [←eq,T.face_vertices] at atU
      have src : ∃v : Fin T.length,T.vertex v=u:=by
        simp only [Finset.mem_insert,Finset.mem_singleton] at atU
        exact atU.elim (fun e=>(adj.1 e.symm).elim) (fun h=>h.elim (fun e=>⟨_,e.symm⟩) (fun e=>⟨_,e.symm⟩))
      obtain ⟨v,org⟩:=src
      have pos : 0<v.val:=by
        by_contra! n
        have e : v=⟨0,by have :=T.length_ge_two;omega⟩:=Fin.ext (by change v.val = 0; omega)
        rw [e,T.first_eq] at org;exact outside (org ▸ inner _)
      have lim : v.val+1<T.length:=by
        by_contra! n
        have e : v=⟨T.length-1,by have :=T.length_ge_two;omega⟩:=Fin.ext (by have :=v.isLt; change v.val = T.length - 1; omega)
        rw [e,T.last_eq] at org;exact outside (org ▸ inner _)
      let k : Fin (T.length-2):=⟨v.val-1,by omega⟩
      have e : (⟨k.val+1,by have :=k.isLt;omega⟩:Fin T.length)=v:=Fin.ext (by dsimp [k];omega)
      exact Finset.mem_image.mpr ⟨k,Finset.mem_univ _,(congrArg T.vertex e).trans org⟩
  have inj : Function.Injective s:=by
    intro a b e;have v:=congrArg Fin.val (T.vertex.injective e)
    exact Fin.ext (by change a.val+1=b.val+1 at v;omega)
  change A.card=_
  rw [←hit,Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_fin]
  have len:=length_three M P full i
  unfold width
  omega

end
end DiskCovering.N30.Lower.B17.Whole.Eleven.ElevenCatalog

namespace DiskCovering.N30.Lower.B17.Whole.Eleven.ElevenCatalog
open DiskCovering.N30.Lower.B17.Whole.Eleven.ElevenGraph
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile Classification.EighteenFan.OuterPairs B15.PositiveCells.ShellFan
open DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open scoped BigOperators Classical
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
variable (full : originalBlock M.root=Q M.diagram)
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
end DiskCovering.N30.Lower.B17.Whole.Eleven.ElevenCatalog

namespace DiskCovering.N30.Lower.B17.Whole.Eleven.ElevenCatalog
open DiskCovering.N30.Lower.B17.Whole.Eleven.ElevenGraph
open scoped BigOperators
def indicator (b : Bool) : ℕ := if b then 1 else 0

private theorem support_count :
    (∀i j : Rim,ring i j=true → slot i j=none) ∧
    (∀x : Chord,(∑i : Rim,∑j : Rim,indicator (decide (slot i j=some x)))=2) ∧
    (∑i : Rim,∑j : Rim,indicator (rimEdge ∅ i j))=22:=by
  decide +kernel

theorem arc_degrees (s : Chords) : (∑i : Rim,∑j : Rim,indicator (rimEdge s i j))=22+2*s.card:=by
  induction s using Finset.induction with
  | empty=>simpa only [Finset.card_empty,Nat.mul_zero,Nat.add_zero] using support_count.2.2
  | insert x s absent ih=>
    have single (i j : Rim) : indicator (rimEdge (insert x s) i j)=
        indicator (rimEdge s i j)+indicator (decide (slot i j=some x)):=by
      cases h:ring i j
      · cases sl:slot i j with
        | none=>simp [indicator,rimEdge,h,sl]
        | some y=>by_cases same : y=x <;> simp [indicator,rimEdge, *]
      · simp [indicator,rimEdge,h,support_count.1 i j h]
    simp only [single,Finset.sum_add_distrib,ih,support_count.2.1,Finset.card_insert_of_notMem absent]
    omega

theorem parts (g : Graph) (v : Vertex) : g.inner v=
    (∑i : Rim,indicator (g.adj v (.inl i)))+(∑d : Deep,indicator (g.adj v (.inr d))):=by
  change (Finset.univ.filter (fun t : Vertex=>g.adj v t=true)).card=_
  rw [Finset.card_filter,Fintype.sum_sum_type]; rfl
end DiskCovering.N30.Lower.B17.Whole.Eleven.ElevenCatalog

namespace DiskCovering.N30.Lower.B17.Whole.Eleven.ElevenCatalog
open DiskCovering.N30.Lower.B17.Whole.Eleven.ElevenGraph
open scoped BigOperators
def overlap (c : Chords) (s : RimSet) (i : Rim) :=
  (s.filter fun j=>rimEdge c i j=true).card

def hinges (c : Chords) (s : RimSet) := s.filter (fun i=>overlap c s i=1)
theorem double_count (g : Graph) (link : g.linked=true) (faces : ∀a b,g.adj a b=true → g.common a b=if boundary a b then 1 else 2) :
    (g.left∩g.right).card=2:=by
  have eq:=faces (.inr 0) (.inr 1) (by simp [ElevenGraph.Graph.adj,link])
  change g.common (.inr 0) (.inr 1)=2 at eq
  have first : (∑j : Rim,indicator (g.adj (.inr 0) (.inl j) && g.adj (.inr 1) (.inl j)))=(g.left∩g.right).card:=by
    simp only [ElevenGraph.Graph.adj,indicator,Bool.and_eq_true,decide_eq_true_eq,Finset.sum_boole,Nat.cast_id]
    congr 1
    ext j;simp [ElevenGraph.Graph.mask]
  have tail : (∑d : Deep,indicator (g.adj (.inr 0) (.inr d) && g.adj (.inr 1) (.inr d)))=0:=by
    simp [ElevenGraph.Graph.adj,indicator,link]
  change (Finset.univ.filter (fun u=>g.adj (.inr 0) u && g.adj (.inr 1) u)).card=2 at eq
  rw [Finset.card_filter,Fintype.sum_sum_type] at eq
  change (∑j : Rim,indicator (g.adj (.inr 0) (.inl j) && g.adj (.inr 1) (.inl j)))+
    (∑d : Deep,indicator (g.adj (.inr 0) (.inr d) && g.adj (.inr 1) (.inr d)))=2 at eq
  rwa [first,tail,Nat.add_zero] at eq

theorem shared_ends (g : Graph) (link : g.linked=true) (faces : ∀a b,g.adj a b=true → g.common a b=if boundary a b then 1 else 2) (d : Deep) :
    hinges g.chords (g.mask d)=g.mask d∩g.mask (d+1):=by
  ext i
  simp only [hinges,Finset.mem_filter,Finset.mem_inter]
  by_cases hit : i∈g.mask d
  · simp only [hit,true_and]
    have sd : g.adj (.inl i) (.inr d)=true:=decide_eq_true hit
    have eq:=faces _ _ sd
    let bit (u : Vertex):=indicator (g.adj (.inl i) u && g.adj (.inr d) u)
    have first : (∑j : Rim,bit (.inl j))=overlap g.chords (g.mask d) i:=by
      simp only [bit,indicator,ElevenGraph.Graph.adj,Bool.and_eq_true,decide_eq_true_eq,Finset.sum_boole,Nat.cast_id,overlap]
      congr 1
      ext j;simp [and_comm]
    have tail : (∑e : Deep,bit (.inr e))=if i∈g.mask (d+1) then 1 else 0:=by
      rw [Fin.sum_univ_two]
      fin_cases d <;> simp [bit,ElevenGraph.Graph.adj,indicator,link,ElevenGraph.Graph.mask]
    change (Finset.univ.filter (fun u=>g.adj (.inl i) u && g.adj (.inr d) u)).card=2 at eq
    rw [Finset.card_filter,Fintype.sum_sum_type] at eq
    change (∑j : Rim,bit (.inl j))+(∑e : Deep,bit (.inr e))=2 at eq
    rw [first,tail] at eq
    by_cases m:i∈g.mask (d+1) <;> simp [m] at eq ⊢ <;> omega
  · simp [hit]
end DiskCovering.N30.Lower.B17.Whole.Eleven.ElevenCatalog

namespace DiskCovering.N30.Lower.B17.Whole.Eleven.ElevenCatalog
open DiskCovering.N30.Lower.B17.Whole.Eleven.ElevenGraph
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open B15.PositiveCells.ShellFan
open scoped BigOperators Classical
noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
variable (hk : P.size=11) (two : (deepSites M.diagram.center).card=2)

theorem shell_degree (hm : M.diagram.m=30) (hb : M.diagram.B=17) (full : originalBlock M.root=Q M.diagram)
    (H : Original M P hk two) (i : Rim) :
    (g M P hk two).inner (.inl i)+width M P full (i.cast hk.symm)+1=(neighbors M.diagram.center (shell M P hk i)).card:=by
  let D:=M.diagram;let w:=shell M P hk i
  let A:=neighbors D.center w
  have sub : A.filter (·∈Q D)=(Q D).filter (VoronoiAdjacent D.center w):=by
    ext u; simp only [A,Finset.mem_filter,mem_neighbors,and_comm]
  have split:=Finset.card_filter_add_card_filter_not (s:=A) (·∈Q D)
  rw [sub,counts M P hk two hm hb,outer_count M P full (i.cast hk.symm)] at split
  dsimp only [D,w,A] at split
  rw [Nat.add_assoc]
  dsimp only [ElevenGraph.Graph.inner]
  refine (congrArg (· + (width M P full (i.cast hk.symm) + 1)) (congrArg Finset.card ?_)).trans split
  ext x
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  rw [H.edges]
  rfl

theorem degree_sum (hm : M.diagram.m=30) (hb : M.diagram.B=17) (full : originalBlock M.root=Q M.diagram)
    (H : Original M P hk two) : let G:=g M P hk two
    (∑i : Rim,G.inner (.inl i))+(∑d : Deep,G.inner (.inr d))=50:=by
  let D:=M.diagram;let G:=g M P hk two
  let deg (i : Fin D.m):=(neighbors D.center i).card
  let w (i : Rim):=width M P full (i.cast hk.symm)
  have tot:=tally M P hm hb full
  have net : (∑u∈Q D,deg u)=∑j : Vertex,deg (label M P hk two j):=by
    rw [←all_sites M P hk two hm hb,Finset.sum_image (distinct M P hk two).injOn]
  change (∑u∈Q D,deg u)+ears D+P.size=89 at tot
  rw [net,Fintype.sum_sum_type] at tot
  have shell (i : Rim) : deg (label M P hk two (.inl i))=G.inner (.inl i)+w i+1:=(shell_degree M P hk two hm hb full H i).symm
  have deep (d : Deep) : deg (label M P hk two (.inr d))=G.inner (.inr d):=(H.degrees d).symm
  simp only [shell,deep,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,mul_one,Finset.card_univ,Fintype.card_fin] at tot
  have cash : (∑i : Rim,w i)+ears D=17:=(congrArg (·+ears D) (Equiv.sum_comp (finCongr hk.symm) (width M P full))).trans
    (width_total M P full hb)
  change (∑i : Rim,G.inner (.inl i))+(∑d : Deep,G.inner (.inr d))=50
  omega

def live (G : Graph) := G.left∪G.right

theorem masks (G : Graph) (dd : G.linked=true) (d : Deep) : G.inner (.inr d)=(G.mask d).card+1:=by
  have sd : (∑i : Rim,indicator (G.adj (.inr d) (.inl i)))=(G.mask d).card:=by
    simpa only [ElevenGraph.Graph.adj,indicator,decide_eq_true_eq] using
      (Finset.card_eq_sum_ite (Finset.subset_univ (G.mask d))).symm
  have tail : (∑e : Deep,indicator (G.adj (.inr d) (.inr e)))=1:=by
    fin_cases d <;> simp [Fin.sum_univ_two,ElevenGraph.Graph.adj,dd,indicator]
  rw [parts,sd,tail]

theorem dead_chords (G : Graph) (dd : G.linked=true) (tips : (G.left∩G.right).card=2)
    (ends : (∑i : Rim,G.inner (.inl i))+(∑d : Deep,G.inner (.inr d))=50) :
    G.chords.card+(live G).card=11:=by
  let sd:=∑i : Rim,∑d : Deep,indicator (G.adj (.inl i) (.inr d))
  have rim : (∑i : Rim,G.inner (.inl i))=(22+2*G.chords.card)+sd:=by
    simp only [parts,Finset.sum_add_distrib]
    rw [show (∑ x : Rim, ∑ i : Rim, indicator (G.adj (.inl x) (.inl i))) = 22 + 2 * G.chords.card from arc_degrees G.chords]
  have sum : sd=G.left.card+G.right.card:=by
    dsimp only [sd];rw [Finset.sum_comm,Fin.sum_univ_two]
    have side (d : Deep) : (∑i : Rim,indicator (G.adj (.inl i) (.inr d)))=(G.mask d).card:=by
      simpa only [ElevenGraph.Graph.adj,indicator,decide_eq_true_eq] using
        (Finset.card_eq_sum_ite (Finset.subset_univ (G.mask d))).symm
    simp only [side,ElevenGraph.Graph.mask,ite_true,ite_eq_right (by decide : (1 : Deep) ≠ 0)]
  have deep : (∑d : Deep,G.inner (.inr d))=(G.left.card+1)+(G.right.card+1):=by
    rw [Fin.sum_univ_two, masks G dd 0, masks G dd 1]; rfl
  have both:=Finset.card_union_add_card_inter G.left G.right
  unfold live;omega

end
end DiskCovering.N30.Lower.B17.Whole.Eleven.ElevenCatalog

namespace DiskCovering.N30.Lower.B17.Whole.Eleven.ElevenCatalog
open Root (radius_lt_upperRadius)
open DiskCovering.N30.Lower.B17.Whole.Eleven.ElevenGraph
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open scoped BigOperators
section

abbrev vertex {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
    (hk : P.size=11) (i j : Rim) := shell M P hk (i+j)
abbrev middle (j : Rim) : Finset Rim := B18.K10.B18Actual.TenCuts.middle j

theorem no_spoke {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
    (hk : P.size=11) (i : Rim) (hm : M.diagram.m=30) (hb : M.diagram.B=17)
    (whole : originalBlock M.root=Q M.diagram) (k : Rim) (len : k=2 ∨ k=3)
    (edge : VoronoiAdjacent M.diagram.center (vertex M P hk i 0) (vertex M P hk i k))
    {j : Rim} (mid : j∈middle k) {x : Fin M.diagram.m} (dx : x∈deepSites M.diagram.center) :
    ¬VoronoiAdjacent M.diagram.center (vertex M P hk i j) x := by
  have flags : B18.K10.B18Actual.TenCuts.ProperChord k ∧ ¬(k= -2 ∨ k= -3) := by
    rcases len with rfl|rfl <;> decide
  obtain ⟨W,_,s,no⟩ := B18.K10.B18Actual.TenCuts.actual_chord M P hk i (Or.inr rfl) hm (Or.inl hb)
    (Classification.ShortCaps.mixed_span_seventeen M.diagram hb hm.le (M.diagram.rho_lt.trans radius_lt_upperRadius))
    whole k flags.1 edge
  have yes := s.resolve_right (fun b => flags.2 b.1)
  have m := mid
  dsimp only [middle] at m
  rw [← yes.2] at m
  exact no j (Finset.mem_filter.mp m).2 x dx

def gap (c : Chord) : Rim:=if c.val<11 then 2 else 3
def covered (c : Chord) : RimSet:=(middle (gap c)).image (fun j=>(ends c).1+j)
def available (u : RimSet) : Chords:=Finset.univ.filter fun c=>Disjoint (covered c) u

structure Rules (G : Graph) : Prop where
  linked : G.linked=true
  tips : (G.left∩G.right).card=2
  left_size : 3≤G.left.card ∧ G.left.card≤8
  right_size : 3≤G.right.card ∧ G.right.card≤8
  nonfour : 4≤G.left.card ∨ 4≤G.right.card
  chord_count : G.chords.card+(live G).card=11
  interior : G.chords⊆available (live G)
  faces : ∀a b,G.adj a b=true → G.common a b=if boundary a b then 1 else 2

private theorem algebra : ∀c : Chord, (ends c).1+gap c=(ends c).2:=by decide +kernel

open scoped Classical
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
variable (hk : P.size=11) (two : (deepSites M.diagram.center).card=2)
theorem necessary (hm : M.diagram.m=30) (hb : M.diagram.B=17) (whole : originalBlock M.root=Q M.diagram)
    (H : Original M P hk two) (limit : ∀v∈deepSites M.diagram.center,(neighbors M.diagram.center v).card≤9) :
    Rules (g M P hk two):=by
  let D:=M.diagram;let G:=g M P hk two
  have tips:=double_count G H.dd H.faces
  have lens (d : Deep) : (G.mask d).card+1=(neighbors D.center (deep M two d)).card:=
    (masks G H.dd d).symm.trans (H.degrees d)
  have bounds (d : Deep) : 3≤(G.mask d).card ∧ (G.mask d).card≤8:=by
    have dx:=low_mem M two d
    have lo:=interior_degree_at_least_four D.normalizedCover D.prepared.private_points (deep M two d)
      (mem_interiorSites.mp (Finset.mem_sdiff.mp dx).1)
    have hi:=limit _ dx;have len:=lens d;dsimp only [D,G] at len lo hi ⊢;omega
  have left : G.mask 0=G.left:=rfl
  have right : G.mask 1=G.right:=by simp [ElevenGraph.Graph.mask]
  have lx:=bounds 0;rw [left] at lx
  have ly:=bounds 1;rw [right] at ly
  refine ⟨H.dd,tips,lx,ly,?_,dead_chords G H.dd tips (degree_sum M P hk two hm hb whole H),?_,H.faces⟩
  · by_contra! tiny
    have a:=lens 0;rw [left] at a;dsimp only [D,G] at a lx tiny
    have b:=lens 1;rw [right] at b;dsimp only [D,G] at b ly
    have no:=Classification.Quadrilateral.no_adjacent_four M (Finset.mem_sdiff.mp (low_mem M two 0)).1
      (Finset.mem_sdiff.mp (low_mem M two 1)).1 (by omega) (by omega)
    exact no ((H.edges (.inr 0) (.inr 1)).mp (by simp [ElevenGraph.Graph.adj,H.dd]))
  · intro c hc
    apply Finset.mem_filter.mpr;refine ⟨Finset.mem_univ _,Finset.disjoint_left.mpr ?_⟩
    intro j hj jl
    obtain ⟨u,mid,rfl⟩:=Finset.mem_image.mp hj
    let i:=(ends c).1
    have len : gap c=2 ∨ gap c=3:=by unfold gap;split <;> simp
    have edge : VoronoiAdjacent D.center (vertex M P hk i 0) (vertex M P hk i (gap c)):=by
      have real : VoronoiAdjacent D.center (shell M P hk (ends c).1) (shell M P hk (ends c).2):=(Finset.mem_filter.mp hc).2
      simpa only [vertex,i,add_zero,algebra] using real
    obtain ⟨d,hit⟩ : ∃d : Deep,i+u∈G.mask d:=by
      rcases Finset.mem_union.mp jl with l|r
      · exact ⟨0,left.symm ▸ l⟩
      · exact ⟨1,right.symm ▸ r⟩
    exact no_spoke M P hk i hm hb whole _ len edge mid (low_mem M two d)
      ((H.edges (.inl (i+u)) (.inr d)).mp (decide_eq_true hit))

end
end DiskCovering.N30.Lower.B17.Whole.Eleven.ElevenCatalog
