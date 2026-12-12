module

public import DiskCovering.N30.Lower.B17.Whole.Eleven.ElevenRules
public import DiskCovering.N30.Lower.B17.K11.Models.Base.Catalog
public import DiskCovering.N30.Lower.B17.K11.Models.Root.Catalog
meta import DiskCovering.N30.Lower.B17.Whole.Eleven.ElevenRules
meta import DiskCovering.N30.Lower.B17.K11.Models.Base.Catalog
meta import DiskCovering.N30.Lower.B17.K11.Models.Root.Catalog

@[expose] public section

namespace DiskCovering.N30.Lower.B17.Whole.Eleven.ElevenCatalog
open DiskCovering.N30.Lower.B17.Whole.Eleven.ElevenGraph
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open scoped Classical
noncomputable section

variable {n : ℕ} {c : Fin n→Point} {Q : Finset (Fin n)} (P : Data c Q)

def offset (a : Fin P.size) : Fin P.size≃Fin P.size where
  toFun j:=a+j
  invFun j:=j-a
  left_inv _:=by let : NeZero P.size:=⟨by have :=P.size_ge_three;omega⟩;dsimp only;rw [add_sub_cancel_left]
  right_inv _:=by let : NeZero P.size:=⟨by have :=P.size_ge_three;omega⟩;dsimp only;rw [add_comm,sub_add_cancel]

theorem offset_next (a j : Fin P.size) : offset P a (finRotate P.size j)=finRotate P.size (offset P a j):=by
  let : NeZero P.size:=⟨by have :=P.size_ge_three;omega⟩
  simp only [finRotate_apply,offset,Equiv.coe_fn_mk,add_assoc]

theorem offset_image {α : Type*} [DecidableEq α] (a : Fin P.size) (f : Fin P.size→α) :
    Finset.univ.image (fun i=>f (offset P a i))=Finset.univ.image f:=by
  ext b
  simp only [Finset.mem_image,Finset.mem_univ,true_and]
  exact ⟨fun ⟨i,h⟩=>⟨_,h⟩,fun ⟨i,h⟩=>⟨(offset P a).symm i,by rwa [Equiv.apply_symm_apply]⟩⟩

/-- Cyclically reindex the same original rim, its incident original faces,
and its exterior supports together. -/
def rebase (a : Fin P.size) : Data c Q where
  size:=P.size
  size_ge_three:=P.size_ge_three
  vertex:=(offset P a).toEmbedding.trans P.vertex
  vertex_image:=(offset_image P a P.vertex).trans P.vertex_image
  insideFace j:=P.insideFace (offset P a j)
  outsideFace j:=P.outsideFace (offset P a j)
  support j:=P.support (offset P a j)
  support_outer j:=P.support_outer _
  inside_subset j:=P.inside_subset _
  inside_edge j:=by change (P.vertex (offset P a j),P.vertex (offset P a (finRotate P.size j)))∈_;rw [offset_next];exact P.inside_edge _
  outside_edge j:=by change (P.vertex (offset P a (finRotate P.size j)),P.vertex (offset P a j))∈_;rw [offset_next];exact P.outside_edge _
  outside_vertices j:=by
    change (P.outsideFace (offset P a j)).val={P.vertex (offset P a j),P.vertex (offset P a (finRotate P.size j)),P.support (offset P a j)}
    rw [offset_next];exact P.outside_vertices _
  rim_complete:=by
    rw [P.rim_complete]
    change _=Finset.univ.image (fun i=>(P.vertex (offset P a i),P.vertex (offset P a (finRotate P.size i))))
    simp_rw [offset_next]
    exact (offset_image P a (fun i=>(P.vertex i,P.vertex (finRotate P.size i)))).symm

variable {ρ : ℝ} (M : StrictModel ρ)
theorem rooted (P : Data M.diagram.center (originalBlock M.root)) (hk : P.size=11)
    (two : (deepSites M.diagram.center).card=2) (hm : M.diagram.m=30) (hb : M.diagram.B=17)
    (whole : originalBlock M.root=Classification.B17Profile.Outer.SeventeenProfile.Q M.diagram)
    (limit : ∀v∈deepSites M.diagram.center,(neighbors M.diagram.center v).card≤9) :
    ∃i : Fin P.size, let G:=g M (rebase P i) hk two
      Rules G ∧ 0∈G.left∩G.right:=by
  let : NeZero P.size:=⟨by omega⟩
  let G:=g M P hk two
  have rules:=necessary M P hk two hm hb whole (physical M P hk two hm hb whole) limit
  have sz:=rules.tips
  obtain ⟨a,ah⟩:=Finset.card_pos.mp (show 0<(G.left∩G.right).card by dsimp only [G]; omega)
  let i:=a.cast hk.symm
  let B:=rebase P i
  have zero : shell M B hk 0=shell M P hk a:=by
    change P.vertex (i+(0:Rim).cast hk.symm)=P.vertex i
    have z : (0:Rim).cast hk.symm=(0:Fin P.size):=Fin.ext rfl
    rw [z,add_zero]
  refine ⟨i,necessary M B hk two hm hb whole (physical M B hk two hm hb whole) limit,?_⟩
  obtain ⟨l,r⟩:=Finset.mem_inter.mp ah
  apply Finset.mem_inter.mpr;constructor
  · apply Finset.mem_filter.mpr;exact ⟨Finset.mem_univ _,zero.symm ▸ (Finset.mem_filter.mp l).2⟩
  · apply Finset.mem_filter.mpr;exact ⟨Finset.mem_univ _,zero.symm ▸ (Finset.mem_filter.mp r).2⟩

end
end DiskCovering.N30.Lower.B17.Whole.Eleven.ElevenCatalog

namespace DiskCovering.N30.Lower.B17.Whole.Eleven.ElevenCatalog
open DiskCovering.N30.Lower.B17.Whole.Eleven.ElevenGraph Fin.NatCast
open scoped BigOperators
def fingerprint (g : Graph) := (∑c∈g.chords,2^c.val)*2^22+(∑i∈g.left,2^i.val)*2^11+∑i∈g.right,2^i.val

def unpack (n : ℕ) : Graph :=
  ⟨Finset.univ.filter fun c : Chord=>n.testBit (22+c.val),
   Finset.univ.filter fun i : Rim=>n.testBit (11+i.val),
   Finset.univ.filter fun i : Rim=>n.testBit i.val,true⟩

def modelTable : Array Graph := (K11.Models.Base.ElevenLow.index.val.map fun p=>unpack p.1).toArray
def locators : Std.HashMap ℕ ℕ := Std.HashMap.ofList K11.Models.Root.ElevenLow.index.val

structure Placement where
  model : Fin 1038
  start : Rim
  back : Bool
  swap : Bool
  deriving DecidableEq, Inhabited

def readPlacement (k : ℕ) : Placement :=
  ⟨(↑(k/44):Fin 1038),(↑(k/4%11):Rim),decide (k/2%2=1),decide (k%2=1)⟩

def Placement.site (p : Placement) (i : Rim) : Rim :=
  if p.back then p.start-i else p.start+i

def Placement.chord (p : Placement) (c : Chord) : Chord :=
  let (a,b):=ends c
  let first:=p.site (if p.back then b else a)
  (↑(first.val+11*(c.val/11)):Chord)

def base (r : Fin 1038) := modelTable.getD r.val ⟨∅,∅,∅,false⟩

def Placement.draw (p : Placement) : Graph :=
  let g:=base p.model
  let l:=g.left.image p.site
  let r:=g.right.image p.site
  ⟨g.chords.image p.chord,if p.swap then r else l,if p.swap then l else r,g.linked⟩

def quadCount (c : Chords) := (c.filter fun a=>11≤a.val).card
def Placed (g : Graph) (p : Placement) : Prop :=
  p.draw=g ∧ (p.model.val<664 ↔ quadCount g.chords≤1)
instance (g : Graph) (p : Placement) : Decidable (Placed g p):=by unfold Placed;infer_instance

def locate (g : Graph) : Bool :=
  match locators[fingerprint g]? with
  | none=>false
  | some w=>decide (w<44*1038 ∧ Placed g (readPlacement w))

theorem locate_sound (g : Graph) (h : locate g=true) : ∃p : Placement,Placed g p:=by
  unfold locate at h
  cases e:locators[fingerprint g]? with
  | none=>simp [e] at h
  | some w=>exact ⟨readPlacement w,(of_decide_eq_true (by simpa [e] using h) :
        w<44*1038 ∧ Placed g (readPlacement w)).2⟩

attribute [irreducible] modelTable locators
end DiskCovering.N30.Lower.B17.Whole.Eleven.ElevenCatalog

namespace DiskCovering.N30.Lower.B17.Whole.Eleven.ElevenCatalog
open DiskCovering.N30.Lower.B17.Whole.Eleven.ElevenGraph Fin.NatCast
open scoped BigOperators

def shellCommon (c : Chords) (i j : Rim) : ℕ :=
  (Finset.univ.filter fun t=>rimEdge c i t && rimEdge c j t).card

def doubleSpoke (s : RimSet) (i j : Rim) : ℕ := if i∈s ∧ j∈s then 1 else 0

theorem split_common (g : Graph) (i j : Rim) :
    g.common (.inl i) (.inl j)=shellCommon g.chords i j+
      (doubleSpoke g.left i j+doubleSpoke g.right i j):=by
  rw [ElevenGraph.Graph.common,Finset.card_filter,Fintype.sum_sum_type]
  change (∑t : Rim,indicator (rimEdge g.chords i t && rimEdge g.chords j t))+
    (∑d : Deep,indicator (g.adj (.inl i) (.inr d) && g.adj (.inl j) (.inr d)))=_
  congr 1
  · rw [shellCommon,Finset.card_filter];rfl
  · simp only [Fin.sum_univ_two,ElevenGraph.Graph.adj,ElevenGraph.Graph.mask,ite_true,
      ite_eq_right (by decide : (1:Deep)≠0),indicator,Bool.and_eq_true,decide_eq_true_eq,doubleSpoke]

def Quiet (u : RimSet) (c : Chords) : Prop := ∀i j : Rim,rimEdge c i j=true →
    let n:=shellCommon c i j
    let budget:=if ring i j then 1 else 2
    n≤budget ∧ (i∉u ∨ j∉u → n=budget)
instance (u : RimSet) (c : Chords) : Decidable (Quiet u c):=by unfold Quiet;infer_instance

theorem quiet (g : Graph) (r : Rules g) : Quiet (live g) g.chords:=by
  intro i j e
  have a:=r.faces (.inl i) (.inl j) e
  change g.common (.inl i) (.inl j)=(if ring i j then 1 else 2) at a
  rw [split_common] at a
  refine ⟨by omega,?_⟩
  intro out
  have no (s : RimSet) (hs : s⊆live g) : doubleSpoke s i j=0:=by
    unfold doubleSpoke
    exact ite_eq_right (fun h=>out.elim (fun z=>z (hs h.1)) (fun z=>z (hs h.2)))
  simpa only [no g.left Finset.subset_union_left,no g.right Finset.subset_union_right,
    Nat.zero_add,Nat.add_zero] using a

theorem ends_of_rules (g : Graph) (r : Rules g) :
    hinges g.chords g.left=g.left∩g.right ∧ hinges g.chords g.right=g.left∩g.right:=by
  have l:=shared_ends g r.linked r.faces 0
  have q:=shared_ends g r.linked r.faces 1
  have e : (1:Deep)+1=0:=by decide
  simp only [zero_add,e,ElevenGraph.Graph.mask,ite_true,ite_eq_right (by decide : (1:Deep)≠0)] at l q
  exact ⟨l,q.trans (Finset.inter_comm _ _)⟩

theorem other_tip (g : Graph) (r : Rules g) (z : 0∈g.left∩g.right) :
    ∃j∈g.left.erase 0,g.left∩g.right={0,j}:=by
  let t:=g.left∩g.right
  have len : (t.erase 0).card=1:=by
    rw [Finset.card_erase_of_mem z,r.tips]
  obtain ⟨j,unique⟩:=Finset.card_eq_one.mp len
  have hit : j∈t.erase 0:=by simp only [unique,Finset.mem_singleton]
  have ⟨nz,both⟩:=Finset.mem_erase.mp hit
  refine ⟨j,Finset.mem_erase.mpr ⟨nz,(Finset.mem_inter.mp both).1⟩,?_⟩
  dsimp only [t] at unique
  rw [←Finset.insert_erase z,unique]
end DiskCovering.N30.Lower.B17.Whole.Eleven.ElevenCatalog

namespace DiskCovering.N30.Lower.B17.Whole.Eleven.ElevenCatalog
open DiskCovering.N30.Lower.B17.Whole.Eleven.ElevenGraph
def faceCounts (g : Graph) : Prop :=
  ∀a b,g.adj a b=true → g.common a b=if boundary a b then 1 else 2
instance (g : Graph) : Decidable (faceCounts g):=by unfold faceCounts;infer_instance

def otherMask (u l : RimSet) (j : Rim) : RimSet := (u\l)∪{0,j}

def checkPair (c : Chords) (u l : RimSet) (j : Rim) : Bool :=
  let r:=otherMask u l j
  let tips : RimSet:={0,j}
  let g : Graph:=⟨c,l,r,true⟩
  if 3≤r.card ∧ r.card≤8 ∧ (4≤l.card ∨ 4≤r.card) ∧
      hinges c l=tips ∧ hinges c r=tips then
    if faceCounts g then locate g else true
  else true

def checkMasks (u : RimSet) (c : Chords) : Bool :=
  if Quiet u c then u.powerset.checkAll fun l=>
    if 0∈l ∧ 3≤l.card ∧ l.card≤8 then (l.erase 0).checkAll (checkPair c u l) else true
  else true

def checkSites (u : RimSet) : Bool :=
  if 0∈u then ((available u).powersetCard (11-u.card)).checkAll (checkMasks u) else true

/-- The cardinality split limits the size of each closed reflection. Each
rooted graph reads one stored orientation of its canonical central disk. -/
private theorem census (q : Fin 7) :
    (Finset.univ.powersetCard (5+q.val) : Finset RimSet).checkAll checkSites=true:=by
  revert q; native_decide

theorem complete (g : Graph) (r : Rules g) (z : 0∈g.left∩g.right) :
    ∃p : Placement,Placed g p:=by
  let u:=live g
  have sum:=Finset.card_union_add_card_inter g.left g.right
  have lo : 5≤u.card:=by
    change 5≤(g.left∪g.right).card
    have a:=r.left_size.1;have b:=r.right_size.1;have tips:=r.tips
    rcases r.nonfour with h|h <;> omega
  have hi : u.card≤11:=by simpa using Finset.card_le_univ u
  let q : Fin 7:=⟨u.card-5,by omega⟩
  have sz : u.card=5+q.val:=by dsimp only [q];omega
  have scan:=(Finset.checkAll_eq_true _ _).mp (census q) u (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,sz⟩)
  have zl:=(Finset.mem_inter.mp z).1
  have zu : 0∈u:=Finset.mem_union_left _ zl
  rw [checkSites] at scan
  split_ifs at scan with h0
  swap; exact absurd zu h0
  have len : g.chords.card=11-u.card:=by have h:=r.chord_count;change _+u.card=11 at h;omega
  have cells:=(Finset.checkAll_eq_true _ _).mp scan g.chords (Finset.mem_powersetCard.mpr ⟨r.interior,len⟩)
  unfold checkMasks at cells
  split_ifs at cells with hq
  swap; exact absurd (quiet g r) hq
  have mask:=(Finset.checkAll_eq_true _ _).mp cells g.left (Finset.mem_powerset.mpr Finset.subset_union_left)
  split_ifs at mask with hl
  swap; exact absurd ⟨zl,r.left_size⟩ hl
  obtain ⟨j,mem,tips⟩:=other_tip g r z
  have eq : otherMask u g.left j=g.right:=by
    ext k
    simp only [otherMask,u,live,←tips,Finset.mem_union,Finset.mem_inter,Finset.mem_sdiff]
    tauto
  have row:=(Finset.checkAll_eq_true _ _).mp mask j mem
  have ends:=ends_of_rules g r
  have same : (⟨g.chords,g.left,g.right,true⟩ : Graph)=g:=by
    cases g with
    | mk c l t b=>have h : b=true:=r.linked;cases h;rfl
  dsimp only [checkPair] at row
  split_ifs at row with hc1 hc2
  · rw [eq,same] at row
    exact locate_sound g row
  · exfalso; apply hc2; rw [eq,same]; exact r.faces
  · exfalso; apply hc1; rw [eq]; exact ⟨r.right_size.1,r.right_size.2,r.nonfour,ends.1.trans tips,ends.2.trans tips⟩
end DiskCovering.N30.Lower.B17.Whole.Eleven.ElevenCatalog

namespace DiskCovering.N30.Lower.B17.Whole.Eleven.ElevenCatalog
open DiskCovering.N30.Lower.B17.Whole.Eleven.ElevenGraph Fin.NatCast
def Placement.rimEquiv (p : Placement) : Rim ≃ Rim :=
  if p.back then ⟨fun i=>p.start-i,fun i=>p.start-i,fun i=>sub_sub_cancel p.start i,fun i=>sub_sub_cancel p.start i⟩
  else Equiv.addLeft p.start

theorem site_equiv (p : Placement) (i : Rim) : p.rimEquiv i=p.site i:=by
  cases b:p.back <;> simp [Placement.rimEquiv,Placement.site,b]

def Placement.deepEquiv (p : Placement) : Deep ≃ Deep :=
  if p.swap then ⟨fun i=>1-i,fun i=>1-i,fun i=>sub_sub_cancel 1 i,fun i=>sub_sub_cancel 1 i⟩ else Equiv.refl _

def Placement.vertices (p : Placement) : Vertex ≃ Vertex := p.rimEquiv.sumCongr p.deepEquiv

private theorem ends_at : ∀(c : Chord) (i : Rim),ends (↑(i.val+11*(c.val/11)):Chord)=(i,i+gap c):=by decide +kernel
private theorem endpoint : ∀c : Chord,(ends c).2=(ends c).1+gap c:=by decide +kernel

theorem chord_pair (p : Placement) (c : Chord) :
    chordPair (p.chord c)=(chordPair c).image p.site:=by
  unfold Placement.chord
  change chordPair (↑((p.site (if p.back then (ends c).2 else (ends c).1)).val+11*(c.val/11)):Chord)=_
  simp only [chordPair,ends_at,Finset.image_insert,Finset.image_singleton,endpoint]
  cases b:p.back
  · simp [Placement.site,b,add_assoc]
  · have end_eq : p.start-((ends c).1+gap c)+gap c=p.start-(ends c).1:=by abel
    simp only [b,ite_true,Placement.site,end_eq,Finset.pair_comm]

private theorem rotate_ring (p : Placement) (i j : Rim) : ring (p.site i) (p.site j)=ring i j:=by
  unfold ring
  cases b:p.back
  · simp [Placement.site,b,add_assoc]
  · have flip (a b : Rim) : p.start-a+1=p.start-b ↔ b+1=a:=by
      constructor
      · intro e
        calc b+1=p.start-(p.start-b)+1:=by abel
             _=a:=by rw [←e];abel
      · rintro rfl;abel
    simp only [Placement.site,b,ite_true,flip,or_comm]

private theorem selected (c : Chords) (i j : Rim) :
    rimEdge c i j=true ↔ ring i j=true ∨ ∃ t∈c,({i,j}:Finset _)=chordPair t:=by
  rw [rimEdge,Bool.or_eq_true]
  apply or_congr_right
  cases e:slot i j with
  | none=>
    simp only [Option.any_none,Bool.false_eq_true,false_iff,not_exists]
    rintro t ⟨_,eq⟩
    have h:=(slot_rules.2.2.2.2.1 i j t).mpr eq
    rw [e] at h;contradiction
  | some t=>
    simp only [Option.any_some,decide_eq_true_eq]
    exact ⟨fun ht=>⟨t,ht,(slot_rules.2.2.2.2.1 i j t).mp e⟩,fun ⟨q,hq,eq⟩=>
      (Option.some.inj (e.symm.trans ((slot_rules.2.2.2.2.1 i j q).mpr eq))).symm ▸ hq⟩

theorem transport_rim (p : Placement) (c : Chords) (i j : Rim) :
    rimEdge (c.image p.chord) (p.site i) (p.site j)=true ↔ rimEdge c i j=true:=by
  rw [selected,selected,rotate_ring]
  apply or_congr_right
  have inj : Function.Injective p.site:=by
    intro a b h;apply p.rimEquiv.injective;simpa only [site_equiv] using h
  have pair : ({i,j}:Finset _).image p.site={p.site i,p.site j}:=by simp
  constructor
  · rintro ⟨v,h,eq⟩
    obtain ⟨c',hc,rfl⟩:=Finset.mem_image.mp h
    exact ⟨c',hc,Finset.image_injective inj (pair.trans (eq.trans (chord_pair p c')))⟩
  · rintro ⟨v,h,eq⟩
    exact ⟨_,Finset.mem_image.mpr ⟨v,h,rfl⟩,pair.symm.trans ((congrArg (Finset.image p.site) eq).trans (chord_pair p v).symm)⟩

theorem transport_edge (p : Placement) (x y : Vertex) :
    p.draw.adj (p.vertices x) (p.vertices y)=true ↔ (base p.model).adj x y=true:=by
  have inj : Function.Injective p.site:=by
    intro a b h;apply p.rimEquiv.injective;simpa only [site_equiv] using h
  have layer (i : Rim) (s : RimSet) : p.site i∈s.image p.site ↔ i∈s:=by
    constructor
    · intro h
      obtain ⟨j,hj,e⟩:=Finset.mem_image.mp h
      exact inj e ▸ hj
    · exact fun h=>Finset.mem_image.mpr ⟨i,h,rfl⟩
  have spoke (i : Rim) (d : Deep) :
      p.rimEquiv i∈p.draw.mask (p.deepEquiv d) ↔ i∈(base p.model).mask d:=by
    fin_cases d <;> cases b:p.swap <;> simp [ElevenGraph.Graph.mask,Placement.draw,Placement.deepEquiv,b,site_equiv,layer]
  rcases x with i|d <;> rcases y with j|e
  · change rimEdge ((base p.model).chords.image p.chord) (p.rimEquiv i) (p.rimEquiv j)=true ↔ rimEdge (base p.model).chords i j=true
    rw [site_equiv,site_equiv];exact transport_rim p (base p.model).chords i j
  · exact (Iff.of_eq decide_eq_true_eq).trans ((spoke i e).trans (Iff.of_eq decide_eq_true_eq).symm)
  · exact (Iff.of_eq decide_eq_true_eq).trans ((spoke j d).trans (Iff.of_eq decide_eq_true_eq).symm)
  · change (p.draw.linked && decide (p.deepEquiv d≠p.deepEquiv e))=true ↔
        ((base p.model).linked && decide (d≠e))=true
    simp only [Placement.draw,p.deepEquiv.injective.ne_iff]
end DiskCovering.N30.Lower.B17.Whole.Eleven.ElevenCatalog

namespace DiskCovering.N30.Lower.B17.Whole.Eleven.ElevenCatalog
open DiskCovering.N30.Lower.B17.Whole.Eleven.ElevenGraph
noncomputable section
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
variable (hk : P.size=11) (two : (deepSites M.diagram.center).card=2)

def name (p : Placement) (a : Vertex) := site M P hk two (p.vertices a)

theorem true_complex (H : Original M P hk two) (p : Placement) (places : Placed (g M P hk two) p) :
    (triangles (base p.model)).image (Finset.image (name M P hk two p))=
      DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets M.diagram.center (Q M.diagram):=by
  let D:=M.diagram;let v:=name M P hk two p
  have inj : Function.Injective v:=(distinct M P hk two).comp p.vertices.injective
  have edge (a b : Vertex) : (base p.model).adj a b=true ↔ VoronoiAdjacent D.center (v a) (v b):=by
    have h:=transport_edge p a b;rw [places.1] at h
    exact h.symm.trans (H.edges _ _)
  have inside (a : Vertex) : v a∈Q D:=owned M P hk two _
  have names {y : Fin D.m} (hy : y∈Q D) : ∃a : Vertex,v a=y:=by
    obtain ⟨b,_,h⟩:=Finset.mem_image.mp (H.sites.symm ▸ hy)
    exact ⟨p.vertices.symm b,by simpa only [v,name,Equiv.apply_symm_apply] using h⟩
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

end
end DiskCovering.N30.Lower.B17.Whole.Eleven.ElevenCatalog

namespace DiskCovering.N30.Lower.B17.Whole.Eleven.ElevenCatalog
open DiskCovering.N30.Lower.B17.Whole.Eleven.ElevenGraph

open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
/-- Starting from the actual shell, rotate to the first common deep port. The canonical
model then gives exactly the original central triangles and retains both deep orientations. -/
theorem actual_installation {ρ : ℝ} (M : StrictModel ρ)
    (P : Data M.diagram.center (originalBlock M.root)) (hk : P.size=11)
    (two : (deepSites M.diagram.center).card=2) (hm : M.diagram.m=30) (hb : M.diagram.B=17)
    (whole : originalBlock M.root=Q M.diagram)
    (limit : ∀v∈deepSites M.diagram.center,(neighbors M.diagram.center v).card≤9) :
    ∃ a : Fin P.size, ∃ p : Placement, let C:=rebase P a
      Placed (g M C hk two) p ∧
      (triangles (base p.model)).image (Finset.image (name M C hk two p)) =
        DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets M.diagram.center (Q M.diagram) := by
  obtain ⟨a,r,tip⟩ := rooted M P hk two hm hb whole limit
  obtain ⟨p,placed⟩ := complete _ r tip
  exact ⟨a,p,placed,true_complex M (rebase P a) hk two (physical M (rebase P a) hk two hm hb whole) p placed⟩
end DiskCovering.N30.Lower.B17.Whole.Eleven.ElevenCatalog
