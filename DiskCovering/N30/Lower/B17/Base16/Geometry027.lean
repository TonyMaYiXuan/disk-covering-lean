module

public import DiskCovering.Exact.Certificate.FastFin
meta import DiskCovering.Exact.Certificate.FastFin
public import DiskCovering.Geometry.FiniteComplex.FiniteCircularSampling
meta import DiskCovering.Geometry.FiniteComplex.FiniteCircularSampling
public import DiskCovering.N30.Lower.B17.Base16.Geometry009
meta import DiskCovering.N30.Lower.B17.Base16.Geometry009
public import DiskCovering.N30.Lower.B17.Base16.Geometry012
meta import DiskCovering.N30.Lower.B17.Base16.Geometry012
public import DiskCovering.N30.Lower.B17.Base16.Geometry023
meta import DiskCovering.N30.Lower.B17.Base16.Geometry023
public import DiskCovering.N30.Lower.B17.Base16.OriginalText
meta import DiskCovering.N30.Lower.B17.Base16.OriginalText
public import Mathlib.Data.List.Lex
public import Mathlib.Data.List.Rotate
public import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.Individual.CyclicPlacement
open DiskCovering.N30.Lower.B16.Individual (originalHeaders)
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.MinimumStress Classification.FaceStressModel
open DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles DiskCovering.Geometry.Rod.FiniteDirectedCycles DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi B15.PositiveCells.ShellFan DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns
open DiskCovering.N30.Lower.B16.LongCells DiskCovering.N30.Lower.B17.Base16.B16.LongCells DiskCovering.N30.Lower.B17.Base16.B16.Individual.MinimumPlacement
noncomputable section

theorem sameImage {α β : Type*} [Fintype α] [DecidableEq β] (f : α→β)
    (e : α→α) (onto : Function.Surjective e) :
    Finset.univ.image (fun i=>f (e i))=Finset.univ.image f := by
  classical
  change Finset.univ.image (f ∘ e) = Finset.univ.image f
  rw [←Finset.image_image,Finset.image_univ_of_surjective onto]

/-- Rebase the original rim at a chosen shell vertex. Incidences, directed
edges, both original face witnesses and the full rim are retained. -/
def patch {n : ℕ} {c : Fin n→Point} {Q : Finset (Fin n)} (P : Data c Q) (a : Fin P.size) :
    Data c Q where
  size := P.size
  size_ge_three := P.size_ge_three
  vertex := ⟨fun i=>P.vertex (rotateAt a i),P.vertex.injective.comp (rotateAt_bijective a).1⟩
  vertex_image := (sameImage P.vertex _ (rotateAt_bijective a).2).trans P.vertex_image
  insideFace := fun i=>P.insideFace (rotateAt a i)
  outsideFace := fun i=>P.outsideFace (rotateAt a i)
  inside_subset := fun i=>P.inside_subset (rotateAt a i)
  inside_edge := fun i=>by
    change (P.vertex (rotateAt a i),P.vertex (rotateAt a (finRotate P.size i)))∈_
    rw [rotateAt_next];exact P.inside_edge (rotateAt a i)
  outside_edge := fun i=>by
    change (P.vertex (rotateAt a (finRotate P.size i)),P.vertex (rotateAt a i))∈_
    rw [rotateAt_next];exact P.outside_edge (rotateAt a i)
  support := fun i=>P.support (rotateAt a i)
  support_outer := fun i=>P.support_outer (rotateAt a i)
  outside_vertices := fun i=>by
    change _={P.vertex (rotateAt a i),P.vertex (rotateAt a (finRotate P.size i)),P.support (rotateAt a i)}
    rw [rotateAt_next];exact P.outside_vertices (rotateAt a i)
  rim_complete := by
    rw [P.rim_complete]
    change _=Finset.univ.image (fun i=>(P.vertex (rotateAt a i),P.vertex (rotateAt a (finRotate P.size i))))
    simp_rw [rotateAt_next]
    exact (sameImage (fun j=>(P.vertex j,P.vertex (finRotate P.size j))) _ (rotateAt_bijective a).2).symm

variable {ρ : ℝ} (M : StrictModel ρ)
variable (P : Data M.diagram.center (originalBlock M.root))
variable (full : originalBlock M.root=interiorSites M.diagram.center)

def exterior (z : Fin M.diagram.m) :=
  Finset.univ.filter (fun f : M.diagram.Face=>¬f.val⊆originalBlock M.root ∧ z∈f.val)

/-- Cardinality identifies a run from physical faces independently of the
classical choice of the ordered path around the shell site. -/
theorem exterior_count (i : Fin P.size) :
    (exterior M (P.vertex i)).card=width M P full i+2 := by
  let T:=star M P full i
  have faces : Finset.univ.image T.face=exterior M (P.vertex i) := by
    ext f
    constructor
    · intro hit
      obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp hit
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,T.face_allowed j,by rw [T.face_vertices];simp⟩
    · intro hit
      obtain ⟨_,away,here⟩:=Finset.mem_filter.mp hit
      obtain ⟨j,eq⟩:=T.face_complete f away here
      exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,eq⟩
  have card:=congrArg Finset.card faces
  rw [Finset.card_image_of_injective _ T.face.injective,Finset.card_univ,Fintype.card_fin] at card
  have minimum : 3≤T.length := length_three M P full i
  change _=T.length-3+2
  omega

theorem width_faces (i : Fin P.size) :
    width M P full i=(exterior M (P.vertex i)).card-2 := by rw [exterior_count M P full i];omega

/-- An arbitrary forward rotation of the measured SOO word is precisely the
word measured on the rebased original patch, also for zero-width runs. -/
theorem source_rotates (hn : M.diagram.m≤30) (hb : M.diagram.B=16)
    (zero : Classification.B17Profile.Outer.SeventeenProfile.ears M.diagram=0) (a : Fin P.size) :
    sourceWord M (patch P a) full=(sourceWord M P full).rotate a.val := by
  have few : Classification.B17Profile.Outer.SeventeenProfile.ears M.diagram≤1 := by omega
  let B:=bounded M P full hb hn few
  let B':=bounded M (patch P a) full hb hn few
  have same (i : Fin P.size) : steps M (patch P a) full i=steps M P full (rotateAt a i) := by
    rw [show steps M (patch P a) full i=width M (patch P a) full i from simple_offset M _ full B' zero i _ le_rfl,
      show steps M P full (rotateAt a i)=width M P full (rotateAt a i) from
        simple_offset M _ full B zero (rotateAt a i) _ le_rfl,
      width_faces M (patch P a) full i,width_faces M P full (rotateAt a i)]
    rfl
  apply List.ext_getElem (by simp [sourceWord,patch])
  intro i hi _
  rw [List.getElem_rotate]
  simp only [sourceWord,List.getElem_map,List.getElem_range,List.length_map,List.length_range]
  let idx : Fin P.size := shellAt M P i
  change steps M (patch P a) full idx = _
  rw [same idx]
  apply congrArg (steps M P full)
  apply Fin.ext
  dsimp only [idx,rotateAt,shellAt]
  rw [finRotate_iterate_val]
  simp only [Nat.add_mod_mod,Nat.mod_mod,Nat.add_comm a.val i]

/-- A single accepted Schur computation excludes all cyclic placements of
the same source ring at the true original minimum. -/
theorem physical_rotations (hn : M.diagram.m≤30) (hb : M.diagram.B=16)
    (zero : Classification.B17Profile.Outer.SeventeenProfile.ears M.diagram=0) (a : Fin P.size)
    {w : Leg (original M).val→ℝ} (S : DiskCovering.N30.Lower.B16.LongCells.ReactionSum.Gaps M w) (A : Anchors M w) (empty : originalRuns M w=∅)
    {d : ℕ} (available : PhysicalCredit M d) :
    (P.size,Nat.ofDigits 4 ((sourceWord M P full).rotate a.val).reverse,d)∉originalHeaders := by
  have few : Classification.B17Profile.Outer.SeventeenProfile.ears M.diagram≤1 := by omega
  have h:=physical_credit M hn hb (patch P a) full (bounded M _ full hb hn few) zero S A empty available
  change (P.size,Nat.ofDigits 4 (sourceWord M (patch P a) full).reverse,d)∉originalHeaders at h
  simpa only [source_rotates M P full hn hb zero a] using h

end
end DiskCovering.N30.Lower.B17.Base16.B16.Individual.CyclicPlacement
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double
open DiskCovering.N30.Lower.B16.LongCells (MinimumCell)
open DiskCovering.Geometry.Basic (cross length sqNorm vsub)
open DiskCovering.Geometry.Rod (orient)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.MinimumStress Classification.MinimumWeights Classification.FaceStressModel
open Leaf.Price DiskCovering.N30.Lower.B16.Leaf.Price B15.PositiveCells
abbrev PowerAt (c : Cap) (p : ℕ×ℕ) := ∃ j : Fin 9,c.chain[j.val]?=some p.1 ∧
  p.2=j.val*(c.chain.length-1-j.val)
abbrev TurnAt (p : Cap) (f : Tri) := ∃ j : Fin 9,p.chain[j.val]?=some f.1 ∧
  p.chain[j.val+1]?=some f.2.1 ∧ p.chain[j.val+2]?=some f.2.2

def powerOK (s u : ℕ) (p : ℕ×ℕ) : Bool := decide (
  (∃ i : Fin 16,p.1=16+i.val ∧ p.2=1) ∨ PowerAt (Layout.first s) p ∨ PowerAt (Layout.second s u) p)
def turnOK (s u : ℕ) (f : Tri) : Bool:=decide (TurnAt (Layout.first s) f ∨ TurnAt (Layout.second s u) f)

def pathOK : List ℕ→Bool
  | [s,u] => (Layout.power s u).all (powerOK s u) && (Layout.bends s u).all (turnOK s u)
  | _ => false

theorem path_table : words.all pathOK=true:=by native_decide

noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ) {w : Leg (original M).val→ℝ}

private theorem reflect_norm (b : Bool) (v : Point) : sqNorm (reflect b v)=sqNorm v:=by
  cases b
  · rfl
  · dsimp [reflect,sqNorm]; ring

def readPath (C : MinimumCell M w) (rev : Bool) (j : Fin (2*C.pairs+1)) :=
  reflect rev (world M (C.points (if rev then j.rev else j)))

theorem read_power (hb : M.diagram.B=16) (S : DiskCovering.N30.Lower.B16.LongCells.ReactionSum.Gaps M w) (C : MinimumCell M w) (b : Bool)
    (j : Fin (2*C.pairs+1)) : sqNorm (readPath M C b j)+
      (j.val:ℝ)*((2*C.pairs-j.val:ℕ):ℝ)*(optimalRadius M.count)^2≤1 := by
  unfold readPath
  rw [reflect_norm]
  cases b
  · exact world_power M hb S C j
  · have h:=world_power M hb S C j.rev
    have a : j.rev.val=2*C.pairs-j.val:=by rw [Fin.val_rev];omega
    have back : 2*C.pairs-j.rev.val=j.val:=by have n:=j.isLt;omega
    rw [back,a,mul_comm ((2*C.pairs-j.val:ℕ):ℝ) (j.val:ℝ)] at h
    exact h

theorem consecutive (C : MinimumCell M w) {a b c : Fin (2*C.pairs+1)}
    (ab : a.val+1=b.val) (bc : b.val+1=c.val) :
    orient (world M (C.points a)) (world M (C.points b)) (world M (C.points c))≤0 := by
  have n:=c.isLt
  let i : Fin (2*C.pairs):=⟨a.val,by omega⟩
  let j : Fin (2*C.pairs):=⟨b.val,by omega⟩
  have t:=world_bend M C i j (Fin.ext ab) (by change a.val≤b.val;omega)
  simpa only [show i.castSucc=a from Fin.ext rfl,show i.succ=b from Fin.ext ab,
    show j.succ=c from Fin.ext bc] using t

theorem read_turn (C : MinimumCell M w) (rev : Bool) {a b c : Fin (2*C.pairs+1)}
    (ab : a.val+1=b.val) (bc : b.val+1=c.val) :
    orient (readPath M C rev a) (readPath M C rev b) (readPath M C rev c)≤0 := by
  cases rev
  · exact consecutive M C ab bc
  · have ca:=c.isLt
    have h:=consecutive M C (a:=c.rev) (b:=b.rev) (c:=a.rev)
      (by simp only [Fin.val_rev];omega) (by simp only [Fin.val_rev];omega)
    have det (p q r : Point) : orient (reflect true r) (reflect true q) (reflect true p)=orient p q r:=by
      dsimp [reflect,orient,cross,vsub];ring
    change orient (reflect true (world M (C.points a.rev))) (reflect true (world M (C.points b.rev)))
      (reflect true (world M (C.points c.rev)))≤0
    rw [det];exact h

structure PathMap (C : MinimumCell M w) (rev : Bool) (z : Site→Point) (cap : Cap) : Prop where
  length_eq : cap.chain.length=2*C.pairs+1
  role : ∀ (j : Fin (2*C.pairs+1)) (u : ℕ),cap.chain[j.val]?=some u → z (node u)=readPath M C rev j

theorem power_row (hb : M.diagram.B=16) (S : DiskCovering.N30.Lower.B16.LongCells.ReactionSum.Gaps M w) (C : MinimumCell M w)
    {rev : Bool} {z : Site→Point} {c : Cap} (P : PathMap M C rev z c) {p : ℕ×ℕ} (row : PowerAt c p) :
    sqNorm (z (node p.1))+(p.2:ℝ)*(optimalRadius M.count)^2≤1 := by
  obtain ⟨v,hv,cost⟩:=row
  obtain ⟨n,_⟩:=List.getElem?_eq_some_iff.mp hv
  let j : Fin (2*C.pairs+1):=⟨v.val,P.length_eq ▸ n⟩
  have mul : p.2=j.val*(2*C.pairs-j.val):=by simpa [P.length_eq,j] using cost
  rw [P.role j _ hv,mul,Nat.cast_mul]
  exact read_power M hb S C rev j

theorem turn_row (C : MinimumCell M w) {rev : Bool} {z : Site→Point} {c : Cap}
    (P : PathMap M C rev z c) {f : Tri} (row : TurnAt c f) : LocalLedger.turn z f≤0 := by
  obtain ⟨v,ha,hb,hc⟩:=row
  obtain ⟨na,_⟩:=List.getElem?_eq_some_iff.mp ha
  obtain ⟨nb,_⟩:=List.getElem?_eq_some_iff.mp hb
  obtain ⟨nc,_⟩:=List.getElem?_eq_some_iff.mp hc
  let j : Fin (2*C.pairs+1):=⟨v.val,P.length_eq ▸ na⟩
  let k : Fin (2*C.pairs+1):=⟨v.val+1,P.length_eq ▸ nb⟩
  let l : Fin (2*C.pairs+1):=⟨v.val+2,P.length_eq ▸ nc⟩
  change orient (z (node f.1)) (z (node f.2.1)) (z (node f.2.2))≤0
  rw [P.role j _ ha,P.role k _ hb,P.role l _ hc]
  exact read_turn M C rev rfl rfl

theorem path_receipts (hb : (original M).val.B=16) (hB : M.diagram.B=16) (S : DiskCovering.N30.Lower.B16.LongCells.ReactionSum.Gaps M w)
    (C E : MinimumCell M w) (d : Description) (a : Fin 16) (rev : Bool) (y : Site→Point)
    (left : PathMap M C rev (circleChart M hb a rev y) (Layout.first d.chart.1))
    (right : PathMap M E rev (circleChart M hb a rev y) (Layout.second d.chart.1 d.chart.2)) :
    let z:=circleChart M hb a rev y
    (∀ p∈Layout.power d.chart.1 d.chart.2,sqNorm (z (node p.1))+(p.2:ℝ)*(optimalRadius M.count)^2≤sqNorm (z (pin 0))) ∧
    (∀ f∈Layout.bends d.chart.1 d.chart.2,LocalLedger.turn z f≤0) := by
  let z:=circleChart M hb a rev y
  have ok:=List.all_eq_true.mp path_table [d.chart.1,d.chart.2] (List.mem_of_getElem? d.lookup)
  obtain ⟨ps,ts⟩:=Bool.and_eq_true_iff.mp ok
  have unit : sqNorm (z (pin 0))=1:=by
    rw [show z (pin 0)=physicalPin M hb a rev 0 from on_pin M hb a rev y 0,physicalPin,reflect_norm,pin_unit]
  refine ⟨?_,?_⟩
  · intro p hp
    rw [unit]
    have yes:=of_decide_eq_true (List.all_eq_true.mp ps p hp)
    rcases yes with ⟨j,n,s⟩|L|R
    · rw [n,s]
      have obj : node (16+j.val)=own j.val:=by simp [own,Nat.mod_eq_of_lt j.isLt]
      rw [obj,on_owner,physicalOwner,reflect_norm]
      simpa only [Nat.cast_one,one_mul] using world_wall M ((original M).val.boundary.owner
        ((original M).val.boundary.next (edge M hb a rev j)))
    · exact power_row M hB S C left L
    · exact power_row M hB S E right R
  · intro f hf
    rcases of_decide_eq_true (List.all_eq_true.mp ts f hf) with L|R
    · exact turn_row M C left L
    · exact turn_row M E right R

end
end DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.Source
open DiskCovering.N30.Lower.B16.LongCells (MinimumCell)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.ShortCaps Classification.ShortSeparator Classification.MinimumStress Classification.MinimumWeights Classification.FaceStressModel
open B15.PositiveCells DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation DiskCovering.Geometry.Radial.BoundaryFaceOrientation
noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ) {w : Leg (original M).val→ℝ}

abbrev fourSite (C : MinimumCell M w) (rev : Bool) (j : Fin 3) :=
  DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.FourEar.owner (original M).val ((original M).val.boundary.next C.first) (if rev then 2-j.val else j.val)

structure FourPacket {C : MinimumCell M w} {j : Fin (2*C.pairs+1)} {e f : (original M).val.Face}
    (F : DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.FourEar.Realization M C j e f) (rev : Bool) where
  kernel : Root M rev (fourSite M C rev 0) (fourSite M C rev 2) (fourSite M C rev 1)
  same : kernel.face=f
  oriented : Mark (original M).val rev e (fourSite M C rev 0) (fourSite M C rev 1) (fourSite M C rev 2)

theorem four_packet (hb : (original M).val.B=16) {C : MinimumCell M w} {j : Fin (2*C.pairs+1)} {e f : (original M).val.Face}
    (F : DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.FourEar.Realization M C j e f) (rev : Bool) : Nonempty (FourPacket M F rev) := by
  let D:=(original M).val
  let i:=D.boundary.next C.first
  let v:=DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.FourEar.owner D i
  have mem (t : Fin 3) : v t.val∈e.val:=by fin_cases t <;> (dsimp [v,i,D]; rw [F.faces.labels]; simp)
  have ne (a b : Fin 3) (ab : a≠b) : v a.val≠v b.val:=fun eq=>ab (Fin.ext
    (path_injOn D i (k:=3) (hb ▸ (by omega : 3≤16)) (Finset.mem_range.mpr a.isLt) (Finset.mem_range.mpr b.isLt) (D.boundary.owner_injective eq)))
  have A : KernelSide M (C.points j) (v 0) (v 2) f:=by
    dsimp [v,i,D] at *
    rw [F.terminal]
    exact F.kernelSide
  obtain ⟨R,rf⟩:=root M A rev F.faces.reverse (mem 1) (ne 1 0 (by decide)) (ne 1 2 (by decide))
  cases rev with
  | false =>
    refine ⟨⟨R,rf,?_,mem 2,ne 2 0 (by decide),ne 2 1 (by decide)⟩⟩
    have eq : v 1=D.boundary.owner (D.boundary.next i):=congrArg D.boundary.owner (path_step D i 0)
    change (v 0,v 1)∈_
    rw [eq]
    exact boundary_face_directed D.boundary D.normalizedCover D.rho_half i e (mem 0) (eq ▸ mem 1)
  | true =>
    refine ⟨⟨R,rf,?_,mem 0,ne 0 2 (by decide),ne 0 1 (by decide)⟩⟩
    have eq : v 2=D.boundary.owner (D.boundary.next (path D i 1)):=congrArg D.boundary.owner (path_step D i 1)
    change (v 1,v 2)∈_
    rw [eq]
    exact boundary_face_directed D.boundary D.normalizedCover D.rho_half (path D i 1) e (mem 1) (eq ▸ mem 2)

end
end DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.Source
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Eight.TwoSite
open DiskCovering.N30.Lower.B16.LongCells (MinimumCell)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.MinimumStress Classification.MinimumWeights Classification.FaceStressModel
open Classification.LocalBalance B15.PositiveCells Leaf.Price DiskCovering.N30.Lower.B16.Leaf.Price DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
open scoped BigOperators Fin.NatCast
noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ) {w : Leg (original M).val→ℝ}
variable (C : MinimumCell M w) (eight : C.band=.eight) (K : DiskCovering.N30.Lower.B17.Base16.B16.LongCells.EightSites.Original M C eight)

def rootTip (j : Fin 3) : Fin (original M).val.m :=
  (directed_edge_owners (original M).val.normalizedCover (K.face j) (K.kernel j).edge).choose

theorem root_marks (j : Fin 3) : let y:=rootTip M C eight K j
    y∈(K.face j).val ∧ K.site j.castSucc∈(K.face j).val ∧ K.site j.succ∈(K.face j).val ∧
    K.site j.castSucc≠K.site j.succ ∧ K.site j.succ≠y ∧ K.site j.castSucc≠y:=
  let t:=(directed_edge_owners (original M).val.normalizedCover (K.face j) (K.kernel j).edge).choose_spec
  ⟨t.1,t.2.1,t.2.2.1,t.2.2.2.1,t.2.2.2.2.1,t.2.2.2.2.2.1⟩

def spill (v : Site) : Point:=match v.val with
  | 32 => originalCenter M (K.site 1)
  | 33 => originalCenter M (K.site 2)
  | 34 => originalWitness M (K.face 0)
  | 35 => originalWitness M (K.face 1)
  | 36 => originalWitness M (K.face 2)
  | 37 => originalCenter M (rootTip M C eight K 0)
  | 38 => originalCenter M (rootTip M C eight K 1)
  | 39 => originalCenter M (rootTip M C eight K 2)
  | _ => (0,0)

variable (hb : (original M).val.B=16)
def z :=circleChart M hb (C.first.cast hb) false (spill M C eight K)

def O (j : ℕ) := (original M).val.boundary.owner (afterPin M C.first (j+1))
def orderSites (s : ℕ) (j : Fin 9) : ℕ:=![0,16,34,32,35,33,36,17+s,s+2] j
abbrev walk:=orderSites 3
def centerName (s : ℕ) (j : Fin 4) : ℕ:=![16,32,33,17+s] j

theorem pin_position (i : Fin 16) : z M C eight K hb (pin i.val)=originalPin M (afterPin M C.first i.val):=by
  rw [z,on_pin]
  change originalPin M (Fin.cast hb.symm (Fin.cast hb C.first+i))=_
  apply congrArg (originalPin M)
  apply Fin.cast_injective (h:=hb)
  rw [pin_phase,Fin.cast_cast,Fin.cast_refl,id_eq]
  rw [show (i.val : Fin 16)=i from Fin.ext (Nat.mod_eq_of_lt i.isLt)]

theorem owner_position (i : Fin 16) : z M C eight K hb (own i.val)=originalCenter M (O M C i.val):=by
  rw [z,owner_at M hb (C.first.cast hb) false _ i]
  change originalCenter M ((original M).val.boundary.owner (Fin.cast hb.symm (Fin.cast hb C.first+(i+1))))=_
  apply congrArg (originalCenter M)
  apply congrArg (original M).val.boundary.owner
  apply Fin.cast_injective (h:=hb)
  rw [pin_phase,Fin.cast_cast,Fin.cast_refl,id_eq,Nat.cast_add,Nat.cast_one]
  rw [show (i.val : Fin 16)=i from Fin.ext (Nat.mod_eq_of_lt i.isLt)]

theorem center (s : ℕ) (size : C.inside=s) (bound : s≤4) (j : Fin 4) :
    z M C eight K hb (node (centerName s j))=originalCenter M (K.site j):=by
  fin_cases j
  · change z M C eight K hb (own (0:Fin 16).val)=_
    dsimp only
    rw [owner_position,Fin.val_zero,show K.site ⟨0,by decide⟩=K.site 0 from rfl,K.first]
    simp only [O,leftOwner,site]
    rw [after_step M C.first 0];rfl
  · rfl
  · rfl
  · let t : Fin 16:=⟨s+1,by omega⟩
    have p : node (17+s)=own t.val:=by
      change node (17+s)=node (16+(s+1)%16)
      rw [Nat.mod_eq_of_lt (by omega : s+1<16)];congr 1;omega
    change z M C eight K hb (node (17+s))=_
    dsimp only
    rw [p,owner_position,show K.site ⟨3,by decide⟩=K.site 3 from rfl,K.last]
    simp [t,O,rightOwner,size,site,Nat.add_assoc]

theorem witness (j : Fin 3) : z M C eight K hb (node (34+j.val))=originalWitness M (K.face j):=by
  fin_cases j <;> rfl

theorem third (j : Fin 3) : z M C eight K hb (node (37+j.val))=originalCenter M (rootTip M C eight K j):=by
  fin_cases j <;> rfl

theorem walked (s : ℕ) (size : C.inside=s) (bound : s≤4) (j : Fin 9) :
    z M C eight K hb (node (orderSites s j))=world M (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.EightSites.point M C eight j):=by
  have odd (a : Fin 4) : z M C eight K hb (node (centerName s a))=world M (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.EightSites.point M C eight (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.EightSites.station a)):=by
    rw [center M C eight K hb s size bound,K.sits,world_site]
  have even (a : Fin 3) : z M C eight K hb (node (34+a.val))=world M (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.EightSites.point M C eight (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.EightSites.between a)):=by
    rw [witness,(K.kernel a).witness,world_tip]
  have n:=DiskCovering.N30.Lower.B17.Base16.B16.LongCells.EightSites.size M C eight
  fin_cases j
  · change z M C eight K hb (pin (0:Fin 16).val)=world M (C.points 0)
    rw [pin_position,C.ends.1,world_pin];rfl
  · exact odd 0
  · exact even 0
  · exact odd 1
  · exact even 1
  · exact odd 2
  · exact even 2
  · exact odd 3
  · let t : Fin 16:=⟨s+2,by omega⟩
    have pp : node (s+2)=pin t.val:=by change node (s+2)=node ((s+2)%16);rw [Nat.mod_eq_of_lt t.isLt]
    change z M C eight K hb (node (s+2))=world M (C.points _)
    dsimp only
    have atEnd : Fin.cast (congrArg (·+1) n) ⟨8,by decide⟩=Fin.last (2*C.pairs):=Fin.ext n
    rw [pp,atEnd,C.ends.2,world_pin,pin_position,size]

def rootTri (s : ℕ) (j : Fin 3) : Tri:=(centerName s j.castSucc,centerName s j.succ,37+j.val)
theorem roots_eq (s : ℕ) : chainRoots s=List.ofFn (fun j : Fin 3=>(34+j.val,rootTri s j)):=rfl

theorem root_cost (s : ℕ) (size : C.inside=s) (bound : s≤4) (j : Fin 3) :
    valuation (z M C eight K hb) (triangle (rootTri s j))=8*B15.PositiveCells.OriginalRows.originalArea M (K.face j):=by
  let v:=z M C eight K hb
  let t:=rootTip M C eight K j
  have h:=root_marks M C eight K j
  have eq:=B15.PositiveCells.OriginalRows.directed_area M (K.face j) (K.kernel j).edge h.1 h.2.2.2.2.2.symm h.2.2.2.2.1.symm
  simp only [rootTri,triangle_value,center M C eight K hb s size bound,third]
  linarith only [eq]

theorem root_rods (s : ℕ) (size : C.inside=s) (bound : s≤4) (v : Vec) (hv : v∈(chainRoots s).flatMap (fun a=>faceRods a.1 a.2)) :
    Fits (z M C eight K hb) (optimalRadius M.count) (chargeRod v):=by
  obtain ⟨p,mem,wire⟩:=List.mem_flatMap.mp hv
  rw [roots_eq] at mem
  obtain ⟨j,rfl⟩:=List.mem_ofFn.mp mem
  obtain ⟨n,hn,rfl⟩:=List.mem_map.mp wire
  have h:=root_marks M C eight K j
  change n∈[centerName s j.castSucc,centerName s j.succ,37+j.val] at hn
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
  dsimp only [Fits,chargeRod,DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.cost]
  rw [ite_eq_right Bool.false_ne_true]
  rw [distVec,distance,witness]
  norm_num
  rcases hn with rfl|rfl|rfl
  · rw [center M C eight K hb s size bound];exact physical_face_rod M _ ⟨_,h.2.1⟩
  · rw [center M C eight K hb s size bound];exact physical_face_rod M _ ⟨_,h.2.2.1⟩
  · rw [third];exact physical_face_rod M _ ⟨_,h.1⟩

end
end DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Eight.TwoSite
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixOne
open DiskCovering.Geometry.Basic (cross dot dot_le_length_mul length length_nonneg length_sq sqNorm vadd vsmul vsub)
open B15.PositiveCells B15.Endpoint
noncomputable section

def rotate (θ : ℝ) (x : Point) : Point :=
  (Real.cos θ*x.1+Real.sin θ*x.2,Real.cos θ*x.2-Real.sin θ*x.1)

def coord (Q θ : ℝ) (o x : Point) : Point:=rotate θ (endFrame Q 1 o x)

theorem coord_sub (Q θ : ℝ) (o x y : Point) : coord Q θ o (vsub x y)=vsub (coord Q θ o x) (coord Q θ o y):=by
  rw [coord,frame_sub]
  apply Prod.ext <;> dsimp [coord,rotate,vsub] <;> ring

theorem coord_mirror (Q θ : ℝ) (o a b x : Point) :
    coord Q θ o (reflectedTip a b x)=reflectedTip (coord Q θ o a) (coord Q θ o b) (coord Q θ o x):=by
  apply Prod.ext <;> dsimp [coord,rotate,endFrame,reflectedTip,dot,cross] <;> ring

theorem coord_dist {Q : ℝ} (q : 0<Q) {o : Point} (uo : sqNorm o=Q^2) (θ : ℝ) (a b : Point) :
    sqDist (coord Q θ o a) (coord Q θ o b)=sqDist a b:=by
  have keep (x y : Point) : sqDist (rotate θ x) (rotate θ y)=sqDist x y:=by
    dsimp only [rotate,sqDist,Prod.fst,Prod.snd]
    linear_combination ((x.1-y.1)^2+(x.2-y.2)^2)*(Real.cos_sq_add_sin_sq θ)
  exact (keep _ _).trans (frame_distance q (by norm_num : (1:ℝ)^2=1) uo a b)

theorem coord_norm {Q : ℝ} (q : 0<Q) {o : Point} (uo : sqNorm o=Q^2) (θ : ℝ) (a : Point) :
    sqNorm (coord Q θ o a)=sqNorm a:=by
  have h:=coord_dist q uo θ a (0,0)
  simpa only [coord,rotate,endFrame,dot,cross,sqNorm,sqDist,Prod.fst,Prod.snd,mul_zero,
    add_zero,sub_zero,zero_div,one_mul] using h

theorem coord_cross {Q : ℝ} (q : 0<Q) {o : Point} (uo : sqNorm o=Q^2) (θ : ℝ) (a b : Point) :
    cross (coord Q θ o a) (coord Q θ o b)=cross a b:=by
  have keep (x y : Point) : cross (rotate θ x) (rotate θ y)=cross x y:=by
    dsimp only [rotate,cross,Prod.fst,Prod.snd]
    linear_combination (x.1*y.2-x.2*y.1)*(Real.cos_sq_add_sin_sq θ)
  exact (keep _ _).trans (frame_turn q uo a b)

theorem coord_pin {Q : ℝ} (q : 0<Q) (θ t : ℝ) (o x : Point)
    (dx : dot o x=Q^2*Real.cos t) (dy : cross o x=Q^2*Real.sin t) :
    coord Q θ o x=(Q*Real.cos (t-θ),Q*Real.sin (t-θ)):=by
  dsimp only [coord,rotate,endFrame,Prod.fst,Prod.snd]
  rw [dx,dy,Real.cos_sub,Real.sin_sub]
  apply Prod.ext <;> dsimp <;> field_simp [q.ne']

theorem end_sin {θ u : ℝ} (tp : 0<θ) (sm : θ≤13/40) (up : 0≤u) (ub : u≤Real.pi/2) :
    Real.sin θ≤Real.sin (θ+u):=by
  by_cases hi : θ+u≤Real.pi/2
  · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith only [tp,Real.pi_pos]) hi (by linarith only [up])
  rw [←Real.sin_pi_sub (θ+u)]
  exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith only [tp,Real.pi_pos]) (by linarith only [hi])
    (by linarith only [ub,sm,Real.pi_gt_three])

theorem in_cone_height {u v d : Point} {s : ℝ} (s0 : 0≤s)
    (uu : sqNorm u=1) (vv : sqNorm v=1) (dd : sqNorm d=1)
    (left : s≤u.2) (right : s≤v.2) (h : InRodCone u v d) : s≤d.2:=by
  obtain ⟨a,b,ha,hb,rfl⟩:=h
  have len {x : Point} (eq : sqNorm x=1) : length x=1:=by
    have p:=length_sq x
    rw [eq] at p
    nlinarith only [p,length_nonneg x]
  have upper:=dot_le_length_mul u v
  rw [len uu,len vv,one_mul] at upper
  have sum : sqNorm (vadd (vsmul a u) (vsmul b v))=a^2*sqNorm u+b^2*sqNorm v+2*a*b*dot u v:=by
    dsimp [sqNorm,vadd,vsmul,dot];ring
  rw [dd,uu,vv] at sum
  have size : 1≤a+b:=by
    by_contra! small
    nlinarith only [sum,mul_le_mul_of_nonneg_left upper (by positivity : 0≤2*a*b),
      mul_pos (sub_pos.mpr small) (by linarith only [ha,hb] : 0<1+(a+b))]
  change s≤a*u.2+b*v.2
  nlinarith only [mul_le_mul_of_nonneg_left left ha,mul_le_mul_of_nonneg_left right hb,
    mul_le_mul_of_nonneg_right size s0]

theorem coord_cone {Q θ : ℝ} {o u v d : Point} (h : InRodCone u v d) :
    InRodCone (coord Q θ o u) (coord Q θ o v) (coord Q θ o d):=by
  obtain ⟨a,b,ha,hb,rfl⟩:=h
  refine ⟨a,b,ha,hb,?_⟩
  apply Prod.ext <;> dsimp [coord,rotate,endFrame,vadd,vsmul,dot,cross] <;> ring

theorem pay_footprint {Q u a : ℝ} (q : 55/12≤Q) (up : 0≤u) (hi : u≤Real.pi)
    (pay : a≤beta Q u) : 2*Q*a≤64/25*Real.sin u:=by
  have sn:=Real.sin_nonneg_of_mem_Icc ⟨up,hi⟩
  have qt : 0<Q:=by linarith only [q]
  have den : 0<Q-Real.cos u:=by linarith only [q,Real.cos_le_one u]
  have ben : 0≤beta Q u:=Real.arctan_nonneg.mpr (div_nonneg sn den.le)
  have est : beta Q u≤Real.sin u/(Q-Real.cos u):=by
    simpa only [beta,Real.tan_arctan] using Real.le_tan ben (Real.arctan_lt_pi_div_two _)
  have coeff : 2*Q≤64/25*(Q-Real.cos u):=by linarith only [q,Real.cos_le_one u]
  have first:=mul_le_mul_of_nonneg_left (pay.trans est) (show 0≤2*Q by linarith only [qt])
  apply first.trans
  rw [←mul_div_assoc]
  exact (div_le_iff₀ den).mpr (by nlinarith only [mul_le_mul_of_nonneg_right coeff sn])

theorem pin_shift {θ Q a : ℝ} (hQ : 0<Q) (hp : 0≤a) (ht : a≤θ) (sm : θ≤Real.pi)
    (_top : 0≤θ) :
    Q*Real.cos θ≤Q*Real.cos (2*a-θ) ∧ Q*Real.sin (2*a-θ)+Q*Real.sin θ≤2*Q*a:=by
  have bound : |2*a-θ|≤θ:=abs_le.mpr ⟨by linarith only [hp],by linarith only [ht]⟩
  have cs:=Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg (2*a-θ)) sm bound
  rw [Real.cos_abs] at cs
  have dif:=Real.abs_sin_sub_sin_le (2*a-θ) (-θ)
  rw [Real.sin_neg,show 2*a-θ-(-θ)=2*a by ring,_root_.abs_of_nonneg (a:=2*a) (by linarith only [hp])] at dif
  have rise:=(le_abs_self _).trans dif
  exact ⟨mul_le_mul_of_nonneg_left cs hQ.le,by nlinarith only [mul_le_mul_of_nonneg_left rise hQ.le]⟩

end
end DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixOne
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixRing
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.ShortSeparator Classification.ShortCaps Classification.BoundaryFacePrices
open Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile Classification.EighteenFan.OuterPairs
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation B15.PositiveCells.ShellFan
open scoped BigOperators
noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
variable (full : originalBlock M.root=interiorSites M.diagram.center)

/-- On a physical SOO face the directed owner edge names both endpoints of
its unique port. This fixes its position in the original oriented shell star. -/
theorem receiver {u v : Fin M.diagram.B} (f : M.diagram.Face) {x : Fin M.diagram.m}
    (inside : x∈Q M.diagram) (mem : x∈f.val)
    (edge : (O M.diagram u,O M.diagram v)∈directedEdges (positiveTriangle f)) :
    ∃ a : Port M P full,P.vertex a.1=x ∧ atom M P full a.1 a.2=f ∧
      left M P full a.1 a.2=u ∧ right M P full a.1 a.2=v:=by
  let D:=M.diagram
  have diff (k : Fin D.B) : x≠O D k:=fun h=>out D k (h ▸ inside)
  obtain ⟨_,_,uf,vf,uv,_⟩:=directed_edge_owners D.normalizedCover f edge
  have labels:=face_vertices_of_three D.normalizedCover f (diff u) (diff v) uv mem uf vf
  have sel : f∈layer D (Q D) 1:=by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _,?_⟩
    have eq : f.val∩Q D={x}:=by
      ext j
      rw [labels,Finset.mem_inter,Finset.mem_insert,Finset.mem_insert,Finset.mem_singleton,Finset.mem_singleton]
      constructor
      · rintro ⟨rfl|rfl|rfl,hj⟩
        · rfl
        · exact (out D u hj).elim
        · exact (out D v hj).elim
      · rintro rfl;exact ⟨Or.inl rfl,inside⟩
    rw [eq,Finset.card_singleton]
  obtain ⟨a,hit⟩:=(entries M P full).surjective ⟨f,sel⟩
  have eqf : atom M P full a.1 a.2=f:=congrArg Subtype.val hit
  let l:=left M P full a.1 a.2
  let r:=right M P full a.1 a.2
  obtain ⟨tags,_,turn⟩:=atom_incidence M P full a.1 a.2
  rw [eqf] at tags turn
  have get (k : Fin D.B) (h : O D k∈f.val) : k=u ∨ k=v:=by
    rw [labels,Finset.mem_insert,Finset.mem_insert,Finset.mem_singleton] at h
    exact (h.resolve_left ((diff k).symm)).imp (fun e=>D.boundary.owner_injective e) (fun e=>D.boundary.owner_injective e)
  have center : P.vertex a.1=x:=by
    have inS : P.vertex a.1∈Q D:=by
      change P.vertex a.1∈interiorSites M.diagram.center
      rw [←full]
      exact (Finset.mem_inter.mp (P.vertex_mem a.1)).1
    have m : P.vertex a.1∈f.val:=by rw [tags];simp
    rw [labels,Finset.mem_insert,Finset.mem_insert,Finset.mem_singleton] at m
    exact m.resolve_right (fun h=>h.elim (fun e=>out D u (e ▸ inS)) (fun e=>out D v (e ▸ inS)))
  obtain ⟨_,_,lf,rf,lr,_⟩:=directed_edge_owners D.normalizedCover f turn
  rcases get l lf with lu|lv <;> rcases get r rf with ru|rv
  · exact (lr (congrArg (O D) (lu.trans ru.symm))).elim
  · exact ⟨a,center,eqf,lu,rv⟩
  · have anti : (O D v,O D u)∈directedEdges (positiveTriangle f):=by simpa only [←lv,←ru] using turn
    exact (DiskCovering.Geometry.CentralPatch.CentralPatchIncidence.positive_no_reverse D.normalizedCover f edge anti).elim
  · exact (lr (congrArg (O D) (lv.trans rv.symm))).elim

theorem width_of_mark {i : Fin P.size} (j : Fin (width M P full i)) (long : jump M P full i j=2)
    (bound : DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.steps M P full i≤3) : width M P full i≤2:=by
  let n:=width M P full i
  have fee (k : Fin n) : 1+(if k=j then 1 else 0)≤jump M P full i k:=by
    by_cases eq : k=j
    · subst k;rw [long];simp
    · rw [ite_eq_right eq];dsimp only [jump];split <;> decide
  have paid:=Finset.sum_le_sum (s:=Finset.univ) (fun k _=>fee k)
  have total : (∑ k : Fin n,(1+(if k=j then (1:ℕ) else 0)))=n+1:=by simp [Finset.sum_add_distrib]
  rw [total,←DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.sum_steps] at paid
  omega

theorem serial_injective (i : Fin P.size) : Function.Injective (site M P full i):=by
  intro a b eq
  have sites:=congrArg M.diagram.boundary.owner eq
  change M.diagram.boundary.owner (serial M P full i a)=M.diagram.boundary.owner (serial M P full i b) at sites
  rw [serial_eq,serial_eq] at sites
  have same:=congrArg Fin.val ((star M P full i).vertex.injective sites)
  apply Fin.ext
  change a.val+1=b.val+1 at same
  omega

end
end DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixRing
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.OneEarWords
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open Classification.EighteenFan.OuterPairs Classification.ShortSeparator Classification.BoundaryFacePrices Classification.ShortCaps
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.Rod.TwoLayerBoundaryCount B15.PositiveCells.ShellFan DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns
open DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles DiskCovering.Geometry.Rod.FiniteDirectedCycles
open scoped BigOperators Fin.NatCast

/-- Bounded ordered words with prescribed length and sum. Prefixes whose
first digit exceeds the remaining sum are never generated. -/
def words : ℕ→ℕ→List (List ℕ)
  | 0,n=>if n=0 then [[]] else []
  | k+1,n=>(List.range (min n 2+1)).flatMap (fun i=>(words k (n-i)).map (i::·))

private theorem complete (w : List ℕ) (small : ∀ i∈w,i≤2) : w∈words w.length w.sum := by
  induction w with
  | nil => simp [words]
  | cons x xs ih =>
    have bound:=small x (List.mem_cons_self)
    have rest:=ih (fun i hi=>small i (List.mem_cons_of_mem _ hi))
    simp only [List.length_cons,List.sum_cons,words,List.mem_flatMap,List.mem_range]
    refine ⟨x,by omega,?_⟩
    apply List.mem_map.mpr
    exact ⟨xs,by simpa using rest,rfl⟩

noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
variable (full : originalBlock M.root=interiorSites M.diagram.center) (Z : DiskCovering.N30.Lower.B17.Base16.B16.OneEarSource.Source M P full)
local notation "D" => M.diagram

theorem dim : P.size-1+1=P.size := Nat.sub_add_cancel (by have:=P.size_ge_three;omega)

def slot : Fin (P.size-1+1) ≃ Fin P.size :=
  (finCongr (dim M P)).trans (Equiv.ofBijective _ (rotateAt_bijective Z.root))

def tailWord := List.ofFn (fun i : Fin (P.size-1)=>width M P full (slot M P full Z i.succ))

private theorem origin : slot M P full Z 0=Z.root := rfl

private theorem off (i : Fin (P.size-1)) : slot M P full Z i.succ≠Z.root :=
  fun h=>Fin.succ_ne_zero i ((slot M P full Z).injective (h.trans (origin M P full Z).symm))

theorem totals : (tailWord M P full Z).length=P.size-1 ∧
    (tailWord M P full Z).sum+(width M P full Z.root-1)=14 := by
  refine ⟨List.length_ofFn,?_⟩
  have sum:=(slot M P full Z).sum_comp (width M P full)
  rw [Fin.sum_univ_succ,origin,Z.slots] at sum
  rw [tailWord,List.sum_ofFn]
  have somePort:=Z.seam.isLt
  omega

def representative (l r : ℕ) (w : List ℕ) : List ℕ :=
  if l=1 then w.reverse else if r=0 then min w w.reverse else w

def fullKey : ℕ × List ℕ :=
  (width M P full Z.root-1,representative Z.seam.val (width M P full Z.root-1-Z.seam.val) (tailWord M P full Z))

/-- The three consecutive mixed triangle labels cannot use either boundary
edge of the ear. In the original forward reading the first owner is at
offset 2 through 13; reflection reverses the four fan owners. -/
def TripleStart (i : Fin P.size) : Prop :=
  let root:=DiskCovering.N30.Lower.B17.Base16.B16.OneEarSource.start M P full Z
  ∃ k : ℕ,2≤k ∧ k≤13 ∧ first M P i=path D root k ∧
    2≤min k (15-k) ∧ min k (15-k)≤7 ∧
    (∀ j : Fin 4,((2:Fin 16)-((k:Fin 16)+(j.val:Fin 16)))=
      ((15-k:ℕ):Fin 16)+((3-j.val:ℕ):Fin 16))

private theorem triple_start (hb : M.diagram.B=16) {i : Fin P.size} (n : width M P full i=3)
    (faces : ∀j : Fin 3,face D (path D (first M P i) j.val)=atom M P full i (j.cast n.symm)) :
    TripleStart M P full Z i := by
  let root:=DiskCovering.N30.Lower.B17.Base16.B16.OneEarSource.start M P full Z
  let k:=delta D root (first M P i)
  have room : k<16 := by
    have h:=(first M P i-root).isLt
    simpa only [k,delta,hb] using h
  have place:=path_delta D root (first M P i)
  change path D root k=first M P i at place
  have ear (l : Fin 2) : IsOwnerFace D (face D (path D root l.val)) := by
    fin_cases l
    · exact Z.cap.pure
    · change IsOwnerFace D (face D (path D root 1))
      rw [path_step D root 0]
      change IsOwnerFace D (face D (N D root))
      have hsame : face D (N D root)=face D root := Z.cap.same
      rw [hsame]
      exact Z.cap.pure
  have miss (j : Fin 3) (l : Fin 2) (same : (k+j.val)%16=l.val) : False := by
    have address : path D (first M P i) j.val=path D root l.val := by
      rw [←place]
      apply Fin.ext
      simp only [path,finRotate_iterate_val,hb,Nat.mod_add_mod,Nat.add_assoc]
      rw [←Nat.add_mod_mod root.val (k+j.val) 16,same]
    have zero:= (pure_iff D _).mp (ear l)
    rw [←address,faces j] at zero
    have one:=(atom_incidence M P full i (j.cast n.symm)).2.1
    have x := (Finset.mem_filter.mp zero).2
    have y := (Finset.mem_filter.mp one).2
    omega
  have bound : 2≤k ∧ k≤13 := by
    have zero:=miss 0 0
    have one:=miss 0 1
    have fourteen:=miss 2 0
    have fifteen:=miss 1 0
    change (k+0)%16=0 → False at zero
    change (k+0)%16=1 → False at one
    change (k+2)%16=0 → False at fourteen
    change (k+1)%16=0 → False at fifteen
    have step : ∀ n<16,(n+0)%16≠0 → (n+0)%16≠1 → (n+2)%16≠0 → (n+1)%16≠0 → 2≤n ∧ n≤13 := by omega
    exact step k room zero one fourteen fifteen
  refine ⟨k,bound.1,bound.2,place.symm,by omega,by omega,?_⟩
  intro j
  have ok : ∀ a<(14:ℕ),∀ b<(4:ℕ),((2:Fin 16)-((a:Fin 16)+(b:Fin 16)))=((15-a:ℕ):Fin 16)+((3-b:ℕ):Fin 16) := by decide
  exact ok k (by omega) j.val j.isLt

def Triple : Prop :=
  ∃ (s : Fin (P.size-1)) (eq : width M P full (slot M P full Z s.succ)=3),
    (∀ j : Fin 3,face D (path D (first M P (slot M P full Z s.succ)) j.val)=
       atom M P full (slot M P full Z s.succ) (j.cast eq.symm)) ∧
    TripleStart M P full Z (slot M P full Z s.succ) ∧
    DiskCovering.N30.Lower.B17.Base16.B16.OneEarTriple.Patch M P full Z (slot M P full Z s.succ) eq ∧ DiskCovering.N30.Lower.B17.Base16.B16.OneEarTriple.Signed M P full (slot M P full Z s.succ) eq

def Reduced : Prop :=
  let q:=fullKey M P full Z
  q.1≤1 ∧ q.2∈words (P.size-1) (14-q.1) ∧ (q.1=0 → q.2≤q.2.reverse) ∧
    (q.2=tailWord M P full Z ∨ q.2=(tailWord M P full Z).reverse)

theorem divide (hm : M.diagram.m≤30) (hb : M.diagram.B=16) (one : ears D=1) :
    Triple M P full Z ∨ Reduced M P full Z := by
  let w:=tailWord M P full Z
  let B:=bounded M P full hb hm one.le
  have cap (s : Fin (P.size-1)) : width M P full (slot M P full Z s.succ)≤3 := by
    have bound:=B.cap (slot M P full Z s.succ)
    simpa only [Z.widths,ite_eq_right (off M P full Z s),add_zero] using bound
  by_cases large : ∃ s : Fin (P.size-1),width M P full (slot M P full Z s.succ)=3
  · obtain ⟨s,n⟩:=large
    let i:=slot M P full Z s.succ
    have ordinary (j : Fin (width M P full i)):=Z.ordinary i j
      (fun equal=>off M P full Z s (congrArg Sigma.fst equal))
    have «prefix» (d : ℕ) (fits : d≤width M P full i) : offset M P full i d=d := by
      induction d with
      | zero => simp [offset]
      | succ d ih =>
        let j : Fin (width M P full i):=⟨d,by omega⟩
        rw [show offset M P full i (d+1)=offset M P full i d+jump M P full i j from next_offset M P full i j,
          (ordinary j).1,ih (by omega)]
    have faces (j : Fin 3) : face D (path D (first M P i) j.val)=atom M P full i (j.cast n.symm) := by
      have eq:=(ordinary (j.cast n.symm)).2
      have hpre:=«prefix» (j.cast n.symm).val (j.cast n.symm).isLt.le
      simp only [Fin.val_cast] at eq hpre
      simpa only [hpre] using eq
    have patch:=DiskCovering.N30.Lower.B17.Base16.B16.OneEarTriple.physical M P full Z one.le i (off M P full Z s) n «prefix»
    exact Or.inl ⟨s,n,faces,triple_start M P full Z hb n faces,patch,DiskCovering.N30.Lower.B17.Base16.B16.OneEarTriple.signed M P full Z i n patch⟩
  · have small (u : ℕ) (hu : u∈w) : u≤2 := by
      obtain ⟨s,e⟩:=List.mem_ofFn.mp hu
      have upper:=cap s
      have miss : width M P full (slot M P full Z s.succ)≠3 := fun eq=>large ⟨s,eq⟩
      change width M P full (slot M P full Z s.succ)=u at e
      omega
    let d:=width M P full Z.root-1
    let r:=d-Z.seam.val
    let rep:=representative Z.seam.val r w
    have variants : rep=w ∨ rep=w.reverse := by
      dsimp [rep,representative]
      split
      · exact Or.inr rfl
      · split
        · exact min_choice w w.reverse
        · exact Or.inl rfl
    have length:= (totals M P full Z).1
    have mass : w.sum+d=14 := (totals M P full Z).2
    have oneSide:=Z.flanks
    have place:=Z.seam.isLt
    change (Z.seam.val=0 ∧ r=0) ∨ (Z.seam.val=0 ∧ r=1) ∨ (Z.seam.val=1 ∧ r=0) at oneSide
    have bound : d≤1 := by dsimp [d,r] at oneSide ⊢;omega
    have short : rep.length=P.size-1 := by rcases variants with v|v <;> simpa only [v,List.length_reverse] using length
    have sum : rep.sum=14-d := by rcases variants with v|v <;> simp only [v,List.sum_reverse] <;> omega
    have fits (u : ℕ) (member : u∈rep) : u≤2 := by
      rcases variants with v|v <;> rw [v] at member
      · exact small u member
      · exact small u (List.mem_reverse.mp member)
    have admitted : rep∈words (P.size-1) (14-d) := by
      rw [←short,←sum]
      exact complete rep fits
    refine Or.inr ⟨bound,admitted,?_,variants⟩
    intro zero
    have left : Z.seam.val=0 := by change d=0 at zero;dsimp only [d,r] at zero oneSide;omega
    have right : r=0 := by change d=0 at zero;dsimp only [d,r] at zero oneSide ⊢;omega
    change rep≤rep.reverse
    simp only [rep,representative,left,show ¬(0:ℕ)=1 by decide,ite_false,right,ite_true]
    by_cases order : w≤w.reverse
    · rw [min_eq_left order];exact order
    · have back:=le_of_not_ge order
      rw [min_eq_right back,List.reverse_reverse];exact back

end
end DiskCovering.N30.Lower.B17.Base16.B16.OneEarWords
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.B17Profile.Outer.SeventeenProfile Classification.OwnerWindows
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open B18.CappedArc (Row book)
open DiskCovering.N30.Lower.B17.Base16.B16.ReceiverClosure (Pin)
open Exact.Root.IntegerDifferenceClosure
open scoped Fin.NatCast
variable {k:ℕ} [NeZero k] (b:Pin)

abbrev Matrix := Array (Array Int)
abbrev matrixTop : Int := 2000000000
def bound (q:Matrix) (i j:Pin) := matrixGet matrixTop q i j

def initial (k:ℕ) (b:Pin) (w:List ℕ) : Matrix :=
  let coarse:=run (B:=16) 2000000 (DiskCovering.N30.Lower.B17.Base16.B16.ReceiverClosure.allRows (k:=k) (b-1) w)
  closeFrom 16 matrixTop (matrixOfFn fun i j:Pin=>
    let raw:=1000*matrixGet 2000000 coarse i j
    if j=i+1 then min raw (69966142-(if j < i then 1000000000 else 0)) else raw)

def Mount.first (m : Mount k) (r : Row) : ℤ := if m.back then m.index r.span else m.index 0
def Mount.last (m : Mount k) (r : Row) : ℤ := if m.back then m.index 0 else m.index r.span
def Mount.source (m : Mount k) (r : Row) : Pin := residue (m.first r)
def Mount.target (m : Mount k) (r : Row) : Pin := residue (m.last r)
def Mount.wrap (m : Mount k) (r : Row) : ℤ := m.last r/16-m.first r/16

def Mount.ceiling (m : Mount k) (r : Row) (q : Matrix) : ℚ :=
  ((bound q (m.source r) (m.target r) : Int) : ℚ)/1000000000 + (m.wrap r : ℚ)

def Mount.ticks (m : Mount k) (r : Row) : Int := ⌈r.lo*1000000000⌉ - m.wrap r * 1000000000

def Mount.applyArc (m : Mount k) (r : Row) (q : Matrix) (active : Bool) : Matrix :=
  if m.ceiling r q ≤ r.hi ∧ active = true then
    matrixOfFn fun i j : Pin =>
      if i=m.source r ∧ j=m.target r then min (bound q i j) (m.ticks r) else bound q i j
  else q

def Mount.update (m : Mount k) (w : List ℕ) (r : Row) (q : Matrix)  :=
  m.applyArc r q (m.matches b w r)

def scope (w : List ℕ) (r : Row) : List (Mount k) :=
  (List.finRange k).flatMap fun i=>[false,true].filterMap fun back=>
    let agrees:=(List.range r.word.length).all fun j=>
      let t:=(if back then i-(j:Fin k) else i+(j:Fin k)).val
      w.getD t 0 == r.word.getD j 0
    if agrees then some (locate b w r i back) else none

def negative (q : Matrix) := (List.finRange 16).any fun i=>decide (bound q i i<0)

def stage (w : List ℕ) (q : Matrix) (r : Row) : Matrix :=
  let ms:=scope (k:=k) b w r
  if negative q || ms.isEmpty then q else
    closeFrom 16 matrixTop (ms.foldl (fun a m=>m.update b w r a) q)

def close (w : List ℕ) := book.foldl (stage (k:=k) b w) (initial k b w)

@[no_expose] def consistent (w : List ℕ) := let q:=close (k:=k) b w
  (List.finRange 16).all fun i=>decide (0≤bound q i i)

noncomputable section
variable {b} {w:List ℕ} (F:Collar (k:=k) b w)

def Valid (q : Matrix) := ∀ i j : Pin, 1000000000*(F.x j-F.x i) ≤ (bound q i j : ℝ)

theorem valid_close {q : Matrix} (valid : Valid F q) : Valid F (closeFrom 16 matrixTop q) := by
  let x := fun i : Nat => 1000000000*F.x (i:Pin)
  have prior (i j : Pin) : x j.val-x i.val ≤ (matrixGet matrixTop q i j : ℝ) := by
    simp only [x,Fin.cast_val_eq_self]
    have hv : 1000000000*(F.x j-F.x i) ≤ (matrixGet matrixTop q i j : ℝ) := valid i j
    linarith only [hv]
  intro i j
  have after := closeFrom_sound matrixTop q x prior i j
  simp only [x,Fin.cast_val_eq_self] at after
  change 1000000000*(F.x j-F.x i) ≤ (matrixGet matrixTop (closeFrom 16 matrixTop q) i j : ℝ)
  linarith only [after]

theorem initial_valid
    (raw:∀i j:Pin,1000000*(F.x j-F.x i)≤(matrixGet 2000000
      (run (B:=16) 2000000 (DiskCovering.N30.Lower.B17.Base16.B16.ReceiverClosure.allRows (k:=k) (b-1) w)) i j:ℝ)) :
    Valid F (initial k b w) := by
  apply valid_close
  intro i j
  simp only [bound,matrixOfFn_get]
  have coarse:=raw i j
  split
  · rename_i near
    subst j
    push_cast
    refine le_min (by linarith only [coarse]) ?_
    have window:=(F.gaps (i.val:ℤ)).2
    rw [turn_step] at window
    have id : residue (i.val:ℤ)=i:=by apply Fin.ext;change ((i.val:ℤ)%16).toNat=i.val;omega
    rw [id] at window
    by_cases seam:i+1 < i <;> norm_num [Classification.OwnerRealizations.gap,Classification.OwnerWindows.maxTurn,seam] at window ⊢ <;> linarith only [window]
  · push_cast
    linarith only [coarse]

theorem Mount.width (m : Mount k) (r : Row) : m.angle F r.span - m.angle F 0 =
    F.x (m.target r)-F.x (m.source r)+(m.wrap r : ℝ) := by
  cases hb : m.back <;> simp only [Mount.angle,turnAt,Mount.target,Mount.source,Mount.wrap,
    Mount.first,Mount.last,hb,Bool.false_eq_true,ite_false,ite_true,Int.cast_sub] <;> ring

theorem applyArc_valid (m : Mount k) (r : Row) (active : Bool)
    (excluded : active = true → ¬ ((r.lo:ℝ) ≤ m.angle F r.span - m.angle F 0 ∧
      m.angle F r.span - m.angle F 0 ≤ (r.hi:ℝ))) {q : Matrix} (prior : Valid F q) :
    Valid F (m.applyArc r q active) := by
  unfold Mount.applyArc
  split
  · rename_i enabled
    obtain ⟨budget,hmatches⟩ := enabled
    have bill : ((bound q (m.source r) (m.target r) : Int) : ℝ)/1000000000+(m.wrap r : ℝ) ≤
        (r.hi : ℝ) := by
      have hle := (Rat.cast_le (K:=ℝ)).mpr budget
      unfold Mount.ceiling at hle
      simp only [Rat.cast_add,Rat.cast_div,Rat.cast_intCast,Rat.cast_ofNat] at hle
      exact hle
    have before := prior (m.source r) (m.target r)
    have hi : m.angle F r.span-m.angle F 0 ≤ (r.hi : ℝ) := by
      rw [m.width F r]
      linarith only [bill,before]
    have lo : m.angle F r.span-m.angle F 0 < (r.lo : ℝ) :=
      lt_of_not_ge fun l => excluded hmatches ⟨l,hi⟩
    rw [m.width F r] at lo
    have rounding : (r.lo : ℝ)*1000000000 ≤ (⌈r.lo*1000000000⌉ : ℤ) := by
      exact_mod_cast Int.le_ceil (r.lo*1000000000)
    intro i j
    simp only [bound,matrixOfFn_get]
    split
    · rename_i selected
      obtain ⟨rfl,rfl⟩ := selected
      push_cast
      apply le_min before
      simp only [Mount.ticks,Int.cast_sub,Int.cast_mul,Int.cast_ofNat]
      linarith only [lo,rounding]
    · exact prior i j
  · exact prior

theorem updated_valid (m : Mount k) (r : Row) (member : r ∈ book) {q : Matrix} (prior : Valid F q) :
    Valid F (m.update b w r q) := applyArc_valid F m r _ (excludes F r member m) prior

theorem stage_valid_checked (r : Row) (cert : r.check=true) {q : Matrix} (prior : Valid F q) :
    Valid F (stage (k:=k) b w q r) := by
  unfold stage
  dsimp only
  split
  · exact prior
  apply valid_close
  suffices all : ∀ (ms : List (Mount k)) (v : Matrix), Valid F v →
      Valid F (ms.foldl (fun a m => m.update b w r a) v) from all _ _ prior
  intro ms
  induction ms with
  | nil => exact fun _ h => h
  | cons m ms ih => exact fun v h => ih _ (applyArc_valid F m r _ (excludes_checked F r cert m) h)

theorem stage_valid (r : Row) (member : r ∈ book) {q : Matrix} (prior : Valid F q) :
    Valid F (stage (k:=k) b w q r) := stage_valid_checked F r (B18.CappedArc.checked r member) prior

theorem all_from {q : Matrix} (prior : Valid F q) : Valid F (book.foldl (stage (k:=k) b w) q) := by
  suffices run : ∀ (rs : List Row) (q : Matrix), (∀ r ∈ rs, r ∈ book) → Valid F q →
      Valid F (rs.foldl (stage (k:=k) b w) q) from run book _ (fun _ h => h) prior
  intro rs
  induction rs with
  | nil => exact fun _ _ h => h
  | cons r rs ih =>
    exact fun q members h =>
      ih _ (fun t ht => members t (List.mem_cons_of_mem _ ht))
        (stage_valid F r (members r List.mem_cons_self) h)

/-- Sixteen Hermitian local prices and their reflected placements act on the
same physical angular potential as the original one- and two-shell paths. -/
theorem consistent_source {ρ:ℝ} (M:StrictModel ρ) (P:Data M.diagram.center (originalBlock M.root))
    [NeZero P.size] (T:DiskCovering.N30.Lower.B17.Base16.B16.OriginalTrace.Trace M P) (hb:M.diagram.B=16) (hm:M.diagram.m≤30)
    (zero:ears M.diagram=0) :
    consistent (k:=P.size) ((DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.origin M P).cast hb) (DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.sourceWord M P T.full)=true := by
  obtain ⟨A,profile⟩:=physical M P T hb hm zero
  have initialA:=initial_valid A (fun i j=>by
    rw [profile,profile]
    have h:=DiskCovering.N30.Lower.B17.Base16.B16.ReceiverClosure.matrix_bounds M P T hb hm i j
    simpa only [DiskCovering.N30.Lower.B17.Base16.B16.ReceiverClosure.scaled,mul_sub,DiskCovering.N30.Lower.B17.Base16.B16.ReceiverClosure.origin] using h)
  apply List.all_eq_true.mpr
  intro i _
  apply decide_eq_true
  have price:=all_from A initialA i i
  rw [sub_self,mul_zero] at price
  exact_mod_cast price

end
end DiskCovering.N30.Lower.B17.Base16.B16.ReceiverFan
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.TenTruePatchData
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N30.Lower.B17.Base16.B16.DeepPatch

def payload : DiskCovering.N30.Lower.B17.Base16.OriginalText.ChunkedPayload := ⟨14632, #[⟨14632, r"2;0^:&:C]6[W*HTst1M%?a[vBf(gC@&:PqY/n$YC=*T@u%nbS*xCX8q$OxDej0N=?rU#ZD1qZwe4GaqjG!+sLP,Ijh(P(yr6?5WSR%WPuOwgZ!.7Sn%s._qY!9=Fdrq(Q3Ss82.72Q?Mji8qF32:!0-;/oaR&]dKuhx_uxC*)/uOzr~6au#L3!;AHv2kZ&41%IH=)yBg7jRz%6%w__y/~:Kh?584X^;X$Al_Na$gkbFZMQJr;JeA;Z32nQg0u%b8iN4^Nb:;$5Ami2o)!Si19(ij)60zPh]X#C-wZ(4I9KsVA^m2w-vy+Rp0J@vya5FNiX_wVrqn5v)tlNji9]PN(%J.Am~6o^8MJ/cSwj.G?I!qL61CRIp+p0F3~s4g,?-/%tIo6nQs/ACzN*%-tV+sDH&ZL98*bD^K.4TdPNQoaV$&]MNLe]_+R%%/S1D8+M5*BxxA9wvRs0AR*j3;B-kA5JRSn,J=Tv/2jci?x:VO~L%B)k6KNtX.g](_$b]es73&F$1aIO:M]$B.:Wl&DX302Hln28jcXtYSs-o1Ov8d(7Ur9!b;XxJ):R4&(3u3oIPQr-q7I:L&=ix,GEJPIq7Ebt~FI-gN$/1?^gth87!5!-Mh6hbQRIiOG_w#+MS+emGh6fm][HviT2Z);qx,%$M102[[Sx61J9iteoPkrCJPUBOnhRbf@FMY@3Nr~)eDaU5vou5;dhulXX?L3L9Rs5!N.A^tL/yb?6x5LIxZ3Zbk1/P917zAeHE7[CfhyusrX0lymJQ;Todh=2]]O~FPNk#hyK!v$U&Q]#)#20U!8MOpzLlOZ~g8WRB;kB%03AN)gcDfC,@Y7mOI+SK$qdO]Ib&~bp)J77X8R~(2;LV*Giin.g]6J^-f1&Q]=RaO:=R2)s?z~OAP-6FjdPzehHcoi)MkjVkq(,c2RWE/uN::dP6*7*md?mh;qYD9lRJ9Ti#A&((i:otSGjy,tDq&.&$/.gC?#MC$41E~g%0Qlo6j:6P8Nn?WnH?I/[Q4WXH-ar2ZL@OE/J*tkdz^I&0,O4p7gJ9]5Y2eni4TOw1W=CY8J4y)H]f;e!&aMMhE-dHsRymB_z_LA0kt]es51E:dXn8~L7Nf_E5YQe(4]]zdrh~TbGrDl!B?_&qjrzgR]^7nU06~FtYE?t]h+-V5N8?U+NfE)*2-&3o/7k,/3$dO~9y]UU:UrAfY(MTcJgW1w[CCn*%et(X)-.Dv$nak*?cx2#pMrva3sUDXIKD9nw9):7#vvhT*72_1SrYtbRxJof3+2Wsq4Y5cqk..4qPbl0okWLaqW&.$1So@hBs:dYlbmFHALV=;jxr7I(*lnC/-~-Lfc!gC.M0=dY+&td4pQ@x(gU_/KCbBbZw[zI,Z-ankUC:1d9-p+sM]BVe):9mgKpCfh@K+Wj~0^V])2]OI?B=:Q-g_N)BGbe-4;x9R^bu10O4DM1SB:%Lt?5NM@_XR4%N~)P/mH,HDAE/N]!;0:qkS0vOFzl$*c~rQ1(LuUl]#odd=+SMjk^=oP9:;/.X.Cbovgr*g5?guyh$C*-#4AgDiGNE]8Uf$MP1F-%qjj=1fV/[yHI@.8~fdgq=%PHVL8I=b?6#sRT)*o[n^2]Bv!fm?u-j^3(qXRsf)%-;%FyOIZv,f-y?4S_K()Iep,Eg[;;S7KlGxwS2A8IEa1UNO9b,T1tRwGGU0#zrzUT9s=OKs#Th5vBrTwY1/i-&DHNV$ciglEW)qy63Xjyn/4GS:LTcC&DJPq3UM1k(75]M:x-yzE8;!oGV#lv)j)G@1/I]&wl5:?v7]7n!2.j%LuU*4t..LR#]ac-D71Q.owr3TsvD0~$d#hD5-n/3d;m0IjfznzhM*tkMu=?9+%S-LqM&Xexdb3k!-o1p-mcI$ti@7(75c*ng%XisOoVh?R7Zsv?OycUcEBK;MI~^Bd.O[cgJt1sK%iDAn)cZP%Ud:00WIUozG+~?uN0wGO1o/JNG.HFyvoe$w4mOMu0E!v3cO2(;5=PTx&pqcHw3RHQO/YJ%)k%,FI1tLZ2~sNL#(S6yNVo7SJW*rN^qZCcleUji[1SrnKq__*n3dDwi/+eN*XUv(H$^d0opn!N.&m5j1p5gg?Bo7qK(%OTIWd^TxP^:#uQYf5JgB(/)MYX3MiL^-C!HtK^kqjd=]HIN[*3sQN6)6gJs:jK%iGBmNw(Vi5oF3S!=C_0JrX@l,VR~;3Ykfh;d+]ECRQR&CW^yt#l-?dKP0@T[72@Wo(vH,&wVEf~gg44Y+fIB)M=!Vs+Px3,A.46$*[^jjER0N*.fD/2Y-STgbCS!uv!AP%6l#ZKz3J.=1RfUk(WDqMnBwGlv_&VDN/DF9J&mF!PGo?qfGT0gn*=m(h!uErL~9Xs&^[kB$@)%/CLOSU~?b?^4HZ0lScjUcI)brn(9dE7x[j!gmhhffeh7CFhYiDlC/;LiuVyWunP[4rpMtq7heiZ32N]wpv;]+A3@up.%EBH~%lRs!D8/GWH9n.wQ$vs8#_7gC?%y#HIQggI9TFWaZJ9f(G]0D%,NN/f;.AVvQS+w,#_80$0Xs.7txqu4)g$]kt?UQ3,-fi%3od[2z31Rc%5)Wlwb@(j-lN@.%)UDe!WIJaNHVBeeqGD^tvJaQq7F?qe=K05Su[68bTdC9qDb43*Gf5#jQdL8FgnlVBhGinlL/75mB%gjM$BVRfUB5Q;,Mq7e:2fP@[Uq7)FGR)iw1[LN:Ig[&w_a[]tLY98hPFA[On0z7yXKP*@uem~3x?5^q62c(r9rUBGte+,y*aL5dR(&##pLw=CsKTzyF4gOd.c@YqzKK=wi[HzLb;kuC9lsBDlpmYwJxZuWPmEt$VgTP#l*qGqcj-N^V*MmJ2H7_UWlMLDT)^!J~A~:XAgm-afIN8SoWd/IR59XkbpBWHFuWv[KXlH:jc4Qk*L9K)aNw]p$M?a[SX~)mK,rbCp//PZd:(DpN2X/vsikNh7=z1%Var~hLH?~X,2?.@77,8!*tQ/HK5QPS2+pId+M[XdBJb?:cNb^Gol);Z#Vh8D;$Lqd$$3Yp+@K~E4%Thk_pZg_?m9C(mhD7yr47-T%2=6TE4Q^FUJ3~8m/t4rsA_:-.v4_[t*bHRbR=(d.z_R9:FW(;JqKHCT1HiF:7]*H[]v_cQV.4$9P9X2rj-3,w1@QNOKWD)AMUJsR-M,%f8akH9eZLNlfaAKO%~Cq^!]B0%WsvB@jqLzB.invMH=hI]Ar1BJ/oZ7HbT~!0vO5ppNX.p#A:cCbBQJ0b2T0XPjt1N].Ktr?HY&j0r-dWa?sqyY2tE/R()W(W=a%sBT!uZE!*!pHI+)/x4#~zkhy$mlIjrdE7Y:A4%/+VUw077yIzR@dOEmvJiH8lB:9SQLA_yHlMs.(#isA0?R.WWUo[T#udZVm&t-dnDhk:;s?O)Elcn*n_5BYTI/jpL7Lmdn-96o*%^65VSB*37b-;$*ANcoIGraHt2S_PSEIb@6kAw%OD@J_[Sl~)bDIEa1Q1(DxOS~Was!r@R[zocm89s=OKwpE&%kw$;)lG@R[-uO=jT,*57:t#i&KU]fFcqMh$6~tWu#dMW#zg5LuYEST0%cH6lEVDB2R$VE5Tc#Eb8m.ZtN&3*S]@LoF%&3_a5K)BNT,s[GId3CYHB~IzJt,t@bPC4H8*NWhkz7OR3*K,L(CmW/Eg*Eo1S[:Q3-.&SVA25!5)kr5[nRDK=r4[t7%]PzFcWbWJb)3AD[Ji*vGQV[1plkwkla85EEEbQEwp~wHd=vy3I)Q5cx]z5.+C2ywBPus]TISeyf!_=4BNfcvx2%RD$y:i8oD~l%!/^av[6.+?[6uo=:rE:;5K/x5d0[MA+(MVYF8*HEWEsdVuEV4Z@@($O662hgyB~-?eamHAWE_Fg):z;P1okmY7kpXPhJr0Yy!z$RbrWk*o/isF2chO(3c57U/4UXg/C(DX!bGVNCiw$7AbgzX&7mB94iuK@--fp19m@?f+do+=+lm=JcS*v;/jMhPT)og9kF=PFoQsdKW,QfzZB*Ki].X+P36:(5Q=9ZXcP-jviRFAQR[+!p/H16xA;Du[+01D#RhF%N;FZZWVLA*(pvoypeY-flo:aqm1:2bi*EW=2&*OdHsQp8lIDc&nb(]xP-FM#[e$vCNU2&-ohsj]1#(_Y6IPJmrQ)c:y7.^^!Xs&YO;cp^ZUGf@RbrZkV2MRXF9OLA0GbJ0V2yA)MP-6dc/j:@N5xE06)9+uXc$:?94hif@/naX.d*.HEhUn.*2^R:AqcC9E19aIuRsD:5m!)vIYJWx5Q;~nmxxpVEfx#l#LG?s(Dx_TP~xoAXyd=N@FqOsf&IwQW1_DhJmVPeR1T[V@/e,PhD3_*gE7~^8_2lDc!xgiZuOzjjT@j/(DjE$SZ@mtMGqY]f$;j]c8Gp!#~hj+]PDj]9Xc3u=COZUb%Vj@v:DQLrwK,BSZ0!etT,Cdale;x@t.O7M!Lxx@3@h=9bWKqu;J%,cF=t,pdB,eyVl21Kx+X(U^$;N0q80R,UNF*hl+.Dl7Z4A8Ol&=Esou0hbp,1kz.?qyhj0&p!&%;S.]axkoX-&F!B7P1V2%vPRq.6J^xXzYD35FL+cGY4ZuUZsNfITCGp@32OwL]Q__eRc8?#M^J:MeBLFBTlF3?DSm_x_q0UESD-R[=[Y]e%5*JB[du%15A$J]NbbO8:ry4KNEfva%9I/c$Ef;@m7.oh;!J*()]FB2Y0RJ![%Hfb[9*dlJzQ.C7]Aoej!yvfvh~VmW4f=tQ(PP2MH+KN(l#UlD:ObS7k~gOCpuLXfu/s]Uv~WKDW6h%u@ekI04!trtGy]T&I*nNN$qf2d)hmNI0yBGXTh^SQFyfjc75p_Gqh;;ZpJ;kZKd~q^9AwApPiG%&LBv~!)+lqahIYLghcUBG8v9IVa~]/SaHcXJ.I4$-#lYY79pmaV8e!2]2R+gbNAHAMeIzQc@2a#0%s8HoL)Zz1OS53e!_:e-hhwsxJbc5@rt[Dz&cYf!On4dU=azOl]g%%,DMJi6a;p,eC-rX6$NUH/F@DYkJScCL@T7LP!CYcuvELv$ApK+;6scYmghTI+E7mv/t4dW3ada?mUpx@w52Ar^2nx+p-ow@nMx!Dc^4gv[agdcjpZItVM?(!nY4O[$AePbm-Om#83RXMJL&!sp@8]vk4Z=Z-N.*T/Hp]5$#f^DZ:EHvRz&D+Uq(Tn1nEM.9?8h]^!/0gy)WG)6jME_JJ%cj]GeM_*0S#(c-Y34MYBoUdV:1pA@~[ZHjGj4JWOzP5bRO84.phVabb8$(SyUbtLDnb7p5$)dhYd6uW#QWi9u5d_#^FSL:zomqC67L6IsE*0aXBQk)&jY#k.60gA7i#V%:+)ksj5feBs$2uQn]U0U&GMn6SCAiz&t&GJ!(7;-zNlF,N2*J/AI$(qr.y$[b,:qiV6w-5SEdrI,HPXQGwl=h9L/QB@o+0CE0R6+uCS?UHMunX2Xa/#+h0jge9f+j$o[9@KW(fW_)CipivQ82GJux8wqWqLefe+Z!0RWvpUj;H:NL0DKBjw!sv?)!rtn,HmB9Hy33p]u6(/N8,V[du8QsGtA-L+6%38GH,^)IMZ7SfqhSL0x:&tUd)0:4SEy9Uxl[46CZiR%g^y7v1?zUw=U/[Wt.s8yAhH_RBEh:FqxcBuxIwKJ7@G&qfc/ID6tai#GGZermMcP]-]H6cFk?Kua3.n19_pvgPx[q9q65$%EHPqMtzwXx2Fs^%3I!4oqiu(=4YNAgh~Bubo^bG-R#k0vHKo.r-)dq,k1NW%JWb&%.*IfYE6_,O!s=HS9edoaZUbH/%a^wy&jELUMN;w3Bc~aKgb+1Y,Ox~;svWjeQYha]?=,L]T9D=C*3;?Zi+HNC+My/cA_;yS]Q.DbP*XGm8L*d#ctk[T1_^1LBo]z~od^M?UK[nHVN;^%5y4,WeIHqdVKfop[B5Jff70M6E=ps&X*4C1+R2NQL:n&I&;pp4X2G?Pw&u+%ufDa)3hN59FRPNdw!+GbiwP^PM7#pXi_c9eTtRX~CE*q1?-c.jc~#I/-6b/4SwNHxi%UQd,~^cIq)oF1jd*)C063t)xp2C_tz4/xE!2yi*5h;4g/kHxZL#+9;QCU3W0Xc,u:cL11avhAHH]I.!k~VUxCAIq8?+mSMn+pCK;.d47@lUn@9?T?5$4dA1pl0u(0IoIsM2Ul6I.Rm(Pt1J1!.-,M*=LGr8s*f)O;,Cc/HFwo/1[d2a)[DdK[Hp]CM!kd.]pB=Snj=cb7*g9Y:QSM^jkEjzD.Aq.hc=c;?fh@eYgfhl3.]Z%BBRAa]fZdS8cw!AEd:2XLr&bi]gG@.S8lchSefkjJX12X.t4t3,E?pm%P?d^pSy?T&WR2Y+~ahYk00hpc/*pw!%lTBS(*Y/.[oL5P1TvrW8Me$lGbOm6_QwyMRf@OW/aqqQ$#D@dJtiCLBAf)n9OAx=lvphiUGtXgvkA-$_7xchuD0)N%hpI5DcfH=,d)[nx]?iVIsQD$bL7#8OtTSw[Kbl1[Ea2))Q(h:(Uw0i4,N$MWO0nMC8Cv.aV2eC]YgQ4r19LUIYYR5lKd)~p*vLC1X)=esaSZ/dXH+da4akp6q,5@ny$4y,vnQ?+q9UeS&bH:Hra#+E=I2.[#$?Zt-%xt~!CZrrVF~gLHn#?p!M$Akcec]8690]--bVkM?Y%g)iARLcO.S+*[D13@1$rK(RVdPRrj4*hI#/=2yHGoX$C:)m5*&Bj55NU/%,hg)mya]f=--c]@k5_0Jhu_335HqVI.GaE;#Fsme*gKvBJVkT4yu,N[.MBB/M&ZmNGxkmWM+oTn0)Lq.-wPyD6iNjm2C!^7ER+h44hZlXz*8+8!pzM:CV=brl)G_1+RJ$?,z2-W*8x(5fq7,#mZJ%~*?88_,*mL1qj^6#i*Bz3R/hgFv#SIytAwDRh[#E/DzOlb-JL-UUSp?i6^7f5=S)L5EpZ!(,~s,4yhM&(RMKDg6,%[YMiix16/7V_5u!:E768KzB;-1;aR*q%VpR)JNC$9X6xbk.:=ia^BOxndFA](y.0eA#m]zAkK@0A:dg9#/Ky?e+egqt:X((KRfvzCsiC2*S7;DLHMPNf,i3OC(7Bv$Pvldz=Rb(hZ++k3rSn$XPwWYF^qzQZ3mX[[--,ArLVN^GE=X!TNg.[2zu,*XgrE-,bR%SPmE)^O-8G(Kcuvaa@$Hyu($zZ:TG=#.rf9~.C7N9,FwplC07l=LyLmK!20)a)uufn@.s=aQWeBK1R)^dEE]qc0/8xpNrn(xXbq%LN/7!CQWT?Vgvb+wiBTvt(ddPUrp7MfT/FsPBrq$*A*1o%??BVWL#sqqRFzfTD2]6up:#1~aS2&!VAjp_nMi3F_.$X4~~Le)//QHTYYQ?TNtaE_Wpat#VBLRAqp/ZkPeMapa,XC**U0#k)(C3I9qtCf6dBXt,YXGl=&KOh7Df(&aM-Y=Wuz#)xv$pu?;g@MdVZVe!IR$3?PVOW(4KtnR;4+)qtn*tcuTAV$CP+=GQ.IxWcJzzruOH7J5FbyjeEEE[F1T;r+aM+E88sH&~D@ukMYSy7TxpPX6L)E3Cu9y+ghHM3~(O_xvHQ^M@MYaQu)JB&JExQ)rs9-2Zc!mYYd+ZVVF&#.:&yGh!:~#pixFR0i0o0)f0PJ)K$5Lq:XJPI09YN50=kc$6buux~uO9*U([85N]B?rQQuG@eA.&-koWyQ?$3kHn5^PxS9d1,@.3~+Ma2GMLupE([vVjK)-Bq8U2%sA$(a2c[D3oxGM.Ht)kAbp@9EMnMAIAgNa#nG&RvQ-U%[(R(5P10!hWj4~5%9IgBLsOAha(LhEa9-d+#cXlkktlC,Xn[v(lkKG29$AxBuelZN_&Pk-lw/PI+f^-Gpe^Ux7.GF6FY7rJ8L7xQ;s@B!;y%H;:9StLF4mdUK@d1?.$%R^H8[~@UaG[F^5m&N~)rSB;9K,GPlahP%d&f#Lz6Xe^gBwK%*iejg2-eDSE]K#um0(i.a@*FB,NAZQE.+]d5&1i2mPPE%ym)v2=ib#nug7S1oj9h0+!r+*nz7Jh9*w0U*^7%^v[H6.SdUfLirNM#8745rT=8:@yTp6/+uISxq%uDpj-nRv^+*s/R~&TZEt]wbm[*#4[a$z@$UfBM4fR1so!A-W%h_()K2zCIV.Lv=W9-3VbpWN].Z[7!dQ3Q-^omeh5$RZV+$,@OKxF#mK~cu)KhSgD%VrRKrFDnMkW(2n;vAiT$#^3?.2;S_B!,h[rWU5)8W(3gWTi0zsE3bS~m,2oX!Sq~U%FV8D/NZH?5]gfIkA8F9#vh8#d73guYB;?6^)E0*7)W3(DuEELP.V;q]Ljc_cHK%+t,4VtEbt#Xw@ixyj5[k88@QDx*4O:Z$;Z&GI3b(PUqWs$wr]Bcjy0IsSAxJ#ce]*JB6@O2Q/(2IgC0lz@Qq%dOYE;~iosn~8#?4qH!oG*f~uNw7gHutK4+lAC+)tI)MHqRT#+s#!:+Rv&.b^S2CnA#b1EeF]W)I+-mK#kX8DQu)cK(RuKu2M!MCH!B.MaB$oXiP,h=MGWv1PT93mlTkEZ9Sx(vcZ3lfkwnZTWKu.Qv6Co?RK^Yd2GJ7]44aS,?](btgW(4P.Y-8Kc7~,y4PMtSCMALjE/vD/t]]fD]QiA[q[[dIjyd&r)tv5%62G:f_#4+jjFt=Q6p=!L]D6iXe2@WAIRNB0,P)DsHs=1PtCT9Jpo(wJQfjB0UOwhE7eG;f?sggw+o1rD402,u%nWPiPXRgL1Vzcd0[YmgGF~0#I#tZ8~vl!s=4bpMN][lJcquT8WrZfZ-3::%mTdExNJb,6JQcU;ayLowHr]834TF)P+x:55m#=H6bd*ZB,/_9:KEQpe~o:[epCS!^FvIrjgq#Cw(~[0]I#Nk:+9]TEXcPqs@+W!$_E7nvV!L7EBdQoz?w^_)G9r#@;oA(jI@!HuZv[-+c2Z5=.Q_PAXPXami8,w(7z!7luERz+f1oymBLi[WECUO1&FiZQY%.y3vf!M.^UAz4(P8!;4e2-Fe2.I=Gv5IMG#PUUBy~h87Yv,*!8h20sqH?]mcNpvB(irioRB+y0V%Oh$?4E#G(xjoj[.Du80$O*([)2VEwSRb%mnI1[=$iI9n^h3/na0/!s,nj0+;Xa:M=vI[WwLJC33.:r$hnC@U/9toaXjFzCx-z%V+)59mk?Xc+*w,w_sl2zDm1plls50qcbah@G_,#[K-Yfw9$E94usXDF*E-cIP3^up8DS(-kOsylga47LFV:am6f$NJMOe2FPa^CgH?t91eJKbOyPDYpGGgk]t==t.gtA$Y=qEf0r9^0j%1FI%sU#hf01NTnEq]+N+F-0Qc$Rg2*_F(wG]Jav6~1;[qpzY!3~wu--/h[[k3r&:ju6am]qIf5@)@UYPmON7O!bbL=9uOm:9lcc%w((1+3=Cui7nmB4unl5q3v&F5GkfgCTx3.:^WR/foy.Zxu*1f$%6j6y/sf1?&dvK8:ls!9,$7r2Yyj/16y5v,p@E(K~7!.]IGC8GXf.qrsi3j=Hj==^Gge09$8K5rdP-ng#T&NO/[M?~F3]n5~w9dlrGu7^+mb@4.QRvm]l)qO[8/zAp5MKT[tLDR?[4sdSvM=F0,i!r/x9RX_?w1+zCcy!UcARS#8zH$b*L~!i!!/fBD0mT%CE!/E52NJm)u0g,N95kG3f[+*[a8;n&3LP#W-SWbRXlmur3Dz5.(bMCHb%1vN2WkHusBzWp9J*k38iut.5Hw6nD/Qq8-s!eCaRgA&h&s6q+K$Q?[00R65k!x*b6Sm8+.!~wcRfdZGe/;$CwXLdh_d_R22bqm1s4eTY9vF^4[vR3ruc8CP%tO;wJxP*;L!cF4d8*#ip4(4%A7rx@,eF6$Pj+Nq(UDOrZ^XwXi-&y%~^G1Jujn(S_(JvriXydfk(xe8!rt4x8y2=Vr7*Pya)P~xavRxO9d@jBD&J)/1Y]Uz.)LEHzoip3B35XSYXA]zyJ-Tzya?dEzD;#w%@F$l]--odWlx%2K(,;d%_DGZz1pi#OJ?Rmj[GoKnDG:1dvOB%x7;p%pd]2u^ke05da&;ITPW2Z[haN*aOG@1PT93R-i,0Y^*4rvcZ3Zfk*?F+cNC_ZRqN)$]m]x.s=z3,3d$lt[xI!6xuiDDhC@AqO-nn.Z6*F&*OE9xtf-7YW6Nx(6_1m2w$Qry6:ydb-r~*A-_)@fF2FbC;8.ZV,keQlLp)yB5w(e3bzUYnJiSGyUOqiLjo&^ZZvgyF)2YLXjFi]8o08;djuivMjQtNM.Ik+u]sp08_VJ1hZ?~dY6q)TaArrQK73aNpXi!c$f_=VQ@^G9VcL:tS_2wD)5X+SGaq#Ts+yjFMq_/,?i+npSXwHT0E7gV2ulL:XW_6ceF-H.J][/c(l.v=:~r6dhV:ng-qI3QhuC$Fhl!~jZb#aZ/KYL-=a:Odd1?aAgSsq?::%#C4$+c1k^VcXKSKcdeU7OV-i$u~3@JxWl8cVAK.[V#4)8jR!&tBl64/x3jhrGj&tq#&H-ky#!VUSL-fn*_U?-T(xZ-iz7~vQrN.KX+gOTA6P+0Ca4iMNl(8Go4[8fddhmaW9evF%(/OF]fTr@Sd.g?^XlyX8~$xs94pfs+4-nN+DKyzs*J;h8aIUL#Cbd*Tq8UwJfcT!l+=kesrr&hRkKp1rutIy2Mn#WN2KF:FR@4Bb1V:X-TfgX?XG96:oZUPDa;MtPf5Xi+04gp#-WD9[R9M.SDa:([T-b?8(baEa6sstJ;uwpJ2.6s.MB=Jc1vDBG]He2h/3Pd6y+dgO%*Vs_7,ax.T1Nm=o)gS;0+MrRp.Et*KEikNd56gdGzQ6=^8P:%=Q,x;]00VqI06pP8wz&_abPegHZcvd:QPA[S00Vp*06pP80k=F&6(V!sfU]v:WFP~5#0gYVdIm6]QHVeT/3s?3=el#LBZV*&0N&XzC,cXUd7Kaai03YWeikp5s7eCC.R4hd-sk-2Z:VMi0$wBo0k@lu=BwQQViFbu5mq2C5mrVbsH7dD[fJcH%X=yx01EIQ0*&8ES%qGOMPt@zoLcc^0Ivc6W~(BYw2F/Ez9Fg9=Sgwyh.pGZRL.LC)jAhF(,n.D=PS98g!ljrL*M_S&wvKr1&maQ4fZ0/kw_n$#6u@~01fCU7m,F[2J=+cyi:$Lbi5Cg9zX+oKlrXDwm]cF49z2)hgQVZ#vur+Im=D^8KC.Dh(%lW[v3r!Ys4b0TV3!05Ero#XLUD4q/F$KvqphHeKjC$SJGa6]#%:&NB~!Ws1R/Yn#=Y]Nh:0@2=BWD$$$#*,nDwJnX5Rc02^?e0q+U$vgn7vb5%%90U:jhlzu$[fB=eJ01tRi0Bz(xg-.:UW,S0&bqE082-NB)H/!dD1s8+:&gKYSP!Rwd;mklS01fTZ-)slSE31J2goVLH9jHTSNL(p48db#zgoXGG45)m7#3U]E[+xvTwc,*Mg^7Gjhzr.+2TNt5ct?l-09(S*MNS_c7HOIvj0y!M+ruw+AFYANcn^l(euf^gK4)W+GlAxOIU0mydy(nf84(a.poV8mWQviO0r;p~(c_QH)wdmG0loP#U=)HmG[.Yb=XWAdzML~aBP6s8&e6$R5&h~O]~]jE0l!*79[K(4+sJ$X;:X/QwMW1N[kHOCaiKl~07?q)kaLiH5AdO~tY8Ir2mR%LAz(s$kk:HmxvEBcfED0B*HEx^6F~t#0*P6($c&057wNh$L%/_nq]7WJTTuZ(1%K9b4@)nJGTM7=xatP-%djj/uOeUWJ+10X=~U0if3+*$M#_3#7PV=n:1v:?rDswXg&7HC+]^2^R(DjuHs+.$n]axKI,Q2kRYSvba+Tv(RJnM;C4Lv3k+:-T@T2)dBXqsC!wq-qBV2h9tRLu2-U*H$xEd=X#jy;$b[B-iGn=#7h+[Hd@+CXhrSwgNUPbh3&11)Q$HIt&6aJAXiUBML$wV73+#hck6p46D7HOIu90~-^O2O,Jq2dA@SAhNg2:]]%IPpvm=q[ZS*bhYDk0sFUl&JA^0QT:X?12T&kOI612M=b#,kEUdXitCuWVC%8fHq[=@f]N-Xda.q9m$dG#DU$9q2vu600F&m03Pt40NcoX1n)WUxk*RBz.(i4R0kX.u#I2)7Lq(^E5Lv4-bubsvmg)UD2Ffb)=5Q8ya)8)=((Zq*dP3&wkn3:6?$2N8#aAgmW)o@crM4kb$fxFd-lu(:[ac!T_H$L0pv0q(D=x$0c/V#1Vi4$O#*:R&3Z*G0se$q0)zmsdQiIFex.Gz7i;8YwwIf;)#KEp3h*EF/uF~30N/Wb/Z(^/Z?SxKv@joTFI/R:I/Ct_Nvt=dp8x?Ad-lKs=BrJ$00i$jNKKE#Q(?/4p+N/LCPRXQE5Lu/A+VDGHWCB+btSVFqi-0g0/x(FEDjGa00._gw/U2R3lR]CD$y]8g+bgx5m)3@zyMX?u;VX~2&)haq?hK$5&N[_jIjV)NfQAQ5RkNyK%i2QU!g/h?]m$G-$2x@o~Tf7=*2nswRwaM(AK@KfOh*eEv&Y:airg%AwWZ6g4Y0C7nWJSadnlJbmE8^)F)6Gq*Zk@wtgh9)$s@ZRgOed2usA(-,z^pOr/H%N-0a1Uam=uk&8@%#K2T/UI6z*!iE)KTEUymk%k3[WaD&t(GLcwU.Mj[s9xl#poK^93P8U~yNv]@:SL99^7&Uix;&-&-sS=8ToND9hxiCcLieG(=J@%&l#4uxk;]*DKe;K?j,:h&DVClnBZC%HP@eyn709xwQsx39L0,zmi#?nZ;F/iGimZfgQ!Fi&v:2VLaKgb]zyfUy14^[:Pm8/.jV/_o1RilWG@+YOSiDB)fF*ftk%p!uhL-OvA[D2Ys6-WYFwiIziNAGG%Q~$]n+&b%0[!V2$gGmJtYn6N&FyOvss~#I2C^ap@e*lFek]LQqgPoWV&%El#=Sr0+Z*@&/nMU$0,++GkxIKMs;w!$a,0fZ5~vcb]m[cB+#Zl,Pzip4KWtQ!qQx~.!T:1JPY#HR2Utr27$0E#IM9U!Iyr%yVd^[d@+Lg!1i)crN.@d%+(?a:CAeNCdXTwF^JsFg!jOnSHQ.99*9;fv-pzeyF^143F0d[c2xDH5K~];:Ktmexe~h;v)dCpTyG&HVK([RaRJ9nXA7H^.rJhUU6P6arSs1)/%xPS#(6E]XPrzi,%7h7!oQ*6MDi9Z7z@7Adu8MA[Aps1@+7/:#RS?irw.S~]!b.[%#/7WKpi-3AeMH+pq;X)Wy+LPXMU!FCR,#@5+xbP5vVzDcuv*?6E?eW1O6V&/Ekb*EwhAWyP#)V@)u:k5xEl#@4]&jU?u2,nlWHZYsXnYa8m#JI#3=Lory7W/-wh?%DG@N#F8p!g,[T1)RARcTq53rmkHfAZLC6vC5]M)[j:IKVg?CDrn5wnlL:K]/Au$+PlYuZ2X%b.R8HN[L?l/aqN4GSHF^WqDj6,4wA&qbt23Q_kfedT6q%a]xcnD)&;BPKQb,+U!*M^+vBC[S*#/2,zvjCS6A&qtb7tA[K0vOjG)MbO8a1h45Z%9[0Ft8zwYjcFO0JVV($/Zk*XNeRDLjvIuqQc6kaI#u1nvYOvLmJ#cxnM!yQo$jO%.Dj)wYr4H%L1-z8xM[yO7E&eeXDk@u0q]ww~-PdDXwgJE!j(shVaz^KMu[^TbD?fS;zU2DDiF?@&S4~LS:W,]a]cj4@CoLSw&[71XWheJf+IW3tzaZFg8OgHUR~Vr8O4*0]XFWhvW?wZH;]^0+NRuYtbe:jXNRmaA34B.uidiI3vY4YBkcJVuCCpB%_K:ZZdN;yowa7Jm&C+jdF!JRUJY:hBd0-4[4[u1Tn4Z%Gbs/z(X40mjsk0T0$7s$i,@@a]z[lt+NkMgx~_*jeM_v2p.9/LmK//76:zdAq-EC]V.^J&:=X+;_PMv-E0AbHSdo^@l!V:B_.Zk.542f7#EyZApuze6%n))amgRS(GbSE!$6/;;p]enX9cR(VRgN6UMWSp.%rgn4qU,?(]Fqhph:Y*iu?ASI.[]OEKwfcT@xC8.jej2)m)[s9Du4uT7WC$3aT2QtFn;RYI3PYq?M%Arpp4VMO^OuhY=hpQkh1:m0VPpKUz?=X#%DN@(a3,CV;LYIDx_@CgV&G-NcjMN_-tM0~:I-0_m(yCn7c]G%!*$g7Y#WL.&nR,qWMkzf9?L5co1w1Tn4rD8Yl;kRgqBzy*jWZ~+W!US29-ezXW.#/Q(5sTRNxhBeoM7$B~I1Tn7XKz]@f(%Dq6C:X372Q@Y:m_v(Xpe9dvQ9]TVz5y~D)*a!Xl$k-prO_ly-IaUcGcGd;%n1I3ve9;_xFM0H3~P(T3I#3?3~W[jN;(hp)!Wue%85q(:=0=2yb9r_Ys-)?.r1y!s9RBa@*H,w6zzZ_S3Pvqh0qn$TKTDZ1ok]qA78NOQ;)A8%4]#F%%[%ilgjz2#Gg=Egc/x$R4IHTHEmTuWLS^@VO3@-:VgstR0wF52;#IZ79nwA9ODR,[/@EKhWt1]3VNXY.iuYFN5vRo:QqExq-zA2ON5kPq.V.eA@Lo21Q?%r13SIB=PQ0#UDhv9d9Vm$K@3,[C0cmrs0d;R!gah401$:XwFOMY-KHd-w*h@+-^pa%;Tj34W&#.OwR^!G!50v~![nBH83]B9vbkGfy+]::6fMXQs45(XhGp1,7Z]a*1Tn5tn6d[eupy0cc7+,tFA)rDYcvW4az)dW*5F$ywi_z[CEpZl/~sztXO+vB4JP][y;M0),WJ+igvRv+]qnxL([?z_j#@a*X$8&_F[$Zs&POOZ*I*-s[BJ4KmKK?*t3XIatX]%vg]ng=yi,uf;uPOct)[+P$h3.fd.]_lF!zV7PlV7NBWxB:w2Fi)-*TApORf+gMZ]+&R7K[eJVeAw1oUBLUxmt4AVoy,;64L+Yv?AApvZy=V@Wnh0$rPk#4)ZdRx6M@+z4Y]weIK#6+jTiHMs(J0F]7,F^D!@O$m~OhBeQnp#d3C5XQLdBfJuDfRd&E#tW!/W(1WjZs5]~)_SGo0=d&_q)Gro7E1PttBR~GZuFXlI+.upEnCVX*9Q-=LmJ,j0)b2f7h5?)yV_=lw@7a8sTyo4g1qacXs!~g3/Ox,m&Wqd=Fg_a0xgC]iw5k4Y@$!Im0;_Y1!aZIh2#-qz9Jn!(1)%MEMBI.66z~ZSgvTb2q1f,vZVp#aN/Jnq1J_X)CN/;EpDXZz/4ZOC5!/0z=:_)%Zii]V.r=!=I)R+.GTfM&PkXGk+mOb6!Eo^r4fNf!p10cw&OW2d&sF-gU%E97_qR~6/BdM2xD5Zkmdwz07Dww!%_T^0ElB.UD)i83xEh;#.p*U&J0KphBd4~:aeW.0Ss$mC:SAusEA[,zu[rO7I+ZGHQWJ8fvymS#/H)?gbi?JLmJS~47gmtqA:TTt_LMa1TZfq$Up./-3hY1Ped#tF%b,F0kjGQUnov(vC8bLu%g^HF2JQZ[mzfr,K~DM%+y&n.~D1aFWbQsbrSb#hql8TW#Q77MO*b%Oq+RD4mjni1!4mDqN_wK]C/wH(ynS%e1jpYQO.]a9jOGLhUja8fFEJiqoUyk3p_h;3]9wp8tfvB3JC!53OIL$Orv3,15oH9D^W&7L+d)_I5N-UEGVLuMHiI.XJyb[6DroIxh#)).mw1]HUxtjYfM6R$oLTqF^B3[+XdtVLmJ?~1*k6I0vOiFL^;-A7!by_[/j+6UBHGl)_IYQ-$-FD#.tiq!5UEz5XQLilPDmfLKxQ(GM5E@1Vb9?O~OVx?nna(bKysob[&9vUJF+,2KWglwo~t$7pQ4)jc]1QK&C./l92^1d#-$geG1.Tj=H8)Es(m_68j3.S1gdX9Ie]RUO9L*)wGsufxY!]&8~W*x&pYXs/=tO0$o=7NOc26M+KseUQey[O#LEBg#KBbGOIGkNR@3C;+S~6P89,!)ZbGX8DRxnsETtIp!N=Oqr+;+V(ke~r3f5y3y=tfUJl=m8R;J8dX$lF!5WpJ7[Z.YfS2JpMIMzw?bzX/9.~o-G!SE7,jNChIzU4j*9r-DUPb~KF^ODFafAp2A&qW[;-C)wm/MObwgQP0aZrXedSO8^Mr0w4mO7_6&l*,Lwoo@$6KE6SWv-;XP+vfXF^AGtbi(cgvREkB11rR?J_cu(EHQrp2[yVd3vLo6ff+lA6dI7~n22Lsg[iL/Z9z+7j+XCSzU6kME-ymZg4qi+H9-eJ%GTppi5B_+F5bAB%R+xlQ(yf,-WdlbI]4]p)2_eKF4RuLqK66q3My[.th%6T@5X]w6b&R:luS86VM!$:s0*zUssg9dI-Bd/F]^]f5;xS&yi6etEdebBNJoZVJ7Ll;z.[A~L7_1!v3#BM7%49o9+JT&!FHFi7:O.wCsIK]w(uUD@@YxBZNUaLt:O.bL$(Aljd!rXR40HT3~QgoqUtFjLmKX4jmUU@Diq7~A#pGawo=y*#0K6l2xeKAP@Tv&-6?spw*ZT-%F5+p)T2t8m:0]txuXOdi2#N*t(Xvy#tsDdCvqUvRwG~^89RrCE0LlB2+7-#p+5)+1Vb9!4FZ8pe50/yvU1dGx5@T^)y,5/LR)!k@b3N%@&U_K:K.Bc-/FR.A~%69ZH3j-6^q@+adK7o%9pQO1-Qe+3R+OmvJoScs+TDiyI#.=5qQi6r9]JpGgR1935cT+E-PXzVYL9)1uIwOq,Y9-g.v]ktTmw=G1y7Q:@OGq5[gU/v2CFvFe3#rNG]THqB$c%CgS=q2rlw)&@biL:!+AJYthV+FscF!V@L[/[GzD2LmJsYhio~ZLKxQEWmpsoz/k#Fgbb*wrUWsrZ,9n[Llhy6*6WXaVUhwE#.j342n/8lj6Jv@40wpZgfXq*B3Y@3OJ!ogC6cEL2xeSH-L3%tU@%.#35pm,t1T8w(LEx)6vI#S:1wm6A]f;1XcP)+U*o8kj=GhDzqNCPG-QK7Ra+%#VKw^$7Y.tO$_yYVD!X#mDK_BBZ&lq;74lkft#,xf+E-~I2TCZBsG!pPi)x3ctD:oLA%6n7O5-oxl@;HHDO9mm3M@=a4!eO-tV%4XiL^c=3]I6s8POvIaIOSs#NjU&Q4ZG@qJjcF0-vGkV8$X~bYi6l0L4p0iZIE]ybO$=/wd_0k7_r4V@#a11P06yLmJ-P3p6[G0vOj,?j*S[fDp#JBa^v!iUJtdykKO56c[Z3HNrv,Sjm8fFiBr=QG&[Dqj3ytHNC)ln9Bf$F^PCvwMQTXT2TzkwN4gkfQB]B?ALz?@5;Al,[)Vd6CDV~ZTtg^xQGD?!Xb=sHi1B.M!W)!&MRv!TiFuVTGi;^V64Kmaufo$v:Wi%C]1iGO6_]y[KagmZ6y^s)!kh6:2*c5*H?b!#kwIe0a@5wvEduk3b[s[kfh;)r19;zVKWF+[G][42rQ_L-Z#LFG;gJ!6MbLhVVLR!6rkvipzedtTR^lm(O(2uh6]]ok^Ob,Uq$+3@+w/B#L7p+Q$=yGkY_Y:XpK#k*r-rJ*T0OT,Ae/*F^AGtbVBR^2xC~+Am^4CAVV72,Bjg!SO]ZX.3PI!VZcKg*GLN_)sI3L8vIdRx(nPxhBdrlg[gL:0Ss%pnRRap$?f4gE$^hfgHQx8V5^?:uqv^27qTn,avEDKxM*sF86XjjvfW]z1Yb*qHLxMl0,K12UO,v_s21)/T@I-BsS0nC[rk]2*DdU@wgR?6xAQIVMa&c.Lj3[CeZ:R~mYrKIX;Uey/N4L92?eoRql52u2zt3O;O1iIAl498k6d9z=In.imMTA~)dC^j(kBrpNreknRzF#Bh=*jI4Upj)WHe!H6p;n1P(lTeAtO*5u%L=rmYKY-nO7Kbkzq9%hL?DxNktS.QJH[kf*yh)J1F*UK;XJQLJW]q9t1J1ZFr1:8(.,gYjA@u;_Y&jF^H;~UPM*^A&qV=h7dboAq-EYD21wwAR&!;d@!&=:H!REU4ATZi]uDn8t,uI!lY.J#.,ZE;G4_%j6J/.A5h1D1TZg_NN$JXWF(z;AXK$vJBVXkx1:FwQ,Ki1MjJq&R?nb/d1wWz=?A87+DojcE;%:GQol:n,L4q6xKuee3wa/K?#JYJk6UqhcNK3I);r+cjS0Wr4/8WqD7eAu!%94.Dyp&C=V5#pfr=@_6zNmAi?&B%z@*#nzM.-%zRI#Fy#?@&LZjSLAkBw3Tm:#O(e?cvM#jQB!H?dCCoy$YlDaTsq+(b!Wo6t:E:eXs3cX!M]:b!kkOBX-1~t4gaFA!g1=1]x8so7)L]MNu04m^U#v+murT~UDt&tPJ2)KkXHN]1kaNPigF^P0qX+#DDA&qZ%g!CMc0Ss%D/pg~IeF$S,gOwdvX5tvvu3,[^7dQklb.f2uHCRxRopdcgA^9Y53~Qc5AaL:lh+^z?pin8uKvQ9vmabbV@VrbE1qn=rVprjOdezq!R,Rd*whSBURl;L+[&spB8TeIhteCozI[PW?6=4@lxC-IG98;)zR#]aQWiHjv4?g:Zz=.Et(LvEqC3xz!OO+A9#,&/LgMPxP%L6NJn?cI46fi/:$a2AA7=+!v5PZYFJOXtU0K.piz)tETyo[)MaYhp:7)d/6ij=ITMI027n!)Mf[RI:v1Q26i,hlRpJitR5*QJd@BBBBq#/8VxDHC[QMIyTbBE(Azq+7@Mpu6F0re82WcaT^7s8(.h2b5V.1re711#BZ.Kr_&dq/SSk1]KQ1s9tF5I0$20S=8adfu+K?hlWxw9f1tXTmC5Vjr.5?[rh%4I1JodhBdds1p/K2.q8;vtj=JsjqhstN+/r,.gr=*?Q*)xEVQ#;&H2mHU2p]ryjMnA=M-v:m8nrTx[0-Ov#qeW5/h?x@,.n;q]:+;sK~17I)v)s3=OZ=DRPo3l?qtgi2#q%1WF]56kPz,-pLVT(MUlnAW@mYQ0@vmHlg7RF(8Jt?$&tA/p!I^UuHM0x.^%Hc%2B9i_aR:yUNIwLX?x907&z_djv.a*a$JNYlv$C1a2XX8r?]!=IT,~hBc:n5P*ijgfXqg.nsxp(1ta_ilE?#a1h41w@)/Se_INHt-i4%sG5W?YsLzBA$==i$/&WA!Uz_$Mo!$Ijf]F/0vVS0m=z;TfDp#DzJhoWOAAGk15t3X4Gc+LdBo-bI_r;PFEk1TYUS:fz3?HkM#JMyKEASs;Ta^9EY!UEn(ymTwMT/0xQbHyP[/%Qg~3-^2Kuk,R,-]Yi_YpHP%U^(6*tsizgFc~M#X&8l-//!j/qrsSryKSyxCU[O?LRcs3?RFy0nToQ,H@sp#l;iqJ_h0=bQIjWdpPqLyH-UEPzX(?Xv,1B@kLxQHBcthEv42C3H=PD%Ip,UXMr=:QsAxpo1Fx[Up5T.N@GhyU1dJ761?&HR_Uen3=2FR6[qZJ+EL=+5^DK$6Im6,w?Qv0vOgcNJ3%Uh!DoN[XiPYl7NOa;eq-G1KJ5Ip$u!lF;phYFd:a@,jGGxTfjpax44cZ6yZWKHvCZmls$k(!6O?DJ3ydQ&^P?%U[3:sVQs#JUj0RbuZ~s[0bT;0HvDl&]!*]P2mxLLp?gZkHdkIYRK,%2MQzk[gCHNoUjPKYd-lu(009fjnxX,.nyOtXefdB;BEA3#p=i;u!%91F72rQ~ArcXQg!m8Ru*Qqzfzr1~#Q*~HG5Y-fvM@M.uYOPm+Pnxch721U8rq/zU@Jmt7_n@sL_EGu5XQIQQ,UQrLKxQ;%8tbR-6obbH;SYU3twdxs#o9u1Xt,-F^E/7lt5m=8~R),Wq/W10D*XhLmJjV!9)-j+@i.0=2DUjM$[rJCvND(OZK265XP@oK%i66USUJ~rKOg.1,.cI5ku/:jn&-/Ug:mIWxy6&ZHor@adg!Y)0R+Lh_QolEfTm23gk,mhx~fHA^M0okm81#R8:D-R54ps.u#TIGgX~NCvw+:l=yn#q*1^7wvkSh%9^,r/%*r@MPf,SA.Qye/E7tn!X6E1hk9%=fD!LM957JvV5)[$RAfc!/+RwdDMlSBl%ZT078MbT4?a@WTzhijgBt!hwj;aTy0.MhV@SX*OJO?R5XQHZVw4rA(1tb4,2m;fD;%98/rtKuoq&cluBaA_g+c=^je6L)#vkAz%B6DyIHksx3/1-zAAtjbuvaTG+DD!+Om5?d418T+LKxQbg)[JAK!yd==D8Zi8eA/w5Kba8-Sk2ROF*DgqJieaFE2v1f7-RuUnxv0WoK1-,CiYe?QG67C9R%DU1=q]+w0eKRsgnN:OR_bV6W1+2R6j5)iK0Wjw?62Vv=K9sfO7bnp,)ox:T-VQtf&*r7e^IKv5,SN0l8Gq#;2GB4I6RuN3un8zd=1cN(x!41lU3kHRSFF~k!AFUl+)jX;@1He%~BM7$Excu56,hJakAwF,^XK#YnY(dxi[J9hy8NVgySk4Vi3h/w)s(~WS*7f?-ZzP1+^EVNQAkctMdqRC*Y%VjsM1b:[nLs9?(inT~YrnB)7.pYfqWL]_%^COSazA~5Q%FinHxV%E*px;49NrPvd7h7JD@WIS[rGIUg8jq&(RIBo;0WGmBg/ldlfGj~yVluOar?eU^lN&g#x:TXIQiXUW1t(QfCQ&(LN3^E0qmi+d0$D9uvJ~NW8%Qf6i5jp_jF@oGl0q/*k-)ShFTyPzp+kzqHX[vcNW2o(cu2*7u6$i)glI=2j)ddsECLDsxc~K:Mp!~cBCmjXYX&$(gd(n#u]PMoLMrDC8oXK](Fm(ZY[9bUXs_ufREsEK*/VT)ND~pl5RkNiK%i6sfwsdduKu,:4bm$ys#@ZXRIDoZ=vDuiFAA;JZ1gv#YtSh,OuMq^HL_]=,ricTftAEjRxxWu?d^rBF5y,Ma.ztv2GWaS8!%0t6jHWofo$cs2Ng9;QC(Xl!v2MzaM%E&F&2VQ3Z_gQd-zatBRdSkp%q].s7W4;9U?Qq)Qp7!QKGGjSiVe5F5I-Z5#e4IoEO/ff_csTBLaXeP75DG5Fk(Va9-)zFk&GgA$jAjL=(kYAt7=k,,5r8At7-+jWjDTXoQ8JHXx^]2uNImBTS0K!YeCir/o%-04;EY2#8BrNuW;FIYUce1Q!qc01ejYT,ACN?=:)qO.fUq)32b[7y3_FC1JJCaBmk]d]Iu/V_,g[*M455&2p8Tp/y~NczCB0t[gY?5ixSY!ivl4v.P0RQ^(a26.w5:buO;*QiXG3wLKLsdsp37W74cdNOi,6EkLXcu$e/~Fv2+&5XlHwh67kDV@7.2FcO+8M+8c&1YqRkMmk!BF^yH9x4MA#U6BF*K=,i;cn?SSHUuTDu?6F4s.M$pHk9rot1T2uO.2Ndz$E]4$i-3U%Yi35xkkHTUhoogH(r!e-3DFH&aIvh=W#Rfpw1qDi?J;NCTVamF,ie$fJx5o^A!n*HUfY)UD$0y9BF8:-&B*?IUqwCH.b:MgT;^+#/THKpj06cy+Z:)zn5BFzBPHZK@g+6*AQIkN)lUl,nEL[1MgF.=kQ)7hw35H5+M;XUNGat1,X/G!4(B%pdD#m#I6!CNe/PF#=rBbmH:PIP!v&($#oWaw80t?*?gicGst=b-DZ^VjtrbWO9B^zy^]Ej4-T/_HMfCn*vbHgF^E86T^&^XA&qK;#Zn_Y6,tG7,~c&(E6bnu8#wg9S_GO9]za2mA*FlRfno,:Vg:dl1=.YO@93NWA(:(Y.e~,kBD@G3u~_OH3~LZC3I#(E+^&cKTSanpTh::Cy8J2@.t=Otw3HJzT/8oKsFiND:gWs0slHYCLW?O2ml.6_N(Nheh@tHWUV~-W3OBEOT2Ro38.2#A[iD!nz?r7n#U4W56.?q]Q#k#EXqE&?BNQNBSuJOkDze12qymyB5#Bps*a99X1CV0ciwjIqLS!s_2^TdIGM*:]CUW*JKPloYQlKj%C9:Ksf$4%OQjcUJ5My5%0o(_aKtme,bWwd!-1FY67_nnfYNN3N5XQHF-eiWK0ERWJ.[h@wZUix]Y~XH$R0JW7t;Co8t8#/fHP6Dlz+u3KF^E!KbA=gMA&qum1X;q&=eFIOzCbMkt?kHL;u,[=s[P^prSxLAKz=LdF^FVXC:0Py54X*rZuPDdZpB.:OVX%T+@k#k/S$ElE_*m$6ic@7oA1?Bchcc#iMGHSF7UbX:gX#sRV(njRDj;M#W&Qdo#,pgtGX08x_uVTqH64@g%VbH,l4j,R6,&sY7+4&cqz!JE!v0*+NTGS,a.GbAq5;9Oa/5--DUfJaSe1RUTY9hW9HiiPE&.2!nIvSL7^kv8X0XC#0sTT+ayEUXg~,41Q?z?P6yr,z63F?SXY-WinIu08tH)V+Qw)=#/4ZQ9u2S%hBd:2p@0$Q5XQKof&3OQ3uQvm9O#Y91TZfUkhO!.=F9V9*SjPlV@,u97Y~Y=,J$]*F_p@Tcmjc-(O^Xp::#4j%SDz45Z(qBF^O@uq/j+:A&qTVfk3FDDGi(!g]JVu;_Z5M6D?KrUqy0,CXT(wbT/2R0r%Dvhe]6^ha4c]!5qM9ERbSBn!M?Y[UpO+Ksx=ghoBF~wS=ufX,?D8MgV)V;k*yQV?_g0aKc0)fgZpQ?a%4:i3T-miUh!G]300Ed#2d2kbeb~F^GOtM6EJ_3~RW[A2G/hfedTyj5~pZmxyCut!4lNs_zJWYlx~c5HGO^DX^P^u;%Yv3~LZ6dk[tH5Gk/3jqw.J8o&sz$gDs?3~N[%0M=U8!Xb=dCV=bxg#k?3@gqD82%EeXxpMys%L6U6!nvaI%YT@HRU;2t)Ra.rN~y6AzEMyKUM#4:H.i&zxrC~54l&RUW,sBI4OqTHJ?6xc@^wY(j5MhVV_)w59:5Q4KlaimxJH5y4G.v4HMim.IBI_~F^FMaj0Z]tA&q^E3PeKG0vOl%s7/BAAP~m7Lll!..:DCEYj-2Z@yKVY7_q=w)*xSEAX8!(Q(@p@Vi;vS7_g+D)*w=2uL9y2ve7?YoE~ANJ_d4/0N31s-vtP,p#easTB6au)k~PIMhkU]7q;#F=oM#=4*$JgSIk-n$_d~[RJBUmI/5pkyQl(ew,W0s:+!E(w71I6RMiE3F,;?XF)IGH6UBex*;t4:9#jZYt#nZp,:NESOvOxt3M(qeHl]+0aiX-,WAh4JW+USt-LZnhXG3Bd(6:T&G4aAY*kZ((D_y02YBBP9B)md;T15O^R8=vz$Fz,.7(J()L5+QPur1wC07Dw&=CXnypF$Yc:T:$Ts?~)+S:m9g&^yrZS.vx?F=:?[YQ*p-1]DfriVl!-!UQudtoVDwGP1E$@9?h8R0S*UZCIzpAuu7CyJ3S&=$doFW;XDL7/^neNow2;3gB$u0!vrE?iyLVP!P.wB[y69C:0._$*;_q(5@&jdlK5KjmF2rti,&6n(nJWldTH99;kR%QNA=B&a.iw)v*,bg07yVy87Vj:ku#cvN+/6MdcOLlp9n]T_.@9IhE?GRJlvV0=FlmBUfrCQ/v^?fn8Ll+bW]FQXv5T0OLh;ImfjU7nBEZ=i/lrbAuN$fp!p3unZtYO&Sr/jSGOaD3y&QN^/!fq:E6xppy**4~[nCEPHTXgBtq8hd;qQ0vOiXtT3T$kPybT]6l~p0/R_XYnH:d5gLIEV@Y&Mp$qf~LmKbF3P4PN0vOjY?iaZYX-[XSpznvkrNXIP+z/xX2j~#VxmrN-ydh.RE,ffBgq]cNQJ0IEMIs~/7g=J@w+]61JP5^v++h[oQba/.d*T9tT7?NAwZIn5!jX3EZ!dzszk1nA:w~ZUvb]3uvQk:#Y]lT#pt,r(f3+=]/dEUywc[3~qrR/m#8MqmwsCIM$@uMxo~AN^qG~=V-/LYlz6eYFiJYriBu/$QK/rMQ71s]5U/4?*1yDid;l@?S3_^hF-K]+oI58NOu$jV+&%zrJAgqg/iZIa1u88/RXs3-AifFt@?pWz2N3rhcF^Vq+6@oA:hBe5/77&2I1Tn7/h]i;;L;MlOXb:4nummx#YN&C-B9I_CYhr^a;&*OHl;ucJ(E^,CR4V[$![d]snQX9EP#WMN%EeejVI9:K$N3(oUZe_d;_HL~Mf;P0T&@s34~U^]W!&PhsK^hZV@Yg(ss-!MLmJaS0)bM5MRR_p7mi&[*:#npz=U,8,b+F*LEC%ES1MU~90B*+0*wkSI-pIqq.XAs3eBo/Dxg_lB9W@$/m%daxY:tD6L;PW-3T5sd0+:)l3[*NFcM*bdvg&9k$Cn1ef3AP=(3_nS(kx/g=6cS8q?TKTzkMnF^HD:YDJO+A&qh%C?ERv1Tn4]aHEC:(xFVVn1R6e7+w$ViIiIa-u)67P(T4iHL(n970SgB4Tu,sud+ayMoz#BpTrC7z[!b&8o&#$#0%@0+W.yRjbH[WK&fIO0lx@WUM*mt&C~/pX10-rBCqC=Qu*s/sV$hk6pivr+]%;3uUfz2l!Z4=?/]SU]uUcrTh(_@5z$uFUMTXgG1OKzQpsf%r5zScJzP.6PSu-$Z3a/.D?ICJGFULrAkw/9Wj$8H9#,*dB(lmxO0Pn+IfA5Ou#ALAlB%Rz-.RD]sYf8SBHcA0I[W.;nki!T!@@Y$FjBB5O2.nu6h1vHsX%_5Qt=fetD:uL1Tn7bMFG?hkcI[pP&*NI*$A%P0?OEgxZ1*qO4?JD:kKUxTWTwDT40DpU%;1P%:n+glF)AeETdJlTOk]NW$].aj$J[)u,L0@^5oc%x^MpxuNb5Siq]Kr!7uEvwp!im1%Zxy#j;ppDXE?Kvig?6Ymlh;0-(eAkP3UPN=Hk(25VZ8%qdd9wjl-pD!KXemWW2K1&m4sNW:*o2#^C^NVowQ!.8hJA#BBHYOz/jKvqSvf,3f9MD%+kW.~-5r3qNs]stMx$;Y=[mI@[i.:ix/nm~kAxM,mYsbUa]mV$^J7m[8]v0E]pa&=Jmtp*y&$Ib*IXswvCi;Pz#ghc*/%[,#6EM7?X4=3$u;gP#~I;X8PrVh]I]Y2xd-y(%yuXhfnsNh-7hC(@DBZ1J4vbgJU53k5Nx.lMDIv/:^u#TTj@?6^,hCvIX&C%Hm91K8ss:dv1Z[,lX]~dKmp.PEzv_:P%H$59==vj#L:11.:haGzwgHgt!9ppH7kjF(bYyE,9R2*c$!c~UB%y8o2x6~W:A-MZlz6fh$2Paw@]/vx49KL*SJ@fHGtd]Yhr^9$]X$JT+k,+1Qk0dMf:8eEqH4inBSm$CQUU1hzp7kF7IPU(/:l2RSV2]v5bA7;EJNo1JzQfGLv%cgzwyHlErftf$G-xd%Fem.x*?(P5KKKxg!wl(OAqfjPIKzso1^cDQFQJ@.XfK!tbtAyU@[^BOjAhEw+rubQS_!mO1eP$iH():JK&iqaZHv_]6:a4h#8,=3OEyYdYW3t4ziC+M1FU9@BMtbg?U6-fEvB!6Y:u~-tInwk*0IX(!?=&Bk1nwaMN4(zP?0)3R3lNLp-HwaJ(ToPSQ%8s#kiJa7F#V_DO&Z#6$@Rih*bqhUFBsJ2FO;q).XALVxo:Q76bG$bR0&^8PrJ&fRFKu0+/?4En[10L=q+A-zTv@FheOaax4OB?TGWdZNY](K;czipjv#t1khPzAJQ.B[M=#uE=U8bgeas=-=Z_Rd&Eh$k$MM!7Quz0rQ[~DfkFV8KfA-q9?u*%5hi/WuOBh!K)]B7kwR5JrJ^[)7a3b+MF4Giu%g4.*a.e=/78-pGoVlg3W^le,HR,iHo_B%L&PE~7_r!g6bhaqKil~b@Tt%UAO(02TVZ?pfA&@_xd1D[TZmu_,(%H.kWYXBR/&XiARmEw00h2J&.;R*^49tc(*^e&cn]gI0QO)7DZ;Kmf,&,(00rj42ap5Wusx[qL5+L&SHLuY0vOi=OgZ84Xb]G:u%ZGHzY0YXR9?rPykTgfKz~;^@oXtC-Ygwau:pJ1;l2QNrL7.b03mppSz6gJBE$[B#0BhA3+zw?:@_q7Lo&n*xkL,:W;6zgSb/;rDu9U$zGz=j2c#VxK-hk09g!;=jz;XLes!@=dL6NZ%]:QcKzAQ-HFh1%(c7U1v#55?$JjC,A=SY99krZyU&nQ,gIWjkW3.SO/kV^?j):$rFaxXXIRkLw%07!ia.SxA=N9!1P(9Y=nwbt:pykrTSH;Y81M_*R/NSCEk4DZpmt&C#IRS9wOb+wL=8pAmdO360nRX5eQ2ru/fHXSlBSpQ9:iF7RjQgZB2!mH94?:gkmB&I^9P*4fbHVtC$3CqOvGh3n$0?^qs&qKT$2$uRr)oaOB$SGrr)hY2UOaon(OY[0x!6n^*qR-^bDe=wChMDWkFQPo0degO0tElAe*mapVc_51FOMTmOhXwTq9P[CooEyaKT_,UVRh1%WNE)qTscL9)ri*/(Ogw(a7DsZq6NRvH]z]ao68g-6ydhR1#.PxkiQ:Ti.K,0gr(BwQ#O@?P_#n0ZsMU3ywXsad5RE#hNL2~jvC,@DwKLRQk[ve8&;,k)KRu5;RBMY7mY+xkW&_PtK$3$F@(j^e@@N3sJq~:ms~3f7aBpPVR]?CnqfN;Nf.F;qdF.9?Mc4M^4Y@?,zfnEl#0b@E0,!MR].=8Uh=NfDV1Obfx#41s8:KWj@A/-RW7*J(,tVKZRQ1,;?4j65mvAQ6bhswX4#_=*VjW+zYSq?MT/w^mmge7U26r1!.EonzvXb%tyH1u)FU@2w!K=*b.dREB3Ko4V5Q2J$Oru-jiaB4BWx133_5:xii3,5M@1e;#9l6u+XFY&-WfQ=64fauqb+)(9BdCZ*UI9k#+afXEDSIVF?h#*&jI*W3f9D!z=Wfj3=wV#8bPg;c?o+!AvP5O7x8GCI4P7)Lb=yiNj~B8BmxBgR?]L#hUY:ND*fvBkVv3H2&+gK7=*OCh(%jsP^%KeL.mJ*zbgMFS0Nco(W]Y)3I$Ub)D*@FTAgi$tct#62U1SoS+&6zmXcfD$@ZO=TUbrua[UPo[ZTrsH4Tf@UA1u)@*ZR_WU!h&S))R)1%nQNmQuw).~piG#Y?Os^82xn(.(^Rit;kHg-mAqhHJ.W+Az3kvE]O)V^uUNSB@8K5Q7D9aR+D[4Kq-SwS[DlM);(jOBLEOLq0V#t3wehRRmygAYn(U.[[S1dgzT*^K9Ty-EU2gV_OKi7u$-%V%7o=BrRLM(.-1#t$Y9LUm~3$XtG,H!Crk;P^DT5i@^kTLMrRQ0)bTobk#7-7NJ]3HFhPJ0-G+.v&(.3Eh=J]6cV/Nwy=j9)#lVipk57jQrN$5+LsPfg+^#mEGV;fNYP8#VB;;[l)q3BnyRrUmI](7+h(X5)SXfYAxFigt*hA.m!KhfeR0(g6J:$4:0i_kY?u9P5G&%mJJ8aEdV^BPDx$1u0E)G/rF0CT(2YdWz]N@)K?Gq;7,8#[hZhNnx+PU9@sGs3%=nXdNFf[y[6AF6w*Z7ys~Yd%Hp!s~xVUU1BSH^0t3gNTP&Cm9$wt3EeO0BR6$c%CbUIuu86VJ5rf7IEC:2y$k5X:XEr?uA67VY^2_rAaht^1Thvw[xFA%N=Y_B[$:)EK!Si8FNF^h:S2enu0S)myGWpCFOfE=LHEIe[o%B!jzL/_)G!gkd4ew8Dw)F)fLT^s3*ugk^3*PtXCYD$^aDybsXziQs84FOch;,mGF1KbXfxrSKWz@*IQrpmBX:B14HofsLFk(QKULZv/cFv8O;u08VtaCW33;.4X(lqf)dR6-jyS,$~DKte*^sRr-*tSuDE0E24^+9[W.ZQe:CLYKER0I~$nKp[!3saz?8P%5yO6J&j$/@w1!,][S&qj9n*3kEMn=VSb^(2FB3!h3t#@fm_pt!iXV+hU/+J6^bAcLkKz);]BfV.NBDX1d[jn_)+Pt^q#20;F$f$NN&SQ;vs/YX22cR-K!t(sjy,8;BJ[i[Mt$VC4a/]KH#iD2kB*V,OzWkOhz;!rB(#w,b/D72GPp@c1]DvQV,=g=8#$Uu9rY:Q=D.g*,:bo.0yt0Dtm%*sn~g&d5R%D)KC]2C%eJ%OaRA%^MY^^Hl~?m-)9[q=9O)?(Xo$a?Lg.Mu8H0:!0P30-[BH@o$8q/#P8gk0c23FA(nqsP?_d=;8&M.Bs#Nj~4ju;r8D5fbf70?yQBq2ajQJ4.=Mb9+:n9sQL5]=&ylk+:avYj~WQ:;zr)_aPmEl/~)jVZ4TzR4.X3xEa:yeAneNz;(L4tOAgLJ4#@a/k@hUkjjQAi9aKT^EwR;+ank1/(#]:]l?xVU9z@w?&]5.!aor?y8Alx_izsS@DotAjR3RFrb+O~sMFa4YWvxoW[~)B^pAE@cqq39Z/ZNSsMPVt:NY6No4bZ;vhu*/g6a7Foaf;h0h(%hIDmq8wBCLC%wQn)Rx:IhG5)BZFfa,w]0uffId$OZXQN*t,]1CMt2#9?6+64lv+WE:d@pM5@3/Qu_]i-;QEM%@gvi(b=wyxl?Hf)_?;5nCN,@Wy;qv?2_t5hw#,cpypUjbrOqOk]KNfy*0wy^j;%$sUGB.+G[$Vv.wDNMGy:XfQx?r:96xRh+SDcrVUI-X0p#jB8_GG$rfv^OQ7gv;~aL:.D/L]ut.7!H6yhLl0WTr9KsD]Cdg1YlH$V=29wfNi9FK($N,-_:vyFjPSQXoNoWXe_b;n_^YOZ1BA3Rg?J,F72,v2-zk;g5yD9jeo#KTU@8$5R9,1Q!3fvFGLnZkF82DE.=TDIn=B@c8-S6[1~WR#zEO*OHtTV8^Z9#Y)2zWZ*gJFf*o/g/bA=G#Cd,~T0tET-n~LruE2FdhvQ[**_:CR8_a0I,?V&UZ@44$%N.;7u$YHW1aTXY[=0,TA*[+j!aQ(I$108*TEWNn8~_iFp2sg$XZEqHryCort*QosU~OWNxkMc4A.i.!fh/oshZzSPBXQsc9SZ.:3.oHKF?oa5a$k;[[H2[]HV-,^57DcG]^;:;P%FbaM]W-T4LJ!ANM_Ss2YQ%!/-nB23fE/F0sO(c,F_[[/N-lfAE_Af4#DD;fzY%aF*c4G@yq+2R-4DpEZkyMA:Ecc(M+q/eE?5D.A+kj7!%C5;S&c&=I*vbN-889S_PRb8U!;UXue@1OF^(D-xH^3*MN@uIOus_V,Puvco4#V52fZkY/fa,H%KVyfc]rBOJx]O0no3.03UrXk.4L64/]5WFCm[&*v3QsoEeYOC%_IzpQW)34T]b&T;2v[=Bka+*hM1/#yH,.ykQPfRM/oY2OH5HmC:+;8x?c@y9Wd@=Ivv($hpRI8[l_n!OB:Nj0g9O0WYeYJd]@!z$5$sGN;H(t~o4~[aG2~FTjKQl[?C[GNL&wVeqe/6M+5g!:T;O-6LdW-sEv&p#gvu]^5yBmW9qO$],:Ts#Gc$g[&Z1(4uCx1,mGZ5g6+rGztY.sXuMD66#C5EZ*q4hNk(lx]JQ9E)2Vpda%mU*3R:N%DAe8)GKSNNQ,~Mp#]Aei(V=ldu*D+qa2Mzq#C2?mD&ng3=+eCe~P0ky46Oz%FARqCn_QGF-SQ14@cq;9XNUbDw4~j6;=dHhas+]L&8c9151Pv7lZmLh#N)_GTAH(LXjaF?J16FY+)n?6=*8Iim:m;$@vEicN0O.[cc*o3rH9z0ktdRyrx1DilvSiF.4d:!CN]$@)!H2Fjv0TE90Ca0x/gHbR.Hh!4U(t7#6mrAa~O80/x&_#5*q#1NmIoF?~aX2!-CahcSj2=A1&[,%GrDh#imze^XIu[l,mk#e4t~f*6da2wF1V.6?T85jf-r4mYMY8RL^&JH~MD1FouevJeZz04ostd,x1+GNv#9i?Ku#4H5be4#0oX925Km7C@7Vl8J=dw5.yTY(x&lL,xeP7RH3?00$"⟩]⟩
def rows := unpackScaled payload

set_option maxRecDepth 100000 in
theorem accepted : rows.length=93 ∧ rows.all checkedBudget=true := by native_decide

end DiskCovering.N30.Lower.B17.Base16.B16.TenTruePatchData
end
