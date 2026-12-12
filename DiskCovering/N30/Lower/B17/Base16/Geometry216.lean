module

public import DiskCovering.Exact.Certificate.FinsetCheck
meta import DiskCovering.Exact.Certificate.FinsetCheck
public import DiskCovering.Geometry.CentralPatch.CentralPatchLinkDegree
meta import DiskCovering.Geometry.CentralPatch.CentralPatchLinkDegree
public import DiskCovering.N30.Lower.B17.Base16.Geometry215
meta import DiskCovering.N30.Lower.B17.Base16.Geometry215
public import DiskCovering.N30.Lower.B17.Base16.OriginalText
meta import DiskCovering.N30.Lower.B17.Base16.OriginalText
public import Mathlib.Data.Finset.Powerset

@[expose] public section
section
namespace DiskCovering.N30.Lower.B17.Base16.B16.CentralFan
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralPatchIncidence DiskCovering.Geometry.CentralPatch.CentralPatchLink
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open scoped Classical
noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ)
local notation "D" => M.diagram
local notation "Q" => originalBlock M.root
variable (P : Data M.diagram.center (originalBlock M.root)) (T : DiskCovering.N30.Lower.B17.Base16.B16.OriginalTrace.Trace M P)

abbrev Fan (i : Fin P.size) := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiOrientedStarPath.Data M.diagram.center (fun f=>f.val⊆Q)
  (P.vertex i) (P.vertex (finRotate P.size i)) (P.vertex (previous P i))

/-- The actual central triangles incident to a shell vertex form a single
oriented simple fan from its following rim neighbour to its preceding one. -/
def physical (i : Fin P.size) : Fan M P i := by
  let h:=M.diagram.normalizedCover
  let v:=P.vertex i
  let V:=DiskCovering.Geometry.CentralPatch.CentralPatchLink.Neighbor M.diagram.center Q v
  let G:=restrictedLink M.diagram.center Q v
  let label : V ↪ Fin M.diagram.m:=⟨Subtype.val,Subtype.val_injective⟩
  let next:=finRotate P.size i
  let prev:=previous P i
  have mk (j : Fin P.size) (ad : VoronoiAdjacent M.diagram.center v (P.vertex j)) :
      VoronoiAdjacent M.diagram.center v (P.vertex j) ∧ P.vertex j∈Q:=⟨ad,(Finset.mem_inter.mp (P.vertex_mem j)).1⟩
  have toNext : VoronoiAdjacent M.diagram.center v (P.vertex next):=by
    exact Classification.NineShellEars.face_adjacent D (P.outsideFace i) (P.consecutive_ne h i)
      (by rw [P.outside_vertices];simp [v]) (by rw [P.outside_vertices];simp [next])
  have toPrev : VoronoiAdjacent M.diagram.center v (P.vertex prev):=by
    have path:=P.consecutive_ne h prev
    have endId : finRotate P.size prev=i:=next_previous P i
    rw [endId] at path
    exact Classification.NineShellEars.face_adjacent D (P.outsideFace prev) path.symm
      (by rw [P.outside_vertices,endId];simp [v]) (by rw [P.outside_vertices];simp)
  let a : V:=⟨_,mk next toNext⟩
  let b : V:=⟨_,mk prev toPrev⟩
  have different : a≠b:=fun eq=>(previous_ne_next P i).symm (congrArg Subtype.val eq)
  have deep : deepSites M.diagram.center⊆Q:=by rw [T.full];exact Finset.sdiff_subset
  have count : 3≤((originalBlock M.root).card):=by have:=M.block_size;omega
  have vi : v∈Q:=(Finset.mem_inter.mp (P.vertex_mem i)).1
  have ga : G.degree a=1:=by
    rw [restricted_degree_pairFaces h]
    exact pair_card_one_of_rim h (cycle_edge_mem P i)
  have gb : G.degree b=1:=by
    rw [restricted_degree_pairFaces h,pairFaces_swap]
    have eg:=cycle_edge_mem P prev
    rw [show finRotate P.size prev=i from next_previous P i] at eg
    exact pair_card_one_of_rim h eg
  have interior (u : V) (ua : u≠a) (ub : u≠b) : G.degree u=2:=by
    have lo:=original_restricted_degree_pos h M.root M.deep deep count vi u
    have hi:=restricted_degree_le_two h Q v u
    change 0<G.degree u at lo
    change G.degree u≤2 at hi
    by_contra bad
    have one : G.degree u=1:=by omega
    have single:=(restricted_degree_pairFaces h Q v u).symm.trans one
    rcases (rim_neighbor_iff P i u.val).mp (rim_of_pair_card_one h u.property.1.1 single) with l|r
    · exact ub (Subtype.ext l)
    · exact ua (Subtype.ext r)
  let path:=DiskCovering.Geometry.FiniteComplex.FinitePathOrder.of_endpoint_degrees G a b different
    (original_restricted_link_connected h M.root M.deep deep (by omega) vi) ga gb interior
  apply DiskCovering.Geometry.UnitDiskVoronoi.VoronoiOrientedStarPath.of_path h (fun f=>f.val⊆Q) v G label path
  · exact fun u=>u.property.1.1.symm
  · intro u t
    change (u.val≠t.val ∧ u.val≠v ∧ t.val≠v ∧ ∃ f : M.diagram.Face,v∈f.val ∧ u.val∈f.val ∧ t.val∈f.val ∧ f.val⊆Q) ↔ _
    constructor
    · rintro ⟨ne,_,_,f,m,n,o,q⟩
      exact ⟨fun eq=>ne (congrArg Subtype.val eq),f,q,m,n,o⟩
    · rintro ⟨ne,f,q,m,n,o⟩
      exact ⟨fun eq=>ne (Subtype.ext eq),u.property.1.1.symm,t.property.1.1.symm,f,m,n,o,q⟩
  · intro f subset vIn x xf ne
    exact ⟨⟨x,Classification.NineShellEars.face_adjacent D f ne.symm vIn xf,subset xf⟩,rfl⟩
  · intro f subset incoming
    have eq:=directed_edge_unique h f (P.outsideFace i) _ incoming (P.outside_edge i)
    exact P.outside_not_subset (originalBlock_subset M.root) i (eq ▸ subset)

theorem count (i : Fin P.size) :
    (physical M P T i).length-1+B15.PositiveCells.ShellFan.width M P T.full i+2=
      (neighbors M.diagram.center (P.vertex i)).card := by
  let inside:=physical M P T i
  let outside:=B15.PositiveCells.ShellFan.star M P T.full i
  let X:=(Finset.univ.image inside.face)
  let Y:=(Finset.univ.image outside.face)
  have eq : X∪Y=DiskCovering.N30.Lower.B16.StarFaceGeometry.star M.diagram.center (P.vertex i):=by
    ext f
    rw [DiskCovering.N30.Lower.B16.StarFaceGeometry.mem_star]
    constructor
    · intro hf
      rcases Finset.mem_union.mp hf with inner|outer
      · obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp inner
        rw [inside.face_vertices];simp
      · obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp outer
        rw [outside.face_vertices];simp
    · intro p
      by_cases central : f.val⊆Q
      · obtain ⟨j,rfl⟩:=inside.face_complete f central p
        exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩)
      · obtain ⟨j,rfl⟩:=outside.face_complete f central p
        exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩)
  have dis : Disjoint X Y:=by
    rw [Finset.disjoint_left]
    intro f left right
    obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp left
    obtain ⟨k,_,e⟩:=Finset.mem_image.mp right
    exact outside.face_allowed k (e.symm ▸ inside.face_allowed j)
  have total:=congrArg Finset.card eq
  rw [Finset.card_union_of_disjoint dis,Finset.card_image_of_injective _ inside.face.injective,
    Finset.card_image_of_injective _ outside.face.injective,Finset.card_univ,Finset.card_univ,Fintype.card_fin,Fintype.card_fin,
    DiskCovering.N30.Lower.B16.StarFaceGeometry.star_card M.diagram.normalizedCover (mem_interiorSites.mp
      (originalBlock_subset M.root (Finset.mem_inter.mp (P.vertex_mem i)).1))] at total
  have lo:=B15.PositiveCells.ShellFan.length_three M P T.full i
  change 3≤outside.length at lo
  change inside.length-1+(outside.length-3)+2=_
  omega

theorem measured_count (hm : M.diagram.m≤30) (hb : M.diagram.B=16) (zero : Classification.B17Profile.Outer.SeventeenProfile.ears D=0)
    (i : Fin P.size) : (physical M P T i).length-1+DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.steps M P T.full i+2=
      (neighbors M.diagram.center (P.vertex i)).card := by
  have B:=DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.bounded M P T.full hb hm T.ears_le_one
  rw [show DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.steps M P T.full i=B15.PositiveCells.ShellFan.width M P T.full i from
    DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.simple_offset M P T.full B zero i _ le_rfl]
  exact count M P T i

end
end DiskCovering.N30.Lower.B17.Base16.B16.CentralFan
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.DeepPrices
open Root (radius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Circle (mirror)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.MinimumStress Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile
open DiskCovering.N30.Lower.B16.Individual Individual.MinimumPlacement DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.N30.Lower.B16.StarFaceGeometry
open scoped BigOperators
noncomputable section

variable {n : ℕ} (D : RadialStrictVoronoiCover n radius)
abbrev Offer := Finset D.Face × ℕ

def single (x : Fin D.m) : Offer D := (DiskCovering.N30.Lower.B16.StarFaceGeometry.star D.center x,siteCredit (DiskCovering.N30.Lower.B16.Individual.StarPayments.degree D x))
def double (x y : Fin D.m) : Offer D := (DiskCovering.N30.Lower.B16.StarFaceGeometry.star D.center x∪DiskCovering.N30.Lower.B16.StarFaceGeometry.star D.center y,540)
def offers : Finset (Offer D) :=
  let deep:=deepSites D.center
  deep.image (single D)∪deep.biUnion (fun x=>
    (deep.filter (fun y=>x≠y ∧ DiskCovering.N30.Lower.B16.Individual.StarPayments.degree D x=5 ∧ DiskCovering.N30.Lower.B16.Individual.StarPayments.degree D y=5)).image (double D x))

def bundles : Finset (Finset (Offer D)) :=
  (offers D).powerset.filter (fun A=>A.checkAll (fun p=>A.checkAll (fun q=>decide (p=q ∨ Disjoint p.1 q.1))))

def total (A : Finset (Offer D)) : ℕ:=∑p∈A,p.2

/-- The best combination of single deep stars and paired five-stars having
disjoint original triangular supports. Each of the three mothers has at most
four deep sites, including the four-site case with two simultaneous pairs. -/
def credit : ℕ:=(bundles D).sup (total D)

variable {ρ : ℝ} (M : StrictModel ρ)

private theorem item {p : Offer ((original M).val)} (mem : p∈offers ((original M).val)) : Payment M p.1 p.2:=by
  rcases Finset.mem_union.mp mem with one|pair
  · obtain ⟨x,hx,hx_eq⟩:=Finset.mem_image.mp one
    exact hx_eq ▸ Payment.one x hx
  · obtain ⟨x,hx,subs⟩:=Finset.mem_biUnion.mp pair
    obtain ⟨y,hy,hy_eq⟩:=Finset.mem_image.mp subs
    obtain ⟨dy,ne,x5,y5⟩:=Finset.mem_filter.mp hy
    exact hy_eq ▸ Payment.pair x y hx dy ne x5 y5

private theorem add_bundle (A : Finset (Offer ((original M).val))) (pool : A⊆offers ((original M).val))
    (separate : ∀p∈A,∀q∈A,p=q ∨ Disjoint p.1 q.1) :
    Payment M (A.biUnion Prod.fst) (total ((original M).val) A) := by
  induction A using Finset.induction_on with
  | empty => simpa [total] using (Payment.empty : Payment M ∅ 0)
  | @insert p A missing ih =>
    have rest:=Finset.subset_insert p A
    have inner:=ih (rest.trans pool) (fun x hx y hy=>separate x (rest hx) y (rest hy))
    have dis : Disjoint p.1 (A.biUnion Prod.fst):=by
      apply (Finset.disjoint_biUnion_right p.1 A Prod.fst).mpr
      intro q hq
      exact (separate p (Finset.mem_insert_self _ _) q (rest hq)).resolve_left (fun e=>missing (e.symm ▸ hq))
    simpa only [Finset.biUnion_insert,total,Finset.sum_insert missing] using
      Payment.add (item M (pool (Finset.mem_insert_self _ _))) inner dis

theorem physical : PhysicalCredit M (credit M.diagram) := by
  have some : (bundles ((original M).val)).Nonempty:=by
    refine ⟨∅,Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.empty_subset _),?_⟩⟩
    simp
  obtain ⟨A,valid,value⟩:=Finset.exists_mem_eq_sup (bundles ((original M).val)) some (total ((original M).val))
  obtain ⟨inside,checks⟩:=Finset.mem_filter.mp valid
  have apart : ∀ p∈A,∀q∈A,p=q ∨ Disjoint p.1 q.1:=by
    simpa only [Finset.checkAll_eq_true,decide_eq_true_eq] using checks
  have result : PhysicalCredit M (credit ((original M).val)):=
    ⟨_,total ((original M).val) A,add_bundle M A (Finset.mem_powerset.mp inside) apart,value.le⟩
  have eq:=congrArg (fun H : RadialStrictVoronoiCover M.count radius=>credit H) M.trace_initial
  simpa only [eq] using result

/-- Original mark, cyclic reading, and best jointly paid deep-star price all
refer to the very same competitor in the ten-, eleven-, or twelve-shell case. -/
theorem words (hm : M.diagram.m=30) (hb : M.diagram.B=16)
    (P : Data M.diagram.center (originalBlock M.root)) (T : DiskCovering.N30.Lower.B17.Base16.B16.OriginalTrace.Trace M P)
    (a : Fin P.size) (mirror : Bool) {d : ℕ} (enough : d≤credit M.diagram) :
    let v:=(DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.sourceWord M P T.full).rotate a.val
    let q:Header:=(P.size,Nat.ofDigits 4 (if mirror then v else v.reverse),d)
    q∈originalHeaders → q∈DiskCovering.N30.Lower.B17.Base16.B16.SixSignature.exceptionRows ∧
      (DiskCovering.N30.Lower.B17.Base16.B16.SixWord.HasLow M.diagram → q∈DiskCovering.N30.Lower.B17.Base16.B16.SixSignature.exceptionRows.take 2) := by
  obtain ⟨F,c,paid,bound⟩:=physical M
  exact DiskCovering.N30.Lower.B17.Base16.B16.SixSignature.paid M P hm hb T (DiskCovering.N30.Lower.B17.Base16.B16.TightMothers.zero_ears M hm hb) a mirror d ⟨F,c,paid,enough.trans bound⟩

end
end DiskCovering.N30.Lower.B17.Base16.B16.DeepPrices
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Eleven.Supplement

/-- All 121 shell-star prices and all four seven-face equality prices. -/
theorem certified (i : Fin 125) : Certified i.val := by
  have partition : (i.val < 25 ∧ 0 ≤ i.val) ∨ (i.val < 50 ∧ 25 ≤ i.val) ∨ (i.val < 75 ∧ 50 ≤ i.val) ∨ (i.val < 100 ∧ 75 ≤ i.val) ∨ (i.val < 125 ∧ 100 ≤ i.val) := by omega
  rcases partition with lim|lim|lim|lim|lim
  · apply DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Eleven.Supplement.Block000.valid
    change i.val ∈ (List.range' 0 25)
    exact List.mem_range'_1.mpr ⟨by omega, by omega⟩
  · apply Block001.valid
    change i.val ∈ (List.range' 25 25)
    exact List.mem_range'_1.mpr ⟨by omega, by omega⟩
  · apply Block002.valid
    change i.val ∈ (List.range' 50 25)
    exact List.mem_range'_1.mpr ⟨by omega, by omega⟩
  · apply Block003.valid
    change i.val ∈ (List.range' 75 25)
    exact List.mem_range'_1.mpr ⟨by omega, by omega⟩
  · apply Block004.valid
    change i.val ∈ (List.range' 100 25)
    exact List.mem_range'_1.mpr ⟨by omega, by omega⟩

end DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Eleven.Supplement
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.TwelveShellCredit
open Root (radius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.MinimumStress Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile DiskCovering.N30.Lower.B16.StarFaceGeometry
open DiskCovering.N30.Lower.B16.Individual Individual.MinimumPlacement DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open scoped BigOperators Classical
noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ)

def rate (caps : ℕ) := if caps=0 then 414 else if caps=1 then 207 else 0

private theorem high {n : ℕ} (h : 8≤n) : 734≤siteCredit n := by
  rcases (show n=8 ∨ n=9 ∨ 10≤n by omega) with rfl|rfl|big
  · decide
  · decide
  · have eq : Classification.B16.Individual.StarPayments.credit n=2356:=by
      unfold Classification.B16.Individual.StarPayments.credit
      split <;> first | omega | simp [big]
    simp [siteCredit,show n≠4 by omega,eq]

private theorem at_seven {n : ℕ} (h : 7≤n) : 207≤siteCredit n := by
  by_cases e : n=7
  · rw [e];decide
  · have:=high (show 8≤n by omega);omega

private theorem real_credit (two : (deepSites (((original M).val).center)).card=2)
    (fourteen : (faces (((original M).val).center) (interiorSites (((original M).val).center))).card=14) :
    PhysicalCredit M (rate (shellTriangles ((original M).val)).card) := by
  obtain ⟨x,y,ne,pair⟩:=Finset.card_eq_two.mp two
  have dx : x∈deepSites (((original M).val).center):=by rw [pair];simp
  have dy : y∈deepSites (((original M).val).center):=by rw [pair];simp
  let X:=DiskCovering.N30.Lower.B16.StarFaceGeometry.star (((original M).val).center) x
  let Y:=DiskCovering.N30.Lower.B16.StarFaceGeometry.star (((original M).val).center) y
  let C:=shellTriangles ((original M).val)
  have cover : faces (((original M).val).center) (interiorSites (((original M).val).center))⊆C∪(X∪Y):=by
    intro f inside
    by_cases cap : f.val⊆shellSites (((original M).val).center)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,cap⟩)
    · obtain ⟨u,uf,no⟩:=Finset.not_subset.mp cap
      have deep : u∈deepSites (((original M).val).center):=Finset.mem_sdiff.mpr ⟨(Finset.mem_filter.mp inside).2 uf,no⟩
      rw [pair,Finset.mem_insert,Finset.mem_singleton] at deep
      apply Finset.mem_union_right
      rcases deep with rfl|rfl
      · exact Finset.mem_union_left _ ((mem_star _ _).mpr uf)
      · exact Finset.mem_union_right _ ((mem_star _ _).mpr uf)
  have bound:=Finset.card_le_card cover
  rw [fourteen] at bound
  have loose:=Finset.card_union_le C (X∪Y)
  have add:=Finset.card_union_add_card_inter X Y
  have left : X.card=DiskCovering.N30.Lower.B16.Individual.StarPayments.degree ((original M).val) x:=star_card (((original M).val).normalizedCover) (mem_interiorSites.mp (Finset.mem_sdiff.mp dx).1)
  have right : Y.card=DiskCovering.N30.Lower.B16.Individual.StarPayments.degree ((original M).val) y:=star_card (((original M).val).normalizedCover) (mem_interiorSites.mp (Finset.mem_sdiff.mp dy).1)
  change PhysicalCredit M (rate C.card)
  by_cases bare : C.card=0
  · change PhysicalCredit M (if C.card=0 then 414 else if C.card=1 then 207 else 0)
    rw [ite_eq_left bare]
    by_cases large : 8≤X.card
    · exact credit_one M dx (by rw [←left];have:=high large;omega)
    by_cases large' : 8≤Y.card
    · exact credit_one M dy (by rw [←right];have:=high large';omega)
    have x7 : X.card=7:=by omega
    have y7 : Y.card=7:=by omega
    have noOverlap : Disjoint X Y:=Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp (by omega))
    have p : Payment M X 207:=by
      have eq : siteCredit (DiskCovering.N30.Lower.B16.Individual.StarPayments.degree ((original M).val) x)=207:=by rw [←left,x7];decide
      exact eq ▸ Payment.one x dx
    have q : Payment M Y 207:=by
      have eq : siteCredit (DiskCovering.N30.Lower.B16.Individual.StarPayments.degree ((original M).val) y)=207:=by rw [←right,y7];decide
      exact eq ▸ Payment.one y dy
    exact ⟨_,414,Payment.add p q noOverlap,le_rfl⟩
  · by_cases one : C.card=1
    · rw [rate,ite_eq_right bare,ite_eq_left one]
      by_cases l : 7≤X.card
      · exact credit_one M dx (by rw [←left];exact at_seven l)
      · exact credit_one M dy (by rw [←right];exact at_seven (by omega))
    · rw [rate,ite_eq_right bare,ite_eq_right one]
      exact credit_zero M

/-- The true fourteen-face core fixes the two-star debit before consulting a
ring price. In the equal seven/seven configuration the complete original
stars are disjoint, so both area deficits can be used. -/
theorem physical (P : Data M.diagram.center (originalBlock M.root)) (T : DiskCovering.N30.Lower.B17.Base16.B16.OriginalTrace.Trace M P)
    (_hk : P.size=12) : PhysicalCredit M (rate (shellTriangles M.diagram).card) := by
  have deep:=T.partition
  have size:=T.marked.shape.partition
  have faces₀:=T.marked.shape.faces
  rw [←DiskCovering.N30.Lower.B16.Individual.RimFlux.count_eq M.diagram] at faces₀
  have two : (deepSites (((original M).val).center)).card=2:=by rw [M.trace_initial];omega
  have whole : (faces (((original M).val).center) (interiorSites (((original M).val).center))).card=14:=by rw [M.trace_initial,←T.full];omega
  have paid:=real_credit M two whole
  have same:=congrArg (fun H : RadialStrictVoronoiCover M.count radius=>(shellTriangles H).card) M.trace_initial
  rw [← same]
  exact paid

/-- Every shared deep face is counted twice in the two physical deep stars.
Faces missed by both stars are exactly the pure shell triangles. -/
theorem two_deep_balance {n : ℕ} (G : RadialStrictVoronoiCover n radius)
    {x y : Fin G.m} (dx : x ∈ deepSites G.center) (dy : y ∈ deepSites G.center)
    (allDeep : deepSites G.center = {x,y}) :
    DiskCovering.N30.Lower.B16.Individual.StarPayments.degree G x + DiskCovering.N30.Lower.B16.Individual.StarPayments.degree G y + (shellTriangles G).card =
      (faces G.center (interiorSites G.center)).card + (DiskCovering.N30.Lower.B16.StarFaceGeometry.star G.center x ∩ DiskCovering.N30.Lower.B16.StarFaceGeometry.star G.center y).card := by
  let H := faces G.center (interiorSites G.center)
  let X := DiskCovering.N30.Lower.B16.StarFaceGeometry.star G.center x
  let Y := DiskCovering.N30.Lower.B16.StarFaceGeometry.star G.center y
  have sub : X ∪ Y ⊆ H := by
    intro f hf
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, (core_iff G f).mp ?_⟩
    rcases Finset.mem_union.mp hf with h | h
    · exact at_deep G dx ((mem_star _ _).mp h)
    · exact at_deep G dy ((mem_star _ _).mp h)
  have rest : shellTriangles G = H \ (X ∪ Y) := by
    ext f
    simp only [shellTriangles, H, faces, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_sdiff, Finset.mem_union, X, Y, mem_star]
    constructor
    · intro h
      exact ⟨h.trans (fun i hi => (Finset.mem_filter.mp hi).1), fun m => m.elim
        (fun hx => (Finset.mem_sdiff.mp dx).2 (h hx)) (fun hy => (Finset.mem_sdiff.mp dy).2 (h hy))⟩
    · rintro ⟨inside, outside⟩ u hu
      by_contra ns
      have deep : u ∈ deepSites G.center := Finset.mem_sdiff.mpr ⟨inside hu, ns⟩
      rw [allDeep, Finset.mem_insert, Finset.mem_singleton] at deep
      exact outside (deep.elim (fun e => Or.inl (e ▸ hu)) (fun e => Or.inr (e ▸ hu)))
  have combined := Finset.card_union_add_card_inter X Y
  have lower := Finset.card_le_card sub
  have left : X.card = DiskCovering.N30.Lower.B16.Individual.StarPayments.degree G x :=
    star_card G.normalizedCover (mem_interiorSites.mp (Finset.mem_sdiff.mp dx).1)
  have right : Y.card = DiskCovering.N30.Lower.B16.Individual.StarPayments.degree G y :=
    star_card G.normalizedCover (mem_interiorSites.mp (Finset.mem_sdiff.mp dy).1)
  change _ + _ + (shellTriangles G).card = H.card + (X ∩ Y).card
  rw [rest, Finset.card_sdiff_of_subset sub]
  omega

def connectedRate (caps : ℕ) := if caps ≤ 1 then 734 else if caps ≤ 3 then 207 else 0

def pairRate {n : ℕ} (G : RadialStrictVoronoiCover n radius) : ℕ := by
  classical
  exact if ∃ x ∈ deepSites G.center, ∃ y ∈ deepSites G.center, VoronoiAdjacent G.center x y then
    connectedRate (shellTriangles G).card else rate (shellTriangles G).card

/-- An actual edge between the two deep sites forces two shared faces.
For zero or one shell cap one deep site has degree at least eight. For
two or three caps one has degree at least seven. -/
private theorem pair_credit (two : (deepSites (((original M).val).center)).card = 2)
    (fourteen : (faces (((original M).val).center) (interiorSites (((original M).val).center))).card = 14) :
    PhysicalCredit M (pairRate ((original M).val)) := by
  unfold pairRate
  split
  · rename_i connected
    obtain ⟨x, dx, y, dy, edge⟩ := connected
    have xy : x ≠ y := edge.1
    have deep : deepSites (((original M).val).center) = {x,y} := by
      symm
      apply Finset.eq_of_subset_of_card_le
      · simpa only [Finset.insert_subset_iff, Finset.singleton_subset_iff] using And.intro dx dy
      · rw [Finset.card_pair xy, two]
    have shared : (DiskCovering.N30.Lower.B16.StarFaceGeometry.star (((original M).val).center) x ∩ DiskCovering.N30.Lower.B16.StarFaceGeometry.star (((original M).val).center) y).card = 2 := by
      have eq : DiskCovering.N30.Lower.B16.StarFaceGeometry.star (((original M).val).center) x ∩ DiskCovering.N30.Lower.B16.StarFaceGeometry.star (((original M).val).center) y =
          Finset.univ.filter (fun f : (((original M).val).Face) => x ∈ f.val ∧ y ∈ f.val) := by ext f; simp
      rw [eq]
      exact DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink.interior_pair_faces_card (((original M).val).normalizedCover)
        (mem_interiorSites.mp (Finset.mem_sdiff.mp dx).1) edge
    have budget := two_deep_balance ((original M).val) dx dy deep
    rw [shared, fourteen] at budget
    unfold connectedRate
    split
    · rename_i little
      rcases (show 8 ≤ DiskCovering.N30.Lower.B16.Individual.StarPayments.degree ((original M).val) x ∨ 8 ≤ DiskCovering.N30.Lower.B16.Individual.StarPayments.degree ((original M).val) y by omega) with big | big
      · exact credit_one M dx (high big)
      · exact credit_one M dy (high big)
    · split
      · rename_i few
        rcases (show 7 ≤ DiskCovering.N30.Lower.B16.Individual.StarPayments.degree ((original M).val) x ∨ 7 ≤ DiskCovering.N30.Lower.B16.Individual.StarPayments.degree ((original M).val) y by omega) with big | big
        · exact credit_one M dx (at_seven big)
        · exact credit_one M dy (at_seven big)
      · exact credit_zero M
  · exact real_credit M two fourteen

theorem physical_pair (P : Data M.diagram.center (originalBlock M.root)) (T : DiskCovering.N30.Lower.B17.Base16.B16.OriginalTrace.Trace M P)
    (_hk : P.size = 12) : PhysicalCredit M (pairRate M.diagram) := by
  have partition := T.partition
  have shape := T.marked.shape.partition
  have count := T.marked.shape.faces
  rw [← DiskCovering.N30.Lower.B16.Individual.RimFlux.count_eq M.diagram] at count
  have two : (deepSites (((original M).val).center)).card = 2 := by rw [M.trace_initial]; omega
  have fourteen : (faces (((original M).val).center) (interiorSites (((original M).val).center))).card = 14 := by
    rw [M.trace_initial, ← T.full]
    omega
  have paid := pair_credit M two fourteen
  have same := congrArg (fun H : RadialStrictVoronoiCover M.count radius => pairRate H) M.trace_initial
  rw [← same]
  exact paid

theorem pair_words (hm : M.diagram.m = 30) (hb : M.diagram.B = 16)
    (P : Data M.diagram.center (originalBlock M.root)) (T : DiskCovering.N30.Lower.B17.Base16.B16.OriginalTrace.Trace M P)
    (hk : P.size = 12) (a : Fin P.size) (mirrored : Bool) {d : ℕ}
    (cost : d ≤ pairRate M.diagram) :
    let v := (DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.sourceWord M P T.full).rotate a.val
    (P.size, Nat.ofDigits 4 (if mirrored then v else v.reverse), d) ∉ originalHeaders := by
  obtain ⟨F,c,pay,le⟩ := physical_pair M P T hk
  apply (DiskCovering.N30.Lower.B17.Base16.B16.TightMothers.physical M hm hb P T (DiskCovering.N30.Lower.B17.Base16.B16.TightMothers.zero_ears M hm hb) (Or.inl (by omega))).2 a mirrored d
  exact ⟨F,c,pay,cost.trans le⟩

theorem words (hm : M.diagram.m=30) (hb : M.diagram.B=16)
    (P : Data M.diagram.center (originalBlock M.root)) (T : DiskCovering.N30.Lower.B17.Base16.B16.OriginalTrace.Trace M P)
    (hk : P.size=12) (a : Fin P.size) (mirrored : Bool) {d : ℕ}
    (cost : d≤rate (shellTriangles M.diagram).card) :
    let v:=(DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.sourceWord M P T.full).rotate a.val
    (P.size,Nat.ofDigits 4 (if mirrored then v else v.reverse),d)∉originalHeaders := by
  obtain ⟨F,c,pay,le⟩:=physical M P T hk
  apply (DiskCovering.N30.Lower.B17.Base16.B16.TightMothers.physical M hm hb P T (DiskCovering.N30.Lower.B17.Base16.B16.TightMothers.zero_ears M hm hb) (Or.inl (by omega))).2 a mirrored d
  exact ⟨F,c,pay,cost.trans le⟩

set_option maxRecDepth 100000 in
private theorem debit_ceiling : originalHeaders.all (fun h=>decide (h.1=12 → h.2.2≤1326))=true := by
  native_decide

/-- If a twelve-shell word has any individual response at all, both original
deep stars have at most eight neighbours. This includes each of the 5,213
twelve-shell responses, even those requiring more than one full unit of area. -/
theorem degree_eight (hm : M.diagram.m=30) (hb : M.diagram.B=16)
    (P : Data M.diagram.center (originalBlock M.root)) (T : DiskCovering.N30.Lower.B17.Base16.B16.OriginalTrace.Trace M P) (hk : P.size=12)
    (a : Fin P.size) (mirrored : Bool) {d : ℕ}
    (hit : let v:=(DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.sourceWord M P T.full).rotate a.val
      (P.size,Nat.ofDigits 4 (if mirrored then v else v.reverse),d)∈originalHeaders) :
    ∀ z∈deepSites M.diagram.center,DiskCovering.N30.Lower.B16.Individual.StarPayments.degree M.diagram z≤8 := by
  let v:=(DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.sourceWord M P T.full).rotate a.val
  let row : Header:=(P.size,Nat.ofDigits 4 (if mirrored then v else v.reverse),d)
  have top : d≤1326:=of_decide_eq_true (List.all_eq_true.mp debit_ceiling row hit) hk
  intro z dz
  by_contra! high
  have raised : ∃ u∈deepSites (((original M).val).center),9≤DiskCovering.N30.Lower.B16.Individual.StarPayments.degree ((original M).val) u:=by
    rw [M.trace_initial]
    exact ⟨z,dz,by omega⟩
  obtain ⟨u,du,many⟩:=raised
  have enough : 1326≤siteCredit (DiskCovering.N30.Lower.B16.Individual.StarPayments.degree ((original M).val) u):=by
    let n:=DiskCovering.N30.Lower.B16.Individual.StarPayments.degree ((original M).val) u
    change 1326≤siteCredit n
    by_cases eq : n=9
    · rw [eq];decide
    · have big : 10≤n:=by change 9≤n at many;omega
      have price : Classification.B16.Individual.StarPayments.credit n=2356:=by
        have hn : 10 ≤ n := big
        suffices h : ∀ m, 10 ≤ m → Classification.B16.Individual.StarPayments.credit m = 2356 from h n hn
        intro m hm
        unfold Classification.B16.Individual.StarPayments.credit
        split <;> first | omega | simp [hm]
      simp [siteCredit,show n≠4 by omega,price]
  have earned:=credit_one M du (top.trans enough)
  exact (DiskCovering.N30.Lower.B17.Base16.B16.TightMothers.physical M hm hb P T (DiskCovering.N30.Lower.B17.Base16.B16.TightMothers.zero_ears M hm hb)
    (Or.inl (by omega))).2 a mirrored d earned hit

end
end DiskCovering.N30.Lower.B17.Base16.B16.TwelveShellCredit
end
