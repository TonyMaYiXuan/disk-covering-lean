module

public import DiskCovering.Exact.Root.IntegerDifferenceClosure
meta import DiskCovering.Exact.Root.IntegerDifferenceClosure
public import DiskCovering.N30.Lower.B17.Base16.Geometry014
meta import DiskCovering.N30.Lower.B17.Base16.Geometry014
public import DiskCovering.N30.Lower.B17.Base16.OriginalText
meta import DiskCovering.N30.Lower.B17.Base16.OriginalText
public import DiskCovering.N30.Lower.Classification.ShortCapsLeafEar
meta import DiskCovering.N30.Lower.Classification.ShortCapsLeafEar
public import DiskCovering.N30.Lower.Classification.ShortCapsMaximal
meta import DiskCovering.N30.Lower.Classification.ShortCapsMaximal

@[expose] public section
section
namespace DiskCovering.N30.Lower.B17.Base16.B16.LongCells.CapThree
open Root (radius radius_lt_upperRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.ShortSeparator Classification.ShortCaps DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi
open Classification.MinimumStress
noncomputable section

variable {n : ℕ} (D : RadialStrictVoronoiCover n radius) {i : Fin D.B} (P : Bridge D i (path D i 3))

def name (v : Fin 5) : Fin D.m :=
  if v.val=4 then P.middle else D.boundary.owner (path D i v.val)

theorem distinct (hb : D.B=16) : Function.Injective (name D P) := by
  intro v w same
  by_cases a : v.val=4 <;> by_cases b : w.val=4
  · exact Fin.ext (a.trans b.symm)
  · simp only [name,ite_eq_left a,ite_eq_right b] at same
    exact ((Finset.mem_sdiff.mp P.inside).2 (same.symm ▸ D.boundary.owner_boundary _)).elim
  · simp only [name,ite_eq_left b,ite_eq_right a] at same
    exact ((Finset.mem_sdiff.mp P.inside).2 (same ▸ D.boundary.owner_boundary _)).elim
  · simp only [name,ite_eq_right a,ite_eq_right b] at same
    exact Fin.ext (path_injOn D i (by omega : 5≤D.B) (Finset.mem_range.mpr v.isLt)
      (Finset.mem_range.mpr w.isLt) (D.boundary.owner_injective same))

def tagged (t : Fin 7) := (vertices t).image (name D P)
def Book : Finset (Fin 7) := Finset.univ.filter fun t=>∃ f∈capFaces D P,f.val=tagged D P t

theorem in_tag (hb : D.B=16) (a : Fin 5) (t : Fin 7) :
    name D P a∈tagged D P t ↔ a∈vertices t := by
  constructor
  · intro h
    obtain ⟨x,hx,e⟩:=Finset.mem_image.mp h
    exact distinct D P hb e ▸ hx
  · exact fun h=>Finset.mem_image_of_mem _ h

theorem on_book {t : Fin 7} : t∈Book D P ↔ ∃ f∈capFaces D P,f.val=tagged D P t := by simp [Book]

theorem cap_site (V : DiskCovering.N30.Lower.B17.Base16.B16.LongCells.EmptyCaps.Vacant D) {f : D.Face} (hf : f∈capFaces D P) {x : Fin D.m} (hx : x∈f.val) :
    ∃ j : Fin 5,name D P j=x := by
  rcases DiskCovering.N30.Lower.B17.Base16.B16.LongCells.EmptyCaps.only_middle D V (by decide : 0<3) (by decide) P f hf x hx with eq|own
  · exact ⟨4,eq.symm⟩
  · obtain ⟨j,e⟩:=(D.owner_iff x).mp own
    obtain ⟨t,ht,rfl⟩:=Finset.mem_image.mp (owner_on_closed_arc D P hf (e.symm ▸ hx))
    have t4 : t<4:=Finset.mem_range.mp ht
    exact ⟨⟨t,by omega⟩,by simpa only [name,ite_eq_right (by omega : t≠4)] using e⟩

theorem no_end_edge (hb : D.B=16) :
    ¬VoronoiAdjacent D.center (name D P 0) (name D P 3) := by
  intro edge
  change VoronoiAdjacent D.center (D.boundary.owner i) (D.boundary.owner (path D i 3)) at edge
  have four:=owner_steps_sixteen D hb (D.rho_lt.trans radius_lt_upperRadius) edge
  have lim : delta D i (path D i 3)<D.B:=(path D i 3-i).isLt
  have h:=path_injOn D i (k:=D.B) le_rfl (Finset.mem_range.mpr lim)
    (Finset.mem_range.mpr (by omega : 3<D.B)) (path_delta D i (path D i 3))
  omega

theorem face_code (hb : D.B=16) (V : DiskCovering.N30.Lower.B17.Base16.B16.LongCells.EmptyCaps.Vacant D) (f : D.Face) (hf : f∈capFaces D P) :
    ∃ t : Fin 7,f.val=tagged D P t := by
  let S:=Finset.univ.filter fun j : Fin 5=>name D P j∈f.val
  have mem (j : Fin 5) : j∈S ↔ name D P j∈f.val:=by simp [S]
  have cover : S.image (name D P)=f.val:=by
    ext x
    constructor
    · intro h
      obtain ⟨j,hj,rfl⟩:=Finset.mem_image.mp h
      exact (mem j).mp hj
    · intro hx
      obtain ⟨j,e⟩:=cap_site D P V hf hx
      exact Finset.mem_image.mpr ⟨j,(mem j).mpr (e.symm ▸ hx),e⟩
  have card:=congrArg Finset.card cover
  rw [Finset.card_image_of_injective _ (distinct D P hb),f.card] at card
  have deny : ¬(0∈S ∧ 3∈S):=by
    rintro ⟨a,b⟩
    exact no_end_edge D P hb (original_pair D ((distinct D P hb).ne (by decide)) ((mem _).mp a) ((mem _).mp b))
  obtain ⟨t,eq⟩:=code card deny
  exact ⟨t,by rw [tagged,eq,cover]⟩

theorem outer_pair (k : Fin 3) :
    name D P (low k)=D.boundary.owner (path D i k.val) ∧
    name D P (high k)=D.boundary.owner (D.boundary.next (path D i k.val)) := by
  constructor
  · dsimp only [name,low]
    rw [ite_eq_right (by omega : k.val≠4)]
  · dsimp only [name,high]
    rw [ite_eq_right (by omega : k.val+1≠4),path_step]

theorem boundary_entries (hb : D.B=16) (V : DiskCovering.N30.Lower.B17.Base16.B16.LongCells.EmptyCaps.Vacant D) (k : Fin 3) :
    ∃! t : Fin 7,t∈Book D P ∧ low k∈vertices t ∧ high k∈vertices t := by
  let a:=path D i k.val
  let f:=Classification.BoundaryFacePrices.face D a
  have labels:=Classification.B17Profile.Outer.SeventeenProfile.boundary_labels D a
  have edge:=outer_pair D P k
  have lo : name D P (low k)∈f.val:=by rw [edge.1];exact labels.1
  have hi : name D P (high k)∈f.val:=by rw [edge.2];exact labels.2.1
  have cap : f∈capFaces D P:=by
    by_cases zero : k.val=0
    · have next : D.boundary.owner (path D i 1)∈f.val:=by
        have h2 : D.boundary.owner (D.boundary.next a) ∈ f.val := labels.2.1
        simpa only [a,zero,show path D i 1=D.boundary.next (path D i 0) from path_step D i 0] using h2
      exact closed_arc_star D P (by omega) (by decide : 0<1) (by decide) f next
    · exact closed_arc_star D P (by omega) (Nat.pos_of_ne_zero zero) k.isLt f labels.1
  obtain ⟨t,tags⟩:=face_code D P hb V f cap
  refine ⟨t,⟨(on_book D P).mpr ⟨f,cap,tags⟩,(in_tag D P hb _ _).mp (tags ▸ lo),
    (in_tag D P hb _ _).mp (tags ▸ hi)⟩,?_⟩
  intro u data
  obtain ⟨g,_,eq⟩:=(on_book D P).mp data.1
  have a1 : name D P (low k)∈g.val:=by rw [eq];exact (in_tag D P hb _ _).mpr data.2.1
  have b1 : name D P (high k)∈g.val:=by rw [eq];exact (in_tag D P hb _ _).mpr data.2.2
  have same : g=f:=common_outer_impossible D a (edge.1 ▸ a1) (edge.2 ▸ b1) labels.1 labels.2.1
  apply unique_code
  ext j
  rw [←in_tag D P hb j u,←in_tag D P hb j t,←eq,←tags,same]

end
end DiskCovering.N30.Lower.B17.Base16.B16.LongCells.CapThree
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.ShortCaps Classification.ShortSeparator DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
open scoped BigOperators
noncomputable section

def ticket {α : Type*} [DecidableEq α] (a b : α) (e : α×α) : ℝ :=
  (if e=(a,b) then 1 else 0)-(if e=(b,a) then 1 else 0)

variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)

private theorem sides_of_unit {i : Fin D.B} {k : ℕ} (lo : 0<k) (hi : k<D.B)
    (P : Bridge D i (path D i k)) (a b : Fin D.m) (ab : a≠b)
    (none : ∀ j,ticket a b (outerPair D j)=0)
    (fee : ticket a b (D.boundary.owner i,P.middle)+ticket a b (P.middle,D.boundary.owner (path D i k))=1)
    (outside : ∃ f∈outsideFaces D P,a∈f.val ∧ b∈f.val) :
    (∃ f∈outsideFaces D P,(a,b)∈directedEdges (positiveTriangle f)) ∧
    (∃ g∈capFaces D P,(b,a)∈directedEdges (positiveTriangle g)) := by
  have anti (u v : Fin D.m) : ticket a b (u,v)+ticket a b (v,u)=0:=by
    simp only [ticket,Prod.mk.injEq]
    simp only [show (v=a ∧ u=b) ↔ (u=b ∧ v=a) from and_comm,
      show (v=b ∧ u=a) ↔ (u=a ∧ v=b) from and_comm]
    ring
  have ledger:=cap_integral D lo hi P (ticket a b) anti
  simp only [none,Finset.sum_const_zero,zero_sub] at ledger
  have cap : ∃ g∈capFaces D P,(b,a)∈directedEdges (positiveTriangle g):=by
    by_contra! miss
    have positive : 0≤∑ f∈capFaces D P,∑ e∈directedEdges (positiveTriangle f),ticket a b e:=by
      apply Finset.sum_nonneg
      intro f hf
      apply Finset.sum_nonneg
      intro e he
      have ne : e≠(b,a):=fun eq=>miss f hf (eq ▸ he)
      simp only [ticket,ite_eq_right ne,sub_zero]
      split <;> norm_num
    linarith only [positive,fee,ledger]
  obtain ⟨f,hf,fa,fb⟩:=outside
  obtain ⟨g,hg,rev⟩:=cap
  have dis : f≠g:=fun eq=>(Finset.mem_sdiff.mp hf).2 (eq.symm ▸ hg)
  have pair:=(directed_or_swap_iff _ _ (positiveTriangle_valid D.normalizedCover f) a b).mpr
    ⟨ab,positiveTriangle_vertices f ▸ fa,positiveTriangle_vertices f ▸ fb⟩
  rcases pair with forward|wrong
  · exact ⟨⟨f,hf,forward⟩,⟨g,hg,rev⟩⟩
  · exact (dis (directed_edge_unique D.normalizedCover f g _ wrong rev)).elim

/-- On each of the two true separator edges the positively oriented
occurrence is in the residual disk and the reverse occurrence is in the cap. -/
theorem cap_sides {i : Fin D.B} {k : ℕ} (lo : 0<k) (hi : k<D.B) (P : Bridge D i (path D i k)) :
    let a:=D.boundary.owner i
    let b:=D.boundary.owner (path D i k)
    let c:=P.middle
    ((∃ f∈outsideFaces D P,(a,c)∈directedEdges (positiveTriangle f)) ∧
      ∃ g∈capFaces D P,(c,a)∈directedEdges (positiveTriangle g)) ∧
    ((∃ f∈outsideFaces D P,(c,b)∈directedEdges (positiveTriangle f)) ∧
      ∃ g∈capFaces D P,(b,c)∈directedEdges (positiveTriangle g)) := by
  let a:=D.boundary.owner i
  let b:=D.boundary.owner (path D i k)
  let c:=P.middle
  have no (t : Fin D.B) : c≠D.boundary.owner t:=nonowner_ne D P.inside t
  have ca : c≠a:=no i
  have cb : c≠b:=no _
  have ab : a≠b:=by
    intro eq
    have cut : path D i 0=path D i k:=D.boundary.owner_injective eq
    have inj:=path_injOn D i (k:=D.B) le_rfl
    have zero : 0=k:=inj (Finset.mem_range.mpr (by omega)) (Finset.mem_range.mpr hi) cut
    omega
  obtain ⟨⟨f,hf,fc,fa⟩,⟨g,hg,gc,gb⟩⟩:=side_faces D P lo hi
  have left:=sides_of_unit D lo hi P a c ca.symm
    (fun j=>by simp [ticket,outerPair,Ne.symm (no j),Ne.symm (no (D.boundary.next j))])
    (by change ticket a c (a,c)+ticket a c (c,b)=1;simp [ticket,ca,ca.symm,cb.symm,ab.symm])
    ⟨f,hf,fa,fc⟩
  have right:=sides_of_unit D lo hi P c b cb
    (fun j=>by simp [ticket,outerPair,Ne.symm (no j),Ne.symm (no (D.boundary.next j))])
    (by change ticket c b (a,c)+ticket c b (c,b)=1;simp [ticket,ca.symm,cb,cb.symm,ab])
    ⟨g,hg,gc,gb⟩
  exact ⟨left,right⟩

end
end DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.ReceiverClosure
open Root (radius_lt_upperRadius)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.OwnerRealizations Classification.OwnerWindows Classification.PinRodWindow
open DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary B15.PositiveCells.ShellFan
open Exact.Root.IntegerDifferenceClosure DiskCovering.N30.Lower.B17.Base16.B16.ReceiverWindows
open scoped BigOperators Fin.NatCast

abbrev Pin := Fin 16
def wrap (a b:Pin) : ℤ := if b<a then 1000000 else 0
def limit (a b:Pin) (cap:ℤ) : Edge := ⟨a.val,b.val,cap-wrap a b⟩
def backward (a:Pin) : Edge := ⟨(a+1).val,a.val,wrap a (a+1)⟩

def gapRows := (List.finRange 16).flatMap fun a=>[limit a (a+1) 69967,backward a]

def rows {k:ℕ} (origin:Pin) (w:List ℕ) (i:Fin k) : List Edge :=
  let a:=origin+(DiskCovering.N30.Lower.B16.Individual.prefixSum w i.val:Pin)
  let x:=w.getD i.val 0
  let y:=w.getD (finRotate k i).val 0
  [limit a (a+(1+x:ℕ)) 226961,limit a (a+(1+x+y:ℕ)) 337280]

def allRows {k:ℕ} (origin:Pin) (w:List ℕ) := gapRows++(List.finRange k).flatMap (rows origin w)
def allows (k:ℕ) (origin:Pin) (w:List ℕ) : Bool :=
  let m:=run (B:=16) 2000000 (allRows (k:=k) origin w)
  (List.finRange 16).all fun t=>decide (0≤matrixGet 2000000 m t t)

noncomputable section
variable {ρ:ℝ} (M:StrictModel ρ)
local notation "D" => M.diagram
variable (P:Data M.diagram.center (originalBlock M.root)) (T:DiskCovering.N30.Lower.B17.Base16.B16.OriginalTrace.Trace M P) (hb:M.diagram.B=16)

def origin : Pin := (DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.origin M P).cast hb-1

theorem first (i:Fin P.size) :
    start M P hb i=origin M P hb+(DiskCovering.N30.Lower.B16.Individual.prefixSum (DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.sourceWord M P T.full) i.val:Pin) := by
  rw [DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.source_prefix M P T.full i.val i.isLt.le]
  have h:=DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.base_at M P T.full T.ears_le_one i.val
  have ix:shellAt M P i.val=i:=Fin.ext (Nat.mod_eq_of_lt i.isLt)
  rw [ix] at h
  have label : support M P hb (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous P i)=
      (DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.origin M P).cast hb+(DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.walked M P T.full i.val:Pin) := by
    apply Fin.ext
    have e:=congrArg Fin.val h
    simpa only [support,DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.first,Classification.ShortSeparator.path,Fin.val_cast,
      DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_iterate_val,Fin.val_add,Fin.val_natCast,hb,Nat.add_mod_mod] using e
  rw [DiskCovering.N30.Lower.B17.Base16.B16.ReceiverWindows.start,label,origin]
  abel

theorem digit (i:Fin P.size) :
    (DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.sourceWord M P T.full).getD i.val 0=DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.steps M P T.full i := by
  have h:shellAt M P i.val=i:=Fin.ext (Nat.mod_eq_of_lt i.isLt)
  simp only [List.getD_eq_getElem?_getD,DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.sourceWord,List.getElem?_map,
    List.getElem?_range i.isLt,Option.map_some,Option.getD_some,h]

def scaled (j:ℕ) := (1000000:ℝ)*(DiskCovering.Geometry.Basic.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.normalizedTurn M.diagram.boundary) j

private theorem rowBound (a b:Pin) (c:ℤ) (h:delta D a b≤(c:ℝ)/1000000) :
    scaled M (limit a b c).target-scaled M (limit a b c).source≤((limit a b c).weight:ℝ) := by
  by_cases e:b<a <;> simp only [scaled,limit,wrap,delta,e,ite_true,ite_false,Int.cast_sub,Int.cast_ofNat,
    Int.cast_zero] at h ⊢ <;> linarith only [h]

theorem unit (i:Pin) :
    delta D i (i+1)=gap (turn D hb) i := by
  have norm (j:Pin) : (DiskCovering.Geometry.Basic.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.normalizedTurn M.diagram.boundary) j.val=turn D hb j-(DiskCovering.Geometry.Basic.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.switchBase M.diagram.boundary) := by
    rw [DiskCovering.Geometry.Basic.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.normalizedTurn,dite_eq_left (by change j.val<M.diagram.B; rw [hb];exact j.isLt)]
    rfl
  unfold delta gap
  rw [norm,norm]
  ring

include hb in
private theorem gap_bound (e:Edge) (hit:e∈gapRows) : scaled M e.target-scaled M e.source≤(e.weight:ℝ) := by
  obtain ⟨a,_,h⟩:=List.mem_flatMap.mp hit
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  have bound:=gap_bounds D hb (by decide) (M.diagram.rho_lt.trans radius_lt_upperRadius) a
  rw [←unit M hb a] at bound
  rcases h with rfl|rfl
  · apply rowBound
    norm_num [maxTurn] at bound ⊢
    linarith only [bound.2]
  · by_cases e:a+1<a <;> simp only [scaled,backward,wrap,delta,e,ite_true,ite_false,Int.cast_ofNat,Int.cast_zero] at bound ⊢ <;>
      linarith only [bound.1]

theorem matrix_bounds (hm:M.diagram.m≤30) (i j:Pin) : scaled M j.val-scaled M i.val≤
    (matrixGet 2000000 (run (B:=16) 2000000 (allRows (k:=P.size) (origin M P hb)
      (DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.sourceWord M P T.full))) i j:ℝ) := by
  let W:=DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.sourceWord M P T.full
  let r:=origin M P hb
  have evidence (i:Fin P.size) (e:Edge) (he:e∈rows r W i) : scaled M e.target-scaled M e.source≤(e.weight:ℝ) := by
    let a:=start M P hb i
    let k:=finRotate P.size i
    let x:=DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.steps M P T.full i
    let y:=DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.steps M P T.full k
    have v:=DiskCovering.N30.Lower.B17.Base16.B16.ReceiverWindows.physical M P T hb hm i
    have one:support M P hb i=a+(1+x:ℕ) := by
      rw [DiskCovering.N30.Lower.B17.Base16.B16.ReceiverWindows.endpoint M P T hb i]
      dsimp only [a,DiskCovering.N30.Lower.B17.Base16.B16.ReceiverWindows.start,x];push_cast;abel
    have two:support M P hb k=a+(1+x+y:ℕ) := by
      have prev:DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous P k=i:=(finRotate P.size).symm_apply_apply i
      rw [DiskCovering.N30.Lower.B17.Base16.B16.ReceiverWindows.endpoint M P T hb k,prev,one];dsimp only [y];push_cast;abel
    change e∈rows (origin M P hb) (DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.sourceWord M P T.full) i at he
    simp only [rows,←first M P T hb i,digit M P T,List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl
    · apply rowBound
      rw [←one]
      simpa only [Classification.OwnerWindows.LengthBand.cap,Rat.cast_div,Rat.cast_ofNat,Rat.cast_pow,Int.cast_ofNat,
        show (10:ℝ)^6=1000000 by norm_num] using v.single
    · apply rowBound
      rw [←two]
      simpa only [Classification.OwnerWindows.LengthBand.cap,Rat.cast_div,Rat.cast_ofNat,Rat.cast_pow,Int.cast_ofNat,
        show (10:ℝ)^6=1000000 by norm_num] using v.double
  have edges (e:Edge) (h:e∈allRows (k:=P.size) r W) :
      scaled M e.target-scaled M e.source≤(e.weight:ℝ) := by
    rcases List.mem_append.mp h with g|p
    · exact gap_bound M hb _ g
    · obtain ⟨i,_,used⟩:=List.mem_flatMap.mp p
      exact evidence i e used
  have bound (i j:Pin) : scaled M j.val-scaled M i.val≤((2000000:ℤ):ℝ) := by
    have q:=actual_window_upper D hb i j
    have n:Classification.PinRodWindow.steps i j≤15:=(by decide : ∀ u v : Pin, Classification.PinRodWindow.steps u v≤15) i j
    have nn:(Classification.PinRodWindow.steps i j:ℝ)≤15:=by exact_mod_cast n
    by_cases e:j < i <;> norm_num [scaled,delta,maxTurn,e] at q ⊢ <;> linarith only [q,nn]
  exact sound (B:=16) 2000000 (allRows (k:=P.size) r W) (scaled M) bound edges i j

/-- Every closed diagonal is nonnegative on the original labelled receiver word. -/
theorem physical (hm:M.diagram.m≤30) : allows P.size (origin M P hb) (DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.sourceWord M P T.full)=true := by
  apply List.all_eq_true.mpr
  intro i _
  apply decide_eq_true
  have z:=matrix_bounds M P T hb hm i i
  rw [sub_self] at z
  exact_mod_cast z

end
end DiskCovering.N30.Lower.B17.Base16.B16.ReceiverClosure
end

section
namespace DiskCovering.N30.Lower.B17.Base16.FourDeep
open Root (radius_lt_upperRadius upperRadius upperRadiusQ)
open DiskCovering.Geometry.Basic (cross)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.ShortCaps Classification.ShortSeparator Classification.B17Profile.Outer.SeventeenProfile
open Classification.EighteenFan.OuterPairs Classification.BoundaryFacePrices B15.PositiveCells.ShellFan
open DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralRootBlock
open scoped BigOperators
noncomputable section

def earTariff : Classification.ShortCaps.Price :=
  ⟨1.69,0.36974,1,11+(1.69-Classification.OwnerTriangle.chordRate)*Classification.OwnerTriangle.width/0.36974,36⟩

private theorem tariff_valid : earTariff.accepted=true:=by native_decide

variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)

theorem ear_outside {i j : Fin D.B} (P : Bridge D i (path D i 4))
    {f : D.Face} (ear : Ear D f j) (he : face D j∈outsideFaces D P)
    (hb : D.B=17) (hn : D.m≤30) (hU : D.rho<upperRadius) : False:=by
  let E:=outsidePair D i j 4 2
  let U:=outsideFaces D P
  let e:=face D j
  let F:=U.erase e
  let a:=point D j 0
  let b:=point D j 2
  let turn:=edgeTurn D j+edgeTurn D (N D j)
  have step₂ : path D j 2=N D (N D j):=by rw [path_step D j 1,path_step D j 0]; rfl
  have dis:=Classification.ShortCaps.LeafEar.no_overlap D P (by omega) ear he
  have ec : E.card=11:=by
    dsimp only [E,outsidePair]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin,
      Finset.card_union_of_disjoint dis,steps_card D i (by omega),steps_card D j (by omega),hb]
  have fc : F.card≤36:=by
    have ct:=span_le_cap_faces D (by decide) (by omega) P
    have total:=(diagram_faces D).2
    have outside : U.card+(capFaces D P).card=D.faces.card:=by
      unfold U outsideFaces
      rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _),Finset.card_univ]
      exact Fintype.card_coe _
    have he' : e ∈ U := he
    change (U.erase e).card≤36
    rw [Finset.card_erase_of_mem he']
    omega
  have limits:=Finset.sum_le_sum (s:=F) (fun t _=>Classification.ShortCaps.face_le D hU t)
  rw [Finset.sum_const,nsmul_eq_mul] at limits
  have cap := mul_le_mul_of_nonneg_right (show (F.card:ℝ)≤36 by exact_mod_cast fc)
    (show 0≤(Classification.AngleSupport.charge:ℝ) by norm_num [Classification.AngleSupport.charge,upperRadiusQ])
  have remaining:=Finset.sum_erase_add U (Classification.ShortCaps.faceFlux D) he
  change (∑ g∈F,Classification.ShortCaps.faceFlux D g)+Classification.ShortCaps.faceFlux D e=_ at remaining
  have all:=Finset.sum_sdiff (Finset.subset_univ (capFaces D P)) (f:=Classification.ShortCaps.faceFlux D)
  have owner:=cap_area D (by decide) (by omega) P
  change (∑g∈capFaces D P,Classification.ShortCaps.faceFlux D g)=_ at owner
  rw [owner,full_flux D] at all
  change (∑g∈U,Classification.ShortCaps.faceFlux D g)+_= _ at all
  have area:=ear_identity D ear
  have fixed : Classification.ShortCaps.faceFlux D e=2*upperRadius^2*DiskCovering.N30.Lower.B16.StarFaceGeometry.area (face D j) upperRadius:=by
    rw [show Classification.ShortCaps.faceFlux D e=_ from Classification.OwnerAreaBudget.face_flux_eq D e]
    change 2*D.rho^2*DiskCovering.N30.Lower.B16.StarFaceGeometry.area (face D j) D.rho=_
    unfold DiskCovering.N30.Lower.B16.StarFaceGeometry.area
    field_simp [(Classification.OwnerAreaBudget.positive_radius D).ne',show upperRadius≠0 by norm_num [upperRadius,upperRadiusQ]]
  have h0 : path D j 0 = j := rfl
  have h1 : path D j 1 = N D j := by rw [path_step, h0]
  have debit : Classification.ShortCaps.faceFlux D e=arcCross D j 0 2-cross a b:=by
    rw [fixed,area]
    simp only [arcCross,Finset.sum_range_succ,Finset.sum_range_zero,zero_add]
    simp only [a,b,point,h0,h1,step₂]
  have crossTotal:=Finset.sum_sdiff (Finset.subset_univ (steps D i 4∪steps D j 2)) (f:=edgeCross D)
  rw [Finset.sum_union dis,arc_cross_sum D (by omega : 4≤D.B),arc_cross_sum D (by omega : 2≤D.B)] at crossTotal
  change (∑v∈E,edgeCross D v)+_=_ at crossTotal
  have turnTotal:=Finset.sum_sdiff (Finset.subset_univ (steps D i 4∪steps D j 2)) (f:=edgeTurn D)
  have two : (∑ t∈steps D j 2,edgeTurn D t)=turn:=by
    rw [steps,Finset.sum_image (path_injOn D j (by omega : 2≤D.B))]
    simp [turn,Finset.sum_range_succ,h0,h1]
  rw [Finset.sum_union dis,steps_turn D P (by omega) (by decide) hU,two,full_turns D] at turnTotal
  change (∑v∈E,edgeTurn D v)+_=2*Real.pi at turnTotal
  obtain ⟨_,ordinary,_⟩:=Classification.ShortCaps.Price.accepted_data tariff_valid
  have single (v : Fin D.B) : (1.69:ℝ)*edgeTurn D v≤edgeCross D v+0.36974:=by
    obtain ⟨h,hz,hu,H,eq⟩:=switch_angle_budget D hU v
    rw [show edgeCross D v=_ from eq]
    exact Classification.AngleSupport.affine_support ordinary (by norm_num [earTariff]) (by norm_num [earTariff]) h hz hu H
  have ss:=Finset.sum_le_sum (s:=E) (fun v _=>single v)
  simp only [←Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,ec,Nat.cast_ofNat] at ss
  have tariff:=Classification.ShortCaps.Price.endpoint_floor D P hU tariff_valid
  have paid:=Classification.OwnerTriangle.chord D j hU f ear.endpoints.1 ear.endpoints.2
  change 0≤turn ∧ turn≤(Classification.OwnerTriangle.width:ℝ) ∧ (Classification.OwnerTriangle.chordRate:ℝ)*turn≤
    cross (D.center (O D j)) (D.center (O D (N D (N D j)))) at paid
  have chord : (Classification.OwnerTriangle.chordRate:ℝ)*turn≤cross a b:=by
    change (Classification.OwnerTriangle.chordRate:ℝ)*turn≤cross (D.center (O D j)) (D.center (O D (path D j 2)))
    rw [step₂];exact paid.2.2
  have extrusion:=mul_le_mul_of_nonneg_left paid.2.1
    (show 0≤1.69-(Classification.OwnerTriangle.chordRate:ℝ) by norm_num [Classification.OwnerTriangle.chordRate,Classification.OwnerTriangle.width,upperRadiusQ])
  change (earTariff.faces:ℝ)*(Classification.AngleSupport.charge:ℝ) <
    (earTariff.slope:ℝ)*(2*Real.pi*(earTariff.turnShare:ℝ)-DiskCovering.Geometry.Basic.SignedAngle.value (point D i 0) (point D i 4))-
    (earTariff.edges:ℝ)*(earTariff.intercept:ℝ)+cross (point D i 0) (D.center P.middle)+
    cross (D.center P.middle) (point D i 4) at tariff
  norm_num [earTariff,Classification.OwnerTriangle.chordRate,Classification.OwnerTriangle.width,upperRadiusQ] at tariff extrusion chord
  linarith only [tariff,extrusion,chord,turnTotal,crossTotal,all,remaining,limits,cap,debit,ss]

variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
variable (full : originalBlock M.root=M.diagram.interiorSites)

theorem ear_at_four (hb : M.diagram.B=17) (hn : M.diagram.m≤30) (span : MixedSpan M.diagram)
    {i : Fin P.size} (four : B16.OriginalRuns.steps M P full i=4)
    {a : Port M P full} (marked : a∈B16.OriginalRuns.marked M P full) : a.1=i:=by
  let D:=M.diagram
  let T:=bridgeFor M P full span i four
  let f:=atom M P full a.1 a.2
  have hU:=D.rho_lt.trans radius_lt_upperRadius
  have hbD : D.B = 17 := hb
  have count:=(large_cap_counts D (l:=13) (by omega) (by decide)
    ⟨by omega,by omega⟩ hn T hU).2.1 rfl
  have bill : jump M P full a.1 a.2=2:=(Finset.mem_filter.mp marked).2
  rcases jump_shape_of_span M P full span a.1 a.2 with ⟨one,_,_⟩|⟨_,_,ear⟩
  · omega
  by_contra distinct
  have hj : P.vertex a.1∈f.val:=by rw [(atom_incidence M P full a.1 a.2).1];simp
  have interior : P.vertex a.1∈D.interiorSites:=full ▸ (Finset.mem_inter.mp (P.vertex_mem a.1)).1
  have no : f∉capFaces D T:=by
    intro yes
    have site : P.vertex a.1∈insideSites D T:=Finset.mem_filter.mpr
      ⟨interior,P.vertex.injective.ne distinct,f,yes,hj⟩
    simp only [Finset.card_eq_zero.mp count,Finset.notMem_empty] at site
  have hmix:=mixed D f (atom_incidence M P full a.1 a.2).2.1
  exact ear_outside D T ear (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun yes=>no ((Classification.ShortCaps.LeafEar.same_side D T ear hmix).mpr yes)⟩) hb hn hU

end
end DiskCovering.N30.Lower.B17.Base16.FourDeep
end
