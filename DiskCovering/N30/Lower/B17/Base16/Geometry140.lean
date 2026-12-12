module

public import DiskCovering.N30.Lower.B17.Base16.Geometry139
public import DiskCovering.N30.Lower.B17.Base16.OriginalText
public import DiskCovering.N30.Lower.Classification.ShortCapsLeafEar

@[expose] public section
section
namespace DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain
open Root (radius radius_lt_upperRadius)
open DiskCovering.N30.Lower.B16.LongCells (Anchors MinimumCell)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (vsmul)
open DiskCovering.Geometry.Circle (sqDist_scale)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.ShortSeparator Classification.ShortCaps Classification.BoundaryFacePrices
open Classification.B17Profile.Outer.SeventeenProfile Classification.MinimumWeights Classification.MinimumStress Classification.FaceStressModel
open B15.PositiveCells DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double Double.Source
open scoped Classical Fin.NatCast Fin.CommRing
noncomputable section

variable {n : ℕ} (D : RadialStrictVoronoiCover n radius) {i : Fin D.B}
variable (P : Bridge D i (path D i 3))

def ownAt (a : Fin D.B) (j : ℕ) := D.boundary.owner (path D a j)

structure EarAt (i : Fin D.B) (e : D.Face) (k : ℕ) : Prop where
  lo : 3≤k
  hi : k≤14
  face : Mark D false e (ownAt D i k) (ownAt D i (k+1)) (ownAt D i (k+2))

/-- The complement of three consecutive occupied owner edges allows exactly
the twelve ear starts 3 through 14. The endpoints 3 and 14 can share a site. -/
theorem outside_position (hb : D.B=16) (bare : DiskCovering.N30.Lower.B17.Base16.B16.LongCells.CapThree.Filling D P 0) (e : D.Face) (pure : IsOwnerFace D e) :
    ∃k,EarAt D i e k:=by
  have out : e∈outsideFaces D P:=Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun hit=>
    (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.CapThree.no_ear_iff D P hb bare).mp rfl e hit pure⟩
  obtain ⟨j,f,_,E,tag,_,_,_⟩:=Classification.ShortCaps.LeafEar.outside_recipient D P out pure hb (D.rho_lt.trans radius_lt_upperRadius)
  have apart:=Classification.ShortCaps.LeafEar.no_overlap D P (by omega) E (tag.symm ▸ out)
  let k:=delta D i j
  have start : path D i k=j:=path_delta D i j
  have small : k<16:=by have h:=(j-i).isLt;change (j-i).val<16;omega
  have on {s : ℕ} (h : s<3) : path D i s∈Classification.ShortCaps.steps D i 3:=
    Finset.mem_image.mpr ⟨s,Finset.mem_range.mpr h,rfl⟩
  have first : j∈Classification.ShortCaps.steps D j 2:=Finset.mem_image.mpr ⟨0,by decide,rfl⟩
  have next : D.boundary.next j∈Classification.ShortCaps.steps D j 2:=Finset.mem_image.mpr ⟨1,by decide,path_step D j 0⟩
  have low : 3≤k:=by
    by_contra! h
    exact Finset.disjoint_left.mp apart (start ▸ on h) first
  have high : k≤14:=by
    by_contra! h
    have last : k=15:=by omega
    have wrap : path D i (k+1)=i:=by
      apply (finCongr hb).injective
      change Fin.cast hb (path D i (k+1))=Fin.cast hb i
      rw [SixRing.Bank.owner_phase (D:=D) hb,last];simp
    have loop : D.boundary.next j=i:=(congrArg D.boundary.next start.symm).trans ((path_step D i k).symm.trans wrap)
    exact Finset.disjoint_left.mp apart (loop.symm ▸ on (show 0<3 by decide)) next
  have j1 : path D i (k+1)=N D j:=by rw [path_step,start]
  have j2 : path D i (k+2)=N D (N D j):=by rw [show k+2=k+1+1 by omega,path_step,j1]
  have z : O D (N D (N D j))∈e.val:=by
    have h:=(boundary_labels D (N D j)).2.1
    rwa [E.same,tag] at h
  refine ⟨k,low,high,?_⟩
  unfold ownAt
  rw [start,j1,j2]
  exact ⟨tag ▸ directed D j,z,E.distinct.symm,(boundary_labels D (N D j)).2.2.symm⟩

variable {ρ : ℝ} (M : StrictModel ρ) {w : Leg (original M).val→ℝ}
variable (C : MinimumCell M w)
local notation "r" => optimalRadius M.count

def point (j : ℕ) := originalCenter M (ownAt (original M).val (((original M).val).boundary.next C.first) j)
def knot (j : ℕ) := originalPin M (path (original M).val (((original M).val).boundary.next C.first) j)

theorem affine (hB : M.diagram.B=16) (hn : M.diagram.m=30) (S : DiskCovering.N30.Lower.B16.LongCells.ReactionSum.Gaps M w) (A : Anchors M w)
    (two : C.inside=2) (j : ℕ) (lo : 3≤j) (hi : j<16) (e : (((original M).val).Face)) (v : Fin (((original M).val).m))
    (av : ownAt (original M).val (((original M).val).boundary.next C.first) j∈e.val)
    (bv : ownAt (original M).val (((original M).val).boundary.next C.first) (j+1)∈e.val) (cv : v∈e.val)
    (ca : v≠ownAt (original M).val (((original M).val).boundary.next C.first) j)
    (cb : v≠ownAt (original M).val (((original M).val).boundary.next C.first) (j+1)) :
    sqDist (originalCenter M v) (SixRing.Bank.other (point M C j) (point M C (j+1)) (knot M C j))≤r^2:=by
  let G:=(original M).val
  let a₀:=G.boundary.next C.first
  let o:=path G a₀ j
  let u:=(((original M).val).boundary.owner) o
  let t:=(((original M).val).boundary.owner) ((((original M).val).boundary.next) o)
  have count : (((original M).val).B)=16:=by rw [show (original M).val=M.diagram from M.trace_initial,hB]
  have eq : ownAt G a₀ (j+1)=t:=congrArg (((original M).val).boundary.owner) (path_step G a₀ j)
  have pos:=SixRing.Bank.positive_at M C hB hn S A two j lo hi (rfl : o=path G a₀ j)
  have bv' : (((original M).val).boundary.owner) ((((original M).val).boundary.next) o)∈e.val:=by
    change t∈e.val;rw [←eq];exact bv
  have cb' : v≠(((original M).val).boundary.owner) ((((original M).val).boundary.next) o):=by
    change v≠t;rw [←eq];exact cb
  have pay:=cap_of_load M S.pins.balanced o (by omega : 2≤(((original M).val).B)) (fun _ h=>A.injective h) pos e v av
    bv' cv ca cb'
  let p:=(scaled M).q o
  let x:=(scaled M).c u
  let y:=(scaled M).c t
  change sqDist ((scaled M).c v) (y.1+x.1-p.1,y.2+x.2-p.2)≤1 at pay
  have ht:=mul_le_mul_of_nonneg_left pay (sq_nonneg r)
  rw [←sqDist_scale r,mul_one] at ht
  have reflect_eq : world M (y.1+x.1-p.1,y.2+x.2-p.2)=
      SixRing.Bank.other (world M x) (world M y) (world M p):=by
    apply Prod.ext <;> dsimp [world,SixRing.Bank.other,vsmul] <;> ring
  change sqDist (world M ((scaled M).c v)) (world M _)≤r^2 at ht
  rw [reflect_eq] at ht
  dsimp only [point,knot,ownAt]
  dsimp only [x,y,p,u,t,o,G,a₀] at ht
  simp only [world_site,world_pin,←path_step] at ht
  exact ht

structure OriginalEar (e : (((original M).val).Face)) (k : ℕ) : Prop extends
    EarAt (original M).val (((original M).val).boundary.next C.first) e k where
  first : sqDist (point M C (k+2)) (SixRing.Bank.other (point M C k) (point M C (k+1)) (knot M C k))≤r^2
  second : sqDist (point M C k) (SixRing.Bank.other (point M C (k+1)) (point M C (k+2)) (knot M C (k+1)))≤r^2

theorem read_ear (hB : M.diagram.B=16) (hn : M.diagram.m=30) (S : DiskCovering.N30.Lower.B16.LongCells.ReactionSum.Gaps M w) (A : Anchors M w)
    (two : C.inside=2) {B : Bridge (original M).val ((original M).val.boundary.next C.first) (path (original M).val ((original M).val.boundary.next C.first) 3)}
    (bare : DiskCovering.N30.Lower.B17.Base16.B16.LongCells.CapThree.Filling (original M).val B 0)
    (e : (((original M).val).Face)) (pure : IsOwnerFace (original M).val e) : ∃k,OriginalEar M C e k:=by
  let G:=(original M).val
  let a₀:=G.boundary.next C.first
  obtain ⟨k,L⟩:=outside_position G B (by rw [show G=M.diagram from M.trace_initial,hB]) bare e pure
  have names:=named M L.face
  let a:=ownAt G a₀ k
  let b:=ownAt G a₀ (k+1)
  let c:=ownAt G a₀ (k+2)
  have ab : a≠b:=by
    obtain ⟨_,_,_,_,ne,_⟩:=directed_edge_owners (((original M).val).normalizedCover) e L.face.side
    exact ne
  have ea : a∈e.val:=by rw [names];exact Finset.mem_insert_self _ _
  have eb : b∈e.val:=by rw [names];exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have ec : c∈e.val:=L.face.third
  have lo:=L.lo
  have hi:=L.hi
  exact ⟨k,L,affine M C hB hn S A two k lo (by omega) e c ea eb ec L.face.ca L.face.cb,
    affine M C hB hn S A two (k+1) (by omega) (by omega) e a eb ec ea ab L.face.ca.symm⟩

def AllEars (w : Leg (original M).val→ℝ) : Prop:=∀ (C : MinimumCell M w) (six : C.band=.six),C.inside=2 →
  ∃ B f g,Double.PairedTen.Six M C six B f g ∧ DiskCovering.N30.Lower.B17.Base16.B16.LongCells.CapThree.Filling (original M).val B 0 ∧
    ∀e : (((original M).val).Face),IsOwnerFace (original M).val e → ∃k,OriginalEar M C e k

theorem actual (hn : M.diagram.m=30) (hb : M.diagram.B=16) (S : DiskCovering.N30.Lower.B16.LongCells.ReactionSum.Gaps M w) (A : Anchors M w) :
    AllEars M w:=by
  intro C six two
  obtain ⟨B,f,g,F,fill,_⟩:=SixRing.Bank.only_plain M hn hb S A C six two
  exact ⟨B,f,g,F,fill,read_ear M C hb hn S A two fill⟩

end
end DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain
end
