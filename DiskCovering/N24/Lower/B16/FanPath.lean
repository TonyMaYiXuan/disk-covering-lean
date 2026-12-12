module

public import DiskCovering.N24.Lower.B16.CapRows

@[expose] public section

namespace DiskCovering.N24.Lower.B16.FanPath
open DiskCovering.N24.Lower.Minimality (comparisonRadius)
open DiskCovering.Geometry.Basic (length)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.UnitDiskVoronoi (unitBoundaryCells)
open DiskCovering.N24.Lower.B16.CapRows DiskCovering.N24.Lower.B16.CapBoundary DiskCovering.N24.Lower.B16.ShellFans DiskCovering.N24.Lower.B16.FanCount B14.OwnerFan DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
open scoped Classical BigOperators
noncomputable section
variable {R : ℝ} (D : RadialStrictVoronoiCover 24 R) (C : ActualAnnulus D) (hb : D.B=16)

def node (s : Fin C.rim.size) (j : Fin (steps D C hb s+1)) :=
  (star D (geom D C hb) s).vertex ⟨j.val+1,by
    have h:=j.isLt;have n:=long D C hb s
    dsimp only [steps] at h
    omega⟩

theorem node_boundary (s : Fin C.rim.size) (j : Fin (steps D C hb s+1)) :
    node D C hb s j∈unitBoundaryCells D.center := by
  let P:=star D (geom D C hb) s
  have n : 4≤P.length:=long D C hb s
  have b : j.val<P.length-3+1:=j.isLt
  let k : Fin P.length:=⟨j.val+1,by omega⟩
  obtain ⟨i,e,_⟩:=middle_owner D (geom D C hb) s (no_appendage D C hb) k
    (by change 0 < j.val + 1; omega) (by change (j.val + 1) + 1 < P.length; omega)
  change P.vertex k∈_
  rw [←e]
  exact D.boundary.owner_boundary i

theorem ends (s : Fin C.rim.size) :
    node D C hb s 0=C.rim.support (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous C.rim s) ∧
    node D C hb s (Fin.last _)=C.rim.support s := by
  obtain ⟨len,head,last⟩:=end_supports D (geom D C hb) s
  refine ⟨head,?_⟩
  apply Eq.trans _ last
  apply congrArg (star D (geom D C hb) s).vertex
  apply Fin.ext
  change (star D (geom D C hb) s).length-3+1=(star D (geom D C hb) s).length-2
  omega

/-- The positive owner edge starts at node k and ends at node k+1 of the
same physical shell fan, also when that edge skips the middle of an ear. -/
theorem endpoints (p : Position D C hb) :
    D.boundary.owner (owners D C hb p).1=node D C hb p.1 p.2.castSucc ∧
    D.boundary.owner (owners D C hb p).2=node D C hb p.1 p.2.succ := by
  let P:=star D (geom D C hb) p.1
  have hk : p.2.val<P.length-3:=p.2.isLt
  let j : Fin (P.length-1):=⟨p.2.val+1,by omega⟩
  let a : Fin P.length:=⟨p.2.val+1,by omega⟩
  let b : Fin P.length:=⟨p.2.val+2,by omega⟩
  have diff : b≠a := fun h=>by have:=congrArg Fin.val h;change p.2.val+2=p.2.val+1 at this;omega
  have third : P.vertex b∈(positiveTriangle (P.face j)).vertices := by
    rw [positiveTriangle_vertices,P.face_vertices]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have edge := (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiOrientedStarPath.following_edges (positiveTriangle_valid D.normalizedCover (P.face j))
    (P.face_direction j) third (P.vertex_ne b) (P.vertex.injective.ne diff)).1
  have dom : (P.vertex a,P.vertex b)∈ownerSides D (middle D C hb p) :=
    Finset.mem_filter.mpr ⟨edge,node_boundary D C hb p.1 p.2.castSucc,node_boundary D C hb p.1 p.2.succ⟩
  rw [one_owner_side] at dom
  have eq:=(Finset.mem_singleton.mp dom).symm
  exact ⟨congrArg Prod.fst eq,congrArg Prod.snd eq⟩

def fanPrefix (s : Fin C.rim.size) (j : ℕ) :=
  ∑ i∈Finset.range j, if lim : i<steps D C hb s then physicalSpan D C hb ⟨s,⟨i,lim⟩⟩ else 0

def startOwner (s : Fin C.rim.size) :=
  (DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.ownerIndex D.boundary) ⟨node D C hb s 0,node_boundary D C hb s 0⟩

theorem node_eq (hr : R≤comparisonRadius) (s : Fin C.rim.size) (j : ℕ) (within : j≤steps D C hb s) :
    node D C hb s ⟨j,by omega⟩=DiskCovering.N24.Lower.Geometry.GuardPocket.site D (startOwner D C hb s) (fanPrefix D C hb s j) := by
  induction j with
  | zero => simp [DiskCovering.N24.Lower.Geometry.GuardPocket.site, fanPrefix, startOwner]
  | succ j prev =>
    let k : Fin (steps D C hb s):=⟨j,by omega⟩
    let pos : Position D C hb:=⟨s,k⟩
    obtain ⟨left,right⟩:=endpoints D C hb pos
    have advanced:=DiskCovering.N24.Lower.B16.OwnerSpans.endpoint D C hb pos (DiskCovering.N24.Lower.B16.OwnerSpans.positive D C hb hr pos)
    have prior:=prev (by omega)
    have atStart : (owners D C hb pos).1=(D.boundary.next^[fanPrefix D C hb s j]) (startOwner D C hb s) :=
      D.owner_injective (left.trans prior)
    have eq : fanPrefix D C hb s (j+1)=fanPrefix D C hb s j+physicalSpan D C hb pos := by
      have lt : j < steps D C hb s := k.isLt
      simp only [fanPrefix, Finset.sum_range_succ, dite_eq_left lt]
      rfl
    rw [eq,Nat.add_comm (fanPrefix D C hb s j),DiskCovering.N24.Lower.Geometry.GuardPocket.site,Function.iterate_add_apply,←atStart]
    exact right.symm.trans advanced.symm

/-- Every skipped node has the genuine cap face used by the offset table. -/
theorem ear_face (hr : R≤comparisonRadius) (p : Position D C hb) (ear : physicalSpan D C hb p=2) :
    let i:=(owners D C hb p).1
    ∃ f : D.Face,f.val={D.boundary.owner i,D.boundary.owner (D.boundary.next i),
      D.boundary.owner (owners D C hb p).2} := by
  let i:=(owners D C hb p).1
  let j:=(owners D C hb p).2
  obtain ⟨ne,shape,_⟩:=owners_spec D C hb p
  have end_eq:=DiskCovering.N24.Lower.B16.OwnerSpans.endpoint D C hb p (DiskCovering.N24.Lower.B16.OwnerSpans.positive D C hb hr p)
  change DiskCovering.N24.Lower.Geometry.GuardPocket.site D i (physicalSpan D C hb p)=D.boundary.owner j at end_eq
  rw [ear] at end_eq
  have chord : DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAdjacent D.center (DiskCovering.N24.Lower.Geometry.GuardPocket.site D i 0) (DiskCovering.N24.Lower.Geometry.GuardPocket.site D i 2) := by
    rw [end_eq]
    exact ⟨D.owner_injective.ne ne,D.witness (middle D C hb p),D.witness_nearest _ (by rw [shape];simp [i, DiskCovering.N24.Lower.Geometry.GuardPocket.site]),
      D.witness_nearest _ (by rw [shape];simp [j])⟩
  obtain ⟨f,hf⟩:=DiskCovering.N24.Lower.Geometry.GuardPocket.two_face D i chord
  rw [end_eq] at hf
  exact ⟨f,hf⟩

def atStep (s : Fin C.rim.size) (j : ℕ) :=
  DiskCovering.N24.Lower.Geometry.GuardPocket.site D (startOwner D C hb s) (fanPrefix D C hb s j)

def strip (p : Position D C hb) : Finset (Fin D.m) :=
  {C.rim.vertex p.1,atStep D C hb p.1 p.2.val,atStep D C hb p.1 (p.2.val+1)}

def cap (p : Position D C hb) : Finset (Fin D.m) :=
  let i:=(owners D C hb p).1
  {D.boundary.owner i,D.boundary.owner (D.boundary.next i),D.boundary.owner (owners D C hb p).2}

def rim (i : Fin C.rim.size) : Finset (Fin D.m) :=
  {C.rim.vertex i,C.rim.vertex (finRotate C.rim.size i),C.rim.support i}

def faces :=
  (Finset.univ.image (rim D C)∪Finset.univ.image (strip D C hb))∪
    (DiskCovering.N24.Lower.B16.CapBudget.ears (physicalSpan D C hb)).image (cap D C hb)

/-- The exterior roster keeps the original centres and the true oriented
owner walk at every slot. It realizes every listed exterior face. -/
theorem actual (hr : R≤comparisonRadius) {q : Finset (Fin D.m)} (m : q∈faces D C hb) :
    ∃ f : D.Face,f.val=q := by
  rcases Finset.mem_union.mp m with common|ear
  · rcases Finset.mem_union.mp common with sso|soo
    · obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp sso
      exact ⟨C.rim.outsideFace i,C.rim.outside_vertices i⟩
    · obtain ⟨p,_,rfl⟩:=Finset.mem_image.mp soo
      have sh:=(owners_spec D C hb p).2.1
      obtain ⟨left,right⟩:=endpoints D C hb p
      rw [left,right] at sh
      have a:=node_eq D C hb hr p.1 p.2.val p.2.isLt.le
      have b:=node_eq D C hb hr p.1 (p.2.val+1) p.2.isLt
      change node D C hb p.1 p.2.castSucc = atStep D C hb p.1 p.2.val at a
      change node D C hb p.1 p.2.succ = atStep D C hb p.1 (p.2.val + 1) at b
      exact ⟨middle D C hb p,sh.trans (by rw [a,b];rfl)⟩
  · obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp ear
    exact ear_face D C hb hr p (Finset.mem_filter.mp hp).2

end
end DiskCovering.N24.Lower.B16.FanPath
