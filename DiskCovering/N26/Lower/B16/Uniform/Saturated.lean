module

public import DiskCovering.N26.Lower.B16.Uniform.Uncapped
public import DiskCovering.N26.Lower.B16.Uniform.Macro
meta import DiskCovering.N26.Lower.B16.Uniform.Uncapped
meta import DiskCovering.N26.Lower.B16.Uniform.Macro

@[expose] public section

namespace DiskCovering.N26.Lower.B16.Uniform.Residual.B16Uniform.Census.Macro
open DiskCovering.N26.Lower.Exact (workingUpper)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (length)
open DiskCovering.Geometry.UnitDiskVoronoi (unitBoundaryCells)

open DiskCovering.N26.Lower.Classification Classification.Uniform Classification.ActualCentral DiskCovering.N26.Lower.Candidate
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
open DiskCovering.Geometry.UnitDiskVoronoi.RadialBoundaryCycle DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle
open scoped Classical BigOperators

def ownerIndex (v : Site) : Anchor := ⟨v.val%16,by omega⟩
def shellIndex (v : Site) : Sector := ⟨(v.val-16)%8,by omega⟩
def asCenter (v : Site) : Center := ⟨v.val,by omega⟩

private theorem indexes : ∀ i : Sector,
    ownerIndex (odd i)=finRotate 16 (ownerIndex (even i)) ∧
    ownerIndex (even (following i))=finRotate 16 (ownerIndex (odd i)) ∧
    ownerIndex (even i)=finRotate 16 (ownerIndex (odd (preceding i))) ∧
    even (following i)≠even i ∧ shell (preceding i)≠shell i := by native_decide

noncomputable section
variable {R : ℝ} {D : RadialStrictVoronoiCover 26 R}
variable {A : Frame D.center D.rho D.boundary} {s8 : A.rim.size=8}

structure Outer (A : Frame D.center D.rho D.boundary) (s8 : A.rim.size=8) where
  arc : Anchor ≃ Fin D.B
  forward : ∀ i,arc (finRotate 16 i)=D.boundary.next (arc i)
  start : ∀ i : Sector, A.supportOwner (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous A.rim (Fin.cast s8.symm i))=
    arc (ownerIndex (even i))

variable (B : Outer A s8)
def atSector (i : Sector) := Fin.cast s8.symm i

private theorem cyc (i : Sector) :
    atSector (A:=A) (s8:=s8) (following i)=finRotate A.rim.size (atSector (A:=A) (s8:=s8) i) :=
  DiskCovering.Geometry.FiniteComplex.FiniteCyclicRecurrence.finCongr_rotate s8.symm i

private theorem prevCyc (i : Sector) :
    atSector (A:=A) (s8:=s8) (preceding i)=DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous A.rim (atSector (A:=A) (s8:=s8) i) := by
  apply (finRotate A.rim.size).injective
  rw [←cyc,DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.next_previous]
  exact congrArg (atSector (A:=A) (s8:=s8)) ((finRotate 8).apply_symm_apply i)

private theorem endOwner (i : Sector) :
    A.supportOwner (atSector (A:=A) (s8:=s8) i)=B.arc (ownerIndex (even (following i))) := by
  have hh := B.start (following i)
  rw [show Fin.cast s8.symm (following i)=_ from cyc (A:=A) (s8:=s8) i] at hh
  change A.supportOwner ((finRotate A.rim.size).symm (finRotate A.rim.size (atSector (A:=A) (s8:=s8) i)))=_ at hh
  rwa [(finRotate A.rim.size).symm_apply_apply] at hh

def val (v : Site) : Fin D.m :=
  if v.val<16 then D.boundary.owner (B.arc (ownerIndex v)) else
  A.rim.vertex (atSector (A:=A) (s8:=s8) (shellIndex v))

private theorem shell_out (i : Fin A.rim.size) : A.rim.vertex i∉unitBoundaryCells D.center :=
  mem_interiorSites.mp (originalBlock_subset A.root (Finset.mem_inter.mp (A.rim.vertex_mem i)).1)

private theorem val_inj : Function.Injective (val B) := by
  intro x y E
  by_cases hx : x.val<16 <;> by_cases hy : y.val<16
  · have h := B.arc.injective (D.boundary.owner_injective (by simpa [val,hx,hy] using E))
    apply Fin.ext
    simpa [ownerIndex,Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt hy] using congrArg Fin.val h
  · have h : D.boundary.owner (B.arc (ownerIndex x))=A.rim.vertex (atSector (A:=A) (s8:=s8) (shellIndex y)) := by simpa [val,hx,hy] using E
    exact (shell_out _ (h ▸ D.boundary.owner_boundary _)).elim
  · have h : D.boundary.owner (B.arc (ownerIndex y))=A.rim.vertex (atSector (A:=A) (s8:=s8) (shellIndex x)) := by simpa [val,hx,hy] using E.symm
    exact (shell_out _ (h ▸ D.boundary.owner_boundary _)).elim
  · have h := A.rim.vertex.injective (by simpa [val,hx,hy] using E)
    have h' := congrArg Fin.val h
    change (x.val-16)%8=(y.val-16)%8 at h'
    have := x.isLt
    have := y.isLt
    apply Fin.ext
    omega

private theorem atEven (i : Sector) : val B (even i)=D.boundary.owner (B.arc (ownerIndex (even i))) := by
  simp [val,even,show 2*i.val<16 by omega]

private theorem atOdd (i : Sector) : val B (odd i)=D.boundary.owner (B.arc (ownerIndex (odd i))) := by
  simp [val,odd,show 2*i.val+1<16 by omega]

private theorem atShell (i : Sector) : val B (shell i)=A.rim.vertex (atSector (A:=A) (s8:=s8) i) := by
  change (if 16+i.val<16 then _ else A.rim.vertex (Fin.cast s8.symm (shellIndex (shell i))))=_
  simp [shellIndex,shell,atSector,Nat.mod_eq_of_lt i.isLt]

private abbrev Remaining (A : Frame D.center D.rho D.boundary) := OwnerFace D.center ⊕ Steps A

private def toFace (A : Frame D.center D.rho D.boundary) : Remaining A → D.Face
  | .inl q => q.val
  | .inr p => A.middleFace p.1 p.2

private theorem countRemaining (full : originalBlock A.root=interiorSites D.center) (hb : D.B=16) :
    Fintype.card (Remaining A)=16 := by
  have number := A.advance_sum full
  change (∑ i,A.advance i)+Fintype.card (OwnerFace D.center)=D.B at number
  simpa [Remaining,Steps,Fintype.card_sum,Fintype.card_sigma,Fintype.card_fin,Nat.add_comm] using number.trans hb

private theorem ordinaryRemaining (full : originalBlock A.root=interiorSites D.center) (i : Fin D.B) :
    ∃ x : Remaining A, toFace A x=ordinary A i := by
  let f := ordinary A i
  have hf := ordinary_pair A i
  have own : D.boundary.owner i∈f.val := hf (by simp [DiskCovering.Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdge])
  have nxt : D.boundary.owner (D.boundary.next i)∈f.val := hf (by simp [DiskCovering.Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdge])
  have out : ¬ f.val⊆originalBlock A.root := fun h =>
    (mem_interiorSites.mp (originalBlock_subset A.root (h own))) (D.boundary.owner_boundary i)
  rcases A.exterior_cases full f out with pure|⟨j,hj⟩|⟨j,k,hk⟩
  · exact ⟨.inl ⟨f,pure⟩,rfl⟩
  · have same (w : Fin D.B) (hw : D.boundary.owner w∈f.val) : D.boundary.owner w=A.rim.support j := by
      have inter := Finset.mem_inter.mpr ⟨hw,D.boundary.owner_boundary w⟩
      rw [←hj,rim_has_one_owner A j] at inter
      exact Finset.mem_singleton.mp inter
    exact (D.boundary.neighbor_labels_ne (by have h:=D.boundary.seven_le_count A.diagram.normalized A.diagram.radius_lt_half; omega) i
      ((same i own).trans (same _ nxt).symm)).elim
  · exact ⟨.inr ⟨j,k⟩,hk⟩

private theorem ordinary_side (full : originalBlock A.root=interiorSites D.center) (i : Fin D.B) :
    ∃ x : Remaining A, (D.boundary.owner i,D.boundary.owner (D.boundary.next i))∈
      directedEdges (positiveTriangle (toFace A x)) := by
  obtain ⟨x,eq⟩ := ordinaryRemaining full i
  have h := ordinary_pair A i
  refine ⟨x,?_⟩
  rw [eq]
  exact DiskCovering.Geometry.Radial.BoundaryFaceOrientation.boundary_face_directed D.boundary A.diagram.normalized
    A.diagram.radius_lt_half i (ordinary A i) (h (by simp [DiskCovering.Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdge]))
      (h (by simp [DiskCovering.Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.boundaryEdge]))

include B in
private theorem positive (full : originalBlock A.root=interiorSites D.center) (i : Sector) :
    0<A.advance (atSector (A:=A) (s8:=s8) i) := by
  let k := atSector (A:=A) (s8:=s8) i
  by_contra! h
  have zero : A.advance k=0 := Nat.eq_zero_of_le_zero h
  have same : (0 : Fin (A.advance k+1))=Fin.last (A.advance k) := Fin.ext zero.symm
  have eq := congrArg (A.ownerAt full k) same
  have start : A.supportOwner (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous A.rim k)=B.arc (ownerIndex (even i)) := B.start i
  have finish : A.supportOwner k=B.arc (ownerIndex (even (following i))) := endOwner B i
  rw [A.ownerAt_first,A.ownerAt_last,start,finish] at eq
  have oo := congrArg Fin.val (B.arc.injective eq)
  have ie : ∀ i : Sector, ownerIndex (even i)≠ownerIndex (even (following i)) := by native_decide
  exact ie i (Fin.ext oo)

private theorem rim_sides (full : originalBlock A.root=interiorSites D.center) (i : Sector) :
    (∃ x : Remaining A,(val B (shell i),val B (even i))∈directedEdges (positiveTriangle (toFace A x))) ∧
    ∃ x : Remaining A,(val B (even (following i)),val B (shell i))∈directedEdges (positiveTriangle (toFace A x)) := by
  let k := atSector (A:=A) (s8:=s8) i
  let P := A.star k
  have hn : 0<A.advance k := positive B full i
  have turn (j : Fin (A.advance k)) :
      (A.rim.vertex k,D.boundary.owner (A.ownerAt full k j.castSucc)) ∈
        directedEdges (positiveTriangle (A.middleFace k j)) ∧
      (D.boundary.owner (A.ownerAt full k j.succ),A.rim.vertex k)∈
        directedEdges (positiveTriangle (A.middleFace k j)) := by
    let m : Fin (P.length-1) := ⟨j.val+1,by have hj := j.isLt; change j.val<(A.star k).length-3 at hj; dsimp [P]; omega⟩
    let l := A.slot k j.castSucc
    let r := A.slot k j.succ
    have dir : (A.rim.vertex k,P.vertex l)∈directedEdges (positiveTriangle (A.middleFace k j)) := P.face_direction m
    have f : (A.middleFace k j).val={A.rim.vertex k,P.vertex l,P.vertex r} := P.face_vertices m
    have v : P.vertex r∈(positiveTriangle (A.middleFace k j)).vertices := by rw [positiveTriangle_vertices,f]; simp
    have ne : P.vertex r≠P.vertex l := by
      intro z
      have h := congrArg Fin.val (P.vertex.injective z)
      change j.val+1+1=j.val+1 at h
      omega
    rw [A.ownerAt_eq,A.ownerAt_eq]
    exact ⟨dir,(DiskCovering.Geometry.UnitDiskVoronoi.VoronoiOrientedStarPath.following_edges (positiveTriangle_valid D.normalizedCover _) dir v (P.vertex_ne r) ne).2⟩
  let j0 : Fin (A.advance k) := ⟨0,hn⟩
  let jN : Fin (A.advance k) := ⟨A.advance k-1,by omega⟩
  have last : jN.succ=Fin.last (A.advance k) := by apply Fin.ext; dsimp [jN]; omega
  obtain ⟨left,_⟩ := turn j0
  obtain ⟨_,right⟩ := turn jN
  change (A.rim.vertex k,D.boundary.owner (A.ownerAt full k 0))∈_ at left
  have start : A.supportOwner (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous A.rim k)=B.arc (ownerIndex (even i)) := B.start i
  have finish : A.supportOwner k=B.arc (ownerIndex (even (following i))) := endOwner B i
  rw [A.ownerAt_first,start] at left
  rw [last,A.ownerAt_last,finish] at right
  exact ⟨⟨.inr ⟨k,j0⟩,by simpa only [atShell,atEven,toFace,k] using left⟩,
    ⟨.inr ⟨k,jN⟩,by simpa only [atShell,atEven,toFace,k] using right⟩⟩

private theorem selectSide (full : originalBlock A.root=interiorSites D.center) (m : Mark) :
    ∃ x : Remaining A,(val B (target m).1,val B (target m).2)∈directedEdges (positiveTriangle (toFace A x)) := by
  rcases m with ⟨i,j⟩
  fin_cases j
  · have h := ordinary_side full (B.arc (ownerIndex (even i)))
    rw [←B.forward,←(indexes i).1] at h
    simpa [target,atEven,atOdd] using h
  · have h := ordinary_side full (B.arc (ownerIndex (odd i)))
    rw [←B.forward,←(indexes i).2.1] at h
    simpa [target,atEven,atOdd] using h
  · exact (rim_sides B full i).2
  · exact (rim_sides B full i).1

private def actualLedger (full : originalBlock A.root=interiorSites D.center) (hb : D.B=16) :
    Ledger (D:=D) (Remaining A) where
  label := ⟨val B,val_inj B⟩
  place := toFace A
  select m := (selectSide B full m).choose
  side m := (selectSide B full m).choose_spec
  available := countRemaining full hb

def Adj (x y : Site) := VoronoiAdjacent D.center (val B x) (val B y)

private theorem incident_adj {x y : Site} (ne : x≠y) (t : D.Face) (hx : val B x∈t.val)
    (hy : val B y∈t.val) : Adj B x y :=
  ⟨(val_inj B).ne ne,t.witness,t.witness_mem D.normalizedCover.no_three_collinear _ hx,
    t.witness_mem D.normalizedCover.no_three_collinear _ hy⟩

private theorem adj_flip {x y : Site} (h : Adj B x y) : Adj B y x := by
  obtain ⟨ne,z,hz,hy⟩ := h
  exact ⟨ne.symm,z,hy,hz⟩

private theorem ends_mem (full : originalBlock A.root=interiorSites D.center) (hb : D.B=16)
    (e : Mark) :
    let H := actualLedger B full hb
    val B (target e).1∈(H.place (H.select e)).val ∧ val B (target e).2∈(H.place (H.select e)).val := by
  let H := actualLedger B full hb
  obtain ⟨_,_,u,v,_⟩ := directed_edge_owners D.normalizedCover _ (H.side e)
  exact ⟨u,v⟩

private theorem all_sides (full : originalBlock A.root=interiorSites D.center) (hb : D.B=16)
    (m : Mark) : Adj B (target m).1 (target m).2 := by
  let H := actualLedger B full hb
  have ne : ∀j : Mark,(target j).1≠(target j).2 := by native_decide
  obtain ⟨a,b⟩ := ends_mem B full hb m
  exact incident_adj B (ne m) (H.place (H.select m)) a b

/-- In each actual sector the original owner chord exists or its original
middle owner meets the actual shell site. A potential ear at a shared even
owner would erase a site already adjacent to two distinct shell sites. -/
theorem diagonal (full : originalBlock A.root=interiorSites D.center) (hb : D.B=16) (i : Sector) :
    Adj B (even i) (even (following i)) ∨ Adj B (odd i) (shell i) := by
  let H := actualLedger B full hb
  let f := H.place (H.select (i,0))
  have first : val B (even i)∈f.val ∧ val B (odd i)∈f.val := ends_mem B full hb (i,0)
  have diff : ∀j : Sector,even j≠even (following j) ∧ odd j≠shell j ∧ shell j≠even j ∧
      shell j≠odd j ∧ shell j≠odd (preceding j) := by native_decide
  have take (m : Mark) (eq : H.select (i,0)=H.select m) :
      val B (target m).1∈f.val ∧ val B (target m).2∈f.val := by
    have h := ends_mem B full hb m
    change val B (target m).1∈(H.place (H.select m)).val ∧ val B (target m).2∈(H.place (H.select m)).val at h
    rw [←eq] at h
    exact h
  rcases first_options H i with cap|fan|ear
  · exact Or.inl (incident_adj B (diff i).1 f first.1 (take (i,1) cap).2)
  · exact Or.inr (incident_adj B (diff i).2.1 f first.2 (take (i,3) fan).1)
  · let a := B.arc (ownerIndex (even i))
    let P := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiOrientedStarPath.outer D.boundary D.normalizedCover A.diagram.radius_lt_half a
    have pre : B.arc (ownerIndex (odd (preceding i)))=DiskCovering.Geometry.UnitDiskVoronoi.VoronoiBoundaryLink.prev D.boundary a := by
      apply (finRotate D.B).injective
      simp only [←(DiskCovering.N26.Lower.Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.next_eq_finRotate D.boundary),DiskCovering.Geometry.UnitDiskVoronoi.VoronoiBoundaryLink.next_prev]
      rw [←B.forward,←(indexes i).2.2.1]
    have own : val B (even i)=D.boundary.owner a := atEven B i
    have nxt : val B (odd i)=D.boundary.owner (D.boundary.next a) := by rw [atOdd,(indexes i).1,B.forward]
    have prv : val B (odd (preceding i))=D.boundary.owner (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiBoundaryLink.prev D.boundary a) := by rw [atOdd,pre]
    let t := H.place (H.select (i,3))
    have tip : val B (odd (preceding i))∈f.val := (take (preceding i,1) ear).1
    have contact : val B (shell i)∈t.val ∧ val B (even i)∈t.val := ends_mem B full hb (i,3)
    have nh : val B (shell i)≠val B (even i) := (val_inj B).ne (diff i).2.2.1
    have out := ear_only P f (own ▸ first.1) (nxt ▸ first.2) (prv ▸ tip) (val B (shell i))
      (own ▸ nh) t (own ▸ contact.2) contact.1
    rw [←nxt,←prv] at out
    exact (out.elim ((val_inj B).ne (diff i).2.2.2.1) ((val_inj B).ne (diff i).2.2.2.2)).elim

private def originals (a b c : Site) : Finset Site := {a,b,c}

private def rowsAt (cap : Bool) (i : Sector) : List (Finset Site) :=
  let a := even i
  let b := odd i
  let c := even (following i)
  let s := shell i
  let com := originals a (shell (preceding i)) s
  if cap then [com,originals a c s,originals a b c] else [com,originals a b s,originals b c s]

private theorem row_layout : ∀ m : Fin 256, mixed m.val=
    ((List.finRange 8).flatMap (fun i => rowsAt (m.val.testBit i.val) i)).map (Finset.image asCenter) := by native_decide

private theorem sector_mask : ∀ bits : Fin 8 → Bool, ∃m : Fin 256, ∀ i : Fin 8,m.val.testBit i.val=bits i := by native_decide

private theorem original_of_adj (x y z : Site) (xy : Adj B x y) (yz : Adj B y z) (zx : Adj B z x) :
    ∃t : D.Face, ∀v∈originals x y z,val B v∈t.val := by
  refine ⟨⟨{val B x,val B y,val B z},DiskCovering.Geometry.UnitDiskVoronoi.VoronoiNoSeparatingTriangle.normalized_three_cycle_mem_faces
    D.normalizedCover D.prepared.private_points xy yz zx⟩,?_⟩
  intro v hv
  simp only [originals,Finset.mem_insert,Finset.mem_singleton] at hv
  rcases hv with rfl|rfl|rfl <;> simp

private theorem sector_rows (full : originalBlock A.root=interiorSites D.center) (hb : D.B=16) (i : Sector) :
    ∀f∈rowsAt (decide (Adj B (even i) (even (following i)))) i,∃t : D.Face,∀v∈f,val B v∈t.val := by
  let k := atSector (A:=A) (s8:=s8) i
  let p := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous A.rim k
  have common : ∃t : D.Face,∀v∈originals (even i) (shell (preceding i)) (shell i),val B v∈t.val := by
    refine ⟨A.rim.outsideFace p,?_⟩
    have supp : A.rim.support p=val B (even i) := by
      have start : A.supportOwner p=B.arc (ownerIndex (even i)) := B.start i
      rw [←A.supportOwner_eq,start,atEven]
    intro v hv
    rw [A.rim.outside_vertices,show finRotate A.rim.size p=k from (finRotate _).apply_symm_apply k,supp]
    simp only [originals,Finset.mem_insert,Finset.mem_singleton] at hv
    rcases hv with rfl|rfl|rfl
    · simp
    · rw [atShell,prevCyc]; simp [p,k]
    · rw [atShell]; simp [k]
  have ab : Adj B (even i) (odd i) := all_sides B full hb (i,0)
  have bc : Adj B (odd i) (even (following i)) := all_sides B full hb (i,1)
  have cs : Adj B (even (following i)) (shell i) := all_sides B full hb (i,2)
  have sa : Adj B (shell i) (even i) := all_sides B full hb (i,3)
  by_cases chord : Adj B (even i) (even (following i))
  · intro f hf
    simp [rowsAt,chord] at hf
    rcases hf with rfl|rfl|rfl
    · exact common
    · exact original_of_adj B _ _ _ chord cs sa
    · exact original_of_adj B _ _ _ ab bc (adj_flip B chord)
  · have bs := (diagonal B full hb i).resolve_left chord
    intro f hf
    simp [rowsAt,chord] at hf
    rcases hf with rfl|rfl|rfl
    · exact common
    · exact original_of_adj B _ _ _ ab bs sa
    · exact original_of_adj B _ _ _ bc cs (adj_flip B bs)

include B in
theorem annulus_of_support (full : originalBlock A.root=interiorSites D.center) (hb : D.B=16) :
    Nonempty (Annulus A s8) := by
  let bits := fun i => decide (Adj B (even i) (even (following i)))
  obtain ⟨m,hm⟩ := sector_mask bits
  refine ⟨⟨B.arc,B.forward,m,?_⟩⟩
  intro t ht
  rw [row_layout] at ht
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp ht
  obtain ⟨i,_,hr⟩ := List.mem_flatMap.mp hf
  rw [hm i] at hr
  obtain ⟨t,hh⟩ := sector_rows B full hb i f hr
  refine ⟨t,fun v hv => ?_⟩
  obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hv
  exact hh w hw

/-- The actual two-step support pattern at each of the eight shell positions
forces the sharp candidate, including all possible configurations of true
owner caps. No outer triangulation or cap bound is prescribed. -/
theorem uniform_support_forces (D : RadialStrictVoronoiCover 26 R) (A : Frame D.center D.rho D.boundary)
    (hm : D.m=26) (hb : D.B=16) (ten : (originalBlock A.root).card=10) (s8 : A.rim.size=8)
    (two : ∀ i,A.supportOwner i=D.boundary.next^[2] (A.supportOwner (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous A.rim i)))
    (cap : R≤workingUpper) : Nonempty (CandidateMap D) := by
  have full : originalBlock A.root=interiorSites D.center := by
    have budget := (Energy.Analytic.RadialStrictVoronoiCover.boundary_add_interior D)
    change D.B+(interiorSites D.center).card=D.m at budget
    exact Finset.eq_of_subset_of_card_le (originalBlock_subset A.root) (by omega)
  obtain ⟨arc,fn,supp⟩ := support_arc D A hb s8 two
  let B : Outer A s8 := ⟨arc,fn,fun i => by
    simpa [ownerIndex,even,Nat.mod_eq_of_lt (show 2*i.val<16 by omega)] using supp i⟩
  obtain ⟨ann⟩ := annulus_of_support B full hb
  exact of_annulus ann hm hb ten cap

end
end DiskCovering.N26.Lower.B16.Uniform.Residual.B16Uniform.Census.Macro
