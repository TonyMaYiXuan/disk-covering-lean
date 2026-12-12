module

public import DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineFan

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Leaves.K9.LeafNinePendant
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.ShortCaps Classification.ShortSeparator Classification.B17Profile.Outer.SeventeenProfile
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineRoles DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineFan
open scoped Classical
noncomputable section

variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
variable {p x : Fin D.m} (L : PhysicalLeaf D p x) (V : Roles D (p:=p) (x:=x))

def base (s : ℕ) := path D V.a (V.l+s)
def port (s : ℕ) := D.boundary.owner (base D V s)
theorem succ (s : ℕ) : base D V (s+1)=N D (base D V s):=by
  unfold base;rw [←Nat.add_assoc,path_step]

include L in
private theorem apart (s : ℕ) : p≠port D V s:=fun eq=>
  (Finset.mem_sdiff.mp L.parent_mem).2 (eq ▸ D.boundary.owner_boundary _)

private theorem missing (hb : D.B=17) (i : ℕ) (lo : 0 < i) (hi : i<V.q) :
    ¬VoronoiAdjacent D.center p (port D V i) := by
  intro h
  obtain ⟨s,sl,eq,side⟩:=(V.parentAt _).mp h
  have short:=V.small
  have inj:=path_injOn D V.a (k:=17) (by omega)
  have e : s=V.l+i:=inj (Finset.mem_range.mpr (by omega)) (Finset.mem_range.mpr (by omega)) eq
  omega

theorem separate (hb : D.B=17) {i j : ℕ} (i3 : i≤3) (j3 : j≤3) (ne : i≠j) :
    port D V i≠port D V j := by
  intro eq
  have small:=V.small
  have same:=path_injOn D V.a (k:=17) (by omega)
    (Finset.mem_range.mpr (show V.l+i<17 by omega)) (Finset.mem_range.mpr (show V.l+j<17 by omega))
    (D.boundary.owner_injective eq)
  omega

abbrev Single (s : ℕ) := Nonempty (Cell D (port D V s) (port D V (s+1)) x)
abbrev Cut (s : ℕ) := Nonempty (Cell D (port D V s) (port D V (s+1)) (port D V (s+2))) ∧
  Nonempty (Cell D (port D V s) (port D V (s+2)) x)

include L in
private theorem one (s : ℕ) (a : port D V s∈neighbors D.center x)
    (b : port D V (s+1)∈neighbors D.center x) : Single D V s := by
  have step : port D V (s+1)=O D (N D (base D V s)):=congrArg D.boundary.owner (succ D V s)
  change Nonempty (Cell D (port D V s) (port D V (s+1)) x)
  rw [step] at b ⊢
  exact DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineFan.unit D L.leaf_mem _ (mem_neighbors.mp a) (mem_neighbors.mp b)

include L in
private theorem cut (hb : D.B=17) (s : ℕ) {g : D.Face} (fl : g.val={x,port D V s,port D V (s+2)}) :
    Cut D V s := by
  have next : port D V (s+1)=O D (N D (base D V s)):=congrArg D.boundary.owner (succ D V s)
  have second : port D V (s+2)=O D (N D (N D (base D V s))):=by
    unfold port;rw [show s+2=(s+1)+1 by omega,succ,succ]
  change Nonempty (Cell D _ _ _) ∧ Nonempty (Cell D _ _ _)
  rw [next,second]
  apply DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineFan.marked D L.leaf_mem (i:=base D V s) (g:=g) _ hb
  rw [fl,second];ext z;simp [port,or_comm,or_left_comm]

include L in
/-- Each of the four possible neighbor configurations supplies all actual ordinary faces and
both constituent faces of any two-step ear in the same oriented owner coordinates. -/
theorem priced_faces (hb : D.B=17) :
    (V.q=2 ∧ (neighbors D.center x).card=4 ∧ Single D V 0 ∧ Single D V 1) ∨
    (V.q=3 ∧ (neighbors D.center x).card=5 ∧ Single D V 0 ∧ Single D V 1 ∧ Single D V 2) ∨
    (V.q=3 ∧ (neighbors D.center x).card=4 ∧ Single D V 0 ∧ Cut D V 1) ∨
    (V.q=3 ∧ (neighbors D.center x).card=4 ∧ Cut D V 0 ∧ Single D V 2) := by
  let O:=port D V
  let nbr:=neighbors D.center x
  have po (j : ℕ) : p≠O j:=apart D L V j
  have ab:=separate D V hb (i:=0) (j:=1) (by decide) (by decide) (by decide)
  have ac:=separate D V hb (i:=0) (j:=2) (by decide) (by decide) (by decide)
  have ad:=separate D V hb (i:=0) (j:=3) (by decide) (by decide) (by decide)
  have bc:=separate D V hb (i:=1) (j:=2) (by decide) (by decide) (by decide)
  have bd:=separate D V hb (i:=1) (j:=3) (by decide) (by decide) (by decide)
  have cd:=separate D V hb (i:=2) (j:=3) (by decide) (by decide) (by decide)
  change O 0≠O 1 at ab
  change O 0≠O 2 at ac
  change O 0≠O 3 at ad
  change O 1≠O 2 at bc
  change O 1≠O 3 at bd
  change O 2≠O 3 at cd
  rcases V.leafNeighbors D L with ⟨q,group⟩|⟨q,g|g|g⟩
  · change nbr={p,O 0,O 1,O 2} at group
    have mem (s : ℕ) (h : s=0 ∨ s=1 ∨ s=2) : O s∈nbr:=by
      rw [group]
      rcases h with rfl|rfl|rfl <;> simp [O,port,base]
    exact Or.inl ⟨q,by change nbr.card=4;rw [group];simp [po,ab,ac,bc],one D L V 0 (mem _ (by decide)) (mem _ (by decide)),one D L V 1
      (mem _ (by decide)) (mem _ (by decide))⟩
  · change nbr={p,O 0,O 1,O 2,O 3} at g
    have mem (s : ℕ) (h : s=0 ∨ s=1 ∨ s=2 ∨ s=3) : O s∈nbr:=by
      rw [g]
      rcases h with rfl|rfl|rfl|rfl <;> simp [O,port,base]
    exact Or.inr (Or.inl ⟨q,by change nbr.card=5;rw [g];simp [po,ab,ac,ad,bc,bd,cd],one D L V 0 (mem _ (by decide)) (mem _ (by decide)),
      one D L V 1 (mem _ (by decide)) (mem _ (by decide)),one D L V 2 (mem _ (by decide)) (mem _ (by decide))⟩)
  · change nbr={p,O 0,O 1,O 3} at g
    have m0 : O 0∈nbr:=by rw [g];simp
    have m1 : O 1∈nbr:=by rw [g];simp
    obtain ⟨F⟩:=one D L V 0 m0 m1
    have group : nbr={p,O 3,O 1,O 0}:=by rw [g];ext z;simp [or_comm,or_assoc]
    have labels : F.face.val={x,O 1,O 0}:=by rw [F.labels];ext z;simp [O,or_comm,or_left_comm]
    obtain ⟨H,eq⟩:=gap D L group (mem_neighbors.mp m1) (missing D V hb 1 (by decide) (by omega))
      (apart D L V _) F.face labels
    exact Or.inr (Or.inr (Or.inl ⟨q,by change nbr.card=4;rw [g];simp [po,ab,ad,bd],⟨F⟩,cut D L V hb 1 eq⟩))
  · change nbr={p,O 0,O 2,O 3} at g
    have m2 : O 2∈nbr:=by rw [g];simp
    have m3 : O 3∈nbr:=by rw [g];simp
    obtain ⟨F⟩:=one D L V 2 m2 m3
    have labels : F.face.val={x,O 2,O 3}:=by rw [F.labels];ext z;simp [O,or_comm,or_left_comm]
    obtain ⟨H,eq⟩:=gap D L g (mem_neighbors.mp m2) (missing D V hb 2 (by decide) (by omega))
      (apart D L V _) F.face labels
    have flip : H.val={x,O 0,O 2}:=by rw [eq];ext z;simp [or_comm]
    exact Or.inr (Or.inr (Or.inr ⟨q,by change nbr.card=4;rw [g];simp [po,ac,ad,cd],cut D L V hb 0 flip,⟨F⟩⟩))

include L in
theorem faces (hb : D.B=17) :
    (V.q=2 ∧ Single D V 0 ∧ Single D V 1) ∨
    (V.q=3 ∧ Single D V 0 ∧ Single D V 1 ∧ Single D V 2) ∨
    (V.q=3 ∧ Single D V 0 ∧ Cut D V 1) ∨
    (V.q=3 ∧ Cut D V 0 ∧ Single D V 2) := by
  rcases priced_faces D L V hb with ⟨q,_,h⟩|⟨q,_,h⟩|⟨q,_,h⟩|⟨q,_,h⟩
  · exact Or.inl ⟨q,h⟩
  · exact Or.inr (Or.inl ⟨q,h⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨q,h⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨q,h⟩))

end
end DiskCovering.N30.Lower.B17.Leaves.K9.LeafNinePendant
