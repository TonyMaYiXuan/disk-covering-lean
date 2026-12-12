module

public import DiskCovering.N30.Lower.B17.Leaves.K9.LeafNinePendant

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineSides
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.UnitDiskVoronoi (unitBoundaryCells)
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.ShortCaps Classification.ShortSeparator Classification.B17Profile.Outer.SeventeenProfile
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineRoles DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineFan DiskCovering.N30.Lower.B17.Leaves.K9.LeafNinePendant
open scoped Classical
noncomputable section
variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) {p x : Fin D.m}
variable (L : PhysicalLeaf D p x) (V : Roles D (p:=p) (x:=x))

abbrev EdgeIn (f : D.Face) (a b : Fin D.m) := (a,b)∈directedEdges (positiveTriangle f)

include L in
/-- The two local mixed SOOs incident to the ends of the leaf arc. Each has an owner on each
end of its OO side, including when that side spans a skipped pure ear. -/
theorem ends (hb : D.B=17) :
    (∃(b : Fin D.m) (f : D.Face),b≠port D V 0 ∧ b∈unitBoundaryCells D.center ∧
      f.val={port D V 0,b,x} ∧ EdgeIn D f x (port D V 0)) ∧
    (∃(a : Fin D.m) (f : D.Face),a≠port D V V.q ∧ a∈unitBoundaryCells D.center ∧
      f.val={a,port D V V.q,x} ∧ EdgeIn D f (port D V V.q) x) := by
  have sep (k : ℕ) : x≠port D V k:=fun e=>(Finset.mem_sdiff.mp L.leaf_mem).2 (e ▸ D.boundary.owner_boundary _)
  have first {k : ℕ} (pos : 0<k) (lim : k≤3) (C : Cell D (port D V 0) (port D V k) x) :
      ∃(b : Fin D.m) (f : D.Face),b≠port D V 0 ∧ b∈unitBoundaryCells D.center ∧
        f.val={port D V 0,b,x} ∧ EdgeIn D f x (port D V 0):=by
    exact ⟨_,C.face,separate D V hb lim (by decide) (Nat.ne_of_gt pos),D.boundary.owner_boundary _,C.labels,
      (turn D C.oriented (by rw [C.labels];simp) (sep _) (sep _)).2⟩
  have last {k : ℕ} (lt : k<V.q) (C : Cell D (port D V k) (port D V V.q) x) :
      ∃(a : Fin D.m) (f : D.Face),a≠port D V V.q ∧ a∈unitBoundaryCells D.center ∧
        f.val={a,port D V V.q,x} ∧ EdgeIn D f (port D V V.q) x:=by
    have q:=V.leafSpan
    exact ⟨_,C.face,separate D V hb (by omega) (by omega) (Nat.ne_of_lt lt),D.boundary.owner_boundary _,C.labels,
      (turn D C.oriented (by rw [C.labels];simp) (sep _) (sep _)).1⟩
  rcases DiskCovering.N30.Lower.B17.Leaves.K9.LeafNinePendant.faces D L V hb with ⟨q,⟨a⟩,⟨b⟩⟩|⟨q,⟨a⟩,_,⟨b⟩⟩|⟨q,⟨a⟩,_,⟨b⟩⟩|⟨q,⟨_,⟨a⟩⟩,⟨b⟩⟩
  · exact ⟨first (k:=1) (by decide) (by decide) a,last (k:=1) (by omega) (q.symm ▸ b)⟩
  · exact ⟨first (k:=1) (by decide) (by decide) a,last (k:=2) (by omega) (q.symm ▸ b)⟩
  · exact ⟨first (k:=1) (by decide) (by decide) a,last (k:=1) (by omega) (q.symm ▸ b)⟩
  · exact ⟨first (k:=2) (by decide) (by decide) a,last (k:=2) (by omega) (q.symm ▸ b)⟩

include L in
theorem wedges (hb : D.B=17) :
    (∃f : D.Face,f.val={p,x,port D V 0} ∧ EdgeIn D f p (port D V 0)) ∧
    (∃g : D.Face,g.val={p,x,port D V V.q} ∧ EdgeIn D g (port D V V.q) p) := by
  obtain ⟨⟨b,a,bne,bo,al,xa⟩,⟨c,d,cne,co,dl,dx⟩⟩:=ends D L V hb
  obtain ⟨f,g,_,left,right⟩:=V.bridgeFaces
  change f.val={p,x,port D V 0} at left
  change g.val={p,x,port D V V.q} at right
  have np (y : Fin D.m) (hy : y∈unitBoundaryCells D.center) : y≠p:=
    fun e=>(Finset.mem_sdiff.mp L.parent_mem).2 (e ▸ hy)
  have nx (y : Fin D.m) (hy : y∈unitBoundaryCells D.center) : y≠x:=
    fun e=>(Finset.mem_sdiff.mp L.leaf_mem).2 (e ▸ hy)
  have af : a≠f:=by
    intro e
    have h : b∈f.val:=by rw [←e,al];simp
    simp [left,np b bo,nx b bo,bne] at h
  have dg : d≠g:=by
    intro e
    have h : c∈g.val:=by rw [←e,dl];simp
    simp [right,np c co,nx c co,cne] at h
  have first:=opposite D af xa (by rw [left];simp) (by rw [left];simp)
  have last:=opposite D dg dx (by rw [right];simp) (by rw [right];simp)
  exact ⟨⟨f,left,(turn D first (by rw [left];simp) (np _ (D.boundary.owner_boundary _)).symm L.spoke.1).2⟩,
    ⟨g,right,(turn D last (by rw [right];simp) L.spoke.1 (np _ (D.boundary.owner_boundary _)).symm).1⟩⟩

end
end DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineSides
