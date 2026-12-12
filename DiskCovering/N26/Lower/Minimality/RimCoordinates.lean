module

public import DiskCovering.N26.Lower.Minimality.FullRim
public import DiskCovering.Geometry.FiniteComplex.FiniteCyclicRecurrence

@[expose] public section

namespace DiskCovering.N26.Lower.Minimality.FullRim

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.RadialBoundaryCycle DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Classification.ActualCentral
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles DiskCovering.Geometry.Rod.FiniteDirectedCycles DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
open scoped BigOperators Classical
noncomputable section

variable {n : ℕ} {d : Fin n → Point} {σ : ℝ} {C : BoundaryCycle d} (A : Frame d σ C)

def sector (start : Fin A.rim.size) (j : ℕ) : Fin A.rim.size := (finRotate A.rim.size)^[j] start

def prefixN (start : Fin A.rim.size) (j : ℕ) : ℕ := ∑ t∈Finset.range j,A.advance (sector A start t)

private theorem sector_succ (start : Fin A.rim.size) (j : ℕ) :
    sector A start (j+1)=finRotate A.rim.size (sector A start j) := Function.iterate_succ_apply' _ _ _

private theorem next_iter_nat (i : Fin C.count) (k : ℕ) :
    C.next^[k] i = (finRotate C.count)^[k] i := by
  rw [show C.next=finRotate C.count by funext v; exact (DiskCovering.N26.Lower.Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.next_eq_finRotate C) v]

def ownerArc {m : ℕ} {c : Fin m → Point} (B : BoundaryCycle c) (hb : B.count=14)
    (first : Fin B.count) : Fin 14 ≃ Fin B.count :=
  (finCongr hb.symm).trans (Equiv.ofBijective (rotateAt first) (rotateAt_bijective first))

theorem ownerArc_at {m : ℕ} {c : Fin m → Point} (B : BoundaryCycle c) (hb : B.count=14)
    (first : Fin B.count) (i : Fin 14) : ownerArc B hb first i=B.next^[i.val] first := by
  rw [next_iter_nat]
  rfl

theorem ownerArc_next {m : ℕ} {c : Fin m → Point} (B : BoundaryCycle c) (hb : B.count=14)
    (first : Fin B.count) (i : Fin 14) :
    ownerArc B hb first (finRotate 14 i)=B.next (ownerArc B hb first i) := by
  change rotateAt first (finCongr hb.symm (finRotate 14 i))=
    B.next (rotateAt first (finCongr hb.symm i))
  rw [DiskCovering.Geometry.FiniteComplex.FiniteCyclicRecurrence.finCongr_rotate,rotateAt_next,(DiskCovering.N26.Lower.Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.next_eq_finRotate B)]

theorem ownerArc_mod {m : ℕ} {c : Fin m → Point} (B : BoundaryCycle c) (hb : B.count=14)
    (first : Fin B.count) (t : ℕ) :
    ownerArc B hb first (⟨t%14,Nat.mod_lt _ (by decide)⟩ : Fin 14)=B.next^[t] first := by
  rw [ownerArc_at,next_iter_nat,next_iter_nat]
  apply Fin.ext
  rw [finRotate_iterate_val,finRotate_iterate_val]
  change (first.val+t%14)%B.count=(first.val+t)%B.count
  rw [show t%14=t%B.count from congrArg (t % ·) hb.symm,Nat.add_mod_mod]

/-- The first owner at each genuine shell fan is reached by all preceding
actual advances, starting at any original shell index and crossing any seam. -/
theorem cumulative_first (full : originalBlock A.root=interiorSites d) (ho : IsEmpty (OwnerFace d))
    (start : Fin A.rim.size) (j : ℕ) :
    A.ownerAt full (sector A start j) 0=C.next^[prefixN A start j] (A.ownerAt full start 0) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    let i := sector A start j
    have next : DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous A.rim (finRotate A.rim.size i)=i :=
      (finRotate A.rim.size).symm_apply_apply i
    have he := A.support_advance full ho i
    have hstart := A.ownerAt_first full i
    have eq : A.ownerAt full (finRotate A.rim.size i) 0=C.next^[A.advance i] (A.ownerAt full i 0) := by
      rw [A.ownerAt_first full (finRotate _ i),next,hstart,he]
    have sum_succ : prefixN A start (j+1)=A.advance i+prefixN A start j := by
      unfold prefixN
      rw [Finset.sum_range_succ]
      exact Nat.add_comm _ _
    rw [sector_succ,eq,ih,sum_succ,Function.iterate_add_apply]

theorem cumulative_owner (full : originalBlock A.root=interiorSites d) (ho : IsEmpty (OwnerFace d))
    (start : Fin A.rim.size) (j : ℕ) (v : Fin (A.advance (sector A start j)+1)) :
    A.ownerAt full (sector A start j) v=
      C.next^[prefixN A start j+v.val] (A.ownerAt full start 0) := by
  rw [A.ownerAt_iterate full ho, ←A.ownerAt_first full (sector A start j), cumulative_first A full ho]
  rw [show prefixN A start j + v.val = v.val + prefixN A start j from Nat.add_comm _ _,
    Function.iterate_add_apply]

theorem support_address (full : originalBlock A.root=interiorSites d) (ho : IsEmpty (OwnerFace d))
    (hb : C.count=14) (start : Fin A.rim.size) (j : ℕ) :
    A.supportOwner (sector A start j)=ownerArc C hb (A.ownerAt full start 0)
      ⟨(prefixN A start (j+1))%14,Nat.mod_lt _ (by decide)⟩ := by
  rw [ownerArc_mod,←A.ownerAt_last full]
  have he := cumulative_owner A full ho start j (Fin.last (A.advance (sector A start j)))
  simpa [prefixN,Finset.sum_range_succ] using he

/-- Canonical labels for an original positively oriented ordinary triangle in
any rotated fan, including unsigned indices that cross the owner seam. -/
theorem ordinary_address (full : originalBlock A.root=interiorSites d) (ho : IsEmpty (OwnerFace d))
    (hb : C.count=14) (start : Fin A.rim.size) (j : ℕ) (u : Fin (A.advance (sector A start j))) :
    let a := fun t : ℕ => C.owner (ownerArc C hb (A.ownerAt full start 0) ⟨t%14,Nat.mod_lt _ (by decide)⟩)
    let f := A.middleFace (sector A start j) u
    let index := prefixN A start j+u.val
    f.val={a index,a (index+1),A.rim.vertex (sector A start j)} ∧
      (a index,a (index+1))∈directedEdges (positiveTriangle f) := by
  have face := middle_triangle A full ho (sector A start j) u
  dsimp only at face ⊢
  rw [cumulative_owner A full ho start j u.castSucc,cumulative_owner A full ho start j u.succ] at face
  simp only [ownerArc_mod,Fin.val_castSucc,Fin.val_succ,Nat.add_assoc] at face ⊢
  exact face

/-- In a genuine full ring, step t>0 uses the actual OII face on the
preceding shell edge. The F_k wrap is the same face on the original seam. -/
theorem join_address (full : originalBlock A.root=interiorSites d) (ho : IsEmpty (OwnerFace d))
    (hb : C.count=14) (start : Fin A.rim.size) (j : ℕ) :
    let s := A.rim.vertex (sector A start j)
    let e := A.rim.vertex (sector A start (j+1))
    let a := C.owner (ownerArc C hb (A.ownerAt full start 0)
      ⟨prefixN A start (j+1)%14,Nat.mod_lt _ (by decide)⟩)
    let f := A.rim.outsideFace (sector A start j)
    f.val={a,e,s} ∧ (e,s)∈directedEdges (positiveTriangle f) := by
  simpa only [sector_succ,←support_address A full ho hb start j] using
    join_triangle A (sector A start j)

end
end DiskCovering.N26.Lower.Minimality.FullRim
