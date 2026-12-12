module

public import DiskCovering.N20.Lower.Classification.ActualEntrance
public import DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles

@[expose] public section

/-!
Literal transport of the whole auxiliary network.  The discrete check binds
every center, every face, every local face slot, and both anchor rods.  For a
reflection the source switch i maps to the target switch β(i+1), not β(i).
No canonical hash or count is used as an isomorphism proof.

The real radius is preserved.  Angle-domain inclusion is not asserted here;
the forest checker must additionally verify its actual difference constraints.
-/

namespace DiskCovering.N20.Lower.Classification.LiteralTransport
open Geometry.Basic (Rotation sqNorm)

open Geometry.UnitDiskVoronoi

/-- A complete face table with its explicitly labelled boundary owners. -/
structure Network (m B F : ℕ) where
  owner : Fin B → Fin m
  face : Fin F → Fin 3 → Fin m

/-- All fields are finite discrete maps.  Bijectivity is checked, not stored
as an unproved logical field. -/
structure Certificate (m B F : ℕ) where
  center : Fin m → Fin m
  owner : Fin B → Fin B
  face : Fin F → Fin F
  slot : Fin F → Fin 3 → Fin 3
  reflected : Bool

def imageCount {n : ℕ} (f : Fin n → Fin n) : ℕ :=
  (Finset.univ.image f).card

theorem bijective_of_imageCount {n : ℕ} (f : Fin n → Fin n)
    (hc : imageCount f = n) : Function.Bijective f := by
  have hcard : (Finset.univ.image f).card = (Finset.univ : Finset (Fin n)).card := by
    simpa only [imageCount, Finset.card_univ, Fintype.card_fin] using hc
  have hi : Function.Injective f := by
    intro a b hab
    exact (Finset.card_image_iff.mp hcard) (Finset.mem_univ a) (Finset.mem_univ b) hab
  exact ⟨hi, Finite.injective_iff_surjective.mp hi⟩

def check {m B F : ℕ} (S T : Network m B F) (c : Certificate m B F) : Bool :=
  decide (imageCount c.center = m ∧ imageCount c.owner = B ∧
    imageCount c.face = F ∧ (∀ f, imageCount (c.slot f) = 3) ∧
    (∀ i, c.center (S.owner i) = T.owner (c.owner i)) ∧
    (∀ f j, c.center (S.face f j) = T.face (c.face f) (c.slot f j)) ∧
    (∀ i, if c.reflected then
      c.owner (finRotate B i) = (finRotate B).symm (c.owner i)
      else c.owner (finRotate B i) = finRotate B (c.owner i)))

structure Binding {m B F : ℕ} (S T : Network m B F) where
  center : Fin m ≃ Fin m
  owner : Fin B ≃ Fin B
  face : Fin F ≃ Fin F
  slot : Fin F → (Fin 3 ≃ Fin 3)
  reflected : Bool
  owner_binding : ∀ i, center (S.owner i) = T.owner (owner i)
  face_binding : ∀ f j, center (S.face f j) = T.face (face f) (slot f j)
  cycle_binding : ∀ i, if reflected then
    owner (finRotate B i) = (finRotate B).symm (owner i)
    else owner (finRotate B i) = finRotate B (owner i)

noncomputable def sound {m B F : ℕ} {S T : Network m B F} (c : Certificate m B F)
    (hc : check S T c = true) : Binding S T := by
  unfold check at hc
  obtain ⟨hcenter,howner,hface,hslot,hob,hfb,hcycle⟩ := of_decide_eq_true hc
  exact ⟨Equiv.ofBijective c.center (bijective_of_imageCount _ hcenter),
    Equiv.ofBijective c.owner (bijective_of_imageCount _ howner),
    Equiv.ofBijective c.face (bijective_of_imageCount _ hface),
    fun f => Equiv.ofBijective (c.slot f) (bijective_of_imageCount _ (hslot f)),
    c.reflected,hob,hfb,hcycle⟩

/-- The anchor map is forced by the ordered endpoints of each switch. -/
def Binding.anchor {m B F : ℕ} {S T : Network m B F} (e : Binding S T) :
    Fin B ≃ Fin B :=
  if e.reflected then (finRotate B).trans e.owner else e.owner

theorem Binding.anchor_of_forward {m B F : ℕ} {S T : Network m B F}
    (e : Binding S T) (he : e.reflected = false) (i : Fin B) :
    e.anchor i = e.owner i := by simp [Binding.anchor,he]

theorem Binding.anchor_of_reflected {m B F : ℕ} {S T : Network m B F}
    (e : Binding S T) (he : e.reflected = true) (i : Fin B) :
    e.anchor i = e.owner (finRotate B i) := by simp [Binding.anchor,he]

theorem Binding.next_anchor_forward {m B F : ℕ} {S T : Network m B F}
    (e : Binding S T) (he : e.reflected = false) (i : Fin B) :
    finRotate B (e.anchor i) = e.owner (finRotate B i) := by
  rw [e.anchor_of_forward he]
  have h : e.owner (finRotate B i) = finRotate B (e.owner i) := by
    simpa [he] using e.cycle_binding i
  exact h.symm

theorem Binding.next_anchor_reflected {m B F : ℕ} {S T : Network m B F}
    (e : Binding S T) (he : e.reflected = true) (i : Fin B) :
    finRotate B (e.anchor i) = e.owner i := by
  rw [e.anchor_of_reflected he]
  have h : e.owner (finRotate B i) = (finRotate B).symm (e.owner i) := by
    simpa [he] using e.cycle_binding i
  rw [h,Equiv.apply_symm_apply]

/-- This is real geometric data, deliberately separate from the certificate. -/
structure Realization {m B F : ℕ} (G : Network m B F) (r : ℝ) where
  center : Fin m → Point
  anchor : Fin B → Point
  witness : Fin F → Point
  unit_anchor : ∀ i, sqNorm (anchor i) = 1
  left_rod : ∀ i, sqDist (anchor i) (center (G.owner i)) ≤ r^2
  right_rod : ∀ i, sqDist (anchor i) (center (G.owner (finRotate B i))) ≤ r^2
  face_rod : ∀ f j, sqDist (witness f) (center (G.face f j)) ≤ r^2

namespace Binding

variable {m B F : ℕ} {S T : Network m B F} (e : Binding S T)

noncomputable def transport {r : ℝ} (x : Realization S r) : Realization T r where
  center := fun j => x.center (e.center.symm j)
  anchor := fun j => x.anchor (e.anchor.symm j)
  witness := fun f => x.witness (e.face.symm f)
  unit_anchor := fun j => x.unit_anchor _
  left_rod := by
    intro j
    let i := e.anchor.symm j
    have hij : e.anchor i = j := e.anchor.apply_symm_apply j
    change sqDist (x.anchor i) (x.center (e.center.symm (T.owner j))) ≤ r^2
    cases he : e.reflected with
    | false =>
      have ho : e.center (S.owner i) = T.owner j := by
        rw [e.owner_binding]
        congr 1
        exact (e.anchor_of_forward he i).symm.trans hij
      rw [← ho,Equiv.symm_apply_apply]
      exact x.left_rod i
    | true =>
      have ho : e.center (S.owner (finRotate B i)) = T.owner j := by
        rw [e.owner_binding]
        congr 1
        exact (e.anchor_of_reflected he i).symm.trans hij
      rw [← ho,Equiv.symm_apply_apply]
      exact x.right_rod i
  right_rod := by
    intro j
    let i := e.anchor.symm j
    have hij : e.anchor i = j := e.anchor.apply_symm_apply j
    change sqDist (x.anchor i)
      (x.center (e.center.symm (T.owner (finRotate B j)))) ≤ r^2
    cases he : e.reflected with
    | false =>
      have ho : e.center (S.owner (finRotate B i)) = T.owner (finRotate B j) := by
        rw [e.owner_binding]
        congr 1
        exact (e.next_anchor_forward he i).symm.trans (congrArg (finRotate B) hij)
      rw [← ho,Equiv.symm_apply_apply]
      exact x.right_rod i
    | true =>
      have ho : e.center (S.owner i) = T.owner (finRotate B j) := by
        rw [e.owner_binding]
        congr 1
        exact (e.next_anchor_reflected he i).symm.trans (congrArg (finRotate B) hij)
      rw [← ho,Equiv.symm_apply_apply]
      exact x.left_rod i
  face_rod := by
    intro f j
    let g := e.face.symm f
    let k := (e.slot g).symm j
    have hg : e.face g = f := e.face.apply_symm_apply f
    have hk : e.slot g k = j := (e.slot g).apply_symm_apply j
    have hface : e.center (S.face g k) = T.face f j := by
      rw [e.face_binding,hg,hk]
    change sqDist (x.witness g) (x.center (e.center.symm (T.face f j))) ≤ r^2
    rw [← hface,Equiv.symm_apply_apply]
    exact x.face_rod g k

/-- Transport preserves the same covering construction whenever the network
comes with one; it does not create a covering from rods alone. -/
theorem transport_covers {r : ℝ} (x : Realization S r)
    (hx : covers m x.center r) : covers m (e.transport x).center r := by
  refine ⟨hx.1,?_⟩
  intro p hp
  obtain ⟨i,hi⟩ := hx.2 p hp
  exact ⟨e.center i,by simpa [transport] using hi⟩

end Binding

noncomputable def Realization.rotate {m B F : ℕ} {G : Network m B F} {r : ℝ}
    (x : Realization G r) (q : Rotation) : Realization G r where
  center := fun i => q.apply (x.center i)
  anchor := fun i => q.apply (x.anchor i)
  witness := fun f => q.apply (x.witness f)
  unit_anchor := by intro i; rw [q.sqNorm_apply,x.unit_anchor]
  left_rod := by intro i; rw [q.sqDist_apply]; exact x.left_rod i
  right_rod := by intro i; rw [q.sqDist_apply]; exact x.right_rod i
  face_rod := by intro f j; rw [q.sqDist_apply]; exact x.face_rod f j

def mirror (p : Point) : Point := (p.1,-p.2)

theorem mirror_sqNorm (p : Point) : sqNorm (mirror p) = sqNorm p := by
  simp [mirror,sqNorm]

theorem mirror_sqDist (p q : Point) : sqDist (mirror p) (mirror q) = sqDist p q := by
  dsimp [mirror,sqDist]
  ring

theorem mirror_boundaryPoint (u : ℝ) : mirror (boundaryPoint u) = boundaryPoint (-u) := by
  ext <;> simp [mirror,boundaryPoint,Real.cos_neg,Real.sin_neg,mul_neg]

noncomputable def Realization.reflect {m B F : ℕ} {G : Network m B F} {r : ℝ}
    (x : Realization G r) : Realization G r where
  center := fun i => mirror (x.center i)
  anchor := fun i => mirror (x.anchor i)
  witness := fun f => mirror (x.witness f)
  unit_anchor := by intro i; rw [mirror_sqNorm,x.unit_anchor]
  left_rod := by intro i; rw [mirror_sqDist]; exact x.left_rod i
  right_rod := by intro i; rw [mirror_sqDist]; exact x.right_rod i
  face_rod := by intro f j; rw [mirror_sqDist]; exact x.face_rod f j

namespace Actual

noncomputable section

variable {R : ℝ} (D : DiskCovering.N20.Lower.Classification.Data R)

def faceIndex : Fin D.prepared.toPreparedCover.faces.card → D.Face :=
  D.prepared.toPreparedCover.faces.equivFin.symm

theorem faceIndex_bijective : Function.Bijective (faceIndex D) :=
  D.prepared.toPreparedCover.faces.equivFin.symm.bijective

def network : Network D.prepared.m D.cycle.count D.prepared.toPreparedCover.faces.card :=
  ⟨D.cycle.owner,fun f j => (faceIndex D f).labels j⟩

theorem cycle_next_eq (i : Fin D.cycle.count) :
    finRotate D.cycle.count i = D.cycle.next i := by
  apply Fin.ext
  rw [Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val]
  rfl

/-- This realization is obtained from all actual Voronoi faces.  It is not
an arbitrary certificate record populated with desired rod inequalities. -/
def realization : Realization (network D) D.workingRadius where
  center := D.prepared.center
  anchor := D.anchor
  witness := fun f => D.faceWitness (faceIndex D f)
  unit_anchor := D.anchor_unit
  left_rod := fun i => (D.anchor_rods i).1
  right_rod := by
    intro i
    change sqDist (D.anchor i)
      (D.prepared.center (D.cycle.owner (finRotate D.cycle.count i))) ≤ D.workingRadius^2
    rw [cycle_next_eq]
    exact (D.anchor_rods i).2
  face_rod := fun f j => D.faceWitness_rods (faceIndex D f) ((faceIndex D f).labels_mem j)

theorem realization_covers : covers D.prepared.m (realization D).center D.workingRadius :=
  D.prepared.cover

end
end Actual
end DiskCovering.N20.Lower.Classification.LiteralTransport
