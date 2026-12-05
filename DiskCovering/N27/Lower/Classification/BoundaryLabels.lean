module

public import DiskCovering.N27.Lower.Classification.CompleteBoundary
public import DiskCovering.N27.Lower.Classification.SupportReindex

@[expose] public section

/-! Cardinality-indexed transport of the complete actual boundary. The
owner and shell labels are transported by two fixed bijections. Faces
retain their actual witnesses, and the complete center map is injective.
No cyclic order property of the support sequence is supplied or assumed. -/
namespace DiskCovering.N27.Classification.BoundaryLabels

open UnitDiskVoronoi TwoLayerBoundaryCount CentralPatchBoundary ShortPaths
open scoped Classical
noncomputable section

variable {R : ℝ} (C : ActualCompetitor R) {b k : ℕ}

def ownerLabel (i : Fin b) : Fin (b + k) := i.castAdd k
def shellLabel (j : Fin k) : Fin (b + k) := Fin.natAdd b j

theorem ownerCount (hB : C.owners.card = b) : C.ownerCycle.count = b :=
  C.ownerCycle_count.trans hB

theorem shellCount (hk : C.interfaceShell.card = k) : C.actualBoundary.size = k :=
  C.actualBoundary_size.trans hk

def ownerIndex (hB : C.owners.card = b) (i : Fin b) : Fin C.ownerCycle.count :=
  Fin.cast (ownerCount C hB).symm i

def shellEquiv (hk : C.interfaceShell.card = k) : Fin k ≃ Fin C.actualBoundary.size :=
  finCongr (shellCount C hk).symm

def ownerEquiv (hB : C.owners.card = b) : Fin C.owners.card ≃ Fin b :=
  C.ownerCycleEquiv.symm.trans (finCongr (ownerCount C hB))

theorem ownerIndex_rotate (hB : C.owners.card = b) (i : Fin b) :
    C.ownerCycle.next (ownerIndex C hB i) = ownerIndex C hB (finRotate b i) := by
  rw [C.ownerNext_eq_rotate]
  apply Fin.ext
  rw [FiniteDirectedCycles.finRotate_val]
  change (i.val + 1) % C.ownerCycle.count = (finRotate b i).val
  rw [ownerCount C hB, FiniteDirectedCycles.finRotate_val]

theorem shellEquiv_rotate (hk : C.interfaceShell.card = k) (j : Fin k) :
    shellEquiv C hk (finRotate k j) =
      finRotate C.actualBoundary.size (shellEquiv C hk j) := by
  apply Fin.ext
  rw [FiniteDirectedCycles.finRotate_val]
  change (finRotate k j).val = (j.val + 1) % C.actualBoundary.size
  rw [FiniteDirectedCycles.finRotate_val, shellCount C hk]

def support (hB : C.owners.card = b) (hk : C.interfaceShell.card = k) : Fin k → Fin b :=
  SupportAccounting.reindex (C.edgeOwner C.actualBoundary)
    (shellEquiv C hk) (ownerEquiv C hB)

theorem support_index (hB : C.owners.card = b) (hk : C.interfaceShell.card = k)
    (j : Fin k) :
    ownerIndex C hB (support C hB hk j) =
      C.supportCycleIndex C.actualBoundary (shellEquiv C hk j) := by
  apply Fin.ext
  rfl

theorem support_val (hB : C.owners.card = b) (hk : C.interfaceShell.card = k)
    (j : Fin k) :
    (support C hB hk j).val =
      (C.supportCycleIndex C.actualBoundary (shellEquiv C hk j)).val :=
  congrArg (fun i : Fin C.ownerCycle.count => i.val) (support_index C hB hk j)

theorem support_label (hB : C.owners.card = b) (hk : C.interfaceShell.card = k)
    (j : Fin k) :
    C.ownerCycle.owner (ownerIndex C hB (support C hB hk j)) =
      C.actualBoundary.support (shellEquiv C hk j) := by
  rw [support_index]
  exact C.supportCycleIndex_label C.actualBoundary _

theorem support_neighbor_span (hB : C.owners.card = b)
    (hk : C.interfaceShell.card = k) (j : Fin k) :
    cyclicSpan (support C hB hk j) (support C hB hk (finRotate k j)) ≤ b - 12 := by
  have h := C.supportCycleIndex_neighbor_span C.actualBoundary (shellEquiv C hk j)
  rw [← shellEquiv_rotate C hk j, hB] at h
  change min _ (C.ownerCycle.count - _) ≤ b - 12 at h
  change min _ (b - _) ≤ b - 12
  simpa only [ownerCount C hB, support_val] using h

theorem support_two_step_span (hB : C.owners.card = b)
    (hb : b ≤ 16) (hk : C.interfaceShell.card = k) (j : Fin k) :
    cyclicSpan (support C hB hk j)
      (support C hB hk (finRotate k (finRotate k j))) ≤ b - 10 := by
  have h := C.supportCycleIndex_two_step_span C.actualBoundary
    (by omega : C.owners.card ≤ 16) (shellEquiv C hk j)
  rw [← shellEquiv_rotate C hk j,
    ← shellEquiv_rotate C hk (finRotate k j), hB] at h
  change min _ (C.ownerCycle.count - _) ≤ b - 10 at h
  change min _ (b - _) ≤ b - 10
  simpa only [ownerCount C hB, support_val] using h

def center (hB : C.owners.card = b) (hk : C.interfaceShell.card = k) :
    Fin (b + k) → Fin C.siteCount :=
  Fin.addCases (fun i => C.ownerCycle.owner (ownerIndex C hB i))
    (fun j => C.actualBoundary.vertex (shellEquiv C hk j))

@[simp] theorem center_owner (hB : C.owners.card = b)
    (hk : C.interfaceShell.card = k) (i : Fin b) :
    center C hB hk (ownerLabel i) = C.ownerCycle.owner (ownerIndex C hB i) := by
  simp only [center, ownerLabel, Fin.addCases_left]

@[simp] theorem center_shell (hB : C.owners.card = b)
    (hk : C.interfaceShell.card = k) (j : Fin k) :
    center C hB hk (shellLabel j) = C.actualBoundary.vertex (shellEquiv C hk j) := by
  simp only [center, shellLabel, Fin.addCases_right]

theorem owner_ne_shell (hB : C.owners.card = b)
    (hk : C.interfaceShell.card = k) (i : Fin b) (j : Fin k) :
    C.ownerCycle.owner (ownerIndex C hB i) ≠
      C.actualBoundary.vertex (shellEquiv C hk j) := by
  have ho : C.ownerCycle.owner (ownerIndex C hB i) ∈ C.owners :=
    (C.ownerCycle_exact _).mpr ⟨ownerIndex C hB i, rfl⟩
  have hs : C.actualBoundary.vertex (shellEquiv C hk j) ∈ C.nonowners :=
    C.block_subset_nonowners
      (Finset.mem_inter.mp (C.actualBoundary.vertex_mem (shellEquiv C hk j))).1
  intro he
  exact (mem_interiorSites.mp hs) (he ▸ ho)

theorem center_injective (hB : C.owners.card = b)
    (hk : C.interfaceShell.card = k) : Function.Injective (center C hB hk) := by
  intro a
  refine Fin.addCases ?_ ?_ a
  · intro i x
    refine Fin.addCases ?_ ?_ x
    · intro j hij
      have h : C.ownerCycle.owner (ownerIndex C hB i) =
          C.ownerCycle.owner (ownerIndex C hB j) := by
        simpa only [center, Fin.addCases_left] using hij
      have hv := congrArg (fun v : Fin C.ownerCycle.count => v.val)
        (C.ownerCycle.owner_injective h)
      have he : i = j := Fin.ext hv
      exact congrArg (Fin.castAdd k) he
    · intro j hij
      apply False.elim
      apply owner_ne_shell C hB hk i j
      simpa only [center, Fin.addCases_left, Fin.addCases_right] using hij
  · intro i x
    refine Fin.addCases ?_ ?_ x
    · intro j hij
      apply False.elim
      apply owner_ne_shell C hB hk j i
      simpa only [center, Fin.addCases_left, Fin.addCases_right] using hij.symm
    · intro j hij
      have h : C.actualBoundary.vertex (shellEquiv C hk i) =
          C.actualBoundary.vertex (shellEquiv C hk j) := by
        simpa only [center, Fin.addCases_right] using hij
      have he : i = j := (shellEquiv C hk).injective (C.actualBoundary.vertex.injective h)
      exact congrArg (Fin.natAdd b) he

def face (hk : C.interfaceShell.card = k) (j : Fin k) : C.Face :=
  C.actualBoundary.outsideFace (shellEquiv C hk j)

def corner (u : Fin k → Fin b) (j : Fin k) : Fin 3 → Fin (b + k) :=
  ![shellLabel (finRotate k j), shellLabel j, ownerLabel (u j)]

theorem face_labels (hB : C.owners.card = b)
    (hk : C.interfaceShell.card = k) (j : Fin k) :
    (face C hk j).val =
      {center C hB hk (shellLabel j), center C hB hk (shellLabel (finRotate k j)),
        center C hB hk (ownerLabel (support C hB hk j))} := by
  rw [center_shell, center_shell, center_owner, shellEquiv_rotate, support_label]
  exact C.actualBoundary.outside_vertices (shellEquiv C hk j)

theorem face_binding (hB : C.owners.card = b)
    (hk : C.interfaceShell.card = k) (j : Fin k) (a : Fin 3) :
    center C hB hk (corner (support C hB hk) j a) ∈ (face C hk j).val := by
  rw [face_labels C hB hk j]
  fin_cases a <;> simp [corner]

/-- The numerical price inequality uses exactly the same fibers as the
actual physical-owner assignment before reindexing. -/
theorem paid_bound (hB : C.owners.card = b) (hk : C.interfaceShell.card = k) :
    (9 / 5) * Real.pi <
      (((SupportAccounting.used (support C hB hk)).card : ℝ) -
        (SupportAccounting.repeated (support C hB hk)).card) * (107 / 200) +
      (SupportAccounting.repeated (support C hB hk)).card * (73 / 100) +
      (4 / 5) * ((b : ℝ) - (SupportAccounting.used (support C hB hk)).card) *
        (233 / 1000) := by
  have h := C.actual_paid_bound C.actualBoundary
  simpa only [support, SupportAccounting.reindex_used_card,
    SupportAccounting.reindex_repeated_card, hB] using h

end
end DiskCovering.N27.Classification.BoundaryLabels
