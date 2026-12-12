module

public import DiskCovering.N27.Lower.Classification.Bundle02

@[expose] public section

/-!
One global label map for the actual fourteen-owner, nine-shell branch.
The nine supports are allowed to run in either direction and to fold.
Only the proved injectivity and shortest cyclic distance bounds are used.
The 23 labels consist of the fourteen actual owners and the nine actual
shell sites; each of the nine faces is the original outside Voronoi face.
The boundary comes from the existing nine-shell construction.
-/
namespace DiskCovering.N27.Lower.B14.K9.Classification.NineShellLabels
open DiskCovering.N27.Lower.Classification (ActualCompetitor)

open DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.N27.Lower.Classification.ShortPaths
open scoped Classical
noncomputable section

variable {R : ℝ} (C : ActualCompetitor R)

def next (j : Fin 9) : Fin 9 := ⟨(j.val + 1) % 9, Nat.mod_lt _ (by decide)⟩
def ownerLabel (i : Fin 14) : Fin 23 := i.castAdd 9
def shellLabel (j : Fin 9) : Fin 23 := Fin.natAdd 14 j

def boundary (hk : C.interfaceShell.card = 9) : Data C.centers C.block :=
  C.boundary_of_nine_shell (by omega)

theorem ownerCount (hB : C.owners.card = 14) : C.ownerCycle.count = 14 :=
  C.ownerCycle_count.trans hB

theorem shellCount (hk : C.interfaceShell.card = 9) : (boundary C hk).size = 9 := by
  rw [(boundary C hk).size_eq_shell_card]
  exact hk

def ownerIndex (hB : C.owners.card = 14) (i : Fin 14) : Fin C.ownerCycle.count :=
  Fin.cast (ownerCount C hB).symm i

def shellIndex (hk : C.interfaceShell.card = 9) (j : Fin 9) : Fin (boundary C hk).size :=
  Fin.cast (shellCount C hk).symm j

theorem shellIndex_next (hk : C.interfaceShell.card = 9) (j : Fin 9) :
    shellIndex C hk (next j) = finRotate (boundary C hk).size (shellIndex C hk j) := by
  apply Fin.ext
  simp only [shellIndex, Fin.val_cast, DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val, next,
    shellCount C hk]

private theorem span_cast {m n : ℕ} (h : m = n) (i j : Fin m) :
    cyclicSpan (Fin.cast h i) (Fin.cast h j) = cyclicSpan i j := by
  cases h
  rfl

def support (hB : C.owners.card = 14) (hk : C.interfaceShell.card = 9)
    (j : Fin 9) : Fin 14 :=
  Fin.cast (ownerCount C hB) (C.supportCycleIndex (boundary C hk) (shellIndex C hk j))

/-- The finite support index names exactly the original physical owner. -/
theorem support_label (hB : C.owners.card = 14) (hk : C.interfaceShell.card = 9)
    (j : Fin 9) :
    C.ownerCycle.owner (ownerIndex C hB (support C hB hk j)) =
      (boundary C hk).support (shellIndex C hk j) := by
  have hi : ownerIndex C hB (support C hB hk j) =
      C.supportCycleIndex (boundary C hk) (shellIndex C hk j) := by
    apply Fin.ext
    rfl
  rw [hi]
  exact C.supportCycleIndex_label (boundary C hk) _

theorem support_injective (hB : C.owners.card = 14)
    (hk : C.interfaceShell.card = 9) : Function.Injective (support C hB hk) := by
  intro i j hij
  have hcast : C.supportCycleIndex (boundary C hk) (shellIndex C hk i) =
      C.supportCycleIndex (boundary C hk) (shellIndex C hk j) := by
    apply Fin.ext
    simpa only [support, Fin.val_cast] using congrArg Fin.val hij
  have h := C.supportCycleIndex_injective (boundary C hk) (shellCount C hk) hB hcast
  apply Fin.ext
  simpa only [shellIndex, Fin.val_cast] using congrArg Fin.val h

theorem support_neighbor_span (hB : C.owners.card = 14)
    (hk : C.interfaceShell.card = 9) (j : Fin 9) :
    cyclicSpan (support C hB hk j) (support C hB hk (next j)) ≤ 2 := by
  have h := C.supportCycleIndex_neighbor_span (boundary C hk) (shellIndex C hk j)
  rw [← shellIndex_next C hk j] at h
  simpa only [support, span_cast, hB, Nat.reduceSub] using h

def center (hB : C.owners.card = 14) (hk : C.interfaceShell.card = 9) :
    Fin 23 → Fin C.siteCount :=
  Fin.addCases (m := 14) (n := 9) (fun i => C.ownerCycle.owner (ownerIndex C hB i))
    (fun j => (boundary C hk).vertex (shellIndex C hk j))

@[simp] theorem center_owner (hB : C.owners.card = 14)
    (hk : C.interfaceShell.card = 9) (i : Fin 14) :
    center C hB hk (ownerLabel i) = C.ownerCycle.owner (ownerIndex C hB i) := by
  simp only [center, ownerLabel, Fin.addCases_left]

@[simp] theorem center_shell (hB : C.owners.card = 14)
    (hk : C.interfaceShell.card = 9) (j : Fin 9) :
    center C hB hk (shellLabel j) = (boundary C hk).vertex (shellIndex C hk j) := by
  simp only [center, shellLabel, Fin.addCases_right]

theorem owner_ne_shell (hB : C.owners.card = 14)
    (hk : C.interfaceShell.card = 9) (i : Fin 14) (j : Fin 9) :
    C.ownerCycle.owner (ownerIndex C hB i) ≠
      (boundary C hk).vertex (shellIndex C hk j) := by
  have ho : C.ownerCycle.owner (ownerIndex C hB i) ∈ C.owners :=
    (C.ownerCycle_exact _).mpr ⟨ownerIndex C hB i, rfl⟩
  have hs : (boundary C hk).vertex (shellIndex C hk j) ∈ C.nonowners :=
    C.block_subset_nonowners
      (Finset.mem_inter.mp ((boundary C hk).vertex_mem (shellIndex C hk j))).1
  intro he
  exact (mem_interiorSites.mp hs) (he ▸ ho)

/-- Different finite vertices retain different original disk labels. -/
theorem center_injective (hB : C.owners.card = 14)
    (hk : C.interfaceShell.card = 9) : Function.Injective (center C hB hk) := by
  intro a
  refine Fin.addCases (m := 14) (n := 9) ?_ ?_ a
  · intro i b
    refine Fin.addCases (m := 14) (n := 9) ?_ ?_ b
    · intro j hij
      have h : C.ownerCycle.owner (ownerIndex C hB i) =
          C.ownerCycle.owner (ownerIndex C hB j) := by
        simpa only [center, Fin.addCases_left] using hij
      have he : i = j := by
        apply Fin.ext
        simpa only [ownerIndex, Fin.val_cast] using congrArg Fin.val (C.ownerCycle.owner_injective h)
      exact congrArg (Fin.castAdd 9) he
    · intro j hij
      apply False.elim
      apply owner_ne_shell C hB hk i j
      simpa only [center, Fin.addCases_left, Fin.addCases_right] using hij
  · intro i b
    refine Fin.addCases (m := 14) (n := 9) ?_ ?_ b
    · intro j hij
      apply False.elim
      apply owner_ne_shell C hB hk j i
      simpa only [center, Fin.addCases_left, Fin.addCases_right] using hij.symm
    · intro j hij
      have h : (boundary C hk).vertex (shellIndex C hk i) =
          (boundary C hk).vertex (shellIndex C hk j) := by
        simpa only [center, Fin.addCases_right] using hij
      have he : i = j := by
        apply Fin.ext
        simpa only [shellIndex, Fin.val_cast] using
          congrArg Fin.val ((boundary C hk).vertex.injective h)
      exact congrArg (Fin.natAdd 14) he

def face (hk : C.interfaceShell.card = 9) (j : Fin 9) : C.Face :=
  (boundary C hk).outsideFace (shellIndex C hk j)

def corner (u : Fin 9 → Fin 14) (j : Fin 9) : Fin 3 → Fin 23 :=
  ![shellLabel (next j), shellLabel j, ownerLabel (u j)]

theorem face_labels (hB : C.owners.card = 14)
    (hk : C.interfaceShell.card = 9) (j : Fin 9) :
    (face C hk j).val =
      {center C hB hk (shellLabel j), center C hB hk (shellLabel (next j)),
        center C hB hk (ownerLabel (support C hB hk j))} := by
  rw [center_shell, center_shell, center_owner, shellIndex_next, support_label]
  exact (boundary C hk).outside_vertices (shellIndex C hk j)

/-- All three rods of each finite triangle use one actual Voronoi face. -/
theorem face_binding (hB : C.owners.card = 14)
    (hk : C.interfaceShell.card = 9) (j : Fin 9) (k : Fin 3) :
    center C hB hk (corner (support C hB hk) j k) ∈ (face C hk j).val := by
  rw [face_labels C hB hk j]
  fin_cases k <;> simp [corner]

end
end DiskCovering.N27.Lower.B14.K9.Classification.NineShellLabels
