module

public import DiskCovering.Geometry.SixDisk.FiniteShapes
public import DiskCovering.Geometry.Radial.RadialCycleNeighbors
public import DiskCovering.Geometry.Radial.RadialBoundaryVertices

@[expose] public section

/-! A six-owner cycle relabels the actual Voronoi faces and their witnesses. -/
namespace DiskCovering.Geometry.SixDisk
open DiskCovering.Geometry.UnitDiskVoronoi (cell_distance_le)

open Radial.RadialNormalization
open DiskCovering.Geometry.UnitDiskVoronoi
open Radial.UnitDiskVoronoi.RadialBoundaryCycle
noncomputable section

def cycleLabelEquiv {centers : Fin 6 → Point} (C : BoundaryCycle centers)
    (hcount : C.count = 6) : Fin 6 ≃ Fin 6 := by
  let f : Fin 6 → Fin 6 := fun i => C.owner (Fin.cast hcount.symm i)
  have hinj : Function.Injective f := by
    intro i j hij
    exact Fin.cast_injective hcount.symm (C.owner_injective hij)
  exact Equiv.ofBijective f ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩

theorem cycleLabelEquiv_apply {centers : Fin 6 → Point} (C : BoundaryCycle centers)
    (hcount : C.count = 6) (i : Fin 6) :
    cycleLabelEquiv C hcount i = C.owner (Fin.cast hcount.symm i) := rfl

theorem cast_next {centers : Fin 6 → Point} (C : BoundaryCycle centers)
    (hcount : C.count = 6) (i : Fin 6) :
    Fin.cast hcount.symm (i + 1) = C.next (Fin.cast hcount.symm i) := by
  apply Fin.ext
  simp [Radial.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.next, Fin.val_add, hcount]

def cycleFaces {centers : Fin 6 → Point} (C : BoundaryCycle centers)
    (hcount : C.count = 6) : FiniteShapes.Family :=
  (voronoiFaces centers).map ((cycleLabelEquiv C hcount).symm.finsetCongr.toEmbedding)

def index {centers : Fin 6 → Point} (C : BoundaryCycle centers)
    (hcount : C.count = 6) (i : Fin 6) : Fin C.count := Fin.cast hcount.symm i

def cut {centers : Fin 6 → Point} (C : BoundaryCycle centers)
    (hcount : C.count = 6) (i : Fin 7) : ℝ :=
  C.turns (Fin.cast (by omega : 7 = C.count+1) i)

def arc {centers : Fin 6 → Point} (C : BoundaryCycle centers)
    (hcount : C.count = 6) (i : Fin 6) : ℝ := C.halfArc (index C hcount i)

theorem arc_eq_cut {centers : Fin 6 → Point} (C : BoundaryCycle centers)
    (hcount : C.count = 6) (i : Fin 6) :
    arc C hcount i = Real.pi * (cut C hcount i.succ - cut C hcount i.castSucc) := by
  have hs : (index C hcount i).succ =
      Fin.cast (by omega : 7 = C.count+1) i.succ := by
    apply Fin.ext
    simp [index]
  have hc : (index C hcount i).castSucc =
      Fin.cast (by omega : 7 = C.count+1) i.castSucc := by
    apply Fin.ext
    simp [index]
  simp only [arc, Radial.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.halfArc, cut, ← hs, ← hc]

theorem cut_period {centers : Fin 6 → Point} (C : BoundaryCycle centers)
    (hcount : C.count = 6) : cut C hcount 6 = cut C hcount 0 + 1 := by
  have h0 : Fin.cast (by omega : 7 = C.count+1) (0 : Fin 7) =
      (⟨0, by omega⟩ : Fin (C.count+1)) := by
    apply Fin.ext
    simp
  have h6 : Fin.cast (by omega : 7 = C.count+1) (6 : Fin 7) =
      Fin.last C.count := by
    apply Fin.ext
    simp [hcount]
  simpa only [cut, h0, h6] using C.period

theorem face_rods {centers : Fin 6 → Point} {R σ : ℝ}
    (h : NormalizedCover centers R) (hcover : covers 6 centers σ)
    (C : BoundaryCycle centers) (hcount : C.count = 6)
    (face : Finset (Fin 6)) (hf : face ∈ cycleFaces C hcount) :
    ∃ q : Point, ∀ i ∈ face, sqDist q (centers (cycleLabelEquiv C hcount i)) ≤ σ^2 := by
  classical
  let e := cycleLabelEquiv C hcount
  obtain ⟨g, hg, heq⟩ := Finset.mem_map.mp hf
  have hback : e.finsetCongr face = g := by
    rw [← heq]
    exact e.finsetCongr.apply_symm_apply g
  let f : VoronoiFace centers := ⟨g, hg⟩
  refine ⟨f.witness, fun i hi => cell_distance_le hcover
    (f.witness_mem h.no_three_collinear (e i) ?_)⟩
  change e i ∈ g
  rw [← hback, Equiv.finsetCongr_apply, Finset.mem_map]
  exact ⟨i, hi, rfl⟩

end
end DiskCovering.Geometry.SixDisk
