module

public import DiskCovering.N27.Lower.Classification.CentralEnclosure
public import DiskCovering.N27.Lower.Classification.Bundle04
public import DiskCovering.N27.Lower.Classification.Bundle02
public import DiskCovering.Proof.CaseCover
public import DiskCovering.N27.Lower.Classification.Bundle00
public import DiskCovering.Geometry.Radial.BoundaryFaceCount
public import DiskCovering.Geometry.CentralPatch.CentralPatchEuler

@[expose] public section

open DiskCovering.N27.Root (upperRadius)

section
/-!
Unconditional reduction of arbitrary strict competitors to the exact 45
owner-central parent counts.  The low-owner bound uses one direction cap
per physical owner, with the complete actual shell-ray theorem discharging
the former geometric input of the pricing argument.

The parent counts refer to the original owner set, the complete simple
shell, the original block's deep labels, and all remaining nonowners.
They are not a phase-word census or an identification with a residual row.
-/

namespace DiskCovering.N27.Lower.Classification
open DiskCovering.Geometry.Basic (length)

open scoped BigOperators
noncomputable section

namespace ActualCompetitor

variable {R : ℝ} (C : ActualCompetitor R)

theorem physical_direction_budget :
    Real.pi ≤ ∑ o ∈ DiskCovering.N27.Lower.Classification.SupportAccounting.used C.cycleSupportOwner,
      C.physicalSupportCharge o :=
  C.physical_direction_budget_of_shell_rays C.fullShell_ray_hit

/-- The sharp low-owner shell bound, from the actual disk covering alone. -/
theorem interfaceShell_ge_nine (hB : C.owners.card ≤ 15) :
    9 ≤ C.interfaceShell.card :=
  C.interfaceShell_ge_nine_of_shell_rays hB C.fullShell_ray_hit

/-- The original eight-shell exception is impossible even when an actual
deep site remains outside the central block.  No containment premise is
used: `fullShell_ray_hit` comes from the F₂ filling of the original block
faces and its complete frontier.  The outside labels are never moved into
the block or identified with its root. -/
theorem exceptionalEight_excluded
    (hcounts : C.interfaceCounts = ⟨14, 8, 1, 4⟩) : False := by
  have hB : C.owners.card = 14 := congrArg DiskCovering.N27.Lower.Classification.ParentDomain.owners hcounts
  have hk : C.interfaceShell.card = 8 := congrArg DiskCovering.N27.Lower.Classification.ParentDomain.shell hcounts
  have hlow := C.interfaceShell_ge_nine (by omega)
  omega

/-- The actual forty-five-parent entry explicitly consumes the exceptional
branch of the original reduction, including its original outside deep
label.  It is excluded by the unconditional frontier/price proof above. -/
theorem actual_parent_membership : C.interfaceCounts ∈ parents := by
  rcases C.actual_parent_or_eight_shell with hp | ⟨hexception, _outsideDeep⟩
  · exact hp
  · exact False.elim (C.exceptionalEight_excluded hexception)

theorem actual_cycle_counts_mem_parents :
    (⟨C.owners.card,C.boundaryCycleOfBlock.length,C.blockDeep.card,
      C.outsideBlock.card⟩ : ParentDomain) ∈ parents := by
  rw [← C.interfaceShell_card_eq_cycle_length]
  exact C.actual_parent_membership

theorem actual_eighteen_counts (hB : C.owners.card = 18) :
    C.interfaceCounts = ⟨18,8,1,0⟩ :=
  eighteen_unique C.actual_parent_membership hB

end ActualCompetitor

/-- The original arbitrary covering supplies a real prepared competitor
with positive radius slack and membership in one of the 45 exact parent
domains.  No symmetry, generic-position, shell, or direction premise is
required of the original centers. -/
theorem strict_cover_enters_parent {c : Fin 27 → Point} {r R : ℝ}
    (hc : covers 27 c r) (hr : r < R) (hR : R ≤ upperRadius) :
    ∃ C : ActualCompetitor R, r < C.coveringRadius ∧ C.interfaceCounts ∈ parents := by
  obtain ⟨C,hslack⟩ := actualCompetitor_of_strict_cover hc hr hR
  exact ⟨C,hslack,C.actual_parent_membership⟩





end
end DiskCovering.N27.Lower.Classification
end

section
namespace DiskCovering.N27.Lower.Classification
open DiskCovering.Proof (NoStrictCover StrictCaseCover)

theorem actual_case_cover {R : ℝ} (hR : R ≤ upperRadius) :
    StrictCaseCover 27 R (ParentRealization R) := by
  intro centers r hcover hstrict
  obtain ⟨C, hslack, hparent⟩ := strict_cover_enters_parent hcover hstrict hR
  exact ⟨C.coveringRadius, ⟨C.interfaceCounts, hparent⟩, C,
    hslack, C.below_candidate, rfl, rfl⟩

theorem no_strict_cover_of_parent_exclusion {R : ℝ} (hR : R ≤ upperRadius)
    (exclude : ∀ p ∈ parents, ∀ C : ActualCompetitor R, C.interfaceCounts = p → False) :
    NoStrictCover 27 R :=
  (actual_case_cover hR).no_strict_cover
    (fun _ p C _ hreal => exclude p.val p.property C hreal.2)

end DiskCovering.N27.Lower.Classification
end

section
/-!
The full F₂ boundary removes the only missing case of the earlier
central-patch constructor.  At fourteen owners it first proves at least
nine shell labels; the deep root then gives ten block labels.  At fifteen
or more owners the original cardinal argument already applies.

Consequently the established central-patch boundary, with its original
inside and outside faces and its physical support labels, is available
for every strict competitor.  All later finite transports can use this
single interface without a supplied containment or winding premise.
-/
namespace DiskCovering.N27.Lower.Classification.ActualCompetitor

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.N27.Lower.Classification.ShortPaths
open scoped Classical
noncomputable section

variable {R : ℝ} (C : ActualCompetitor R)

/-- The small-block fourteen-owner case is discharged by the complete
F₂ boundary and the one-charge-per-owner direction bound. -/
theorem all_deep_in_block : deepSites C.centers ⊆ C.block := by
  by_cases hB : 15 ≤ C.owners.card
  · exact C.all_deep_in_block_of_fifteen_le hB
  · exact C.all_deep_in_block_of_nine_shell
      (C.interfaceShell_ge_nine (by omega))

theorem outsideBlock_is_shell : C.outsideBlock ⊆ shellSites C.centers := by
  intro i hi
  have hiparts := Finset.mem_sdiff.mp hi
  by_contra hnot
  exact hiparts.2 (C.all_deep_in_block
    (Finset.mem_sdiff.mpr ⟨hiparts.1, hnot⟩))

/-- The deep labels counted by the 45-domain reduction are exactly all
actual deep sites, not just a separately chosen subset. -/
theorem blockDeep_eq_deepSites : C.blockDeep = deepSites C.centers := by
  ext i
  constructor
  · intro hi
    have h := Finset.mem_sdiff.mp hi
    exact Finset.mem_sdiff.mpr ⟨C.block_subset_nonowners h.1, h.2⟩
  · intro hi
    exact Finset.mem_sdiff.mpr ⟨C.all_deep_in_block hi, (Finset.mem_sdiff.mp hi).2⟩

/-- The actual complete central boundary, with no supplied geometric
data or classification premise. -/
def actualBoundary : Data C.centers C.block :=
  C.centralBoundary C.all_deep_in_block

theorem actualBoundary_size : C.actualBoundary.size = C.interfaceShell.card :=
  C.actualBoundary.size_eq_shell_card

theorem actualBoundary_vertex_image :
    Finset.univ.image C.actualBoundary.vertex = C.interfaceShell :=
  C.actualBoundary.vertex_image

theorem actualBoundary_support_injective
    (hB : C.owners.card = 14) (hk : C.interfaceShell.card = 9) :
    Function.Injective C.actualBoundary.support := by
  apply C.nine_shell_physical_support_injective C.actualBoundary
  · exact C.actualBoundary_size.trans hk
  · exact hB

theorem actualBoundary_supportCycleIndex_injective
    (hB : C.owners.card = 14) (hk : C.interfaceShell.card = 9) :
    Function.Injective (C.supportCycleIndex C.actualBoundary) := by
  apply C.supportCycleIndex_injective C.actualBoundary
  · exact C.actualBoundary_size.trans hk
  · exact hB

/-- This is a shortest cyclic distance bound.  It does not impose a
direction on the support word, and therefore retains folded words. -/
theorem actualBoundary_support_neighbor_span
    (hB : C.owners.card = 14) (i : Fin C.actualBoundary.size) :
    cyclicSpan (C.supportCycleIndex C.actualBoundary i)
      (C.supportCycleIndex C.actualBoundary (finRotate C.actualBoundary.size i)) ≤ 2 := by
  have h := C.supportCycleIndex_neighbor_span C.actualBoundary i
  simpa only [hB] using h

/-- Skipping one shell edge gives a genuine three-edge center path:
support(i), shell(i+1), shell(i+2), support(i+2). The conclusion remains
a shortest cyclic distance, not a sum of directed increments. -/
theorem supportCycleIndex_two_step_span (D : Data C.centers C.block)
    (hB : C.owners.card ≤ 16) (i : Fin D.size) :
    cyclicSpan (C.supportCycleIndex D i)
      (C.supportCycleIndex D (finRotate D.size (finRotate D.size i))) ≤
        C.owners.card - 10 := by
  let j := finRotate D.size i
  let l := finRotate D.size j
  have hfirst : VoronoiAdjacent C.centers
      (C.ownerCycle.owner (C.supportCycleIndex D i)) (D.vertex j) := by
    rw [C.supportCycleIndex_label]
    exact C.central_support_right_adj D i
  have hmiddle : VoronoiAdjacent C.centers (D.vertex j) (D.vertex l) := by
    apply C.face_adjacency (D.outsideFace j)
    · rw [D.outside_vertices]
      exact Finset.mem_insert_self _ _
    · rw [D.outside_vertices]
      exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    · exact DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.Data.consecutive_ne C.prepared.normalizedCover D j
  have hlast : VoronoiAdjacent C.centers (D.vertex l)
      (C.ownerCycle.owner (C.supportCycleIndex D l)) := by
    rw [C.supportCycleIndex_label]
    obtain ⟨hne, p, ha, hb⟩ := C.central_support_left_adj D l
    exact ⟨hne.symm, p, hb, ha⟩
  let p : (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink.siteGraph C.centers).Walk
      (C.ownerCycle.owner (C.supportCycleIndex D i))
      (C.ownerCycle.owner (C.supportCycleIndex D l)) :=
    .cons hfirst (.cons hmiddle (.cons hlast .nil))
  exact C.owner_three_edge_span hB p (by change 3 ≤ 3; omega)

end
end DiskCovering.N27.Lower.Classification.ActualCompetitor
end

section
/-! Cardinality-indexed transport of the complete actual boundary. The
owner and shell labels are transported by two fixed bijections. Faces
retain their actual witnesses, and the complete center map is injective.
No cyclic order property of the support sequence is supplied or assumed. -/
namespace DiskCovering.N27.Lower.Classification.BoundaryLabels

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.N27.Lower.Classification.ShortPaths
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
  rw [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val]
  change (i.val + 1) % C.ownerCycle.count = (finRotate b i).val
  rw [ownerCount C hB, DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val]

theorem shellEquiv_rotate (hk : C.interfaceShell.card = k) (j : Fin k) :
    shellEquiv C hk (finRotate k j) =
      finRotate C.actualBoundary.size (shellEquiv C hk j) := by
  apply Fin.ext
  rw [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val]
  change (finRotate k j).val = (j.val + 1) % C.actualBoundary.size
  rw [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val, shellCount C hk]

def support (hB : C.owners.card = b) (hk : C.interfaceShell.card = k) : Fin k → Fin b :=
  DiskCovering.N27.Lower.Classification.SupportAccounting.reindex (C.edgeOwner C.actualBoundary)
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
      (((DiskCovering.N27.Lower.Classification.SupportAccounting.used (support C hB hk)).card : ℝ) -
        (DiskCovering.N27.Lower.Classification.SupportAccounting.repeated (support C hB hk)).card) * (107 / 200) +
      (DiskCovering.N27.Lower.Classification.SupportAccounting.repeated (support C hB hk)).card * (73 / 100) +
      (4 / 5) * ((b : ℝ) - (DiskCovering.N27.Lower.Classification.SupportAccounting.used (support C hB hk)).card) *
        (233 / 1000) := by
  have h := C.actual_paid_bound C.actualBoundary
  simpa only [support, DiskCovering.N27.Lower.Classification.SupportAccounting.reindex_used_card,
    DiskCovering.N27.Lower.Classification.SupportAccounting.reindex_repeated_card, hB] using h

end
end DiskCovering.N27.Lower.Classification.BoundaryLabels
end

section
namespace DiskCovering.N27.Lower.Classification.Area14
open DiskCovering.Geometry.Basic (cross vsub)
open DiskCovering.Geometry.Rod (orient)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.Radial.RadialNormalization DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
open DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.FiniteComplex.FiniteBoundaryIntegral DiskCovering.Geometry.Radial.BoundaryFaceOrientation
open scoped BigOperators

noncomputable section

/-- The original outward rounding of the area of an equilateral face
in a unit circumdisk. -/
def faceCap : ℝ := 12990381057 / 10000000000

/-- Upper bound for the signed area of three arbitrary points in one
closed disk.  The center of the disk need not be the centroid. -/
theorem triangle_le {a b c w : Point} {s : ℝ}
    (ha : sqDist w a ≤ s^2) (hb : sqDist w b ≤ s^2) (hc : sqDist w c ≤ s^2) :
    orient a b c / 2 ≤ faceCap * s^2 := by
  let x := sqDist a b
  let y := sqDist b c
  let z := sqDist c a
  let e := x+y+z
  let v := orient a b c
  have he0 : 0 ≤ e := by dsimp [e,x,y,z,sqDist]; positivity
  have he : e ≤ 9*s^2 := by
    have ident : e + (a.1+b.1+c.1-3*w.1)^2 + (a.2+b.2+c.2-3*w.2)^2 =
        3*(sqDist w a+sqDist w b+sqDist w c) := by
      dsimp [e,x,y,z,sqDist]
      ring
    nlinarith only [ha,hb,hc,ident,
      sq_nonneg (a.1+b.1+c.1-3*w.1),sq_nonneg (a.2+b.2+c.2-3*w.2)]
  have heron : e^2-12*v^2 = 2*((x-y)^2+(y-z)^2+(z-x)^2) := by
    dsimp [e,x,y,z,v,sqDist,orient,cross,vsub]
    ring
  have hv : 12*v^2 ≤ e^2 := by
    nlinarith only [heron,sq_nonneg (x-y),sq_nonneg (y-z),sq_nonneg (z-x)]
  have he2 := mul_nonneg (sub_nonneg.mpr he) (add_nonneg
    (show 0 ≤ 9*s^2 by positivity) he0)
  have ht : 0 ≤ faceCap := by norm_num [faceCap]
  have ht2 : 0 ≤ 48*faceCap^2-81 := by norm_num [faceCap]
  change v / 2 ≤ faceCap*s^2
  by_contra! hbad
  have hd : 0 < v-2*faceCap*s^2 := by linarith
  have hvpos : 0 < v := by nlinarith only [hbad,mul_nonneg ht (sq_nonneg s)]
  have hs : 0 < v+2*faceCap*s^2 := by
    linarith only [hvpos,mul_nonneg ht (sq_nonneg s)]
  nlinarith only [hv,he2,mul_pos hd hs,mul_nonneg ht2 (sq_nonneg (s^2))]

variable {R : ℝ} (C : ActualCompetitor R)

def edgeArea (edge : Fin C.siteCount × Fin C.siteCount) : ℝ :=
  cross (C.centers edge.1) (C.centers edge.2) / 2

def faceArea (f : VoronoiFace C.centers) : ℝ :=
  ∑ e ∈ directedEdges (positiveTriangle f), edgeArea C e

theorem faceArea_eq (f : VoronoiFace C.centers) :
    faceArea C f = orient (C.centers (positiveTriangle f).a)
        (C.centers (positiveTriangle f).b) (C.centers (positiveTriangle f).c) / 2 := by
  classical
  let t := positiveTriangle f
  have h := positiveTriangle_valid C.prepared.normalizedCover f
  have hab : t.a ≠ t.b := h.1.ne
  have hbc : t.b ≠ t.c := h.2.1.ne
  have hca : t.c ≠ t.a := h.2.2.ne
  have h₁ : (t.a,t.b) ≠ (t.b,t.c) := fun eq => hab (congrArg Prod.fst eq)
  have h₂ : (t.a,t.b) ≠ (t.c,t.a) := fun eq => hca (congrArg Prod.fst eq).symm
  have h₃ : (t.b,t.c) ≠ (t.c,t.a) := fun eq => hbc (congrArg Prod.fst eq)
  change (∑ e ∈ directedEdges t, edgeArea C e) = _
  simp [directedEdges,h₁,h₂,h₃,edgeArea,orient,cross,vsub,t] ; ring

theorem faceArea_pos (f : VoronoiFace C.centers) : 0 < faceArea C f := by
  rw [faceArea_eq]
  exact div_pos (positiveTriangle_positive C.prepared.normalizedCover f) (by norm_num)

theorem faceArea_le (f : VoronoiFace C.centers) :
    faceArea C f ≤ faceCap*C.coveringRadius^2 := by
  rw [faceArea_eq]
  apply triangle_le (w := C.faceWitness f)
  all_goals
    apply C.faceWitness_rods f
    rw [← positiveTriangle_vertices f]
    simp [DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices]

theorem sum_faces (F : Finset (VoronoiFace C.centers)) :
    (∑ f ∈ F, faceArea C f) =
      ∑ e ∈ boundaryEdges F (fun f => directedEdges (positiveTriangle f)), edgeArea C e := by
  apply sum_faces_eq_boundary
  · exact fun f _ g _ e hf hg => directed_edge_unique C.prepared.normalizedCover f g e hf hg
  · intro e _
    dsimp [edgeArea,cross]
    ring

theorem sum_owner_area :
    (∑ f : VoronoiFace C.centers, faceArea C f) =
      ∑ i : Fin C.ownerCycle.count, edgeArea C (C.ownerCycle.owner i,
        C.ownerCycle.owner (C.ownerCycle.next i)) := by
  classical
  rw [sum_faces, full_boundary_eq_outer C.ownerCycle C.prepared.normalizedCover
    C.radius_lt_half, outerEdges, Finset.sum_image]
  intro i _ j _ hij
  exact C.ownerCycle.owner_injective (congrArg Prod.fst hij)

theorem sum_shell_area (D : Data C.centers C.block) :
    (∑ f ∈ faces C.centers C.block, faceArea C f) =
      ∑ i : Fin D.size, edgeArea C (D.vertex i, D.vertex (finRotate D.size i)) := by
  classical
  rw [sum_faces]
  change (∑ e ∈ rim C.centers C.block, edgeArea C e) = _
  rw [D.rim_complete, Finset.sum_image]
  intro i _ j _ hij
  exact D.vertex.injective (congrArg Prod.fst hij)

theorem shell_area_le (D : Data C.centers C.block) :
    (∑ i : Fin D.size, edgeArea C (D.vertex i, D.vertex (finRotate D.size i))) ≤
      ((faces C.centers C.block).card : ℝ) * (faceCap*C.coveringRadius^2) := by
  rw [← sum_shell_area C D]
  calc
    _ ≤ ∑ _f ∈ faces C.centers C.block, faceCap*C.coveringRadius^2 :=
      Finset.sum_le_sum (fun f _ => faceArea_le C f)
    _ = _ := by simp

/-- Counting typed physical faces and counting their original three-label
sets agree.  Both representations retain their identical site labels. -/
theorem central_face_card (Q : Finset (Fin C.siteCount)) :
    (faces C.centers Q).card = (DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets C.centers Q).card := by
  classical
  apply Finset.card_bij (fun f _ => f.val)
  · intro f hf
    exact Finset.mem_filter.mpr ⟨f.property,(Finset.mem_filter.mp hf).2⟩
  · intro f _ g _ h
    exact Subtype.ext h
  · intro s hs
    let f : VoronoiFace C.centers := ⟨s,(Finset.mem_filter.mp hs).1⟩
    exact ⟨f,Finset.mem_filter.mpr ⟨Finset.mem_univ f,(Finset.mem_filter.mp hs).2⟩,rfl⟩

theorem shell_face_count (D : Data C.centers C.block) :
    (faces C.centers C.block).card + D.size + 2 = 2*C.block.card := by
  rw [central_face_card]
  have hroot := (Finset.mem_sdiff.mp C.originLabel_deep).2
  exact DiskCovering.Geometry.CentralPatch.CentralPatchEuler.face_count C.prepared.normalizedCover C.root hroot
    C.all_deep_in_block C.block_card_ge_three D

/-- The B14 upper bound on the actual block face count uses only n ≤ 27.
It is valid even for an original parent with outside attachments. -/
theorem shell_area_upper (hB : C.owners.card = 14) (D : Data C.centers C.block) :
    (∑ i : Fin D.size, edgeArea C (D.vertex i, D.vertex (finRotate D.size i))) ≤
      (↑(24-D.size) : ℝ) * (faceCap*C.coveringRadius^2) := by
  have hblock := Finset.card_le_card C.block_subset_nonowners
  have htotal := C.actual_budget
  have hfaces := shell_face_count C D
  have hcard : (faces C.centers C.block).card ≤ 24-D.size := by omega
  exact (shell_area_le C D).trans (mul_le_mul_of_nonneg_right
    (by exact_mod_cast hcard) (mul_nonneg (by norm_num [faceCap]) (sq_nonneg _)))

theorem shell_area_nonneg (D : Data C.centers C.block) :
    0 ≤ ∑ i : Fin D.size, edgeArea C (D.vertex i, D.vertex (finRotate D.size i)) := by
  rw [← sum_shell_area C D]
  exact Finset.sum_nonneg (fun f _ => (faceArea_pos C f).le)

theorem owner_face_count :
    Fintype.card (VoronoiFace C.centers) + C.ownerCycle.count + 2 = 2*C.siteCount := by
  rw [Fintype.card_coe]
  exact DiskCovering.Geometry.Radial.BoundaryFaceOrientation.face_count C.ownerCycle C.prepared.normalizedCover C.radius_lt_half

end
end DiskCovering.N27.Lower.Classification.Area14
end
