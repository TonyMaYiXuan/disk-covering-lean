module

public import DiskCovering.N28.Lower.B16.LowDegree.ElevenShell.ExteriorBudget
public import DiskCovering.N28.Lower.B16.LowDegree.ElevenShell.OriginalAnnulus
public import DiskCovering.N28.Lower.B16.LowDegree.ElevenShell.SectorForcing
public import DiskCovering.N28.Lower.B16.LowDegree.ElevenShell.StarExclusion
meta import DiskCovering.N28.Lower.B16.LowDegree.ElevenShell.ExteriorBudget
meta import DiskCovering.N28.Lower.B16.LowDegree.ElevenShell.OriginalAnnulus
meta import DiskCovering.N28.Lower.B16.LowDegree.ElevenShell.SectorForcing
meta import DiskCovering.N28.Lower.B16.LowDegree.ElevenShell.StarExclusion

@[expose] public section

namespace DiskCovering.N28.Lower.B16.LowDegree.ElevenShell.RingExclusion
open Root (upperRadius upperRadiusQ)
open Geometry.Basic (cross)
open Geometry.UnitDiskVoronoi (PrivateWitnesses)

open DiskCovering.N28.Lower.Energy.Area.Network DiskCovering.N28.Lower.B16.LowDegree.ElevenShell.RingBoundary DiskCovering.N28.Lower.B16.LowDegree.ElevenShell.OriginalAnnulus
open Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open Geometry.Rod.TwoLayerBoundaryCount Geometry.CentralPatch.CentralBarrier Geometry.CentralPatch.CentralRootBlock Geometry.CentralPatch.CentralPatchBoundary
open scoped BigOperators

def shellArcs : List Arc := List.ofFn fun i : Fin 11 => ⟨rimSite i, rimSite (i+1), 1⟩

def removedArcs : List Arc := (List.ofFn outerFaceLabels).flatMap fun (a,b,c) =>
  [⟨a,b,-1⟩, ⟨b,c,-1⟩, ⟨c,a,-1⟩]

open DiskCovering.N28.Lower.B16.LowDegree.ElevenShell.StarExclusion (triangleCap sharp_le_triangleCap)

/-- Each matching charge uses a point, face, or area of this actual annulus. -/
def annularCharge : Charge → Bool
  | .equalPair a b c .. => decide (∃ i : Fin 16,
      (a,b,c) = (anchorSite i, ownerSite i, ownerSite (i+1)))
  | .diagonal a .. => decide (∃ i : Fin 16, a = anchorSite i)
  | .face a b c .. => decide ((a,b,c) ∈ annularFaceLabels)
  | .winding arcs .. => decide (arcs = anchorArcs)
  | .upperArea arcs _ cap => decide ((arcs = ownerArcs ∧ 38 * triangleCap ≤ cap) ∨
      (arcs = shellArcs ∧ 11 * triangleCap ≤ cap) ∨
      (arcs = ownerArcs ++ removedArcs ∧ 22 * triangleCap ≤ cap))
  | _ => false

private theorem area_cycle {n : Nat} (site : Fin n → Site) (next : Fin n → Fin n)
    (z : Site → Point) :
    area (List.ofFn fun i => ⟨site i, site (next i), 1⟩) z =
      (∑ i, cross (z (site i)) (z (site (next i)))) / 2 := by
  simp [area, List.map_ofFn, List.sum_ofFn]

private theorem area_removed (z : Site → Point) : area removedArcs z =
    -(∑ i : Fin 16, (cross (z (ownerSite i)) (z (ownerSite (i+1))) +
      cross (z (ownerSite (i+1))) (z (rimSite (receiver i))) +
      cross (z (rimSite (receiver i))) (z (ownerSite i)))) / 2 := by
  unfold removedArcs area
  simp only [List.flatMap_def, List.map_flatten, List.sum_flatten,
    Function.comp_def, List.map_ofFn, List.sum_ofFn]
  have e (i : Fin 16) : (([⟨ownerSite i, ownerSite (i+1), -1⟩,
      ⟨ownerSite (i+1), rimSite (receiver i), -1⟩,
      ⟨rimSite (receiver i), ownerSite i, -1⟩] : List Arc).map
        (fun a => (a.sign : ℝ) * cross (z a.i) (z a.j))).sum =
    -(cross (z (ownerSite i)) (z (ownerSite (i+1))) +
      cross (z (ownerSite (i+1))) (z (rimSite (receiver i))) +
      cross (z (rimSite (receiver i))) (z (ownerSite i))) := by simp; ring
  simp only [outerFaceLabels, e, Finset.sum_neg_distrib]

noncomputable section

def centerAt {centers : Fin 28 → Point} (C : BoundaryCycle centers)
    (order : Fin 16 ≃ Fin C.count) (label : Fin 12 ↪ Fin 28) (s : Site) : Fin 28 :=
  if hs : 16 ≤ s.val ∧ s.val < 32 then C.owner (order ⟨s.val-16, by omega⟩)
  else if hs : 32 ≤ s.val ∧ s.val < 44 then label ⟨s.val-32, by omega⟩ else 0

def placement {centers : Fin 28 → Point} (C : BoundaryCycle centers)
    (order : Fin 16 ≃ Fin C.count) (label : Fin 12 ↪ Fin 28) (s : Site) : Point :=
  if hs : s.val < 16 then C.switch (order ⟨s.val, hs⟩) else centers (centerAt C order label s)

theorem placement_anchor {centers : Fin 28 → Point} (C : BoundaryCycle centers)
    (order : Fin 16 ≃ Fin C.count) (label : Fin 12 ↪ Fin 28) (i : Fin 16) :
    placement C order label (anchorSite i) = C.switch (order i) := by
  simp [placement, anchorSite, i.isLt]

theorem placement_owner {centers : Fin 28 → Point} (C : BoundaryCycle centers)
    (order : Fin 16 ≃ Fin C.count) (label : Fin 12 ↪ Fin 28) (i : Fin 16) :
    placement C order label (ownerSite i) = centers (C.owner (order i)) := by
  have h0 : ¬16+i.val < 16 := by omega
  have h1 : 16 ≤ 16+i.val ∧ 16+i.val < 32 := by omega
  simp [placement, centerAt, ownerSite, h0, h1]

theorem placement_shell {centers : Fin 28 → Point} (C : BoundaryCycle centers)
    (order : Fin 16 ≃ Fin C.count) (label : Fin 12 ↪ Fin 28) (i : Fin 12) :
    placement C order label (shellSite i) = centers (label i) := by
  have h0 : ¬32+i.val < 16 := by omega
  have h2 : 32 ≤ 32+i.val ∧ 32+i.val < 44 := by omega
  simp [placement, centerAt, shellSite, h0, h2]

theorem compare_area {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ upperRadius) {x : ℝ} {m : Nat}
    (areaBound : x ≤ (m : ℝ) * (3 * Real.sqrt 3 / 4) * r^2) :
    x ≤ ((m * triangleCap : ℚ) : ℝ) * (U : ℝ)^2 := by
  have hU : r ≤ (U : ℝ) := hr
  rw [Rat.cast_mul, Rat.cast_natCast]
  exact areaBound.trans (mul_le_mul (mul_le_mul_of_nonneg_left sharp_le_triangleCap (by positivity))
    (pow_le_pow_left₀ hr0 hU 2) (sq_nonneg r) (by positivity))

/-- Pay the common charges from the same actual exterior and positive shell.
Only the original relative boundary and support labeling is required. -/
theorem annular_physical {c : Fin 28 → Point} {r : ℝ} (h : NormalizedCover c r)
    (hp : PrivateWitnesses c r) (hr : r ≤ upperRadius) (C : BoundaryCycle c)
    (h16 : C.count = 16) (root : InteriorVertex c) (hroot : root.val ∉ shellSites c)
    (D : Data c (originalBlock root)) (h11 : D.size = 11)
    (order : Fin 16 ≃ Fin C.count) (rimPos : Fin 11 ≃ Fin D.size)
    (L : Layout order rimPos) (label : Fin 12 ↪ Fin 28)
    (hl : ∀ i : Fin 11, label i.castSucc = D.vertex (rimPos i))
    (hrim : rim c (originalBlock root) = shellEdges label) :
    ∀ q, annularCharge q = true → q.Physical (placement C order label) := by
  let z := placement C order label
  have hhalf : r < 1/2 := hr.trans_lt (by norm_num [upperRadius, upperRadiusQ])
  have ha (i : Fin 16) : z (anchorSite i) = C.switch (order i) := placement_anchor C order label i
  have ho (i : Fin 16) : z (ownerSite i) = c (C.owner (order i)) := placement_owner C order label i
  have hs (i : Fin 11) : z (rimSite i) = c (label i.castSucc) :=
    placement_shell C order label i.castSucc
  let loc := centerAt C order label
  have howner (i : Fin 16) : loc (ownerSite i) = C.owner (order i) := by
    have h1 : 16 ≤ 16+i.val ∧ 16+i.val < 32 := by omega
    simp [loc, centerAt, ownerSite, h1]
  have hrimloc (i : Fin 11) : loc (rimSite i) = D.vertex (rimPos i) := by
    have h1 : ¬(16 ≤ 32+i.val ∧ 32+i.val < 32) := by omega
    have h2 : 32 ≤ 32+i.val ∧ 32+i.val < 44 := by omega
    simpa [loc, centerAt, rimSite, h1, h2, Fin.castSucc, Fin.castAdd, Fin.castLE] using hl i
  have centers_only {a b d : Site} (mem : (a,b,d) ∈ annularFaceLabels) :
      16 ≤ a.val ∧ 16 ≤ b.val ∧ 16 ≤ d.val := by
    rcases List.mem_append.mp mem with hm | hm
    · obtain ⟨i, he⟩ := List.mem_ofFn.mp hm
      simp only [outerFaceLabels, Prod.mk.injEq] at he
      rcases he with ⟨rfl,rfl,rfl⟩
      simp [ownerSite, rimSite]
      omega
    · obtain ⟨i, he⟩ := List.mem_ofFn.mp hm
      simp only [shellFaceLabels, Prod.mk.injEq] at he
      rcases he with ⟨rfl,rfl,rfl⟩
      simp [ownerSite, rimSite]
      omega
  choose soo hsoo _ using outerFace h hp hhalf L
  have ⟨hownerArea, hrestArea⟩ := reindexed_owner_budgets h C h16 hhalf order L.owner_next soo
    (fun i => D.vertex (rimPos (receiver i)))
    (fun _ => rim_not_boundary D _) hsoo
  have ownerArea : area ownerArcs z ≤ ((38 * triangleCap : ℚ) : ℝ) * (U : ℝ)^2 := by
    rw [ownerArcs, area_cycle]
    simp_rw [ho]
    exact compare_area h.covering.1 hr (m := 38) hownerArea
  have shellArea : area shellArcs z ≤ ((11 * triangleCap : ℚ) : ℝ) * (U : ℝ)^2 := by
    rw [shellArcs, area_cycle]
    simp_rw [hs]
    exact compare_area h.covering.1 hr (m := 11) (shell_area_budget h C h16 root hroot D h11 label hrim)
  have restArea : area (ownerArcs ++ removedArcs) z ≤ ((22 * triangleCap : ℚ) : ℝ) * (U : ℝ)^2 := by
    have hsum : area (ownerArcs ++ removedArcs) z = area ownerArcs z + area removedArcs z := by
      simp only [area, List.map_append, List.sum_append]; ring
    rw [hsum, ownerArcs, area_cycle, area_removed]
    simp_rw [ho, hs, hl]
    have goal := compare_area h.covering.1 hr (m := 22) hrestArea
    linarith only [goal]
  intro q hq
  cases q with
  | equalPair a b d x y w =>
    obtain ⟨i, he⟩ := of_decide_eq_true (p := ∃ i : Fin 16,
      (a,b,d) = (anchorSite i, ownerSite i, ownerSite (i+1))) hq
    simp only [Prod.mk.injEq] at he
    rcases he with ⟨rfl,rfl,rfl⟩
    exact equal_pair h hr C order L.owner_next z ha ho i x y w
  | diagonal a w =>
    obtain ⟨i, rfl⟩ := of_decide_eq_true (p := ∃ i : Fin 16, a = anchorSite i) hq
    exact unit_anchor C order z ha i w
  | winding as w =>
    obtain rfl := of_decide_eq_true (p := as = anchorArcs) hq
    exact winding h hr C order L.owner_next z ha
  | face a b d x y w factor =>
    have hm : (a,b,d) ∈ annularFaceLabels := of_decide_eq_true hq
    obtain ⟨f, hf⟩ := actualFace h hp hhalf L loc howner hrimloc hm
    have hw := face_witness h f hf
    obtain ⟨h1,h2,h3⟩ := centers_only hm
    change ∃ p, sqDist p (z a) = sqDist p (z b) ∧ sqDist p (z a) = sqDist p (z d) ∧
      sqDist p (z a) ≤ (U : ℝ)^2
    simp only [z, placement, not_lt.mpr h1, not_lt.mpr h2, not_lt.mpr h3, dite_false]
    exact ⟨f.witness, hw.1, hw.2.1, hw.2.2.trans (pow_le_pow_left₀ h.covering.1 hr 2)⟩
  | upperArea arcs w cap =>
    have hc := of_decide_eq_true (p := (arcs = ownerArcs ∧ 38 * triangleCap ≤ cap) ∨
      (arcs = shellArcs ∧ 11 * triangleCap ≤ cap) ∨
      (arcs = ownerArcs ++ removedArcs ∧ 22 * triangleCap ≤ cap)) hq
    rcases hc with ⟨rfl, hcap⟩ | ⟨rfl, hcap⟩ | ⟨rfl, hcap⟩
    · exact ownerArea.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hcap) (sq_nonneg _))
    · exact shellArea.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hcap) (sq_nonneg _))
    · exact restArea.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hcap) (sq_nonneg _))
  | _ => simp only [annularCharge, Bool.false_eq_true] at hq

private theorem star_geometry : DiskCovering.N28.Lower.B16.LowDegree.ElevenShell.StarPrice.certified.rows.all
    (fun row => row.charges.all (fun q => DiskCovering.N28.Lower.B16.LowDegree.ElevenShell.StarExclusion.sectorCharge q || annularCharge q)) = true :=
  by native_decide

/-- Under the actual one-deep gap and port conditions, the annulus and its
forced four-face sector contradict the original frozen price. -/
theorem exclude_after_ports {c : Fin 28 → Point} {r : ℝ} (h : NormalizedCover c r)
    (hp : PrivateWitnesses c r) (hr : r ≤ upperRadius) (C : BoundaryCycle c)
    (h16 : C.count = 16) (root : InteriorVertex c) (hroot : root.val ∉ shellSites c)
    (D : Data c (originalBlock root)) (h11 : D.size = 11)
    (order : Fin 16 ≃ Fin C.count) (rimPos : Fin 11 ≃ Fin D.size) (L : Layout order rimPos)
    (label : Fin 12 ↪ Fin 28) (hdeep : label 11 = root.val)
    (hl : ∀ i : Fin 11, label i.castSucc = D.vertex (rimPos i))
    (hrim : rim c (originalBlock root) = shellEdges label)
    (gaps : DiskCovering.N28.Lower.B16.LowDegree.ElevenShell.SectorForcing.FanGaps (fun s => ∃ f : VoronoiFace c, f.val = s.map label))
    (ears : ∀ i, DiskCovering.N28.Lower.B16.LowDegree.ElevenShell.SectorForcing.ear (fun s => ∃ f : VoronoiFace c, f.val = s.map label) i →
      i = 0 ∨ i = 1 ∨ i = 3)
    (fan : ¬ (DiskCovering.N28.Lower.B16.LowDegree.ElevenShell.SectorForcing.deepFace (fun s => ∃ f : VoronoiFace c, f.val = s.map label) 6 1 ∧
      DiskCovering.N28.Lower.B16.LowDegree.ElevenShell.SectorForcing.deepFace (fun s => ∃ f : VoronoiFace c, f.val = s.map label) 7 1 ∧
      DiskCovering.N28.Lower.B16.LowDegree.ElevenShell.SectorForcing.deepFace (fun s => ∃ f : VoronoiFace c, f.val = s.map label) 8 1)) : False := by
  have have_faces := DiskCovering.N28.Lower.B16.LowDegree.ElevenShell.SectorForcing.sector_faces_of_ear_starts gaps ears fan
  choose faces hfaces using have_faces
  apply DiskCovering.N28.Lower.B16.LowDegree.ElevenShell.StarExclusion.of_original_segment h hr C h16 root hroot D h11 label hdeep hrim faces hfaces
    (placement C order label) (placement_shell C order label)
  intro row hrow q hq hsector
  have checked := List.all_eq_true.mp (List.all_eq_true.mp star_geometry row hrow) q hq
  simp only [hsector, Bool.false_or] at checked
  exact annular_physical h hp hr C h16 root hroot D h11 order rimPos L label hl hrim q checked

end
end DiskCovering.N28.Lower.B16.LowDegree.ElevenShell.RingExclusion
