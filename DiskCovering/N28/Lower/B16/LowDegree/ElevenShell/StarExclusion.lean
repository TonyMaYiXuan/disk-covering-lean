module

public import DiskCovering.N28.Lower.B16.LowDegree.ElevenShell.StarPrice
public import DiskCovering.N28.Lower.B16.LowDegree.ElevenShell.Sector37
public import DiskCovering.N28.Lower.B16.LowDegree.ElevenShell.RingBoundary
meta import DiskCovering.N28.Lower.B16.LowDegree.ElevenShell.StarPrice
meta import DiskCovering.N28.Lower.B16.LowDegree.ElevenShell.Sector37
meta import DiskCovering.N28.Lower.B16.LowDegree.ElevenShell.RingBoundary

@[expose] public section

namespace DiskCovering.N28.Lower.B16.LowDegree.ElevenShell.StarExclusion
open Root (upperRadius upperRadiusQ)
open Geometry.Basic (sqNorm)

open DiskCovering.N28.Lower.Energy.Area.Network
open Geometry.UnitDiskVoronoi Geometry.Radial.RadialNormalization Geometry.Rod.TwoLayerBoundaryCount
open Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle
open Geometry.CentralPatch.CentralBarrier Geometry.CentralPatch.CentralRootBlock Geometry.CentralPatch.CentralPatchBoundary
open DiskCovering.N28.Lower.B16.LowDegree.ElevenShell.RingBoundary (shellSite)

def signedArcs (edges : List (Fin 12 × Fin 12)) : List Arc :=
  edges.map fun (a,b) => ⟨shellSite a, shellSite b, 1⟩

def pocket : List Arc := signedArcs sectorPocket

def complement : List Arc := signedArcs sectorComplement

abbrev triangleCap : ℚ := 129903810568 / 10^11
abbrev radialCap : ℚ := (5 - 1 / U)^2

def sectorFaces : List (Site × Site × Site) :=
  List.ofFn fun i : Fin 4 =>
    let (a,b,c) := sectorFace i
    (shellSite a, shellSite b, shellSite c)

/-- Charges provided by the common sector and the sole deep center. -/
def sectorCharge : Charge → Bool
  | .face a b c .. => decide ((a,b,c) ∈ sectorFaces)
  | .upperArea arcs .. => decide (arcs = pocket ∨ arcs = complement)
  | .upperNorm .. => true
  | _ => false

private def sufficientCap : Charge → Bool
  | .upperArea arcs _ cap =>
      decide ((arcs = pocket → 3 * triangleCap ≤ cap) ∧
        (arcs = complement → 7 * triangleCap ≤ cap))
  | .upperNorm i _ cap => decide (i = 43 ∧ radialCap ≤ cap)
  | _ => true

private theorem actual_caps : DiskCovering.N28.Lower.B16.LowDegree.ElevenShell.StarPrice.certified.rows.all
    (fun r => r.charges.all sufficientCap && r.charges.countP sectorCharge == 7) = true :=
  by native_decide

/-- One frozen price excludes every placement with the two common cuts, the
sole deep point's radial bound, and the other original annular charges. -/
theorem exclude (z : Site → Point)
    (hp : area pocket z ≤ ((3 * triangleCap : ℚ) : ℝ) * (U : ℝ)^2)
    (hc : area complement z ≤ ((7 * triangleCap : ℚ) : ℝ) * (U : ℝ)^2)
    (hr : sqNorm (z 43) ≤ (radialCap : ℝ) * (U : ℝ)^2)
    (faces : ∀ a b c, (a,b,c) ∈ sectorFaces → ∃ w : Point,
      sqDist w (z a) = sqDist w (z b) ∧ sqDist w (z a) = sqDist w (z c) ∧
      sqDist w (z a) ≤ (U : ℝ)^2)
    (other : ∀ row ∈ DiskCovering.N28.Lower.B16.LowDegree.ElevenShell.StarPrice.certified.rows, ∀ q ∈ row.charges,
      sectorCharge q = false → q.Physical z) : False := by
  obtain ⟨row, hrow, _⟩ := List.mem_map.mp
    (show DiskCovering.N28.Lower.B16.LowDegree.ElevenShell.StarPrice.key ∈ DiskCovering.N28.Lower.B16.LowDegree.ElevenShell.StarPrice.certified.rows.map DiskCovering.N28.Lower.Energy.Area.Network.Row.key by rw [DiskCovering.N28.Lower.B16.LowDegree.ElevenShell.StarPrice.certified.keys_eq]; simp)
  apply excludes row (DiskCovering.N28.Lower.B16.LowDegree.ElevenShell.StarPrice.certified.checked_rows row hrow) z
  intro q hq
  by_cases hsector : sectorCharge q = true
  · have checked := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp actual_caps row hrow)).1
    have hcap := List.all_eq_true.mp checked q hq
    cases q with
    | face a b c x y w factor => exact faces a b c (of_decide_eq_true hsector)
    | upperArea arcs weight cap =>
      obtain ⟨hpc, hcc⟩ := of_decide_eq_true (p :=
        (arcs = pocket → 3 * triangleCap ≤ cap) ∧ (arcs = complement → 7 * triangleCap ≤ cap)) hcap
      rcases (of_decide_eq_true hsector : arcs = pocket ∨ arcs = complement) with he | he
      · exact (he ▸ hp).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hpc he) (sq_nonneg _))
      · exact (he ▸ hc).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hcc he) (sq_nonneg _))
    | upperNorm i weight cap =>
      obtain ⟨rfl, hle⟩ := of_decide_eq_true (p := i = 43 ∧ radialCap ≤ cap) hcap
      exact hr.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hle) (sq_nonneg _))
    | _ => contradiction
  · exact other row hrow q hq (Bool.eq_false_iff.mpr hsector)

theorem sharp_le_triangleCap : 3 * Real.sqrt 3 / 4 ≤ (triangleCap : ℝ) := by
  have h : Real.sqrt 3 ≤ 4 * (triangleCap : ℝ) / 3 := by
    refine (sq_le_sq₀ (Real.sqrt_nonneg 3) (by norm_num [triangleCap])).mp ?_
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    norm_num [triangleCap]
  linarith

/-- The shared original segment and the actual deep center pay the seven
sector charges, independently of the complementary triangulation. The
outer annular charges still refer to the same placement `z`. -/
theorem of_original_segment {centers : Fin 28 → Point} {r : ℝ}
    (h : NormalizedCover centers r) (hr : r ≤ upperRadius)
    (C : BoundaryCycle centers) (h16 : C.count = 16) (root : InteriorVertex centers)
    (hroot : root.val ∉ shellSites centers) (D : Data centers (originalBlock root))
    (h11 : D.size = 11) (label : Fin 12 ↪ Fin 28) (hdeep : label 11 = root.val)
    (hrim : rim centers (originalBlock root) = shellEdges label)
    (f : Fin 4 → VoronoiFace centers)
    (hfaces : ∀ i, (f i).val =
      ({(sectorFace i).1, (sectorFace i).2.1, (sectorFace i).2.2} : Finset (Fin 12)).map label)
    (z : Site → Point) (hz : ∀ i, z (shellSite i) = centers (label i))
    (other : ∀ row ∈ DiskCovering.N28.Lower.B16.LowDegree.ElevenShell.StarPrice.certified.rows, ∀ q ∈ row.charges,
      sectorCharge q = false → q.Physical z) : False := by
  have hU : r ≤ (U : ℝ) := hr
  have rsq := pow_le_pow_left₀ h.covering.1 hU 2
  have adjust (m : ℝ) (hm : 0 ≤ m) :
      m * (3 * Real.sqrt 3 / 4) * r^2 ≤ m * (triangleCap : ℝ) * (U : ℝ)^2 :=
    mul_le_mul (mul_le_mul_of_nonneg_left sharp_le_triangleCap hm) rsq
      (sq_nonneg r) (by positivity)
  have area_eq (edges : List (Fin 12 × Fin 12)) :
      area (signedArcs edges) z = polygonArea (centers ∘ label) edges := by
    simp [area, signedArcs, polygonArea, hz, List.map_map, Function.comp_def]
  obtain ⟨hp, hc⟩ := sector_budget h C h16 root hroot D h11 label hdeep hrim f hfaces
  apply exclude z
  · rw [pocket, area_eq]
    simpa only [Rat.cast_mul, Rat.cast_ofNat] using hp.trans (adjust 3 (by norm_num))
  · rw [complement, area_eq]
    simpa only [Rat.cast_mul, Rat.cast_ofNat] using hc.trans (adjust 7 (by norm_num))
  · have hnorm := deep_norm h.covering hr (patch_size h C h16 root hroot D h11).1
    rw [show (43 : Site) = shellSite 11 by decide, hz, hdeep]
    norm_num [radialCap, U, DiskCovering.N28.Lower.Energy.Area.AnchorGaps.nominal, upperRadius, upperRadiusQ] at hnorm ⊢
    exact hnorm
  · intro a b c habc
    obtain ⟨i, heq⟩ := List.mem_ofFn.mp habc
    rcases hi : sectorFace i with ⟨j,k,l⟩
    simp only [hi, Prod.mk.injEq] at heq
    rcases heq with ⟨rfl,rfl,rfl⟩
    have hi' := hfaces i
    simp only [hi, Finset.map_insert, Finset.map_singleton] at hi'
    have hw := face_witness h (f i) hi'
    simp only [hz]
    exact ⟨(f i).witness, hw.1, hw.2.1, hw.2.2.trans rsq⟩
  · exact other

end DiskCovering.N28.Lower.B16.LowDegree.ElevenShell.StarExclusion
