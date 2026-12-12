module

public import DiskCovering.N28.Lower.B16.LowDegree.ElevenShell.RingExclusion
public import DiskCovering.N28.Lower.B16.LowDegree.ElevenShell.PortBudget
public import DiskCovering.N28.Lower.B16.LowDegree.ElevenShell.PortPrices
public import DiskCovering.N28.Lower.B16.LowDegree.ElevenShell.ZeroAdvanceEar
public import DiskCovering.N28.Lower.B16.LowDegree.ElevenShell.OriginalShellSpan
public import DiskCovering.N28.Lower.B16.LowDegree.ElevenShell.ShortPocketFilling
public import DiskCovering.N28.Lower.B16.LowDegree.ElevenShell.AdvanceLayout
meta import DiskCovering.N28.Lower.B16.LowDegree.ElevenShell.RingExclusion
meta import DiskCovering.N28.Lower.B16.LowDegree.ElevenShell.PortBudget
meta import DiskCovering.N28.Lower.B16.LowDegree.ElevenShell.PortPrices
meta import DiskCovering.N28.Lower.B16.LowDegree.ElevenShell.ZeroAdvanceEar
meta import DiskCovering.N28.Lower.B16.LowDegree.ElevenShell.OriginalShellSpan
meta import DiskCovering.N28.Lower.B16.LowDegree.ElevenShell.ShortPocketFilling
meta import DiskCovering.N28.Lower.B16.LowDegree.ElevenShell.AdvanceLayout

@[expose] public section

namespace DiskCovering.N28.Lower.B16.LowDegree.ElevenShell.RingPorts
open Root (upperRadius upperRadiusQ)
open Geometry.Basic (sqNorm)
open Geometry.UnitDiskVoronoi (PrivateWitnesses)

open DiskCovering.N28.Lower.Energy.Area.Network DiskCovering.N28.Lower.B16.LowDegree.ElevenShell.RingBoundary DiskCovering.N28.Lower.B16.LowDegree.ElevenShell.RingExclusion DiskCovering.N28.Lower.B16.LowDegree.ElevenShell.OriginalAnnulus
open DiskCovering.N28.Lower.B16.LowDegree.ElevenShell.SectorForcing (ear deepFace bannedEarStarts)
open DiskCovering.N28.Lower.B16.LowDegree.ElevenShell.StarExclusion (triangleCap radialCap)
open Geometry.UnitDiskVoronoi DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open Geometry.Rod.TwoLayerBoundaryCount Geometry.CentralPatch.CentralBarrier Geometry.CentralPatch.CentralRootBlock Geometry.CentralPatch.CentralPatchBoundary

private abbrev Triple := Fin 12 × Fin 12 × Fin 12

private def earFace (i : Fin 11) : Triple := (i.castSucc, (i+1).castSucc, (i+2).castSucc)

private def namedFace (t : Triple) : Site × Site × Site :=
  (shellSite t.1, shellSite t.2.1, shellSite t.2.2)

private def cutArcs (cut : List (Fin 12 × Fin 12)) : List Arc :=
  cut.map fun (a,b) => ⟨shellSite a, shellSite b, 1⟩

private def portCharge (fs : List Triple) (cut : List (Fin 12 × Fin 12)) (m : Nat) : Charge → Bool
  | .face a b c .. => decide ((a,b,c) ∈ fs.map namedFace)
  | .upperArea arcs _ cap => decide (arcs = cutArcs cut ∧ m * triangleCap ≤ cap)
  | .upperNorm i _ cap => decide (i = shellSite 11 ∧ radialCap ≤ cap)
  | _ => false

private def matching (key : Nat) (fs : List Triple) (cut : List (Fin 12 × Fin 12)) (m : Nat) : Bool :=
  DiskCovering.N28.Lower.B16.LowDegree.ElevenShell.PortPrices.certified.rows.all fun row =>
    row.key != key || row.charges.all (fun q => annularCharge q || portCharge fs cut m q)

private theorem checked_ears : DiskCovering.N28.Lower.B16.LowDegree.ElevenShell.PortPrices.earKeys.all (fun (i,key) =>
    matching key [earFace i] (earComplement i) 10) = true := by native_decide

private theorem checked_fan : matching DiskCovering.N28.Lower.B16.LowDegree.ElevenShell.PortPrices.fanKey (List.ofFn fanFace) fanComplement 8 = true :=
  by native_decide

def ActualFaces (c : Fin 28 → Point) (label : Fin 12 ↪ Fin 28) (s : Finset (Fin 12)) : Prop :=
  ∃ f : VoronoiFace c, f.val = s.map label

private theorem contradict_port {c : Fin 28 → Point} {r : ℝ} (h : NormalizedCover c r)
    (hr : r ≤ upperRadius) (C : BoundaryCycle c) (order : Fin 16 ≃ Fin C.count)
    (label : Fin 12 ↪ Fin 28) (physical : ∀ q, annularCharge q = true → q.Physical (placement C order label))
    {key : Nat} (hasKey : key ∈ DiskCovering.N28.Lower.B16.LowDegree.ElevenShell.PortPrices.keys) {fs : List Triple}
    {cut : List (Fin 12 × Fin 12)} {m : Nat} (hm : matching key fs cut m = true)
    (faces : ∀ t ∈ fs, ActualFaces c label {t.1,t.2.1,t.2.2})
    (cap : polygonArea (c ∘ label) cut ≤ (m : ℝ) * (3 * Real.sqrt 3 / 4) * r^2)
    (radial : sqNorm (c (label 11)) ≤ (5 * upperRadius - 1)^2) : False := by
  let z := placement C order label
  obtain ⟨row, hrow, he⟩ := List.mem_map.mp
    (show key ∈ DiskCovering.N28.Lower.B16.LowDegree.ElevenShell.PortPrices.certified.rows.map DiskCovering.N28.Lower.Energy.Area.Network.Row.key by rwa [DiskCovering.N28.Lower.B16.LowDegree.ElevenShell.PortPrices.certified.keys_eq])
  have supported := List.all_eq_true.mp hm row hrow
  simp [he] at supported
  apply excludes row (DiskCovering.N28.Lower.B16.LowDegree.ElevenShell.PortPrices.certified.checked_rows row hrow) z
  intro q hq
  rcases supported q hq with hann | hport
  · exact physical q hann
  cases q with
  | face a b d x y w factor =>
    have hs : (a,b,d) ∈ fs.map namedFace := of_decide_eq_true hport
    obtain ⟨t, ht, he⟩ := List.mem_map.mp hs
    rcases t with ⟨i,j,k⟩
    simp only [namedFace, Prod.mk.injEq] at he
    rcases he with ⟨rfl,rfl,rfl⟩
    obtain ⟨f, hf⟩ := faces (i,j,k) ht
    simp only [Finset.map_insert, Finset.map_singleton] at hf
    have hw := face_witness h f hf
    change ∃ p, sqDist p (z (shellSite i)) = sqDist p (z (shellSite j)) ∧
      sqDist p (z (shellSite i)) = sqDist p (z (shellSite k)) ∧ sqDist p (z (shellSite i)) ≤ (U : ℝ)^2
    simp only [z, placement_shell]
    exact ⟨f.witness, hw.1, hw.2.1, hw.2.2.trans (pow_le_pow_left₀ h.covering.1 hr 2)⟩
  | upperArea arcs w bound =>
    obtain ⟨rfl, hb⟩ := of_decide_eq_true (p := arcs = cutArcs cut ∧ m * triangleCap ≤ bound) hport
    have hcut : area (cutArcs cut) z = polygonArea (c ∘ label) cut := by
      simp [area, cutArcs, polygonArea, z, List.map_map, Function.comp_def, placement_shell]
    change area (cutArcs cut) z ≤ (bound : ℝ) * (U : ℝ)^2
    rw [hcut]
    exact (compare_area h.covering.1 hr cap).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hb) (sq_nonneg _))
  | upperNorm i w bound =>
    obtain ⟨rfl, hb⟩ := of_decide_eq_true (p := i = shellSite 11 ∧ radialCap ≤ bound) hport
    change sqNorm (z (shellSite 11)) ≤ (bound : ℝ) * (U : ℝ)^2
    rw [show z (shellSite 11) = c (label 11) from placement_shell C order label 11]
    have er : (5 * upperRadius - 1)^2 = (radialCap : ℝ) * (U : ℝ)^2 := by
      norm_num [radialCap, U, DiskCovering.N28.Lower.Energy.Area.AnchorGaps.nominal, upperRadius, upperRadiusQ]
    rw [er] at radial
    exact radial.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hb) (sq_nonneg _))
  | _ => simp only [portCharge, Bool.false_eq_true] at hport

private theorem ear_keys_cover : ∀ i : Fin 11, i ∈ bannedEarStarts → i ∈ DiskCovering.N28.Lower.B16.LowDegree.ElevenShell.PortPrices.earKeys.map Prod.fst :=
  by decide +kernel

private theorem step_one (i : Fin 11) : DiskCovering.N28.Lower.B16.LowDegree.ElevenShell.SectorForcing.shellStep i 1 = i+1 := Fin.ext rfl

private theorem step_two (i : Fin 11) : DiskCovering.N28.Lower.B16.LowDegree.ElevenShell.SectorForcing.shellStep i 2 = i+2 := Fin.ext rfl

private theorem exclude_of_layout {c : Fin 28 → Point} {r : ℝ} (h : NormalizedCover c r)
    (hp : PrivateWitnesses c r) (hr : r ≤ upperRadius) (C : BoundaryCycle c)
    (root : InteriorVertex c) (hroot : root.val ∉ shellSites c)
    (D : Data c (originalBlock root))
    (order : Fin 16 ≃ Fin C.count) (rimPos : Fin 11 ≃ Fin D.size) (L : Layout order rimPos) :
    False := by
  let label := centralLabels D rimPos root.val hroot
  have h16 : C.count = 16 := by simpa using (Fintype.card_congr order).symm
  have h11 : D.size = 11 := by simpa using (Fintype.card_congr rimPos).symm
  have hdeep := centralLabels_deep D rimPos root.val hroot
  have hl (i : Fin 11) : label i.castSucc = D.vertex (rimPos i) :=
    centralLabels_rimSite D rimPos root.val hroot i
  have hrim := centralLabels_rim D rimPos root.val hroot L.rim_next
  have exterior := annular_physical h hp hr C h16 root hroot D h11 order rimPos L label hl hrim
  have soleDeep := (patch_size h C h16 root hroot D h11).1
  have gaps := DiskCovering.N28.Lower.B16.LowDegree.ElevenShell.ShortPocketFilling.fanGaps_of_short_faces h C h16 root hroot D rimPos L.rim_next
    (DiskCovering.N28.Lower.B16.LowDegree.ElevenShell.OriginalShellSpan.face_in_short_arc D h hr C hroot soleDeep L.rim_next)
  have radial := deep_norm h.covering hr soleDeep
  rw [← hdeep] at radial
  have ban_ear : ∀ i ∈ bannedEarStarts, ¬ ear (ActualFaces c label) i := by
    intro i hi he
    obtain ⟨⟨j,key⟩, hkey, e⟩ := List.mem_map.mp (ear_keys_cover i hi)
    change j = i at e
    subst j
    have hm := List.all_eq_true.mp checked_ears _ hkey
    have hmem : key ∈ DiskCovering.N28.Lower.B16.LowDegree.ElevenShell.PortPrices.keys := List.mem_append_left _ (List.mem_map.mpr ⟨_,hkey,rfl⟩)
    obtain ⟨f, hf⟩ := he
    have hval : f.val = {label i.castSucc, label (i+1).castSucc, label (i+2).castSucc} := by
      simpa only [Finset.map_insert, Finset.map_singleton, step_one, step_two] using hf
    apply contradict_port h hr C order label exterior hmem hm _
      (ear_area_budget h C h16 root hroot D h11 label hrim i f hval) radial
    intro t ht
    obtain rfl := List.mem_singleton.mp ht
    exact ⟨f,hf⟩
  have ban_zero (i : Fin 11) (hz : advance (i+1) = 0) : ¬ ear (ActualFaces c label) i := by
    rintro ⟨f,hf⟩
    apply no_zero_advance_ear h hp L i hz f
    simpa only [Finset.map_insert, Finset.map_singleton, step_one, step_two, hl] using hf
  have ears (i) (he : ear (ActualFaces c label) i) : i = 0 ∨ i = 1 ∨ i = 3 := by
    by_cases hi : i ∈ bannedEarStarts
    · exact False.elim (ban_ear i hi he)
    rcases (show ∀ i : Fin 11, i ∉ bannedEarStarts → i = 0 ∨ i = 1 ∨ i = 3 ∨ i = 2 ∨ i = 10 by
      decide +kernel) i hi with rfl | rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
    · exact False.elim (ban_zero 2 (by decide +kernel) he)
    · exact False.elim (ban_zero 10 (by decide +kernel) he)
  have fan : ¬ (deepFace (ActualFaces c label) 6 1 ∧ deepFace (ActualFaces c label) 7 1 ∧
      deepFace (ActualFaces c label) 8 1) := by
    rintro ⟨h6,h7,h8⟩
    have present (i : Fin 3) : ActualFaces c label {(fanFace i).1,(fanFace i).2.1,(fanFace i).2.2} := by
      fin_cases i <;> first | exact h6 | exact h7 | exact h8
    choose f hf using present
    have hval (i : Fin 3) : (f i).val =
        {label (fanFace i).1, label (fanFace i).2.1, label (fanFace i).2.2} := by
      simpa only [Finset.map_insert, Finset.map_singleton] using hf i
    have hmem : DiskCovering.N28.Lower.B16.LowDegree.ElevenShell.PortPrices.fanKey ∈ DiskCovering.N28.Lower.B16.LowDegree.ElevenShell.PortPrices.keys := List.mem_append_right _ (List.mem_singleton_self _)
    apply contradict_port h hr C order label exterior hmem checked_fan _
      (fan_area_budget h C h16 root hroot D h11 label hdeep hrim f hval) radial
    intro t ht
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ht
    exact ⟨f i, hf i⟩
  exact exclude_after_ports h hp hr C h16 root hroot D h11 order rimPos L label hdeep hl hrim gaps ears fan

/-- The positive advance word of the original shell alone determines the
annular incidences. The seven local prices force the shared four-face sector,
whose star price excludes the whole original ring. -/
theorem exclude_ring {c : Fin 28 → Point} {r : ℝ} {C : BoundaryCycle c}
    (A : Classification.ActualCentral.Frame c r C) (hp : PrivateWitnesses c r)
    (hr : r ≤ upperRadius) (h16 : C.count = 16) (rimPos : Fin 11 ≃ Fin A.rim.size)
    (rim_next : ∀ i, rimPos (i+1) = finRotate A.rim.size (rimPos i))
    (word : ∀ i, A.advance (rimPos i) = advance i) : False := by
  obtain ⟨order, layout⟩ := layout_of_advance A h16 rimPos rim_next word
  exact exclude_of_layout A.diagram.normalized hp hr C A.root A.rootDeep A.rim order rimPos layout

end DiskCovering.N28.Lower.B16.LowDegree.ElevenShell.RingPorts
