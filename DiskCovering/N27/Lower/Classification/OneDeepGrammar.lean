module

public import DiskCovering.N27.Lower.Classification.OneDeepShellOrder
meta import DiskCovering.N27.Lower.Classification.OneDeepShellOrder
public import DiskCovering.N27.Lower.Classification.Bundle01
meta import DiskCovering.N27.Lower.Classification.Bundle01
public import DiskCovering.N27.Lower.Exact.Bundle00
meta import DiskCovering.N27.Lower.Exact.Bundle00
public import DiskCovering.Exact.Certificate.FinsetCheck
meta import DiskCovering.Exact.Certificate.FinsetCheck
public import DiskCovering.Exact.Certificate.FinsetMembershipIndex
meta import DiskCovering.Exact.Certificate.FinsetMembershipIndex

@[expose] public section


/-!
Complete actual one-deep central grammar on nine or ten ORIGINAL shell
labels. The actual graph is first put into the full compatible-subset
domain. The finite gate then checks every noncrossing candidate satisfying
the actual star and the exact original 1/2-face incidences against the
literal Catalan empty-sector generator. Thus an unproved polygon-filling
or compatible-order assertion is not an input to the final theorem.

The two gates are pure finite checks. Their Python mirror exhausts 22363
and 134245 candidates respectively and returns exactly the original 2002
and 8008 central graphs. Python PASS is not substituted for the Lean gates.
-/
namespace DiskCovering.N27.Lower.Classification.OneDeepGrammar
open DiskCovering.Geometry.Basic (length)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.N27.Lower.Classification.OneDeepShellOrder DiskCovering.N27.Lower.Classification.ShellArcData
open scoped BigOperators

abbrev Edge (n : ℕ) := Fin n × Fin n
abbrev Chords (n : ℕ) := Finset (Edge n)

def Rim {n : ℕ} (a b : Fin n) : Prop :=
  finRotate n a = b ∨ finRotate n b = a

instance {n : ℕ} (a b : Fin n) : Decidable (Rim a b) := by
  unfold Rim
  infer_instance

def edge {n : ℕ} (a b : Fin n) : Edge n := (min a b, max a b)

def validChord {n : ℕ} (e : Edge n) : Prop := e.1 < e.2 ∧ ¬ Rim e.1 e.2

instance {n : ℕ} (e : Edge n) : Decidable (validChord e) := by
  unfold validChord
  infer_instance

def Unsplit {n : ℕ} (S : Finset (Fin n)) (e : Edge n) : Prop :=
  ∀ v ∈ S, ∀ w ∈ S, between e.1 (position e.1 e.2) v →
    between e.2 (position e.2 e.1) w → False

instance {n : ℕ} (S : Finset (Fin n)) (e : Edge n) : Decidable (Unsplit S e) := by
  unfold Unsplit
  infer_instance

def candidates {n : ℕ} (S : Finset (Fin n)) : Finset (Edge n) :=
  Finset.univ.filter (fun e => validChord e ∧ Unsplit S e)

def candidatesList {n : ℕ} (S : Finset (Fin n)) : List (Edge n) :=
  ((List.finRange n).flatMap fun a => (List.finRange n).map fun b => (a, b)).filter
    (fun e => decide (validChord e ∧ Unsplit S e))

theorem mem_candidatesList {n : ℕ} (S : Finset (Fin n)) (e : Edge n) :
    e ∈ candidatesList S ↔ e ∈ candidates S := by
  simp only [candidatesList, candidates, List.mem_filter, List.mem_flatMap, List.mem_map,
    List.mem_finRange, Finset.mem_filter, Finset.mem_univ, decide_eq_true_eq, true_and]
  constructor
  · rintro ⟨_, h⟩; exact h
  · rintro h; exact ⟨⟨e.1, e.2, Prod.ext rfl rfl⟩, h⟩

def compatible {n : ℕ} (e f : Edge n) : Bool :=
  decide (¬ DiskCovering.Exact.Certificate.TwoDeepGraph.Crossing e.1 e.2 f.1 f.2)

def shellAdj {n : ℕ} (T : Chords n) (a b : Fin n) : Bool :=
  decide (a ≠ b ∧ (Rim a b ∨ (a,b) ∈ T ∨ (b,a) ∈ T))

def adj {n : ℕ} (S : Finset (Fin n)) (T : Chords n) : Fin (n+1) → Fin (n+1) → Bool :=
  Fin.addCases
    (fun a => Fin.addCases (shellAdj T a) (fun _ : Fin 1 => decide (a ∈ S)))
    (fun _ : Fin 1 => Fin.addCases (fun b => decide (b ∈ S)) (fun _ : Fin 1 => false))

def boundary {n : ℕ} (a b : Fin (n+1)) : Bool := decide
  (∃ s : Fin n,
    (a = s.castAdd 1 ∧ b = (finRotate n s).castAdd 1) ∨
    (b = s.castAdd 1 ∧ a = (finRotate n s).castAdd 1))

def common {n : ℕ} (S : Finset (Fin n)) (T : Chords n) (a b : Fin (n+1)) :
    Finset (Fin (n+1)) := Finset.univ.filter (fun v =>
      adj S T a v = true ∧ adj S T b v = true)

def Incidence {n : ℕ} (S : Finset (Fin n)) (T : Chords n) : Prop :=
  ∀ a b : Fin (n+1), adj S T a b = true →
    (common S T a b).card = if boundary a b then 1 else 2

instance {n : ℕ} (S : Finset (Fin n)) (T : Chords n) : Decidable (Incidence S T) := by
  unfold Incidence
  infer_instance

def Star {n : ℕ} (S : Finset (Fin n)) (T : Chords n) : Prop :=
  ∀ a b : Fin n, Consecutive S a b → shellAdj T a b = true

instance {n : ℕ} (S : Finset (Fin n)) (T : Chords n) : Decidable (Star S T) := by
  unfold Star
  infer_instance

/-- Every recursive split uses the unique triangle at the first-last
polygon side. Fuel is the shell count; all generated paths have at most
that many vertices. Indexing is proof-bounded, with no fallback vertex. -/
def polygonGraphs {n : ℕ} : ℕ → List (Fin n) → List (Chords n)
  | 0, path => if path.length ≤ 2 then [∅] else []
  | fuel+1, path =>
      if hsmall : path.length ≤ 2 then [∅]
      else
        let first := path.get ⟨0, by omega⟩
        let last := path.get ⟨path.length-1, by omega⟩
        (List.finRange (path.length-2)).flatMap (fun j =>
          let pivot := path.get ⟨j.val+1, by have := j.isLt; omega⟩
          (polygonGraphs fuel (path.take (j.val+2))).flatMap (fun left =>
            (polygonGraphs fuel (path.drop (j.val+1))).map (fun right =>
              left ∪ right ∪ {edge first pivot, edge pivot last, edge first last})))

def pairs {n : ℕ} (S : Finset (Fin n)) : List (Fin n × Fin n) :=
  let xs := S.sort (· ≤ ·)
  xs.zip (xs.drop 1 ++ xs.take 1)

def arc {n : ℕ} (a b : Fin n) : List (Fin n) :=
  (List.range (position a b+1)).map (point a)

def starEdges {n : ℕ} (S : Finset (Fin n)) : Chords n :=
  ((pairs S).map (fun p => edge p.1 p.2)).toFinset

def emptyChoices {n : ℕ} (S : Finset (Fin n)) : List (Chords n) :=
  (pairs S).foldr (fun p rest =>
    (polygonGraphs n (arc p.1 p.2)).flatMap (fun E =>
      rest.map (fun F => E ∪ F))) [∅]

/-- The full empty-sector catalog for ONE exact root-neighbor subset.
No source-library or support-word restriction enters this definition. -/
def catalog {n : ℕ} (S : Finset (Fin n)) : Finset (Chords n) :=
  ((emptyChoices S).map (fun T => (T ∪ starEdges S).filter validChord)).toFinset

def chordCode {n : ℕ} (T : Chords n) : ℕ :=
  ∑ e ∈ T, 2^(e.1.val*(n+1)+e.2.val)

def check (n : ℕ) : Bool :=
  (Finset.univ : Finset (Fin n)).powerset.checkAll fun S =>
    if 4 ≤ S.card then
      let index := DiskCovering.Exact.Certificate.FinsetMembershipIndex.ofList
        ((emptyChoices S).map (fun T => (T ∪ starEdges S).filter validChord))
        (fun _ hx => List.mem_toFinset.mpr hx) chordCode
      (DiskCovering.N27.Lower.Exact.CompatibleSubsets.enumerate compatible (candidatesList S)).all (fun T =>
        if Star S T ∧ Incidence S T then
          DiskCovering.Exact.Certificate.FinsetMembershipIndex.contains chordCode index T
        else true)
    else true

set_option maxHeartbeats 0 in
theorem nine_checked : check 9 = true := by native_decide

set_option maxHeartbeats 0 in
theorem ten_checked : check 10 = true := by native_decide

/-- Completeness is proved for every compatible subset. The membership
index supplies the original catalog membership, even if its search-key
implementation is changed; no injectivity of the key is assumed. -/
theorem check_sound {n : ℕ} (hn : n = 9 ∨ n = 10)
    (S : Finset (Fin n)) (hS : 4 ≤ S.card) (T : Chords n)
    (hsub : T ⊆ candidates S) (hpair : DiskCovering.N27.Lower.Exact.CompatibleSubsets.Pairwise compatible T)
    (hstar : Star S T) (hinc : Incidence S T) : T ∈ catalog S := by
  have hc : check n = true := by
    rcases hn with rfl | rfl
    · exact nine_checked
    · exact ten_checked
  have hs := (Finset.checkAll_eq_true _ _).mp hc S
    (Finset.mem_powerset.mpr (Finset.subset_univ S))
  rw [ite_eq_left hS] at hs
  have hm : T ∈ DiskCovering.N27.Lower.Exact.CompatibleSubsets.enumerate compatible (candidatesList S) :=
    DiskCovering.N27.Lower.Exact.CompatibleSubsets.complete compatible _ T
      (fun e he => List.mem_toFinset.mpr ((mem_candidatesList S e).mpr (hsub he))) hpair
  have ht := List.all_eq_true.mp hs T hm
  rw [ite_eq_left ⟨hstar, hinc⟩] at ht
  exact DiskCovering.Exact.Certificate.FinsetMembershipIndex.contains_mem chordCode _ T ht

open scoped Classical
noncomputable section
variable {R : ℝ} (C : ActualCompetitor R) (D : Data C.centers C.block)

def site : Fin (D.size+1) → Fin C.siteCount :=
  Fin.addCases D.vertex (fun _ : Fin 1 => C.originLabel)

@[simp] theorem site_shell (a : Fin D.size) : site C D (a.castAdd 1) = D.vertex a := by
  simp only [site, Fin.addCases_left]

@[simp] theorem site_root (a : Fin 1) : site C D (Fin.natAdd D.size a) = C.originLabel := by
  simp only [site, Fin.addCases_right]

theorem site_injective : Function.Injective (site C D) := by
  intro a
  refine Fin.addCases ?_ ?_ a
  · intro a b
    refine Fin.addCases ?_ ?_ b
    · intro b he
      exact congrArg (Fin.castAdd 1) (D.vertex.injective (by simpa only [site_shell] using he))
    · intro b he
      exact (root_ne_shell C D a (by simpa only [site_shell, site_root] using he.symm)).elim
  · intro a b
    refine Fin.addCases ?_ ?_ b
    · intro b he
      exact (root_ne_shell C D b (by simpa only [site_shell, site_root] using he)).elim
    · intro b _
      exact congrArg (Fin.natAdd D.size) (Subsingleton.elim a b)

theorem site_mem (i : Fin (D.size+1)) : site C D i ∈ C.block := by
  refine Fin.addCases ?_ ?_ i
  · intro a
    rw [site_shell]
    exact (Finset.mem_inter.mp (D.vertex_mem a)).1
  · intro a
    rw [site_root]
    exact C.originLabel_mem_block

theorem site_surjective (hd : C.blockDeep.card = 1)
    (v : Fin C.siteCount) (hv : v ∈ C.block) : ∃ i, site C D i = v := by
  by_cases hs : v ∈ shellSites C.centers
  · have hm : v ∈ C.block ∩ shellSites C.centers := Finset.mem_inter.mpr ⟨hv, hs⟩
    rw [← D.vertex_image] at hm
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hm
    exact ⟨i.castAdd 1, (site_shell C D i).trans hi⟩
  · have hm : v ∈ C.blockDeep := Finset.mem_sdiff.mpr ⟨hv, hs⟩
    rw [C.oneDeep_blockDeep_eq_singleton hd, Finset.mem_singleton] at hm
    exact ⟨Fin.natAdd D.size (0 : Fin 1), (site_root C D 0).trans hm.symm⟩

def actualChords : Chords D.size :=
  Finset.univ.filter (fun e => validChord e ∧
    VoronoiAdjacent C.centers (D.vertex e.1) (D.vertex e.2))

theorem actual_rim (a b : Fin D.size) (h : Rim a b) :
    VoronoiAdjacent C.centers (D.vertex a) (D.vertex b) := by
  have next (a : Fin D.size) :
      VoronoiAdjacent C.centers (D.vertex a) (D.vertex (finRotate D.size a)) := by
    have h := DiskCovering.N27.Lower.Classification.CentralBlockLabels.shell_next_mem_neighbors C D a
    rw [DiskCovering.N27.Lower.Classification.CentralBlockLabels.mem_blockNeighbors, DiskCovering.N27.Lower.Classification.CentralBlockLabels.site_shell,
      DiskCovering.N27.Lower.Classification.CentralBlockLabels.site_shell] at h
    exact h
  rcases h with h | h
  · simpa only [h] using next a
  · exact (by simpa only [h] using next b : VoronoiAdjacent C.centers (D.vertex b) (D.vertex a)).symm

theorem actual_shellAdj (a b : Fin D.size) :
    shellAdj (actualChords C D) a b = true ↔
      VoronoiAdjacent C.centers (D.vertex a) (D.vertex b) := by
  simp only [shellAdj, decide_eq_true_eq]
  constructor
  · rintro ⟨_, h | h | h⟩
    · exact actual_rim C D a b h
    · exact (Finset.mem_filter.mp h).2.2
    · exact ((Finset.mem_filter.mp h).2.2).symm
  · intro h
    have hab : a ≠ b := fun he => h.1 (congrArg D.vertex he)
    refine ⟨hab, ?_⟩
    by_cases hr : Rim a b
    · exact Or.inl hr
    · right
      rcases lt_trichotomy a b with hlt | he | hgt
      · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨hlt, hr⟩, h⟩)
      · exact (hab he).elim
      · right
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_univ _, ⟨hgt, ?_⟩, ?_⟩
        · simpa only [Rim, or_comm] using hr
        · exact h.symm

theorem actual_adj (a b : Fin (D.size+1)) :
    adj (Neighbors C D) (actualChords C D) a b = true ↔
      VoronoiAdjacent C.centers (site C D a) (site C D b) := by
  refine Fin.addCases ?_ ?_ a
  · intro a
    refine Fin.addCases ?_ ?_ b
    · intro b
      simpa only [adj, Fin.addCases_left, site_shell] using actual_shellAdj C D a b
    · intro b
      simp only [adj, Fin.addCases_left, Fin.addCases_right, decide_eq_true_eq,
        Neighbors, DiskCovering.N27.Lower.Classification.ActualCompetitor.oneDeep_neighborIndices, Finset.mem_filter,
        Finset.mem_univ, true_and, site_shell, site_root]
      exact ⟨DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAdjacent.symm, DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAdjacent.symm⟩
  · intro a
    refine Fin.addCases ?_ ?_ b
    · intro b
      simp only [adj, Fin.addCases_left, Fin.addCases_right, decide_eq_true_eq,
        Neighbors, DiskCovering.N27.Lower.Classification.ActualCompetitor.oneDeep_neighborIndices, Finset.mem_filter,
        Finset.mem_univ, true_and, site_shell, site_root]
    · intro b
      simp only [adj, Fin.addCases_right, site_root, Bool.false_eq_true, false_iff]
      exact fun h => h.1 rfl

theorem actual_boundary (a b : Fin (D.size+1)) :
    ((site C D a, site C D b) ∈ rim C.centers C.block ∨
      (site C D b, site C D a) ∈ rim C.centers C.block) ↔ boundary a b = true := by
  rw [DiskCovering.Geometry.CentralPatch.CentralPatchIncidence.Data.rim_pair_iff_cycle D]
  simp only [← site_shell C D, (site_injective C D).eq_iff,
    boundary, decide_eq_true_eq]

theorem actual_incidence (hd : C.blockDeep.card = 1)
    (hdeep : deepSites C.centers ⊆ C.block) :
    Incidence (Neighbors C D) (actualChords C D) := by
  intro a b hab
  have he := (actual_adj C D a b).mp hab
  have hc := DiskCovering.N27.Lower.Classification.CentralEnumeration.common_card_rim C D (site C D)
    (site_injective C D) (site_mem C D) (site_surjective C D hd) hdeep a b he
  have hcommon : common (Neighbors C D) (actualChords C D) a b =
      DiskCovering.N27.Lower.Classification.CentralEnumeration.common C (site C D) a b := by
    ext v
    simp only [common, DiskCovering.N27.Lower.Classification.CentralEnumeration.common, Finset.mem_filter, Finset.mem_univ,
      true_and, actual_adj C D]
  rw [hcommon]
  simpa only [actual_boundary C D a b] using hc

theorem actual_chords_candidates (hdeep : deepSites C.centers ⊆ C.block) :
    actualChords C D ⊆ candidates (Neighbors C D) := by
  intro e he
  obtain ⟨hvalid, hadj⟩ := (Finset.mem_filter.mp he).2
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, hvalid, ?_⟩
  intro v hv w hw hav hbw
  exact DiskCovering.N27.Lower.Classification.ShellChordFilling.no_deep_neighbors_on_opposite_arcs C D hdeep
    e.1 e.2 v w hadj C.originLabel_mem_blockDeep hav hbw
    (Finset.mem_filter.mp hv).2 (Finset.mem_filter.mp hw).2

theorem actual_chords_compatible (hdeep : deepSites C.centers ⊆ C.block) :
    DiskCovering.N27.Lower.Exact.CompatibleSubsets.Pairwise compatible (actualChords C D) := by
  intro e he f hf _
  apply decide_eq_true
  intro hcross
  exact DiskCovering.N27.Lower.Classification.ShellChordFilling.no_crossing_chord C D hdeep e.1 e.2 f.1 f.2 hcross
    (Finset.mem_filter.mp he).2.2 (Finset.mem_filter.mp hf).2.2

theorem actual_star (hd : C.blockDeep.card = 1)
    (hdeep : deepSites C.centers ⊆ C.block) (hn : D.size = 9 ∨ D.size = 10) :
    Star (Neighbors C D) (actualChords C D) := by
  intro a b hab
  obtain ⟨f, hf⟩ := (actual_face_iff_consecutive C D hd hdeep hn a b hab.2.2.1).mpr hab
  apply (actual_shellAdj C D a b).mpr
  apply DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFourStar.face_edge C.prepared.normalizedCover f
    (fun he => hab.2.2.1 (D.vertex.injective he))
  · rw [hf]; simp
  · rw [hf]; simp

/-- Complete one-deep empty-piece entrance, derived from the actual
competitor, its original central boundary and its ONE actual deep label.
Every original central adjacency is retained by `actual_adj` above. -/
theorem actual_mem_catalog (hd : C.blockDeep.card = 1)
    (hdeep : deepSites C.centers ⊆ C.block) (hn : D.size = 9 ∨ D.size = 10) :
    actualChords C D ∈ catalog (Neighbors C D) :=
  check_sound hn (Neighbors C D) (C.oneDeep_neighborIndices_card D hd)
    (actualChords C D) (actual_chords_candidates C D hdeep)
    (actual_chords_compatible C D hdeep) (actual_star C D hd hdeep hn)
    (actual_incidence C D hd hdeep)

/-- No continuous witness is manufactured by the finite catalog. Its
triangles are realized by the ORIGINAL actual-face constructor. -/
theorem actual_triangle_witness (a b c : Fin (D.size+1))
    (hab : adj (Neighbors C D) (actualChords C D) a b = true)
    (hbc : adj (Neighbors C D) (actualChords C D) b c = true)
    (hca : adj (Neighbors C D) (actualChords C D) c a = true) :
    ∃ f : C.Face, f.val = {site C D a, site C D b, site C D c} ∧
      ∀ v ∈ f.val, sqDist (C.faceWitness f) (C.centers v) ≤ C.coveringRadius^2 := by
  obtain ⟨f, hf⟩ := C.clique_has_actual_face
    ((actual_adj C D a b).mp hab) ((actual_adj C D b c).mp hbc)
    ((actual_adj C D c a).mp hca)
  exact ⟨f, hf, fun v hv => C.faceWitness_rods f hv⟩

/-- First concrete single-deep parent entrance. Its only inputs are the
four ACTUAL integer counts; the original boundary and full catalog member
are constructed. The statement is not a parent exclusion theorem. -/
theorem sixteen_ten_entry
    (hB : C.owners.card = 16) (hk : C.interfaceShell.card = 10)
    (hd : C.blockDeep.card = 1) (ha : C.outsideBlock.card = 0) :
    ∃ D : Data C.centers C.block, D.size = 10 ∧ C.siteCount = 27 ∧
      actualChords C D ∈ catalog (Neighbors C D) := by
  let D := C.boundary_of_fifteen_le (by omega)
  have hn : D.size = 10 := D.size_eq_shell_card.trans hk
  have hc := C.oneDeep_siteCount hB hk hd ha
  refine ⟨D, hn, by omega, ?_⟩
  exact actual_mem_catalog C D hd (C.all_deep_in_block_of_fifteen_le (by omega))
    (Or.inr hn)

/-- Second concrete single-deep parent entrance, including the full
nine-neighbor star which feeds the inherited balanced-wheel branch. -/
theorem seventeen_nine_entry
    (hB : C.owners.card = 17) (hk : C.interfaceShell.card = 9)
    (hd : C.blockDeep.card = 1) (ha : C.outsideBlock.card = 0) :
    ∃ D : Data C.centers C.block, D.size = 9 ∧ C.siteCount = 27 ∧
      actualChords C D ∈ catalog (Neighbors C D) := by
  let D := C.boundary_of_fifteen_le (by omega)
  have hn : D.size = 9 := D.size_eq_shell_card.trans hk
  have hc := C.oneDeep_siteCount hB hk hd ha
  refine ⟨D, hn, by omega, ?_⟩
  exact actual_mem_catalog C D hd (C.all_deep_in_block_of_fifteen_le (by omega))
    (Or.inl hn)






end
end DiskCovering.N27.Lower.Classification.OneDeepGrammar
