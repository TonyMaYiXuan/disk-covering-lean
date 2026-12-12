module

public import DiskCovering.N16.Lower.Classification.CanonicalFaces
public import DiskCovering.N16.Lower.Classification.FaceSides

@[expose] public section

/-! Bind sorted actual-face rows back to the underlying Voronoi face set. -/

namespace DiskCovering.N16.Lower.Classification
open Geometry.Basic (length)

open DiskCovering.N16.Root

open DiskCovering.N16.Lower.Classification.Model

noncomputable section

def rowSites (f : Face) : Finset (Fin 16) :=
  {⟨f.1 % 16, Nat.mod_lt _ (by decide)⟩,
    ⟨f.2.1 % 16, Nat.mod_lt _ (by decide)⟩,
    ⟨f.2.2 % 16, Nat.mod_lt _ (by decide)⟩}

/-- Forgetting the bounded `Fin` wrappers recovers the original row. -/
theorem rowSites_values (f : Face) (h0 : f.1 < 16)
    (h1 : f.2.1 < 16) (h2 : f.2.2 < 16) :
    (rowSites f).image Fin.val = faceVertices f := by
  classical
  simp [rowSites, faceVertices, Nat.mod_eq_of_lt h0,
    Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2]

theorem rowSites_mem_iff (f : Face) (h0 : f.1 < 16)
    (h1 : f.2.1 < 16) (h2 : f.2.2 < 16) (i : Fin 16) :
    i ∈ rowSites f ↔ i.val ∈ faceVertices f := by
  rw [←rowSites_values f h0 h1 h2]
  constructor
  · intro hi
    exact Finset.mem_image.mpr ⟨i, hi, rfl⟩
  · intro hi
    obtain ⟨j, hj, heq⟩ := Finset.mem_image.mp hi
    have hj' : j = i := Fin.ext heq
    simpa [hj'] using hj

/-- Two strictly ordered bounded rows denoting the same sites are identical. -/
theorem sorted_rows_eq_of_sites {f g : Face}
    (hf : f.1 < f.2.1 ∧ f.2.1 < f.2.2 ∧ f.2.2 < 16)
    (hg : g.1 < g.2.1 ∧ g.2.1 < g.2.2 ∧ g.2.2 < 16)
    (he : rowSites f = rowSites g) : f = g := by
  have he' := congrArg (fun s : Finset (Fin 16) => s.image Fin.val) he
  rw [rowSites_values f (by omega) (by omega) hf.2.2,
    rowSites_values g (by omega) (by omega) hg.2.2] at he'
  rcases f with ⟨a,b,c⟩
  rcases g with ⟨d,e,f⟩
  dsimp only at hf hg
  have ha : a = d ∨ a = e ∨ a = f := by
    have h : a ∈ faceVertices (d,e,f) := by rw [←he']; simp [faceVertices]
    simpa [faceVertices] using h
  have hb : b = d ∨ b = e ∨ b = f := by
    have h : b ∈ faceVertices (d,e,f) := by rw [←he']; simp [faceVertices]
    simpa [faceVertices] using h
  have hc : c = d ∨ c = e ∨ c = f := by
    have h : c ∈ faceVertices (d,e,f) := by rw [←he']; simp [faceVertices]
    simpa [faceVertices] using h
  have hd : d = a ∨ d = b ∨ d = c := by
    have h : d ∈ faceVertices (a,b,c) := by rw [he']; simp [faceVertices]
    simpa [faceVertices] using h
  have he : e = a ∨ e = b ∨ e = c := by
    have h : e ∈ faceVertices (a,b,c) := by rw [he']; simp [faceVertices]
    simpa [faceVertices] using h
  have hh : f = a ∨ f = b ∨ f = c := by
    have h : f ∈ faceVertices (a,b,c) := by rw [he']; simp [faceVertices]
    simpa [faceVertices] using h
  have had : a = d := by omega
  have hbe : b = e := by omega
  have hcf : c = f := by omega
  simp [had, hbe, hcf]

def VoronoiFace.canonicalRow {centers : Fin 16 → Point}
    (f : VoronoiFace centers) : Face :=
  ((f.labels 0).val, (f.labels 1).val, (f.labels 2).val)

theorem VoronoiFace.canonicalRow_actual {centers : Fin 16 → Point}
    (hnoThree : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      SitePerturbationCurve.orientation (centers i) (centers j) (centers k) ≠ 0)
    (f : VoronoiFace centers) : ActualFace centers f.canonicalRow := by
  have h01 : (f.labels 0).val < (f.labels 1).val := f.labels.strictMono (by decide)
  have h12 : (f.labels 1).val < (f.labels 2).val := f.labels.strictMono (by decide)
  have h0 := f.witness_mem hnoThree (f.labels 0) (f.labels_mem 0)
  have h1 := f.witness_mem hnoThree (f.labels 1) (f.labels_mem 1)
  have h2 := f.witness_mem hnoThree (f.labels 2) (f.labels_mem 2)
  exact ⟨f.labels 0, f.labels 1, f.labels 2, rfl, h01, h12, f.witness,
    h0.1, le_antisymm (h0.2 _) (h1.2 _), le_antisymm (h0.2 _) (h2.2 _), h0.2⟩

theorem VoronoiFace.canonicalRow_sites {centers : Fin 16 → Point}
    (f : VoronoiFace centers) : rowSites f.canonicalRow = f.val := by
  classical
  have hv := f.eq_three_members
    (f.labels.injective.ne (by decide : (0 : Fin 3) ≠ 1))
    (f.labels.injective.ne (by decide : (0 : Fin 3) ≠ 2))
    (f.labels.injective.ne (by decide : (1 : Fin 3) ≠ 2))
    (f.labels_mem 0) (f.labels_mem 1) (f.labels_mem 2)
  rw [hv]
  simp [rowSites, VoronoiFace.canonicalRow, Nat.mod_eq_of_lt]

/-- Every canonical actual row is the complete site set of a real face. -/
theorem actualFace_sites_mem {centers : Fin 16 → Point} {f : Face}
    (hf : ActualFace centers f) : rowSites f ∈ voronoiFaces centers := by
  classical
  have hb := actualFace_bounds hf
  obtain ⟨p, hp, hcell⟩ := actualFace_common_witness hf
  have h0 : f.1 < 16 := by omega
  have h1 : f.2.1 < 16 := by omega
  have h2 : f.2.2 < 16 := hb.2.2
  let a : Fin 16 := ⟨f.1, h0⟩
  let b : Fin 16 := ⟨f.2.1, h1⟩
  let c : Fin 16 := ⟨f.2.2, h2⟩
  have hab : a ≠ b := by intro h; have := congrArg Fin.val h; dsimp [a,b] at this; omega
  have hac : a ≠ c := by intro h; have := congrArg Fin.val h; dsimp [a,c] at this; omega
  have hbc : b ≠ c := by intro h; have := congrArg Fin.val h; dsimp [b,c] at this; omega
  have hsites : rowSites f = {a,b,c} := by
    simp [rowSites, a, b, c, Nat.mod_eq_of_lt h0, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2]
  rw [hsites]
  apply (mem_voronoiFaces_iff centers _).mpr
  refine ⟨by simp [hab, hac, hbc], p, ?_⟩
  intro i hi
  apply hcell i
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl <;> simp [faceVertices, a, b, c]

/-- Actual sorted rows and actual Voronoi faces are in bijection by site set. -/
theorem canonicalFaces_to_voronoi {centers : Fin 16 → Point}
    (hnoThree : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      SitePerturbationCurve.orientation (centers i) (centers j) (centers k) ≠ 0) :
    (canonicalFaces centers).toFinset.image rowSites = voronoiFaces centers := by
  classical
  ext s
  constructor
  · intro hs
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hs
    exact actualFace_sites_mem ((canonicalFaces_complete centers f).mp (List.mem_toFinset.mp hf))
  · intro hs
    let f : VoronoiFace centers := ⟨s, hs⟩
    apply Finset.mem_image.mpr
    refine ⟨f.canonicalRow, List.mem_toFinset.mpr ?_, ?_⟩
    · exact (canonicalFaces_complete centers _).mpr (f.canonicalRow_actual hnoThree)
    · exact f.canonicalRow_sites

theorem canonicalFaces_length_eq_actual {centers : Fin 16 → Point}
    (hnoThree : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      SitePerturbationCurve.orientation (centers i) (centers j) (centers k) ≠ 0) :
    (canonicalFaces centers).length = (voronoiFaces centers).card := by
  classical
  have hinj : Set.InjOn rowSites (↑(canonicalFaces centers).toFinset : Set Face) := by
    intro f hf g hg he
    have hf' := actualFace_bounds ((canonicalFaces_complete centers f).mp (List.mem_toFinset.mp hf))
    have hg' := actualFace_bounds ((canonicalFaces_complete centers g).mp (List.mem_toFinset.mp hg))
    exact sorted_rows_eq_of_sites hf' hg' he
  have hcard := Finset.card_image_iff.mpr hinj
  rw [canonicalFaces_to_voronoi hnoThree] at hcard
  simpa [List.toFinset_card_of_nodup (canonicalFaces_nodup centers)] using hcard.symm

/-- The list-level edge multiplicity is exactly the real Voronoi pair-face
count, including the original geometric face identities. -/
theorem canonicalFaces_edgeCount {centers : Fin 16 → Point}
    (hnoThree : ∀ i j k, i ≠ j → j ≠ k → i ≠ k →
      SitePerturbationCurve.orientation (centers i) (centers j) (centers k) ≠ 0)
    (a b : Fin 16) (hne : a ≠ b) :
    edgeCount (canonicalFaces centers) a.val b.val =
      (voronoiPairFaces centers a b).card := by
  classical
  have hneval : a.val ≠ b.val := fun h => hne (Fin.ext h)
  let rows := (canonicalFaces centers).filter
    (fun f => decide (a.val ≠ b.val ∧ a.val ∈ faceVertices f ∧ b.val ∈ faceVertices f))
  have hrow (f : Face) (hf : f ∈ canonicalFaces centers) (i : Fin 16) :
      i ∈ rowSites f ↔ i.val ∈ faceVertices f := by
    have hb := actualFace_bounds ((canonicalFaces_complete centers f).mp hf)
    exact rowSites_mem_iff f (by omega) (by omega) hb.2.2 i
  have himage : rows.toFinset.image rowSites = voronoiPairFaces centers a b := by
    ext s
    constructor
    · intro hs
      obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hs
      have hfm : f ∈ canonicalFaces centers ∧
          a.val ≠ b.val ∧ a.val ∈ faceVertices f ∧ b.val ∈ faceVertices f := by
        simpa [rows] using (List.mem_toFinset.mp hf)
      have hface := actualFace_sites_mem ((canonicalFaces_complete centers f).mp hfm.1)
      apply Finset.mem_filter.mpr
      exact ⟨hface, (hrow f hfm.1 a).mpr hfm.2.2.1,
        (hrow f hfm.1 b).mpr hfm.2.2.2⟩
    · intro hs
      have hs' : s ∈ voronoiFaces centers ∧ a ∈ s ∧ b ∈ s := by
        simpa [voronoiPairFaces, Geometry.UnitDiskVoronoi.voronoiPairFaces] using hs
      have hsimage : s ∈ (canonicalFaces centers).toFinset.image rowSites := by
        rw [canonicalFaces_to_voronoi hnoThree]
        exact hs'.1
      obtain ⟨f, hf, hfs⟩ := Finset.mem_image.mp hsimage
      have hf' : f ∈ canonicalFaces centers := List.mem_toFinset.mp hf
      have ha : a ∈ rowSites f := by rw [hfs]; exact hs'.2.1
      have hb : b ∈ rowSites f := by rw [hfs]; exact hs'.2.2
      apply Finset.mem_image.mpr
      refine ⟨f, List.mem_toFinset.mpr ?_, hfs⟩
      apply List.mem_filter.mpr
      exact ⟨hf', decide_eq_true ⟨hneval, (hrow f hf' a).mp ha, (hrow f hf' b).mp hb⟩⟩
  have hinj : Set.InjOn rowSites (↑rows.toFinset : Set Face) := by
    intro f hf g hg he
    have hf' : f ∈ canonicalFaces centers := (List.mem_filter.mp (List.mem_toFinset.mp hf)).1
    have hg' : g ∈ canonicalFaces centers := (List.mem_filter.mp (List.mem_toFinset.mp hg)).1
    exact sorted_rows_eq_of_sites
      (actualFace_bounds ((canonicalFaces_complete centers f).mp hf'))
      (actualFace_bounds ((canonicalFaces_complete centers g).mp hg')) he
  have hcard := Finset.card_image_iff.mpr hinj
  rw [himage] at hcard
  change rows.length = (voronoiPairFaces centers a b).card
  rw [←List.toFinset_card_of_nodup ((canonicalFaces_nodup centers).filter _), ←hcard]

end
end DiskCovering.N16.Lower.Classification
