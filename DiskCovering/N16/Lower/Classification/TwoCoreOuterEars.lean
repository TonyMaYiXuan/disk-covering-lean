module

public import DiskCovering.N16.Lower.Classification.TwoCoreActiveBoundary
public import DiskCovering.N16.Lower.Classification.TwoCoreBBChordEar

@[expose] public section

/-! Once three-step BB chords have been excluded, every actual BBB face is
an ear and an ear base has exactly one BBB face.  These results do not assume
any bound on the number of ears. -/

namespace DiskCovering.N16.Lower.Classification
open Geometry.Basic (length)

open DiskCovering.N16.Root

open DiskCovering Root DiskCovering.N16.Lower.Classification.Model
open Geometry.FiniteComplex.FiniteDirectedCycles

noncomputable section

def outerNear2 {B : ℕ} (a b : Fin B) : Prop :=
  b = finRotate B a ∨ a = finRotate B b ∨
    b = (finRotate B)^[2] a ∨ a = (finRotate B)^[2] b

def outerEarTriple {B : ℕ} (i : Fin B) : Finset (Fin B) :=
  {i,finRotate B i,(finRotate B)^[2] i}

private theorem outerTriple11 : ∀ a b c : Fin 11,
    a ≠ b → a ≠ c → b ≠ c →
    outerNear2 a b → outerNear2 a c → outerNear2 b c →
    ∃ i, ({a,b,c} : Finset (Fin 11)) = outerEarTriple i := by
  unfold outerNear2
  decide +kernel

private theorem outerTriple12 : ∀ a b c : Fin 12,
    a ≠ b → a ≠ c → b ≠ c →
    outerNear2 a b → outerNear2 a c → outerNear2 b c →
    ∃ i, ({a,b,c} : Finset (Fin 12)) = outerEarTriple i := by
  unfold outerNear2
  decide +kernel

private theorem earBase11 : ∀ i j : Fin 11,
    i ∈ outerEarTriple j → (finRotate 11)^[2] i ∈ outerEarTriple j →
      outerEarTriple i = outerEarTriple j := by
  decide +kernel

private theorem earBase12 : ∀ i j : Fin 12,
    i ∈ outerEarTriple j → (finRotate 12)^[2] i ∈ outerEarTriple j →
      outerEarTriple i = outerEarTriple j := by
  decide +kernel

private theorem earUnit11 : ∀ i j : Fin 11,
    i ∈ outerEarTriple j → finRotate 11 i ∈ outerEarTriple j →
      j = i ∨ finRotate 11 j = i := by
  decide +kernel

private theorem earUnit12 : ∀ i j : Fin 12,
    i ∈ outerEarTriple j → finRotate 12 i ∈ outerEarTriple j →
      j = i ∨ finRotate 12 j = i := by
  decide +kernel

theorem outerTriple_is_ear {B : ℕ} (hB : B = 11 ∨ B = 12)
    (a b c : Fin B) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h1 : outerNear2 a b) (h2 : outerNear2 a c) (h3 : outerNear2 b c) :
    ∃ i, ({a,b,c} : Finset (Fin B)) = outerEarTriple i := by
  rcases hB with rfl | rfl
  · exact outerTriple11 a b c hab hac hbc h1 h2 h3
  · exact outerTriple12 a b c hab hac hbc h1 h2 h3

theorem outerEarTriple_of_base {B : ℕ} (hB : B = 11 ∨ B = 12)
    (i j : Fin B) (h0 : i ∈ outerEarTriple j)
    (h2 : (finRotate B)^[2] i ∈ outerEarTriple j) :
    outerEarTriple i = outerEarTriple j := by
  rcases hB with rfl | rfl
  · exact earBase11 i j h0 h2
  · exact earBase12 i j h0 h2

theorem outerEarTriple_of_unit {B : ℕ} (hB : B = 11 ∨ B = 12)
    (i j : Fin B) (h0 : i ∈ outerEarTriple j)
    (h1 : finRotate B i ∈ outerEarTriple j) :
    j = i ∨ finRotate B j = i := by
  rcases hB with rfl | rfl
  · exact earUnit11 i j h0 h1
  · exact earUnit12 i j h0 h1

/-- An actual BB edge is an outer edge or a two-step ear base once the
independent three-step exclusion has been supplied. -/
theorem twoCore_actual_BB_near2 (ρ : ℝ) (s : TwoCoreInput ρ)
    (hno3 : ∀ i : Fin s.B, ¬ (actualLinkSkeleton s.centers).Adj
      (twoCoreOwnerAfter ρ s i 0) (twoCoreOwnerAfter ρ s i 3))
    (a b : Fin s.B)
    (hadj : (actualLinkSkeleton s.centers).Adj
      (twoCoreBoundaryOwner ρ s a) (twoCoreBoundaryOwner ρ s b)) :
    outerNear2 a b := by
  classical
  have hnxt (j : Fin s.B) : next j = finRotate s.B j := by
    apply Fin.ext
    simpa [next] using (finRotate_val j).symm
  by_cases hb : IsBoundaryEdge s.B a.val b.val
  · obtain ⟨j,h⟩ := hb
    rcases h with ⟨ha,hb⟩ | ⟨hb,ha⟩
    · have ha' : a = j := Fin.ext ha
      have hb' : b = next j := Fin.ext hb
      left
      simpa [ha',hnxt] using hb'
    · have ha' : a = next j := Fin.ext ha
      have hb' : b = j := Fin.ext hb
      right; left
      simpa [hb',hnxt] using ha'
  · obtain ⟨j,h,hdir,_⟩ := twoCore_actual_BB_chord_is_ear ρ s hno3 a b hadj hb
    rcases hdir with ⟨hj,he⟩ | ⟨hj,he⟩
    · right; right; left
      simpa [hj] using he.symm
    · right; right; right
      simpa [hj] using he.symm

/-- Every actual all-boundary Voronoi face is a three-consecutive-owner
ear.  This holds with any number of pairwise disjoint or shared-endpoint ears. -/
theorem twoCore_BBB_face_is_ear (ρ : ℝ) (s : TwoCoreInput ρ)
    (hno3 : ∀ i : Fin s.B, ¬ (actualLinkSkeleton s.centers).Adj
      (twoCoreOwnerAfter ρ s i 0) (twoCoreOwnerAfter ρ s i 3))
    (f : VoronoiFace s.centers) (hf : ∀ x ∈ f.val, x.val < s.B) :
    ∃ i : Fin s.B, f.val =
      {twoCoreOwnerAfter ρ s i 0,twoCoreOwnerAfter ρ s i 1,twoCoreOwnerAfter ρ s i 2} := by
  classical
  let a : Fin s.B := ⟨(f.labels 0).val,hf (f.labels 0) (f.labels_mem 0)⟩
  let b : Fin s.B := ⟨(f.labels 1).val,hf (f.labels 1) (f.labels_mem 1)⟩
  let c : Fin s.B := ⟨(f.labels 2).val,hf (f.labels 2) (f.labels_mem 2)⟩
  let owner := twoCoreBoundaryOwner ρ s
  have ha : owner a = f.labels 0 := Fin.ext rfl
  have hb : owner b = f.labels 1 := Fin.ext rfl
  have hc : owner c = f.labels 2 := Fin.ext rfl
  have hab : a ≠ b := by intro h; exact (f.labels.injective.ne (by decide : (0 : Fin 3) ≠ 1)) (by
    simpa [ha,hb] using congrArg owner h)
  have hac : a ≠ c := by intro h; exact (f.labels.injective.ne (by decide : (0 : Fin 3) ≠ 2)) (by
    simpa [ha,hc] using congrArg owner h)
  have hbc : b ≠ c := by intro h; exact (f.labels.injective.ne (by decide : (1 : Fin 3) ≠ 2)) (by
    simpa [hb,hc] using congrArg owner h)
  have hedge (p q : Fin 3) (hpq : p ≠ q) :
      (actualLinkSkeleton s.centers).Adj (f.labels p) (f.labels q) :=
    f.edge_is_voronoi_adjacent s.general_position.no_three p q hpq
  have h1 : outerNear2 a b := twoCore_actual_BB_near2 ρ s hno3 a b (by
    simpa only [← ha, ← hb] using hedge 0 1 (by decide))
  have h2 : outerNear2 a c := twoCore_actual_BB_near2 ρ s hno3 a c (by
    simpa only [← ha, ← hc] using hedge 0 2 (by decide))
  have h3 : outerNear2 b c := twoCore_actual_BB_near2 ρ s hno3 b c (by
    simpa only [← hb, ← hc] using hedge 1 2 (by decide))
  have hB : s.B = 11 ∨ s.B = 12 := by rcases s.counts with h | h <;> omega
  obtain ⟨i,hi⟩ := outerTriple_is_ear hB a b c hab hac hbc h1 h2 h3
  have hfset : f.val = {f.labels 0,f.labels 1,f.labels 2} :=
    f.eq_three_members (f.labels.injective.ne (by decide))
      (f.labels.injective.ne (by decide)) (f.labels.injective.ne (by decide))
      (f.labels_mem 0) (f.labels_mem 1) (f.labels_mem 2)
  refine ⟨i,?_⟩
  have himage := congrArg (fun t : Finset (Fin s.B) => t.image owner) hi
  simpa [outerEarTriple,twoCoreOwnerAfter,owner,ha,hb,hc,hfset] using himage

/-- For an actual two-step base, the corresponding ear is the only BBB
face on that same edge. -/
theorem twoCore_ear_base_unique_BBB (ρ : ℝ) (s : TwoCoreInput ρ)
    (hno3 : ∀ i : Fin s.B, ¬ (actualLinkSkeleton s.centers).Adj
      (twoCoreOwnerAfter ρ s i 0) (twoCoreOwnerAfter ρ s i 3))
    (i : Fin s.B) (ear : VoronoiFace s.centers)
    (hear : ear.val = {twoCoreOwnerAfter ρ s i 0,twoCoreOwnerAfter ρ s i 1,
      twoCoreOwnerAfter ρ s i 2})
    (f : VoronoiFace s.centers)
    (hf0 : twoCoreOwnerAfter ρ s i 0 ∈ f.val)
    (hf2 : twoCoreOwnerAfter ρ s i 2 ∈ f.val)
    (hf : ∀ x ∈ f.val, x.val < s.B) : f = ear := by
  classical
  let owner := twoCoreBoundaryOwner ρ s
  have howner := twoCoreBoundaryOwner_injective ρ s
  obtain ⟨j,hj⟩ := twoCore_BBB_face_is_ear ρ s hno3 f hf
  have himage : f.val = (outerEarTriple j).image owner := by
    simpa [outerEarTriple,twoCoreOwnerAfter,owner] using hj
  have h0 : i ∈ outerEarTriple j := by
    have hi : owner i ∈ f.val := by simpa [owner,twoCoreOwnerAfter] using hf0
    rw [himage] at hi
    obtain ⟨k,hk,he⟩ := Finset.mem_image.mp hi
    have : k = i := howner he
    simpa [this] using hk
  have h2 : (finRotate s.B)^[2] i ∈ outerEarTriple j := by
    have hi : owner ((finRotate s.B)^[2] i) ∈ f.val := by
      simpa [owner,twoCoreOwnerAfter] using hf2
    rw [himage] at hi
    obtain ⟨k,hk,he⟩ := Finset.mem_image.mp hi
    have : k = (finRotate s.B)^[2] i := howner he
    simpa [this] using hk
  have hB : s.B = 11 ∨ s.B = 12 := by rcases s.counts with h | h <;> omega
  have hsets := outerEarTriple_of_base hB i j h0 h2
  apply Subtype.ext
  rw [himage]
  have h' := congrArg (fun t : Finset (Fin s.B) => t.image owner) hsets
  rw [←h']
  simpa [outerEarTriple,twoCoreOwnerAfter,owner] using hear.symm

/-- The active side of any actual two-step ear has a unique original BBI
row, without assuming the number of ears. -/
theorem twoCore_ear_base_actual_BBI (ρ : ℝ) (s : TwoCoreInput ρ)
    (hno3 : ∀ i : Fin s.B, ¬ (actualLinkSkeleton s.centers).Adj
      (twoCoreOwnerAfter ρ s i 0) (twoCoreOwnerAfter ρ s i 3))
    (i : Fin s.B) (chord : (actualLinkSkeleton s.centers).Adj
      (twoCoreOwnerAfter ρ s i 0) (twoCoreOwnerAfter ρ s i 2)) :
    ∃! h : Fin s.faces.length, ∃ x : Fin 16, s.B ≤ x.val ∧
      faceVertices (s.faces.get h) =
        {(twoCoreOwnerAfter ρ s i 0).val,(twoCoreOwnerAfter ρ s i 2).val,x.val} := by
  classical
  let a := twoCoreOwnerAfter ρ s i 0
  let b := twoCoreOwnerAfter ρ s i 2
  obtain ⟨h,hrow,_⟩ := twoCoreShort_BBB_row2 ρ s i chord
  have hactual := (s.faces_complete _).mp (List.get_mem s.faces h)
  let ear : VoronoiFace s.centers :=
    ⟨rowSites (s.faces.get h),actualFace_sites_mem hactual⟩
  have hear : ear.val = {a,twoCoreOwnerAfter ρ s i 1,b} := by
    change rowSites (s.faces.get h) = {a,twoCoreOwnerAfter ρ s i 1,b}
    exact hrow
  have ha : a.val < s.B := by
    change ((finRotate s.B)^[0] i).val < s.B
    exact ((finRotate s.B)^[0] i).isLt
  have hb : b.val < s.B := by
    change ((finRotate s.B)^[2] i).val < s.B
    exact ((finRotate s.B)^[2] i).isLt
  have haear : a ∈ ear.val := by rw [hear]; simp
  have hbear : b ∈ ear.val := by rw [hear]; simp
  have hbowner : ∀ z ∈ ear.val, z.val < s.B := by
    intro z hz
    rw [hear] at hz
    simp only [Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    · exact ha
    · exact ((finRotate s.B)^[1] i).isLt
    · exact hb
  have hnot : ¬ IsBoundaryEdge s.B a.val b.val := by
    simpa [a,b,twoCoreOwnerAfter,twoCoreBoundaryOwner] using
      twoCore_short_chord_not_boundary ρ s i 2 (Or.inl rfl)
  have hclear : ∀ f : VoronoiFace s.centers, a ∈ f.val → b ∈ f.val → f ≠ ear →
      ¬ ∀ z ∈ f.val, z.val < s.B := by
    intro f hfa hfb hne hbbb
    apply hne
    apply twoCore_ear_base_unique_BBB ρ s hno3 i ear ?_ f hfa hfb hbbb
    simpa [a,b] using hear
  exact twoCore_ear_base_unique_BBI ρ s a b ha hb chord.ne chord hnot ear
    haear hbear hbowner hclear

/-- An actual unit boundary edge untouched by an ear has a unique original
BBI row.  The condition names the two neighboring actual ear bases. -/
theorem twoCore_non_ear_boundary_actual_BBI (ρ : ℝ) (s : TwoCoreInput ρ)
    (hno3 : ∀ i : Fin s.B, ¬ (actualLinkSkeleton s.centers).Adj
      (twoCoreOwnerAfter ρ s i 0) (twoCoreOwnerAfter ρ s i 3))
    (i : Fin s.B)
    (hclear : ∀ j : Fin s.B, (j = i ∨ finRotate s.B j = i) →
      ¬ (actualLinkSkeleton s.centers).Adj
        (twoCoreOwnerAfter ρ s j 0) (twoCoreOwnerAfter ρ s j 2)) :
    ∃! h : Fin s.faces.length, ∃ x : Fin 16, s.B ≤ x.val ∧
      faceVertices (s.faces.get h) =
        {(twoCoreOwnerAfter ρ s i 0).val,(twoCoreOwnerAfter ρ s i 1).val,x.val} := by
  classical
  apply twoCore_boundary_edge_unique_BBI ρ s i
  intro f hf0 hf1 hf
  obtain ⟨j,hj⟩ := twoCore_BBB_face_is_ear ρ s hno3 f hf
  let owner := twoCoreBoundaryOwner ρ s
  have hinj := twoCoreBoundaryOwner_injective ρ s
  have himage : f.val = (outerEarTriple j).image owner := by
    simpa [outerEarTriple,twoCoreOwnerAfter,owner] using hj
  have h0 : i ∈ outerEarTriple j := by
    have hi : owner i ∈ f.val := by simpa [owner,twoCoreOwnerAfter] using hf0
    rw [himage] at hi
    obtain ⟨k,hk,he⟩ := Finset.mem_image.mp hi
    have : k = i := hinj he
    simpa [this] using hk
  have h1 : finRotate s.B i ∈ outerEarTriple j := by
    have hi : owner (finRotate s.B i) ∈ f.val := by
      simpa [owner,twoCoreOwnerAfter] using hf1
    rw [himage] at hi
    obtain ⟨k,hk,he⟩ := Finset.mem_image.mp hi
    have : k = finRotate s.B i := hinj he
    simpa [this] using hk
  have hB : s.B = 11 ∨ s.B = 12 := by rcases s.counts with h | h <;> omega
  have hj' := outerEarTriple_of_unit hB i j h0 h1
  have hne : twoCoreOwnerAfter ρ s j 0 ≠ twoCoreOwnerAfter ρ s j 2 :=
    twoCoreOwnerAfter_ne ρ s j (a := 0) (b := 2) (by rcases s.counts with h | h <;> omega)
      (by rcases s.counts with h | h <;> omega) (by decide)
  have ha : twoCoreOwnerAfter ρ s j 0 ∈ f.val := by rw [hj]; simp
  have hb : twoCoreOwnerAfter ρ s j 2 ∈ f.val := by rw [hj]; simp
  have hedge : (actualLinkSkeleton s.centers).Adj
      (twoCoreOwnerAfter ρ s j 0) (twoCoreOwnerAfter ρ s j 2) := by
    apply f.linkTriangle.adj_of_mem_vertices (actualLinkSkeleton s.centers)
      (f.linkTriangle_valid s.general_position.no_three) hne
    · simpa only [f.linkTriangle_vertices] using ha
    · simpa only [f.linkTriangle_vertices] using hb
  exact hclear j hj' hedge

end
end DiskCovering.N16.Lower.Classification
