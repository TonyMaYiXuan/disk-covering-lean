module

public import DiskCovering.N26.Lower.B16.ReflectedWords.Catalog
public import DiskCovering.N26.Lower.B16.Spatial.Catalog
public import DiskCovering.N26.Lower.B16.Uniform.Saturated

@[expose] public section

namespace DiskCovering.N26.Lower.B16.Bare.Residual.B16Bare
open DiskCovering.N26.Lower.Exact (workingUpper)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N26.Lower.Classification Classification.ActualCentral Classification.Uniform Ring.Residual.B16Ring Uniform.Residual.B16Uniform
open B15.Macro.Residual.B15Macro UncappedWords.Residual.B16UncappedWords DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles DiskCovering.Geometry.Rod.FiniteDirectedCycles Minimality.FullRim

def bare (w : List Nat) := ringFaces (wordPins w) ++ ordinaryFaces w

noncomputable section
variable {R : ℝ} (D : RadialStrictVoronoiCover 26 R) (A : Frame D.center D.rho D.boundary)
  (hb : D.B=16)

theorem word_rotate (b : Fin A.rim.size) (j : Nat) :
    (word D A hb b).rotate j=word D A hb (sector A b j) := by
  apply List.ext_getElem
  · simp [Ring.Residual.B16Ring.word,B15.Macro.Residual.B15Macro.supportWord]
  · intro i h₁ h₂
    rw [List.getElem_rotate]
    simp only [Ring.Residual.B16Ring.word,B15.Macro.Residual.B15Macro.supportWord,List.length_ofFn,List.getElem_ofFn]
    apply congrArg (Ring.Residual.B16Ring.Winding.step D A hb)
    apply Fin.ext
    simp only [sector,finRotate_iterate_val,Nat.add_mod_mod,Nat.mod_add_mod]
    rw [Nat.add_assoc,Nat.add_comm j i]

theorem labelled_bare (cut : Fin A.rim.size) (s8 : A.rim.size=8)
    (full : originalBlock A.root=interiorSites D.center) (uncap : IsEmpty (OwnerFace D.center)) :
    ∃ T : RealizationOf D (bare (word D A hb cut)),T.label=label D A hb cut := by
  apply labelled_full_faces D A hb full cut (by omega)
  intro f mem
  rcases List.mem_append.mp mem with rim|outer
  · exact List.mem_append_left _ (List.mem_append_left _ (by simpa only [pins_eq] using rim))
  · exact List.mem_append_right _ (ordinary_real D A hb full uncap cut f outer)

theorem actual_bare (cut : Fin A.rim.size) (s8 : A.rim.size=8)
    (full : originalBlock A.root=interiorSites D.center) (uncap : IsEmpty (OwnerFace D.center)) :
    Nonempty (RealizationOf D (bare (word D A hb cut))) :=
  ⟨(labelled_bare D A hb cut s8 full uncap).choose⟩

theorem constant_forces (hm : D.m=26) (cut : Fin A.rim.size) (s8 : A.rim.size=8)
    (ten : (originalBlock A.root).card=10) (full : originalBlock A.root=interiorSites D.center)
    (uncap : IsEmpty (OwnerFace D.center)) (cap : R≤workingUpper)
    (h : word D A hb cut=List.replicate 8 2) : Nonempty (CandidateMap D) := by
  apply Uniform.Residual.B16Uniform.Census.uniform_advance_forces D A hm hb ten s8 _ cap
  intro i
  obtain ⟨k,hk⟩ := (rotateAt_bijective cut).surjective i
  have mem : Ring.Residual.B16Ring.Winding.step D A hb i∈word D A hb cut := by
    apply List.mem_ofFn.mpr
    exact ⟨k,congrArg (Ring.Residual.B16Ring.Winding.step D A hb) hk⟩
  rw [h] at mem
  exact (uncapped_step D A hb full uncap i).symm.trans (List.mem_replicate.mp mem).2

end

abbrev Name := Nat × List Nat
def names (a : Name) := a.2
def unpack : Nat → Nat → List Nat
  | 0,_ => []
  | k+1,n => n%17 :: unpack k (n/17)

def readName : Exact.Certificate.CompactStream.Reader Name := fun c => do
  let (kind,c) ← Exact.Certificate.CompactStream.readNat c
  let (digits,c) ← Exact.Certificate.CompactStream.readNat c
  return ((kind,unpack 8 digits),c)

def listNames (p : Exact.Certificate.CompactStream.Payload) :=
  (Exact.Certificate.CompactStream.parse p (Exact.Certificate.CompactStream.readList readName)).getD []

def marked (w : List Nat) := w∈PentagonWords.Residual.B16PentagonWords.explicitWords ∨ w∈ReflectedWords.Residual.B16ReflectedWords.words

abbrev Route := Nat × Nat

def readRoute : Exact.Certificate.CompactStream.Reader Route := fun c => do
  let (j,c) ← Exact.Certificate.CompactStream.readNat c
  let (i,c) ← Exact.Certificate.CompactStream.readNat c
  return ((j,i),c)

def fits (entries : Array Name) (w : List Nat) (r : Route) : Bool :=
  match entries[r.2]? with
  | none => false
  | some e => decide (w.rotate r.1=e.2)

def routeList (entries : Array Name) : List (List Nat) → List Route → Bool
  | [],[] => true
  | w::ws,r::rs => fits entries w r && routeList entries ws rs
  | _,_ => false

theorem lookup {es : List Name} {ws : List (List Nat)} {rs : List Route}
    (pass : routeList es.toArray ws rs=true) {w : List Nat} (mem : w∈ws) :
    ∃ j e,e∈es ∧ w.rotate j=e.2 := by
  induction ws generalizing rs with
  | nil => simp at mem
  | cons v vs ih =>
    cases rs with
    | nil => simp [routeList] at pass
    | cons r rs =>
      obtain ⟨hit,rest⟩ := Bool.and_eq_true_iff.mp pass
      rcases List.mem_cons.mp mem with rfl|tail
      · cases h : es.toArray[r.2]? with
        | none => simp [fits,h] at hit
        | some e =>
          exact ⟨r.1,e,List.mem_of_getElem? (by simpa only [List.getElem?_toArray] using h),
            of_decide_eq_true (by simpa only [fits,h] using hit)⟩
      · exact ih rest tail

end DiskCovering.N26.Lower.B16.Bare.Residual.B16Bare
