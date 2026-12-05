module

public import DiskCovering.N26.Lower.B16.ReflectedWords.Catalog
public import DiskCovering.N26.Lower.B16.Spatial.Catalog
public import DiskCovering.N26.Lower.B16.Uniform.Saturated

@[expose] public section

namespace DiskCovering.N26.Residual.B16Bare
open Classification Classification.ActualCentral Classification.Uniform B16Ring B16Uniform
open B15Macro B16UncappedWords CentralRootBlock TwoLayerBoundaryCount FiniteDirectedCycles Minimality.FullRim

def bare (w : List Nat) := ringFaces (wordPins w) ++ ordinaryFaces w

noncomputable section
variable {R : ℝ} (D : RadialStrictVoronoiCover 26 R) (A : Frame D.center D.rho D.boundary)
  (hb : D.B=16)

theorem word_rotate (b : Fin A.rim.size) (j : Nat) :
    (word D A hb b).rotate j=word D A hb (sector A b j) := by
  apply List.ext_getElem
  · simp [B16Ring.word,B15Macro.supportWord]
  · intro i h₁ h₂
    rw [List.getElem_rotate]
    simp only [B16Ring.word,B15Macro.supportWord,List.length_ofFn,List.getElem_ofFn]
    apply congrArg (Winding.step D A hb)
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
  apply B16Uniform.Census.uniform_advance_forces D A hm hb ten s8 _ cap
  intro i
  obtain ⟨k,hk⟩ := (rotateAt_bijective cut).surjective i
  have mem : Winding.step D A hb i∈word D A hb cut := by
    apply List.mem_ofFn.mpr
    exact ⟨k,congrArg (Winding.step D A hb) hk⟩
  rw [h] at mem
  exact (uncapped_step D A hb full uncap i).symm.trans (List.mem_replicate.mp mem).2

end

abbrev Name := Nat × List Nat
def names (a : Name) := a.2
def unpack : Nat → Nat → List Nat
  | 0,_ => []
  | k+1,n => n%17 :: unpack k (n/17)

def readName : CompactData.Reader Name := fun c => do
  let (kind,c) ← CompactData.readNat c
  let (digits,c) ← CompactData.readNat c
  return ((kind,unpack 8 digits),c)

def listNames (p : CompactData.Payload) :=
  (CompactData.parse p (CompactData.readList readName)).getD []

def marked (w : List Nat) := w∈B16PentagonWords.explicitWords ∨ w∈B16ReflectedWords.words

abbrev Route := Nat × Nat

def readRoute : CompactData.Reader Route := fun c => do
  let (j,c) ← CompactData.readNat c
  let (i,c) ← CompactData.readNat c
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

end DiskCovering.N26.Residual.B16Bare
