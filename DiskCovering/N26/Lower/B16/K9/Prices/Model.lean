module

public import DiskCovering.N26.Lower.B16.CoreArea.Model
public import DiskCovering.N26.Lower.B16.Ring.Ordinary

@[expose] public section

namespace DiskCovering.N26.Lower.B16.K9.Prices.Residual.B16NinePrices
open DiskCovering.N26.Lower.Exact (workingUpper)
open DiskCovering.N26.Lower.Residual (price)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (length)

open DiskCovering.N26.Lower.Candidate DiskCovering.N26.Lower.Classification Classification.Uniform Classification.ActualCentral
open Ring.Residual.B16Ring Uniform.Residual.B16Uniform CoreArea.Residual.B16CoreArea Exact.Certificate.CompactStream DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open scoped Classical

structure Entry where
  word : List Nat
  central : Nat
  caps : List Nat
  price : Price

/-- Every active owner in a fan pays its actual SOO face. A deleted single
ear also contributes its original all-owner triangle. -/
def capFaces (w : List Nat) (m : Nat) : List (Finset Center) :=
  if m=0 then ordinaryFaces w else
    (List.range w.length).flatMap fun i =>
      (List.range (w.getD i 0)).flatMap fun t =>
        let a := (B15.Macro.Residual.B15Macro.advanceBefore w i+t)%16
        let b := (a+1)%16
        let c := (a+2)%16
        if m.testBit a then [] else if m.testBit b then
          [Classification.Uniform.triple a c (16+i),Classification.Uniform.triple a b c]
        else [Classification.Uniform.triple a b (16+i)]

def Entry.chart (e : Entry) (m : Nat) : List (Finset Center) :=
  centralNet (wordPins e.word) e.central ++ capFaces e.word m

def Entry.check (e : Entry) : Bool :=
  e.price.check && e.caps.all fun m => present e.price.packet (e.chart m)

def readEntry : Reader Entry := fun cursor => do
  let (w,c) ← readList readNat cursor
  let (n,c) ← readNat c
  let (ms,c) ← readList readNat c
  let (p,c) ← readPrice c
  return (⟨w,n,ms,p⟩,c)

def entries (code : Payload) := (parse code (readList readEntry)).getD []
def checked (code : Payload) : Bool :=
  match parse code (readList readEntry) with | none => false | some es => es.all Entry.check

theorem entry_ok {code : Payload} (hc : checked code=true) {e : Entry} (he : e∈entries code) :
    e.check=true := by
  cases hp : parse code (readList readEntry) with
  | none => simp [checked,hp] at hc
  | some es =>
    have ok : es.all Entry.check=true := by simpa [checked,hp] using hc
    exact List.all_eq_true.mp ok _ (by simpa [entries,hp] using he)

/-- Bind the common network for this cap family to the original covered
triangulation, including all nine central faces and the original boundary cycle. -/
theorem excludes {R : ℝ} {D : RadialStrictVoronoiCover 26 R} (e : Entry) (ok : e.check=true)
    {m : Nat} (mem : m∈e.caps) {fs : List (Finset Center)} (T : RealizationOf D fs)
    (hit : ∀f∈e.chart m,f∈fs) (cap : R≤workingUpper) : False := by
  obtain ⟨paid,boxes⟩ := Bool.and_eq_true_iff.mp ok
  have chartFits := List.all_eq_true.mp boxes _ mem
  apply CoreArea.Residual.B16CoreArea.sound e.price paid T _ cap
  exact List.all_eq_true.mpr fun f hf =>
    decide_eq_true (hit _ (of_decide_eq_true (List.all_eq_true.mp chartFits _ hf)))

theorem uncapped {R : ℝ} (D : RadialStrictVoronoiCover 26 R) (A : Frame D.center D.rho D.boundary)
    (hb : D.B=16) (full : originalBlock A.root=interiorSites D.center) (uncap : IsEmpty (OwnerFace D.center))
    (cut : Fin A.rim.size) (small : A.rim.size≤10) (cap : R≤workingUpper) (e : Entry) (ok : e.check=true)
    (mem : 0∈e.caps) (wordEq : e.word=word D A hb cut) (codeEq : e.central=centralCode D A hb cut) :
    False := by
  obtain ⟨T⟩ := all_faces_real D A hb cut small full
  apply excludes e ok mem T _ cap
  intro f hf
  simp only [Entry.chart,capFaces,wordEq,codeEq,pins_eq] at hf
  rcases List.mem_append.mp hf with hc|hf
  · exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl hc)))
  · exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inr (ordinary_real D A hb full uncap cut f hf))))

open Uniform.Residual.B16Uniform.Census Minimality.FullRim DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles DiskCovering.Geometry.Rod.FiniteDirectedCycles

/-- Recover the entire positive nine-shell central triangulation at each
choice of the starting rim dart. The remaining interior label is always the
same true deep site in the given cover. -/
theorem nine_faces_complete {R : ℝ} (D : RadialStrictVoronoiCover 26 R)
    (A : Frame D.center D.rho D.boundary) (hb : D.B=16) (cut : Fin A.rim.size)
    (nine : A.rim.size=9) (ten : (originalBlock A.root).card=10) :
    let l := Ring.Residual.B16Ring.label D A hb cut ∘ centerLabel
    Function.Injective l ∧ Finset.univ.image l=originalBlock A.root ∧
      ((Finset.univ : Finset Face).filter (fun f => (centralCode D A hb cut).testBit f.val=true)).image
        (fun f => (Uniform.Residual.B16Uniform.Census.triple f).image l)=DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets D.center (originalBlock A.root) := by
  let l := Ring.Residual.B16Ring.label D A hb cut ∘ centerLabel
  have shell (i : Label) (hi : i.val<9) : l i=A.rim.vertex (rotateAt cut ⟨i.val,by omega⟩) := by
    have small : 16+i.val<16+A.rim.size := by omega
    have outer : ¬16+i.val<16 := by omega
    simp only [l,Function.comp_apply,centerLabel,Ring.Residual.B16Ring.label,ite_eq_right outer,ite_eq_left small,
      Nat.add_sub_cancel_left]
    rfl
  have root (i : Label) (hi : ¬i.val<9) : l i=A.root.val := by
    have small : ¬16+i.val<16+A.rim.size := by omega
    have outer : ¬16+i.val<16 := by omega
    have rest : ¬(A.rim.size=8 ∧ (originalBlock A.root).card=10) := by omega
    simp only [l,Function.comp_apply,centerLabel,Ring.Residual.B16Ring.label,ite_eq_right outer,ite_eq_right small,dite_eq_right rest]
  have apart (j : Fin A.rim.size) : A.rim.vertex j≠A.root.val := by
    intro eq
    exact A.rootDeep (eq ▸ (Finset.mem_inter.mp (A.rim.vertex_mem _)).2)
  have inj : Function.Injective l := by
    intro i j eq
    by_cases si : i.val<9 <;> by_cases sj : j.val<9
    · rw [shell i si,shell j sj] at eq
      exact Fin.ext (congrArg (fun x : Fin A.rim.size => x.val) ((rotateAt_bijective cut).1 (A.rim.vertex.injective eq)))
    · rw [shell i si,root j sj] at eq
      exact (apart _ eq).elim
    · rw [root i si,shell j sj] at eq
      exact (apart _ eq.symm).elim
    · exact Fin.ext (by have := i.isLt; have := j.isLt; omega)
  have onto : Finset.univ.image l=originalBlock A.root := by
    apply Finset.eq_of_subset_of_card_le
    · intro v hv
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hv
      by_cases hi : i.val<9
      · rw [shell i hi]
        exact (Finset.mem_inter.mp (A.rim.vertex_mem _)).1
      · rw [root i hi]
        exact origin_mem A.root
    · rw [Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_fin,ten]
  have bits : ((Finset.univ : Finset Face).filter fun f => (centralCode D A hb cut).testBit f.val=true) =
      realFaces (A:=A) l := by
    ext f
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,centralCode,DiskCovering.N26.Lower.B16.K9.Residual.B16Nine.bit_faces,l]
  exact ⟨inj,onto,by rw [bits]; exact Uniform.Residual.B16Uniform.Census.allFaces l inj onto⟩

end DiskCovering.N26.Lower.B16.K9.Prices.Residual.B16NinePrices
