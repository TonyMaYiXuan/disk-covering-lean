module

public import DiskCovering.N26.Lower.Classification.CandidateMap
public import DiskCovering.Exact.Certificate.FinsetCheck

@[expose] public section

namespace DiskCovering.N26.Lower.Classification.Uniform
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.UnitDiskVoronoi (VoronoiCell)

open DiskCovering.N26.Lower.Candidate

/-- The two deep labels range over all 26 centers; the candidate map may
identify sites when the three original contact rods share one actual face. -/
structure Entry where
  core : Nat
  caps : Nat
  rev : Bool
  offset : Nat
  shellOffset : Nat
  deep₀ : Center
  deep₁ : Center
  deriving Inhabited

def modCenter (x : ℕ) : Center := ⟨x%26,by omega⟩

def site (e : Entry) (j : Center) : Center :=
  if j.val<16 then modCenter (if e.rev then (e.offset+16-j.val)%16 else (e.offset+j.val)%16)
  else if j.val<24 then modCenter (16+(if e.rev then (e.shellOffset+24-j.val)%8 else (e.shellOffset+j.val-16)%8))
  else if j.val=24 then e.deep₀ else e.deep₁

def pin (e : Entry) (i : Anchor) : Anchor :=
  ⟨(if e.rev then e.offset+15-i.val else e.offset+i.val)%16,by omega⟩

def invPin (e : Entry) (i : Anchor) : Anchor :=
  ⟨(if e.rev then e.offset+15-i.val else i.val+16-e.offset)%16,by omega⟩

def triple (a b c : Nat) : Finset Center := {modCenter a,modCenter b,modCenter c}

def mixed (cap : Nat) : List (Finset Center) :=
  (List.range 8).flatMap fun i =>
    let a := 2*i
    let b := a+1
    let c := (a+2)%16
    let s := 16+i
    let common := triple a (16+(i+7)%8) s
    if cap.testBit i then [common,triple a c s,triple a b c]
    else [common,triple a b s,triple b c s]

def centralLabels : List (Finset Center) :=
  (List.range 10).flatMap fun i => (List.range 10).flatMap fun j =>
    (List.range 10).filterMap fun k =>
      if i<j ∧ j<k then some (triple (16+i) (16+j) (16+k)) else none

def parent (core cap : Nat) : List (Finset Center) :=
  (centralLabels.zipIdx.filterMap fun (f,i) => if core.testBit i then some f else none) ++ mixed cap

def includes (e : Entry) (row : Interior) (f : Finset Center) : Bool :=
  (List.finRange 3).all (fun i => decide (site e (ownersOfTriple row i) ∈ f))

def check (e : Entry) : Bool :=
  ((List.finRange 16).all fun i => decide (invPin e (pin e i)=i ∧ pin e (invPin e i)=i)) &&
  (((List.finRange 16).all fun i =>
      if e.rev then decide (finRotate 16 (pin e (finRotate 16 i))=pin e i)
      else decide (pin e (finRotate 16 i)=finRotate 16 (pin e i))) &&
  (((List.finRange 16).all fun j => (List.finRange 2).all fun k =>
      let q := pin e (anchorOfPair j)
      let v := site e (ownersOfPair j k)
      decide (v=modCenter q.val ∨ v=modCenter (finRotate 16 q).val)) &&
  (List.finRange 20).all fun j => (parent e.core e.caps).any (includes e j)))

noncomputable section
open scoped Classical
/-- All parent faces are read in the actual uniform annulus's original labels.
    Parent completeness is needed by exclusion; this positive transport only
    needs membership of those original faces used by the constant network. -/
structure RealizationOf {R : ℝ} (D : RadialStrictVoronoiCover 26 R) (sourceFaces : List (Finset Center)) where
  arc : Anchor ≃ Fin D.B
  forward : ∀ i, arc (finRotate 16 i) = D.boundary.next (arc i)
  label : Center → Fin D.m
  outer : ∀ i : Anchor, label (modCenter i.val) = D.boundary.owner (arc i)
  faces : ∀ f ∈ sourceFaces, ∃ t : D.Face, ∀ v ∈ f, label v ∈ t.val

abbrev Realization {R : ℝ} (D : RadialStrictVoronoiCover 26 R) (core cap : Nat) :=
  RealizationOf D (parent core cap)

theorem sound {R : ℝ} (D : RadialStrictVoronoiCover 26 R) (e : Entry)
    (ok : check e = true) (T : Realization D e.core e.caps) : Nonempty (CandidateMap D) := by
  obtain ⟨hinv,hrest⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨hrot,hrest⟩ := Bool.and_eq_true_iff.mp hrest
  obtain ⟨hout,hfaces⟩ := Bool.and_eq_true_iff.mp hrest
  have inverse (i : Anchor) : invPin e (pin e i)=i ∧ pin e (invPin e i)=i :=
    of_decide_eq_true (List.all_eq_true.mp hinv i (List.mem_finRange i))
  let p : Anchor ≃ Anchor := ⟨pin e,invPin e,fun i => (inverse i).1,fun i => (inverse i).2⟩
  have inner (j : Interior) : ∃ t : D.Face, ∀ k : Fin 3, T.label (site e (ownersOfTriple j k)) ∈ t.val := by
    obtain ⟨f,hf,hinc⟩ := List.any_eq_true.mp (List.all_eq_true.mp hfaces j (List.mem_finRange j))
    obtain ⟨t,ht⟩ := T.faces f hf
    exact ⟨t,fun k => ht _ (of_decide_eq_true (List.all_eq_true.mp hinc k (List.mem_finRange k)))⟩
  choose face hface using inner
  refine ⟨{pin := p.trans T.arc, site := T.label ∘ site e, face := face, faceContact := hface,
           cyclic := ?_,boundaryContact := ?_}⟩
  · cases hr : e.rev with
    | false =>
      left; intro i
      have h := List.all_eq_true.mp hrot i (List.mem_finRange i)
      simp only [hr, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at h
      change T.arc (pin e (finRotate 16 i)) = _
      rw [h,T.forward]
      rfl
    | true =>
      right; intro i
      have h := List.all_eq_true.mp hrot i (List.mem_finRange i)
      simp only [hr, ↓reduceIte, decide_eq_true_eq] at h
      change D.boundary.next (T.arc (pin e (finRotate 16 i))) = T.arc (pin e i)
      rw [← T.forward,h]
  · intro j k
    let q := pin e (anchorOfPair j)
    have hh := List.all_eq_true.mp hout j (List.mem_finRange j)
    have h : site e (ownersOfPair j k) = modCenter q.val ∨
       site e (ownersOfPair j k) = modCenter (finRotate 16 q).val :=
      of_decide_eq_true (List.all_eq_true.mp hh k (List.mem_finRange k))
    change VoronoiCell D.center (T.label (site e (ownersOfPair j k))) (D.boundary.switch (T.arc q))
    rcases h with h | h
    · rw [h,T.outer]; exact (D.boundary.switch_cells _).1
    · rw [h,T.outer,T.forward]; exact (D.boundary.switch_cells _).2

end
end DiskCovering.N26.Lower.Classification.Uniform
