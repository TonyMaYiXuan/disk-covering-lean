module

public import DiskCovering.N12.Lower.Classification.CodeInjective
public import DiskCovering.N12.Lower.Classification.RootCounts
public import Mathlib.Data.List.Sort
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Sum

@[expose] public section

/-! Finite state spaces for labelled legal disks.  States identify only the
irrelevant ordering of a complete face list; boundary and interior labels
remain fixed.  The two-edge empty object is a separate explicit sentinel.
The final counting lemmas are ordinary finite injections and subtraction
of a proved bad-state lower bound. -/

namespace DiskCovering.N12.Lower.Classification
open Geometry.Basic (length)
open DiskCovering.N12.Lower.Energy.Metric
open scoped BigOperators

def stateFaceCount (B I : ℕ) : ℕ := B+2*I-2
def stateBound (B I : ℕ) : ℕ := ((B+I)^3)^(stateFaceCount B I)

theorem LegalDisk.face_length {B I : ℕ} {fs : List Face}
    (h : LegalDisk B I fs) : fs.length = stateFaceCount B I := by
  have he := h.euler_faces
  have hb := h.boundary_ge_three
  unfold stateFaceCount
  omega

theorem littleEndian_lt {base : ℕ} (_hb : 0 < base) (xs : List ℕ)
    (hx : ∀ a ∈ xs, a < base) : littleEndian base xs < base^xs.length := by
  induction xs with
  | nil => simp [littleEndian]
  | cons a xs ih =>
      have ha := hx a (by simp)
      have ht := ih (fun b hh => hx b (by simp [hh]))
      have hm := Nat.mul_le_mul_left base (Nat.succ_le_of_lt ht)
      simp only [littleEndian,List.length_cons,pow_succ]
      nlinarith

theorem stateCode_lt_length {B I : ℕ} (hN : 0 < B+I) (fs : List Face)
    (hf : ∀ f ∈ fs, f.a < f.b ∧ f.b < f.c ∧ f.c < B+I) :
    stateCode B I fs < ((B+I)^3)^fs.length := by
  let xs := (fs.map (faceCode (B+I))).mergeSort (fun a b => decide (a ≤ b))
  have hd (d : ℕ) (hh : d ∈ xs.reverse) : d < (B+I)^3 := by
    have hm : d ∈ fs.map (faceCode (B+I)) :=
      List.mem_mergeSort.mp (List.mem_reverse.mp hh)
    obtain ⟨f,hf',rfl⟩ := List.mem_map.mp hm
    have h := hf f hf'
    exact faceCode_lt f ⟨h.1.trans (h.2.1.trans h.2.2),h.2.1.trans h.2.2,h.2.2⟩
  have he := littleEndian_lt (pow_pos hN 3) xs.reverse hd
  change xs.foldl (fun a b => a*(B+I)^3+b) 0 < _
  rw [foldCode_eq]
  simpa [xs] using he

theorem LegalDisk.code_lt {B I : ℕ} {fs : List Face}
    (h : LegalDisk B I fs) : stateCode B I fs < stateBound B I := by
  have hN : 0 < B+I := by have hb := h.boundary_ge_three; omega
  simpa only [stateBound,h.face_length] using stateCode_lt_length hN fs h.sorted_faces

theorem stateCode_perm {B I : ℕ} {fs gs : List Face} (h : fs.Perm gs) :
    stateCode B I fs = stateCode B I gs := by
  let cmp : ℕ → ℕ → Bool := fun a b => decide (a ≤ b)
  have hp := ((List.mergeSort_perm (fs.map (faceCode (B+I))) cmp).trans
    (h.map (faceCode (B+I)))).trans
      (List.mergeSort_perm (gs.map (faceCode (B+I))) cmp).symm
  have hs := List.Perm.eq_of_sortedLE List.sortedLE_mergeSort List.sortedLE_mergeSort hp
  unfold stateCode
  rw [hs]

def LegalState (B I : ℕ) :=
  {c : Fin (stateBound B I) // ∃ fs : List Face,
    LegalDisk B I fs ∧ stateCode B I fs = c.val}

instance (B I : ℕ) : Finite (LegalState B I) := by
  unfold LegalState
  infer_instance

noncomputable instance (B I : ℕ) : Fintype (LegalState B I) := Fintype.ofFinite _

noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p
namespace LegalState
variable {B I : ℕ}

def code (s : LegalState B I) : ℕ := s.val.val
def faces (s : LegalState B I) : List Face := Classical.choose s.property

theorem legal (s : LegalState B I) : LegalDisk B I s.faces :=
  (Classical.choose_spec s.property).1

theorem code_faces (s : LegalState B I) : stateCode B I s.faces = s.code :=
  (Classical.choose_spec s.property).2

def ofFaces {fs : List Face} (h : LegalDisk B I fs) : LegalState B I :=
  ⟨⟨stateCode B I fs,h.code_lt⟩,fs,h,rfl⟩

@[simp] theorem code_ofFaces {fs : List Face} (h : LegalDisk B I fs) :
    (ofFaces h).code = stateCode B I fs := rfl

theorem eq_of_code_eq {s t : LegalState B I} (h : s.code = t.code) : s = t := by
  apply Subtype.ext
  exact Fin.ext h

theorem faces_perm_of_code_eq {s t : LegalState B I} (h : s.code = t.code) :
    s.faces.Perm t.faces := by
  apply stateCode_eq_implies_perm
    (by have hb := s.legal.boundary_ge_three; omega)
    (s.legal.face_length.trans t.legal.face_length.symm)
    s.legal.sorted_faces t.legal.sorted_faces
  rw [s.code_faces,t.code_faces,h]

theorem eq_of_faces_perm {s t : LegalState B I} (h : s.faces.Perm t.faces) : s = t := by
  apply eq_of_code_eq
  rw [← s.code_faces,← t.code_faces]
  exact stateCode_perm h

theorem faces_perm_ofFaces {fs : List Face} (h : LegalDisk B I fs) :
    (ofFaces h).faces.Perm fs := by
  apply stateCode_eq_implies_perm
    (by have hb := h.boundary_ge_three; omega)
    ((ofFaces h).legal.face_length.trans h.face_length.symm)
    (ofFaces h).legal.sorted_faces h.sorted_faces
  exact (ofFaces h).code_faces

theorem ofFaces_eq_iff {fs gs : List Face} (hf : LegalDisk B I fs)
    (hg : LegalDisk B I gs) : ofFaces hf = ofFaces hg ↔ fs.Perm gs := by
  constructor
  · intro he
    have hc : stateCode B I fs = stateCode B I gs := congrArg code he
    exact stateCode_eq_implies_perm
      (by have hb := hf.boundary_ge_three; omega)
      (hf.face_length.trans hg.face_length.symm) hf.sorted_faces hg.sorted_faces hc
  · intro hp
    exact eq_of_code_eq (stateCode_perm hp)

theorem ofFaces_faces (s : LegalState B I) : ofFaces s.legal = s :=
  eq_of_code_eq s.code_faces

theorem card_le_bound (B I : ℕ) : Fintype.card (LegalState B I) ≤ stateBound B I := by
  simpa using Fintype.card_le_of_injective
    (fun s : LegalState B I => s.val) Subtype.val_injective

end LegalState

/-- The sole degenerate rooted object has two boundary labels and no
interior label.  It is not presented as a legal three-face disk. -/
def CountedState (B I : ℕ) := PLift (B=2 ∧ I=0) ⊕ LegalState B I

instance (B I : ℕ) : Finite (CountedState B I) := by
  unfold CountedState
  infer_instance

noncomputable instance (B I : ℕ) : Fintype (CountedState B I) := Fintype.ofFinite _

namespace CountedState
variable {B I : ℕ}

def ofLegal {fs : List Face} (h : LegalDisk B I fs) : CountedState B I :=
  Sum.inr (DiskCovering.N12.Lower.Classification.LegalState.ofFaces h)

def emptyEdge : CountedState 2 0 := Sum.inl ⟨⟨rfl,rfl⟩⟩

def faces : CountedState B I → List Face
  | .inl _ => []
  | .inr s => s.faces

theorem ofLegal_faces_perm {fs : List Face} (h : LegalDisk B I fs) :
    (ofLegal h).faces.Perm fs := DiskCovering.N12.Lower.Classification.LegalState.faces_perm_ofFaces h

def legalEquiv (hB : 3 ≤ B) : CountedState B I ≃ LegalState B I where
  toFun := fun s => match s with
    | .inl h => False.elim (by have hh := h.down.1; omega)
    | .inr t => t
  invFun := Sum.inr
  left_inv := by
    intro s
    cases s with
    | inl h => have hh := h.down.1; omega
    | inr s => rfl
  right_inv := by intro s; rfl

theorem card_of_ge_three (hB : 3 ≤ B) :
    Fintype.card (CountedState B I) = Fintype.card (LegalState B I) :=
  Fintype.card_congr (legalEquiv hB)

theorem card_20 : Fintype.card (CountedState 2 0) = 1 := by
  let e : CountedState 2 0 ≃ Unit := {
    toFun := fun _ => ()
    invFun := fun _ => emptyEdge
    left_inv := by
      intro s
      cases s with
      | inl h => exact congrArg Sum.inl (Subsingleton.elim _ _)
      | inr s => have h := s.legal.boundary_ge_three; omega
    right_inv := by intro s; cases s; rfl }
  simpa using Fintype.card_congr e

theorem card_zero_of_small (hB : B ≤ 2) (hne : ¬ (B=2 ∧ I=0)) :
    Fintype.card (CountedState B I) = 0 := by
  let : IsEmpty (CountedState B I) := ⟨fun s => by
    cases s with
    | inl h => exact hne h.down
    | inr s => have h := s.legal.boundary_ge_three; omega⟩
  exact Fintype.card_of_isEmpty

theorem card_base (hB : B ≤ 2) :
    Fintype.card (CountedState B I) = rootedCount B I := by
  by_cases h : B=2 ∧ I=0
  · rcases h with ⟨rfl,rfl⟩
    rw [card_20]
    rw [rootedCount,dite_eq_left hB,ite_eq_left (show 2=2 ∧ 0=0 from ⟨rfl,rfl⟩)]
  · rw [card_zero_of_small hB h]
    simp [rootedCount,hB,h]

theorem legal_card_le (B I : ℕ) :
    Fintype.card (LegalState B I) ≤ Fintype.card (CountedState B I) :=
  Fintype.card_le_of_injective Sum.inr Sum.inr_injective

theorem eq_of_faces_perm (hB : 3 ≤ B) {s t : CountedState B I}
    (h : s.faces.Perm t.faces) : s = t := by
  cases s with
  | inl hs => have hh := hs.down.1; omega
  | inr s =>
    cases t with
    | inl ht => have hh := ht.down.1; omega
    | inr t => exact congrArg Sum.inr (DiskCovering.N12.Lower.Classification.LegalState.eq_of_faces_perm h)

theorem eq_of_faces_perm_general {s t : CountedState B I}
    (h : s.faces.Perm t.faces) : s = t := by
  cases s with
  | inl hs =>
    cases t with
    | inl ht => exact congrArg Sum.inl (Subsingleton.elim _ _)
    | inr t => have hB := t.legal.boundary_ge_three; have he := hs.down.1; omega
  | inr s =>
    cases t with
    | inl ht => have hB := s.legal.boundary_ge_three; have he := ht.down.1; omega
    | inr t => exact congrArg Sum.inr (DiskCovering.N12.Lower.Classification.LegalState.eq_of_faces_perm h)

theorem faces_legal (hB : 3 ≤ B) (s : CountedState B I) : LegalDisk B I s.faces := by
  cases s with
  | inl h => have he := h.down.1; omega
  | inr s => exact s.legal

theorem emptyEdge_unique (s : CountedState 2 0) : s = emptyEdge := by
  cases s with
  | inl h => exact congrArg Sum.inl (Subsingleton.elim _ _)
  | inr s => have hB := s.legal.boundary_ge_three; omega

end CountedState

/-- Interior labels assigned to one side, without quotienting their names. -/
abbrev LabelSubset (I j : ℕ) :=
  ↥((Finset.univ : Finset (Fin I)).powersetCard j)

theorem card_LabelSubset (I j : ℕ) : Fintype.card (LabelSubset I j) = Nat.choose I j := by
  simp [LabelSubset]

def SplitChildren (B I : ℕ) :=
  Σ k : Fin (B-2), Σ j : Fin (I+1),
    LabelSubset I j.val × CountedState (k.val+2) j.val ×
      CountedState (B-(k.val+1)) (I-j.val)

noncomputable instance (B I : ℕ) : Fintype (SplitChildren B I) := by
  unfold SplitChildren
  infer_instance

theorem card_SplitChildren (B I : ℕ) : Fintype.card (SplitChildren B I) =
    ∑ k : Fin (B-2), ∑ j : Fin (I+1), Nat.choose I j.val *
      Fintype.card (CountedState (k.val+2) j.val) *
      Fintype.card (CountedState (B-(k.val+1)) (I-j.val)) := by
  simp only [SplitChildren,Fintype.card_sigma,Fintype.card_prod,card_LabelSubset,mul_assoc]

def BadChildren (B I : ℕ) :=
  Σ j : Fin I, LabelSubset (I-1) j.val × CountedState 3 j.val ×
    CountedState B (I-1-j.val)

noncomputable instance (B I : ℕ) : Fintype (BadChildren B I) := by
  unfold BadChildren
  infer_instance

theorem card_BadChildren (B I : ℕ) : Fintype.card (BadChildren B I) =
    ∑ j : Fin I, Nat.choose (I-1) j.val * Fintype.card (CountedState 3 j.val) *
      Fintype.card (CountedState B (I-1-j.val)) := by
  simp only [BadChildren,Fintype.card_sigma,Fintype.card_prod,card_LabelSubset,mul_assoc]

def InteriorChildren (I : ℕ) (X : Type*) (bad : X → Prop) :=
  Fin I × {x : X // ¬ bad x}

noncomputable instance {I : ℕ} {X : Type*} [Fintype X] (bad : X → Prop) :
    Fintype (InteriorChildren I X bad) := by
  classical
  unfold InteriorChildren
  infer_instance

theorem card_InteriorChildren (I : ℕ) (X : Type*) [Fintype X] (bad : X → Prop) :
    Fintype.card (InteriorChildren I X bad) =
      I*(Fintype.card X-Fintype.card {x : X // bad x}) := by
  classical
  simp [InteriorChildren,Fintype.card_subtype_compl]

theorem split_card_upper {B I : ℕ}
    (hl : ∀ k : Fin (B-2), ∀ j : Fin (I+1),
      Fintype.card (CountedState (k.val+2) j.val) ≤ rootedCount (k.val+2) j.val)
    (hr : ∀ k : Fin (B-2), ∀ j : Fin (I+1),
      Fintype.card (CountedState (B-(k.val+1)) (I-j.val)) ≤
        rootedCount (B-(k.val+1)) (I-j.val)) :
    Fintype.card (SplitChildren B I) ≤
      ∑ k : Fin (B-2), ∑ j : Fin (I+1), Nat.choose I j.val *
        rootedCount (k.val+2) j.val * rootedCount (B-(k.val+1)) (I-j.val) := by
  rw [card_SplitChildren]
  apply Finset.sum_le_sum
  intro k _
  apply Finset.sum_le_sum
  intro j _
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (hl k j)) (hr k j)

theorem bad_card_lower {B I : ℕ}
    (hl : ∀ j : Fin I, rootedCount 3 j.val ≤ Fintype.card (CountedState 3 j.val))
    (hr : ∀ j : Fin I, rootedCount B (I-1-j.val) ≤
      Fintype.card (CountedState B (I-1-j.val))) :
    (∑ j : Fin I, Nat.choose (I-1) j.val * rootedCount 3 j.val *
      rootedCount B (I-1-j.val)) ≤ Fintype.card (BadChildren B I) := by
  rw [card_BadChildren]
  apply Finset.sum_le_sum
  intro j _
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (hl j)) (hr j)

/-- The subtraction is monotone only after a *lower* bound on bad states.
This theorem states that dependency explicitly. -/
theorem card_upper_of_deletion {S A X : Type*} [Fintype S] [Fintype A] [Fintype X]
    (I : ℕ) (bad : X → Prop) (delete : S → A ⊕ InteriorChildren I X bad)
    (hinj : Function.Injective delete) (a x b : ℕ)
    (ha : Fintype.card A ≤ a) (hx : Fintype.card X ≤ x)
    (hb : b ≤ Fintype.card {z : X // bad z}) :
    Fintype.card S ≤ a+I*(x-b) := by
  classical
  have h := Fintype.card_le_of_injective delete hinj
  rw [Fintype.card_sum,card_InteriorChildren] at h
  have hg : Fintype.card X-Fintype.card {z : X // bad z} ≤ x-b := by omega
  exact h.trans (Nat.add_le_add ha (Nat.mul_le_mul_left I hg))

theorem length_le_card_of_legal_codes {B I : ℕ} (codes : List ℕ)
    (hn : codes.Nodup)
    (hreal : ∀ c ∈ codes, ∃ fs, LegalDisk B I fs ∧ stateCode B I fs = c) :
    codes.length ≤ Fintype.card (LegalState B I) := by
  classical
  let make : (↑codes.toFinset : Type) → LegalState B I := fun c =>
    let h := hreal c.val (List.mem_toFinset.mp c.property)
    LegalState.ofFaces (Classical.choose_spec h).1
  have hcode (c : (↑codes.toFinset : Type)) : (make c).code = c.val := by
    exact (Classical.choose_spec (hreal c.val (List.mem_toFinset.mp c.property))).2
  have hi : Function.Injective make := by
    intro a b he
    apply Subtype.ext
    have hh := congrArg LegalState.code he
    simpa only [hcode] using hh
  have hc := Fintype.card_le_of_injective make hi
  simpa only [Fintype.card_coe,List.toFinset_card_of_nodup hn] using hc

theorem orbitTotal_eq_length_codes (B I : ℕ) (es : List CatalogEntry) :
    orbitTotal B I es = (allOrbitCodes B I es).length := by
  simp [orbitTotal,allOrbitCodes,List.length_flatMap]

theorem orbit_table_lower {B I : ℕ} (es : List CatalogEntry)
    (hd : disjointOrbitCheck B I es = true)
    (hreal : ∀ c ∈ allOrbitCodes B I es,
      ∃ fs, LegalDisk B I fs ∧ stateCode B I fs = c) :
    orbitTotal B I es ≤ Fintype.card (CountedState B I) := by
  rw [orbitTotal_eq_length_codes]
  exact (length_le_card_of_legal_codes _ (disjointOrbitCheck_sound hd) hreal).trans
    (CountedState.legal_card_le B I)

/-- Equal finite cardinalities turn the checked disjoint orbit list into
an exhaustive list of every actual legal disk. -/
theorem table_complete_of_card_upper {B I : ℕ} (_hB : 3 ≤ B)
    (es : List CatalogEntry) (hd : disjointOrbitCheck B I es = true)
    (hreal : ∀ c ∈ allOrbitCodes B I es,
      ∃ gs, LegalDisk B I gs ∧ stateCode B I gs = c)
    (hcount : orbitTotal B I es = rootedCount B I)
    (hupper : Fintype.card (CountedState B I) ≤ rootedCount B I)
    {fs : List Face} (hf : LegalDisk B I fs) :
    ∃ (k : ℕ) (e : CatalogEntry), es[k]? = some e ∧
      stateCode B I fs ∈ orbitCodes B I e.faces := by
  have hm : stateCode B I fs ∈ allOrbitCodes B I es := by
    by_contra hn
    have hnodup : (stateCode B I fs :: allOrbitCodes B I es).Nodup :=
      List.nodup_cons.mpr ⟨hn,disjointOrbitCheck_sound hd⟩
    have hnew : ∀ c ∈ stateCode B I fs :: allOrbitCodes B I es,
        ∃ gs, LegalDisk B I gs ∧ stateCode B I gs = c := by
      intro c hc
      rcases List.mem_cons.mp hc with h | h
      · exact ⟨fs,hf,h.symm⟩
      · exact hreal c h
    have hc := length_le_card_of_legal_codes _ hnodup hnew
    have hl := CountedState.legal_card_le B I
    have he : (allOrbitCodes B I es).length = rootedCount B I :=
      (orbitTotal_eq_length_codes B I es).symm.trans hcount
    simp only [List.length_cons] at hc
    omega
  obtain ⟨e,he,hcode⟩ := List.mem_flatMap.mp hm
  obtain ⟨k,hk⟩ := List.mem_iff_getElem?.mp he
  exact ⟨k,e,hk,hcode⟩

end
end DiskCovering.N12.Lower.Classification
