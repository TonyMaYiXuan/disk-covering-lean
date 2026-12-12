module

public import DiskCovering.N12.Lower.Classification.CyclicGeometry
public import DiskCovering.N12.Lower.Classification.CodeInjective
public import DiskCovering.N12.Lower.Classification.SortedFace
meta import DiskCovering.N12.Lower.Classification.CyclicGeometry
meta import DiskCovering.N12.Lower.Classification.CodeInjective
meta import DiskCovering.N12.Lower.Classification.SortedFace

@[expose] public section
/-! Every accepted orbit label is applied to the actual center, anchor,
and common-face-witness coordinates.  The finite gate only certifies
permutations and incidences.  The continuous rod and circle statements are
transported by the proofs below. -/

namespace DiskCovering.N12.Lower.Classification
open Geometry.Basic (length sqNorm)
open scoped BigOperators
open DiskCovering.N12.Lower.Energy.Metric

structure LabelTransport (B I : ℕ) where
  reflected : Bool
  site : Fin (B+I) → Fin (B+I)
  anchor : Fin B → Fin B
  gap : Fin B → Fin B

def LabelTransport.Correct {B I : ℕ} (d : LabelTransport B I) : Prop :=
  Function.Bijective d.site ∧ Function.Bijective d.anchor ∧ Function.Bijective d.gap ∧
  (∀ i, d.site (boundarySite i) = boundarySite
    (if d.reflected then cyclicNext (d.anchor i) else d.anchor i)) ∧
  (∀ i, d.site (boundarySite (cyclicNext i)) = boundarySite
    (if d.reflected then d.anchor i else cyclicNext (d.anchor i))) ∧
  (∀ i, if d.reflected then cyclicNext (d.anchor (cyclicNext i)) = d.anchor i
    else d.anchor (cyclicNext i) = cyclicNext (d.anchor i)) ∧
  (∀ i, d.gap i = if d.reflected then d.anchor (cyclicNext i) else d.anchor i)

instance {B I : ℕ} (d : LabelTransport B I) : Decidable d.Correct := by
  unfold LabelTransport.Correct Function.Bijective Function.Injective Function.Surjective
  infer_instance

def LabelTransport.check {B I : ℕ} (d : LabelTransport B I) : Bool := decide d.Correct

def rawLabelTransport (B I : ℕ) (hB : 0 < B) (shift : ℕ)
    (reflected : Bool) (perm : List ℕ) : LabelTransport B I :=
  let a : Fin B → Fin B := fun i =>
    let j := if reflected then cyclicNext i else i
    ⟨relabel B shift reflected perm j.val % B,Nat.mod_lt _ hB⟩
  { reflected := reflected
    site := fun i => ⟨relabel B shift reflected perm i.val % (B+I),
      Nat.mod_lt _ (by omega)⟩
    anchor := a
    gap := fun i => if reflected then a (cyclicNext i) else a i }

def rawLabelCheck (B I : ℕ) (hB : 0 < B) (shift : ℕ)
    (reflected : Bool) (perm : List ℕ) : Bool :=
  (rawLabelTransport B I hB shift reflected perm).check &&
    decide (∀ i : Fin (B+I), relabel B shift reflected perm i.val < B+I)

private theorem actual_label_checks :
    ∀ f : Family, ∀ shift : Fin f.boundary, ∀ reflected : Bool,
      ((List.range f.interior).permutations.all fun perm =>
        rawLabelCheck f.boundary f.interior
          (by have h := f.boundary_ge_nine; omega) shift.val reflected perm) = true := by
  native_decide

theorem rawLabelCheck_actual (f : Family) (shift : Fin f.boundary)
    (reflected : Bool) (perm : List ℕ)
    (hp : perm ∈ (List.range f.interior).permutations) :
    rawLabelCheck f.boundary f.interior
      (by have h := f.boundary_ge_nine; omega) shift.val reflected perm = true :=
  (List.all_eq_true.mp (actual_label_checks f shift reflected)) perm hp

def LabelTransport.label {B I : ℕ} (d : LabelTransport B I) (v : ℕ) : ℕ :=
  if h : v < B+I then (d.site ⟨v,h⟩).val else v

def LabelTransport.face {B I : ℕ} (d : LabelTransport B I) (f : Face) : Face :=
  sortedFace (d.label f.a) (d.label f.b) (d.label f.c)

theorem LabelTransport.face_bounds {B I : ℕ} (d : LabelTransport B I)
    (hd : d.Correct) (f : Face)
    (hf : f.a < f.b ∧ f.b < f.c ∧ f.c < B+I) :
    (d.face f).a < (d.face f).b ∧ (d.face f).b < (d.face f).c ∧
    (d.face f).c < B+I := by
  have ha : f.a < B+I := hf.1.trans (hf.2.1.trans hf.2.2)
  have hb : f.b < B+I := hf.2.1.trans hf.2.2
  let a : Fin (B+I) := ⟨f.a,ha⟩
  let b : Fin (B+I) := ⟨f.b,hb⟩
  let c : Fin (B+I) := ⟨f.c,hf.2.2⟩
  have hab : (d.site a).val ≠ (d.site b).val := by
    intro h
    have he := congrArg Fin.val (hd.1.1 (Fin.ext h))
    exact (ne_of_lt hf.1) he
  have hbc : (d.site b).val ≠ (d.site c).val := by
    intro h
    have he := congrArg Fin.val (hd.1.1 (Fin.ext h))
    exact (ne_of_lt hf.2.1) he
  have hac : (d.site a).val ≠ (d.site c).val := by
    intro h
    have he := congrArg Fin.val (hd.1.1 (Fin.ext h))
    exact (ne_of_lt (hf.1.trans hf.2.1)) he
  simpa only [LabelTransport.face,LabelTransport.label,dite_eq_left ha,dite_eq_left hb,
    dite_eq_left hf.2.2] using sortedFace_strict (d.site a).isLt (d.site b).isLt
      (d.site c).isLt hab hbc hac

theorem LabelTransport.face_member {B I : ℕ} (d : LabelTransport B I)
    (f : Face) (v : Fin (B+I)) (hv : v.val ∈ faceVertices f) :
    (d.site v).val ∈ faceVertices (d.face f) := by
  rw [LabelTransport.face,sortedFace_members]
  have he : d.label v.val = (d.site v).val := by
    simp [LabelTransport.label,v.isLt]
  rcases (by simpa only [faceVertices,Finset.mem_insert,Finset.mem_singleton] using hv :
    v.val = f.a ∨ v.val = f.b ∨ v.val = f.c) with h | h | h
  · exact Or.inl (by rw [← he,h])
  · exact Or.inr (Or.inl (by rw [← he,h]))
  · exact Or.inr (Or.inr (by rw [← he,h]))

theorem rawLabel_face {B I : ℕ} (hB : 0 < B) (shift : ℕ)
    (reflected : Bool) (perm : List ℕ)
    (hc : rawLabelCheck B I hB shift reflected perm = true)
    (f : Face) (hf : f.a < f.b ∧ f.b < f.c ∧ f.c < B+I) :
    (rawLabelTransport B I hB shift reflected perm).face f =
      sortedFace (relabel B shift reflected perm f.a)
        (relabel B shift reflected perm f.b) (relabel B shift reflected perm f.c) := by
  have hb : ∀ i : Fin (B+I), relabel B shift reflected perm i.val < B+I :=
    of_decide_eq_true (Bool.and_eq_true_iff.mp hc).2
  have hlabel (v : ℕ) (hv : v < B+I) :
      (rawLabelTransport B I hB shift reflected perm).label v =
        relabel B shift reflected perm v := by
    simp only [LabelTransport.label,dite_eq_left hv,rawLabelTransport]
    exact Nat.mod_eq_of_lt (hb ⟨v,hv⟩)
  simp only [LabelTransport.face,hlabel f.a (hf.1.trans (hf.2.1.trans hf.2.2)),
    hlabel f.b (hf.2.1.trans hf.2.2),hlabel f.c hf.2.2]

noncomputable section

def LabelTransport.space {B I : ℕ} (d : LabelTransport B I) (p : Point) : Point :=
  if d.reflected then mirror p else p

theorem LabelTransport.space_sqDist {B I : ℕ} (d : LabelTransport B I) (p q : Point) :
    sqDist (d.space p) (d.space q) = sqDist p q := by
  cases h : d.reflected <;> simp [LabelTransport.space,h,mirror_sqDist]

theorem LabelTransport.space_sqNorm {B I : ℕ} (d : LabelTransport B I) (p : Point) :
    sqNorm (d.space p) = sqNorm p := by
  cases h : d.reflected <;> simp [LabelTransport.space,h,mirror_sqNorm]

def graphAssembly {B I : ℕ} (fs : List Face) (A : Fin B → Point)
    (C : Fin (B+I) → Point) (W : Fin fs.length → Point) :
    Fin (graphVertexCount B I fs) → Point := fun v =>
  if ha : v.val < B then A ⟨v.val,ha⟩
  else if hc : v.val < B+(B+I) then C ⟨v.val-B,by omega⟩
  else W ⟨v.val-(B+(B+I)),by have hv := v.isLt; unfold graphVertexCount at hv; omega⟩

theorem graphAssembly_anchor {B I : ℕ} (fs : List Face) (A : Fin B → Point)
    (C : Fin (B+I) → Point) (W : Fin fs.length → Point) (i : Fin B) :
    graphAssembly fs A C W (anchorVertex B I fs i) = A i := by
  simp [graphAssembly,anchorVertex,i.isLt]

theorem graphAssembly_center {B I : ℕ} (fs : List Face) (A : Fin B → Point)
    (C : Fin (B+I) → Point) (W : Fin fs.length → Point) (i : Fin (B+I)) :
    graphAssembly fs A C W (centerVertex B I fs i) = C i := by
  have h1 : ¬ B+i.val < B := by omega
  have h2 : B+i.val < B+(B+I) := by have h := i.isLt; omega
  simp [graphAssembly,centerVertex,h1,h2]

theorem graphAssembly_face {B I : ℕ} (fs : List Face) (A : Fin B → Point)
    (C : Fin (B+I) → Point) (W : Fin fs.length → Point) (i : Fin fs.length) :
    graphAssembly fs A C W (faceVertex B I fs i) = W i := by
  have h1 : ¬ B+(B+I)+i.val < B := by omega
  have h2 : ¬ B+(B+I)+i.val < B+(B+I) := by omega
  simp [graphAssembly,faceVertex,h1,h2]

namespace Realization
open Geometry.Basic (length)
variable {B I : ℕ} {fs : List Face} {r : ℝ} (R : Realization B I fs r)

theorem transported_boundary_rods (d : LabelTransport B I) (hd : d.Correct)
    (i : Fin B) :
    sqDist (d.space (R.anchor (d.anchor i))) (d.space (R.center (d.site (boundarySite i)))) ≤ r^2 ∧
    sqDist (d.space (R.anchor (d.anchor i)))
      (d.space (R.center (d.site (boundarySite (cyclicNext i))))) ≤ r^2 := by
  rcases hd with ⟨hs,ha,hg,hl,hr,hn,hgi⟩
  simp only [d.space_sqDist]
  cases he : d.reflected
  · have hl' := hl i
    have hr' := hr i
    simp only [he,Bool.false_eq_true,ite_false] at hl' hr'
    rw [hl',hr']
    exact R.boundary_rods (d.anchor i)
  · have hl' := hl i
    have hr' := hr i
    simp only [he,ite_true] at hl' hr'
    rw [hl',hr']
    exact ⟨(R.boundary_rods (d.anchor i)).2,(R.boundary_rods (d.anchor i)).1⟩

theorem transported_circleStep (d : LabelTransport B I) (hd : d.Correct)
    (i : Fin B) :
    d.space (R.anchor (d.anchor (cyclicNext i))) =
      turn (R.gap (d.gap i)) (d.space (R.anchor (d.anchor i))) := by
  rcases hd with ⟨hs,ha,hg,hl,hr,hn,hgi⟩
  have hn' := hn i
  have hg' := hgi i
  cases he : d.reflected
  · simp only [he,Bool.false_eq_true,ite_false] at hn' hg'
    simp only [DiskCovering.N12.Lower.Classification.LabelTransport.space,he,Bool.false_eq_true,ite_false]
    rw [hn',hg']
    exact R.circleStep (d.anchor i)
  · simp only [he,ite_true] at hn' hg'
    simp only [DiskCovering.N12.Lower.Classification.LabelTransport.space,he,ite_true]
    have hstep := R.circleStep (d.anchor (cyclicNext i))
    change R.anchor (cyclicNext (d.anchor (cyclicNext i))) =
      turn (R.gap (d.anchor (cyclicNext i))) (R.anchor (d.anchor (cyclicNext i))) at hstep
    rw [hn'] at hstep
    rw [hg',hstep]
    exact (mirror_reverse_step _ _).symm

def transportedFaceIndex (_R : Realization B I fs r) (d : LabelTransport B I) (gs : List Face)
    (hfaces : ∀ f ∈ gs, d.face f ∈ fs) (k : Fin gs.length) : Fin fs.length :=
  Classical.choose (List.mem_iff_get.mp (hfaces (gs.get k) (List.get_mem gs k)))

theorem transportedFaceIndex_eq (d : LabelTransport B I) (gs : List Face)
    (hfaces : ∀ f ∈ gs, d.face f ∈ fs) (k : Fin gs.length) :
    fs.get (R.transportedFaceIndex d gs hfaces k) = d.face (gs.get k) :=
  Classical.choose_spec (List.mem_iff_get.mp (hfaces (gs.get k) (List.get_mem gs k)))

/-- Relabel every point and preserve the actual common witness assigned to
each face.  The only input matching condition is literal finite face
membership, subsequently obtained from the checked orbit serialization. -/
def transport (d : LabelTransport B I) (hd : d.Correct) (gs : List Face)
    (hgs : ∀ f ∈ gs, f.a < f.b ∧ f.b < f.c ∧ f.c < B+I)
    (hfaces : ∀ f ∈ gs, d.face f ∈ fs) : Realization B I gs r where
  boundary_pos := R.boundary_pos
  radius_nonneg := R.radius_nonneg
  face_bounds := hgs
  point := graphAssembly gs (fun i => d.space (R.anchor (d.anchor i)))
    (fun i => d.space (R.center (d.site i)))
    (fun k => d.space (R.witness (R.transportedFaceIndex d gs hfaces k)))
  gap := fun i => R.gap (d.gap i)
  gap_pos := fun i => R.gap_pos (d.gap i)
  gap_le := fun i => R.gap_le (d.gap i)
  gap_sum := by
    exact (Fintype.sum_bijective d.gap hd.2.2.1
      (fun i => R.gap (d.gap i)) R.gap (fun _ => rfl)).trans R.gap_sum
  anchors_unit := by
    intro i
    rw [graphAssembly_anchor,d.space_sqNorm]
    exact R.anchors_unit (d.anchor i)
  circleStep := by
    intro i
    simp only [graphAssembly_anchor]
    exact R.transported_circleStep d hd i
  rods := by
    intro e he he1 he2
    simp only [graphEdges,List.mem_append,List.mem_flatten,List.mem_ofFn] at he
    rcases he with ⟨l,⟨i,rfl⟩,he⟩ | ⟨l,⟨k,rfl⟩,he⟩
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at he
      rcases he with rfl | rfl
      · change sqDist (graphAssembly gs _ _ _ (anchorVertex B I gs i))
          (graphAssembly gs _ _ _ (centerVertex B I gs (boundarySite i))) ≤ r^2
        rw [graphAssembly_anchor,graphAssembly_center]
        exact (R.transported_boundary_rods d hd i).1
      · change sqDist (graphAssembly gs _ _ _ (anchorVertex B I gs i))
          (graphAssembly gs _ _ _ (centerVertex B I gs (boundarySite (cyclicNext i)))) ≤ r^2
        rw [graphAssembly_anchor,graphAssembly_center]
        exact (R.transported_boundary_rods d hd i).2
    · have hb := hgs (gs.get k) (List.get_mem gs k)
      have ha : (gs.get k).a < B+I := hb.1.trans (hb.2.1.trans hb.2.2)
      have hbb : (gs.get k).b < B+I := hb.2.1.trans hb.2.2
      let Q := graphAssembly gs (fun i => d.space (R.anchor (d.anchor i)))
        (fun i => d.space (R.center (d.site i)))
        (fun j => d.space (R.witness (R.transportedFaceIndex d gs hfaces j)))
      have hrod (v : Fin (B+I)) (hv : v.val ∈ faceVertices (gs.get k)) :
          sqDist (Q (faceVertex B I gs k)) (Q (centerVertex B I gs v)) ≤ r^2 := by
        dsimp [Q]
        rw [graphAssembly_face,graphAssembly_center,d.space_sqDist]
        apply R.face_rods (R.transportedFaceIndex d gs hfaces k) (d.site v)
        rw [R.transportedFaceIndex_eq]
        exact d.face_member (gs.get k) v hv
      simp only [List.mem_cons,List.not_mem_nil,or_false] at he
      rcases he with rfl | rfl | rfl
      · exact hrod ⟨(gs.get k).a,ha⟩ (by simp [faceVertices])
      · exact hrod ⟨(gs.get k).b,hbb⟩ (by simp [faceVertices])
      · exact hrod ⟨(gs.get k).c,hb.2.2⟩ (by simp [faceVertices])

/-- A site permutation changes a physical center's label only; every
center uses the same optional reflection as every anchor and witness. -/
theorem transport_center (d : LabelTransport B I) (hd : d.Correct) (gs : List Face)
    (hgs : ∀ f ∈ gs, f.a < f.b ∧ f.b < f.c ∧ f.c < B+I)
    (hfaces : ∀ f ∈ gs, d.face f ∈ fs) (i : Fin (B+I)) :
    (R.transport d hd gs hgs hfaces).center i = d.space (R.center (d.site i)) := by
  simp only [center,transport,graphAssembly_center]

theorem transport_anchor (d : LabelTransport B I) (hd : d.Correct) (gs : List Face)
    (hgs : ∀ f ∈ gs, f.a < f.b ∧ f.b < f.c ∧ f.c < B+I)
    (hfaces : ∀ f ∈ gs, d.face f ∈ fs) (i : Fin B) :
    (R.transport d hd gs hgs hfaces).anchor i = d.space (R.anchor (d.anchor i)) := by
  simp only [anchor,transport,graphAssembly_anchor]

theorem transport_gap (d : LabelTransport B I) (hd : d.Correct) (gs : List Face)
    (hgs : ∀ f ∈ gs, f.a < f.b ∧ f.b < f.c ∧ f.c < B+I)
    (hfaces : ∀ f ∈ gs, d.face f ∈ fs) (i : Fin B) :
    (R.transport d hd gs hgs hfaces).gap i = R.gap (d.gap i) := rfl

/-- Both owner labels at every transported anchor are the actual source
owners.  Reflection reverses their order and keeps their common anchor. -/
theorem transport_boundary_owners (d : LabelTransport B I) (hd : d.Correct)
    (gs : List Face) (hgs : ∀ f ∈ gs, f.a < f.b ∧ f.b < f.c ∧ f.c < B+I)
    (hfaces : ∀ f ∈ gs, d.face f ∈ fs) (i : Fin B) :
    (R.transport d hd gs hgs hfaces).center (boundarySite i) =
      d.space (R.center (boundarySite
        (if d.reflected then cyclicNext (d.anchor i) else d.anchor i))) ∧
    (R.transport d hd gs hgs hfaces).center (boundarySite (cyclicNext i)) =
      d.space (R.center (boundarySite
        (if d.reflected then d.anchor i else cyclicNext (d.anchor i)))) := by
  constructor
  · rw [R.transport_center,hd.2.2.2.1 i]
  · rw [R.transport_center,hd.2.2.2.2.1 i]

/-- Each transported face has a single source face index.  All three
incidences refer to that index and therefore to the same physical witness. -/
theorem transport_face_incidence (d : LabelTransport B I) (gs : List Face)
    (hfaces : ∀ f ∈ gs, d.face f ∈ fs) (k : Fin gs.length)
    (v : Fin (B+I)) (hv : v.val ∈ faceVertices (gs.get k)) :
    (d.site v).val ∈ faceVertices (fs.get (R.transportedFaceIndex d gs hfaces k)) := by
  rw [R.transportedFaceIndex_eq]
  exact d.face_member (gs.get k) v hv

theorem transport_face_witness (d : LabelTransport B I) (hd : d.Correct) (gs : List Face)
    (hgs : ∀ f ∈ gs, f.a < f.b ∧ f.b < f.c ∧ f.c < B+I)
    (hfaces : ∀ f ∈ gs, d.face f ∈ fs) (k : Fin gs.length) :
    (R.transport d hd gs hgs hfaces).point (faceVertex B I gs k) =
      d.space (R.witness (R.transportedFaceIndex d gs hfaces k)) := by
  simp only [transport,graphAssembly_face]

end Realization

private theorem map_eq_on {α β : Type*} (f g : α → β) :
    ∀ l : List α, (∀ a ∈ l, f a = g a) → l.map f = l.map g := by
  intro l
  induction l with
  | nil => intro _; rfl
  | cons a l ih =>
      intro h
      simp only [List.map_cons]
      rw [h a (by simp),ih (fun b hb => h b (by simp [hb]))]

/-- An orbit-code hit produces a realization of that precise representative.
The code-injectivity theorem, actual finite label gate, complete face list,
and continuous geometric transport all occur in this proof. -/
theorem realization_of_orbit (f : Family) {fs gs : List Face} {r : ℝ}
    (R : Realization f.boundary f.interior fs r)
    (hgs : ∀ q ∈ gs, q.a < q.b ∧ q.b < q.c ∧ q.c < f.boundary+f.interior)
    (hlen : fs.length = gs.length)
    (ho : stateCode f.boundary f.interior fs ∈ orbitCodes f.boundary f.interior gs) :
    Nonempty (Realization f.boundary f.interior gs r) := by
  simp only [orbitCodes,List.mem_eraseDups,List.mem_flatMap,List.mem_map,
    List.mem_range] at ho
  obtain ⟨reflected,_,shift,hshift,perm,hperm,hcode⟩ := ho
  have hB : 0 < f.boundary := by have h := f.boundary_ge_nine; omega
  let d := rawLabelTransport f.boundary f.interior hB shift reflected perm
  have hc := rawLabelCheck_actual f ⟨shift,hshift⟩ reflected perm hperm
  have hd : d.Correct := of_decide_eq_true (Bool.and_eq_true_iff.mp hc).1
  have hm : gs.map d.face = transformedFaces f.boundary shift reflected perm gs := by
    have hpoint : ∀ q ∈ gs, d.face q =
        sortedFace (relabel f.boundary shift reflected perm q.a)
          (relabel f.boundary shift reflected perm q.b)
          (relabel f.boundary shift reflected perm q.c) := by
      intro q hq
      exact rawLabel_face hB shift reflected perm hc q (hgs q hq)
    unfold transformedFaces
    exact map_eq_on _ _ gs hpoint
  have hmap : ∀ q ∈ gs.map d.face,
      q.a < q.b ∧ q.b < q.c ∧ q.c < f.boundary+f.interior := by
    intro q hq
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hq
    exact d.face_bounds hd a (hgs a ha)
  have hcodes : stateCode f.boundary f.interior fs =
      stateCode f.boundary f.interior (gs.map d.face) := by
    rw [hm]
    exact hcode.symm
  have hp : fs.Perm (gs.map d.face) :=
    stateCode_eq_implies_perm (by omega) (by simpa using hlen)
      R.face_bounds hmap hcodes
  refine ⟨R.transport d hd gs hgs ?_⟩
  intro q hq
  exact hp.mem_iff.mpr (List.mem_map.mpr ⟨q,hq,rfl⟩)

end
end DiskCovering.N12.Lower.Classification
