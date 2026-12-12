module

public import DiskCovering.N18.Lower.Classification.InnerDiskFinite
public import DiskCovering.N18.Lower.Classification.NormalForms
public import DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles
meta import DiskCovering.N18.Lower.Classification.InnerDiskFinite
meta import DiskCovering.N18.Lower.Classification.NormalForms
meta import DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles

@[expose] public section

/-!
Exact small-cap dissection and compatibility.

The physical four-rod theorem limits a cap to two removed owners.  Its
complete triangle family therefore lives on two, three, or four original
consecutive owners.  Exhausting these tiny families proves both polygon
dissection and laminarity, using only the actual one- and two-face incidence
limits.  No convex quadrilateral premise is used.
-/

namespace DiskCovering.N18.Lower.Classification.Census

open Geometry.FiniteComplex.FiniteDirectedCycles

def polygonBoundary (n : Nat) : Finset (Finset Nat) :=
  if n<3 then ∅ else cycleEdgeSet n

def SmallPolygonIncidence (n : Nat) (fs : Finset (Finset Nat)) : Prop :=
  ∀ e∈(Finset.range n).powersetCard 2,
    edgeMultiplicity fs e ≤ 2 ∧
    edgeMultiplicity fs e % 2 = if e∈polygonBoundary n then 1 else 0

instance (n : Nat) (fs : Finset (Finset Nat)) : Decidable (SmallPolygonIncidence n fs) := by
  unfold SmallPolygonIncidence
  infer_instance

def smallPolygonCheck : Bool :=
  ([2,3,4] : List Nat).all fun n => decide (∀ fs∈(trianglePool n).powerset,
    SmallPolygonIncidence n fs → finiteFaceTable fs∈polygonGenerate n (List.range n))

theorem smallPolygonCheck_ok : smallPolygonCheck=true := by native_decide

theorem small_polygon_dissection {n : Nat} (hn : 2≤n ∧ n≤4)
    (fs : Finset (Finset Nat)) (hfaces : fs ⊆ trianglePool n)
    (hinc : SmallPolygonIncidence n fs) :
    PolygonDissection (List.range n) (finiteFaceTable fs) := by
  have hnmem : n∈([2,3,4] : List Nat) := by simp; omega
  have hall := List.all_eq_true.mp smallPolygonCheck_ok n hnmem
  have hmem : fs∈(trianglePool n).powerset := Finset.mem_powerset.mpr hfaces
  have hg : finiteFaceTable fs∈polygonGenerate n (List.range n) :=
    (of_decide_eq_true hall) fs hmem hinc
  exact polygon_sound hg

def finFaceTable {n : Nat} (fs : Finset (Finset (Fin n))) : Faces :=
  finiteFaceTable (fs.image (fun f => f.image Fin.val))

def FinCapIncidence {n : Nat} (fs : Finset (Finset (Fin n))) : Prop :=
  ∀ a b : Fin n, a≠b →
    let count := (fs.filter (fun f => a∈f ∧ b∈f)).card
    count≤2 ∧ count%2=
      if (∃ i : Fin n, s(a,b)=s(i,finRotate n i)) then 1 else 0

instance {n : Nat} (fs : Finset (Finset (Fin n))) : Decidable (FinCapIncidence fs) := by
  unfold FinCapIncidence
  infer_instance

def finiteCapCheck (n : Nat) : Bool :=
  decide (∀ fs∈(Finset.univ.powersetCard 3 : Finset (Finset (Fin n))).powerset,
    FinCapIncidence fs → finFaceTable fs∈polygonGenerate n (List.range n))

theorem finiteCapCheck_three : finiteCapCheck 3=true := by native_decide
theorem finiteCapCheck_four : finiteCapCheck 4=true := by native_decide

theorem finite_cap_dissection {n : Nat} (hn : n=3 ∨ n=4)
    (fs : Finset (Finset (Fin n)))
    (hfaces : ∀ f∈fs, f.card=3) (hinc : FinCapIncidence fs) :
    PolygonDissection (List.range n) (finFaceTable fs) := by
  have hcheck : finiteCapCheck n=true := by
    rcases hn with rfl | rfl
    · exact finiteCapCheck_three
    · exact finiteCapCheck_four
  have hsub : fs⊆(Finset.univ.powersetCard 3 : Finset (Finset (Fin n))) := by
    intro f hf
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,hfaces f hf⟩
  have hmem := Finset.mem_powerset.mpr hsub
  have hall : ∀ gs ∈ (Finset.univ.powersetCard 3 : Finset (Finset (Fin n))).powerset,
      FinCapIncidence gs → finFaceTable gs ∈ polygonGenerate n (List.range n) :=
    of_decide_eq_true (by simpa only [finiteCapCheck] using hcheck)
  have hg : finFaceTable fs∈polygonGenerate n (List.range n) := hall fs hmem hinc
  exact polygon_sound hg

structure PositionedCap where
  first : Nat
  cap : Cap
  deriving DecidableEq, Repr

def positionedCaps (B : Nat) : List PositionedCap :=
  (List.range B).flatMap fun i => (capGenerate (B-11)).map fun c => ⟨i,c⟩

def PositionedCap.block (B : Nat) (p : PositionedCap) : Finset Nat :=
  (Finset.range (p.cap.removed+2)).image (fun j => (p.first+j)%B)

def PositionedCap.interior (B : Nat) (p : PositionedCap) : Finset Nat :=
  (Finset.range p.cap.removed).image (fun j => (p.first+j+1)%B)

def PositionedCap.root (B : Nat) (p : PositionedCap) : Finset Nat :=
  {p.first%B,(p.first+capWeight p.cap)%B}

def PositionedCap.faces (B : Nat) (p : PositionedCap) : Finset (Finset Nat) :=
  (p.cap.faces.map (fun f => (f.map (fun j => (p.first+j)%B)).toFinset)).toFinset

/-- The incidence restrictions inherited by every subset of actual faces.
Faces shared by two caps are counted once, exactly as in the actual table.
-/
def OuterIncidenceBound (B : Nat) (fs : Finset (Finset Nat)) : Prop :=
  ∀ e∈(Finset.range B).powersetCard 2,
    edgeMultiplicity fs e ≤ if e∈cycleEdgeSet B then 1 else 2

instance (B : Nat) (fs : Finset (Finset Nat)) : Decidable (OuterIncidenceBound B fs) := by
  unfold OuterIncidenceBound
  infer_instance

def CapCompatible (B : Nat) (p q : PositionedCap) : Prop :=
  OuterIncidenceBound B (p.faces B ∪ q.faces B)

instance (B : Nat) (p q : PositionedCap) : Decidable (CapCompatible B p q) := by
  unfold CapCompatible
  infer_instance

def SeparateBlocks (B : Nat) (p q : PositionedCap) : Prop :=
  Disjoint (p.interior B) (q.block B) ∧ Disjoint (q.interior B) (p.block B)

instance (B : Nat) (p q : PositionedCap) : Decidable (SeparateBlocks B p q) := by
  unfold SeparateBlocks
  infer_instance

def LaminarBlocks (B : Nat) (p q : PositionedCap) : Prop :=
  p.block B ⊆ q.block B ∨ q.block B ⊆ p.block B ∨ SeparateBlocks B p q

instance (B : Nat) (p q : PositionedCap) : Decidable (LaminarBlocks B p q) := by
  unfold LaminarBlocks
  infer_instance

def capLaminarCheck : Bool :=
  ([11,12,13] : List Nat).all fun B => (positionedCaps B).all fun p =>
    (positionedCaps B).all fun q =>
      !decide (CapCompatible B p q) || decide (LaminarBlocks B p q)

def capNestedFacesCheck : Bool :=
  ([11,12,13] : List Nat).all fun B => (positionedCaps B).all fun p =>
    (positionedCaps B).all fun q =>
      !decide (CapCompatible B p q ∧ p.block B ⊆ q.block B) ||
        decide (p.faces B ⊆ q.faces B)

/-- No extra actual triangle on a completed cap's owner set is omitted by
its chosen triangulation. -/
def capFaceExhaustionCheck : Bool :=
  ([11,12,13] : List Nat).all fun B => (positionedCaps B).all fun p =>
    decide (∀ f∈trianglePool B,
      f ⊆ p.block B → OuterIncidenceBound B (insert f (p.faces B)) → f∈p.faces B)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem capLaminarCheck_ok : capLaminarCheck=true := by native_decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem capNestedFacesCheck_ok : capNestedFacesCheck=true := by native_decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem capFaceExhaustionCheck_ok : capFaceExhaustionCheck=true := by native_decide

theorem compatible_caps_laminar {B : Nat} (hB : B∈([11,12,13] : List Nat))
    {p q : PositionedCap} (hp : p∈positionedCaps B) (hq : q∈positionedCaps B)
    (hcompatible : CapCompatible B p q) : LaminarBlocks B p q := by
  have h0 := List.all_eq_true.mp capLaminarCheck_ok B hB
  have h1 := List.all_eq_true.mp h0 p hp
  have h2 := List.all_eq_true.mp h1 q hq
  simpa [hcompatible] using h2

theorem nested_cap_faces_subset {B : Nat} (hB : B∈([11,12,13] : List Nat))
    {p q : PositionedCap} (hp : p∈positionedCaps B) (hq : q∈positionedCaps B)
    (hcompatible : CapCompatible B p q) (hnested : p.block B ⊆ q.block B) :
    p.faces B ⊆ q.faces B := by
  have h0 := List.all_eq_true.mp capNestedFacesCheck_ok B hB
  have h1 := List.all_eq_true.mp h0 p hp
  have h2 := List.all_eq_true.mp h1 q hq
  simpa [hcompatible,hnested] using h2

theorem completed_cap_contains_triangle {B : Nat} (hB : B∈([11,12,13] : List Nat))
    {p : PositionedCap} (hp : p∈positionedCaps B) {f : Finset Nat}
    (hf : f∈trianglePool B) (hinside : f ⊆ p.block B)
    (hcompatible : OuterIncidenceBound B (insert f (p.faces B))) : f∈p.faces B := by
  have h0 := List.all_eq_true.mp capFaceExhaustionCheck_ok B hB
  have h1 := List.all_eq_true.mp h0 p hp
  exact (of_decide_eq_true h1) f hf hinside hcompatible

theorem positioned_cap_mem {B i : Nat} (hi : i<B) {c : Cap}
    (hc : CapDissection (B-11) c) : (⟨i,c⟩ : PositionedCap)∈positionedCaps B := by
  apply List.mem_flatMap.mpr
  refine ⟨i,List.mem_range.mpr hi,?_⟩
  exact List.mem_map.mpr ⟨c,cap_complete hc,rfl⟩

/-- Distinct inclusion-maximal actual caps have disjoint closed arcs except
possibly at their common endpoints.  This is precisely the compatibility
needed to remove all maximal caps at once. -/
theorem maximal_caps_separate {B : Nat} (hB : B∈([11,12,13] : List Nat))
    (caps : Finset PositionedCap)
    (hmem : ∀ p∈caps, p∈positionedCaps B)
    (hcompat : ∀ p∈caps, ∀ q∈caps, CapCompatible B p q)
    {p q : PositionedCap} (hp : p∈caps) (hq : q∈caps)
    (hpmax : ∀ r∈caps, p.block B ⊆ r.block B → r.block B ⊆ p.block B)
    (hqmax : ∀ r∈caps, q.block B ⊆ r.block B → r.block B ⊆ q.block B)
    (hne : p.block B≠q.block B) : SeparateBlocks B p q := by
  rcases compatible_caps_laminar hB (hmem p hp) (hmem q hq) (hcompat p hp q hq) with
    hpq | hqp | hsep
  · exact False.elim (hne (Finset.Subset.antisymm hpq (hpmax q hq hpq)))
  · exact False.elim (hne (Finset.Subset.antisymm (hqmax p hp hqp) hqp))
  · exact hsep

/-- A root is occupied on its inner side by its actual BBI face.  Thus
the BBB table can use at most one root incidence (none on an original
outer edge).  This additional, physical incidence condition eliminates
proper nesting without a separate maximal-cap choice. -/
def ActiveCapCompatible (B : Nat) (p q : PositionedCap) : Prop :=
  CapCompatible B p q ∧
    edgeMultiplicity (p.faces B ∪ q.faces B) (p.root B) ≤
      (if p.root B∈cycleEdgeSet B then 0 else 1) ∧
    edgeMultiplicity (p.faces B ∪ q.faces B) (q.root B) ≤
      (if q.root B∈cycleEdgeSet B then 0 else 1)

instance (B : Nat) (p q : PositionedCap) : Decidable (ActiveCapCompatible B p q) := by
  unfold ActiveCapCompatible
  infer_instance

def activeCapSeparateCheck : Bool :=
  ([11,12,13] : List Nat).all fun B => (positionedCaps B).all fun p =>
    (positionedCaps B).all fun q =>
      !decide (ActiveCapCompatible B p q) || decide (p=q ∨ SeparateBlocks B p q)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem activeCapSeparateCheck_ok : activeCapSeparateCheck=true := by native_decide

theorem active_caps_equal_or_separate {B : Nat}
    (hB : B∈([11,12,13] : List Nat)) {p q : PositionedCap}
    (hp : p∈positionedCaps B) (hq : q∈positionedCaps B)
    (hcompatible : ActiveCapCompatible B p q) : p=q ∨ SeparateBlocks B p q := by
  have h0 := List.all_eq_true.mp activeCapSeparateCheck_ok B hB
  have h1 := List.all_eq_true.mp h0 p hp
  have h2 := List.all_eq_true.mp h1 q hq
  simpa only [hcompatible,decide_true,Bool.not_true,Bool.false_or,
    decide_eq_true_eq] using h2

end DiskCovering.N18.Lower.Classification.Census
