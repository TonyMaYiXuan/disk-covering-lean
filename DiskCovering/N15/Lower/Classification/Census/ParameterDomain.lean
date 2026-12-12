module

public import DiskCovering.N15.Lower.Classification.FiniteModel
meta import DiskCovering.N15.Lower.Classification.FiniteModel

@[expose] public section

/-! Exhaustive positive-fan/single-ear parameter domain.

A Boolean records whether an active outer edge carries one ear.  The
generation is independent of the imported graph census and of the trees.
The membership theorem proves completeness for arbitrary parameter lists;
the numerical cardinalities are only consequences of this definition.
-/
namespace DiskCovering.N15.Lower.Classification.Census

abbrev Fan := List Bool
abbrev Parameters := List Fan

def step (b : Bool) : Nat := if b then 2 else 1
def fanWeight (w : Fan) : Nat := (w.map step).sum
def totalWeight (p : Parameters) : Nat := (p.map fanWeight).sum
def stepLimit (B : Nat) : Nat := if B = 10 then 3 else 4

def FanValid (B : Nat) (w : Fan) : Prop :=
  w ≠ [] ∧ fanWeight w ≤ stepLimit B ∧
    (B = 10 → ∀ e ∈ w, e = false)

instance (B : Nat) (w : Fan) : Decidable (FanValid B w) := by
  unfold FanValid
  infer_instance

def ParametersValid (B : Nat) (p : Parameters) : Prop :=
  (B = 10 ∨ B = 11) ∧ p.length = 15 - B ∧
    (∀ w ∈ p, FanValid B w) ∧ totalWeight p = B

instance (B : Nat) (p : Parameters) : Decidable (ParametersValid B p) := by
  unfold ParametersValid
  infer_instance

def boolWords : Nat → List Fan
  | 0 => [[]]
  | n + 1 => (boolWords n).flatMap fun w => [false :: w, true :: w]

theorem mem_boolWords (n : Nat) (w : Fan) :
    w ∈ boolWords n ↔ w.length = n := by
  induction n generalizing w with
  | zero => simp [boolWords]
  | succ n ih =>
    cases w with
    | nil => simp [boolWords]
    | cons b w =>
      cases b <;> simp [boolWords, List.mem_flatMap, ih]

theorem length_le_fanWeight (w : Fan) : w.length ≤ fanWeight w := by
  induction w with
  | nil => simp [fanWeight]
  | cons b w ih =>
    cases b <;> simp only [fanWeight, List.map_cons, List.sum_cons,
      step, Bool.false_eq_true, ite_false, ite_true, List.length_cons] at * <;> omega

def fanOptions (B : Nat) : List Fan :=
  ((List.range (stepLimit B + 1)).flatMap boolWords).filter
    (fun w => decide (FanValid B w))

theorem mem_fanOptions (B : Nat) (w : Fan) :
    w ∈ fanOptions B ↔ FanValid B w := by
  constructor
  · intro h
    exact of_decide_eq_true (List.mem_filter.mp h).2
  · intro h
    apply List.mem_filter.mpr
    refine ⟨?_, decide_eq_true h⟩
    apply List.mem_flatMap.mpr
    refine ⟨w.length, List.mem_range.mpr ?_, (mem_boolWords _ _).mpr rfl⟩
    have hw := length_le_fanWeight w
    have hl := h.2.1
    omega

def rows (options : List Fan) : Nat → List Parameters
  | 0 => [[]]
  | k + 1 => options.flatMap fun w => (rows options k).map (w :: ·)

theorem mem_rows (options : List Fan) (k : Nat) (p : Parameters) :
    p ∈ rows options k ↔ p.length = k ∧ ∀ w ∈ p, w ∈ options := by
  induction k generalizing p with
  | zero => cases p <;> simp [rows]
  | succ k ih =>
    cases p with
    | nil => simp [rows]
    | cons w p =>
      constructor
      · intro h
        obtain ⟨v, hv, htail⟩ := List.mem_flatMap.mp h
        obtain ⟨q, hq, heq⟩ := List.mem_map.mp htail
        cases heq
        obtain ⟨hlen, hall⟩ := (ih p).mp hq
        exact ⟨by simp [hlen], by simpa using And.intro hv hall⟩
      · rintro ⟨hlen, hall⟩
        apply List.mem_flatMap.mpr
        refine ⟨w, hall w (by simp), List.mem_map.mpr ?_⟩
        refine ⟨p, (ih p).mpr ⟨by simpa using hlen, ?_⟩, rfl⟩
        intro v hv
        exact hall v (List.mem_cons_of_mem w hv)

def domain (B : Nat) : List Parameters :=
  (rows (fanOptions B) (15 - B)).filter (fun p => decide (totalWeight p = B))

/-- No symmetry, closeness to the candidate, or equality of fan lengths is
part of this completeness statement. -/
theorem mem_domain_iff (B : Nat) (hB : B = 10 ∨ B = 11) (p : Parameters) :
    p ∈ domain B ↔ ParametersValid B p := by
  simp only [domain, List.mem_filter, decide_eq_true_eq, mem_rows,
    mem_fanOptions, ParametersValid]
  tauto

theorem domain10_count : (domain 10).length = 51 := by decide +kernel
theorem domain11_count : (domain 11).length = 2076 := by native_decide

def sortFace (f : Face) : Face :=
  let a := f.1
  let b := f.2.1
  let c := f.2.2
  if a ≤ b then
    if b ≤ c then (a,b,c) else if a ≤ c then (a,c,b) else (c,a,b)
  else if a ≤ c then (b,a,c) else if b ≤ c then (b,c,a) else (c,b,a)

def faceLE (f g : Face) : Bool :=
  decide (f.1 < g.1 ∨ (f.1 = g.1 ∧
    (f.2.1 < g.2.1 ∨ (f.2.1 = g.2.1 ∧ f.2.2 ≤ g.2.2))))

def insertFace (f : Face) : List Face → List Face
  | [] => [f]
  | g :: gs => if faceLE f g then f :: g :: gs else g :: insertFace f gs

def sortFaces (fs : List Face) : List Face :=
  (fs.map sortFace).foldr insertFace []

theorem sortFace_vertices (f : Face) : (sortFace f).vertexSet = f.vertexSet := by
  dsimp only [sortFace]
  split_ifs <;> ext v <;> simp [DiskCovering.N15.Lower.Classification.Face.vertexSet, or_comm, or_left_comm]

theorem mem_insertFace (f g : Face) (fs : List Face) :
    g ∈ insertFace f fs ↔ g = f ∨ g ∈ fs := by
  induction fs with
  | nil => simp [insertFace]
  | cons a fs ih =>
    simp only [insertFace]
    split <;> simp_all [or_left_comm]

theorem mem_sortFaces (g : Face) (fs : List Face) :
    g ∈ sortFaces fs ↔ ∃ f ∈ fs, sortFace f = g := by
  induction fs with
  | nil => simp [sortFaces]
  | cons f fs ih =>
    change g ∈ insertFace (sortFace f) (sortFaces fs) ↔ _
    rw [mem_insertFace, ih]
    simp [eq_comm]

def coreFaces (B : Nat) : List Face :=
  if B = 10 then [(B,B+1,B+2), (B,B+2,B+3), (B,B+3,B+4)]
  else [(B,B+1,B+2), (B,B+2,B+3)]

def fanFaces (B inner position : Nat) : Fan → List Face
  | [] => []
  | ear :: rest =>
      (position % B, (position + step ear) % B, B + inner) ::
        ((if ear then [(position % B, (position + 1) % B, (position + 2) % B)]
          else []) ++ fanFaces B inner (position + step ear) rest)

def annulusFaces (B I inner position : Nat) : Parameters → List Face
  | [] => []
  | fan :: rest =>
      (position % B, B + (inner + I - 1) % I, B + inner) ::
        (fanFaces B inner position fan ++
          annulusFaces B I (inner + 1) (position + fanWeight fan) rest)

def model (B : Nat) (p : Parameters) : Model :=
  ⟨B, sortFaces (coreFaces B ++ annulusFaces B (15-B) 0 0 p)⟩

/-- These checks inspect every generated face table, not a supplied count. -/
def allModelsCheck : Bool :=
  (domain 10).all (fun p => (model 10 p).check) &&
    (domain 11).all (fun p => (model 11 p).check)

theorem allModels_check : allModelsCheck = true := by native_decide

theorem generated_model_valid (B : Nat) (p : Parameters)
    (hp : ParametersValid B p) : (model B p).Valid := by
  have hmem := (mem_domain_iff B hp.1 p).mpr hp
  have hchecks : (domain 10).all (fun p => (model 10 p).check) = true ∧
      (domain 11).all (fun p => (model 11 p).check) = true :=
    Bool.and_eq_true_iff.mp allModels_check
  rcases hp.1 with h | h
  · subst B
    exact DiskCovering.N15.Lower.Classification.Model.valid_of_check ((List.all_eq_true.mp hchecks.1) p hmem)
  · subst B
    exact DiskCovering.N15.Lower.Classification.Model.valid_of_check ((List.all_eq_true.mp hchecks.2) p hmem)

end DiskCovering.N15.Lower.Classification.Census
