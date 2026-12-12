module

public import DiskCovering.Energy.Schur.HermitianSchur
public import DiskCovering.Exact.Certificate.CompactData
public import DiskCovering.Exact.Certificate.FinsetCheck

@[expose] public section

/-!
A common Hermitian block certifies a proposed downward response on its
retained ports once. Each consumer assembles that response, its own rods or
oriented terms, and an anchor diagonal shift. The original form is recovered
by replacing each response with the input form on the same placement.
-/
namespace DiskCovering.Energy.Schur.SharedSchurKernel
open Geometry.Basic (cross sqNorm sqNorm_nonneg)

open DiskCovering.Energy.Schur.Exact.HermitianSchur

def mapAtom {n m : ℕ} (f : Fin n → Fin m) : Atom n → Atom m
  | .norm i => .norm (f i)
  | .rod i j => .rod (f i) (f j)
  | .cross i j => .cross (f i) (f j)

def relabel {n m : ℕ} (f : Fin n → Fin m) (terms : Terms n) : Terms m :=
  terms.map fun (w, a) => (w, mapAtom f a)

def scale {n : ℕ} (q : ℚ) (terms : Terms n) : Terms n :=
  terms.map fun (w, a) => (q * w, a)

def diagonal {n : ℕ} (entries : List (ℚ × Fin n)) : Terms n :=
  entries.map fun (w, i) => (w, .norm i)

@[simp] theorem eval_append {n : ℕ} (z : Fin n → Point) (a b : Terms n) :
    eval z (a ++ b) = eval z a + eval z b := by
  induction a with
  | nil => simp [eval]
  | cons a as ih =>
    rcases a with ⟨w, k⟩
    simp [eval, ih, add_assoc]

@[simp] theorem eval_relabel {n m : ℕ} (f : Fin n → Fin m) (z : Fin m → Point)
    (terms : Terms n) : eval z (relabel f terms) = eval (z ∘ f) terms := by
  induction terms with
  | nil => rfl
  | cons a as ih =>
    rcases a with ⟨w, k⟩
    cases k <;> simp [eval, relabel, mapAtom, DiskCovering.Energy.Schur.Exact.HermitianSchur.Atom.eval, ← ih]

@[simp] theorem eval_scale {n : ℕ} (q : ℚ) (z : Fin n → Point) (terms : Terms n) :
    eval z (scale q terms) = (q : ℝ) * eval z terms := by
  induction terms with
  | nil => simp [eval, scale]
  | cons a as ih =>
    rcases a with ⟨w, k⟩
    simp only [scale, List.map_cons, eval, Rat.cast_mul] at *
    rw [ih]
    ring

/-- The first `p` coordinates are retained. The remaining `k` coordinates
are private, with a checked positive quadratic margin in their directions. -/
structure Block (p k : ℕ) where
  input : Terms (p+k)
  response : Terms p
  privateMargin : ℚ

def Block.privateDiagonal {p k : ℕ} (b : Block p k) : Terms (p+k) :=
  diagonal ((List.finRange k).map fun i => (b.privateMargin, Fin.natAdd p i))

def Block.check {p k : ℕ} (b : Block p k) : Bool :=
  decide (0 < b.privateMargin) &&
    DiskCovering.Energy.Schur.Exact.HermitianSchur.check (b.input ++
      scale (-1) (relabel (Fin.castAdd k) b.response ++ b.privateDiagonal))

theorem diagonal_nonneg {n : ℕ} (entries : List (ℚ × Fin n))
    (h : ∀ x ∈ entries, 0 ≤ x.1) (z : Fin n → Point) :
    0 ≤ eval z (diagonal entries) := by
  induction entries with
  | nil => exact le_rfl
  | cons a as ih =>
    obtain ⟨w, i⟩ := a
    have hw : (0 : ℝ) ≤ w := by exact_mod_cast h (w,i) (by simp)
    exact add_nonneg (mul_nonneg hw (sqNorm_nonneg _))
      (ih (fun x hx => h x (List.mem_cons_of_mem _ hx)))

theorem Block.sound {p k : ℕ} {b : Block p k} (h : b.check = true)
    (z : Fin (p+k) → Point) :
    eval (z ∘ Fin.castAdd k) b.response + eval z b.privateDiagonal ≤ eval z b.input := by
  have hn := DiskCovering.Energy.Schur.Exact.HermitianSchur.check_sound _ (Bool.and_eq_true_iff.mp h).2 z
  simp only [eval_append, eval_scale, eval_relabel, Rat.cast_neg, Rat.cast_one] at hn
  linarith only [hn]

theorem Block.downward {p k : ℕ} {b : Block p k} (h : b.check = true)
    (z : Fin (p+k) → Point) : eval (z ∘ Fin.castAdd k) b.response ≤ eval z b.input := by
  have hp : 0 < b.privateMargin := of_decide_eq_true (Bool.and_eq_true_iff.mp h).1
  have hd : 0 ≤ eval z b.privateDiagonal := by
    apply diagonal_nonneg
    intro x hx
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
    exact hp.le
  linarith only [b.sound h z, hd]

/-- The certified response is below the variational Schur value, with all
private coordinates minimized at fixed ports. The witness generator may
propose rounded entries; the check only consumes their exact lower bound. -/
theorem Block.schur_lower {p k : ℕ} {b : Block p k} (h : b.check = true)
    (ports : Fin p → Point) :
    eval ports b.response ≤ sInf {value : ℝ | ∃ z : Fin (p+k) → Point,
      z ∘ Fin.castAdd k = ports ∧ eval z b.input = value} := by
  let extension : Fin (p+k) → Point := Fin.addCases ports (fun _ => (0,0))
  apply le_csInf
  · refine ⟨eval extension b.input, extension, ?_, rfl⟩
    funext i
    simp [extension]
  · rintro value ⟨z, hz, rfl⟩
    simpa only [hz] using b.downward h z

/-- Coordinates in every block refer to the same ambient placement. -/
structure LocatedBlock (n : ℕ) where
  ports : ℕ
  privateCount : ℕ
  site : Fin (ports + privateCount) → Fin n
  block : Block ports privateCount

def LocatedBlock.original {n : ℕ} (b : LocatedBlock n) : Terms n :=
  relabel b.site b.block.input

def LocatedBlock.lower {n : ℕ} (b : LocatedBlock n) : Terms n :=
  relabel (b.site ∘ Fin.castAdd b.privateCount) b.block.response

def LocatedBlock.check {n : ℕ} (b : LocatedBlock n) : Bool :=
  (Finset.univ : Finset (Fin (b.ports+b.privateCount))).checkAll (fun i =>
    (Finset.univ : Finset (Fin (b.ports+b.privateCount))).checkAll (fun j =>
      decide (b.site i = b.site j → i = j))) && b.block.check

theorem LocatedBlock.sound {n : ℕ} {b : LocatedBlock n} (h : b.check = true)
    (z : Fin n → Point) : eval z b.lower ≤ eval z b.original := by
  simpa only [LocatedBlock.lower, LocatedBlock.original, eval_relabel, Function.comp_def] using
    b.block.downward (Bool.and_eq_true_iff.mp h).2 (z ∘ b.site)

theorem blocks_sound {n : ℕ} {blocks : List (LocatedBlock n)}
    (h : blocks.all LocatedBlock.check = true) (z : Fin n → Point) :
    eval z (blocks.flatMap LocatedBlock.lower) ≤ eval z (blocks.flatMap LocatedBlock.original) := by
  induction blocks with
  | nil => exact le_rfl
  | cons b bs ih =>
    obtain ⟨hb, hs⟩ := Bool.and_eq_true_iff.mp h
    simpa only [List.flatMap_cons, eval_append] using add_le_add (b.sound hb z) (ih hs)

theorem diagonal_unit {n : ℕ} (entries : List (ℚ × Fin n)) (z : Fin n → Point)
    (h : ∀ a ∈ entries, sqNorm (z a.2) = 1) :
    eval z (diagonal entries) = ((entries.map Prod.fst).sum : ℚ) := by
  induction entries with
  | nil => simp [eval, diagonal]
  | cons a as ih =>
    rcases a with ⟨w, i⟩
    have hi := h (w,i) (by simp)
    have hs := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    simp only [diagonal, List.map_cons, eval, DiskCovering.Energy.Schur.Exact.HermitianSchur.Atom.eval, hi, mul_one, List.sum_cons, Rat.cast_add]
    exact congrArg (fun x : ℝ => (w : ℝ) + x) hs

structure Update (n : ℕ) where
  localTerms : Terms n
  unitShift : List (ℚ × Fin n)
  budget : ℚ

def Update.check {n : ℕ} (u : Update n) (lower : Terms n) : Bool :=
  decide (u.budget < (u.unitShift.map Prod.fst).sum) &&
    DiskCovering.Energy.Schur.Exact.HermitianSchur.check (lower ++ u.localTerms ++ scale (-1) (diagonal u.unitShift))

theorem Update.sound {n : ℕ} {u : Update n} {lower original : Terms n}
    (h : u.check lower = true) (z : Fin n → Point)
    (hunit : ∀ a ∈ u.unitShift, sqNorm (z a.2) = 1)
    (hresponse : eval z lower ≤ eval z original) :
    (u.budget : ℝ) < eval z (original ++ u.localTerms) := by
  obtain ⟨hb, hs⟩ := Bool.and_eq_true_iff.mp h
  have ht : u.budget < (u.unitShift.map Prod.fst).sum := of_decide_eq_true hb
  have hbR : (u.budget : ℝ) < ((u.unitShift.map Prod.fst).sum : ℚ) := by exact_mod_cast ht
  have hn := DiskCovering.Energy.Schur.Exact.HermitianSchur.check_sound _ hs z
  simp only [eval_append, eval_scale, Rat.cast_neg, Rat.cast_one,
    diagonal_unit _ _ hunit] at hn
  rw [eval_append]
  linarith only [hbR, hn, hresponse]

theorem sound {n : ℕ} {blocks : List (LocatedBlock n)} {u : Update n}
    (h : blocks.all LocatedBlock.check = true)
    (hu : u.check (blocks.flatMap LocatedBlock.lower) = true)
    (z : Fin n → Point) (hz : ∀ a ∈ u.unitShift, sqNorm (z a.2) = 1) :
    (u.budget : ℝ) < eval z (blocks.flatMap LocatedBlock.original ++ u.localTerms) :=
  u.sound hu z hz (blocks_sound h z)

def reflected {n : ℕ} (terms : Terms n) : Terms n :=
  terms.map fun
    | (w, .cross i j) => (-w, .cross i j)
    | row => row

def reflectPoint (p : Point) : Point := (p.1, -p.2)

@[simp] theorem eval_reflected {n : ℕ} (z : Fin n → Point) (terms : Terms n) :
    eval z (reflected terms) = eval (reflectPoint ∘ z) terms := by
  induction terms with
  | nil => rfl
  | cons row rows ih =>
    obtain ⟨w, a⟩ := row
    cases a with
    | norm i =>
      change (w : ℝ) * sqNorm (z i) + eval z (reflected rows) =
        (w : ℝ) * sqNorm (reflectPoint (z i)) + eval (reflectPoint ∘ z) rows
      rw [ih]
      dsimp [sqNorm, reflectPoint]
      ring
    | rod i j =>
      change (w : ℝ) * sqDist (z i) (z j) + eval z (reflected rows) =
        (w : ℝ) * sqDist (reflectPoint (z i)) (reflectPoint (z j)) +
          eval (reflectPoint ∘ z) rows
      rw [ih]
      dsimp [sqDist, reflectPoint]
      ring
    | cross i j =>
      change ((-w : ℚ) : ℝ) * cross (z i) (z j) + eval z (reflected rows) =
        (w : ℝ) * cross (reflectPoint (z i)) (reflectPoint (z j)) +
          eval (reflectPoint ∘ z) rows
      rw [ih, Rat.cast_neg]
      dsimp [cross, reflectPoint]
      ring

private theorem norm_reflect (p : Point) : sqNorm (reflectPoint p) = sqNorm p := by
  simp [reflectPoint, sqNorm]

def transportPoint {n : ℕ} (e : Fin n ≃ Fin n) (reverse : Bool)
    (z : Fin n → Point) : Fin n → Point :=
  fun i => if reverse then reflectPoint (z (e i)) else z (e i)

theorem transport_inverse {n : ℕ} (e : Fin n ≃ Fin n) (reverse : Bool)
    (z : Fin n → Point) :
    transportPoint e reverse (transportPoint e.symm reverse z) = z := by
  funext i
  cases reverse <;> simp [transportPoint, reflectPoint]

theorem eval_transport {n : ℕ} (e : Fin n ≃ Fin n) (reverse : Bool)
    (terms : Terms n) (z : Fin n → Point) :
    eval z (relabel e (if reverse then reflected terms else terms)) =
      eval (transportPoint e reverse z) terms := by
  cases reverse <;> simp [Function.comp_def] <;> rfl

/-- Only the canonical representative is checked. Cyclic or reflected
relabeling transports both the strict budget and the same unit anchors. -/
theorem dihedral_iff {n : ℕ} (e : Fin n ≃ Fin n) (reverse : Bool)
    (terms : Terms n) (anchors : Finset (Fin n)) (budget : ℝ) :
    (∀ z, (∀ i ∈ anchors, sqNorm (z (e i)) = 1) →
      budget < eval z (relabel e (if reverse then reflected terms else terms))) ↔
    (∀ z, (∀ i ∈ anchors, sqNorm (z i) = 1) → budget < eval z terms) := by
  have hnorm (z : Fin n → Point) (i : Fin n) :
      sqNorm (transportPoint e reverse z i) = sqNorm (z (e i)) := by
    cases reverse <;> simp [transportPoint, norm_reflect]
  constructor
  · intro h z hz
    have hv := h (transportPoint e.symm reverse z) (fun i hi => by
      rw [← hnorm, transport_inverse]
      exact hz i hi)
    rwa [eval_transport, transport_inverse] at hv
  · intro h z hz
    rw [eval_transport]
    exact h _ (fun i hi => (hnorm _ _).trans (hz i hi))

def checkPayload {n : ℕ} (reader : DiskCovering.Exact.Certificate.CompactData.Reader (LocatedBlock n))
    (payload : DiskCovering.Exact.Certificate.CompactData.Payload) : Bool :=
  match DiskCovering.Exact.Certificate.CompactData.parse payload reader with
  | none => false
  | some block => block.check

theorem payload_sound {n : ℕ} {reader : DiskCovering.Exact.Certificate.CompactData.Reader (LocatedBlock n)}
    {payload : DiskCovering.Exact.Certificate.CompactData.Payload} {block : LocatedBlock n}
    (hparse : DiskCovering.Exact.Certificate.CompactData.parse payload reader = some block)
    (h : checkPayload reader payload = true) (z : Fin n → Point) :
    eval z block.lower ≤ eval z block.original :=
  block.sound (by simpa [checkPayload, hparse] using h) z

private def exampleBlock : Block 1 1 :=
  ⟨[(3, .rod 0 1), (3, .norm 1)], [(1, .norm 0)], 1⟩

example : exampleBlock.check = true := by decide +kernel

private def exampleUpdate : Update 1 := ⟨[(2, .norm 0)], [(2, 0)], 1⟩

example : exampleUpdate.check exampleBlock.response = true := by decide +kernel

end DiskCovering.Energy.Schur.SharedSchurKernel
