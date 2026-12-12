module

public import DiskCovering.N27.Lower.Residual.SourcePhysical

@[expose] public section

/-!
A finite batch of source certificates may contain different network and
phase dimensions. Each position is checked against the corresponding
original ordered library entry, including its full/positive rod scope.
The certificate's continuous conclusion keeps its own physical placement
and its own domain; neither can be replaced by a source number.
-/
namespace DiskCovering.N27.Lower.Residual.SourceBatch
open DiskCovering.N27.Lower.Residual.PhaseLeaf

structure Packed where
  dimension : ℕ
  free : ℕ
  rods : ℕ
  pairs : ℕ
  projections : ℕ
  rank : ℕ
  rows : ℕ
  certificate : DiskCovering.N27.Lower.Residual.SourcePhysical.Certificate dimension free rods pairs projections rank rows

/-- Each certificate is bound to an original key. A key may identify both
a source and one of its differently weighted closed pieces. -/
def checkIndexed {size : ℕ} {Key : Type*} (original : Key → Option Data)
    (key : Fin size → Key) (target : ℚ) (entries : Fin size → Packed) : Bool :=
  (List.finRange size).all fun i =>
    decide (original (key i) = some (entries i).certificate.data) &&
      (entries i).certificate.check target

theorem indexedEntry {size : ℕ} {Key : Type*} (original : Key → Option Data)
    (key : Fin size → Key) (target : ℚ) (entries : Fin size → Packed)
    (h : checkIndexed original key target entries = true) (i : Fin size) :
    original (key i) = some (entries i).certificate.data ∧
      (entries i).certificate.check target = true := by
  have hi := (List.all_eq_true.mp h) i (List.mem_finRange i)
  simpa only [Bool.and_eq_true, decide_eq_true_eq] using hi

/-- An ordered ordinary chunk uses the actual consecutive source indices.
Separate chunks can be evaluated independently and have different dimensions. -/
def check {size : ℕ} (original : ℕ → Option Data) (target : ℚ)
    (start : ℕ) (entries : Fin size → Packed) : Bool :=
  checkIndexed original (fun i => start + i.val) target entries

theorem entry {size : ℕ} (original : ℕ → Option Data) (target : ℚ)
    (start : ℕ) (entries : Fin size → Packed)
    (h : check original target start entries = true) (i : Fin size) :
    original (start + i.val) = some (entries i).certificate.data ∧
      (entries i).certificate.check target = true :=
  indexedEntry original (fun i => start + i.val) target entries h i

/-- A successful row excludes the checked continuous domain of that same
source. Geometry-to-domain and complete library coverage are separate
obligations and cannot be inferred merely from this theorem. -/
theorem indexedExcludes {size actualCount : ℕ} {Key : Type*}
    (original : Key → Option Data) (key : Fin size → Key) (target : ℚ)
    (entries : Fin size → Packed) (h : checkIndexed original key target entries = true)
    (i : Fin size) (C : Fin actualCount → Point) (p : Placement actualCount)
    (s : ℝ) (x : RVec (entries i).dimension)
    (hp : p.Premises (entries i).certificate.data C s)
    (hangle : ∀ j : Fin ((entries i).dimension + 1), p.anchors j.val =
      (Real.cos ((entries i).certificate.radians x j),
       Real.sin ((entries i).certificate.radians x j)))
    (hdomain : (entries i).certificate.phase.system.Holds x)
    (hs : s^2 ≤ (target : ℝ)) : False :=
  SourcePhysical.Certificate.check_sound (entries i).certificate target
    (indexedEntry original key target entries h i).2 C p s x hp hangle hdomain hs

theorem excludes {size actualCount : ℕ}
    (original : ℕ → Option Data) (target : ℚ) (start : ℕ)
    (entries : Fin size → Packed) (h : check original target start entries = true)
    (i : Fin size) (C : Fin actualCount → Point) (p : Placement actualCount)
    (s : ℝ) (x : RVec (entries i).dimension)
    (hp : p.Premises (entries i).certificate.data C s)
    (hangle : ∀ j : Fin ((entries i).dimension + 1), p.anchors j.val =
      (Real.cos ((entries i).certificate.radians x j),
       Real.sin ((entries i).certificate.radians x j)))
    (hdomain : (entries i).certificate.phase.system.Holds x)
    (hs : s^2 ≤ (target : ℝ)) : False :=
  indexedExcludes original (fun j => start + j.val) target entries h i C p s x hp hangle hdomain hs

end DiskCovering.N27.Lower.Residual.SourceBatch
