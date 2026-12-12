module

public import DiskCovering.N27.Lower.Classification.OneDeepPriceChecker

@[expose] public section

/-! Closed integer-token encoding of the actual one-deep certificate data.
Decoding has no mathematical trust role: malformed inputs return `none`,
and every decoded certificate still passes the full pure rational checker.
Finite depth fuel is a representation limit, never a truncation accepted
as a successful branch. -/
namespace DiskCovering.N27.Lower.Classification.OneDeepEncoding
open DiskCovering.Exact.Interval DiskCovering.Geometry.Circle.HarmonicCapTree DiskCovering.N27.Lower.Classification.OneDeepPriceChecker

abbrev Reader (α : Type) := List ℤ → Option (α × List ℤ)

def integer : Reader ℤ
  | [] => none
  | x :: xs => some (x, xs)
def natural : Reader ℕ := fun xs => do
  let (x, rest) ← integer xs
  if x < 0 then none else some (x.toNat, rest)
def rational : Reader ℚ := fun xs => do
  let (n, xs) ← integer xs
  let (d, xs) ← integer xs
  if d ≤ 0 then none else some ((n : ℚ) / d, xs)
def bounds : Reader Bounds := fun xs => do
  let (lo, xs) ← rational xs
  let (hi, xs) ← rational xs
  some (⟨lo, hi⟩, xs)
def gridValue (denominator : ℕ) : Reader ℚ := fun xs => do
  let (n, xs) ← integer xs
  some ((n : ℚ) / denominator, xs)
def angle : Reader ℚ := gridValue (10 ^ 9)
def many {α : Type} (read : Reader α) : ℕ → Reader (List α)
  | 0 => fun xs => some ([], xs)
  | n + 1 => fun xs => do
      let (a, xs) ← read xs
      let (as, xs) ← many read n xs
      some (a :: as, xs)
def angleList : Reader (List ℚ) := fun xs => do
  let (n, xs) ← natural xs
  many angle n xs

def valueCertificate : Reader ValueCertificate := fun xs => do
  let (a, xs) ← angle xs
  let (lo, xs) ← gridValue (10 ^ 10) xs
  let (hi, xs) ← gridValue (10 ^ 10) xs
  some (⟨a, ⟨lo, hi⟩⟩, xs)

def starTree : ℕ → Reader Tree
  | 0 => fun _ => none
  | n + 1 => fun xs => do
      let (tag, xs) ← natural xs
      if tag = 3 then
        let (a, xs) ← starTree n xs
        let (b, xs) ← starTree n xs
        some (.split a b, xs)
      else
        let (v, xs) ← valueCertificate xs
        if tag = 0 then some (.leaf .direct v, xs)
        else if tag = 1 then some (.leaf .increasing v, xs)
        else if tag = 2 then some (.leaf .decreasing v, xs)
        else none

def optionalStarTree : Reader (Option Tree) := fun xs => do
  let (tag, xs) ← natural xs
  if tag = 0 then some (none, xs)
  else if tag = 1 then
    let (tree, xs) ← starTree 128 xs
    some (some tree, xs)
  else none

def starCertificate : Reader DiskCovering.N27.Lower.Classification.OneDeepStarChecker.Certificate := fun xs => do
  let (shell, xs) ← bounds xs
  let (bound, xs) ← rational xs
  let (a, xs) ← optionalStarTree xs
  let (b, xs) ← optionalStarTree xs
  let (c, xs) ← optionalStarTree xs
  let (d, xs) ← optionalStarTree xs
  some (⟨shell, bound, ![a, b, c, d]⟩, xs)

def ownerCertificate : Reader OwnerCertificate := fun xs => do
  let (outer, xs) ← angle xs
  let (radial, xs) ← angleList xs
  some (⟨outer, radial⟩, xs)

def endpointCertificate : Reader EndpointCertificate := fun xs => do
  let (tag, xs) ← integer xs
  let (a, xs) ← angle xs
  if tag = 1 then some (.asin a, xs)
  else if tag = -1 then some (.acos a, xs)
  else if tag = 0 then
    let (b, xs) ← angle xs
    some (.mixed a b, xs)
  else none

def jointLeaf : Reader JointLeaf := fun xs => do
  let (endpoint, xs) ← endpointCertificate xs
  let (common, xs) ← angle xs
  let (shell, xs) ← angleList xs
  let (owner, xs) ← ownerCertificate xs
  let (star, xs) ← natural xs
  some (⟨endpoint, common, shell, owner, star⟩, xs)

def jointTree : ℕ → Reader JointTree
  | 0 => fun _ => none
  | n + 1 => fun xs => do
      let (tag, xs) ← natural xs
      if tag = 0 then some (.empty, xs)
      else if tag = 1 then
        let (c, xs) ← jointLeaf xs
        some (.leaf c, xs)
      else if tag = 2 ∨ tag = 3 then
        let (a, xs) ← jointTree n xs
        let (b, xs) ← jointTree n xs
        some ((if tag = 2 then .ownerSplit a b else .shellSplit a b), xs)
      else none

def outerTree : ℕ → Reader OuterTree
  | 0 => fun _ => none
  | n + 1 => fun xs => do
      let (tag, xs) ← natural xs
      if tag = 0 then
        let (c, xs) ← ownerCertificate xs
        some (.leaf c, xs)
      else if tag = 1 then
        let (a, xs) ← outerTree n xs
        let (b, xs) ← outerTree n xs
        some (.split a b, xs)
      else none

def certificate : Reader DiskCovering.N27.Lower.Classification.OneDeepPriceChecker.Certificate := fun xs => do
  let (count, xs) ← natural xs
  let (stars, xs) ← many starCertificate count xs
  let (single, xs) ← jointTree 128 xs
  let (hasDouble, xs) ← natural xs
  let (double, xs) ← if hasDouble = 0 then some (none, xs)
    else if hasDouble = 1 then do
      let (tree, xs) ← jointTree 128 xs
      some (some tree, xs)
    else none
  let (outer, xs) ← outerTree 128 xs
  some (⟨stars.toArray, single, double, outer⟩, xs)

def decode (text : String) : Option DiskCovering.N27.Lower.Classification.OneDeepPriceChecker.Certificate := do
  let tokens ← (text.splitOn " ").mapM String.toInt?
  let (c, rest) ← certificate tokens
  if rest.isEmpty then some c else none

def check (row : DiskCovering.N27.Lower.Classification.OneDeepPriceData.Row) (text : String) : Bool :=
  match decode text with
  | none => false
  | some c => c.check row

theorem sound {row : DiskCovering.N27.Lower.Classification.OneDeepPriceData.Row} {text : String}
    (h : check row text = true) :
    ∃ c : DiskCovering.N27.Lower.Classification.OneDeepPriceChecker.Certificate, c.check row = true := by
  unfold check at h
  cases hc : decode text with
  | none => simp [hc] at h
  | some c => exact ⟨c, by simpa only [hc] using h⟩

end DiskCovering.N27.Lower.Classification.OneDeepEncoding
