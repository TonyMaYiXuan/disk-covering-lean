module

public import DiskCovering.N27.Lower.NativeKernel
public import Mathlib.Data.Rat.Defs
public import Mathlib.Tactic

@[expose] public section

/-! Pure compact data decoding shared by all N27 data families.

The alphabet is the ASCII string
`ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789-_`.
Each character carries five low bits; values 32..63 continue a natural.
The low five bits are little endian.  A multi-character natural cannot end
in zero.  Invalid characters and an unfinished natural are rejected.

Typed parsers reject zero rational denominators, out-of-range finite
indices, truncated records and trailing words.  Successful decoding is
only a format check; every consumer still checks its mathematical data.
No external file, IO, unsafe implementation or trusted deserializer is used.
-/
namespace DiskCovering.N27.Lower.Residual.PhaseClosure.CompactSourcesCodec

def digit (c : Char) : Option Nat :=
  let v := c.toNat
  if 65 ≤ v ∧ v ≤ 90 then some (v - 65)
  else if 97 ≤ v ∧ v ≤ 122 then some (v - 97 + 26)
  else if 48 ≤ v ∧ v ≤ 57 then some (v - 48 + 52)
  else if v = 45 then some 62
  else if v = 95 then some 63
  else none

def digitByte (b : UInt8) : Option Nat :=
  if 65 ≤ b && b ≤ 90 then some (b.toNat - 65)
  else if 97 ≤ b && b ≤ 122 then some (b.toNat - 97 + 26)
  else if 48 ≤ b && b ≤ 57 then some (b.toNat - 48 + 52)
  else if b == 45 then some 62
  else if b == 95 then some 63
  else none

def decodeBytes (bytes : ByteArray) (pos value shift : Nat) (out : Array Nat) :
    Option (Array Nat) :=
  if pos < bytes.size then
    match digitByte (bytes.get! pos) with
    | none => none
    | some d =>
        if d < 32 then
          if shift = 0 ∨ 0 < d then
            decodeBytes bytes (pos + 1) 0 0 (out.push (value + (d <<< shift)))
          else none
        else
          decodeBytes bytes (pos + 1) (value + ((d - 32) <<< shift)) (shift + 5) out
  else if shift = 0 then some out else none
termination_by bytes.size - pos

def decode (text : String) : Option (Array Nat) :=
  let bytes := text.toUTF8
  decodeBytes bytes 0 0 0 (Array.mkEmpty (bytes.size / 2 + 1))

abbrev decodeNat := decode

structure Cursor where
  words : Array Nat
  position : Nat := 0

abbrev Parser (α : Type) := StateT Cursor Option α

def reject {α : Type} : Parser α := fun _ => none

def nat : Parser Nat := fun s => do
  let x ← s.words[s.position]?
  pure (x, { s with position := s.position + 1 })

def int : Parser Int := do
  let x ← nat
  pure (if x % 2 = 0 then ((x / 2 : Nat) : Int) else -((x / 2 + 1 : Nat) : Int))

def rat : Parser Rat := do
  let a ← int
  let b ← nat
  if 0 < b then pure ((a : Rat) / (b : Rat)) else reject

def bool : Parser Bool := do
  match ← nat with
  | 0 => pure false
  | 1 => pure true
  | _ => reject

def fin (n : Nat) : Parser (Fin n) := do
  let a ← nat
  if h : a < n then pure ⟨a, h⟩ else reject

def fixedListAux {α : Type} (p : Parser α) : Nat → List α → Parser (List α)
  | 0, acc => pure acc.reverse
  | n + 1, acc => do
      let v ← p
      fixedListAux p n (v :: acc)

def fixedList {α : Type} (n : Nat) (p : Parser α) : Parser (List α) :=
  fixedListAux p n []

def list {α : Type} (p : Parser α) : Parser (List α) := do
  fixedList (← nat) p

def arrayAux {α : Type} (p : Parser α) : Nat → Array α → Parser (Array α)
  | 0, acc => pure acc
  | n + 1, acc => do
      let v ← p
      arrayAux p n (acc.push v)

def array {α : Type} (p : Parser α) : Parser (Array α) := do
  let n ← nat
  arrayAux p n (Array.mkEmpty (min n 65536))

def pair {α β : Type} (a : Parser α) (b : Parser β) : Parser (α × β) := do
  pure (← a, ← b)

def option {α : Type} (p : Parser α) : Parser (Option α) := do
  match ← nat with
  | 0 => pure none
  | 1 => return some (← p)
  | _ => reject

def parseWords {α : Type} (p : Parser α) (words : Array Nat) : Option α := do
  let (a, rest) ← p { words := words }
  if rest.position = words.size then some a else none

def parse {α : Type} (p : Parser α) (text : String) : Option α := do
  parseWords p (← decode text)

inductive Command where
  | literal (words : Array Nat)
  | copy (distance length : Nat)

def command : Parser Command := do
  match ← nat with
  | 0 => return .literal (← array nat)
  | 1 => return .copy (← nat) (← nat)
  | _ => reject

def compressedDocument : Parser (Nat × List Command) := do
  let version ← nat
  if version ≠ 1 then reject else
    return (← nat, ← list command)

def appendCopy (distance : Nat) : Nat → Array Nat → Option (Array Nat)
  | 0, words => some words
  | count + 1, words => do
      let value ← words[words.size - distance]?
      appendCopy distance count (words.push value)

def expand (expected : Nat) (commands : List Command) : Option (Array Nat) := do
  let words ← commands.foldlM (fun current c => match c with
    | .literal part =>
        if current.size + part.size ≤ expected then some (current ++ part) else none
    | .copy distance count =>
        if 0 < distance ∧ distance ≤ current.size ∧ current.size + count ≤ expected then
          appendCopy distance count current
        else none) (Array.mkEmpty (min expected 65536))
  if words.size = expected then some words else none

/-- Exact shared-subsequence expansion.  Back references may overlap, but
must point strictly backwards; every command stays inside the declared
final length.  This is followed by the same typed mathematical parser. -/
def inflate (text : String) : Option (Array Nat) := do
  let (expected, commands) ← parse compressedDocument text
  expand expected commands

def parseCompressed {α : Type} (p : Parser α) (text : String) : Option α := do
  parseWords p (← inflate text)

/-- The format gate evaluates only a Bool, even when the parsed type has
function fields or no decidable equality.  The exact returned value is
then bound logically to the total consumer's getD expression. -/
theorem some_getD {α : Type} (o : Option α) (fallback : α)
    (h : o.isSome=true) : o=some (o.getD fallback) := by
  cases o <;> simp_all

/-- Successful records consumed exactly the whole decoded stream. -/
theorem parseWords_complete {α : Type} (p : Parser α) (words : Array Nat) (a : α)
    (h : parseWords p words = some a) :
    ∃ rest, p { words := words } = some (a, rest) ∧ rest.position = words.size := by
  unfold parseWords at h
  cases hp : p { words := words } with
  | none => simp [hp] at h
  | some result =>
      rcases result with ⟨b, rest⟩
      rw [hp] at h
      change (if rest.position = words.size then some b else none) = some a at h
      split at h
      next hc =>
        have hb : b = a := Option.some.inj h
        subst b
        exact ⟨rest, rfl, hc⟩
      next hc => simp at h

theorem malformed_rejected :
    decode "/" = none ∧ decode "g" = none ∧ decode "gA" = none ∧
    parse rat "AA" = none ∧ parse (fin 1) "B" = none ∧
    parse nat "AA" = none := by decide +kernel

theorem representative_decode :
    decode "ABfAgB" = some #[0, 1, 31, 0, 32] := by decide +kernel

private theorem digitByte_eq_native (b : UInt8) :
    digitByte b = DiskCovering.N27.Lower.NativeKernel.codecDigitByte b := by
  unfold digitByte DiskCovering.N27.Lower.NativeKernel.codecDigitByte
  rfl

private theorem decodeBytes_eq_native (bytes : ByteArray) (pos value shift : Nat)
    (out : Array Nat) :
    decodeBytes bytes pos value shift out =
      DiskCovering.N27.Lower.NativeKernel.codecDecodeBytes bytes pos value shift out := by
  unfold decodeBytes DiskCovering.N27.Lower.NativeKernel.codecDecodeBytes
  by_cases hpos : pos < bytes.size
  · simp only [hpos, ↓reduceIte, ← digitByte_eq_native]
    cases hd : digitByte (bytes.get! pos) with
    | none => rfl
    | some d =>
      simp only []
      by_cases hlt : d < 32
      · simp only [hlt, ↓reduceIte]
        have hcond : (shift = 0 ∨ 0 < d) ↔ ((shift == 0 || 0 < d) = true) := by
          simp [Bool.or_eq_true, beq_iff_eq]
        by_cases hc : shift = 0 ∨ 0 < d
        · have hc' : (shift == 0 || decide (0 < d)) = true := hcond.mp hc
          simp only [hc, hc', ↓reduceIte]
          exact decodeBytes_eq_native bytes (pos + 1) 0 0 (out.push (value + (d <<< shift)))
        · have hc' : (shift == 0 || decide (0 < d)) = false :=
            Bool.eq_false_iff.mpr (fun h => hc (hcond.mpr h))
          simp [hc, hc']
      · simp only [hlt, ↓reduceIte]
        exact decodeBytes_eq_native bytes (pos + 1) (value + ((d - 32) <<< shift)) (shift + 5) out
  · simp only [hpos, ↓reduceIte]
    by_cases hs : shift = 0 <;> simp [hs]
termination_by bytes.size - pos

private theorem appendCopy_eq_native (distance : Nat) (count : Nat) (words : Array Nat) :
    appendCopy distance count words =
      DiskCovering.N27.Lower.NativeKernel.codecAppendCopy distance count words := by
  induction count generalizing words with
  | zero => rfl
  | succ k ih =>
    unfold appendCopy DiskCovering.N27.Lower.NativeKernel.codecAppendCopy
    cases h : words[words.size - distance]? with
    | none => rfl
    | some v => exact ih (words.push v)

@[csimp] theorem decodeBytes_csimp :
    @decodeBytes = @DiskCovering.N27.Lower.NativeKernel.codecDecodeBytes := by
  funext bytes pos value shift out
  exact decodeBytes_eq_native bytes pos value shift out

@[csimp] theorem appendCopy_csimp :
    @appendCopy = @DiskCovering.N27.Lower.NativeKernel.codecAppendCopy := by
  funext distance count words
  exact appendCopy_eq_native distance count words

end DiskCovering.N27.Lower.Residual.PhaseClosure.CompactSourcesCodec
