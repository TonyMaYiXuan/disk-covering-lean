module

public import DiskCovering.N26.Lower.Residual.AreaRows
public import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section

namespace DiskCovering.N26.Lower.Residual

open Exact.Certificate.CompactStream DiskCovering.N26.Lower.Exact.Kernels.AreaPrice

structure FanPacket (n : ℕ) where
  source : Source n
  prices : Prices n

def index (n : ℕ) : Reader (Fin n) := fun c => do
  let (i,t) ← readNat c
  if h : i < n then return (⟨i,h⟩,t) else none

def edge (n : ℕ) : Reader (Fin n × Fin n) := fun c => do
  let (i,t) ← index n c
  let (j,t) ← index n t
  return ((i,j),t)

def price (n : ℕ) : Reader (ℕ × Charge n) := fun c => do
  let (w,t) ← readNat c
  let (k,t) ← readNat t
  match k with
  | 0 => do
    let ((i,j),t) ← edge n t
    return ((w,.rod i j),t)
  | 1 => do
    let (i,t) ← index n t
    return ((w,.pinUnit i false),t)
  | 2 => do
    let (i,t) ← index n t
    return ((w,.pinUnit i true),t)
  | 3 => return ((w,.allFaces),t)
  | 4 => return ((w,.remainingFaces),t)
  | _ => none

def readFanAt (total n : ℕ) : Reader (FanPacket n) := fun c => do
  let (pins,t) ← readList (edge n) c
  let (owners,t) ← readList (edge n) t
  let (selected,t) ← readList (edge n) t
  let (remaining,t) ← readNat t
  let (prices,t) ← readList (price n) t
  return (⟨⟨pins,owners,selected,remaining,total⟩,prices⟩,t)

def readFan := readFanAt 36

def checkFan (n : ℕ) (code : Payload) : Bool :=
  match parse code (readFan n) with
  | some p => DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.check p.source 100000000 1 (37304/10000) p.prices
  | none => false

theorem fan_sound {n : ℕ} {code : Payload} (h : checkFan n code = true) :
    ∃ p, parse code (readFan n) = some p ∧
      DiskCovering.N26.Lower.Exact.Kernels.AreaPrice.check p.source 100000000 1 (37304/10000) p.prices = true := by
  cases he : parse code (readFan n) with
  | none => simp [checkFan,he] at h
  | some p => exact ⟨p,rfl,by simpa [checkFan,he] using h⟩

end DiskCovering.N26.Lower.Residual
