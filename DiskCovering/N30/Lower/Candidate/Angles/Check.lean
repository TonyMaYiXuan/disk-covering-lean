module

public import DiskCovering.N30.Lower.Candidate.RelativeFilling
public import DiskCovering.Energy.Harmonic.RationalHarmonicCertificate
public import DiskCovering.Energy.Simplex.SignedCircleSimplex
public import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section

namespace DiskCovering.N30.Lower.Candidate.Angles
open Energy.Graph (weightedEnergy)

open scoped BigOperators
open Energy.Simplex.SignedCircleCertificate

abbrev Parser (α : Type) := StateT Exact.Certificate.CompactStream.Cursor Option α
abbrev Sites := Fin 30 × Fin 30 × Fin 30
structure ArcPair where
  left : Fin 16
  right : Fin 16
  cosLower : Int
  sinLower : Int
  sinUpper : Int
  anchorCosLower : Int
  anchorCosUpper : Int
  deriving Inhabited, DecidableEq

structure Data where
  faces : Array Sites
  weights : Array Int
  total : Int
  denominator : Int
  response : Array Int
  conductance : Array Int
  reference : Array Int
  pairs : Array ArcPair
  deriving Inhabited, DecidableEq

def readFin (n : Nat) : Parser (Fin n) := fun c => do
  let (i,next) ← Exact.Certificate.CompactStream.readNat c
  if h : i < n then return (⟨i,h⟩,next) else none

def readSites : Parser Sites := do
  let a ← readFin 30
  let b ← readFin 30
  let c ← readFin 30
  return (a,b,c)

def readPair : Parser ArcPair := do
  let a ← readFin 16
  let b ← readFin 16
  let l ← Exact.Certificate.CompactStream.readInt
  let s ← Exact.Certificate.CompactStream.readInt
  let t ← Exact.Certificate.CompactStream.readInt
  let c ← Exact.Certificate.CompactStream.readInt
  let f ← Exact.Certificate.CompactStream.readInt
  return ⟨a,b,l,s,t,c,f⟩

def readData : Parser Data := do
  let fs ← Exact.Certificate.CompactStream.readMany readSites 24
  let ws ← Exact.Certificate.CompactStream.readMany Exact.Certificate.CompactStream.readInt 104
  let total ← Exact.Certificate.CompactStream.readInt
  let den ← Exact.Certificate.CompactStream.readInt
  let ts ← Exact.Certificate.CompactStream.readMany Exact.Certificate.CompactStream.readInt (54*16)
  let ks ← Exact.Certificate.CompactStream.readMany Exact.Certificate.CompactStream.readInt 120
  let angles ← Exact.Certificate.CompactStream.readMany Exact.Certificate.CompactStream.readInt 16
  let pairs ← Exact.Certificate.CompactStream.readMany readPair 120
  return ⟨fs.toArray,ws.toArray,total,den,ts.toArray,ks.toArray,angles.toArray,pairs.toArray⟩

def decode (p : Exact.Certificate.CompactStream.Payload) : Option Data := Exact.Certificate.CompactStream.parse p readData

def center (v : Fin 30) : Fin 70 := Fin.natAdd 16 (Fin.castAdd 24 v)

def edge (m : Data) (e : Fin 104) : Fin 70 × Fin 70 :=
  if h : e.val < 72 then
    let t : Fin 24 := ⟨e.val / 3, by omega⟩
    let f := m.faces.getD t.val default
    let v := if e.val % 3 = 0 then f.1 else if e.val % 3 = 1 then f.2.1 else f.2.2
    (Fin.natAdd 46 t,center v)
  else
    let i : Fin 16 := ⟨(e.val-72)/2, by omega⟩
    let v : Fin 30 := ⟨(i.val+(e.val-72)%2)%16, by omega⟩
    (Fin.castAdd 54 i,center v)

def lower : ℚ := (10903/50000 : ℚ)^2
def gapCap : ℚ := 69966144/1000000000

def pairWeight (m : Data) (e : Fin 120) : ℚ :=
  (m.conductance.getD e.val 0 : ℚ)/((m.total*m.denominator : Int) : ℚ)

def harmonic (m : Data) : Energy.Harmonic.RationalHarmonicCertificate.Certificate 16 54 104 120 where
  edges := edge m
  weights := fun e => (m.weights.getD e.val 0 : ℚ)/(m.total : ℚ)
  response := fun i j => (m.response.getD (16*i.val+j.val) 0 : ℚ)/(m.denominator : ℚ)
  pairs := fun e => let p := m.pairs.getD e.val default; (p.left,p.right)
  coefficients := pairWeight m

def circle (m : Data) : Certificate 16 120 where
  gapCap := gapCap
  anchor := fun i => (m.reference.getD i.val 0 : ℚ)/10^9
  pairs := fun e =>
    let p := m.pairs.getD e.val default
    ⟨p.left,p.right,pairWeight m e,(p.cosLower : ℚ)/10^9, 2,
      (p.sinLower : ℚ)/10^9,(p.sinUpper : ℚ)/10^9,(p.anchorCosLower : ℚ)/10^9,
      (p.anchorCosUpper : ℚ)/10^9⟩
  gram := ⟨#[],#[],0⟩
  negativeUpperThreshold := fun _ => 0
  negativeLowerThreshold := fun _ => 0
  negativeRadius := fun _ => 0
  linearThreshold := 0

def check (m : Data) : Bool :=
  Energy.Harmonic.RationalHarmonicCertificate.check (harmonic m) &&
    Energy.Simplex.SignedCircleSimplex.check (circle m) (fun _ => 1) lower

theorem chordEnergy (m : Data) (u : Fin 16 → ℝ) :
    weightedEnergy (harmonic m).pairs (fun e => ((harmonic m).coefficients e : ℝ))
      (fun i => (Real.cos (2*Real.pi*u i),Real.sin (2*Real.pi*u i))) =
    energy (circle m) u := by
  unfold weightedEnergy energy
  apply Finset.sum_congr rfl
  intro e _
  let p := m.pairs.getD e.val default
  let a := 2*Real.pi*u p.left
  let b := 2*Real.pi*u p.right
  change (pairWeight m e : ℝ)*sqDist (Real.cos a,Real.sin a) (Real.cos b,Real.sin b) =
    2*(pairWeight m e : ℝ)*(1-Real.cos (2*Real.pi*(u p.right-u p.left)))
  have hd : 2*Real.pi*(u p.right-u p.left) = b-a := by dsimp [a,b]; ring
  rw [hd, Real.cos_sub]
  unfold sqDist
  dsimp
  linear_combination (pairWeight m e : ℝ)*(Real.sin_sq_add_cos_sq a) +
    (pairWeight m e : ℝ)*(Real.sin_sq_add_cos_sq b)

theorem response_lower (m : Data) (hc : check m = true) (g u : Fin 16 → ℝ)
    (hg : CappedTurns (circle m) g u) (z : Fin 70 → Point) (t : ℝ)
    (ha : ∀ i : Fin 16, z (Fin.castAdd 54 i) =
      (Real.cos (2*Real.pi*u i),Real.sin (2*Real.pi*u i)))
    (hr : ∀ e : Fin 104, sqDist (z (edge m e).1) (z (edge m e).2) ≤ t) :
    (lower : ℝ) ≤ t := by
  obtain ⟨hH,hC⟩ := Bool.and_eq_true_iff.mp hc
  have hl := Energy.Simplex.SignedCircleSimplex.check_sound (circle m) (fun _ => 1) lower hC g u hg
  have hh := Energy.Harmonic.RationalHarmonicCertificate.sound (harmonic m) hH (fun i => 2*Real.pi*u i) z t ha hr
  rw [chordEnergy m u] at hh
  exact hl.trans hh

theorem cap_contains_radians {g : ℝ} (hg : g ≤ (54951279:ℝ)/125000000) :
    g/(2*Real.pi) ≤ (gapCap : ℝ) := by
  apply (div_le_iff₀ (by positivity : 0 < 2*Real.pi)).mpr
  have hp := Energy.Simplex.SignedCircleCertificate.pi_bounds.1
  norm_num [gapCap, Energy.Simplex.SignedCircleCertificate.piLower] at hp ⊢
  linarith

end DiskCovering.N30.Lower.Candidate.Angles
