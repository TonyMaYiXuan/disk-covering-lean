module

public import Mathlib.LinearAlgebra.Matrix.Notation
public import DiskCovering.N16.Lower.Candidate.QuinticInputArray
meta import DiskCovering.N16.Lower.Candidate.QuinticInputArray

@[expose] public section

set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace DiskCovering.N16.Lower.Candidate.QuinticData
/-! The exact quintic input is supplied once as the materialized integer-word
array.  These projections preserve the generator layout without reparsing a
large string for every mode or Bernstein index. -/
open DiskCovering.N16.Lower.Candidate.QuinticInputArray

structure Mode where
  radius : Fin 3
  positive : Nat
  negative : Nat
  u : Int
  v : Int
  remainder : Int
  frequency : Fin 12 → Int

structure ScalarMode where
  radius : Fin 3
  positive : Nat
  negative : Nat
  u : Fin 54 → Int
  v : Fin 54 → Int
  remainder : Fin 54 → Int

def words : Array Int := runtimeWords

/- The first seven words are the generator header; the original projections
   are indexed from the first cosine-table word. -/
def intAt (n : Nat) : Int := words[n + 7]!
def natAt (n : Nat) : Nat := (intAt n).toNat
def radiusAt (n : Nat) : Fin 3 := Fin.ofNat 3 (natAt n)

def cosTable (r : Fin 3) (p q : Fin 6) : Int :=
  intAt (2 * ((r.val*36) + (p.val*6) + q.val))

def sinTable (r : Fin 3) (p q : Fin 6) : Int :=
  intAt (2 * ((r.val*36) + (p.val*6) + q.val) + 1)

def modeAt (i : Fin 2278) : Mode :=
  let b := 216 + 18*i.val
  { radius := radiusAt b, positive := natAt (b+1), negative := natAt (b+2),
    u := intAt (b+3), v := intAt (b+4), remainder := intAt (b+5),
    frequency := fun j => intAt (b+6+j.val) }

def modes : Fin 2278 → Mode := modeAt

def boundsOffset : Nat := 216 + 2278*18
def scalarOffset : Nat := boundsOffset + 54

def scalarAt (i : Fin 67) : ScalarMode :=
  let b := scalarOffset + 165*i.val
  { radius := radiusAt b, positive := natAt (b+1), negative := natAt (b+2),
    u := fun k => intAt (b+3+3*k.val),
    v := fun k => intAt (b+4+3*k.val),
    remainder := fun k => intAt (b+5+3*k.val) }

def scalarModes : Fin 67 → ScalarMode := scalarAt
def scalarBounds (k : Fin 54) : Int := intAt (boundsOffset+k.val)
def indexOffset : Nat := scalarOffset + 165*67
def indexAt (i : Fin 4368) : Fin 5 → Nat :=
  fun j => natAt (indexOffset + 5*i.val + j.val)
def fixedScale : Int := 1000000000000000000
def tableScale : Int := 100000000
def modeCount : Nat := 2278
def scalarModeCount : Nat := 67

theorem word_count : words.size = 74176 := by native_decide

theorem scalar_record_width : scalarOffset + 165*67 = indexOffset := by rfl
end DiskCovering.N16.Lower.Candidate.QuinticData
