module

public import DiskCovering.Exact.Certificate.CompactData
public import DiskCovering.N28.Root.ComparisonRadius
public import DiskCovering.Geometry.Radial.BoundaryFaceCount

@[expose] public section

namespace DiskCovering.N28.Lower.Minimality.Flat27
open Geometry.UnitDiskVoronoi (cell_distance_le)

open scoped BigOperators

/-- A single decoded row binds the original faces and weights to the rational
boundary response and the interval data for its ordered simplex. -/
structure Row where
  key : Nat
  faces : Array Nat
  weights : Array Nat
  anchor : Array Int
  pair : Array Int

def readRow : Exact.Certificate.CompactData.Reader Row := fun c => do
  let (key,c) ← Exact.Certificate.CompactData.readNat c
  let (faces,c) ← Exact.Certificate.CompactData.readArray Exact.Certificate.CompactData.readNat c
  let (weights,c) ← Exact.Certificate.CompactData.readArray Exact.Certificate.CompactData.readNat c
  let (anchor,c) ← Exact.Certificate.CompactData.readArray Exact.Certificate.CompactData.readInt c
  let (pair,c) ← Exact.Certificate.CompactData.readArray Exact.Certificate.CompactData.readInt c
  return (⟨key,faces,weights,anchor,pair⟩,c)

def decode (p : Exact.Certificate.CompactData.Payload) := Exact.Certificate.CompactData.parse p (Exact.Certificate.CompactData.readList readRow)

inductive Vertex
  | anchor (i : Fin 16)
  | center (i : Fin 27)
  | witness (i : Fin 36)
  deriving DecidableEq

def nextOwner (i : Fin 16) := Fin.ofNat 16 (i.val+1)
def onRim (i : Fin 16) : Fin 27 := ⟨i.val,by omega⟩
def member (r : Row) (k : Fin 108) : Fin 27 := Fin.ofNat 27 (r.faces.getD k.val 0)
def faceAt (k : Fin 108) : Fin 36 := Fin.ofNat 36 (k.val/3)

/-- The first 32 rods run between sixteen switches and their two actual
owners. Each of the remaining 108 connects one of the 36 witnesses to the
corresponding entry of its specified triple. -/
def rod (r : Row) (e : Fin 140) : Vertex × Vertex :=
  if e.val < 32 then
    let i := Fin.ofNat 16 (e.val/2)
    (.anchor i,.center (onRim (if e.val%2=0 then i else nextOwner i)))
  else
    let k := Fin.ofNat 108 (e.val-32)
    (.witness (faceAt k),.center (member r k))

noncomputable def weight (r : Row) (e : Fin 140) : ℝ :=
  (r.weights.getD e.val 0 : ℝ) / 10^12

noncomputable def energy (r : Row) (z : Vertex → Point) : ℝ :=
  ∑ e : Fin 140, weight r e * sqDist (z (rod r e).1) (z (rod r e).2)

noncomputable def budget (r : Row) (radius : ℝ) : ℝ :=
  (∑ e : Fin 140, weight r e) * radius^2

def RodsWithin (r : Row) (z : Vertex → Point) (radius : ℝ) : Prop :=
  ∀ e : Fin 140, sqDist (z (rod r e).1) (z (rod r e).2) ≤ radius^2

theorem energy_le {r : Row} {z : Vertex → Point} {radius : ℝ} (h : RodsWithin r z radius) :
    energy r z ≤ budget r radius := by
  unfold energy budget
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (h e) (by dsimp [weight]; positivity)

open Geometry.UnitDiskVoronoi Geometry.Radial.RadialNormalization Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle

/-- A labeling of these actual source faces in a 27-site Voronoi disk.
Nothing about squared rod lengths or the energy is assumed in the labeling. -/
structure Placement (r : Row) {d : Fin 27 → Point} (C : BoundaryCycle d) where
  labels : Fin 27 ≃ Fin 27
  order : Fin 16 ≃ Fin C.count
  face : Fin 36 ≃ VoronoiFace d
  before : ∀ i, labels (onRim i) = C.owner (order i)
  after : ∀ i, labels (onRim (nextOwner i)) = C.owner (C.next (order i))
  incidence : ∀ k, labels (member r k) ∈ (face (faceAt k)).val

noncomputable def Placement.point {r : Row} {d : Fin 27 → Point} {C : BoundaryCycle d}
    (P : Placement r C) : Vertex → Point
  | .anchor i => C.switch (P.order i)
  | .center i => d (P.labels i)
  | .witness f => (P.face f).witness

theorem Placement.rods {r : Row} {d : Fin 27 → Point} {C : BoundaryCycle d}
    (P : Placement r C) {σ : ℝ} (hn : NormalizedCover d σ) : RodsWithin r P.point σ := by
  intro e
  by_cases he : e.val < 32
  · let i := Fin.ofNat 16 (e.val/2)
    have h := C.switch_cells (P.order i)
    by_cases hp : e.val%2 = 0
    · simpa only [rod,he,hp,ite_true,Placement.point,Prod.fst,Prod.snd,P.before] using
        cell_distance_le hn.covering h.1
    · simpa only [rod,he,hp,ite_true,ite_false,Placement.point,Prod.fst,Prod.snd,P.after] using
        cell_distance_le hn.covering h.2
  · let k := Fin.ofNat 108 (e.val-32)
    have hm := (P.face (faceAt k)).witness_mem hn.no_three_collinear _ (P.incidence k)
    simpa only [rod,he,ite_false,Placement.point,Prod.fst,Prod.snd] using
      cell_distance_le hn.covering hm

end DiskCovering.N28.Lower.Minimality.Flat27
