module

public import DiskCovering.N30.Lower.Classification.OneDeep.Obstruction
public import DiskCovering.Exact.Certificate.DecodedBlocks
public import DiskCovering.N30.Lower.Classification.OneDeep.ArrayCoverage
meta import DiskCovering.N30.Lower.Classification.OneDeep.ArrayCoverage
public import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.TwoFanAttached
open DiskCovering.Geometry.Basic (sqNorm)

open DiskCovering.N30.Lower.Classification.TenDisk DiskCovering.N30.Lower.Classification.OneDeep

/-- Successive directions of the original array are interpolated in integer
coordinates. All subsequent distance tests use the resulting integer points. -/
def directions : Array (Int × Int) := (Array.range 8192).map fun i =>
  let j := i/4
  let t : Int := (i%4 : Nat)
  let a := OneDeep.Directions.points[j]?.getD (0,0)
  let b := OneDeep.Directions.points[(j+1)%2048]?.getD (0,0)
  (((4-t)*a.1+t*b.1)/4,((4-t)*a.2+t*b.2)/4)
attribute [irreducible] directions

def forest (s : Span) (rings : List Ring) : List Tree :=
  rings.map fun ring => build s (ringProbe directions ring) 13 0

theorem sound (s : Span) (rings : List Ring) : ∀ t∈forest s rings, Sound s t := by
  intro t ht
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp ht
  exact build_sound _ _ _ _

structure Proposal where
  inner : List Ring
  annulus : List Ring
  boundary : List Ring
deriving Inhabited

def readRing : Exact.Certificate.CompactStream.Reader Ring := fun c => do
  let (r,c) ← Exact.Certificate.CompactStream.readInt c
  let (moving,c) ← Exact.Certificate.CompactStream.readNat c
  let (a,c) ← Exact.Certificate.CompactStream.readInt c
  let (b,c) ← Exact.Certificate.CompactStream.readInt c
  let (d,c) ← Exact.Certificate.CompactStream.readInt c
  return (⟨r,moving == 1,a,b,d⟩,c)

def readProposal : Exact.Certificate.CompactStream.Reader Proposal := fun c => do
  let (a,c) ← Exact.Certificate.CompactStream.readList readRing c
  let (b,c) ← Exact.Certificate.CompactStream.readList readRing c
  let (d,c) ← Exact.Certificate.CompactStream.readList readRing c
  return (⟨a,b,d⟩,c)

def decode (p : Exact.Certificate.CompactStream.Payload) : Option (List Proposal) :=
  Exact.Certificate.CompactStream.parse p (Exact.Certificate.CompactStream.readList readProposal)

abbrev DataBlock := Exact.Certificate.IndexedBlocks.DecodedBlock decode

def innerTarget (s : Span) (p : Probe) : Bool :=
  decide (normCeiling (p.enclosure s) ≤ 25820^2)
def outerTarget (s : Span) (p : Probe) : Bool :=
  decide (45811^2 ≤ distanceFloor (p.enclosure s) zeroBox ∧ normCeiling (p.enclosure s) ≤ 45820^2)
def fieldTarget (s : Span) (p : Probe) : Bool :=
  decide (normCeiling (p.enclosure s) ≤ 45820^2)

theorem innerTarget_sound {s : Span} {p : Probe} {u : ℝ} (hu : s.Mem u)
    (h : innerTarget s p=true) : sqNorm (p.point u)≤25820^2 :=
  (norm_le_ceiling (p.mem hu)).trans (by exact_mod_cast
    (of_decide_eq_true h : normCeiling (p.enclosure s)≤25820^2))

theorem fieldTarget_sound {s : Span} {p : Probe} {u : ℝ} (hu : s.Mem u)
    (h : fieldTarget s p=true) : sqNorm (p.point u)≤45820^2 :=
  (norm_le_ceiling (p.mem hu)).trans (by exact_mod_cast
    (of_decide_eq_true h : normCeiling (p.enclosure s)≤45820^2))

theorem outerTarget_sound {s : Span} {p : Probe} {u : ℝ} (hu : s.Mem u)
    (h : outerTarget s p=true) : 45811^2 ≤ sqNorm (p.point u) ∧ sqNorm (p.point u)≤45820^2 := by
  obtain ⟨hl,hr⟩ := (of_decide_eq_true h :
    45811^2 ≤ distanceFloor (p.enclosure s) zeroBox ∧ normCeiling (p.enclosure s)≤45820^2)
  have hz : zeroBox.Mem (0,0) := by norm_num [zeroBox, TenDisk.Box.Mem, DiskCovering.N30.Lower.Classification.TenDisk.singleton, TenDisk.Span.Mem]
  have hh := distanceFloor_le (p.mem hu) hz
  change (distanceFloor (p.enclosure s) zeroBox:ℝ)≤sqDist (p.point u) (0,0) at hh
  rw [show sqDist (p.point u) (0,0)=sqNorm (p.point u) by simp [sqDist,sqNorm]] at hh
  exact ⟨(by exact_mod_cast hl : (45811:ℝ)^2≤(distanceFloor (p.enclosure s) zeroBox:ℝ)).trans hh,
    (norm_le_ceiling (p.mem hu)).trans (by exact_mod_cast hr)⟩

structure Priced (outerCount shellCount : ℕ) (allowExtras : Bool) where
  span : Span
  inner : List Tree
  annulus : List Tree
  boundary : List Tree
  inner_sound : ∀ t∈inner, Sound span t
  annulus_sound : ∀ t∈annulus, Sound span t
  boundary_sound : ∀ t∈boundary, Sound span t
  otherPrice : Nat
  shellPrice : Nat
  outer_checked : check (boundary++annulus) 35820 otherPrice 34 DiskCovering.N30.Lower.Classification.OneDeep.world=true
  shell_checked : check (inner++annulus) 15820 shellPrice 34 DiskCovering.N30.Lower.Classification.OneDeep.world=true
  extra_checked : allowExtras=true → check annulus 0 otherPrice 34 DiskCovering.N30.Lower.Classification.OneDeep.world=true
  inner_target : (rows inner).all (innerTarget span)=true
  field_target : (rows annulus).all (fieldTarget span)=true
  boundary_target : (rows boundary).all (outerTarget span)=true
  inner_misses : (rows inner).all (missesPrimary span)=true
  field_misses : (rows annulus).all (missesPrimary span)=true
  total : outerCount*otherPrice+shellCount*shellPrice <
    mass (rows inner)+mass (rows annulus)+mass (rows boundary)

abbrev Family := Priced 19 10 true

end DiskCovering.N30.Lower.Classification.TwoFanAttached
