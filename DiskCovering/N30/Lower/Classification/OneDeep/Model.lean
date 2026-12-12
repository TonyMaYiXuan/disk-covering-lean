module

public import DiskCovering.N30.Lower.Classification.TenDisk.Probes
public import DiskCovering.N30.Lower.Classification.OneDeep.Tree

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.OneDeep
open Root (radius)
open DiskCovering.Geometry.Basic (sqNorm)
open DiskCovering.N30.Lower.Classification.TenDisk

structure Ring where
  radius : Int
  moving : Bool
  constant : Int
  first : Int
  second : Int

def ringProbe (direction : Array (Int × Int)) (ring : Ring) (idx : Nat) : Probe :=
  let d := direction[idx]?.getD (0,0)
  let x := d.1
  let y := d.2
  ⟨ring.radius*x/100000,ring.radius*y/100000,ring.moving,
    (ring.constant+ring.first*x/100000+ring.second*(x*x-y*y)/(100000*100000)).toNat⟩

def forest (direction : Array (Int × Int)) (s : Span) (rings : List Ring) : List Tree :=
  rings.map fun ring => build s (ringProbe direction ring) 11 0

theorem forest_sound (direction : Array (Int × Int)) (s : Span) (rings : List Ring) :
    ∀ t∈forest direction s rings, Sound s t := by
  intro t ht
  obtain ⟨ring,_,rfl⟩ := List.mem_map.mp ht
  exact build_sound _ _ _ _

def inside (s : Span) (p : Probe) : Bool := decide (normCeiling (p.enclosure s) ≤ 45863^2)

theorem inside_sound {s : Span} {p : Probe} {u : ℝ} (hu : s.Mem u)
    (hp : inside s p = true) : sqNorm (p.point u) ≤ 45863^2 :=
  (norm_le_ceiling (p.mem hu)).trans (by exact_mod_cast
    (of_decide_eq_true hp : normCeiling (p.enclosure s) ≤ 45863^2))

structure Profile where
  span : Span
  trees : List Tree
  sound : ∀ t ∈ trees, Sound span t
  outer : Nat
  shell : Nat
  outer_checked : check trees 35863 outer 34 OneDeep.world = true
  shell_checked : check trees 15863 shell 34 OneDeep.world = true
  target : (rows trees).all (inside span) = true
  misses : (rows trees).all (DiskCovering.N30.Lower.Classification.TenDisk.missesPrimary span) = true
  total : 19*outer+10*shell < mass (rows trees)

end DiskCovering.N30.Lower.Classification.OneDeep
