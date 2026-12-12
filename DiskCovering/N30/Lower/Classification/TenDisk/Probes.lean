module

public import DiskCovering.N30.Lower.Classification.TenDisk.Checker
public import DiskCovering.Exact.Certificate.DecodedBlocks
public import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.TenDisk
open Geometry.Basic (sqNorm)

def readPair : Exact.Certificate.CompactStream.Reader (Int × Int) := fun c => do
  let (x,c) ← Exact.Certificate.CompactStream.readInt c
  let (y,c) ← Exact.Certificate.CompactStream.readInt c
  return ((x,y),c)

def decodePairs (p : Exact.Certificate.CompactStream.Payload) := Exact.Certificate.CompactStream.parse p (Exact.Certificate.CompactStream.readList readPair)
abbrev PointBlock := Exact.Certificate.IndexedBlocks.DecodedBlock decodePairs

def fixed (w : Nat) (p : Int × Int) : Probe := ⟨p.1,p.2,false,w⟩
def moving (p : Int × Int) (w : Nat) : Probe := ⟨p.1,p.2,true,w⟩

def inside (s : Span) (p : Probe) := decide (normCeiling (p.enclosure s) ≤ 25800^2)

def missesPrimary (s : Span) (p : Probe) : Bool :=
  if p.moving then decide (10000^2 < p.x^2+p.y^2)
  else decide (10000^2 < distanceFloor (p.enclosure s) ⟨s,singleton 0⟩)

theorem inside_sound {s : Span} {p : Probe} {u : ℝ} (hu : s.Mem u)
    (hh : inside s p = true) : sqNorm (p.point u) ≤ 25800^2 :=
  (norm_le_ceiling (p.mem hu)).trans (by exact_mod_cast (of_decide_eq_true hh : normCeiling (p.enclosure s) ≤ 25800^2))

theorem misses_sound {s : Span} {p : Probe} {u : ℝ} (hu : s.Mem u)
    (hh : missesPrimary s p = true) : 10000^2 < sqDist (p.point u) (u,0) := by
  unfold missesPrimary at hh
  split at hh
  next hm =>
    have hlt : (10000:ℝ)^2 < (p.x:ℝ)^2+(p.y:ℝ)^2 := by
      exact_mod_cast (of_decide_eq_true hh : 10000^2 < p.x^2+p.y^2)
    simpa only [Probe.point,hm,ite_true,sqDist,add_sub_cancel_right,sub_zero] using hlt
  next hm =>
    have hlt : (10000:ℝ)^2 < (distanceFloor (p.enclosure s) ⟨s,singleton 0⟩ : Int) := by
      exact_mod_cast (of_decide_eq_true hh : 10000^2 < distanceFloor (p.enclosure s) ⟨s,singleton 0⟩)
    exact hlt.trans_le (distanceFloor_le (p.mem hu) ⟨hu,by norm_num [singleton,Span.Mem]⟩)

open scoped BigOperators Classical

theorem mass_le_scores {n : ℕ} {C : Fin n → Point} (u : ℝ) (T : Finset (Fin n))
    (ps : List Probe) (resp : ∀ p ∈ ps, ∃ i ∈ T, sqDist (p.point u) (C i) ≤ 10000^2) :
    mass ps ≤ ∑ i ∈ T, score u (C i) ps := by
  classical
  induction ps with
  | nil => simp [mass,score]
  | cons p ps ih =>
    have tail := ih (fun q hq => resp q (List.mem_cons_of_mem _ hq))
    obtain ⟨i,hi,hp⟩ := resp p List.mem_cons_self
    let cost (j : Fin n) := if sqDist (p.point u) (C j) ≤ 10000^2 then p.weight else 0
    have hle := Finset.single_le_sum (f:=cost) (fun j _ => Nat.zero_le (cost j)) hi
    have hcost : cost i = p.weight := ite_eq_left hp
    rw [hcost] at hle
    simpa only [mass,List.map_cons,List.sum_cons,score,Finset.sum_add_distrib,cost]
      using Nat.add_le_add hle tail

end DiskCovering.N30.Lower.Classification.TenDisk
