module

public import DiskCovering.N30.Lower.Candidate.Angles.Data
public import Mathlib.Data.Fintype.Pi
meta import DiskCovering.N30.Lower.Candidate.Angles.Data

@[expose] public section

namespace DiskCovering.N30.Lower.Candidate.Angles
open Geometry.Basic (length)

open scoped Matrix
open Energy.Simplex.SignedCircleCertificate

def networks : Array Data := Array.ofFn fun i : Fin 6 => (decode (code i)).getD default

def network (i : Fin 6) : Data := networks.getD i.val default

def tripleNat (f : Sites) : Face := (f.1.val,f.2.1.val,f.2.2.val)

theorem networks_bound : ∀ i : Fin 6, decode (code i) = some (network i) ∧
    (network i).faces.map tripleNat = referenceFaces.getD (i.val+1) #[] := by
  native_decide

theorem networks_checked : ∀ i : Fin 6, check (network i) = true := by native_decide

/-- Every positive-flip representative, on its original 104 physical rods and throughout
the necessary capped angle domain, forces a squared radius above the comparison radius. -/
theorem positive_flip_excluded (i : Fin 6) (g u : Fin 16 → ℝ)
    (hg : CappedTurns (circle (network i)) g u)
    (z : Fin 70 → Point)
    (ha : ∀ j : Fin 16, z (Fin.castAdd 54 j) =
      (Real.cos (2*Real.pi*u j),Real.sin (2*Real.pi*u j)))
    (hr : ∀ e : Fin 104, sqDist (z (edge (network i) e).1) (z (edge (network i) e).2) ≤
      ((218039432:ℝ)/10^9)^2) : False := by
  have h := response_lower _ (networks_checked i) g u hg z _ ha hr
  norm_num [lower] at h

def sortFace (a b c : Nat) : Face :=
  (min a (min b c), max (min a b) (min (max a b) c), max a (max b c))

def translateFace (perm : Array Nat) (f : Face) : Face :=
  sortFace (perm.getD f.1 30) (perm.getD f.2.1 30) (perm.getD f.2.2 30)

def switchOrdinals : Array (Fin 9) := positiveSwitches.map fun j =>
  if h : j < 9 then ⟨j,h⟩ else 0

def positiveMask (t : SwitchChain) : Nat :=
  ((List.range 4).map fun k =>
    if t (switchOrdinals.getD k 0) = 1 then 2^k else 0).sum

def selector (t : SwitchChain) : Nat × Nat := maskChoice.getD (positiveMask t) (7,4)

def selectedFaces (t : SwitchChain) : List Face :=
  let (r,g) := selector t
  let p := permutations.getD g #[]
  ((referenceFaces.getD r #[]).map (translateFace p)).toList

theorem physical_permutations : ∀ k : Fin 4, let p := permutations.getD k.val #[]
    (∀ i : Fin 30, p.getD i.val 30 < 30) ∧
    (∀ i j : Fin 30, p.getD i.val 30 = p.getD j.val 30 → i = j) ∧
    (∃ s : Fin 16, (∀ i : Fin 16, p.getD i.val 30 = (s.val + i.val)%16) ∨
      (∀ i : Fin 16, p.getD i.val 30 = (s.val + 16 - i.val)%16)) := by native_decide

theorem branch_range : ∀ t : SwitchChain, (selector t).1 < 7 ∧ (selector t).2 < 4 ∧
    (selectedFaces t).length = 24 := by native_decide

theorem all_switch_supports : ∀ (t : SwitchChain), ∀ f ∈ selectedFaces t,
    ∃ j : Fin 60, allowedFaces.getD j.val (30,30,30) = f ∧
      (originalChain + switchMatrix *ᵥ t) j = 1 := by native_decide

/-- Starting with any relative filling and any interpretation of its physical face witnesses,
the same interpretation holds on all 24 triples of one labelled angle response. -/
theorem extract_actual_faces (x : FaceChain) (hx : boundaryMatrix *ᵥ x = ownerCycle)
    (P : Face → Prop) (hp : ∀ j : Fin 60, x j = 1 → P (allowedFaces.getD j.val (30,30,30))) :
    ∃ t : SwitchChain, x = originalChain + switchMatrix *ᵥ t ∧
      ∀ f ∈ selectedFaces t, P f := by
  obtain ⟨t,ht,_⟩ := (relative_filling x).mp hx
  refine ⟨t, ht, ?_⟩
  intro f hf
  obtain ⟨j,rfl,hj⟩ := all_switch_supports t f hf
  exact hp j (by simpa only [ht] using hj)

end DiskCovering.N30.Lower.Candidate.Angles
