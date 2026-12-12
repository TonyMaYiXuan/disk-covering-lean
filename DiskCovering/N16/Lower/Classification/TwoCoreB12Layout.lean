module

public import DiskCovering.N16.Lower.Classification.TwoCoreB12Runs

@[expose] public section

/-! Normalize the active indices against the original twelve-owner circle.
The finite identities cover the closing edge when the ear tip has label 11. -/

namespace DiskCovering.N16.Lower.Classification
open Geometry.Basic (length)

open DiskCovering.N16.Root

open Root DiskCovering.N16.Lower.Classification.Model
open Geometry.FiniteComplex.FiniteDirectedCycles

def b12RelativeTip (ear : Fin 12) (first : Fin 11) : Fin 12 :=
  ⟨((finRotate 12 ear).val + 12 - (activeAfterEar ear first).val) % 12,by omega⟩

def b12LayoutMask (ear : Option (Fin 12)) : Fin (b12ActiveCount ear) → ℕ :=
  match ear with
  | none => fun _ => 0
  | some e => fun first => 2^(b12RelativeTip e first).val

def b12LayoutOwners (ear : Option (Fin 12)) (first : Fin (b12ActiveCount ear)) : List ℕ :=
  (List.range 12).filter fun v => (b12LayoutMask ear first / 2^v) % 2 == 0

theorem b12LayoutOwners_length : ∀ (ear : Option (Fin 12))
    (first : Fin (b12ActiveCount ear)),
    (b12LayoutOwners ear first).length = b12ActiveCount ear := by
  intro ear
  cases ear with
  | none => decide +kernel
  | some e => revert e; decide +kernel

set_option maxHeartbeats 1000000 in
theorem b12LayoutOwners_at : ∀ (ear : Option (Fin 12))
    (first i : Fin (b12ActiveCount ear)),
    ((b12Active ear first).val + fanGet (b12LayoutOwners ear first) i.val) % 12 =
      (b12Active ear ((finRotate _)^[i.val] first)).val := by
  intro ear
  cases ear with
  | none => decide +kernel
  | some e => revert e; decide +kernel

theorem b12LayoutEarLabels_none (first : Fin (b12ActiveCount none)) :
    ((List.range 12).filter fun v => (b12LayoutMask none first / 2^v) % 2 == 1) = [] := by
  revert first
  decide +kernel

theorem b12LayoutEarLabels_some : ∀ (ear : Fin 12) (first : Fin 11),
    ((List.range 12).filter fun v => (b12LayoutMask (some ear) first / 2^v) % 2 == 1) =
      [(b12RelativeTip ear first).val] := by
  decide +kernel

theorem b12LayoutEar_rotate : ∀ (ear : Fin 12) (first : Fin 11),
    let b := (b12Active (some ear) first).val
    let t := (b12RelativeTip ear first).val
    (b+(t+12-1)%12)%12 = ear.val ∧
      (b+t)%12 = (finRotate 12 ear).val ∧
      (b+(t+1)%12)%12 = ((finRotate 12)^[2] ear).val := by
  decide +kernel

set_option maxHeartbeats 1000000 in
private theorem b12LayoutEar_mask : ∀ (ear : Fin 12) (first g : Fin 11),
    let a := activeAfterEar ear ((finRotate 11)^[g.val] first)
    (a = ear → b12LayoutMask (some ear) first = 2^(g.val+1)) ∧
    (a = (finRotate 12)^[2] ear →
      b12LayoutMask (some ear) first = 2^(if g.val = 0 then 11 else g.val)) := by
  decide +kernel

theorem twoCore_B12_key_mem (ρ : ℝ) (s : TwoCoreInput ρ) (hB : s.B = 12)
    (hn : 4 = s.I) (c : TwoCoreSupportedCycle ρ s 4 hn)
    (ear : Option (Fin 12)) (hear : b12EarSpec ρ s hB ear)
    (first : Fin (b12ActiveCount ear)) (rev : Bool)
    (ordered : Fin (b12ActiveCount ear) → Fin 4)
    (hbound : ∀ x ∈ fanRunLengths ordered, 2 ≤ x ∧ x ≤ 4)
    (hguard : ∀ j : Fin 4, c.guardIndex (b12CoreEdge rev j) = Fin.cast hB.symm
      (b12Active ear ((finRotate _)^[orderedWordPrefix ordered (j.val+1) %
        b12ActiveCount ear] first))) :
    (⟨12,b12LayoutMask ear first,fanRunLengths ordered⟩ : FanKey) ∈ fanDomain := by
  classical
  let fan := fanRunLengths ordered
  have hlen : fan.length = 4 := fanRunLengths_length ordered
  have hsum : fan.sum = b12ActiveCount ear := fanRunLengths_sum ordered
  cases ear with
  | none => exact fanDomain_b12_no_ear_complete fan hlen hbound hsum
  | some ear =>
    let e := Fin.cast hB.symm ear
    let cap := twoCoreEarCap ρ s e
    let guards := (Finset.univ : Finset (Fin 4)).filter (fun j => c.guardIndex j ∈ cap)
    have hcount : guards.card = 1 := c.four_ear_exactly_one_guard hB e hear
    have hpos : 0 < guards.card := by omega
    obtain ⟨k,hk⟩ := Finset.card_pos.mp hpos
    have hkc : c.guardIndex k ∈ cap := (Finset.mem_filter.mp hk).2
    have hperm : ∀ rev : Bool, ∀ k : Fin 4, ∃ j, b12CoreEdge rev j = k := by
      decide +kernel
    obtain ⟨j,hj⟩ := hperm rev k
    let p := orderedWordPrefix ordered (j.val+1)
    let g : Fin 11 := ⟨p%11,by omega⟩
    have hp : (fan.take (j.val+1)).sum = p :=
      fanRunLengths_take_sum ordered _ (by have := j.isLt; omega)
    have hguard' := hguard j
    rw [hj] at hguard'
    have he := c.guard_in_ear_endpoint e hear k hkc
    have hmask (after : Bool)
        (hm : b12LayoutMask (some ear) first = fanEarMask fan j.val after) :
        (⟨12,b12LayoutMask (some ear) first,fan⟩ : FanKey) ∈ fanDomain := by
      rw [hm]
      exact fanDomain_b12_ear_complete fan j.val after hlen hbound hsum j.isLt
    have hs := b12LayoutEar_mask ear first g
    rcases he with he | he
    · apply hmask true
      have hbase : activeAfterEar ear ((finRotate 11)^[g.val] first) = ear := by
        apply Fin.ext
        exact congrArg (fun x : Fin s.B => x.val) (hguard'.symm.trans he)
      simpa [fanEarMask,hp,g] using hs.1 hbase
    · apply hmask false
      have hcast : (finRotate s.B)^[2] e = Fin.cast hB.symm ((finRotate 12)^[2] ear) := by
        have h (B : ℕ) (hB : B = 12) :
            (finRotate B)^[2] (Fin.cast hB.symm ear) =
              Fin.cast hB.symm ((finRotate 12)^[2] ear) := by subst B; rfl
        exact h s.B hB
      have hbase : activeAfterEar ear ((finRotate 11)^[g.val] first) = (finRotate 12)^[2] ear := by
        apply Fin.ext
        exact congrArg (fun x : Fin s.B => x.val) (hguard'.symm.trans (he.trans hcast))
      simpa [fanEarMask,hp,g] using hs.2 hbase

end DiskCovering.N16.Lower.Classification
