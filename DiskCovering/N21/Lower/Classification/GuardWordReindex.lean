module

public import DiskCovering.N21.Lower.Classification.GuardWordGeometry
meta import DiskCovering.N21.Lower.Classification.GuardWordGeometry

@[expose] public section

/-!
A common dihedral relabeling of the inner cycle moves its edge owner
by o+i in the positive direction and o-i-1 in the reflected direction.
Every owner prefix is transported by that same frame; no individual
rod is assigned a separate rotation.
-/

namespace DiskCovering.N21.Lower.Classification.GuardWordReindex

open scoped BigOperators

def ringIndex {k : ℕ} [NeZero k] (o : Fin k) (r : Bool) (i : Fin k) : Fin k :=
  if r then o-i else o+i

def edgeIndex {k : ℕ} [NeZero k] (o : Fin k) (r : Bool) (i : Fin k) : Fin k :=
  if r then o-i-1 else o+i

def ownerIndex {B : ℕ} [NeZero B] (o : Fin B) (r : Bool) (i : Fin B) : Fin B :=
  if r then o-i else o+i

def word {k : ℕ} [NeZero k] (s : Fin k → ℕ) (o : Fin k) (r : Bool) : Fin k → ℕ :=
  fun i=>s (ringIndex o r i)

def ringEquiv {k : ℕ} [NeZero k] (o : Fin k) (r : Bool) : Fin k ≃ Fin k where
  toFun := ringIndex o r
  invFun := fun i=>if r then o-i else i-o
  left_inv := by intro i; cases r <;> simp [ringIndex]
  right_inv := by intro i; cases r <;> simp [ringIndex]

theorem ringIndex_bijective {k : ℕ} [NeZero k] (o : Fin k) (r : Bool) :
    Function.Bijective (ringIndex o r) := (ringEquiv o r).bijective

def Properties {k B : ℕ} [NeZero k] [NeZero B] (hB : 0<B)
    (s : Fin k → ℕ) (o : Fin k) (r : Bool) : Prop :=
  (∑ i,word s o r i)=B ∧
  DiskCovering.N21.Lower.Classification.GuardWordGeometry.positiveCount (word s o r)=DiskCovering.N21.Lower.Classification.GuardWordGeometry.positiveCount s ∧
  ∀ i : Fin k,
    DiskCovering.N21.Lower.Classification.GuardWordGeometry.mark B hB s (edgeIndex o r i)=
      ownerIndex (DiskCovering.N21.Lower.Classification.GuardWordGeometry.mark B hB s (edgeIndex o r 0)) r
        (DiskCovering.N21.Lower.Classification.GuardWordGeometry.mark B hB (word s o r) i)

instance {k B : ℕ} [NeZero k] [NeZero B] (hB : 0<B)
    (s : Fin k → ℕ) (o : Fin k) (r : Bool) :
    Decidable (Properties hB s o r) := by
  unfold Properties
  infer_instance

def check (k bound B : ℕ) [NeZero k] [NeZero B] (hB : 0<B) : Bool :=
  decide (∀ w : Fin k → Fin bound,(∑ i,(w i).val)=B →
    ∀ (o : Fin k) (r : Bool),Properties hB (fun i=>(w i).val) o r)

theorem check_sound {k bound B : ℕ} [NeZero k] [NeZero B] (hB : 0<B)
    (hc : check k bound B hB=true) (s : Fin k → ℕ)
    (hrange : ∀ i,s i<bound) (hsum : (∑ i,s i)=B)
    (o : Fin k) (r : Bool) : Properties hB s o r := by
  let w : Fin k → Fin bound := fun i=>⟨s i,hrange i⟩
  exact (of_decide_eq_true hc) w hsum o r

/-- Composition of the physical owner frames. Reflection parity is the
same for every original boundary owner and hence every endpoint rod. -/
theorem owner_comp {B : ℕ} [NeZero B]
    (a b : Fin B) (r s : Bool) (i : Fin B) :
    ownerIndex a r (ownerIndex b s i)=
      ownerIndex (ownerIndex a r b) (Bool.xor r s) i := by
  cases r <;> cases s <;> simp [ownerIndex,Bool.xor] <;> abel

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem b12_check : check 8 3 12 (by decide)=true := by native_decide

theorem b12 (s : Fin 8 → ℕ) (hrange : ∀ i,s i<3)
    (hsum : (∑ i,s i)=12) (o : Fin 8) (r : Bool) :
    Properties (by decide : 0<12) s o r :=
  check_sound (by decide) b12_check s hrange hsum o r

theorem b13_seven_check : check 7 4 13 (by decide)=true := by native_decide

theorem b13_seven (s : Fin 7 → ℕ) (hrange : ∀ i,s i<4)
    (hsum : (∑ i,s i)=13) (o : Fin 7) (r : Bool) :
    Properties (by decide : 0<13) s o r :=
  check_sound (by decide) b13_seven_check s hrange hsum o r

theorem b13_eight_check : check 8 4 13 (by decide)=true := by native_decide

theorem b13_eight (s : Fin 8 → ℕ) (hrange : ∀ i,s i<4)
    (hsum : (∑ i,s i)=13) (o : Fin 8) (r : Bool) :
    Properties (by decide : 0<13) s o r :=
  check_sound (by decide) b13_eight_check s hrange hsum o r

theorem b14_six_check : check 6 5 14 (by decide)=true := by native_decide

theorem b14_six (s : Fin 6 → ℕ) (hrange : ∀ i,s i<5)
    (hsum : (∑ i,s i)=14) (o : Fin 6) (r : Bool) :
    Properties (by decide : 0<14) s o r :=
  check_sound (by decide) b14_six_check s hrange hsum o r

theorem b14_seven_check : check 7 5 14 (by decide)=true := by native_decide

theorem b14_seven (s : Fin 7 → ℕ) (hrange : ∀ i,s i<5)
    (hsum : (∑ i,s i)=14) (o : Fin 7) (r : Bool) :
    Properties (by decide : 0<14) s o r :=
  check_sound (by decide) b14_seven_check s hrange hsum o r

end DiskCovering.N21.Lower.Classification.GuardWordReindex

