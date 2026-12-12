module

public import DiskCovering.N21.Lower.Classification.GuardWordData
meta import DiskCovering.N21.Lower.Classification.GuardWordData

@[expose] public section
/-! Complete original word lookup, checked over every bounded input. -/
namespace DiskCovering.N21.Lower.Classification.GuardWords
open scoped BigOperators
open DiskCovering.N21.Lower.Residual
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace Separator

def encode (s : Fin 8 → Fin 4) : ℕ :=
  ∑ i, (s i).val*4^(7-i.val)

def decode (c : Fin 65536) (i : Fin 8) : ℕ :=
  (c.val / 4^(7-i.val)) % 4

theorem encode_spec : ∀ s : Fin 8 → Fin 4,
    encode s<65536 ∧ ∀ i : Fin 8,
      (encode s / 4^(7-i.val)) % 4=(s i).val := by
  native_decide

def Valid (s : Fin 8 → ℕ) : Prop :=
  (∑ i, s i)=13 ∧ 6 ≤ (Finset.univ.filter (fun i => 0<s i)).card

instance (s : Fin 8 → ℕ) : Decidable (Valid s) := by
  unfold Valid
  infer_instance

def lookup (index : Array ℕ) (c : Fin 65536) : Fin 6888 :=
  ⟨index.getD c.val 0 % 6888,by omega⟩

def check (index : Array ℕ) : Bool :=
  decide (index.size=65536 ∧
    ∀ c : Fin 65536, Valid (decode c) →
      index.getD c.val 0 < 6888 ∧
      ∀ i : Fin 8, Residual.B13SeparatorData.steps (lookup index c) i=decode c i)

/-- Accepted lookups preserve their original raw index. The modulus in
the total lookup cannot hide an out-of-range certificate entry. -/
theorem lookup_val_of_check (index : Array ℕ) (hc : check index=true)
    (c : Fin 65536) (hv : Valid (decode c)) :
    (lookup index c).val=index.getD c.val 0 := by
  exact Nat.mod_eq_of_lt (((of_decide_eq_true hc).2 c hv).1)

theorem check_sound (index : Array ℕ) (hc : check index=true)
    (s : Fin 8 → ℕ) (hrange : ∀ i,s i<4) (hs : Valid s) :
    ∃ j : Fin 6888, ∀ i, Residual.B13SeparatorData.steps j i=s i := by
  let bounded : Fin 8 → Fin 4 := fun i => ⟨s i,hrange i⟩
  let c : Fin 65536 := ⟨encode bounded,(encode_spec bounded).1⟩
  have he : decode c=s := by
    funext i
    exact (encode_spec bounded).2 i
  have hv : Valid (decode c) := by simpa only [he] using hs
  have h := ((of_decide_eq_true hc).2 c hv).2
  exact ⟨lookup index c,by simpa only [he] using h⟩

theorem actual_check : check DiskCovering.N21.Lower.Classification.GuardWords.Data.separatorIndex=true := by native_decide

theorem complete (s : Fin 8 → ℕ) (hrange : ∀ i,s i<4) (hs : Valid s) :
    ∃ j : Fin 6888, ∀ i, Residual.B13SeparatorData.steps j i=s i :=
  check_sound DiskCovering.N21.Lower.Classification.GuardWords.Data.separatorIndex actual_check s hrange hs

end Separator

namespace Ear

def encode (s : Fin 7 → Fin 4) : ℕ :=
  ∑ i, (s i).val*4^(6-i.val)

def decode (c : Fin 16384) (i : Fin 7) : ℕ :=
  (c.val / 4^(6-i.val)) % 4

theorem encode_spec : ∀ s : Fin 7 → Fin 4,
    encode s<16384 ∧ ∀ i : Fin 7,
      (encode s / 4^(6-i.val)) % 4=(s i).val := by
  native_decide

def Valid (s : Fin 7 → ℕ) : Prop :=
  (∑ i, s i)=13 ∧ 6 ≤ (Finset.univ.filter (fun i => 0<s i)).card ∧ 0<s 0

instance (s : Fin 7 → ℕ) : Decidable (Valid s) := by
  unfold Valid
  infer_instance

def lookup (index : Array ℕ) (c : Fin 16384) : Fin 1113 :=
  ⟨index.getD c.val 0 % 1113,by omega⟩

def check (index : Array ℕ) : Bool :=
  decide (index.size=16384 ∧
    ∀ c : Fin 16384, Valid (decode c) →
      index.getD c.val 0 < 1113 ∧
      ∀ i : Fin 7, Residual.B13EarData.steps (lookup index c) i=decode c i)

/-- Accepted lookups preserve their original raw index. The modulus in
the total lookup cannot hide an out-of-range certificate entry. -/
theorem lookup_val_of_check (index : Array ℕ) (hc : check index=true)
    (c : Fin 16384) (hv : Valid (decode c)) :
    (lookup index c).val=index.getD c.val 0 := by
  exact Nat.mod_eq_of_lt (((of_decide_eq_true hc).2 c hv).1)

theorem check_sound (index : Array ℕ) (hc : check index=true)
    (s : Fin 7 → ℕ) (hrange : ∀ i,s i<4) (hs : Valid s) :
    ∃ j : Fin 1113, ∀ i, Residual.B13EarData.steps j i=s i := by
  let bounded : Fin 7 → Fin 4 := fun i => ⟨s i,hrange i⟩
  let c : Fin 16384 := ⟨encode bounded,(encode_spec bounded).1⟩
  have he : decode c=s := by
    funext i
    exact (encode_spec bounded).2 i
  have hv : Valid (decode c) := by simpa only [he] using hs
  have h := ((of_decide_eq_true hc).2 c hv).2
  exact ⟨lookup index c,by simpa only [he] using h⟩

theorem actual_check : check DiskCovering.N21.Lower.Classification.GuardWords.Data.earIndex=true := by native_decide

theorem complete (s : Fin 7 → ℕ) (hrange : ∀ i,s i<4) (hs : Valid s) :
    ∃ j : Fin 1113, ∀ i, Residual.B13EarData.steps j i=s i :=
  check_sound DiskCovering.N21.Lower.Classification.GuardWords.Data.earIndex actual_check s hrange hs

end Ear

namespace B14Seven

def encode (s : Fin 7 → Fin 5) : ℕ :=
  ∑ i, (s i).val*5^(6-i.val)

def decode (c : Fin 78125) (i : Fin 7) : ℕ :=
  (c.val / 5^(6-i.val)) % 5

theorem encode_spec : ∀ s : Fin 7 → Fin 5,
    encode s<78125 ∧ ∀ i : Fin 7,
      (encode s / 5^(6-i.val)) % 5=(s i).val := by
  native_decide

def Valid (s : Fin 7 → ℕ) : Prop :=
  (∑ i, s i)=14 ∧ 6 ≤ (Finset.univ.filter (fun i => 0<s i)).card

instance (s : Fin 7 → ℕ) : Decidable (Valid s) := by
  unfold Valid
  infer_instance

def lookup (index : Array ℕ) (c : Fin 78125) : Fin 4950 :=
  ⟨index.getD c.val 0 % 4950,by omega⟩

def check (index : Array ℕ) : Bool :=
  decide (index.size=78125 ∧
    ∀ c : Fin 78125, Valid (decode c) →
      index.getD c.val 0 < 4950 ∧
      ∀ i : Fin 7, Residual.B14K7Data.steps (lookup index c) i=decode c i)

/-- Accepted lookups preserve their original raw index. The modulus in
the total lookup cannot hide an out-of-range certificate entry. -/
theorem lookup_val_of_check (index : Array ℕ) (hc : check index=true)
    (c : Fin 78125) (hv : Valid (decode c)) :
    (lookup index c).val=index.getD c.val 0 := by
  exact Nat.mod_eq_of_lt (((of_decide_eq_true hc).2 c hv).1)

theorem check_sound (index : Array ℕ) (hc : check index=true)
    (s : Fin 7 → ℕ) (hrange : ∀ i,s i<5) (hs : Valid s) :
    ∃ j : Fin 4950, ∀ i, Residual.B14K7Data.steps j i=s i := by
  let bounded : Fin 7 → Fin 5 := fun i => ⟨s i,hrange i⟩
  let c : Fin 78125 := ⟨encode bounded,(encode_spec bounded).1⟩
  have he : decode c=s := by
    funext i
    exact (encode_spec bounded).2 i
  have hv : Valid (decode c) := by simpa only [he] using hs
  have h := ((of_decide_eq_true hc).2 c hv).2
  exact ⟨lookup index c,by simpa only [he] using h⟩

theorem actual_check : check DiskCovering.N21.Lower.Classification.GuardWords.Data.b14sevenIndex=true := by native_decide

theorem complete (s : Fin 7 → ℕ) (hrange : ∀ i,s i<5) (hs : Valid s) :
    ∃ j : Fin 4950, ∀ i, Residual.B14K7Data.steps j i=s i :=
  check_sound DiskCovering.N21.Lower.Classification.GuardWords.Data.b14sevenIndex actual_check s hrange hs

end B14Seven

end DiskCovering.N21.Lower.Classification.GuardWords
