module

public import DiskCovering.N29.Lower.B18.MixedKeys
public import DiskCovering.N29.Lower.B18.EarLookup
public import DiskCovering.N29.Lower.B18.PortMultiplicity
meta import DiskCovering.N29.Lower.B18.MixedKeys
meta import DiskCovering.N29.Lower.B18.EarLookup
meta import DiskCovering.N29.Lower.B18.PortMultiplicity

@[expose] public section

namespace DiskCovering.N29.Lower.B18.Classification.Eighteen.Mixed
open Geometry.Basic (length)
open DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord K9.Classification.Eighteen.Chord DiskCovering.N29.Lower.B18.Classification.Eighteen.EarLookup
open scoped Classical
def bitMask (v : List ℕ) : ℕ := (v.map (fun i => 2^i)).sum
def rotatedDoubles (R : Finset (Fin 9)) (j : Fin 9) := (List.range 9).filter fun i => decide (slot j i∈R)
def axis (I : List ℕ) (k : ℕ) := k+(I.filter (fun h => decide (h<k))).length
def reverseDouble (d i : ℕ) := (d+18-2-i)%9
def key (B R : Finset (Fin 9)) (j : Fin 9) (k : ℕ) (reverse : Bool) : ℕ×ℕ×ℕ :=
  let I := base B j
  let A := rotatedDoubles R j
  if reverse then (k,bitMask (I.map (DiskCovering.N29.Lower.B18.Classification.Eighteen.EarLookup.mirror (live B).card k)),bitMask (A.map (reverseDouble (axis I k))))
  else (k,bitMask I,bitMask A)

def address (f : ℕ×ℕ×ℕ×ℕ) : ℕ×ℕ×ℕ := (f.1,f.2.1,f.2.2.1)
def lookup (B R : Finset (Fin 9)) (j : Fin 9) (k : ℕ) : Bool :=
  roles.any fun f => decide (address f=key B R j k false ∨ address f=key B R j k true)

theorem choices : ∀ B : Finset (Fin 9),B.card≤1 → ∀ j∈live B,∀ k : Fin 5,3≤k.val → 2*k.val≤(live B).card →
    ∀ R : Finset (Fin 9),0<R.card → R.card≤2 → (∀ i∈R,slot i 1∉R) →
      lookup B R j k.val=true := by native_decide

def Selected (B R : Finset (Fin 9)) (j : Fin 9) (k : ℕ) : Prop :=
  B.card≤1 → 3≤k → 2*k≤(live B).card → 0<R.card → ∃ f∈roles,∃ rev : Bool,address f=key B R j k rev

theorem select (B R : Finset (Fin 9)) (j : Fin 9) (k : ℕ) (hj : j∈live B)
    (lim : R.card≤2) (sep : ∀ i∈R,slot i 1∉R) : Selected B R j k := by
  intro few three short positive
  have cap : (live B).card≤9 := (Finset.card_le_card (Finset.subset_univ (live B))).trans_eq (by decide)
  have ok := choices B few j hj ⟨k,by omega⟩ three short R positive lim sep
  obtain ⟨f,member,valid⟩ := Array.any_eq_true'.mp ok
  rcases of_decide_eq_true valid with h|h
  · exact ⟨f,member,false,h⟩
  · exact ⟨f,member,true,h⟩

def duplicateCount (r : Nat) := (Finset.univ.filter (fun i : Fin 9 => r.testBit i.val)).card

theorem source_dimensions : roles.size=332 ∧
    (roles.filter (fun r => decide (duplicateCount r.2.2.1=1))).size=83 ∧
    (roles.filter (fun r => decide (duplicateCount r.2.2.1=2))).size=249 ∧
    ((roles.map (fun r => r.2.2.2)).toList.toFinset).card=120 := by native_decide

end DiskCovering.N29.Lower.B18.Classification.Eighteen.Mixed
