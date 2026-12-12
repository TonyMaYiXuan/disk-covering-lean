module

public import DiskCovering.N29.Lower.B18.EarBankData
public import DiskCovering.N29.Lower.B18.EarBankGeometry
meta import DiskCovering.N29.Lower.B18.EarBankData
meta import DiskCovering.N29.Lower.B18.EarBankGeometry

@[expose] public section

namespace DiskCovering.N29.Lower.B18.Classification.Eighteen.EarBank
open Geometry.Basic (length)
open DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord K9.Classification.Eighteen.Chord DiskCovering.N29.Lower.B18.Classification.Eighteen.Ports DiskCovering.N29.Lower.B18.Classification.Eighteen.PortRow
open scoped BigOperators

def maskOf (n : ℕ) : Finset (Fin 9) := Finset.univ.filter fun i => n.testBit i.val
def heads (t : Fin 95) := maskOf (layouts.get t).ears
def width (t : Fin 95) := (layouts.get t).fan
def faces (t : Fin 95) := DiskCovering.N29.Lower.B18.Classification.Eighteen.EarLookup.physicalLabels (heads t) 0 (width t).val
def weightIndex (t : Fin 95) (e : Fin 60) := (layouts.get t).permutation.get e
def position (t : Fin 95) (k : ℕ) (i : Fin 9) : Fin 9 :=
  if (layouts.get t).reversed then ⟨((layouts.get t).axis+18-k-i.val)%9,Nat.mod_lt _ (by decide)⟩ else i

def rawRow (t : Fin 95) (B : Finset (Fin 9)) : Blend.Bank.Row :=
  let s := inputs.get (layouts.get t).source
  let q : Fin 3 := ⟨min B.card 2,by omega⟩
  let charge := (s.localCaps.get q)
  ⟨Vector.ofFn (fun e => s.rods.get (weightIndex t e)),
   Vector.replicate 9 4511250,Vector.replicate 9 0,
   Vector.ofFn (fun i => s.turnPrice.get (position t 2 i)),s.prices.get q,
   Vector.ofFn (fun i => (charge.get (if multiplicity B i=2 then 1 else 0)).get (position t 1 i))⟩

def verified (t : Fin 95) (B : Finset (Fin 9)) : Bool :=
  DiskCovering.N29.Lower.B18.Classification.Eighteen.PortCost.verifiedFor (edgesFor (faces t)) (rawRow t B) B

private def layoutKeys : List (Finset (Fin 9) × Fin 5) :=
  (List.finRange 95).map fun t => (heads t, width t)

private def coverageCheck (B : Finset (Fin 9)) : Bool :=
  !(decide (∀ i∈B, slot i 1∉B) && decide (0 < B.card)) ||
    (List.finRange 9).all fun j =>
      !decide (j ∈ live B) ||
        (List.finRange 5).all fun k =>
          !(decide (2 ≤ k.val) && decide (2*k.val ≤ (live B).card) &&
            decide (1 < B.card ∨ k.val = 2)) ||
              decide ((relative B j, k) ∈ layoutKeys)

private theorem coverageCheck_true : ∀ B : Finset (Fin 9), coverageCheck B = true := by native_decide

theorem coverage : ∀ B : Finset (Fin 9),(∀ i∈B,slot i 1∉B) → 0<B.card →
    ∀ j∈live B,∀ k : Fin 5,2≤k.val → 2*k.val≤(live B).card →
      (1<B.card ∨ k.val=2) → ∃ t : Fin 95,heads t=relative B j ∧ width t=k := by
  intro B separated positive j liveAt k atLeast fits size
  have check := coverageCheck_true B
  simp only [coverageCheck, decide_eq_true separated, decide_eq_true positive, Bool.and_self,
    Bool.not_true, Bool.false_or] at check
  have selected := List.all_eq_true.mp check j (List.mem_finRange j)
  simp only [decide_eq_true liveAt, Bool.not_true, Bool.false_or] at selected
  have found := List.all_eq_true.mp selected k (List.mem_finRange k)
  simp only [decide_eq_true atLeast, decide_eq_true fits, decide_eq_true size, Bool.and_self,
    Bool.not_true, Bool.false_or] at found
  obtain ⟨t, _, key⟩ := List.mem_map.mp (of_decide_eq_true found)
  exact ⟨t, Prod.mk.inj key⟩

def probe : Fin 95 := 44
def probeMask : Finset (Fin 9) := {0,4}
theorem probe_source : heads probe={3,5,7} ∧ width probe=2 ∧
    (layouts.get probe).source=36 ∧ (layouts.get probe).reversed=true := by native_decide
theorem probe_ok : verified probe probeMask=true := by native_decide

open scoped Classical
noncomputable section
theorem probe_impossible {n : ℕ} (d : Fin n→Point) (o : Fin 9→Fin n)
    (matchMask : probeMask=duplicates o) (range : ∀ i,(DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q:ℝ)-1≤radial (d (o i)) ∧ radial (d (o i))≤(DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q:ℝ))
    (demand : Real.pi-((9+(duplicates o).card:ℕ):ℝ)*DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.arcCap≤∑ i,DiskCovering.N29.Lower.Classification.TenInnerRadial.beta DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q (radial (d (o i)))/
      (multiplicity (duplicates o) i:ℝ))
    (w : Fin 9→Point) (z : Node→Point) (wind : (∑ i,turn w i)=2*Real.pi) (hw : ∀ i,0<length (w i))
    (lim : ∀ i,|turn w i|≤(capAt o i:ℝ)) (tips : ∀ i,z (tip i)=anchor (w i))
    (rods : ∀ e : Fin 60,sqDist (z (edgesFor (faces probe) e).1) (z (edgesFor (faces probe) e).2)≤rodCap d o e)
    (stepCap : ∀ i,|turn w i|≤step (radial (d (o i)))+step (radial (d (o (finRotate 9 i))))) : False :=
  DiskCovering.N29.Lower.B18.Classification.Eighteen.PortCost.impossibleFor _ _ _ probe_ok d o matchMask range demand w z wind hw lim tips rods stepCap
end
end DiskCovering.N29.Lower.B18.Classification.Eighteen.EarBank
