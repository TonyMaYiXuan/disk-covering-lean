module

public import DiskCovering.N29.Lower.B15.HermitianForms
public import DiskCovering.N29.Lower.B15.K11.CorePortData
meta import DiskCovering.N29.Lower.B15.HermitianForms
meta import DiskCovering.N29.Lower.B15.K11.CorePortData

@[expose] public section

namespace DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CorePort
open Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form
open scoped BigOperators
noncomputable section
abbrev S := Fin 11
abbrev Disk := Fin 1296
abbrev V := Fin 29
abbrev Rod := Fin 45
def co (i : Fin 14) : V := i.castAdd 15
def witnessId (i : Fin 15) : V := ⟨14+i.val,by omega⟩
def shellSite (i : S) : V := co (i.castAdd 3)
def original (k : Key) : Disk := Fin.ofNat _ (records.getD (47 * k.val) 0).toNat
def band (k : Key) : Band := Fin.ofNat _ (records.getD (47 * k.val + 1) 0).toNat

abbrev Group := Fin 56

def rowAt (g : Group) (i : Disk) : Option Key := do
  let w ← indexTable[g.val*1296+i.val]?
  if 0 ≤ w then (if h : w.toNat < rowCount then some ⟨w.toNat,h⟩ else none) else none

def groupBand (g : Group) : Int := groupBands.getD g.val (-1)

private def addressCheck (g : Group) (i : Disk) : Bool :=
  match rowAt g i with
  | none => true
  | some k => decide (original k = i ∧ (band k).val = (groupBand g).toNat)

private theorem addressCheck_all : ∀ (g : Group) (i : Disk), addressCheck g i = true := by
  native_decide

private theorem all_addresses (g : Group) (i : Disk) : match rowAt g i with
    | none => True | some k => original k = i ∧ (band k).val = (groupBand g).toNat := by
  have checked := addressCheck_all g i
  cases found : rowAt g i with
  | none => trivial
  | some k =>
    exact of_decide_eq_true (by simpa only [addressCheck, found] using checked)

theorem addressed {g : Group} {i : Disk} {k : Key} (found : rowAt g i=some k) :
    original k=i ∧ (band k).val=(groupBand g).toNat := by
  have h := all_addresses g i
  simpa only [found] using h

def tariff (k : Key) (e : Rod) := (records.getD (47*k.val+2+e.val) 0).toNat
def token (i : Disk) (h : Fin 15) := (faceCodes.getD (15*i.val+h.val) 0).toNat
def labelAt (k : Key) (e : Rod) : Fin 14 := Fin.ofNat _ (token (original k) ⟨e.val / 3, by omega⟩ / 14 ^ (e.val % 3))
def den (j : Band) := (bands.getD (23*j.val) 0).toNat
def rr (j : Band) (a b : S) := bands.getD (23*j.val+1+(b-a).val) 0
def ii (j : Band) (a b : S) := bands.getD (23*j.val+12+(b-a).val) 0
def mass (k : Key) := ∑ e,tariff k e
def bonds (k : Key) : Terms 29 := all fun e : Rod=>
  weight (tariff k e) (atom (.sq (co (labelAt k e)) (witnessId ⟨e.val/3,by omega⟩)))
def shellTerms (k : Key) : Terms 29 := all fun i : S=>all fun j : S=>
  weight (rr (band k) i j) (atom (.scalar (shellSite i) (shellSite j)))++
  weight (-(ii (band k) i j:ℚ)) (atom (.determinant (shellSite i) (shellSite j)))
def form (k : Key) : Terms 29 :=
  weight (den (band k)) (bonds k)++weight (-(mass k:ℚ)) (shellTerms k)++atom (.scalar (shellSite 0) (shellSite 0))
def valid (k : Key) := DiskCovering.N29.Lower.B15.Classification.OriginalHermitian.check (form k) && decide (0 < mass k)
theorem sums : ∀ k : Band,0<den k ∧
    (∀ i,∑ j,rr k i j=0) ∧ (∀ j,∑ i,rr k i j=0) ∧
    (∀ i,∑ j,ii k i j=0) ∧ (∀ j,∑ i,ii k i j=0) := by native_decide
end
end DiskCovering.N29.Lower.B15.K11.Classification.OwnerAnnulus.Fifteen.Eleven.CorePort
