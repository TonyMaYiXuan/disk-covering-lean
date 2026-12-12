module

public import DiskCovering.N24.Lower.Exact.SortedArraySearch
public import DiskCovering.N24.Lower.B15.Circle.SimplexSplit
public import DiskCovering.N24.Lower.B15.Circle.SixPriceData
public import Init.Data.Array.BinSearch
meta import DiskCovering.N24.Lower.B15.Circle.SimplexSplit
meta import DiskCovering.N24.Lower.B15.Circle.SixPriceData
meta import DiskCovering.N24.Lower.Exact.SortedArraySearch

@[expose] public section

namespace DiskCovering.N24.Lower.B15.Circle.SixEnvelope
open Exact.Root.BoundedCompositions
open scoped BigOperators
abbrev Trial := Fin 37
def depths := DiskCovering.N24.Lower.B15.Circle.SixPriceData.rawDepths.decode.getD #[]
def table := DiskCovering.N24.Lower.B15.Circle.SixPriceData.rawBounds.decode.getD #[]
attribute [irreducible] depths table
def depth (m : Trial) := (depths.getD m.val 0).toNat
def lower (m : Trial) (d : ℕ) (w : Fin 6 → ℕ) : ℤ :=
  let key := (m.val*32+d)*32^6+∑ p : Fin 6,w p*32^p.val
  match DiskCovering.N24.Lower.Exact.SortedArraySearch.search table (Int.ofNat (key*200000)) (fun a b=>decide (a.toNat/200000<b.toNat/200000)) with
  | some x => x%200000-100000
  | none => 1

private theorem checks : ∀ m : Trial, m.val<23 → depth m≤18 ∧
    (∀ k : Fin 18,k.val<depth m → checkAllWords (6+k.val) 6 (6+k.val) (DiskCovering.N24.Lower.B15.Circle.CountEnvelope.stepCheck (lower m) (5+k.val))=true) ∧
    checkAllWords (5+depth m) 6 (5+depth m) (fun w=>decide (1≤lower m (5+depth m) w))=true := by native_decide

def roots := DiskCovering.N24.Lower.B15.Circle.SixPriceData.rawRoots.decode.getD #[]
def nodes := DiskCovering.N24.Lower.B15.Circle.SixPriceData.rawNodes.decode.getD #[]
attribute [irreducible] roots nodes
def node (k : ℕ) : ℕ×Fin 6×Fin 6×ℕ×ℕ :=
  let d j:=(nodes.getD (5*k+j) 0).toNat
  (d 0,⟨d 1%6,by omega⟩,⟨d 2%6,by omega⟩,d 3,d 4)
private theorem split_checks : ∀ m : Trial,23≤m.val →
    DiskCovering.N24.Lower.B15.Circle.SimplexSplit.check node 17 ((roots.getD (m.val-23) 0).toNat)
      (DiskCovering.N24.Lower.B15.Circle.SimplexSplit.root (fun v=>lower m 5 (DiskCovering.N24.Lower.B15.Circle.CountEnvelope.counts v)))=true := by native_decide

theorem positive (m : Trial) (x : Fin 6 → ℝ) (hx : ∀ j,0≤x j) (hs : ∑ j,x j=1) :
    1≤Radial.DirectPrice.expect x (fun v : Fin 5 → Fin 6=>(lower m 5 (DiskCovering.N24.Lower.B15.Circle.CountEnvelope.counts v):ℝ)) := by
  by_cases old:m.val<23
  · obtain ⟨d,steps,last⟩:=checks m old
    exact DiskCovering.N24.Lower.B15.Circle.CountEnvelope.positive (lower m) (depth m)
      (fun k hk=>steps ⟨k,by omega⟩ hk) last x hx hs
  · have h:=DiskCovering.N24.Lower.B15.Circle.SimplexSplit.sound _ _ _ _ (split_checks m (by omega)) x hx
    rw [DiskCovering.N24.Lower.B15.Circle.SimplexSplit.root_ev _ x hs] at h
    linarith
end DiskCovering.N24.Lower.B15.Circle.SixEnvelope
