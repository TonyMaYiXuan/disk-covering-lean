module

public import DiskCovering.N29.Lower.B17.K10.WordCycles
public import DiskCovering.N29.Lower.B17.RadialChord

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.WordCycles.Radial
open Geometry.Basic (length vsub)
open DiskCovering.N29.Lower.B17.B17Unit22 B17Unit22.ChordWalk B17Unit22.Sector Exact.Root.IntegerDifferenceClosure

def middle (es : Rods) := (Finset.univ : Finset (Fin 17)).biUnion (fun a=>reach es a.val 2)
def moves (es : Rods) : List (Fin 17×Fin 17) :=
  let bank:=Array.ofFn (fun a : Fin 17=>reach es a.val 4)
  let inner:=middle es
  (List.finRange 17).flatMap fun a=>(List.finRange 17).filterMap fun b=>
    let k : Nat := (b.val+17-a.val)%17
    if k>0 ∧ (k:ℚ)*turnCap<1-B17Unit22.RadialChord.tariff ∧
        (((bank.getD a.val ∅ ∩ bank.getD b.val ∅)∩inner).Nonempty)
    then some (a,b) else none

def edge (ab : Fin 17×Fin 17) : Edge := ⟨ab.1.val,ab.2.val,344117000-(if ab.2.val<ab.1.val then 1000000000 else 0)⟩
def edges (es : Rods) := (moves es).map edge

noncomputable section
attribute [local irreducible] reach in
set_option maxHeartbeats 450000 in
theorem paid {p : Nat→Point} {u : Nat→ℝ} {r : ℝ} {es : Rods} (L : Lift p u)
    (hr : 0≤r) (hu : r≤(upperBound:ℝ)) (rods : ∀ e∈es,length (vsub (p e.1) (p e.2))≤r)
    (e : Edge) (yes : e∈edges es) : 1000000000*u e.target-1000000000*u e.source≤(e.weight:ℝ):=by
  obtain ⟨ab,admitted,rfl⟩:=List.mem_map.mp yes
  unfold moves at admitted
  obtain ⟨a,_,out⟩:=List.mem_flatMap.mp admitted
  obtain ⟨b,_,ticket⟩:=List.mem_filterMap.mp out
  dsimp only at ticket
  split at ticket
  · rename_i ok
    have same:=Option.some.inj ticket
    subst ab
    let k : Nat := (b.val+17-a.val)%17
    obtain ⟨_,branch,m,mem⟩:=ok
    obtain ⟨lr,inside⟩:=Finset.mem_inter.mp mem
    obtain ⟨lf,rt⟩:=Finset.mem_inter.mp lr
    have lookup (j : Fin 17) :
        (Array.ofFn (fun i : Fin 17=>reach es i.val 4)).getD j.val ∅=reach es j.val 4 := by
      rw [Array.getD_eq_getD_getElem?,Array.getElem?_ofFn,dite_eq_left j.isLt,Option.getD_some]
    have left : m∈reach es a.val 4 := by
      rwa [lookup a] at lf
    have right : m∈reach es b.val 4 := by
      rwa [lookup b] at rt
    obtain ⟨i,_,close⟩:=Finset.mem_biUnion.mp inside
    have hpay:=fun e h=>(rods e h).trans hu
    have hn : 0≤(upperBound:ℝ):=hr.trans hu
    have l:=reach_bound hn hpay a.val 4 m left
    have r:=reach_bound hn hpay b.val 4 m right
    have nearby:=reach_bound hn hpay i.val 2 m close
    have al:=a.isLt;have bl:=b.isLt
    have target : (a.val+k)%17=b.val:=by dsimp [k];omega
    have span := B17Unit22.RadialChord.arc_bound L a.val k m i.val branch i.isLt
      (by simpa [Nat.mod_eq_of_lt a.isLt] using l) (by simpa only [target,Nat.cast_ofNat] using r) (by simpa using nearby)
    by_cases wrap:b.val<a.val
    · have index : a.val+k=b.val+17:=by dsimp [k];omega
      rw [index,L.period] at span
      norm_num [edge,wrap,B17Unit22.RadialChord.tariff] at span ⊢;linarith only [span]
    · have index : a.val+k=b.val:=by dsimp [k];omega
      rw [index] at span
      norm_num [edge,wrap,B17Unit22.RadialChord.tariff] at span ⊢;linarith only [span]
  · contradiction
end
end DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource.WordCycles.Radial
