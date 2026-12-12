module

public import DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.Ledgers.Catalog
public import DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.Ledgers.Sound
meta import DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.Ledgers.Catalog
meta import DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.Ledgers.Sound

@[expose] public section

namespace DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.Ledgers

@[noinline] def addresses : Array ℕ:=(bank.val.map Witness.address).toArray

def seek (a : Array ℕ) (key : ℕ) : ℕ→ℕ→ℕ→ℕ
  | 0,lo,_=>lo
  | fuel+1,lo,hi=>
    if lo<hi then
      let mid:=(lo+hi)/2
      if a[mid]?.getD 0<key then seek a key fuel (mid+1) hi else seek a key fuel lo mid
    else lo

def hit (g : Fin 9→ℕ) (p : Fin 3):Bool:=
  let n:=DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.WordIndex.rank g+703125*p.val
  decide (addresses[seek addresses n 18 0 addresses.size]?=some n)

set_option maxRecDepth 100000 in
private theorem coverage : ∀i : Fin 86,DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.WordIndex.tests hit i.val=true:=by native_decide

theorem excluded {g : Fin 9→ℕ} {p : Fin 3} (legal : valid g p) (S : Metric g p) : False:=by
  let n:=DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.WordIndex.rank g+703125*p.val
  have found : addresses[seek addresses n 18 0 addresses.size]?=some n:=
    of_decide_eq_true (DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.WordIndex.exhaust coverage legal)
  have mem : n∈bank.val.map Witness.address:=List.mem_of_getElem? (by
    simpa only [addresses,List.getElem?_toArray] using found)
  obtain ⟨w,hw,eq⟩:=List.mem_map.mp mem
  obtain ⟨lt,restore⟩:=DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.WordIndex.number legal
  have key : w.address=DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.WordIndex.rank g+703125*p.val:=eq
  have first : w.g=g:=by
    rw [Witness.g,key,show (DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.WordIndex.rank g+703125*p.val)%703125=DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.WordIndex.rank g by omega,restore]
  have last : w.p=p:=by
    apply Fin.ext
    change (w.address/703125)%3=p.val
    rw [key];have lim:=p.isLt;omega
  have localCosts:=checked w hw
  change w.booking.priced w.g w.p=true at localCosts
  rw [first,last] at localCosts
  exact impossible S w.booking localCosts

end DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.Ledgers
