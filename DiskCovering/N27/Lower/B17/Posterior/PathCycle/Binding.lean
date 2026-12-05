module

public import DiskCovering.N27.Lower.B17.Posterior.PathCycle.Format
public import DiskCovering.N27.Lower.B17.Posterior.PathCycle.Rules

@[expose] public section

namespace DiskCovering.N27.Posterior.PathCycle

open PhaseClosure PhaseClosure.CompactSourcesCodec

def entry {pool : Array Route} {text : String} {n : Nat}
    (b : IndexedBlocks.DecodedBlock (decodeRows pool)) (_hc : b.code=text)
    (count : b.rows.length=n) (sound : b.rows.all certified=true) (i : Fin n) : FiniteExitBank.Entry 16 :=
  let q := b.rows.get ⟨i.val,by rw [count]; exact i.isLt⟩
  ⟨needed q,packet_excludes q (List.all_eq_true.mp sound _ (List.get_mem _ _))⟩

end DiskCovering.N27.Posterior.PathCycle
