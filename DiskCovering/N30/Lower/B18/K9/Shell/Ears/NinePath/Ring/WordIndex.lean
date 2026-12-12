module

public import DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.Mesh

@[expose] public section

namespace DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.WordIndex
open scoped BigOperators

def rank (g : Fin 9→ℕ) : ℕ:=
  g 0+3*(g 1+3*(g 2+5*(g 3+5*(g 4+5*(g 5+5*(g 6+5*(g 7+5*g 8)))))))

def read (n : ℕ) (i : Fin 9):ℕ:=
  if i.val=0 then n%3 else if i.val=1 then n/3%3 else n/(9*5^(i.val-2))%5

theorem number {p : Fin 3} {g : Fin 9→ℕ} (h : valid g p) :
    rank g<703125 ∧ read (rank g)=g:=by
  have b0:=h.2.1 0;have b1:=h.2.1 1;have b2:=h.2.1 2
  have b3:=h.2.1 3;have b4:=h.2.1 4;have b5:=h.2.1 5
  have b6:=h.2.1 6;have b7:=h.2.1 7;have b8:=h.2.1 8
  norm_num at b0 b1 b2 b3 b4 b5 b6 b7 b8
  constructor
  · unfold rank;omega
  · funext i
    fin_cases i <;> norm_num [rank,read] <;> omega

def tests (query : (Fin 9→ℕ)→Fin 3→Bool) (page : ℕ):Bool:=
  (List.range 8192).all fun off=>
    let g:=read (8192*page+off)
    (List.finRange 3).all fun p=> !(decide (valid g p)) || query g p

theorem exhaust {query : (Fin 9→ℕ)→Fin 3→Bool} (pages : ∀i : Fin 86,tests query i.val=true)
    {g : Fin 9→ℕ} {p : Fin 3} (h : valid g p) : query g p=true:=by
  have ⟨lt,restore⟩:=number h
  let pg : Fin 86:=⟨rank g/8192,by omega⟩
  have all:=List.all_eq_true.mp (pages pg) (rank g%8192) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  have cost:=List.all_eq_true.mp all p (List.mem_finRange p)
  have r : 8192*pg.val+rank g%8192=rank g:=by dsimp only [pg];omega
  simpa only [r,restore,decide_eq_true h,Bool.not_true,Bool.false_or] using cost

end DiskCovering.N30.Lower.B18.K9.Shell.Ears.NinePath.Ring.WordIndex
