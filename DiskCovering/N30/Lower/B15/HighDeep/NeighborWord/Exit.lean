module

public import DiskCovering.N30.Lower.B15.HighDeep.NeighborWord.Catalog
meta import DiskCovering.N30.Lower.B15.HighDeep.NeighborWord.Catalog

@[expose] public section

namespace DiskCovering.N30.Lower.B15.HighDeep.NeighborWord

def covers (m : Mode) :=
  ((candidates m m.n).filter (finished m)).all fun l=>decide (∀ t : Fin 11,(m,l,tipIndex m t)∈labels)

set_option maxRecDepth 12000 in
private theorem classified : ∀ m,covers m=true := by
  intro m; cases m <;> native_decide

/-- Recover an original seventeen-face seed and a common numbering of all four
deep vertices from their actual neighbor masks on the shell. -/
theorem binding (m : Mode) (w : Word m) (tip : Fin 11) (V : Valid m w) :
    ∃ (s : Fin 16) (j : Fin 22) (c : ℕ),Function.Injective (DiskCovering.N30.Lower.B15.HighDeep.Seeds.perm c) ∧
      ∀ f∈DiskCovering.N30.Lower.B15.HighDeep.Seeds.boundFaces s j,∀ a∈f,∀ b∈f,a≠b → adjacent m w tip (DiskCovering.N30.Lower.B15.HighDeep.Seeds.perm c) a b=true := by
  have yes : (m,List.ofFn w,tipIndex m tip)∈labels:=
    (of_decide_eq_true (List.all_eq_true.mp (classified m) _ (complete m V))) tip
  obtain ⟨r,hr,eq⟩:=List.mem_map.mp yes
  obtain ⟨inj,done⟩:=checked (List.all_eq_true.mp table.property r hr)
  rcases r with ⟨m',l,t,s,j,c⟩
  change (m',l,t)=(m,List.ofFn w,tipIndex m tip) at eq
  simp only [Prod.mk.injEq] at eq
  obtain ⟨rfl,rfl,rfl⟩:=eq
  refine ⟨s,j,c,inj,?_⟩
  simpa only [read_original,tip_eq] using done

end DiskCovering.N30.Lower.B15.HighDeep.NeighborWord
