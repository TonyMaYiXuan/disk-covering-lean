module

public import DiskCovering.Proof.RepresentativeTransport

@[expose] public section

namespace DiskCovering.N18.Lower.Classification.RepresentativeTransport

/-- Recover the original source row from membership. That row chooses both
the representative and its domain, including when the route is many-to-one. -/
theorem reaches_of_source_rows {Key Index : Type*} {Target : Index → Type*}
    (rows : List Key) (key : Key) (member : key ∈ rows)
    (route : Fin rows.length → Index) (domain : ∀ i, Target i → Prop)
    (realize : ∀ row, rows.get row = key →
      ∃ model : Target (route row), domain (route row) model) :
    ∃ (i : Index) (model : Target i), domain i model := by
  obtain ⟨i, hi, binding⟩ := List.getElem_of_mem member
  obtain ⟨model, holds⟩ := realize ⟨i, hi⟩ binding
  exact ⟨route ⟨i, hi⟩, model, holds⟩

end DiskCovering.N18.Lower.Classification.RepresentativeTransport
