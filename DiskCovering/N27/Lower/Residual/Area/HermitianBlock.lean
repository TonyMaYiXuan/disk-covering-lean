module

public import DiskCovering.N27.Lower.Residual.Area.HermitianSound
public import DiskCovering.N27.Lower.Residual.Area.HermitianRows

@[expose] public section

namespace DiskCovering.N27.Lower.Residual.Area.HermitianRows

open DiskCovering.N27.Lower.Residual.Area.Hermitian

def geometry (p : Exact.Certificate.CompactData.Payload) : List (Nat × System 80) :=
  ((decode p).getD []).map fun r => (r.key,r.system)

def Valid (s : System 80) : Prop :=
  ∀ (z : Fin 80 → Point) (pay : Nat → ℝ), (∀ e ∈ s.lengths, e.cost z ≤ pay e.id) →
    -(s.atoms.map fun a => a.energy z).sum ≤ (s.lengths.map fun e => (e.weight : ℝ)*pay e.id).sum

theorem accepted_row (p : Exact.Certificate.CompactData.Payload) (keys : List Nat) (h : accepts p keys = true)
    (e : Nat × System 80) (hm : e ∈ geometry p) : Valid e.2 := by
  cases hr : decode p with
  | none => simp [geometry,hr] at hm
  | some rs =>
      rw [accepts,hr] at h
      have checked := (Bool.and_eq_true_iff.mp h).2
      simp only [geometry,hr, Option.getD_some] at hm
      obtain ⟨r,mem,rfl⟩ := List.mem_map.mp hm
      exact DiskCovering.N27.Lower.Residual.Area.Hermitian.budget r.system r.scaleSq r.cols (List.all_eq_true.mp checked r mem)

abbrev Block := {rows : List (Nat × System 80) // ∀ r ∈ rows, Valid r.2}

def checked (p : Exact.Certificate.CompactData.Payload) (keys : List Nat) (h : accepts p keys = true) : Block :=
  ⟨geometry p, accepted_row p keys h⟩

theorem accepted_keys (p : Exact.Certificate.CompactData.Payload) (keys : List Nat) (h : accepts p keys = true) :
    (checked p keys h).val.map Prod.fst = keys := by
  change (geometry p).map Prod.fst = keys
  cases hr : decode p with
  | none => simp [accepts,hr] at h
  | some rs =>
      rw [accepts, hr] at h
      have ok : rs.map Row.key = keys := of_decide_eq_true (Bool.and_eq_true_iff.mp h).1
      simpa [geometry, hr, List.map_map, Function.comp_def] using ok

def join (groups : List Block) : Block :=
  ⟨groups.flatMap Subtype.val, by
    intro r hr
    obtain ⟨g, _, hg⟩ := List.mem_flatMap.mp hr
    exact g.property r hg⟩

end DiskCovering.N27.Lower.Residual.Area.HermitianRows
