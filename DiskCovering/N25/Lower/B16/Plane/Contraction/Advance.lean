module

public import DiskCovering.N25.Lower.B16.Plane.Contraction.Model
public import DiskCovering.N25.Lower.B16.Plane.Contraction.Replay

@[expose] public section

/-! Named cuts of one checked contraction, evaluated at the original chart. -/

namespace DiskCovering.N25.Lower.B16.Plane.Contraction.Advance
open DiskCovering.Geometry.Basic (length)

open DiskCovering.N25.Lower.Classification Classification.B16CandidateSource DiskCovering.N25.Lower.B16.Plane.Entrance DiskCovering.N25.Lower.Exact.LinearCertificate
open scoped BigOperators

/-- The sparse-array order, including the empty row and the one-entry row. -/
noncomputable def ordered : (n : Nat) → (Fin n → ℝ) → ℝ
  | 0, _ => 0
  | 1, f => f 0
  | n+2, f => f 0 + ordered (n+1) (fun i => f i.succ)

private theorem sum_ordered : ∀ (n : Nat) (f : Fin n → ℝ), (∑ i, f i)=ordered n f
  | 0, f => Fin.sum_univ_zero f
  | 1, f => by simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero,ordered]
  | n+2, f => by
    rw [Fin.sum_univ_succ]
    exact congrArg (fun w => f 0+w) (sum_ordered (n+1) (fun i => f i.succ))

theorem paid_iff (x : Nat → ℝ) (r : Row) :
    DiskCovering.N25.Lower.B16.Plane.Contraction.Replay.paid x r ↔ ordered r.form.size (fun j => (r.form[j].2:ℝ)*x r.form[j].1) ≤ (r.upper:ℝ) := by
  dsimp only [DiskCovering.N25.Lower.B16.Plane.Contraction.Replay.paid,DiskCovering.N25.Lower.B16.Plane.Contraction.Replay.value]
  rw [sum_ordered]

theorem cut {k d t : Nat} {last : Bool} (s : DiskCovering.N25.Lower.B16.Plane.Program.Checked k d t last)
    (v : DiskCovering.N25.Lower.B16.Plane.Contraction.Replay.View) (verified : v.check s.stage=true) (x : Nat→ℝ)
    (box : v.inside x) (paid : DiskCovering.N25.Lower.B16.Plane.Contraction.Replay.pays x v.rows) (i : Fin v.cuts.length) :
    DiskCovering.N25.Lower.B16.Plane.Contraction.Replay.paid x (v.cuts.get i) :=
  DiskCovering.N25.Lower.B16.Plane.Contraction.Replay.result s v verified x box paid _ (List.get_mem v.cuts i)

end DiskCovering.N25.Lower.B16.Plane.Contraction.Advance
