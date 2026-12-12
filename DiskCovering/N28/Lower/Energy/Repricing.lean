module

public import DiskCovering.N28.Lower.Energy.Network

@[expose] public section

namespace DiskCovering.N28.Lower.Energy.Area.Repricing
open Geometry.Basic (cross)
open DiskCovering.N28.Lower.Energy.Area.Network DiskCovering.N28.Lower.Energy.Area.Forms DiskCovering.N28.Lower.Energy.Area.IntegerGram

private def schurTerm : Term 86 → ℚ × DiskCovering.Energy.Schur.Exact.HermitianSchur.Atom 86
  | .edge i j w => (w, .rod i j)
  | .norm i w => (w, .norm i)
  | .turn i j w => (-2 * (w : ℚ), .cross i j)

private theorem schur_energy (ts : List (Term 86)) (z : Site → Point) :
    DiskCovering.Energy.Schur.Exact.HermitianSchur.eval z (ts.map schurTerm) = energy ts z := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    change (schurTerm t).1 * (schurTerm t).2.eval z +
      DiskCovering.Energy.Schur.Exact.HermitianSchur.eval z (ts.map schurTerm) = Forms.Term.energy z t + energy ts z
    rw [ih]
    cases t <;> simp [schurTerm, DiskCovering.Energy.Schur.Exact.HermitianSchur.Atom.eval, Forms.Term.energy]

/-- Use the already checked homogeneous form when an independent geometric
estimate gives a different, strictly negative sum of payments. -/
theorem nonnegative (r : Row) (h : DiskCovering.N28.Lower.Energy.Area.Network.check r=true) (z : Site → Point) :
    0 ≤ energy (r.charges.flatMap Network.Charge.terms) z := by
  obtain ⟨_,hm⟩ := Bool.and_eq_true_iff.mp h
  rcases r with ⟨k,qs,cert⟩
  cases cert with
  | schur =>
    change DiskCovering.N28.Lower.Energy.Area.SupportedSchur.check ((qs.flatMap Network.Charge.terms).map schurTerm) = true at hm
    simpa only [schur_energy] using DiskCovering.N28.Lower.Energy.Area.SupportedSchur.sound _ hm z
  | gram den cols =>
    change DiskCovering.N28.Lower.Energy.Area.IntegerGram.check den (chargeForm qs) cols=true at hm
    simpa only [chargeForm,terms_value,energy] using DiskCovering.N28.Lower.Energy.Area.IntegerGram.check_sound _ _ _ hm (coords z)

end DiskCovering.N28.Lower.Energy.Area.Repricing
