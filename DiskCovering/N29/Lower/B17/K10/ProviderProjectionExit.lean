module

public import DiskCovering.N29.Lower.B17.K10.ProviderProjectionBank

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SingleOrbits.ProviderProjection
open DiskCovering.N29.Lower.Classification (CappedMinimum PhysicalDiagram Rim)
open Geometry.Basic (sqNorm)
open Central.Classification.SeventeenCentral B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen K11.Classification.SeventeenEleven.Ear DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SparseSource DiskCovering.Energy.Schur.Exact.HermitianSchur DiskCovering.N29.Lower.B17.B17Unit22

noncomputable section
variable {n : Nat} {d : Fin n→Point} {r : ℝ} {m : Fin n→Rim}
variable {D : PhysicalDiagram d m r} {src : Central.Classification.SeventeenCentral.Catalog.Root} {T : Placed D src}

/-- The first boundary node has unit squared norm. Its positive reserve is added
to the true cycle-area demand at every matched physical window. -/
theorem paid_area (P : Drawn T) (t : Ticket) (mem : t∈bank)
    (shape : SparseSource.Dual.Shape (form t.window)) :
    let f:=form t.window
    (f.coefficient:ℝ)*cycleArea P.points 0 + (t.saving:ℝ)/2 ≤ energy P.points f.priced+
      (f.ownerCoefficient:ℝ)*cycleArea P.points 17+(f.diagonal.sum:ℝ) := by
  have ground:=reserve t (List.all_eq_true.mp certified t mem) (SparseSource.Box.Schur.coord P.points)
  have unit : sqNorm (P.points 0)=1 := P.winds.unit_length (0:Fin 17)
  rw [SparseSource.Box.Schur.at_node P.points (by decide : 0<85),unit,mul_one] at ground
  exact SparseSource.Box.Schur.lower_with_reserve (form t.window) shape P.points P.winds.unit_length _ ground

/-- Reuse the full twelve-center principal form from a same-disk provider invoice
whenever its paid window is selected on the original 151-rod route. -/
theorem excluded (P : Drawn T) (M : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ))
    (c : SparseSource.Box.Schur.Record) (ok : SparseSource.Box.Schur.checked c=true) (k : T.pattern=c.key)
    (e : ear src=c.earIndex) (cuts : SparseSource.Box.inside c.data.box T.word) : False := by
  classical
  by_cases matched : ∃t∈bank,t.window=c
  · obtain ⟨t,mem,rfl⟩:=matched
    obtain ⟨both,_⟩:=Bool.and_eq_true_iff.mp ok
    obtain ⟨shape,budget⟩:=Bool.and_eq_true_iff.mp both
    let f:=form t.window
    have paid:=paid_area P t mem (of_decide_eq_true shape).2
    have strict:(0:ℝ)<t.saving:=by exact_mod_cast saving_pos t (List.all_eq_true.mp certified t mem)
    have lower:(f.coefficient:ℝ)*cycleArea P.points 0≤energy P.points f.priced+
        (f.ownerCoefficient:ℝ)*cycleArea P.points 17+(f.diagonal.sum:ℝ) := by
      change (f.coefficient:ℝ)*cycleArea P.points 0+(t.saving:ℝ)/2≤_ at paid
      linarith only [paid,strict]
    have bill:=SparseSource.Box.bill P M.covering.1 t.window.data cuts
    rw [k,e] at bill
    exact SparseSource.Dual.exclude_from_lower P.as_general M cap f lower budget bill
  · exact SparseSource.Box.Schur.exclude P M cap c ok k e cuts

end
end DiskCovering.N29.Lower.B17.K10.Classification.SeventeenTen.FanLength.SingleOrbits.ProviderProjection
