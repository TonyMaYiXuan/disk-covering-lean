module

public import DiskCovering.N30.Lower.Classification.OwnerRim
public import DiskCovering.N30.Lower.B16.Individual.OriginalRim

@[expose] public section

namespace DiskCovering.N30.Lower.B16.Individual.Classification
open DiskCovering.N30.Lower.Classification (StrictModel owner_partition)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary
open DiskCovering.Geometry.CentralPatch.CentralPatchBarrier DiskCovering.N30.Lower.Classification.PhysicalRim
open scoped Classical BigOperators
noncomputable section

open B16.Individual in
theorem excluded_original_row {ρ : ℝ} (M : StrictModel ρ) (hn : M.count≤30) (hb : M.diagram.B=16)
    (P : Data M.diagram.center (originalBlock M.root)) (i : Fin 6513)
    (hk : (entry i).k=P.size) (mark : OriginalRim.Marking M.diagram hb P (entry i).code)
    (paid : RimFlux.Pays M.diagram (originalBlock M.root) (entry i).debit) : False := by
  have hN : M.diagram.m≤30 := M.same_count.trans_le hn
  have hsize := M.block_size
  have hsmall : 3≤(originalBlock M.root).card := (by decide : 3≤11).trans hsize
  have hbudget : M.diagram.m < M.diagram.B+(originalBlock M.root).card+4 := by omega
  have hdeep := DiskCovering.N30.Lower.Classification.PhysicalRim.deep_in_block M.diagram M.root hbudget
  have hfaces := DiskCovering.Geometry.CentralPatch.CentralPatchEuler.face_count M.diagram.normalizedCover M.root M.deep hdeep hsmall P
  have hsub : (originalBlock M.root).card≤(interiorSites M.diagram.center).card :=
    Finset.card_le_card (originalBlock_subset M.root)
  have htotal := owner_partition M.diagram
  have hblock : (originalBlock M.root).card≤14 := by omega
  have price_cap : (DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets M.diagram.center (originalBlock M.root)).card+P.size≤26 := by
    omega
  exact OriginalRim.excludes M.diagram hb P hN i hk mark price_cap paid

open B16.Individual in
/-- Select the positional Schur row by its physical shell, receiver code, and
original-face debit. The index and size equality are recovered from checked data. -/
theorem excluded_subscriber {ρ : ℝ} (M : StrictModel ρ) (hn : M.count≤30)
    (hb : M.diagram.B=16) (P : Data M.diagram.center (originalBlock M.root))
    {code debit : ℕ} (subscribed : (P.size, code, debit) ∈ originalHeaders)
    (mark : OriginalRim.Marking M.diagram hb P code)
    (paid : RimFlux.Pays M.diagram (originalBlock M.root) debit) : False := by
  obtain ⟨i, same⟩ := index_of_header subscribed
  have shellCount : (entry i).k = P.size := congrArg Prod.fst same
  have word : (entry i).code = code := congrArg (fun t : Header => t.2.1) same
  have bill : (entry i).debit = debit := congrArg (fun t : Header => t.2.2) same
  exact excluded_original_row M hn hb P i shellCount (word.symm ▸ mark) (bill.symm ▸ paid)

open B16.Individual in
theorem excluded_zero_debit {ρ : ℝ} (M : StrictModel ρ) (hn : M.count≤30) (hb : M.diagram.B=16)
    (P : Data M.diagram.center (originalBlock M.root)) (i : Fin 6513)
    (hk : (entry i).k=P.size) (mark : OriginalRim.Marking M.diagram hb P (entry i).code)
    (hz : (entry i).debit=0) : False := by
  apply excluded_original_row M hn hb P i hk mark
  rw [hz]
  exact RimFlux.pays_zero _ _

end
end DiskCovering.N30.Lower.B16.Individual.Classification
