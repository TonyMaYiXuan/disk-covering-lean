module

public import DiskCovering.N27.Lower.B16.Elimination.AdditionalOrdinary.Eight.Catalog
public import DiskCovering.N27.Lower.B16.Elimination.AdditionalOrdinary.Moment.Part04
meta import DiskCovering.N27.Lower.B16.Elimination.AdditionalOrdinary.Moment.Part04
public import DiskCovering.N27.Lower.B16.K8.LayerData
meta import DiskCovering.N27.Lower.B16.K8.LayerData
meta import DiskCovering.N27.Lower.B16.Elimination.AdditionalOrdinary.Eight.Catalog

@[expose] public section

namespace DiskCovering.N27.Lower.B16.K8.Classification.B16EightBalancedPayments
open DiskCovering.N27.Root (upperRadiusQ)

open DiskCovering.N27.Lower.Residual DiskCovering.N27.Lower.B16.K8.Classification.B16EightLayerData
open Elimination.AdditionalOrdinary.Eight.Residual.B16Eight

private theorem used_ids : ∀ i : Fin 116,
    (sourceID i).val ∈ ([194,195,196,197,198,200,201,203,204,205,248] : List Nat) := by
  native_decide

def ordinary (i : Fin 16) : Residual.GeneralOrdinaryPhysical.Entry 16 :=
  Elimination.AdditionalOrdinary.Eight.Residual.B16Eight.entries ⟨192 + i.val, by omega⟩

def ordinaryData (i : Fin 16) : DiskCovering.N27.Lower.Residual.Data :=
  Elimination.AdditionalOrdinary.Eight.Residual.B16Eight.data ⟨192 + i.val, by omega⟩

private theorem bound (i : Fin 16) : ordinaryData i=(ordinary i).certificate.data :=
  Elimination.AdditionalOrdinary.Eight.Residual.B16Eight.data_binding ⟨192 + i.val, by omega⟩

private theorem paid (i : Fin 16) : (ordinary i).check (upperRadiusQ^2)=true :=
  Elimination.AdditionalOrdinary.Eight.Residual.B16Eight.actual_check ⟨192 + i.val, by omega⟩

def atRow (i : Fin 116) (h : (sourceID i).val<208) : Fin 16 :=
  ⟨(sourceID i).val-192,by omega⟩

def entry (i : Fin 116) : Residual.GeneralOrdinaryPhysical.Entry 16 :=
  if h : (sourceID i).val<208 then ordinary (atRow i h)
  else Elimination.AdditionalOrdinary.Moment.Residual.B16Moment.entries 3

def data (i : Fin 116) : DiskCovering.N27.Lower.Residual.Data :=
  if h : (sourceID i).val<208 then ordinaryData (atRow i h)
  else Elimination.AdditionalOrdinary.Moment.Residual.B16Moment.data 3

theorem binding (i : Fin 116) : data i=(entry i).certificate.data := by
  by_cases h : (sourceID i).val<208
  · have selected : entry i = ordinary (atRow i h) := by
      simp only [entry, dite_eq_left h]
    rw [selected]
    simpa only [data, dite_eq_left h] using bound (atRow i h)
  · have selected : entry i = Elimination.AdditionalOrdinary.Moment.Residual.B16Moment.entries 3 := by
      simp only [entry, dite_eq_right h]
    rw [selected]
    simpa only [data, dite_eq_right h] using Elimination.AdditionalOrdinary.Moment.Residual.B16Moment.data_binding 3

theorem actual_check (i : Fin 116) : (entry i).check (upperRadiusQ^2)=true := by
  by_cases h : (sourceID i).val<208
  · simpa only [entry,dite_eq_left h] using paid (atRow i h)
  · have id : (sourceID i).val=248 := by
      have hm := used_ids i
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
      omega
    simpa only [entry,dite_eq_right h] using Elimination.AdditionalOrdinary.Moment.Residual.B16Moment.actual_check 3

end DiskCovering.N27.Lower.B16.K8.Classification.B16EightBalancedPayments
