module

public import DiskCovering.N27.Lower.B16.Residual.AdditionalOrdinary.Eight.Block006
meta import DiskCovering.N27.Lower.B16.Residual.AdditionalOrdinary.Eight.Block006
public import DiskCovering.N27.Lower.B16.Residual.AdditionalOrdinary.Moment.Catalog
meta import DiskCovering.N27.Lower.B16.Residual.AdditionalOrdinary.Moment.Catalog
public import DiskCovering.N27.Lower.B16.Classification.B16EightLayerData
meta import DiskCovering.N27.Lower.B16.Classification.B16EightLayerData

@[expose] public section

namespace DiskCovering.N27.Classification.B16EightBalancedPayments

open Residual B16EightLayerData
open Residual.AdditionalOrdinary.B16Eight

private theorem used_ids : ∀ i : Fin 116,
    (sourceID i).val ∈ ([194,195,196,197,198,200,201,203,204,205,248] : List Nat) := by
  native_decide

def light : List Residual.Data :=
  (CompactGeneralOrdinarySourceRows.decodeDataOnly 16 Sources.lookup Block006.code).getD []

private theorem same_source :
    Block006.rows.map (fun e => e.certificate.data) = light :=
  CompactGeneralOrdinarySourceRows.map_data_of_isSome 16 Sources.lookup Block006.code Block006.format_checked

theorem fit : light.length=16 ∧ light=Sources.rows.drop 192 := by native_decide
theorem row_count : Block006.rows.length=16 := by
  simpa only [←same_source,List.length_map] using fit.1

def atRow (i : Fin 116) (h : (sourceID i).val<208) : Fin 16 :=
  ⟨(sourceID i).val-192,by omega⟩

def ordinary (i : Fin 16) : GeneralOrdinaryPhysical.Entry 16 :=
  Block006.rows[i.val]'(by rw [row_count]; exact i.isLt)

def ordinaryData (i : Fin 16) : Residual.Data :=
  light[i.val]'(by rw [fit.1]; exact i.isLt)

private theorem bound (i : Fin 16) : ordinaryData i=(ordinary i).certificate.data := by
  unfold ordinaryData ordinary
  simp only [←same_source,List.getElem_map]

private theorem paid (i : Fin 16) : (ordinary i).check (upperRadiusQ^2)=true := by
  have index_lt : i.val < Block006.rows.length := by rw [row_count]; exact i.isLt
  exact List.all_eq_true.mp Block006.checked _ (List.getElem_mem index_lt)

def entry (i : Fin 116) : GeneralOrdinaryPhysical.Entry 16 :=
  if h : (sourceID i).val<208 then ordinary (atRow i h)
  else AdditionalOrdinary.B16Moment.entries 3

def data (i : Fin 116) : Residual.Data :=
  if h : (sourceID i).val<208 then ordinaryData (atRow i h)
  else AdditionalOrdinary.B16Moment.data 3

theorem binding (i : Fin 116) : data i=(entry i).certificate.data := by
  by_cases h : (sourceID i).val<208
  · have selected : entry i = ordinary (atRow i h) := by
      simp only [entry, dite_eq_left h]
    rw [selected]
    simpa only [data, dite_eq_left h] using bound (atRow i h)
  · have selected : entry i = AdditionalOrdinary.B16Moment.entries 3 := by
      simp only [entry, dite_eq_right h]
    rw [selected]
    simpa only [data, dite_eq_right h] using AdditionalOrdinary.B16Moment.data_binding 3

theorem actual_check (i : Fin 116) : (entry i).check (upperRadiusQ^2)=true := by
  by_cases h : (sourceID i).val<208
  · simpa only [entry,dite_eq_left h] using paid (atRow i h)
  · have id : (sourceID i).val=248 := by
      have hm := used_ids i
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
      omega
    simpa only [entry,dite_eq_right h] using AdditionalOrdinary.B16Moment.actual_check 3

end DiskCovering.N27.Classification.B16EightBalancedPayments
