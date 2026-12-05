module

public import DiskCovering.N11.Lower.Classification.CensusTransport

@[expose] public section

namespace DiskCovering.N11.ProofTasks

open DiskCovering.N11.Classification

theorem rowTransportCheck11_of_get
    (rows : Array CensusState11)
    (hall : rowsTransportCheck11 rows = true)
    (i : ℕ) (row : CensusState11)
    (hrow : rows[i]? = some row) :
    rowTransportCheck11 row = true := by
  have hmemArr : row ∈ rows := Array.mem_of_getElem? hrow
  have hmemList : row ∈ rows.toList := Array.mem_toList_iff.mpr hmemArr
  exact (List.all_eq_true.mp hall) row hmemList

theorem row92TransportCheck11_of_get
    (i : ℕ) (row : CensusState11)
    (hrow : actualCensus11.rows92[i]? = some row) :
    rowTransportCheck11 row = true := by
  exact rowTransportCheck11_of_get actualCensus11.rows92
    rows92_transportCheck11 i row hrow

theorem row101TransportCheck11_of_get
    (i : ℕ) (row : CensusState11)
    (hrow : actualCensus11.rows101[i]? = some row) :
    rowTransportCheck11 row = true := by
  exact rowTransportCheck11_of_get actualCensus11.rows101
    rows101_transportCheck11 i row hrow

end DiskCovering.N11.ProofTasks
