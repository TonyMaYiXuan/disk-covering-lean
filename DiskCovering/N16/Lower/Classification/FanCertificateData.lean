module

public import DiskCovering.Exact.Certificate.IndexedListBlocks
meta import DiskCovering.Exact.Certificate.IndexedListBlocks
public import DiskCovering.N16.Lower.Classification.FanCertificateData.Block000
meta import DiskCovering.N16.Lower.Classification.FanCertificateData.Block000
public import DiskCovering.N16.Lower.Classification.FanCertificateData.Block001
meta import DiskCovering.N16.Lower.Classification.FanCertificateData.Block001
public import DiskCovering.N16.Lower.Classification.FanCertificateData.Block002
meta import DiskCovering.N16.Lower.Classification.FanCertificateData.Block002
public import DiskCovering.N16.Lower.Classification.FanCertificateData.Block003
meta import DiskCovering.N16.Lower.Classification.FanCertificateData.Block003
public import DiskCovering.N16.Lower.Classification.FanCertificateData.Block004
meta import DiskCovering.N16.Lower.Classification.FanCertificateData.Block004
public import DiskCovering.N16.Lower.Classification.FanCertificateData.Block005
meta import DiskCovering.N16.Lower.Classification.FanCertificateData.Block005
public import DiskCovering.N16.Lower.Classification.FanCertificateData.Block006
meta import DiskCovering.N16.Lower.Classification.FanCertificateData.Block006
public import DiskCovering.N16.Lower.Classification.FanCertificateData.Block007
meta import DiskCovering.N16.Lower.Classification.FanCertificateData.Block007
public import DiskCovering.N16.Lower.Classification.FanCertificateData.Block008
meta import DiskCovering.N16.Lower.Classification.FanCertificateData.Block008
public import DiskCovering.N16.Lower.Classification.FanCertificateData.Block009
meta import DiskCovering.N16.Lower.Classification.FanCertificateData.Block009

@[expose] public section

/-! Direct witnesses adapted from the existing positive-fan certificates. -/

namespace DiskCovering.N16.Lower.Classification

def fanCertificateBlocks : List {rows : List FanRow // rows.all fanRowCheck = true} :=
  [⟨FanCertificateData.Block000.rows, FanCertificateData.Block000.checked⟩,
   ⟨FanCertificateData.Block001.rows, FanCertificateData.Block001.checked⟩,
   ⟨FanCertificateData.Block002.rows, FanCertificateData.Block002.checked⟩,
   ⟨FanCertificateData.Block003.rows, FanCertificateData.Block003.checked⟩,
   ⟨FanCertificateData.Block004.rows, FanCertificateData.Block004.checked⟩,
   ⟨FanCertificateData.Block005.rows, FanCertificateData.Block005.checked⟩,
   ⟨FanCertificateData.Block006.rows, FanCertificateData.Block006.checked⟩,
   ⟨FanCertificateData.Block007.rows, FanCertificateData.Block007.checked⟩,
   ⟨FanCertificateData.Block008.rows, FanCertificateData.Block008.checked⟩,
   ⟨FanCertificateData.Block009.rows, FanCertificateData.Block009.checked⟩]

def checkedFanRows :=
  Exact.Certificate.IndexedBlocks.flattenCheckedLists fanRowCheck fanCertificateBlocks

def fanCertificateRows : List FanRow := checkedFanRows.val

private theorem fanCertificateRows_blocks :
    fanCertificateRows = FanCertificateData.Block000.rows ++
      FanCertificateData.Block001.rows ++
      FanCertificateData.Block002.rows ++
      FanCertificateData.Block003.rows ++
      FanCertificateData.Block004.rows ++
      FanCertificateData.Block005.rows ++
      FanCertificateData.Block006.rows ++
      FanCertificateData.Block007.rows ++
      FanCertificateData.Block008.rows ++
      FanCertificateData.Block009.rows := by
  change ([FanCertificateData.Block000.rows, FanCertificateData.Block001.rows, FanCertificateData.Block002.rows, FanCertificateData.Block003.rows, FanCertificateData.Block004.rows, FanCertificateData.Block005.rows, FanCertificateData.Block006.rows, FanCertificateData.Block007.rows, FanCertificateData.Block008.rows, FanCertificateData.Block009.rows] : List (List FanRow)).flatten = _
  simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc]

def fanCertificateKeys : List FanKey :=
  FanCertificateData.Block000.keys ++
  FanCertificateData.Block001.keys ++
  FanCertificateData.Block002.keys ++
  FanCertificateData.Block003.keys ++
  FanCertificateData.Block004.keys ++
  FanCertificateData.Block005.keys ++
  FanCertificateData.Block006.keys ++
  FanCertificateData.Block007.keys ++
  FanCertificateData.Block008.keys ++
  FanCertificateData.Block009.keys

theorem fanCertificateKeys_correct :
    fanCertificateRows.map FanRow.key = fanCertificateKeys := by
  simp [fanCertificateRows_blocks, fanCertificateKeys, List.map_append,
    FanCertificateData.Block000.keys_correct, FanCertificateData.Block001.keys_correct, FanCertificateData.Block002.keys_correct,
    FanCertificateData.Block003.keys_correct, FanCertificateData.Block004.keys_correct, FanCertificateData.Block005.keys_correct,
    FanCertificateData.Block006.keys_correct, FanCertificateData.Block007.keys_correct, FanCertificateData.Block008.keys_correct,
    FanCertificateData.Block009.keys_correct]

theorem fanCertificateRows_checked : fanCertificateRows.all fanRowCheck = true :=
  checkedFanRows.property

theorem fanDomain_checked : decide (fanDomain.length = 182 ∧ fanDomain.Nodup) = true := by
  native_decide

theorem fanCertificateKeys_cover :
    fanDomain.all (fun key => fanCertificateKeys.count key == 1) = true := by
  native_decide

theorem fanCertificate_checked : fanCertificateCheck fanCertificateRows = true := by
  simp only [fanCertificateCheck, Bool.and_eq_true, decide_eq_true_eq]
  have hdom := of_decide_eq_true fanDomain_checked
  have hlen : fanCertificateRows.length = 182 := by
    simp [fanCertificateRows_blocks, FanCertificateData.Block000.rows_length, FanCertificateData.Block001.rows_length, FanCertificateData.Block002.rows_length,
      FanCertificateData.Block003.rows_length, FanCertificateData.Block004.rows_length, FanCertificateData.Block005.rows_length, FanCertificateData.Block006.rows_length,
      FanCertificateData.Block007.rows_length, FanCertificateData.Block008.rows_length, FanCertificateData.Block009.rows_length]
  refine ⟨⟨⟨hdom.1, hlen, hdom.2⟩, fanCertificateRows_checked⟩, ?_⟩
  rw [fanCertificateKeys_correct]
  exact fanCertificateKeys_cover

end DiskCovering.N16.Lower.Classification
