module

public import DiskCovering.N30.Lower.B18.Terminal.Rows

@[expose] public section

namespace DiskCovering.N30.Lower.B18.AreaPrices
open DiskCovering.N30.Lower.B18.Terminal hiding accepts checkedRows checkedKeyList decode

def decode (p : Exact.Certificate.CompactStream.Payload) : Option (List Row) :=
  Exact.Certificate.CompactStream.parse p (Exact.Certificate.CompactStream.readList readSparseCS)

def accepts (p : Exact.Certificate.CompactStream.Payload) (keys : List Nat) : Bool :=
  match decode p with
  | none => false
  | some rs => decide (rs.map Terminal.Row.key = keys) && rs.all checkRow

def checkedRows (p : Exact.Certificate.CompactStream.Payload) (keys : List Nat) (h : accepts p keys = true) :
    RowsChecked := by
  refine ⟨(decode p).getD [], ?_⟩
  cases hr : decode p with
  | none => simp [accepts,hr] at h
  | some rs =>
    rw [accepts,hr] at h
    exact (Bool.and_eq_true_iff.mp h).2

theorem checkedKeyList (p : Exact.Certificate.CompactStream.Payload) (keys : List Nat) (h : accepts p keys = true) :
    ((checkedRows p keys h).val.map Terminal.Row.key) = keys := by
  cases hr : decode p with
  | none => simp [accepts,hr] at h
  | some rs =>
    have h' := h
    rw [accepts,hr] at h'
    have hk : rs.map Terminal.Row.key = keys := of_decide_eq_true (Bool.and_eq_true_iff.mp h').1
    simpa [checkedRows,hr] using hk

end DiskCovering.N30.Lower.B18.AreaPrices
