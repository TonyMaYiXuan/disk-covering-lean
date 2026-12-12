module

public import DiskCovering.Exact.Certificate.PackedData
public import DiskCovering.Exact.Certificate.IndexedListBlocks
public import DiskCovering.N25.Lower.B16.Wheel.CircuitData
meta import DiskCovering.Exact.Certificate.IndexedListBlocks
meta import DiskCovering.N25.Lower.B16.Wheel.CircuitData

@[expose] public section

namespace DiskCovering.N25.Lower.B16.Wheel.Circuit.Block010
open DiskCovering.Geometry.Basic (length)

abbrev Row := Entry
abbrev accept : Row → Bool := DiskCovering.N25.Lower.B16.Wheel.Circuit.Entry.check
abbrev blockSize : Nat := 128
def code : DiskCovering.N25.Lower.B16.Wheel.Circuit.Code := (⟨1153, "!ggnKBc4YBQQDBgMEBAQEAwUJCQAAAAcABwAJAAAAAAAABwAAAAAAAAAACAAAAAAAAAAABwAAAAAAAAAJCAkAAAAAAAAABwAAAAAAAAAACQAAAAAAAAAACAAAAAAAAAAABwAAAAAAAAAJBwAAAAAAAAAABwAAAAAAAAAACAAAAAAAAAAACAkIAAgJAAAABgAAAAAAAAAJAAkAAAkAAAAJCQgACAkIAAAACAgJAAAACQAJCAAAAAAACQAABwAAAAAAAAAAAAkAAAAAAAAJBgAAAAAIAAAABwAJCQAJAAkACQAACQAJAAAAAAAACAAJAAAAAAAACAAAAAkAAAAAAAAAAAAAAAgAAPJyjNY0DAh1EAUlYrPYrQKE8FEAXSsX0wQIWixnUCFxAlcQMLUIC2CAtggLYIK2ChO0XC2i4W0XC2i4W2LgF-xhcLjFwuM3BnJjcGcmFwsWFysWFysWFysWFysWF4nFvHAAFXSF6nODCzg14s9rrSIK0iKWoUFqFFahULWLhcQuZ2ghawQtYIWsGF5waXCDddTCAuMwInqYQFyCCuQRC2iKX7a1P24Ol72tT9uEQBT9uEQBT9BiALv0F0uxrXfoMQCFuYELcwIW5gQtzAhbmBC3MDC5AaWt_uyU5M_K06FkwgLJhAWTCCsmtE_VzAqet3U_8WqetzAqetzAqedzAvPsd0_qwBC3s_xNqWd_7gCFvYELewIWTAhZNYv-sKzWg0tc_ApP04TzGdE9OE_TB9K3tPgxzWifSc1onzRmtFL3Q6f8G1L1wIpeD2h_lMVmtD_aDWaz-URdK1LOCVnBhcD9xfmmxXC_eX9C02L9xigC_8Nqfnedk_nB0tVof21an7y-LWM_7B_mwig"⟩,
  ⟨3854, "!3yKdCss-BAQEBgQFBQUFBwYGBgYGBgYGBgYGBwYHBwkHCAAJBwcKCggABwAHCgcIBwkIAAgACgoACgAJAAkJCgAJCgcKCQAJAAAAAAoACQkACgAAAAkKCQkAAAAAAAAJCgoJCgoAAAAAAAAKAAAKAAoAAAAKAAkACQkJCgAIAAAAAAoKCgoGCgYKBwoJCQoKCQoJAAAJCQAJCggJCAoJAAgJCQkKCQoJCQoKCQoJAAAICgoJAAoJCQoABwoJCAkJCgkJCgkJCQgJCQAAAAoACgAJCQoJAAoJCQoICAcJCQoIAAoACQAJCgoACQAJCQgKCQoKAAkACQoIAAkJCAoHAAAACgkJCdZKSQokBHgUilYJsCA6rZX7dECBNexRLqCuUymO0aQjICTgUZC5ZQZ5-MCA68ZZGdsBf6Sx53tgcG7EJEa2SQrgp_kpTmM0bkSPARiC-yBEdVsrCuMK7YmEKtoJxl80HGFXUEOlo6gSI3pHRLrZ2yVwZ_KKu-BAmrWfLx36IEB2KJbgnMcdPpXNiwDrXaE80W0bBhnoDaO6Wg-MQXF4ConCAAmrWhLUlCreC7CdWYyhJTkibZSmR7A7Rrg-I9HoQ4vtaEEvfUwRRq2grjLmEyjom_WjK2KZjlRxyVjsBI1jsJI6rvkY7GqqUOsxFqyuCrKNrnIB1G-QbpYCsNB90Ti5Kc5TC79w-i9sxg35ubRPDH9R8n_RBL27Yi6TCvnWmtGWQ10mEpBsEb5Zuk3ByFOtxgRHfyX1898KibkRfHRK499Bg6rUm-TsX2GjmmeYKYqj3RUDrWlDNexBg0r25ZJ2ijEE6RXXtuh7ur1bMIEB2IS-0VymzMdslppkBHegXYYbpAAJsX9IsoWaQEht0_rGY2aRKdZTyWJT9ZGxVF-c6muMCBLdiMsIUymuh-7CsVKbEZW52CFz2MF7LnEuRWCchYbmC9wGwZRK0mxIXEndsSul3h8BK35BXvt-SueIV77nij-nANGW4lMpt0Oc2S30ZSVvltRWjvkeESYOmxBUpv0wIk3-ABfKS5T9VHCd0-e13QGLiNJZogCsZ4-KK2ua86eyGY10SnOnKa53ZODJZBaMdCa8JbZzsnBbd9KnwB4QqyX0eF9G4SR14vkTB3nPFpvZTkGiVksB1P-HkoVy4QsI3bM6ZFDLnI_tIXHN4jTchAJR23pK1eEtauU0zHbn4z4JR-y11q8Za9VQrhT_MR2nE1nS9dVk-6KXooMqdPuodmOU-4No9RnvK18XDFzbCrbwrsSFmirKGh-McF8178QXXL7QdcdVvSSR1n4rMHYjBKPvWms-WsV3yLbFZqQbpjOWQw9VTSR1oYvLgxEowzI60_bn0S_9D25aVmOhXizHamI6FeLEdi67IG5i0HfPXKZzHhT8iQDaxZCLUqqScQjBsABN7Vbn8OBHVfpZAm3TICTVvQL_J-EltMp_oMx2fEz_po4MLXs0JZzXwJOY5Ubqj6mmi5l4r8pwXNF3B0nBJJJvatDqxOWQdVziB1zFiVbSrMOfUglWuY5TzfcppJN7VoWo3PQdWAAd6slY9KD-GAwtPyo8_5pGtrCjDLvPpMNqjYHn5he3g3nHYR-DcbMxynsxtHcLxr9GNESXVcWJcxynske61kjwhVaEK-otDFdGDs3kUq2ueOo10XQII3um_FjL94d8QA"⟩)

/-- Supply a `CompactData.Reader (List Row)` for the original row order.
`PackedData.parse` checks complete consumption. The same gate checks the
row count and runs the original predicate on each row. -/
abbrev decodeRows := DiskCovering.N25.Lower.B16.Wheel.Circuit.parse

def check (data : DiskCovering.N25.Lower.B16.Wheel.Circuit.Code) : Bool :=
  match decodeRows data with
  | none => false
  | some decoded => (decoded.length == blockSize) && decoded.all accept

theorem checked : check code = true := by
  native_decide

def rows : List Row := (decodeRows code).getD []

private theorem block_sound_of (data : DiskCovering.N25.Lower.B16.Wheel.Circuit.Code) (ok : check data = true) :
    decodeRows data = some ((decodeRows data).getD []) ∧
    ((decodeRows data).getD []).length = blockSize ∧ ((decodeRows data).getD []).all accept = true := by
  cases h : decodeRows data with
  | none => simp [check, h] at ok
  | some decoded =>
    simp only [check, h, Bool.and_eq_true, beq_iff_eq] at ok
    exact ⟨by simp only [Option.getD_some], by simpa only [h, Option.getD_some] using ok⟩

theorem block_sound : decodeRows code = some rows ∧
    rows.length = blockSize ∧ rows.all accept = true :=
  block_sound_of code checked

def checkedRows : {data : List Row // data.all accept = true} :=
  ⟨rows, block_sound.2.2⟩

theorem format_checked : (decodeRows code).isSome=true := by
  rw [block_sound.1]; rfl

theorem rows_eq : rows=(decodeRows code).getD [] := rfl

attribute [irreducible] code rows

end DiskCovering.N25.Lower.B16.Wheel.Circuit.Block010
