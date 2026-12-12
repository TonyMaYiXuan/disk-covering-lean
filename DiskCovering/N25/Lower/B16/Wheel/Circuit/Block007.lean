module

public import DiskCovering.Exact.Certificate.PackedData
public import DiskCovering.Exact.Certificate.IndexedListBlocks
public import DiskCovering.N25.Lower.B16.Wheel.CircuitData
meta import DiskCovering.Exact.Certificate.IndexedListBlocks
meta import DiskCovering.N25.Lower.B16.Wheel.CircuitData

@[expose] public section

namespace DiskCovering.N25.Lower.B16.Wheel.Circuit.Block007
open DiskCovering.Geometry.Basic (length)

abbrev Row := Entry
abbrev accept : Row → Bool := DiskCovering.N25.Lower.B16.Wheel.Circuit.Entry.check
abbrev blockSize : Nat := 128
def code : DiskCovering.N25.Lower.B16.Wheel.Circuit.Code := (⟨1153, "!ggnFBegVBgQCCAMFBAUEAwUHCQAAAAkACAAJAAAAAAAABwAAAAAAAAAACAAAAAAAAAAACQAAAAAAAAAACAAAAAAAAAAACAAAAAAAAAAACAAAAAAAAAAACAAAAAAAAAAABwAAAAAAAAAABgAAAAAAAAAACAAAAAAAAAAABwAAAAAAAAAACQAJAAAIAAYAAAAAAAAAAAAAAAAAAAAAAAAABwAAAAAAAAAAAAAAAAAAAAcJBwAAAAAAAAcABgAAAAAAAAAJBwAAAAAACQAAAAAAAAAACAAAAAAAAAAACQAJBgAAAAAACAAAAAAAAAAAAAkAAAAAAAAAAAAACAAAAAAAAAAAAAAAAPt-T65GAKlswr96RhsVPvyl-Aq3eGWH5Ej8CU_MmX5lD4FJ8DBfMQ8xDzEPMQ8xDzEnmJPMSeYpeYpeYqeZI-UEj5QSPlBKfKCU-UEy-UFD1goesFJ6wYL9oEPtAh9oEPtAh9oEPWBD1gQ9YEPWBD1gQ9YEnrAk9YEnrAk9YEn0gUvpApfSBS-kCp9IJHoEj0CR6BI9AkegSPQJT0CU9AlPQJl6BQ-YUPmFD5hSfMMFup9EAYxdirczFX3ky95Nbu8xN_EpPxKl_cqt2_LD4GB8DCfoYl-Rir_gQ-Ih8RJ8RJ8RJ8RS-IpeYqeYqeYq3cDA_Qwn5GJv8wSPaCR7QSPaCU9oJT2glPaCU9oJl7QTL2gmn6k0_VTg3PJX_4UPqFD6mVW-L23vqZVb4vb9WfUyq3xe37s-plVv7eze0ZVb3vZ7vW3vcRb_Xbft3ZYt73tvft3ZYt_L2b5k4Uo"⟩,
  ⟨3725, "!uyGOCIwxBAUDBQQFBQUFBwYHBgcGBgYGBgYGBwYJBgkHCAcHBgcKCgkKCAAICQYHBgkHAAgAAAAACgAJAAkACQAACQkKAAAAAAAAAAoACQoAAAAJAAAAAAkAAAoAAAAKCgAKAAAAAAAAAAAKAAgKCgoAAAoKAAoKCgAKCgAAAAoKCgAAAAAGAAcKCQkJCQAACgAJCgkKAAkICQkICQAKCQkJCgoJCQgKCgAKCgAKCgoKCgAKCQkJAAgACQoIAAkKCQAICgAKCAoACgAJCgAACQoJCgAJAAoIAAAIAAgKCQAJAAoKCgAJCgAAAAAAAAoACAoKCAAJCQkICgkACQgICAoICQoKCfEqBk4QB4bocKIES8W_EMkLwHUeUjx52heLLJ4c5X_oROU-08mCUEDxZh2GZyLeWgydIEeG6HSkZkIOUZrOygs_bzkuHcFMryJ7QqS7MQJcFMw6yFZYG9OHy7M7ak1Hgwp2hcFNqOf2zzwVG1zxWnvZ4KjaZ4uY5x6CYcc4nZCBHRIM-voJ3d6Pvph8UZowv_T6txYOiXgIuWPkYTiuopr1Ew6HEHuKyEdJkf0qf6TFcJRdaPlN2UExAjpmHuhtSaj_NFnos2T1ogS4qbQ_1DclNR9VXgayPqQzjIKjC4yPG3M0pAjolHdQ3sC5uNnd2OYZYkeYZLs9tuGCXh4kQyQ5EQI8SIZT_XXqKvNC8PEkrchKweJJ74vFIz4kNlGaHFa9ZeJKOfX_tJGrpv3zxZRmhshALdvyjioXUbcHgzlTZnf-GANlZOcw43so3EzbQBLpv2h8qXVcxsUF-0OuhdR8FX5Nh_d8mq4i10xDHsZaIeDHx0Tv8wW1yECW5TIPUXUa38hCvmjJquEYpk2GQjzZ1rJ0lZLpPVtaJnOSzp2Cvq6divw2Q3n_tjDsqrxzDQf1Ek8zeHAHrnJsHpoXHdf4EhPV90Xdf5zId0_-kYemVyEHaGr4X8mFxM-CFcQ9NquiG88G5bZ20uWx-KXrauW7BftjvIXUfMV9juFrAqI9YQ_PZfuM8o9ALZyGNpkGUiPGiitkCO_bGYzqwlvcLOU4RLoplhzlP9CyTiuzXtUyjLQ2o3MB6oWz9lrplHPs4xSV8Yv1fxv8R_wgeIEdDw9BneB9xDY-at-6CgZ3DgiWvAfaQUDN9DJEeOKjPfnvT8_bkb--QUFffJe94N_BNR9r1tJO2-9JNh15rP8JKVmu-9KfmYDXKGWHF6oqNdbKQUzLK5hv01tGMqWaMZn52Dc3djUlYOiB-pNnm1guBXLScA9FnJWMcexd2v1rj6mx2fr-ld-NHtJJb_3CPipJ6vpyWNNu7vLNtoK_pkOk6VO00nSNWZWebREN4uo1cO5Dythx0T7bhVo9GyrUhKiPOc210A"⟩)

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

end DiskCovering.N25.Lower.B16.Wheel.Circuit.Block007
