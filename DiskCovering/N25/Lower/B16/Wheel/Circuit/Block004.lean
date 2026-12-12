module

public import DiskCovering.Exact.Certificate.PackedData
public import DiskCovering.Exact.Certificate.IndexedListBlocks
public import DiskCovering.N25.Lower.B16.Wheel.CircuitData
meta import DiskCovering.Exact.Certificate.IndexedListBlocks
meta import DiskCovering.N25.Lower.B16.Wheel.CircuitData

@[expose] public section

namespace DiskCovering.N25.Lower.B16.Wheel.Circuit.Block004
open DiskCovering.Geometry.Basic (length)

abbrev Row := Entry
abbrev accept : Row → Bool := DiskCovering.N25.Lower.B16.Wheel.Circuit.Entry.check
abbrev blockSize : Nat := 128
def code : DiskCovering.N25.Lower.B16.Wheel.Circuit.Code := (⟨1153, "!ggmXBoEZBgUCCAMFAwQEBAQHAAAAAAoABwAKAAAAAAAACAAKAAAAAAAABwAAAAAAAAAACQAAAAAAAAAAAAAAAAAAAAAACgAAAAAAAAAACgAAAAAAAAAACgAAAAAAAAAAAAAAAAAAAAAACAAAAAAAAAAACgAAAAAAAAAACgAAAAAAAAAABwAKCgAACAAABwAAAAAABwAABgAACgAAAAoACQAAAAAAAAAJAAAAAAAACgAACAAAAAAACgAKCQAABwAAAAkACQAACAAAAAAKBwAAAAAAAAAACgAAAAAAAAAACgAAAAAKAAYACAAAAAAAAAoAAAAAAAAJAAAAAAAABgAAAAAACQAAAPt_Q-zQTaJqtJjiSVxcidcRqvHhyEV4icfgWVxVij3FnDxEZ--ZBXVaPP5uQnPk5C65CK5CVchOuQp4ctLz88KRx88KRx6YUjj0wpHH-YUkx6YUkx78KSY-OFJfD34LUfiIrmIrmIrmIrmIrnoq-QSq-QpTr8hOvIU19cCmvLR1sEutgl1sEutgl1sEutgma2CZrYJmtgmeGwWR_4WV3wWV3wWV3wWV3wWV3wWV-qVij6eCsUfTwLK_ZFlf7hWOP-8CyvbBZXtgtV2Rarsi1XZFquyLVdkWq7JWnXxxo69UW69UW69UW69UXMe2LYE3VFzHETriKeHEtx7tHndNg87psHndNg87psJzumwnO6bCc7psJzumwnO6bC8_02wvPwbYXn4NsLz_bbEVrgRWuBFa4Eq1wJVrgSrXAlWuBOtcCda4E66YE66YFNdMCmumBTXTAp4dMaXn-I0efqVxz_MaPP3VVfuaOOsJjjrCY46wmOOsJjjrCY46wmOOsJjjrCY46wmOPOExx5wmOPOLY5YA"⟩,
  ⟨4199, "!2CXSCdg7BAUDBgQFBQUGBwcHBwcGBgYGBgYGBwYHBggICAcJBgcJCgoJCQgHCAcHBwcHCggJAAoACgAJAAoJCgoJAAkKCQAKCgAAAAoKCQAAAAkJCgoKCQoJAAAKCgAAAAAKCgAAAAkKAAAACgkACQkAAAoAAAAKAAkKAAAACQAACQAKAAAGCQcICAkJCgAACQkKCAkJCQAICQgJCQAJAAgJCQoIAAcAAAoJCQoKAAoJCQoKCQkACgoACAAICgkJCgkKCgkHCAAJCAoKAAoACAoJCQoKCgkAAAAICQgKCQoKCQAACQoJAAAJCQAKCgAJCgoKCgkJCAAKCQAJCAkIAAoICgAJCfMkBlCCB3sQ6wN4gSqdR4ekzIZ2TxgbsFOCMgR2Ix1Qz2GJDxRZO61LIVTqQN6nw2SgBBV7YhGOFQERJ0J-2cC9k1Afm2TOASpzUhme4O_PY-ORu-u78qHlfuxIdk2SiT_KFXIkY1G6QaumJ2Ah3lIKGZfAd8O5CCkd00vLFk-wwveIBwr_RFSEdgMwkCVNqQjgIVIeqs8tFKAppAK0dNoTU37AO9TfMQ2TkPKQZNECTHC0TwIlXth4Wl0i_33KWu2rIVe2INJtdrSKN_1iU_3kN95MDUJAjrQjNQm0BfnPqt4xu1SZXVGcH-eLlqiQJVaxRH_oVjp7p3VJkKrWI26VfYlEnBQcQzpmCifsHYykpexqI1A61z6Ea-IwqGAWn7TJKTaZmRp5zHwIjXbY8LaXeSwnqpLNn9VJuRknfMQRjEDPWYkPMR4maCcmZoHBCf2YGYihnC71c_2SuU5Jy7kYYZta_Q0uejusY8uBRzSAOm0NW_98spqeStVSEZc7kr7aKqjVEE9KdTiG4YlxECU1UiHKQqQ9leW1E5pbat-iOfbU_tCaX780nLy2p3FbeNwgR03B6K8FwYQ86kUdXyiU7t22_Vf_5SeYyd-Z3cYVfry5et0Ce1Kb8ntoz0Ed3noX2XhwQ7mIJ6diyi5q-y8MET-4gnpn8Mq-kM8SVSNRtJ-RRuDz381xfUnFUf6k7AFUgnGUviIUDqRN-BpwyZIEejZlY8Dv1OnhIU7oG-ZPglwkApqxEMZfDbLcp-uZsdUVahqn9m39kAlxL_Js7kcrX7N3NeEt5PRYN4fPebP4kV28N8mU4FBmbWgGE3tnp_GRM67YlvJtOFB4vGRx0V15L-n2yG-hcSsyEqycyGl0kO_m0JcCeKycIxdJ8Y11defK0Xp-R00hok4E2hv5i8RRWHcRU-rQxYDB2E_q-v7WNL9yiZvMYwTi9uhp45D3qCcX_Uwnl30pfCuthpncpehcokCOxRHDDOOxIe9Tvn9FwgvDSVSvhpd7TDtVP0LVfnlh3roU1RIpmHQKbM-Gg0f4osnNoheLQT81Ae8heTRE2NcKox_bC8iAoE5EClSH0bjkIuu4ZVK_cNvv0X6srkILO9rkICpsznJGUh_lofvo_G3iHJcRESqlaKrkyimzN3cK6aGZE8UFZ1tLWe7LJlPQcVUcG9mZDAwRbRX1n-G70Ljy-Mjjorr6Og0_HG6RhJdtpdxGA5Gv8FTsq5Kz6nUN3PZn55p5sMFStEe5RZNmISmjkYkXwNHrd2g"⟩)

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

end DiskCovering.N25.Lower.B16.Wheel.Circuit.Block004
