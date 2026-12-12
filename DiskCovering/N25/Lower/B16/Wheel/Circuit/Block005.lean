module

public import DiskCovering.Exact.Certificate.PackedData
public import DiskCovering.Exact.Certificate.IndexedListBlocks
public import DiskCovering.N25.Lower.B16.Wheel.CircuitData
meta import DiskCovering.Exact.Certificate.IndexedListBlocks
meta import DiskCovering.N25.Lower.B16.Wheel.CircuitData

@[expose] public section

namespace DiskCovering.N25.Lower.B16.Wheel.Circuit.Block005
open DiskCovering.Geometry.Basic (length)

abbrev Row := Entry
abbrev accept : Row → Bool := DiskCovering.N25.Lower.B16.Wheel.Circuit.Entry.check
abbrev blockSize : Nat := 128
def code : DiskCovering.N25.Lower.B16.Wheel.Circuit.Code := (⟨1153, "!ggneBc0XBgUCBQMFBAQEAwUIAAAAAAoACgAKAAAAAAAACAAAAAAAAAAABwAAAAAAAAAAAAAAAAAAAAAACgAAAAAAAAAACAAAAAAAAAAABwAAAAAAAAAACgAAAAAAAAAACgAAAAAAAAAACAAAAAAAAAAACgAAAAAAAAAABwAAAAAAAAAAAAAKAAAABgAIBwAAAAAAAAcACgcAAAAJCgAAAAAAAAAHAAoAAAAKAAAAAAkAAAAAAAAJAAAACgAAAAoAAAoACAAAAAAHBwAAAAAAAAAAAAAKAAAJAAAJAAAAAAAAAAAAAAAAAAkAAAAAAAAJAAkACQAAAAAABgkAAAAACQAHCQAAAPy_c_DQgjIsOKDLYqf4kQ_HSvDdpmfzVIe4Se4UPeKnuIH5EJ-ZEPy0p8DI95ke8yPeZHvMp7zKe8ynvMxPraEEY9bQgrHraEGcetoQk_EUPxFXh46ZflpE_eyRE_eyRE7WSInayRU7WSKnayRU7WSKnayRmdrJGZ2skZnaySHxsIfGwh8bCHxsJPjYSfAUPgKH5ip-Yq8P1fW4ofW4ofW4ofW4ofW4ofW4ofW4ofuuKH7rih9Lip9Lip9Lip9Lip9Lip9Lip-y4q8PZcyPkGR8gyp-iIHyCB8ggfIIHyCB8hQKeeFAp54UCnnggftCB-0UETzwoInnggf_GPfhueeMf3if2fpGP9Tb4aJ-kY-13ufDRP0jH83nyf1xj_yf0fzxj42bf8W0p_0KMk6yUPWSh6yUPWSh6yUPWSh6yUPWSh6yUPWSh6yUPWSh94KT7wUn3gpPvBSfeCk-8FJ_KCofwuVT_yxkfaTI-0mR9pMj7SZH2kyPtNZIEA"⟩,
  ⟨4275, "!vSa4CtVABAUDBgQFBQUFBwcGBgcGBgYGBgYHBwYJBgoHCQcHBwcJCQkJCQoICQcHBwkICgkKCgAKAAAKAAAJCAAJAAkACgAJAAoAAAAAAAoAAAoAAAAACQkKAAAAAAAKAAAAAAAAAAAAAAoACQkACgoKAAkKCQAACgoKAAAAAAAJCQoKAAAGCAcJCAoJCgAKCQkICQoICQkJCQkKCQoICgkJCQAICQgJCQoACQoACQAJCQkJCQgKCQkJCQkJCggHCAkKCgoKCAoJAAAJAAoJCgkJCgkJCggJCgoJCggKCQAICQkKCgoIAAkJCQoJCgAACAoJCgAACAoICQAKCAoIAAoKCQAKANuiUGyiASq1iiOE05RIEp-xRGMhUp3aLJqJhAj0DAwoQQVo454vwyEgR1oRt0KsnKd1na5W_8orlU0-vkjBA9HIMcMjJNkHGN1n-ogp6-og4xhxZaCYvLQOWNXotIx8gDrQjaofqECVYt6gvgzHalOz4nVBSJ4aKVEStTZCIlVrEgwV3KGbJF0bHuA1QzhSLxUOyHskWTZIvvNOyHK1KZ7HNchrTe8iDARF8hz36JAjsURux41oFIm0Cnp2bRzxudL2xtkVyqV9SRwe41BeoZhiU7P1Ipp6xsPRxjDXzBN3KFE6SeQo3w7BephdjIA7eQZb3dVBXe-Aw7ImudEZmd7iKut8lhOECVoLZwOFCCJWjt4Rfgn17FDsJyniIJ9fQWyE9uLK-SesuCOD1s8_SIEdvSG9DMNqU8RGmvhBgIe5qycT-BqsTx127tYxRFjIou0iIlWLekPChykvuKfpH1UWTcpCY6WG3dqM3Ki56qg77S9ssp6dsslL36NDaYU1NpjHbEY5r14uhgIe5yw5GnAQcYxW-cwszW4CI1OTyAOxGOuiLCQJ9RPaB1B-mf2q6HRYm0ih0WRcFoOSJ_MTZB2EKlTuJmlqXjWScXGSULfWBfQveNl99xdmVbNXZxZCg_UXtUsqC-Drfgbmnkosm634TcVjtSn1UZu-bp2mqdy5rNVF8Kydb6jav9Qy_T7qNN8sx7rzIMp4pre8fLkxe-roI0S8x7S3KLjmNQbudB00QdlSnMdqVP4ujlj0OE1O4Kg5RX9jzKIxkTU_3C_WsUT4qLJzW7yIKv06qntDgxXSmt4rpcvQ5AgvIN4jRL7TuluUXFpMWQHumgo2-hML_3sgDFHr_SIP6eTymwdZPJbGOF_W1tEVc_9rCdXcsN0Oxfw6nlQFle1V1Gubvl19dr6q8qOZ-SCVFlozWJAnYO0MSCdvhBiQPV0_tMVdHmCLpAnW_ueYPChWHM307NVSCetHOq6L0m_3nQWoYNXBUb9t3z6hg7CdxFp_id8COO1Q2ZvbqinomWXQ56afD8QslO_peL2QT7fPfF6E7FwslPbfuPOoax7tSJvJ2bzmd4iJ6p5AlW1aePYi2UJd6ZsDz97MnsjIiVbVoxuoO-ZKTx6LLatINi3xYX60gwUKlP0_MylsCtBbP-PmK2yKtXpNN-zT6TVDauMD5ESfjQfkE-v5zdfMWTJ8TJw3ImcKl6mkI4PRi7tMK7czcLe7FOKxBgm7KYsndGyLzZ3_LG9EFpBSwWkKsnhtVblEHDplwHuSy8HGHlfMmK6znl4TRXs7Cag7zRQt8SqWFXwRNVtxZO_XhDUcVU9SnSAO2fHqxc1S8aaVahjTShX2Tz0IvwcJAlMtoRqVSmn_Kn6ioA"⟩)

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

end DiskCovering.N25.Lower.B16.Wheel.Circuit.Block005
