module

public import DiskCovering.Exact.Certificate.PackedData
public import DiskCovering.Exact.Certificate.IndexedListBlocks
public import DiskCovering.N25.Lower.B16.Wheel.CircuitData
meta import DiskCovering.Exact.Certificate.IndexedListBlocks
meta import DiskCovering.N25.Lower.B16.Wheel.CircuitData

@[expose] public section

namespace DiskCovering.N25.Lower.B16.Wheel.Circuit.Block011
open DiskCovering.Geometry.Basic (length)

abbrev Row := Entry
abbrev accept : Row → Bool := DiskCovering.N25.Lower.B16.Wheel.Circuit.Entry.check
abbrev blockSize : Nat := 128
def code : DiskCovering.N25.Lower.B16.Wheel.Circuit.Code := (⟨1153, "!ggnRBdAXBQQCBgMGBAUFAwUHAAAACQgABwAIAAAAAAAACAAAAAAAAAAACAAAAAAAAAAACAAAAAAAAAAABwAAAAAAAAAABwAAAAAAAAAABwAAAAAAAAAACAAAAAAAAAAACQAAAAAAAAAACQAAAAAAAAAAAAAAAAAAAAAACQAAAAAAAAAACAAJBwAACQAACQAAAAAAAAkJCAAACQAAAAAJAAAAAAAAAAAABwAACAAAAAkACQAACQAAAAAACAkJAAAGAAgAAAAIAAkACQAACAAAAAAICAAACAkAAAAJCQAABwAAAAAAAAAJCAAJAAAAAAAABgAACQAAAAAABwAAAAAAAAAACQkAAOP1HFSwhF6tSWx0iK6STzPjVuKlkArt0l6a6xD1CT1EldZceouPmLleahjFLtitoZe1eQmXyk20aS811Fk9ZaXzUu-cQ9gh7BJ7BJ7BJ7BS9kqbquultGwsnrLWfIXHzl1X2QSPdBI90Ej3QSnuglPdClWeqkv_QTL9BNn5yw98Fh74LJ_ELJ9MUu-wEPOBDzgQ84EPOBDzgQ84EPOBDzgQ84EPOBDzgQ84lF5rqonwgSfCBJ8IEnvgSfjEpXK9FJe-BS98JSV9olI-mKS84SmX0E2eultHCCw_lCsTo5H1wWT64LS_SXH3QXH3QXVemCR5YEjywJHlgSPLAkeWBI8sCR5YEjywJHlgpLV96JHwglPvwJT78CU-EEp_nAlPOCZfukmX5QTL8oJl74Js_GKWx9dauv_xpbH71r2qv0xpbHwrXtT5KJ9hS-P6rj9VX4TRY_zF6cf3Ih_NCH1IQ-pUWP2Tb1PaqLHwwry1_GIh7UIe1CHtWP9tSQ"⟩,
  ⟨3935, "!oyP8COQ2BAUDBgQFBQUFBwYGBgcGBgYGBgcGBwcIBgoHCAgHBwgJCQgJCggHCgYHBwkHAAgAAAAAAAAKCgoJCAoJCQkKCgAAAAAAAAAKCQAAAAoJCgoKCQkJCQAACgAAAAoKAAAAAAAAAAoKAAkAAAAAAAoKAAkICgoKAAAAAAoAAAAAAAAGCQcKBwAICQkACQoJAAgKCgkICggKCQkICQkJCgkICQoACQAKAAAJCAAJAAkACgkACggACQAICQkJCgkKAAoJCQoAAAkKAAoJCQkACgAICQgKCQkHCAgACQgKCAkAAAgJCQAAAAAAAAAACAAJAAAKCgoIAAkKCAoIAAoACgAACPTmBkwiI75gYUYIHgUh2Aq0cx4yFQ1CpJqYEg8QepECOxSGqhlo5jxEWz8_1dz7ssQIKwLMY-wMgIEdaAfQv3jtni-j0EbY3aoIK82-IeRqCqQCrOAQyAqY81FrC5qPk9JQO-b5SKj_PavmRkAp2zSGMhUxstHe1SsUar_baDKS6pyDjfKjbegymASrFmmMlp2mQJUFmmP4QqY-IngNL0mipJ0miiT2TOIYs_LQ9ECJWBZi86rD1DrRkCU3YjHxqmNVo1E6SeoZvB2HHON2MgDs0hcQnupK3dV381IdpJrnIM9yuZk8vdnAHqGWhOak9RCqF7dY6k7gtV_Ch3BSJ4Bt0xM09InkoOmNZ_Ch-lMcRAlS2Ih8LE-JDOkDbvF6IrXg7jT14QJUVm8H_oVMf3J8KbvmApX-YKGo1DUX7lPPCm4iAOxGMpFDfRRXhAjs3g_FeIwrd31jbIlS2KUPWN_xoJtzmsiy0MmNu0esP9R3xA8QI5Xh8C-8B5UJ8jHP5N-9BQL7hwRKVaP-kFAvizo4jxRMZ4Z2z9_B-L7Wtr_wutNCgcsD-mijoKJSc9tUsA369ExijB6xw4rmy20PeWRp6aYGSxDdqmM-W1x1k25lTiyp1xPtcdZMTlzjdsR3_DcDcae-8cY6U771YWOtO-3OOsKbTzm1WKQ6VHXWUbmusvC_rr_tH1Nr64KWv1wvVRs8ScHZE4k56QeBCpjdusx2kcBAlVpYB7LE9NJYy-FC580-HYT-WxRnaPa8pm62hHDbQUDmq279YV2Wpj2X6H7GGCZQxnCkXlONyDqIZIvMEEh8NFo2SCc8cxsndCdU0FlWf0F0eMzkIq85GYgo0_q4Uk_hLBy0OCtdUrNeq_034dqTE8aEvBR_JuI3SBHWdHrL7Zlc6qMmC93911Uz_nQ_nT1HaPN2-dP3mCSr-YE65mThcQu4o7Zqhzn7-uTc6uM8V9m5_khZ8O9f78V_Xc3o1hX2b_IY5ko3njH5o5LMHSPZXBDkXa7gLMTzLvoo_dcOg0_z2L_Zssuj-EMBxEAqtLHQvbrsKUDrPP9hVHGkI09mgqs8PXXkuFqUeDTr7efnIqbejxUz_boaNRPla4KOI3Q7TZQQ9pvkDuw1NN3ddGHnNZEC8PYlKnD2KcyLzMiCHYP5EBM9TIg3W0A"⟩)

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

end DiskCovering.N25.Lower.B16.Wheel.Circuit.Block011
