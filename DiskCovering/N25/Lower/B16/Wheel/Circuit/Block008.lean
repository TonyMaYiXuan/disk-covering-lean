module

public import DiskCovering.Exact.Certificate.PackedData
public import DiskCovering.Exact.Certificate.IndexedListBlocks
public import DiskCovering.N25.Lower.B16.Wheel.CircuitData
meta import DiskCovering.Exact.Certificate.IndexedListBlocks
meta import DiskCovering.N25.Lower.B16.Wheel.CircuitData

@[expose] public section

namespace DiskCovering.N25.Lower.B16.Wheel.Circuit.Block008
open DiskCovering.Geometry.Basic (length)

abbrev Row := Entry
abbrev accept : Row → Bool := DiskCovering.N25.Lower.B16.Wheel.Circuit.Entry.check
abbrev blockSize : Nat := 128
def code : DiskCovering.N25.Lower.B16.Wheel.Circuit.Code := (⟨1153, "!ggn-BboXCAUCBwMGAwUEAwUHAAkAAAkACAAJAAAAAAAACQAAAAAAAAAAAAAAAAAAAAAACQAAAAAAAAAAAAAAAAAAAAAABwAAAAAAAAAAAAAAAAAAAAAACQAAAAAAAAAACQAAAAAAAAAACAAAAAAAAAAAAAAAAAAAAAAACQAAAAAAAAAACQAJCQAAAAAAAAAAAAYAAAkACQcACQAAAAAAAAkABgAAAAkAAAgAAAAAAAgACAAAAAAAAAgACAAAAAAAAAYACAAAAAAJAAAAAAAAAAAAAAkICAAAAAAAAAAJCAAAAAAACAcACQAAAAAHAAAACAAAAAAJAAAACAAACQAAAAgAAAAACPZ8z18iDDHIJX5SjKUgrEhir8onOUVbeXkxluaGp7h4m4om4pTcVU-BgnvMKbjDv8RE5hE5hE5hOe8VTcLF-yyTJ8kx36bJlbfbPtYan2sNz5Drbu5MTysUTrsUTrsqHf-2KJ2WKU7LclTUFW3qDBO-xgnfYwTvsYU6bGHfgDJ42GTxsMnjZMV_2Jiv3WTFfusmK_AGT6iY78BMd-AMn5Eyr8BMq_AGTqEzF_9sGpqDU1Bqag1NQamoNTUGpqDU1Buag3NQbmoNzUG5qDqdAOp0A6nQDqdAng9Uv-MiicdhROOwonHYUTjsKJx2KhX_6VCv-tioV_RFE-iVDv6JUO_oiifdKitvxmiKU0RSmiKU0RSmiKU0RSn8ZSnaynNEU5oinNEU5oiqnlYqp5WME35GCb8jBN-Rgm_IwTfksCv2tYFftZgnhcwTwuYU58jCnPkYU58jCnPkYc8ww7-YImdCJnQiZ0ImdCJnQiZ0ImdCJnQiZ1hBVIA"⟩,
  ⟨4107, "!2STQCcg7BAUEBgQFBAUFBgYGBgcGBgYGBgYGBwYIBwgHCQcJCAcIAAAICggHCQcGBwkHAAgAAAAACgAKAAoKCQAJCggACgoAAAAAAAoKCAkAAAoJCgoKCggACQAAAAAKAAAACgAAAAAACQAKAAgJCgAJAAkACgkJCgAKAAAAAAAACQAKAAAGAAcJCAkJCgoKCQoICQAJCAkICgkKCgkICgkKCgkKCgkICQgICQkKCgAKCgkJCQoJCQgKCAAJCgkKCQoKAAAJCQAJCQgJAAoAAAkJCQAIAAgKCQAJAAgJCAoJCQkKCgoJAAkACQkAAAoACQAKCQoKCQoJCgAJBwkICgkACAAJCNVMJm-AiVWEdedARA6tagO0YfoAIFWoDhidgpivy1sqxOrWos3piVajBe-aDgAJ3Vd0XAjEBK6kHlC5GAiVeQeki4lCRMrVAeuLkiZSoDmNykQOqvaL4uhCICd1JGO9VzEF3kHFTevAdbvAsvbCC8CgndoXRGZh1PMQdeiOc9sHuOgWoU_cOqhHHQuYmrBZAk1SEQOtXpDzmHaQCBw16Q56DmLhosT_M8ZcYCBuVox3KDmJdgig_pAtRpwWCjHIZ9ZeYJtQp6InGOOiLWQw0gECr0h_Jv8WItQK5FXxSD8c6-e7CBakT4GCkHjM5KDzhNpOCwdaQciffBG3fB1nr7_UeIVckQqy8kVWUBVlsoBxvuJazUHMTlphseWT4CB1Kr4-muYisFuRWEIgB3VeEd7FbiD6stLkJFYIH0zJkrwlhDMRbQr8tb5QFBfoB9v92HPmE8liYrjml6W0EFxZ7BUABWgo-OhdBWULlAtqiwS2_kWZTEtWEgV0VcFdSiP1MOUQEDfrUR6iDmLAT-qYPEYlCrlicI3pp5Yt2wV8RFtio_tAmtvGaHBRF_6Bfop37RUR3b3bMI02VhQndFQlVi_RSrYK_r2z3vMweqC0_Ws80TWnbLOrGOFPxUBC3ioDkWmKhnrJfcAQKo4PoK6qQ6X4IxWqevtOec7bonc42jKwWWi76B-ppgJ7vog6BwryWJiy0WCO5-gQcb0Gh6SFbNZX5HBtZ1zKDTMpZgre_kTdpACtw4WehxO4cfrV6RZSLBON_Y4RZLDPEXLq28ZsMyDAQ9v51zK3gIDO2GAi51b3Iabwxg64xZrQX-j4LOn2xfCOa1T4KNJoMA63ynQss6DA5SNL87AOt9iEM6DSwbxIOt_strwoXjMTJxi2Q9NqDKbVgujxh0VNYnUqxvUwXF4GVnGAAm3H2yT3oIalWMvOsEUYszhmJvhu-x5L3Fiu9cR5ot-yRFIqwgpB7LfAhCqzwIRvLF3TtcxoxKo69mNJ27s7ivg6nemTo-irLfDve5Tu9jO-ItJsddTn37U7pog2Zq6irXEZuJXsRkCg1DeI0Q56Ge5BLqHugbftRee92zb91m006d1avaPZD2jtcYhso0nLGD6dEr_HA7qeat63e30CeasO6nv0PH1n5jwlAb3ZOL71K-V0asj2FS1MtxZYB_yMef8CLa05hmJVH3rLE_HjTtbUSqQe_a6anP3T867g6tN7hHcW07Ie-1G-RFn0tF_CCwxN7cDFvG1dp0askHEp6mXnp_63"⟩)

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

end DiskCovering.N25.Lower.B16.Wheel.Circuit.Block008
