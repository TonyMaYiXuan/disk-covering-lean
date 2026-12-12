module

public import DiskCovering.Exact.Certificate.PackedData
public import DiskCovering.Exact.Certificate.IndexedListBlocks
public import DiskCovering.N25.Lower.B16.Wheel.CircuitData
meta import DiskCovering.Exact.Certificate.IndexedListBlocks
meta import DiskCovering.N25.Lower.B16.Wheel.CircuitData

@[expose] public section

namespace DiskCovering.N25.Lower.B16.Wheel.Circuit.Block009
open DiskCovering.Geometry.Basic (length)

abbrev Row := Entry
abbrev accept : Row → Bool := DiskCovering.N25.Lower.B16.Wheel.Circuit.Entry.check
abbrev blockSize : Nat := 128
def code : DiskCovering.N25.Lower.B16.Wheel.Circuit.Code := (⟨1153, "!ggnXBeUYBgUCBgMEBAQEAwYHAAoAAAkACgAKAAAAAAAABwAAAAAAAAAACQAAAAAAAAAACAAAAAAAAAAACQAAAAAAAAAKBwAAAAAAAAAAAAAAAAAAAAAACgAAAAAAAAAKCAAAAAAAAAAACQoAAAAAAAAAAAAAAAAAAAAACgAAAAAAAAAACgoKAAAACAcAAAAAAAAAAAAJCQAACgAACggACAAKAAoACggACAAACgAKCgAAAAAAAAAAAAAACggKBgoKAAoACQAKAAAACQAACAAAAAoAAAAABwoAAAAIAAAAAAkAAAAJAAkAAAAACgAAAAAJBgkAAAAHAAAAAAAAAAAACQAAAAAAAPm-48mSQaFtil_KSo3yidG8rrypGleVKR78rfBLQrgpFXmUk10qS92_LSuklPgTL-wm3wLH0qxV2YVk7t-V12YLT_fBcv6zQfhg0H4YNB-GDRV2YEPlgQ-WI-GK3vliPqrofLApfpwK350tCtsEj2wSPbBI9sEj2wSPbBI9sEj2wSntgmX6sE2-ksfELHxCx8QsfELHxCx8QtPiFy-7BoPrDQfWGg-sNB9YaKuWCR9oSPtCR9pMgo8c5kFHjnMgo8c46jJVwr71MhMf1nH4D31-imQuP_UfsPzVqlIq1SkVapSKtVHrK8-SrVKRVqlIq1RI_1zUk1qlJNaqPiV3YymtUpJrVEj8c1JdaqPyzrljK61RI-eZKfPMlPnmSnzzj_c44kd010PuxH-RHB888pj0kfQ-eeUx7xuv7MpfPOPxUe4j0FdD9WI-08mUfwvkde4yt-3Mm93tzNCu-Cx98Fj74j592-PzosffE2CjqqPpfDJR1UWP_omwmP5ssfsgsfshWKvXUejG7e-EpFg"⟩,
  ⟨4184, "!xyWrCbk5BAUDBgQFBQUFBwYHBgYHBgYGBgYGBwYIBgkJBwgJCAcJCAkKBwAHCQcIBgAHCggACgAACgAKAAkJCAoKAAkACQAKAAAKAAAACgkACgAAAAAACgoAAAoAAAAJAAAAAAAKAAAAAAAKAAAKCQAKAAAAAAoJCQAJAAAKAAoACQAJCgoGCQYKCAoJCgkJCAoACQoJCQkICAkACQAKCQoJCAoKCgkICQoJCgkJCQoKCgkKCAAICQgKCAAKAAkJCgoKCAAJCgoIAAkKAAoJCQkACgAIAAoJCQAJCggKCAAAAAgKCQkJCgoACQAKAAAKCgoAAAoACAkKCgkJCAkICgoKCAoJAPGnBlICB3so7AZIQJTk0g4KFTmygzKVN1io04nabkIEc0g-ZDJzboPRCm4yAOaQZCG7kAlTW7kdJqO5IEdu5GcFUHOd-ZlUIgq9tvioUIIKvZIxxF1z_pCoq72_RHUkIA7co0EUvHq3j2GgVJU3h6caNO8MyjTmouZB9QZGQJVqaMcB3NRW0EFavNBAclToIflGahU5uUXGxjfIEdp8b5DE4w0_ADChBEq9twjiRakE-ucOQmygyfTQJLcJ4InM9yd-fn60jgv0E_T7ocwwroNTnpvkRsdyCZFpNSykRKtTSjmIZKvLD8p4CKDZKKVQ5zYvBRF2GgyFPFBwjBd6hr7zRW8RF1yEZaCjTipKV3omDtRdA13RW_Nuns5UGxX0TGaO4jHUTif2QqaMdV3QS9yGE5T3bCzHcJWwxlapUJAlWbUI2jJzVQeRVnpEpPJWyzajG1XXGYK-4pFai3FKL9V2BUIEqxZqC9ZOYoPtoq7xcGpd3i21Cg89Hib1fl-GRwbpEG_W4zKanPPRcYS7v5UEqDfU4OogqlP_2xoIX-SDvzVBh04pqfLpFouzX3HF96rUW6ZUZIREqzaTxXE4rkNm1IfnUGqQLdbVoic1QfQp73GmBViy_F6MGAwB9eS0b48BeS0MEepqYOkK3mDgirzg96ZP08-mPaD3OHhbDZ8QXGIhgVYswvYiKucxPzqB2avNVfV3vdqVtcXM111BmKfbIEdhsTL4qSyOajlPV_QuPsW7vUVeessbX89fk3xG93EVspZY1bKXd-8IPrW7kiDptk4nuqt8pF-eYGN3QIKsaoh-7VS5Il5ULNJDlyS8uFs8tFBuU86FxXWanPlITjv6vZJ48QVUp8iKv8THsJD3203sJBaPpYSO-2RNp5b5VF5L7vVVktf20vAaK14uA0vEFLrQu5DUHHkg67VP74Sx9RMvoN9dE3vo0kL_2kntwwdMU-9CWRqJkzxbxE3kcZqDksgw4DV-grf9I9_DS92db8KWIPbg1GOjJRwoNZtHcVK-HVK1W6Tfg9mkVqt2aWs_N32GuFBfdh8mRfSphwkRJngHlBPwXENizCdigxCFutqyBOYpYcj3ag1-tLmbfWmYjX6yDjGVS40r7dmMbVU52a_svKB2HNN9zTtEpOJ9dZuC2v40l1NvX122d_lvV7bZ14OBV034oGYirw5Xe4iDnyrv4Cy09p7V9-nRuwp9P-Xb2efwjPQA"⟩)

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

end DiskCovering.N25.Lower.B16.Wheel.Circuit.Block009
