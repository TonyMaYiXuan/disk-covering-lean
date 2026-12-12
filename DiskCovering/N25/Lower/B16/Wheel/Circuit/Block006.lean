module

public import DiskCovering.Exact.Certificate.PackedData
public import DiskCovering.Exact.Certificate.IndexedListBlocks
public import DiskCovering.N25.Lower.B16.Wheel.CircuitData
meta import DiskCovering.Exact.Certificate.IndexedListBlocks
meta import DiskCovering.N25.Lower.B16.Wheel.CircuitData

@[expose] public section

namespace DiskCovering.N25.Lower.B16.Wheel.Circuit.Block006
open DiskCovering.Geometry.Basic (length)

abbrev Row := Entry
abbrev accept : Row → Bool := DiskCovering.N25.Lower.B16.Wheel.Circuit.Entry.check
abbrev blockSize : Nat := 128
def code : DiskCovering.N25.Lower.B16.Wheel.Circuit.Code := (⟨1153, "!ggnpBZoWBgUCBQMGBAYEAwUHAAAAAAgACAAJAAAAAAAABwAAAAAAAAAACAAAAAAAAAAJCQAAAAAAAAAAAAAAAAAAAAAABwAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAACAAAAAAAAAAACQAAAAAAAAAAAAAAAAAAAAAAAAAJCAkAAAAABQAAAAAAAAAAAAAAAAAAAAkAAAAAAAAJAAAACQAACAkAAAcJAAAAAAAAAAYACAAAAAAAAAcAAAAAAAAAAAgAAAAACAkACQAAAAAACQAAAAUAAAAAAAAHAAAJAAAAAAAJAAAAAAgAAAAHAAAABgAAAAAGAAAAAAAAAPh9DuyIsghsS07xGjIM3aQIs2TL7y0acRJ8RQ-Ip4ccrPkQPkQnyIh8iJ4eBY0-ZI_ElPxJh3oTL8MrZ-lIkLZ-lIkQ70EO9BDvQQ70Enegk70Enegk70Enegod6Ch3oKHegod6Cl3oKeF6ZWeoQPahA9qED2oQPahA9qEJ7UIT2oQntQhPahEPahEPahEv71JHqEj1CR6hI9QlPUJT1CYfWuVtPJKS2nklJbTySlDwCHgEPAIeAQ8Ah4BDwCHgEPAIeAQ8Ah4BDwCHgEPAIeASeASeASeASeASeASeASfqCT9QSfQFD6AofQFD6AoeoKHzBS-YKXzBTw5mVn-oIHvUge9SB71IHvUge9SB71IHvUge9SB9qkD7VIH2qQn2qQn2qQn2qQn_6kJ9akQ-tSJf80z9dG9P9Gf2004vzWf4jT5PzWf1Tb4v8zlOfvS3dkTYfsiw_ZFh-yLLT9yWH_Vn8cpA"⟩,
  ⟨3897, "!gCP4BqQqBAUDBgQFBQYGBwYHBwcHBwYFBQYGCAYJBggHBwcHBgcJCAAKCAoGCQYHBwcHCQgACgAACQAJAAoKAAoKAAAJAAAAAAAACgAKAAkAAAAKCgkACgoKAAAKCQAACgAAAAAAAAAAAAAKAAAACQAKAAAACgAAAAoKCgAIAAoACQAAAAAGAAcKBwkKCQoKAAoACAAICAkJCgkACgoICAcKCgAHCggKCQAKCgAKCgkJAAgKCQAKAAkJCAoJCAgACAAJAAoABwAJAAoKAAoKCQgKAAoAAAAAAAAJAAkACQkKBwAKCgAHCgkJAAoKCAoAAAAACgkJCgAAAAAKCgAICgoACAgJCeFMDJgBKy5GDTBsIEpyRg85UxndPpIj8xwgDy3Q4UAIHmQjCFXTmPmIMnSBHluh0oU1ziGNuufTQpdcok-PmVBM1QiIBT1yoOyhy6cx6iL3E9JjARKzLjBpt-yguj7EfEzXArMuQb_NzYyjf9F_WFPriF2EgSqVqEdNCd0C8b-MFA38iKkIwihAQB2oR16eMerbKPyfQp_s0HYm-eg4hrz-ehfznkRnM1N5_bP_mt1opbe60vcC7Kf0Uq8e2F9ZMlKsQJVq5WG4hzC1MfQRdfwNPUqxAKtXI397wNpopeDtNTo5-01kRuBUtqpw-Qb-y4v3W2OsIEcrB0fC95XORZb1G_F4_l7DS9Ztf5InbDQ1R5ttfcUHo2_3aZGMAcxtTH9X4o-5qxiQUScSCgT9IOAavkXhykWW9adY47_zJXooGEVflT69dQOWHkor556VJ_vIyv6eFIk_Gw6QpL7rzKUJAjtQj_X9B2nbf5ToVhnZ9HeWJ-g7Osb7rKKgn_KJvWot52Fr4xRJ9xBxDbytB0UKjfCZUH5oc02pj1E_BPxC80_2hX5E4v73-zQb6gKWr1Bk4AUtXAODnHT_A19x0qE_253lX2cC3no-xBUE81NKWEdhDmMaSLFJ2IiJUkvG7rOSMTbe3FO_XIiDxESsuR4eITzf3t0HjF0yebwVIHj5gmM_aO8fp-MSl9DJX6hPT-q3BohyYxdO8bj9ijiYPiC76CmXfQq6eFpN9BG_xSqJ4rtQXwrm1eczwIzgTm-zhZ3AWjR3Av6GiZP7aC2LOkHVcsXT02_hBKX3q1P66xOJ7-S5JLCPf8Ps5GV_KX-GvYjJxOrAqRg5dPZh7SbKjEAT9rckA6oVAQJTskA9ZUxyXekiME6n_5xUKOusoauuunHk_xvQ"⟩)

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

end DiskCovering.N25.Lower.B16.Wheel.Circuit.Block006
