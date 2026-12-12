module

public import DiskCovering.Exact.Certificate.PackedData
public import DiskCovering.Exact.Certificate.IndexedListBlocks
public import DiskCovering.N25.Lower.B16.Wheel.CircuitData
meta import DiskCovering.Exact.Certificate.IndexedListBlocks
meta import DiskCovering.N25.Lower.B16.Wheel.CircuitData

@[expose] public section

namespace DiskCovering.N25.Lower.B16.Wheel.Circuit.Block001
open DiskCovering.Geometry.Basic (length)

abbrev Row := Entry
abbrev accept : Row → Bool := DiskCovering.N25.Lower.B16.Wheel.Circuit.Entry.check
abbrev blockSize : Nat := 128
def code : DiskCovering.N25.Lower.B16.Wheel.Circuit.Code := (⟨1153, "!ggn7BYAXBwUCBwMHAwUEAwQHAAAAAAoACAAKAAAAAAAAAAAAAAAAAAAACAAAAAAAAAAACQAAAAAAAAAAAAAAAAAAAAAACgAAAAAAAAAACgAAAAAAAAAAAAAAAAAAAAAACAAAAAAAAAAAAAAAAAAAAAAACgAAAAAAAAAABwAAAAAAAAAABwAKBwAAAAAABwAABgAAAAoABgAAAAAAAAkAAAAAAAAAAAAAAAoAAAAAAAAAAAAAAAAAAAkAAAAAAAAAAAAAAAAAAAAAAAgAAAAACAAIAAYACQAABgAAAAkACQAACQAICQAAAAAABwAAAAAAAAAAAAkAAAAAAAAAAAAAAAAACQAAAP5_0_jgCopyFrPkkXIKp5cHPMVc_Phc_oZPMan9jqehRPQpT0Kc6Fk_wtZ74LJ0LJ0LJ0LJ0LJ0LU6FqdFac8-CnUtzqW51Lc6l1Opdc-pZy_4bCuX7w2F8v3hsTnkKuflwvl9BsanyG58uDzsJjzsJlZ2Eys7CZWdhMrOwmVnYTLzsJl52Ey8_fCZefsJomuBE1wImuBKa4EprgSmuBKa4E5rgTmuBOd8Cc74FU74FU74FU74FXPvjhefjimrz8cU1efjimyfMGT5nBzwhueENzwhueENzwhueENzwhueENz8Ibn4Q3N0NzdDc3Q6m6HU3Q6m6HU3Q6m6HU3Q6m6HU3Q6m6HU3Q6nsh1PZDqeyHXP2RZPfiWT34lk9-JZPfiWp6hanqFqeoW59cFufXBdZ__kUTsiidkUTsiidkUTsiidkUTsiidkUTslQ8_nJRNEUTRFE0RRNEUTRFE0RRNEUTRFE0RSmiKU0RSn6qqRa"⟩,
  ⟨3987, "!yyOaCf04BAUDBgQFBQUGBgYHBgcGBwYGBgYGBwYIBggGCAcJBggICgAKCgAICQcIBgoHCggJCQkACQoIAAoACgoJAAkJCQoKAAAAAAAACQAAAAAAAAkACgkACQAACgAKAAAACQAACgAAAAAACgoJCgAAAAoKCgoKCQoKAAAACgoACAAKCgkGCgYJCAoICQkACQkKAAAJCQkJCgoACgkKCQkJCgkKCgkJCgoKCAoKCAoICgkKCgAJCgkKCAoKCQkKCQoKCQAJCgkJCQoJCAkACgoJCAkJCgoKCgAJCQcACAoJCgkKCQAIAAkKAAoICgAACQoJCQoKCQAACgAKCQAJCQAJCQAAAO_oBlACJV_agG6AeIEq9svDOs0GKT2ngXndxAgd_GPtCoiBKszxDzlUGqk06hkKv7UWe1GrvCmzniFGncozsgywzGREqzPGPYQqg2aTZKRP1oVKKGK8xRr5CHYz1NJqjC6sauuKDUeGeEZv4o0T0xESp7Uw9sK6LFB0mpTpAHZeHkqkXorMgw2HZCBHPIOuhVJ0HhbtF8o2ZQnMRPKMVhyUgSnp5RzkKoP1UU6O8a-Zi9jiG6BwERKvbMA0yqDO5_Fj3kTL-9jtvPz_IYXSk1X9pOsTBAQI7MA1TKaUljtbtOcu2Q8QCcxDOdemIZrJYJ5OSwcA8uHJYJ6pksD2RVyWPqRfEE22F4Kgc8voXxSr0zdgfAw9KnTHYG3qcpEPNXAGyBHetidfrMnjoU_bVWmjbjIBTtqQfShfCZ83SFPX0hKfxlv6opFznKOA_O_xEv7lCdqap4Bvrier2Gv2RPDv2yZTv22XJ4h67W3aqZCF8BuvkIUDniushHwonatt5_0rnLbTkIrZbZKh2y3_iMok8RJxjHfy2PDnKbR6fQfckOknktG8HX8RyB2MgDtSDrVffqQ31beuE6nDWLUr_ZbwMdRM1_8MnV691l0X5PL1qHoFCk-qgnl4jbcB7QUGnqOeV3xG_qbx6wQI7Vge0GeKxQfVT1Kl1hJKzXwk9vmLDkSeSlmIcxDifcU5vEYR2wzW2qg7YXs3W7A7SHLC_zbesHy0Um5YC3XFcVig94heS6HJlxqmHTYX6dQol8p06D_JO0q3X8HDxq2b2zIcjTiIOMW38RBdfzMRAU5Ux0jmIh3qBFMm2DmHQq61zucZpPaeKR_GaI3-aKm3eVlIZpTuAVOhu8D3amr5sOl_-G74J7YdaG5-c9BwofB4jGBhxGbMq-DFnthDgXjXOqfQNhDc7FZMw9OB_hxAQL4xuwH3FJiALqtqxxQYa_lrx-90HDh8LlsZ7XREzU10Q2SIf1YD0qf7ZKWt9kGlnM27C_kuGbA_Bh1PxtwQT2B2kKoP5U6xkol4wOIcVrnyhuyvnyle7k5rnpRKB3rkOybf31cnE-o4bgtL19QW0V-hFVmJxPQiZetSjK7rmPXXiw8ma58Yv09G70ODV_5vN4ODdtZk2aykXWxkX2QTaePMbs8dfkXEP9Q1ukK37u-RO1s4u809xx5GsVBSLxUXG4rVsM07OJ2eQW0K6ITlVMDNf6jdmA"⟩)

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

end DiskCovering.N25.Lower.B16.Wheel.Circuit.Block001
