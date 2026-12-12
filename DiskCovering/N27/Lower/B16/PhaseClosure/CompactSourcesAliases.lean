module

public import DiskCovering.N27.Lower.Residual.PhaseClosure.CompactSources
meta import DiskCovering.N27.Lower.Residual.PhaseClosure.CompactSources
public import DiskCovering.Exact.Certificate.FiniteRangeCheck
meta import DiskCovering.Exact.Certificate.FiniteRangeCheck

@[expose] public section

namespace DiskCovering.N27.Lower.B16.PhaseClosure.CompactSourcesAliases
open Geometry.Basic (length)
open DiskCovering.N27.Lower.Residual Residual.PhaseClosure.CompactSourcesCodec Residual.PhaseClosure.CompactSourcesFormat

def code : String := "_RAABBCCDDEEFFHGIHJIKJLKMLNMONPOQPRQSRTSUTVUXVYWZXaYbZcadbecfdgBehBfiBgBjBhBkBiBlBjBmBkBnBlBoBmBpBnBqBoBrBpBsBrBtBsBuBtBvBuBwBvBxBwByBxBzByB0BzB1B0B2B1B3B2B4B4B5B5B6B6B7B7B8B8B9B9B-B-B_B_BgCgChChCiCiCjCjCkCkClClCmCmCnCnCoCoCpCpCqCqCrCrCsCsCtCtCuCuCvCvCwCwCxCxCyCyCzC_R0CgS1ChS2CiS3CjS4CzC5C0C6C1C7C2C8C3C9C4C-C5C_C6CgD7ChD8CiD-CjD_CkDgDlDhDmDiDnDjDoDkDpDlDqDmDrDnDsD4DtDsEuDgGvDrGxDsGyDtGzDuG0DvG1DwG2DxG3DyG4DzG5D0G6D3H7D_I8DgJ9D4H-D5H_D6HgE3GhE4GiE7HkEiHmE5GnE6JoEhJpE8HqEjHrEiJsEkHtE9HuE-HvE6GwEjJxE_HyElHzE7J0EmH2EgI3E8J4EkJ5EhI6ElJ7EmJ8EiI9EnJ-EjI_EnHgFkIhF7GiFoJjFoHkFpHlFlKnFpJqFlIrFmIsFqJtFqHuFnIvFoIwFrHyFsHzF7L1F8L2F9L5FtH6FrJ7F8G8F1G9FuH-F9G_FpIgG-LhG_LiGgMjGhMmGiMnG9JoGqIpGrIqGsJsG-GtGsIuGjMvG2IwGkMxG2GyG_GzGvH0GlM1GmM2GnM5GtJ6GwH7GuJ8GoM9GpM-GqM_GrMgHsMhHtMiH1JjHuMlHvMmHwMnHxMoHyMqHzMrH0MtH1MvH2MwH3MxH4MyH5MzH6M0H7M3H8M6H9M7H-M8H_M9HtI-HvJ_HxHgI-JhIuIiIyHjIvIkIwIlIzHmI_JnIwJoIyIpIzIqI0HrIxJsI0ItIgKuI1IvIyJwI3IxIzJyI0JzI2J0IhK1I1H2I4I3I6I4I7I5IiK6I2H7I3J8IjK9I3L-I4L_I5LgJ6LhJgNiJhNjJiNkJjNlJkNmJlNnJmNoJnNpJoNqJrNrJsNsJtNuJuNvJvNwJwNxJxNyJyN0JzN1J0N2J1N4J3N5J4N6J5N9J6N-J7N_J8NgK9NhK-NiK_NjK9IkKgOlKlOoKtOpKuOqK2OrK3OsK4OtKhOuKiOvKjOwKkOxKmOyKnO0KoO2KpO3KqO4KrO6KsO7KvO8KwO-KxO_KyOgLzOhL5OiLiPjLjPkLkPlLlPmLtPnLuPoL0OpL1OsL6OuL7OvL8OwL9OxL-OyL_OzLgP0LhP1LmP2LnP5LoP6LpP7LvP8LwP9L3P-L4PgM5PhM6PiMiQjMjQkMkQlMlQmMvQnMwQoMxQpMqPqMrPsMsPuMxPvMyPxMzPyM0PzM1P0M2P2M7P5M8P6M9P7M-P8M_P-MhQgNmQhNnQiNpQjNqQkNrQlNsQmNtQnNyQpN4QqN5QrN_QsNgRtNhRuNiRwNnRxNoRyNtRzNuR3NuQ5NzQ6N0Q7N1Q8N2Q9N3Q_N6QgO7QhO8QjO9QkO-QmOjRnOkRoOlRqOmRsOpRtOqRuOrRwOzRxO0RyO1R0O6R1O7R2O8R3O9RjPsRlPvRnPwRoPxRpPyRrP2RsP3RtP4RuP5RvP-Rrd1ZsdvZ2pBqS4pBrS5pBsS6pBtS8pBuS9pBvSgqBwWiqBxWjqByWlqBzWnqB0WoqB1WpqB2WqqB3WrqB4WtqB5WuqB6WvqB7WyqB8WzqB9W0qB-W1qB_W3qBgX4qBhX7qBiX8qBjX_qBkXirBlXjrBmXlrBnXmrBoXorBpXprBqXqrBrXrrBqWsrBsXtrBtXurBrWvrBsWwrBuXxrBtW0rBuW1rBvX2rBvW4rBwX5rBxX6rByX8rBzX9rB0X-rB1X_rB2XisB3XjsBhTksBiTlsBjTmsBmTnsBoTosBvTpsBwTqsBzTrsB0TssB1TtsB3TusB5TvsBzSwsB0SxsB2SysB5SzsB8S0sB9S1sB-S2sB4X3sB5X6sB-Y7sBzZ8sBmZ_sB_YgtBpZhtBqZjtBgZmtBwZntBnZptBhZqtBiZrtBrZstBsZutBxZvtBjZwtBkZxtB8YytBtZztBoZ1tBhW9tBuaovB2Z1vB3Z2vB4Z7vB5Z_vB6ZlwB7Z8xBnaqyBoaryB8Zp4Bsa15Btan6Bra36Bqa1_BkamlC-ZznClZ2nCuZjoCyZmoC0ZprC8TqrC9TrrC_TsrCgUtrCqUurCrUvrCsUwrCtUxrCxUyrCyUzrC6U0rC_U1rCgV2rClV3rCnV4rCoV5rCqV6rCsV7rCuV8rCvV9rCxV-rCyV_rC0VgsC2VhsC4VisC5VjsC7VksC_VlsCmWmsCnWnsCoWpsCmaqsCiavsCha0sCga1sC9Z2sCja3sC_Z7sCla9sCpaquCnEruCmE"
def parsed : Option (List (Fin 2508 × Fin 847)) :=
  parse (list (pair (fin 2508) (fin 847))) code

def table : Array Nat :=
  (parsed.getD []).foldl (fun a p => a.set! p.1.val p.2.val) (Array.replicate 2508 847)

def secondAlias (i : Fin 2508) : Option (Fin 847) :=
  let j := table[i.val]?.getD 847
  if h : j < 847 then some ⟨j,h⟩ else none

private def referenceCheck (store : Store) (i : Fin 2508)
    (destination : Option (Fin 847)) : Bool :=
  match destination with
  | none => true
  | some j =>
    match store.second[i.val]? with
    | none => false
    | some pair => decide (store.first[j.val]? = some pair)

/-- Transport both source lookups with the store and the alias lookup abstract. -/
private theorem alias_sound (store : Store) (aliases : Fin 2508 → Option (Fin 847))
    (accepted : Exact.Certificate.FiniteRangeCheck.check (fun i => referenceCheck store i (aliases i)) 0 2508 = true)
    (i : Fin 2508) (j : Fin 847) (h : aliases i = some j) :
    familySource store store.second i.val = familySource store store.first j.val ∧
    familyAuxiliary store store.second i.val = familyAuxiliary store store.first j.val := by
  have checked : referenceCheck store i (aliases i) = true :=
    Exact.Certificate.FiniteRangeCheck.sound (f := fun i => referenceCheck store i (aliases i))
      (start := 0) (count := 2508) accepted i (Nat.zero_le _) i.isLt
  rw [h] at checked
  change (match store.second[i.val]? with
    | none => false
    | some pair => decide (store.first[j.val]? = some pair)) = true at checked
  cases hs : store.second[i.val]? with
  | none => simp [hs] at checked
  | some pair =>
      have hf : store.first[j.val]? = some pair := by
        simpa only [hs, decide_eq_true_eq] using checked
      simp [familySource, familyAuxiliary, hs, hf]

private theorem references_checked :
    Exact.Certificate.FiniteRangeCheck.check (fun i => referenceCheck Residual.PhaseClosure.CompactSources.actual i (secondAlias i)) 0 2508 = true :=
  by native_decide

theorem format_checked : parsed.isSome = true := by native_decide
theorem count_checked : (parsed.getD []).length = 575 := by native_decide

theorem second_alias_binding (i : Fin 2508) (j : Fin 847)
    (h : secondAlias i = some j) :
    Residual.PhaseClosure.CompactSources.secondData i = Residual.PhaseClosure.CompactSources.firstData j ∧
    Residual.PhaseClosure.CompactSources.secondAuxiliary i = Residual.PhaseClosure.CompactSources.firstAuxiliary j := by
  unfold Residual.PhaseClosure.CompactSources.secondData Residual.PhaseClosure.CompactSources.firstData
    Residual.PhaseClosure.CompactSources.secondAuxiliary Residual.PhaseClosure.CompactSources.firstAuxiliary
  exact alias_sound Residual.PhaseClosure.CompactSources.actual secondAlias references_checked i j h

end DiskCovering.N27.Lower.B16.PhaseClosure.CompactSourcesAliases
