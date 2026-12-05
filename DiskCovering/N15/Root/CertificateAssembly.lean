module

public import DiskCovering.N15.Root.IntegerBoth

@[expose] public section

/-! The finite check's conditional interface to the original row bounds. -/
namespace DiskCovering.N15.Root

theorem check_rowBounds (c : Certificate) (h : check c = true) :
    c.RowBounds 60 ∧ c.RowBounds 80 := by
  simp only [check, Bool.and_eq_true] at h
  exact ⟨checkAt_sound c 60 h.1.2, checkAt_sound c 80 h.2⟩

theorem actual_check_of_integer (h : actual.checkInteger = true) : check actual = true := by
  simpa only [actual.checkInteger_eq] using h

theorem actual_rowBounds_of_integer (h : actual.checkInteger = true) :
    actual.RowBounds 60 ∧ actual.RowBounds 80 :=
  check_rowBounds actual (actual_check_of_integer h)

end DiskCovering.N15.Root
