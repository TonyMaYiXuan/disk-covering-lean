module

public import DiskCovering.N30.Lower.B17.Mothers.Domain

@[expose] public section

namespace DiskCovering.N30.Lower.B17.Mothers

def branches10 : List Branch := [.fourStep, .bareCollar, .capEar, .tenTwoEar, .tenBalancedMulti, .tenBalancedOne, .tenZeroThree, .tenOneThree, .tenBareZero, .tenCapOne, .tenBareOne]

def branches11 : List Branch := [.fourStep, .bareCollar, .capEar, .elevenTwoEar, .elevenBalancedOne, .elevenBalancedMulti, .elevenBareZero, .elevenCapOne, .elevenBareOne, .elevenFiveSix, .elevenZeroOne, .elevenTwoFour, .elevenOneThree]

theorem execution_counts : branches10.length=11 ∧ branches11.length=13 ∧
    (branches10++branches11).eraseDups.length=21 := by decide +kernel

theorem catalog_applies (b : Branch) (k e s u : Nat) (hk : k=10 ∨ k=11) (h : Applies k e s u b) :
    b ∈ (if k=10 then branches10 else branches11) := by
  rcases hk with hk | hk <;> subst k <;> cases b <;>
    simp [Applies,branches10,branches11] at *

theorem marking_branch (m : Marking) (hk : m.word.length=10 ∨ m.word.length=11)
    (he : m.ears≤2) (hs : m.span≤4)
    (hu : m.word.length=11 → m.ears=0 → m.span=3 → m.caps≤6) :
    primary m.word.length m.ears m.span m.caps ∈
      (if m.word.length=10 then branches10 else branches11) :=
  catalog_applies _ _ _ _ _ hk (resolve m hk he hs hu)

end DiskCovering.N30.Lower.B17.Mothers
