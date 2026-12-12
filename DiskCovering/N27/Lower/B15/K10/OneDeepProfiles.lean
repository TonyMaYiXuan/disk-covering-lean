module

public import DiskCovering.N27.Lower.Classification.OneDeepTwelveProfiles
meta import DiskCovering.N27.Lower.Classification.OneDeepTwelveProfiles
public import DiskCovering.N27.Lower.Classification.OneDeepFamilyData.Fifteen.Rows
meta import DiskCovering.N27.Lower.Classification.OneDeepFamilyData.Fifteen.Rows

@[expose] public section


/-! Complete scalar/histogram census for B=15, k=10, one deep and no
auxiliary label.  The only radius split is on the one shared deep norm. -/
namespace DiskCovering.N27.Lower.B15.K10.Classification.OneDeepFifteenTen
open DiskCovering.N27.Lower.Classification.OneDeepPriceData DiskCovering.N27.Lower.Classification.OneDeepFamily DiskCovering.N27.Lower.Classification.OneDeepTwelveProfiles

def bandLow : Fin 5 → ℚ := ![0, 1 / 5, 3 / 10, 2 / 5, 1 / 2]
def bandHigh : Fin 5 → ℚ := ![1 / 5, 3 / 10, 2 / 5, 1 / 2, eccentricity]

theorem bands_cover {v : ℝ} (hv : 0 ≤ v ∧ v ≤ (eccentricity : ℝ)) :
    ∃ i : Fin 5, (bandLow i : ℝ) ≤ v ∧ v ≤ (bandHigh i : ℝ) := by
  rcases le_total v (1 / 5) with h | h
  · exact ⟨0, by simpa [bandLow] using hv.1, by simpa [bandHigh] using h⟩
  rcases le_total v (3 / 10) with h' | h'
  · exact ⟨1, by simpa [bandLow] using h, by simpa [bandHigh] using h'⟩
  rcases le_total v (2 / 5) with h'' | h''
  · exact ⟨2, by simpa [bandLow] using h', by simpa [bandHigh] using h''⟩
  rcases le_total v (1 / 2) with h''' | h'''
  · exact ⟨3, by simpa [bandLow] using h'', by simpa [bandHigh] using h'''⟩
  · exact ⟨4, by simpa [bandLow] using h''', by simpa [bandHigh] using hv.2⟩

def selected (d t : ℕ) (band : Fin 5) : Fin 9 :=
  if 0 < t then 2 else if d = 4 then 3
  else if d = 3 then ⟨band.val + 4, by omega⟩ else 1

def cost (f : Family) (s d t q : ℕ) : ℚ :=
  s * f.limits 0 + (2 * d) * f.limits 1 + (3 * t) * f.limits 2 +
    (4 * q) * f.limits 3 + (15 - (s : ℚ) - d - t - q) * f.base.outerLimit

def excessCheck : Bool := decide (∀ K M : Fin 11,
  M.val ≤ K.val → K.val + M.val ≤ 10 →
  scalarAdmissible 15 K.val M.val = true → 8 ≤ K.val + M.val)
theorem excess_check : excessCheck = true := by native_decide

def profileCheck : Bool := decide (∀ s d t q : Fin 11, ∀ band : Fin 5,
  s.val + 2 * d.val + 3 * t.val + 4 * q.val = 10 →
  scalarAdmissible 15 (s.val + d.val + t.val + q.val) (d.val + t.val + q.val) = true →
  let f := DiskCovering.N27.Lower.Classification.OneDeepFamilyData.Fifteen.families (selected d.val t.val band)
  (∀ i : Fin 4, 0 < counts s.val d.val t.val q.val i → f.active i = true) ∧
    f.base.low ≤ bandLow band ∧ bandHigh band ≤ f.base.high ∧
    cost f s.val d.val t.val q.val < piLower * f.base.totalMass)
theorem profile_check : profileCheck = true := by native_decide

theorem profile_sound {s d t q : ℕ} (hs : s ≤ 10) (hd : d ≤ 10)
    (ht : t ≤ 10) (hq : q ≤ 10) (band : Fin 5)
    (hweighted : s + 2 * d + 3 * t + 4 * q = 10)
    (hscalar : scalarAdmissible 15 (s + d + t + q) (d + t + q) = true) :
    let f := DiskCovering.N27.Lower.Classification.OneDeepFamilyData.Fifteen.families (selected d t band)
    (∀ i : Fin 4, 0 < counts s d t q i → f.active i = true) ∧
      f.base.low ≤ bandLow band ∧ bandHigh band ≤ f.base.high ∧
      cost f s d t q < piLower * f.base.totalMass :=
  (of_decide_eq_true profile_check) ⟨s, by omega⟩ ⟨d, by omega⟩
    ⟨t, by omega⟩ ⟨q, by omega⟩ band hweighted hscalar

end DiskCovering.N27.Lower.B15.K10.Classification.OneDeepFifteenTen
