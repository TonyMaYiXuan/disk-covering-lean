module

public import DiskCovering.N27.Lower.B14.Area14.Prefix10
public import DiskCovering.N27.Lower.B14.Area14.Prefix11
public import DiskCovering.N27.Lower.B14.Area14.Prefix12
public import DiskCovering.N27.Lower.B14.Area14.RingReframe

@[expose] public section

namespace DiskCovering.N27.Classification.Area14

theorem all_ring_excluded (w : List Nat)
    (hk : w.length = 10 ∨ w.length = 11 ∨ w.length = 12)
    (ht : w.sum = 14) (hd : ∀ d ∈ w, d ≤ 2) {s : ℝ} {z : Nat → Point}
    (hs : 0 ≤ s) (hU : s ≤ upperRadius) (r : Ring w s z) : False := by
  have checked : recognized w = true := by
    rcases hk with h|h|h
    · exact coverage_of_prefixes 10 (by decide) prefixes_10 w h ht hd
    · exact coverage_of_prefixes 11 (by decide) prefixes_11 w h ht hd
    · exact coverage_of_prefixes 12 (by decide) prefixes_12 w h ht hd
  obtain ⟨_,hm,hf⟩ := recognized_sound w checked
  exact excludes_ring (excluded_of_word hm) hs hU (reframe_ring w (chooseCut w) hf r)

end DiskCovering.N27.Classification.Area14
