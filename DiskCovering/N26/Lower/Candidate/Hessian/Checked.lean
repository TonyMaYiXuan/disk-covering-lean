module

public import DiskCovering.N26.Lower.Candidate.Hessian.Blocks.Block000
meta import DiskCovering.N26.Lower.Candidate.Hessian.Blocks.Block000

@[expose] public section

namespace DiskCovering.N26.Candidate.Hessian

abbrev actual := Block000.packet

/-- Each chunk computes its own matrices from the single decoded frequency packet. -/
theorem actual_blocks (k : Fin 61) :
    checkBlock actual (k.val*64) (min 64 (3878-k.val*64)) = true := by
  fin_cases k
  · exact Block001.checked
  · exact Block002.checked
  · exact Block003.checked
  · exact Block004.checked
  · exact Block005.checked
  · exact Block006.checked
  · exact Block007.checked
  · exact Block008.checked
  · exact Block009.checked
  · exact Block010.checked
  · exact Block011.checked
  · exact Block012.checked
  · exact Block013.checked
  · exact Block014.checked
  · exact Block015.checked
  · exact Block016.checked
  · exact Block017.checked
  · exact Block018.checked
  · exact Block019.checked
  · exact Block020.checked
  · exact Block021.checked
  · exact Block022.checked
  · exact Block023.checked
  · exact Block024.checked
  · exact Block025.checked
  · exact Block026.checked
  · exact Block027.checked
  · exact Block028.checked
  · exact Block029.checked
  · exact Block030.checked
  · exact Block031.checked
  · exact Block032.checked
  · exact Block033.checked
  · exact Block034.checked
  · exact Block035.checked
  · exact Block036.checked
  · exact Block037.checked
  · exact Block038.checked
  · exact Block039.checked
  · exact Block040.checked
  · exact Block041.checked
  · exact Block042.checked
  · exact Block043.checked
  · exact Block044.checked
  · exact Block045.checked
  · exact Block046.checked
  · exact Block047.checked
  · exact Block048.checked
  · exact Block049.checked
  · exact Block050.checked
  · exact Block051.checked
  · exact Block052.checked
  · exact Block053.checked
  · exact Block054.checked
  · exact Block055.checked
  · exact Block056.checked
  · exact Block057.checked
  · exact Block058.checked
  · exact Block059.checked
  · exact Block060.checked
  · exact Block061.checked

def parts := (List.finRange 61).map fun k =>
  (jobs.drop (k.val*64)).take (min 64 (3878-k.val*64))

theorem parts_complete : parts.flatten = jobs := by native_decide

theorem actual_job (j : Job) (hj : j ∈ jobs) :
    ((rationalEntries (jobMatrix actual j)).map ((↑) : ℚ → ℝ)).PosDef := by
  rw [← parts_complete] at hj
  obtain ⟨part, hpart, hmem⟩ := List.mem_flatten.mp hj
  obtain ⟨k, _, hk⟩ := List.mem_map.mp hpart
  subst part
  exact block_sound actual (actual_blocks k) j hmem

end DiskCovering.N26.Candidate.Hessian
