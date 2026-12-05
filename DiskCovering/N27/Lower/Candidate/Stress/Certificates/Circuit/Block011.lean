module

public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Block010

@[expose] public section

namespace DiskCovering.N27.Upper.StressChart.Circuit

noncomputable def v260 (z : Root.Vector) : ℝ := v258 z + v259 z

noncomputable def v261 (z : Root.Vector) : ℝ := -(v260 z)

noncomputable def v262 (z : Root.Vector) : ℝ := v133 z + v261 z

noncomputable def v263 (z : Root.Vector) : ℝ := v262 z * v55 z

noncomputable def v264 (z : Root.Vector) : ℝ := v133 z + v260 z

noncomputable def v265 (z : Root.Vector) : ℝ := v264 z * v55 z

noncomputable def v266 (z : Root.Vector) : ℝ := v265 z * v55 z

noncomputable def v267 (z : Root.Vector) : ℝ := -(v266 z)

noncomputable def v268 (z : Root.Vector) : ℝ := v53 z * v267 z

noncomputable def v269 (z : Root.Vector) : ℝ := v263 z + v268 z

noncomputable def v270 (z : Root.Vector) : ℝ := v255 z + v269 z

noncomputable def v271 (z : Root.Vector) : ℝ := -(v270 z)

noncomputable def v272 (z : Root.Vector) : ℝ := v252 z + v271 z

noncomputable def v273 (z : Root.Vector) : ℝ := v4 z * v272 z

noncomputable def v274 (z : Root.Vector) : ℝ := v214 z + v273 z

noncomputable def v275 (z : Root.Vector) : ℝ := v213 z + v274 z

noncomputable def v276 (z : Root.Vector) : ℝ := v133 z * v17 z

noncomputable def v277 (z : Root.Vector) : ℝ := v133 z + v133 z

noncomputable def v278 (z : Root.Vector) : ℝ := v0 z * v277 z

noncomputable def v279 (z : Root.Vector) : ℝ := v276 z + v278 z

noncomputable def v280 (z : Root.Vector) : ℝ := v279 z * v19 z

noncomputable def v281 (z : Root.Vector) : ℝ := v133 z * v0 z

noncomputable def v282 (z : Root.Vector) : ℝ := v0 z * v133 z

noncomputable def v283 (z : Root.Vector) : ℝ := v281 z + v282 z

end DiskCovering.N27.Upper.StressChart.Circuit
