module

public import DiskCovering.N27.Upper.CoverFacts
public import DiskCovering.N27.Upper.MetricBounds
public import DiskCovering.N27.Upper.ContactOrbits

@[expose] public section

set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

namespace DiskCovering.N27.Upper.MetricFacts
open Geometry.Basic (cross)
open Geometry.Rod (orient)
noncomputable section
open DiskCovering.N27.Upper.Configuration Root.Chart Geometry.Rod.MeshCertificate

theorem mesh_valid {z : Root.Vector} (hz : Root.InBox z) :
    ∀ s ∈ steps, s.Valid (vertices z) := by
  intro s hs
  simp only [steps,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨Circuit.orientation_0 hz, Circuit.orientation_1 hz, Circuit.orientation_2 hz, Circuit.orientation_3 hz⟩
  · exact ⟨Circuit.orientation_4 hz, Circuit.orientation_3 hz, Circuit.orientation_5 hz, Circuit.orientation_6 hz⟩
  · exact ⟨Circuit.orientation_7 hz, Circuit.orientation_6 hz, Circuit.orientation_8 hz, Circuit.orientation_9 hz⟩
  · exact ⟨Circuit.orientation_10 hz, Circuit.orientation_9 hz, Circuit.orientation_11 hz, Circuit.orientation_12 hz⟩
  · exact ⟨Circuit.orientation_13 hz, Circuit.orientation_14 hz, Circuit.orientation_15 hz, Circuit.orientation_16 hz⟩
  · exact ⟨Circuit.orientation_17 hz, Circuit.orientation_18 hz, Circuit.orientation_19 hz, Circuit.orientation_20 hz⟩
  · exact ⟨Circuit.orientation_21 hz, Circuit.orientation_22 hz, Circuit.orientation_23 hz, Circuit.orientation_24 hz⟩
  · exact ⟨Circuit.orientation_25 hz, Circuit.orientation_24 hz, Circuit.orientation_26 hz, Circuit.orientation_27 hz⟩
  · exact ⟨Circuit.orientation_28 hz, Circuit.orientation_27 hz, Circuit.orientation_29 hz, Circuit.orientation_30 hz⟩
  · exact ⟨Circuit.orientation_31 hz, Circuit.orientation_30 hz, Circuit.orientation_32 hz, Circuit.orientation_33 hz⟩
  · exact ⟨Circuit.orientation_34 hz, Circuit.orientation_35 hz, Circuit.orientation_36 hz, Circuit.orientation_37 hz⟩
  · exact ⟨Circuit.orientation_38 hz, Circuit.orientation_39 hz, Circuit.orientation_40 hz, Circuit.orientation_41 hz⟩
  · exact ⟨Circuit.orientation_29 hz, Circuit.orientation_41 hz, Circuit.orientation_42 hz, Circuit.orientation_43 hz⟩
  · exact ⟨Circuit.orientation_32 hz, Circuit.orientation_43 hz, Circuit.orientation_44 hz, Circuit.orientation_45 hz⟩
  · exact ⟨Circuit.orientation_33 hz, Circuit.orientation_45 hz, Circuit.orientation_46 hz, Circuit.orientation_47 hz⟩
  · exact ⟨Circuit.orientation_48 hz, Circuit.orientation_47 hz, Circuit.orientation_49 hz, Circuit.orientation_50 hz⟩
  · exact ⟨Circuit.orientation_51 hz, Circuit.orientation_39 hz, Circuit.orientation_52 hz, Circuit.orientation_53 hz⟩
  · exact ⟨Circuit.orientation_54 hz, Circuit.orientation_53 hz, Circuit.orientation_55 hz, Circuit.orientation_56 hz⟩
  · exact ⟨Circuit.orientation_57 hz, Circuit.orientation_56 hz, Circuit.orientation_58 hz, Circuit.orientation_59 hz⟩
  · exact ⟨Circuit.orientation_60 hz, Circuit.orientation_61 hz, Circuit.orientation_62 hz, Circuit.orientation_63 hz⟩
  · exact ⟨Circuit.orientation_40 hz, Circuit.orientation_63 hz, Circuit.orientation_64 hz, Circuit.orientation_65 hz⟩
  · exact ⟨Circuit.orientation_66 hz, Circuit.orientation_62 hz, Circuit.orientation_67 hz, Circuit.orientation_68 hz⟩
  · exact ⟨Circuit.orientation_69 hz, Circuit.orientation_67 hz, Circuit.orientation_70 hz, Circuit.orientation_71 hz⟩
  · exact ⟨Circuit.orientation_72 hz, Circuit.orientation_70 hz, Circuit.orientation_73 hz, Circuit.orientation_74 hz⟩
  · exact ⟨Circuit.orientation_75 hz, Circuit.orientation_61 hz, Circuit.orientation_76 hz, Circuit.orientation_77 hz⟩
  · exact ⟨Circuit.orientation_78 hz, Circuit.orientation_76 hz, Circuit.orientation_79 hz, Circuit.orientation_80 hz⟩
  · exact ⟨Circuit.orientation_81 hz, Circuit.orientation_82 hz, Circuit.orientation_83 hz, Circuit.orientation_84 hz⟩
  · exact ⟨Circuit.orientation_85 hz, Circuit.orientation_83 hz, Circuit.orientation_86 hz, Circuit.orientation_87 hz⟩
  · exact ⟨Circuit.orientation_74 hz, Circuit.orientation_84 hz, Circuit.orientation_88 hz, Circuit.orientation_89 hz⟩
  · exact ⟨Circuit.orientation_71 hz, Circuit.orientation_89 hz, Circuit.orientation_90 hz, Circuit.orientation_91 hz⟩
  · exact ⟨Circuit.orientation_68 hz, Circuit.orientation_91 hz, Circuit.orientation_92 hz, Circuit.orientation_93 hz⟩
  · exact ⟨Circuit.orientation_94 hz, Circuit.orientation_95 hz, Circuit.orientation_96 hz, Circuit.orientation_97 hz⟩
  · exact ⟨Circuit.orientation_98 hz, Circuit.orientation_97 hz, Circuit.orientation_99 hz, Circuit.orientation_100 hz⟩
  · exact ⟨Circuit.orientation_86 hz, Circuit.orientation_99 hz, Circuit.orientation_101 hz, Circuit.orientation_102 hz⟩
  · exact ⟨Circuit.orientation_87 hz, Circuit.orientation_102 hz, Circuit.orientation_103 hz, Circuit.orientation_104 hz⟩
  · exact ⟨Circuit.orientation_105 hz, Circuit.orientation_95 hz, Circuit.orientation_106 hz, Circuit.orientation_107 hz⟩
  · exact ⟨Circuit.orientation_108 hz, Circuit.orientation_106 hz, Circuit.orientation_109 hz, Circuit.orientation_110 hz⟩
  · exact ⟨Circuit.orientation_111 hz, Circuit.orientation_112 hz, Circuit.orientation_113 hz, Circuit.orientation_114 hz⟩
  · exact ⟨Circuit.orientation_115 hz, Circuit.orientation_112 hz, Circuit.orientation_116 hz, Circuit.orientation_117 hz⟩
  · exact ⟨Circuit.orientation_118 hz, Circuit.orientation_116 hz, Circuit.orientation_119 hz, Circuit.orientation_120 hz⟩
  · exact ⟨Circuit.orientation_107 hz, Circuit.orientation_114 hz, Circuit.orientation_121 hz, Circuit.orientation_122 hz⟩
  · exact ⟨Circuit.orientation_96 hz, Circuit.orientation_122 hz, Circuit.orientation_123 hz, Circuit.orientation_124 hz⟩
  · exact ⟨Circuit.orientation_101 hz, Circuit.orientation_124 hz, Circuit.orientation_125 hz, Circuit.orientation_126 hz⟩
  · exact ⟨Circuit.orientation_127 hz, Circuit.orientation_128 hz, Circuit.orientation_129 hz, Circuit.orientation_130 hz⟩
  · exact ⟨Circuit.orientation_131 hz, Circuit.orientation_130 hz, Circuit.orientation_132 hz, Circuit.orientation_133 hz⟩
  · exact ⟨Circuit.orientation_121 hz, Circuit.orientation_132 hz, Circuit.orientation_134 hz, Circuit.orientation_135 hz⟩
  · exact ⟨Circuit.orientation_123 hz, Circuit.orientation_135 hz, Circuit.orientation_136 hz, Circuit.orientation_137 hz⟩
  · exact ⟨Circuit.orientation_138 hz, Circuit.orientation_133 hz, Circuit.orientation_139 hz, Circuit.orientation_140 hz⟩
  · exact ⟨Circuit.orientation_141 hz, Circuit.orientation_139 hz, Circuit.orientation_142 hz, Circuit.orientation_143 hz⟩
  · exact ⟨Circuit.orientation_144 hz, Circuit.orientation_145 hz, Circuit.orientation_146 hz, Circuit.orientation_147 hz⟩
  · exact ⟨Circuit.orientation_148 hz, Circuit.orientation_146 hz, Circuit.orientation_149 hz, Circuit.orientation_150 hz⟩
  · exact ⟨Circuit.orientation_151 hz, Circuit.orientation_147 hz, Circuit.orientation_152 hz, Circuit.orientation_153 hz⟩
  · exact ⟨Circuit.orientation_154 hz, Circuit.orientation_145 hz, Circuit.orientation_155 hz, Circuit.orientation_156 hz⟩
  · exact ⟨Circuit.orientation_157 hz, Circuit.orientation_158 hz, Circuit.orientation_159 hz, Circuit.orientation_160 hz⟩
  · exact ⟨Circuit.orientation_161 hz, Circuit.orientation_158 hz, Circuit.orientation_162 hz, Circuit.orientation_163 hz⟩
  · exact ⟨Circuit.orientation_156 hz, Circuit.orientation_160 hz, Circuit.orientation_164 hz, Circuit.orientation_165 hz⟩
  · exact ⟨Circuit.orientation_149 hz, Circuit.orientation_165 hz, Circuit.orientation_166 hz, Circuit.orientation_167 hz⟩
  · exact ⟨Circuit.orientation_168 hz, Circuit.orientation_159 hz, Circuit.orientation_169 hz, Circuit.orientation_170 hz⟩
  · exact ⟨Circuit.orientation_171 hz, Circuit.orientation_172 hz, Circuit.orientation_173 hz, Circuit.orientation_174 hz⟩
  · exact ⟨Circuit.orientation_170 hz, Circuit.orientation_174 hz, Circuit.orientation_175 hz, Circuit.orientation_176 hz⟩
  · exact ⟨Circuit.orientation_164 hz, Circuit.orientation_176 hz, Circuit.orientation_177 hz, Circuit.orientation_178 hz⟩
  · exact ⟨Circuit.orientation_179 hz, Circuit.orientation_180 hz, Circuit.orientation_181 hz, Circuit.orientation_182 hz⟩
  · exact ⟨Circuit.orientation_140 hz, Circuit.orientation_182 hz, Circuit.orientation_183 hz, Circuit.orientation_184 hz⟩
  · exact ⟨Circuit.orientation_185 hz, Circuit.orientation_180 hz, Circuit.orientation_186 hz, Circuit.orientation_187 hz⟩
  · exact ⟨Circuit.orientation_188 hz, Circuit.orientation_187 hz, Circuit.orientation_189 hz, Circuit.orientation_190 hz⟩
  · exact ⟨Circuit.orientation_191 hz, Circuit.orientation_184 hz, Circuit.orientation_192 hz, Circuit.orientation_193 hz⟩
  · exact ⟨Circuit.orientation_194 hz, Circuit.orientation_195 hz, Circuit.orientation_196 hz, Circuit.orientation_197 hz⟩
  · exact ⟨Circuit.orientation_186 hz, Circuit.orientation_197 hz, Circuit.orientation_198 hz, Circuit.orientation_199 hz⟩
  · exact ⟨Circuit.orientation_200 hz, Circuit.orientation_196 hz, Circuit.orientation_201 hz, Circuit.orientation_202 hz⟩
  · exact ⟨Circuit.orientation_203 hz, Circuit.orientation_204 hz, Circuit.orientation_205 hz, Circuit.orientation_206 hz⟩
  · exact ⟨Circuit.orientation_207 hz, Circuit.orientation_206 hz, Circuit.orientation_208 hz, Circuit.orientation_209 hz⟩
  · exact ⟨Circuit.orientation_210 hz, Circuit.orientation_204 hz, Circuit.orientation_211 hz, Circuit.orientation_212 hz⟩
  · exact ⟨Circuit.orientation_213 hz, Circuit.orientation_205 hz, Circuit.orientation_214 hz, Circuit.orientation_215 hz⟩
  · exact ⟨Circuit.orientation_216 hz, Circuit.orientation_217 hz, Circuit.orientation_218 hz, Circuit.orientation_219 hz⟩
  · exact ⟨Circuit.orientation_220 hz, Circuit.orientation_219 hz, Circuit.orientation_221 hz, Circuit.orientation_222 hz⟩
  · exact ⟨Circuit.orientation_223 hz, Circuit.orientation_224 hz, Circuit.orientation_225 hz, Circuit.orientation_226 hz⟩
  · exact ⟨Circuit.orientation_227 hz, Circuit.orientation_226 hz, Circuit.orientation_228 hz, Circuit.orientation_229 hz⟩
  · exact ⟨Circuit.orientation_230 hz, Circuit.orientation_229 hz, Circuit.orientation_231 hz, Circuit.orientation_232 hz⟩
  · exact ⟨Circuit.orientation_233 hz, Circuit.orientation_234 hz, Circuit.orientation_235 hz, Circuit.orientation_236 hz⟩
  · exact ⟨Circuit.orientation_65 hz, Circuit.orientation_236 hz, Circuit.orientation_237 hz, Circuit.orientation_238 hz⟩
  · exact ⟨Circuit.orientation_239 hz, Circuit.orientation_237 hz, Circuit.orientation_240 hz, Circuit.orientation_241 hz⟩
  · exact ⟨Circuit.orientation_242 hz, Circuit.orientation_234 hz, Circuit.orientation_243 hz, Circuit.orientation_244 hz⟩
  · exact ⟨Circuit.orientation_245 hz, Circuit.orientation_244 hz, Circuit.orientation_246 hz, Circuit.orientation_247 hz⟩
  · exact ⟨Circuit.orientation_248 hz, Circuit.orientation_249 hz, Circuit.orientation_250 hz, Circuit.orientation_251 hz⟩
  · exact ⟨Circuit.orientation_247 hz, Circuit.orientation_251 hz, Circuit.orientation_252 hz, Circuit.orientation_253 hz⟩
  · exact ⟨Circuit.orientation_254 hz, Circuit.orientation_249 hz, Circuit.orientation_255 hz, Circuit.orientation_256 hz⟩
  · exact ⟨Circuit.orientation_257 hz, Circuit.orientation_255 hz, Circuit.orientation_258 hz, Circuit.orientation_259 hz⟩
  · exact ⟨Circuit.orientation_260 hz, Circuit.orientation_261 hz, Circuit.orientation_262 hz, Circuit.orientation_263 hz⟩
  · exact ⟨Circuit.orientation_264 hz, Circuit.orientation_263 hz, Circuit.orientation_265 hz, Circuit.orientation_266 hz⟩
  · exact ⟨Circuit.orientation_267 hz, Circuit.orientation_266 hz, Circuit.orientation_268 hz, Circuit.orientation_269 hz⟩
  · exact ⟨Circuit.orientation_270 hz, Circuit.orientation_271 hz, Circuit.orientation_272 hz, Circuit.orientation_273 hz⟩
  · exact ⟨Circuit.orientation_274 hz, Circuit.orientation_273 hz, Circuit.orientation_275 hz, Circuit.orientation_276 hz⟩
  · exact ⟨Circuit.orientation_277 hz, Circuit.orientation_271 hz, Circuit.orientation_278 hz, Circuit.orientation_279 hz⟩
  · exact ⟨Circuit.orientation_280 hz, Circuit.orientation_281 hz, Circuit.orientation_282 hz, Circuit.orientation_283 hz⟩
  · exact ⟨Circuit.orientation_284 hz, Circuit.orientation_283 hz, Circuit.orientation_285 hz, Circuit.orientation_286 hz⟩
  · exact ⟨Circuit.orientation_287 hz, Circuit.orientation_286 hz, Circuit.orientation_288 hz, Circuit.orientation_289 hz⟩
  · exact ⟨Circuit.orientation_290 hz, Circuit.orientation_291 hz, Circuit.orientation_292 hz, Circuit.orientation_293 hz⟩
  · exact ⟨Circuit.orientation_126 hz, Circuit.orientation_293 hz, Circuit.orientation_294 hz, Circuit.orientation_295 hz⟩
  · exact ⟨Circuit.orientation_296 hz, Circuit.orientation_294 hz, Circuit.orientation_297 hz, Circuit.orientation_298 hz⟩
  · exact ⟨Circuit.orientation_299 hz, Circuit.orientation_291 hz, Circuit.orientation_300 hz, Circuit.orientation_301 hz⟩
  · exact ⟨Circuit.orientation_302 hz, Circuit.orientation_301 hz, Circuit.orientation_303 hz, Circuit.orientation_304 hz⟩
  · exact ⟨Circuit.orientation_305 hz, Circuit.orientation_306 hz, Circuit.orientation_307 hz, Circuit.orientation_308 hz⟩
  · exact ⟨Circuit.orientation_304 hz, Circuit.orientation_308 hz, Circuit.orientation_309 hz, Circuit.orientation_310 hz⟩
  · exact ⟨Circuit.orientation_311 hz, Circuit.orientation_306 hz, Circuit.orientation_312 hz, Circuit.orientation_313 hz⟩
  · exact ⟨Circuit.orientation_314 hz, Circuit.orientation_312 hz, Circuit.orientation_315 hz, Circuit.orientation_316 hz⟩
  · exact ⟨Circuit.orientation_317 hz, Circuit.orientation_318 hz, Circuit.orientation_319 hz, Circuit.orientation_320 hz⟩
  · exact ⟨Circuit.orientation_321 hz, Circuit.orientation_320 hz, Circuit.orientation_322 hz, Circuit.orientation_323 hz⟩
  · exact ⟨Circuit.orientation_324 hz, Circuit.orientation_323 hz, Circuit.orientation_325 hz, Circuit.orientation_326 hz⟩
  · exact ⟨Circuit.orientation_327 hz, Circuit.orientation_328 hz, Circuit.orientation_329 hz, Circuit.orientation_330 hz⟩
  · exact ⟨Circuit.orientation_331 hz, Circuit.orientation_330 hz, Circuit.orientation_332 hz, Circuit.orientation_333 hz⟩
  · exact ⟨Circuit.orientation_334 hz, Circuit.orientation_328 hz, Circuit.orientation_335 hz, Circuit.orientation_336 hz⟩
  · exact ⟨Circuit.orientation_337 hz, Circuit.orientation_338 hz, Circuit.orientation_339 hz, Circuit.orientation_340 hz⟩
  · exact ⟨Circuit.orientation_341 hz, Circuit.orientation_340 hz, Circuit.orientation_342 hz, Circuit.orientation_343 hz⟩
  · exact ⟨Circuit.orientation_344 hz, Circuit.orientation_343 hz, Circuit.orientation_345 hz, Circuit.orientation_346 hz⟩
  · exact ⟨Circuit.orientation_347 hz, Circuit.orientation_348 hz, Circuit.orientation_349 hz, Circuit.orientation_350 hz⟩
  · exact ⟨Circuit.orientation_167 hz, Circuit.orientation_350 hz, Circuit.orientation_351 hz, Circuit.orientation_352 hz⟩
  · exact ⟨Circuit.orientation_353 hz, Circuit.orientation_351 hz, Circuit.orientation_354 hz, Circuit.orientation_355 hz⟩
  · exact ⟨Circuit.orientation_356 hz, Circuit.orientation_348 hz, Circuit.orientation_357 hz, Circuit.orientation_358 hz⟩
  · exact ⟨Circuit.orientation_359 hz, Circuit.orientation_358 hz, Circuit.orientation_360 hz, Circuit.orientation_361 hz⟩
  · exact ⟨Circuit.orientation_362 hz, Circuit.orientation_363 hz, Circuit.orientation_364 hz, Circuit.orientation_365 hz⟩
  · exact ⟨Circuit.orientation_361 hz, Circuit.orientation_365 hz, Circuit.orientation_366 hz, Circuit.orientation_367 hz⟩
  · exact ⟨Circuit.orientation_368 hz, Circuit.orientation_363 hz, Circuit.orientation_369 hz, Circuit.orientation_370 hz⟩
  · exact ⟨Circuit.orientation_371 hz, Circuit.orientation_369 hz, Circuit.orientation_372 hz, Circuit.orientation_373 hz⟩
  · exact ⟨Circuit.orientation_374 hz, Circuit.orientation_375 hz, Circuit.orientation_376 hz, Circuit.orientation_377 hz⟩
  · exact ⟨Circuit.orientation_378 hz, Circuit.orientation_377 hz, Circuit.orientation_379 hz, Circuit.orientation_380 hz⟩
  · exact ⟨Circuit.orientation_381 hz, Circuit.orientation_375 hz, Circuit.orientation_382 hz, Circuit.orientation_383 hz⟩
  · exact ⟨Circuit.orientation_384 hz, Circuit.orientation_380 hz, Circuit.orientation_385 hz, Circuit.orientation_386 hz⟩

theorem fan_positive {z : Root.Vector} (hz : Root.InBox z) (i : Fin 13) :
    0 < orient (anchorsAt z 0) (anchorsAt z (fanA i)) (anchorsAt z (fanB i)) := by
  fin_cases i
  · exact Circuit.orientation_387 hz
  · exact Circuit.orientation_388 hz
  · exact Circuit.orientation_389 hz
  · exact Circuit.orientation_390 hz
  · exact Circuit.orientation_391 hz
  · exact Circuit.orientation_392 hz
  · exact Circuit.orientation_393 hz
  · exact Circuit.orientation_394 hz
  · exact Circuit.orientation_395 hz
  · exact Circuit.orientation_396 hz
  · exact Circuit.orientation_397 hz
  · exact Circuit.orientation_398 hz
  · exact Circuit.orientation_399 hz

theorem arc_positive {z : Root.Vector} (hz : Root.InBox z) (i : Fin 15) :
    0 < cross (anchorsAt z i) (anchorsAt z (next i)) := by
  fin_cases i
  · exact Circuit.arc_0 hz
  · exact Circuit.arc_1 hz
  · exact Circuit.arc_2 hz
  · exact Circuit.arc_3 hz
  · exact Circuit.arc_4 hz
  · exact Circuit.arc_5 hz
  · exact Circuit.arc_6 hz
  · exact Circuit.arc_7 hz
  · exact Circuit.arc_8 hz
  · exact Circuit.arc_9 hz
  · exact Circuit.arc_10 hz
  · exact Circuit.arc_11 hz
  · exact Circuit.arc_12 hz
  · exact Circuit.arc_13 hz
  · exact Circuit.arc_14 hz

theorem center_contacts {z : Root.Vector} (hz : Root.IsRoot z) (k : Fin 37) (j : Fin 3) :
    sqDist (witnessesAt z k) (centersAt z (centerIndices k j)) ≤ (z 4)^2 := by
  rw [witnessesAt,centersAt,sqDist_toPlane]
  change weightedDist (weightedWitnesses z k) (weightedCenters z (centerIndices k j)) ≤ _
  fin_cases k
  · fin_cases j
    · exact Circuit.inactive_0_0 hz.1
    · exact Circuit.inactive_0_1 hz.1
    · exact Circuit.inactive_0_2 hz.1
  · exact (active_contacts_1 hz j).le
  · exact (active_contacts_2 hz j).le
  · exact (active_contacts_3 hz j).le
  · exact (active_contacts_4 hz j).le
  · fin_cases j
    · exact Circuit.inactive_5_0 hz.1
    · exact Circuit.inactive_5_1 hz.1
    · exact Circuit.inactive_5_2 hz.1
  · fin_cases j
    · exact Circuit.inactive_6_0 hz.1
    · exact Circuit.inactive_6_1 hz.1
    · exact Circuit.inactive_6_2 hz.1
  · exact (active_contacts_7 hz j).le
  · exact (active_contacts_8 hz j).le
  · fin_cases j
    · exact Circuit.inactive_9_0 hz.1
    · exact Circuit.inactive_9_1 hz.1
    · exact Circuit.inactive_9_2 hz.1
  · exact (active_contacts_10 hz j).le
  · exact (active_contacts_11 hz j).le
  · exact (active_contacts_12 hz j).le
  · fin_cases j
    · exact Circuit.inactive_13_0 hz.1
    · exact Circuit.inactive_13_1 hz.1
    · exact Circuit.inactive_13_2 hz.1
  · fin_cases j
    · exact Circuit.inactive_14_0 hz.1
    · exact Circuit.inactive_14_1 hz.1
    · exact Circuit.inactive_14_2 hz.1
  · exact (active_contacts_15 hz j).le
  · exact (active_contacts_16 hz j).le
  · fin_cases j
    · exact Circuit.inactive_17_0 hz.1
    · exact Circuit.inactive_17_1 hz.1
    · exact Circuit.inactive_17_2 hz.1
  · exact (active_contacts_18 hz j).le
  · exact (active_contacts_19 hz j).le
  · exact (active_contacts_20 hz j).le
  · fin_cases j
    · exact Circuit.inactive_21_0 hz.1
    · exact Circuit.inactive_21_1 hz.1
    · exact Circuit.inactive_21_2 hz.1
  · fin_cases j
    · exact Circuit.inactive_22_0 hz.1
    · exact Circuit.inactive_22_1 hz.1
    · exact Circuit.inactive_22_2 hz.1
  · exact (active_contacts_23 hz j).le
  · fin_cases j
    · exact Circuit.inactive_24_0 hz.1
    · exact Circuit.inactive_24_1 hz.1
    · exact Circuit.inactive_24_2 hz.1
  · exact (active_contacts_25 hz j).le
  · exact (active_contacts_26 hz j).le
  · fin_cases j
    · exact Circuit.inactive_27_0 hz.1
    · exact Circuit.inactive_27_1 hz.1
    · exact Circuit.inactive_27_2 hz.1
  · exact (active_contacts_28 hz j).le
  · fin_cases j
    · exact Circuit.inactive_29_0 hz.1
    · exact Circuit.inactive_29_1 hz.1
    · exact Circuit.inactive_29_2 hz.1
  · exact (active_contacts_30 hz j).le
  · fin_cases j
    · exact Circuit.inactive_31_0 hz.1
    · exact Circuit.inactive_31_1 hz.1
    · exact Circuit.inactive_31_2 hz.1
  · exact (active_contacts_32 hz j).le
  · fin_cases j
    · exact Circuit.inactive_33_0 hz.1
    · exact Circuit.inactive_33_1 hz.1
    · exact Circuit.inactive_33_2 hz.1
  · fin_cases j
    · exact Circuit.inactive_34_0 hz.1
    · exact Circuit.inactive_34_1 hz.1
    · exact Circuit.inactive_34_2 hz.1
  · exact (active_contacts_35 hz j).le
  · fin_cases j
    · exact Circuit.inactive_36_0 hz.1
    · exact Circuit.inactive_36_1 hz.1
    · exact Circuit.inactive_36_2 hz.1

theorem of_root {z : Root.Vector} (hz : Root.IsRoot z) : CoverFacts z :=
  ⟨mesh_valid hz.1, fan_positive hz.1, arc_positive hz.1, center_contacts hz⟩

end
end DiskCovering.N27.Upper.MetricFacts
