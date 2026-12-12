module

public import DiskCovering.N27.Lower.Candidate.Stress.Bundle00

@[expose] public section

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Upper.StressChart

noncomputable def v0 (z : Root.Vector) : ℝ := z 0

noncomputable def v1 (z : Root.Vector) : ℝ := z 1

noncomputable def v2 (z : Root.Vector) : ℝ := z 2

noncomputable def v3 (z : Root.Vector) : ℝ := z 3

noncomputable def v4 (z : Root.Vector) : ℝ := z 4

noncomputable def v5 (z : Root.Vector) : ℝ := z 5

noncomputable def v6 (z : Root.Vector) : ℝ := z 6

noncomputable def v7 (z : Root.Vector) : ℝ := z 7

noncomputable def v8 (z : Root.Vector) : ℝ := v0 z * v0 z

noncomputable def v9 (z : Root.Vector) : ℝ := v8 z + v0 z

noncomputable def v10 (_z : Root.Vector) : ℝ := ((1 : ℚ) : ℝ)

noncomputable def v11 (z : Root.Vector) : ℝ := v9 z + v10 z

noncomputable def v12 (_z : Root.Vector) : ℝ := ((3 : ℚ) : ℝ)

noncomputable def v13 (z : Root.Vector) : ℝ := v12 z * v1 z

noncomputable def v14 (z : Root.Vector) : ℝ := v13 z * v1 z

noncomputable def v15 (z : Root.Vector) : ℝ := v10 z + v14 z

noncomputable def v16 (_z : Root.Vector) : ℝ := ((2 : ℚ) : ℝ)

noncomputable def v17 (z : Root.Vector) : ℝ := v0 z + v16 z

noncomputable def v18 (z : Root.Vector) : ℝ := v0 z * v17 z

noncomputable def v19 (z : Root.Vector) : ℝ := (v11 z)⁻¹

noncomputable def v20 (z : Root.Vector) : ℝ := v18 z * v19 z

noncomputable def v21 (z : Root.Vector) : ℝ := v17 z * v19 z

noncomputable def v22 (z : Root.Vector) : ℝ := -(v20 z)

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Upper.StressChart
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Upper.StressChart

noncomputable def v23 (z : Root.Vector) : ℝ := v10 z + v22 z

noncomputable def v24 (z : Root.Vector) : ℝ := (v16 z)⁻¹

noncomputable def v25 (z : Root.Vector) : ℝ := v23 z * v24 z

noncomputable def v26 (z : Root.Vector) : ℝ := -(v14 z)

noncomputable def v27 (z : Root.Vector) : ℝ := v10 z + v26 z

noncomputable def v28 (z : Root.Vector) : ℝ := (v15 z)⁻¹

noncomputable def v29 (z : Root.Vector) : ℝ := v27 z * v28 z

noncomputable def v30 (z : Root.Vector) : ℝ := v25 z + v29 z

noncomputable def v31 (z : Root.Vector) : ℝ := -(v10 z)

noncomputable def v32 (z : Root.Vector) : ℝ := v20 z + v31 z

noncomputable def v33 (z : Root.Vector) : ℝ := v32 z * v24 z

noncomputable def v34 (z : Root.Vector) : ℝ := v16 z * v1 z

noncomputable def v35 (z : Root.Vector) : ℝ := v34 z * v28 z

noncomputable def v36 (z : Root.Vector) : ℝ := v33 z + v35 z

noncomputable def v37 (z : Root.Vector) : ℝ := -(v30 z)

noncomputable def v38 (z : Root.Vector) : ℝ := v22 z + v37 z

noncomputable def v39 (z : Root.Vector) : ℝ := v12 z * v36 z

noncomputable def v40 (z : Root.Vector) : ℝ := v38 z + v39 z

noncomputable def v41 (z : Root.Vector) : ℝ := v12 z * v3 z

noncomputable def v42 (z : Root.Vector) : ℝ := v41 z * v3 z

noncomputable def v43 (z : Root.Vector) : ℝ := -(v42 z)

noncomputable def v44 (z : Root.Vector) : ℝ := v10 z + v43 z

noncomputable def v45 (z : Root.Vector) : ℝ := v10 z + v42 z

noncomputable def v46 (z : Root.Vector) : ℝ := (v45 z)⁻¹

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Upper.StressChart
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Upper.StressChart

noncomputable def v47 (z : Root.Vector) : ℝ := v44 z * v46 z

noncomputable def v48 (z : Root.Vector) : ℝ := v16 z * v3 z

noncomputable def v49 (z : Root.Vector) : ℝ := v48 z * v46 z

noncomputable def v50 (z : Root.Vector) : ℝ := v12 z * v2 z

noncomputable def v51 (z : Root.Vector) : ℝ := v50 z * v2 z

noncomputable def v52 (z : Root.Vector) : ℝ := -(v51 z)

noncomputable def v53 (z : Root.Vector) : ℝ := v10 z + v52 z

noncomputable def v54 (z : Root.Vector) : ℝ := v10 z + v51 z

noncomputable def v55 (z : Root.Vector) : ℝ := (v54 z)⁻¹

noncomputable def v56 (z : Root.Vector) : ℝ := v53 z * v55 z

noncomputable def v57 (z : Root.Vector) : ℝ := v16 z * v2 z

noncomputable def v58 (z : Root.Vector) : ℝ := v57 z * v55 z

noncomputable def v59 (z : Root.Vector) : ℝ := v21 z + v56 z

noncomputable def v60 (z : Root.Vector) : ℝ := v4 z * v47 z

noncomputable def v61 (z : Root.Vector) : ℝ := v10 z + v60 z

noncomputable def v62 (z : Root.Vector) : ℝ := v4 z * v49 z

noncomputable def v63 (z : Root.Vector) : ℝ := v61 z * v61 z

noncomputable def v64 (z : Root.Vector) : ℝ := v12 z * v62 z

noncomputable def v65 (z : Root.Vector) : ℝ := v64 z * v62 z

noncomputable def v66 (z : Root.Vector) : ℝ := v63 z + v65 z

noncomputable def v67 (z : Root.Vector) : ℝ := v16 z * v61 z

noncomputable def v68 (z : Root.Vector) : ℝ := v67 z * v61 z

noncomputable def v69 (z : Root.Vector) : ℝ := (v66 z)⁻¹

noncomputable def v70 (z : Root.Vector) : ℝ := v68 z * v69 z

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Upper.StressChart
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Upper.StressChart

noncomputable def v71 (z : Root.Vector) : ℝ := v70 z + v31 z

noncomputable def v72 (z : Root.Vector) : ℝ := v67 z * v62 z

noncomputable def v73 (z : Root.Vector) : ℝ := v72 z * v69 z

noncomputable def v74 (z : Root.Vector) : ℝ := -(v59 z)

noncomputable def v75 (z : Root.Vector) : ℝ := v30 z + v74 z

noncomputable def v76 (z : Root.Vector) : ℝ := v4 z * v75 z

noncomputable def v77 (z : Root.Vector) : ℝ := v71 z + v76 z

noncomputable def v78 (z : Root.Vector) : ℝ := -(v73 z)

noncomputable def v79 (z : Root.Vector) : ℝ := -(v36 z)

noncomputable def v80 (z : Root.Vector) : ℝ := v58 z + v79 z

noncomputable def v81 (z : Root.Vector) : ℝ := v4 z * v80 z

noncomputable def v82 (z : Root.Vector) : ℝ := v78 z + v81 z

noncomputable def v83 (z : Root.Vector) : ℝ := v4 z * v40 z

noncomputable def v84 (z : Root.Vector) : ℝ := v4 z * v20 z

noncomputable def v85 (z : Root.Vector) : ℝ := v4 z * v30 z

noncomputable def v86 (z : Root.Vector) : ℝ := v4 z * v36 z

noncomputable def v87 (z : Root.Vector) : ℝ := v4 z * v21 z

noncomputable def v88 (z : Root.Vector) : ℝ := v77 z * v71 z

noncomputable def v89 (z : Root.Vector) : ℝ := v12 z * v82 z

noncomputable def v90 (z : Root.Vector) : ℝ := v89 z * v78 z

noncomputable def v91 (z : Root.Vector) : ℝ := v88 z + v90 z

noncomputable def v92 (z : Root.Vector) : ℝ := v16 z * v91 z

noncomputable def v93 (z : Root.Vector) : ℝ := v77 z * v77 z

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Upper.StressChart
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Upper.StressChart

noncomputable def v94 (z : Root.Vector) : ℝ := v89 z * v82 z

noncomputable def v95 (z : Root.Vector) : ℝ := v93 z + v94 z

noncomputable def v96 (z : Root.Vector) : ℝ := (v95 z)⁻¹

noncomputable def v97 (z : Root.Vector) : ℝ := v92 z * v96 z

noncomputable def v98 (z : Root.Vector) : ℝ := v97 z * v77 z

noncomputable def v99 (z : Root.Vector) : ℝ := -(v71 z)

noncomputable def v100 (z : Root.Vector) : ℝ := v98 z + v99 z

noncomputable def v101 (z : Root.Vector) : ℝ := v97 z * v82 z

noncomputable def v102 (z : Root.Vector) : ℝ := -(v78 z)

noncomputable def v103 (z : Root.Vector) : ℝ := v101 z + v102 z

noncomputable def v104 (z : Root.Vector) : ℝ := v66 z * v95 z

noncomputable def v105 (z : Root.Vector) : ℝ := -(v40 z)

noncomputable def v106 (z : Root.Vector) : ℝ := v105 z * v24 z

noncomputable def v107 (z : Root.Vector) : ℝ := v4 z * v4 z

noncomputable def v108 (z : Root.Vector) : ℝ := v40 z * v40 z

noncomputable def v109 (z : Root.Vector) : ℝ := v108 z + v31 z

noncomputable def v110 (z : Root.Vector) : ℝ := v107 z * v109 z

noncomputable def v111 (z : Root.Vector) : ℝ := v10 z + v110 z

noncomputable def v112 (z : Root.Vector) : ℝ := v16 z * v4 z

noncomputable def v113 (z : Root.Vector) : ℝ := v106 z * v71 z

noncomputable def v114 (z : Root.Vector) : ℝ := v12 z * v106 z

noncomputable def v115 (z : Root.Vector) : ℝ := v114 z * v78 z

noncomputable def v116 (z : Root.Vector) : ℝ := v113 z + v115 z

noncomputable def v117 (z : Root.Vector) : ℝ := v112 z * v116 z

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Upper.StressChart
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Upper.StressChart

noncomputable def v118 (z : Root.Vector) : ℝ := v111 z + v117 z

noncomputable def v119 (z : Root.Vector) : ℝ := v66 z * v118 z

noncomputable def v120 (z : Root.Vector) : ℝ := v61 z + v85 z

noncomputable def v121 (z : Root.Vector) : ℝ := v4 z * v59 z

noncomputable def v122 (z : Root.Vector) : ℝ := -(v121 z)

noncomputable def v123 (z : Root.Vector) : ℝ := v120 z + v122 z

noncomputable def v124 (z : Root.Vector) : ℝ := v62 z + v86 z

noncomputable def v125 (z : Root.Vector) : ℝ := v4 z * v58 z

noncomputable def v126 (z : Root.Vector) : ℝ := -(v125 z)

noncomputable def v127 (z : Root.Vector) : ℝ := v124 z + v126 z

noncomputable def v128 (z : Root.Vector) : ℝ := v83 z + v4 z

noncomputable def v129 (z : Root.Vector) : ℝ := -(v4 z)

noncomputable def v130 (z : Root.Vector) : ℝ := v87 z + v129 z

noncomputable def v131 (z : Root.Vector) : ℝ := -(v84 z)

noncomputable def v132 (z : Root.Vector) : ℝ := v4 z + v131 z

noncomputable def v133 (_z : Root.Vector) : ℝ := ((0 : ℚ) : ℝ)

noncomputable def v134 (z : Root.Vector) : ℝ := v133 z * v47 z

noncomputable def v135 (z : Root.Vector) : ℝ := v133 z * v3 z

noncomputable def v136 (z : Root.Vector) : ℝ := v12 z * v133 z

noncomputable def v137 (z : Root.Vector) : ℝ := v135 z + v136 z

noncomputable def v138 (z : Root.Vector) : ℝ := v137 z * v3 z

noncomputable def v139 (z : Root.Vector) : ℝ := v41 z * v133 z

noncomputable def v140 (z : Root.Vector) : ℝ := v138 z + v139 z

noncomputable def v141 (z : Root.Vector) : ℝ := -(v140 z)

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Upper.StressChart
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Upper.StressChart

noncomputable def v142 (z : Root.Vector) : ℝ := v133 z + v141 z

noncomputable def v143 (z : Root.Vector) : ℝ := v142 z * v46 z

noncomputable def v144 (z : Root.Vector) : ℝ := v133 z + v140 z

noncomputable def v145 (z : Root.Vector) : ℝ := v144 z * v46 z

noncomputable def v146 (z : Root.Vector) : ℝ := v145 z * v46 z

noncomputable def v147 (z : Root.Vector) : ℝ := -(v146 z)

noncomputable def v148 (z : Root.Vector) : ℝ := v44 z * v147 z

noncomputable def v149 (z : Root.Vector) : ℝ := v143 z + v148 z

noncomputable def v150 (z : Root.Vector) : ℝ := v4 z * v149 z

noncomputable def v151 (z : Root.Vector) : ℝ := v134 z + v150 z

noncomputable def v152 (z : Root.Vector) : ℝ := v133 z + v151 z

noncomputable def v153 (z : Root.Vector) : ℝ := v12 z * v10 z

noncomputable def v154 (z : Root.Vector) : ℝ := v135 z + v153 z

noncomputable def v155 (z : Root.Vector) : ℝ := v154 z * v3 z

noncomputable def v156 (z : Root.Vector) : ℝ := v41 z * v10 z

noncomputable def v157 (z : Root.Vector) : ℝ := v155 z + v156 z

noncomputable def v158 (z : Root.Vector) : ℝ := -(v157 z)

noncomputable def v159 (z : Root.Vector) : ℝ := v133 z + v158 z

noncomputable def v160 (z : Root.Vector) : ℝ := v159 z * v46 z

noncomputable def v161 (z : Root.Vector) : ℝ := v133 z + v157 z

noncomputable def v162 (z : Root.Vector) : ℝ := v161 z * v46 z

noncomputable def v163 (z : Root.Vector) : ℝ := v162 z * v46 z

noncomputable def v164 (z : Root.Vector) : ℝ := -(v163 z)

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Upper.StressChart
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Upper.StressChart

noncomputable def v165 (z : Root.Vector) : ℝ := v44 z * v164 z

noncomputable def v166 (z : Root.Vector) : ℝ := v160 z + v165 z

noncomputable def v167 (z : Root.Vector) : ℝ := v4 z * v166 z

noncomputable def v168 (z : Root.Vector) : ℝ := v134 z + v167 z

noncomputable def v169 (z : Root.Vector) : ℝ := v133 z + v168 z

noncomputable def v170 (z : Root.Vector) : ℝ := v10 z * v47 z

noncomputable def v171 (z : Root.Vector) : ℝ := v170 z + v150 z

noncomputable def v172 (z : Root.Vector) : ℝ := v133 z + v171 z

noncomputable def v173 (z : Root.Vector) : ℝ := v133 z * v49 z

noncomputable def v174 (z : Root.Vector) : ℝ := v16 z * v133 z

noncomputable def v175 (z : Root.Vector) : ℝ := v135 z + v174 z

noncomputable def v176 (z : Root.Vector) : ℝ := v175 z * v46 z

noncomputable def v177 (z : Root.Vector) : ℝ := v48 z * v147 z

noncomputable def v178 (z : Root.Vector) : ℝ := v176 z + v177 z

noncomputable def v179 (z : Root.Vector) : ℝ := v4 z * v178 z

noncomputable def v180 (z : Root.Vector) : ℝ := v173 z + v179 z

noncomputable def v181 (z : Root.Vector) : ℝ := v16 z * v10 z

noncomputable def v182 (z : Root.Vector) : ℝ := v135 z + v181 z

noncomputable def v183 (z : Root.Vector) : ℝ := v182 z * v46 z

noncomputable def v184 (z : Root.Vector) : ℝ := v48 z * v164 z

noncomputable def v185 (z : Root.Vector) : ℝ := v183 z + v184 z

noncomputable def v186 (z : Root.Vector) : ℝ := v4 z * v185 z

noncomputable def v187 (z : Root.Vector) : ℝ := v173 z + v186 z

noncomputable def v188 (z : Root.Vector) : ℝ := v10 z * v49 z

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Upper.StressChart
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Upper.StressChart

noncomputable def v189 (z : Root.Vector) : ℝ := v188 z + v179 z

noncomputable def v190 (z : Root.Vector) : ℝ := v133 z * v61 z

noncomputable def v191 (z : Root.Vector) : ℝ := v16 z * v152 z

noncomputable def v192 (z : Root.Vector) : ℝ := v190 z + v191 z

noncomputable def v193 (z : Root.Vector) : ℝ := v192 z * v61 z

noncomputable def v194 (z : Root.Vector) : ℝ := v67 z * v152 z

noncomputable def v195 (z : Root.Vector) : ℝ := v193 z + v194 z

noncomputable def v196 (z : Root.Vector) : ℝ := v195 z * v69 z

noncomputable def v197 (z : Root.Vector) : ℝ := v152 z * v61 z

noncomputable def v198 (z : Root.Vector) : ℝ := v61 z * v152 z

noncomputable def v199 (z : Root.Vector) : ℝ := v197 z + v198 z

noncomputable def v200 (z : Root.Vector) : ℝ := v133 z * v62 z

noncomputable def v201 (z : Root.Vector) : ℝ := v12 z * v180 z

noncomputable def v202 (z : Root.Vector) : ℝ := v200 z + v201 z

noncomputable def v203 (z : Root.Vector) : ℝ := v202 z * v62 z

noncomputable def v204 (z : Root.Vector) : ℝ := v64 z * v180 z

noncomputable def v205 (z : Root.Vector) : ℝ := v203 z + v204 z

noncomputable def v206 (z : Root.Vector) : ℝ := v199 z + v205 z

noncomputable def v207 (z : Root.Vector) : ℝ := v206 z * v69 z

noncomputable def v208 (z : Root.Vector) : ℝ := v207 z * v69 z

noncomputable def v209 (z : Root.Vector) : ℝ := -(v208 z)

noncomputable def v210 (z : Root.Vector) : ℝ := v68 z * v209 z

noncomputable def v211 (z : Root.Vector) : ℝ := v196 z + v210 z

noncomputable def v212 (z : Root.Vector) : ℝ := -(v133 z)

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Upper.StressChart
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Upper.StressChart

noncomputable def v213 (z : Root.Vector) : ℝ := v211 z + v212 z

noncomputable def v214 (z : Root.Vector) : ℝ := v133 z * v75 z

noncomputable def v215 (z : Root.Vector) : ℝ := v10 z * v17 z

noncomputable def v216 (z : Root.Vector) : ℝ := v10 z + v133 z

noncomputable def v217 (z : Root.Vector) : ℝ := v0 z * v216 z

noncomputable def v218 (z : Root.Vector) : ℝ := v215 z + v217 z

noncomputable def v219 (z : Root.Vector) : ℝ := v218 z * v19 z

noncomputable def v220 (z : Root.Vector) : ℝ := v10 z * v0 z

noncomputable def v221 (z : Root.Vector) : ℝ := v0 z * v10 z

noncomputable def v222 (z : Root.Vector) : ℝ := v220 z + v221 z

noncomputable def v223 (z : Root.Vector) : ℝ := v222 z + v10 z

noncomputable def v224 (z : Root.Vector) : ℝ := v223 z + v133 z

noncomputable def v225 (z : Root.Vector) : ℝ := v224 z * v19 z

noncomputable def v226 (z : Root.Vector) : ℝ := v225 z * v19 z

noncomputable def v227 (z : Root.Vector) : ℝ := -(v226 z)

noncomputable def v228 (z : Root.Vector) : ℝ := v18 z * v227 z

noncomputable def v229 (z : Root.Vector) : ℝ := v219 z + v228 z

noncomputable def v230 (z : Root.Vector) : ℝ := -(v229 z)

noncomputable def v231 (z : Root.Vector) : ℝ := v133 z + v230 z

noncomputable def v232 (z : Root.Vector) : ℝ := v231 z * v24 z

noncomputable def v233 (z : Root.Vector) : ℝ := v133 z * v24 z

noncomputable def v234 (z : Root.Vector) : ℝ := v233 z * v24 z

noncomputable def v235 (z : Root.Vector) : ℝ := -(v234 z)

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Upper.StressChart
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Upper.StressChart

noncomputable def v236 (z : Root.Vector) : ℝ := v23 z * v235 z

noncomputable def v237 (z : Root.Vector) : ℝ := v232 z + v236 z

noncomputable def v238 (z : Root.Vector) : ℝ := v133 z * v1 z

noncomputable def v239 (z : Root.Vector) : ℝ := v238 z + v136 z

noncomputable def v240 (z : Root.Vector) : ℝ := v239 z * v1 z

noncomputable def v241 (z : Root.Vector) : ℝ := v13 z * v133 z

noncomputable def v242 (z : Root.Vector) : ℝ := v240 z + v241 z

noncomputable def v243 (z : Root.Vector) : ℝ := -(v242 z)

noncomputable def v244 (z : Root.Vector) : ℝ := v133 z + v243 z

noncomputable def v245 (z : Root.Vector) : ℝ := v244 z * v28 z

noncomputable def v246 (z : Root.Vector) : ℝ := v133 z + v242 z

noncomputable def v247 (z : Root.Vector) : ℝ := v246 z * v28 z

noncomputable def v248 (z : Root.Vector) : ℝ := v247 z * v28 z

noncomputable def v249 (z : Root.Vector) : ℝ := -(v248 z)

noncomputable def v250 (z : Root.Vector) : ℝ := v27 z * v249 z

noncomputable def v251 (z : Root.Vector) : ℝ := v245 z + v250 z

noncomputable def v252 (z : Root.Vector) : ℝ := v237 z + v251 z

noncomputable def v253 (z : Root.Vector) : ℝ := v216 z * v19 z

noncomputable def v254 (z : Root.Vector) : ℝ := v17 z * v227 z

noncomputable def v255 (z : Root.Vector) : ℝ := v253 z + v254 z

noncomputable def v256 (z : Root.Vector) : ℝ := v133 z * v2 z

noncomputable def v257 (z : Root.Vector) : ℝ := v256 z + v136 z

noncomputable def v258 (z : Root.Vector) : ℝ := v257 z * v2 z

noncomputable def v259 (z : Root.Vector) : ℝ := v50 z * v133 z

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Upper.StressChart
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Upper.StressChart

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

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Upper.StressChart
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Upper.StressChart

noncomputable def v284 (z : Root.Vector) : ℝ := v283 z + v133 z

noncomputable def v285 (z : Root.Vector) : ℝ := v284 z + v133 z

noncomputable def v286 (z : Root.Vector) : ℝ := v285 z * v19 z

noncomputable def v287 (z : Root.Vector) : ℝ := v286 z * v19 z

noncomputable def v288 (z : Root.Vector) : ℝ := -(v287 z)

noncomputable def v289 (z : Root.Vector) : ℝ := v18 z * v288 z

noncomputable def v290 (z : Root.Vector) : ℝ := v280 z + v289 z

noncomputable def v291 (z : Root.Vector) : ℝ := -(v290 z)

noncomputable def v292 (z : Root.Vector) : ℝ := v133 z + v291 z

noncomputable def v293 (z : Root.Vector) : ℝ := v292 z * v24 z

noncomputable def v294 (z : Root.Vector) : ℝ := v293 z + v236 z

noncomputable def v295 (z : Root.Vector) : ℝ := v238 z + v153 z

noncomputable def v296 (z : Root.Vector) : ℝ := v295 z * v1 z

noncomputable def v297 (z : Root.Vector) : ℝ := v13 z * v10 z

noncomputable def v298 (z : Root.Vector) : ℝ := v296 z + v297 z

noncomputable def v299 (z : Root.Vector) : ℝ := -(v298 z)

noncomputable def v300 (z : Root.Vector) : ℝ := v133 z + v299 z

noncomputable def v301 (z : Root.Vector) : ℝ := v300 z * v28 z

noncomputable def v302 (z : Root.Vector) : ℝ := v133 z + v298 z

noncomputable def v303 (z : Root.Vector) : ℝ := v302 z * v28 z

noncomputable def v304 (z : Root.Vector) : ℝ := v303 z * v28 z

noncomputable def v305 (z : Root.Vector) : ℝ := -(v304 z)

noncomputable def v306 (z : Root.Vector) : ℝ := v27 z * v305 z

noncomputable def v307 (z : Root.Vector) : ℝ := v301 z + v306 z

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Upper.StressChart
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Upper.StressChart

noncomputable def v308 (z : Root.Vector) : ℝ := v294 z + v307 z

noncomputable def v309 (z : Root.Vector) : ℝ := v277 z * v19 z

noncomputable def v310 (z : Root.Vector) : ℝ := v17 z * v288 z

noncomputable def v311 (z : Root.Vector) : ℝ := v309 z + v310 z

noncomputable def v312 (z : Root.Vector) : ℝ := v311 z + v269 z

noncomputable def v313 (z : Root.Vector) : ℝ := -(v312 z)

noncomputable def v314 (z : Root.Vector) : ℝ := v308 z + v313 z

noncomputable def v315 (z : Root.Vector) : ℝ := v4 z * v314 z

noncomputable def v316 (z : Root.Vector) : ℝ := v214 z + v315 z

noncomputable def v317 (z : Root.Vector) : ℝ := v213 z + v316 z

noncomputable def v318 (z : Root.Vector) : ℝ := v294 z + v251 z

noncomputable def v319 (z : Root.Vector) : ℝ := v256 z + v153 z

noncomputable def v320 (z : Root.Vector) : ℝ := v319 z * v2 z

noncomputable def v321 (z : Root.Vector) : ℝ := v50 z * v10 z

noncomputable def v322 (z : Root.Vector) : ℝ := v320 z + v321 z

noncomputable def v323 (z : Root.Vector) : ℝ := -(v322 z)

noncomputable def v324 (z : Root.Vector) : ℝ := v133 z + v323 z

noncomputable def v325 (z : Root.Vector) : ℝ := v324 z * v55 z

noncomputable def v326 (z : Root.Vector) : ℝ := v133 z + v322 z

noncomputable def v327 (z : Root.Vector) : ℝ := v326 z * v55 z

noncomputable def v328 (z : Root.Vector) : ℝ := v327 z * v55 z

noncomputable def v329 (z : Root.Vector) : ℝ := -(v328 z)

noncomputable def v330 (z : Root.Vector) : ℝ := v53 z * v329 z

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Upper.StressChart
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Upper.StressChart

noncomputable def v331 (z : Root.Vector) : ℝ := v325 z + v330 z

noncomputable def v332 (z : Root.Vector) : ℝ := v311 z + v331 z

noncomputable def v333 (z : Root.Vector) : ℝ := -(v332 z)

noncomputable def v334 (z : Root.Vector) : ℝ := v318 z + v333 z

noncomputable def v335 (z : Root.Vector) : ℝ := v4 z * v334 z

noncomputable def v336 (z : Root.Vector) : ℝ := v214 z + v335 z

noncomputable def v337 (z : Root.Vector) : ℝ := v213 z + v336 z

noncomputable def v338 (z : Root.Vector) : ℝ := v16 z * v169 z

noncomputable def v339 (z : Root.Vector) : ℝ := v190 z + v338 z

noncomputable def v340 (z : Root.Vector) : ℝ := v339 z * v61 z

noncomputable def v341 (z : Root.Vector) : ℝ := v67 z * v169 z

noncomputable def v342 (z : Root.Vector) : ℝ := v340 z + v341 z

noncomputable def v343 (z : Root.Vector) : ℝ := v342 z * v69 z

noncomputable def v344 (z : Root.Vector) : ℝ := v169 z * v61 z

noncomputable def v345 (z : Root.Vector) : ℝ := v61 z * v169 z

noncomputable def v346 (z : Root.Vector) : ℝ := v344 z + v345 z

noncomputable def v347 (z : Root.Vector) : ℝ := v12 z * v187 z

noncomputable def v348 (z : Root.Vector) : ℝ := v200 z + v347 z

noncomputable def v349 (z : Root.Vector) : ℝ := v348 z * v62 z

noncomputable def v350 (z : Root.Vector) : ℝ := v64 z * v187 z

noncomputable def v351 (z : Root.Vector) : ℝ := v349 z + v350 z

noncomputable def v352 (z : Root.Vector) : ℝ := v346 z + v351 z

noncomputable def v353 (z : Root.Vector) : ℝ := v352 z * v69 z

noncomputable def v354 (z : Root.Vector) : ℝ := v353 z * v69 z

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Upper.StressChart
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Upper.StressChart

noncomputable def v355 (z : Root.Vector) : ℝ := -(v354 z)

noncomputable def v356 (z : Root.Vector) : ℝ := v68 z * v355 z

noncomputable def v357 (z : Root.Vector) : ℝ := v343 z + v356 z

noncomputable def v358 (z : Root.Vector) : ℝ := v357 z + v212 z

noncomputable def v359 (z : Root.Vector) : ℝ := v318 z + v313 z

noncomputable def v360 (z : Root.Vector) : ℝ := v4 z * v359 z

noncomputable def v361 (z : Root.Vector) : ℝ := v214 z + v360 z

noncomputable def v362 (z : Root.Vector) : ℝ := v358 z + v361 z

noncomputable def v363 (z : Root.Vector) : ℝ := v16 z * v172 z

noncomputable def v364 (z : Root.Vector) : ℝ := v190 z + v363 z

noncomputable def v365 (z : Root.Vector) : ℝ := v364 z * v61 z

noncomputable def v366 (z : Root.Vector) : ℝ := v67 z * v172 z

noncomputable def v367 (z : Root.Vector) : ℝ := v365 z + v366 z

noncomputable def v368 (z : Root.Vector) : ℝ := v367 z * v69 z

noncomputable def v369 (z : Root.Vector) : ℝ := v172 z * v61 z

noncomputable def v370 (z : Root.Vector) : ℝ := v61 z * v172 z

noncomputable def v371 (z : Root.Vector) : ℝ := v369 z + v370 z

noncomputable def v372 (z : Root.Vector) : ℝ := v12 z * v189 z

noncomputable def v373 (z : Root.Vector) : ℝ := v200 z + v372 z

noncomputable def v374 (z : Root.Vector) : ℝ := v373 z * v62 z

noncomputable def v375 (z : Root.Vector) : ℝ := v64 z * v189 z

noncomputable def v376 (z : Root.Vector) : ℝ := v374 z + v375 z

noncomputable def v377 (z : Root.Vector) : ℝ := v371 z + v376 z

noncomputable def v378 (z : Root.Vector) : ℝ := v377 z * v69 z

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Upper.StressChart
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Upper.StressChart

noncomputable def v379 (z : Root.Vector) : ℝ := v378 z * v69 z

noncomputable def v380 (z : Root.Vector) : ℝ := -(v379 z)

noncomputable def v381 (z : Root.Vector) : ℝ := v68 z * v380 z

noncomputable def v382 (z : Root.Vector) : ℝ := v368 z + v381 z

noncomputable def v383 (z : Root.Vector) : ℝ := v382 z + v212 z

noncomputable def v384 (z : Root.Vector) : ℝ := v10 z * v75 z

noncomputable def v385 (z : Root.Vector) : ℝ := v384 z + v360 z

noncomputable def v386 (z : Root.Vector) : ℝ := v383 z + v385 z

noncomputable def v387 (z : Root.Vector) : ℝ := v192 z * v62 z

noncomputable def v388 (z : Root.Vector) : ℝ := v67 z * v180 z

noncomputable def v389 (z : Root.Vector) : ℝ := v387 z + v388 z

noncomputable def v390 (z : Root.Vector) : ℝ := v389 z * v69 z

noncomputable def v391 (z : Root.Vector) : ℝ := v72 z * v209 z

noncomputable def v392 (z : Root.Vector) : ℝ := v390 z + v391 z

noncomputable def v393 (z : Root.Vector) : ℝ := -(v392 z)

noncomputable def v394 (z : Root.Vector) : ℝ := v133 z * v80 z

noncomputable def v395 (z : Root.Vector) : ℝ := v256 z + v174 z

noncomputable def v396 (z : Root.Vector) : ℝ := v395 z * v55 z

noncomputable def v397 (z : Root.Vector) : ℝ := v57 z * v267 z

noncomputable def v398 (z : Root.Vector) : ℝ := v396 z + v397 z

noncomputable def v399 (z : Root.Vector) : ℝ := v229 z + v212 z

noncomputable def v400 (z : Root.Vector) : ℝ := v399 z * v24 z

noncomputable def v401 (z : Root.Vector) : ℝ := v32 z * v235 z

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Upper.StressChart
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Upper.StressChart

noncomputable def v402 (z : Root.Vector) : ℝ := v400 z + v401 z

noncomputable def v403 (z : Root.Vector) : ℝ := v238 z + v174 z

noncomputable def v404 (z : Root.Vector) : ℝ := v403 z * v28 z

noncomputable def v405 (z : Root.Vector) : ℝ := v34 z * v249 z

noncomputable def v406 (z : Root.Vector) : ℝ := v404 z + v405 z

noncomputable def v407 (z : Root.Vector) : ℝ := v402 z + v406 z

noncomputable def v408 (z : Root.Vector) : ℝ := -(v407 z)

noncomputable def v409 (z : Root.Vector) : ℝ := v398 z + v408 z

noncomputable def v410 (z : Root.Vector) : ℝ := v4 z * v409 z

noncomputable def v411 (z : Root.Vector) : ℝ := v394 z + v410 z

noncomputable def v412 (z : Root.Vector) : ℝ := v393 z + v411 z

noncomputable def v413 (z : Root.Vector) : ℝ := v290 z + v212 z

noncomputable def v414 (z : Root.Vector) : ℝ := v413 z * v24 z

noncomputable def v415 (z : Root.Vector) : ℝ := v414 z + v401 z

noncomputable def v416 (z : Root.Vector) : ℝ := v238 z + v181 z

noncomputable def v417 (z : Root.Vector) : ℝ := v416 z * v28 z

noncomputable def v418 (z : Root.Vector) : ℝ := v34 z * v305 z

noncomputable def v419 (z : Root.Vector) : ℝ := v417 z + v418 z

noncomputable def v420 (z : Root.Vector) : ℝ := v415 z + v419 z

noncomputable def v421 (z : Root.Vector) : ℝ := -(v420 z)

noncomputable def v422 (z : Root.Vector) : ℝ := v398 z + v421 z

noncomputable def v423 (z : Root.Vector) : ℝ := v4 z * v422 z

noncomputable def v424 (z : Root.Vector) : ℝ := v394 z + v423 z

noncomputable def v425 (z : Root.Vector) : ℝ := v393 z + v424 z

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Upper.StressChart
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Upper.StressChart

noncomputable def v426 (z : Root.Vector) : ℝ := v256 z + v181 z

noncomputable def v427 (z : Root.Vector) : ℝ := v426 z * v55 z

noncomputable def v428 (z : Root.Vector) : ℝ := v57 z * v329 z

noncomputable def v429 (z : Root.Vector) : ℝ := v427 z + v428 z

noncomputable def v430 (z : Root.Vector) : ℝ := v415 z + v406 z

noncomputable def v431 (z : Root.Vector) : ℝ := -(v430 z)

noncomputable def v432 (z : Root.Vector) : ℝ := v429 z + v431 z

noncomputable def v433 (z : Root.Vector) : ℝ := v4 z * v432 z

noncomputable def v434 (z : Root.Vector) : ℝ := v394 z + v433 z

noncomputable def v435 (z : Root.Vector) : ℝ := v393 z + v434 z

noncomputable def v436 (z : Root.Vector) : ℝ := v339 z * v62 z

noncomputable def v437 (z : Root.Vector) : ℝ := v67 z * v187 z

noncomputable def v438 (z : Root.Vector) : ℝ := v436 z + v437 z

noncomputable def v439 (z : Root.Vector) : ℝ := v438 z * v69 z

noncomputable def v440 (z : Root.Vector) : ℝ := v72 z * v355 z

noncomputable def v441 (z : Root.Vector) : ℝ := v439 z + v440 z

noncomputable def v442 (z : Root.Vector) : ℝ := -(v441 z)

noncomputable def v443 (z : Root.Vector) : ℝ := v398 z + v431 z

noncomputable def v444 (z : Root.Vector) : ℝ := v4 z * v443 z

noncomputable def v445 (z : Root.Vector) : ℝ := v394 z + v444 z

noncomputable def v446 (z : Root.Vector) : ℝ := v442 z + v445 z

noncomputable def v447 (z : Root.Vector) : ℝ := v364 z * v62 z

noncomputable def v448 (z : Root.Vector) : ℝ := v67 z * v189 z

noncomputable def v449 (z : Root.Vector) : ℝ := v447 z + v448 z

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Upper.StressChart
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Upper.StressChart

noncomputable def v450 (z : Root.Vector) : ℝ := v449 z * v69 z

noncomputable def v451 (z : Root.Vector) : ℝ := v72 z * v380 z

noncomputable def v452 (z : Root.Vector) : ℝ := v450 z + v451 z

noncomputable def v453 (z : Root.Vector) : ℝ := -(v452 z)

noncomputable def v454 (z : Root.Vector) : ℝ := v10 z * v80 z

noncomputable def v455 (z : Root.Vector) : ℝ := v454 z + v444 z

noncomputable def v456 (z : Root.Vector) : ℝ := v453 z + v455 z

noncomputable def v457 (z : Root.Vector) : ℝ := v133 z * v40 z

noncomputable def v458 (z : Root.Vector) : ℝ := -(v252 z)

noncomputable def v459 (z : Root.Vector) : ℝ := v230 z + v458 z

noncomputable def v460 (z : Root.Vector) : ℝ := v133 z * v36 z

noncomputable def v461 (z : Root.Vector) : ℝ := v12 z * v407 z

noncomputable def v462 (z : Root.Vector) : ℝ := v460 z + v461 z

noncomputable def v463 (z : Root.Vector) : ℝ := v459 z + v462 z

noncomputable def v464 (z : Root.Vector) : ℝ := v4 z * v463 z

noncomputable def v465 (z : Root.Vector) : ℝ := v457 z + v464 z

noncomputable def v466 (z : Root.Vector) : ℝ := -(v308 z)

noncomputable def v467 (z : Root.Vector) : ℝ := v291 z + v466 z

noncomputable def v468 (z : Root.Vector) : ℝ := v12 z * v420 z

noncomputable def v469 (z : Root.Vector) : ℝ := v460 z + v468 z

noncomputable def v470 (z : Root.Vector) : ℝ := v467 z + v469 z

noncomputable def v471 (z : Root.Vector) : ℝ := v4 z * v470 z

noncomputable def v472 (z : Root.Vector) : ℝ := v457 z + v471 z

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Upper.StressChart
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Upper.StressChart

noncomputable def v473 (z : Root.Vector) : ℝ := -(v318 z)

noncomputable def v474 (z : Root.Vector) : ℝ := v291 z + v473 z

noncomputable def v475 (z : Root.Vector) : ℝ := v12 z * v430 z

noncomputable def v476 (z : Root.Vector) : ℝ := v460 z + v475 z

noncomputable def v477 (z : Root.Vector) : ℝ := v474 z + v476 z

noncomputable def v478 (z : Root.Vector) : ℝ := v4 z * v477 z

noncomputable def v479 (z : Root.Vector) : ℝ := v457 z + v478 z

noncomputable def v480 (z : Root.Vector) : ℝ := v10 z * v40 z

noncomputable def v481 (z : Root.Vector) : ℝ := v480 z + v478 z

noncomputable def v482 (z : Root.Vector) : ℝ := v133 z * v20 z

noncomputable def v483 (z : Root.Vector) : ℝ := v4 z * v229 z

noncomputable def v484 (z : Root.Vector) : ℝ := v482 z + v483 z

noncomputable def v485 (z : Root.Vector) : ℝ := v4 z * v290 z

noncomputable def v486 (z : Root.Vector) : ℝ := v482 z + v485 z

noncomputable def v487 (z : Root.Vector) : ℝ := v10 z * v20 z

noncomputable def v488 (z : Root.Vector) : ℝ := v487 z + v485 z

noncomputable def v489 (z : Root.Vector) : ℝ := v133 z * v30 z

noncomputable def v490 (z : Root.Vector) : ℝ := v4 z * v252 z

noncomputable def v491 (z : Root.Vector) : ℝ := v489 z + v490 z

noncomputable def v492 (z : Root.Vector) : ℝ := v4 z * v308 z

noncomputable def v493 (z : Root.Vector) : ℝ := v489 z + v492 z

noncomputable def v494 (z : Root.Vector) : ℝ := v4 z * v318 z

noncomputable def v495 (z : Root.Vector) : ℝ := v489 z + v494 z

noncomputable def v496 (z : Root.Vector) : ℝ := v10 z * v30 z

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Upper.StressChart
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Upper.StressChart

noncomputable def v497 (z : Root.Vector) : ℝ := v496 z + v494 z

noncomputable def v498 (z : Root.Vector) : ℝ := v4 z * v407 z

noncomputable def v499 (z : Root.Vector) : ℝ := v460 z + v498 z

noncomputable def v500 (z : Root.Vector) : ℝ := v4 z * v420 z

noncomputable def v501 (z : Root.Vector) : ℝ := v460 z + v500 z

noncomputable def v502 (z : Root.Vector) : ℝ := v4 z * v430 z

noncomputable def v503 (z : Root.Vector) : ℝ := v460 z + v502 z

noncomputable def v504 (z : Root.Vector) : ℝ := v10 z * v36 z

noncomputable def v505 (z : Root.Vector) : ℝ := v504 z + v502 z

noncomputable def v506 (z : Root.Vector) : ℝ := v133 z * v21 z

noncomputable def v507 (z : Root.Vector) : ℝ := v4 z * v255 z

noncomputable def v508 (z : Root.Vector) : ℝ := v506 z + v507 z

noncomputable def v509 (z : Root.Vector) : ℝ := v4 z * v311 z

noncomputable def v510 (z : Root.Vector) : ℝ := v506 z + v509 z

noncomputable def v511 (z : Root.Vector) : ℝ := v10 z * v21 z

noncomputable def v512 (z : Root.Vector) : ℝ := v511 z + v509 z

noncomputable def v513 (z : Root.Vector) : ℝ := v152 z + v491 z

noncomputable def v514 (z : Root.Vector) : ℝ := v133 z * v59 z

noncomputable def v515 (z : Root.Vector) : ℝ := v4 z * v270 z

noncomputable def v516 (z : Root.Vector) : ℝ := v514 z + v515 z

noncomputable def v517 (z : Root.Vector) : ℝ := -(v516 z)

noncomputable def v518 (z : Root.Vector) : ℝ := v513 z + v517 z

noncomputable def v519 (z : Root.Vector) : ℝ := v152 z + v493 z

noncomputable def v520 (z : Root.Vector) : ℝ := v4 z * v312 z

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Upper.StressChart
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Upper.StressChart

noncomputable def v521 (z : Root.Vector) : ℝ := v514 z + v520 z

noncomputable def v522 (z : Root.Vector) : ℝ := -(v521 z)

noncomputable def v523 (z : Root.Vector) : ℝ := v519 z + v522 z

noncomputable def v524 (z : Root.Vector) : ℝ := v152 z + v495 z

noncomputable def v525 (z : Root.Vector) : ℝ := v4 z * v332 z

noncomputable def v526 (z : Root.Vector) : ℝ := v514 z + v525 z

noncomputable def v527 (z : Root.Vector) : ℝ := -(v526 z)

noncomputable def v528 (z : Root.Vector) : ℝ := v524 z + v527 z

noncomputable def v529 (z : Root.Vector) : ℝ := v169 z + v495 z

noncomputable def v530 (z : Root.Vector) : ℝ := v529 z + v522 z

noncomputable def v531 (z : Root.Vector) : ℝ := v172 z + v497 z

noncomputable def v532 (z : Root.Vector) : ℝ := v10 z * v59 z

noncomputable def v533 (z : Root.Vector) : ℝ := v532 z + v520 z

noncomputable def v534 (z : Root.Vector) : ℝ := -(v533 z)

noncomputable def v535 (z : Root.Vector) : ℝ := v531 z + v534 z

noncomputable def v536 (z : Root.Vector) : ℝ := v180 z + v499 z

noncomputable def v537 (z : Root.Vector) : ℝ := v133 z * v58 z

noncomputable def v538 (z : Root.Vector) : ℝ := v4 z * v398 z

noncomputable def v539 (z : Root.Vector) : ℝ := v537 z + v538 z

noncomputable def v540 (z : Root.Vector) : ℝ := -(v539 z)

noncomputable def v541 (z : Root.Vector) : ℝ := v536 z + v540 z

noncomputable def v542 (z : Root.Vector) : ℝ := v180 z + v501 z

noncomputable def v543 (z : Root.Vector) : ℝ := v542 z + v540 z

noncomputable def v544 (z : Root.Vector) : ℝ := v180 z + v503 z

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Upper.StressChart
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Upper.StressChart

noncomputable def v545 (z : Root.Vector) : ℝ := v4 z * v429 z

noncomputable def v546 (z : Root.Vector) : ℝ := v537 z + v545 z

noncomputable def v547 (z : Root.Vector) : ℝ := -(v546 z)

noncomputable def v548 (z : Root.Vector) : ℝ := v544 z + v547 z

noncomputable def v549 (z : Root.Vector) : ℝ := v187 z + v503 z

noncomputable def v550 (z : Root.Vector) : ℝ := v549 z + v540 z

noncomputable def v551 (z : Root.Vector) : ℝ := v189 z + v505 z

noncomputable def v552 (z : Root.Vector) : ℝ := v10 z * v58 z

noncomputable def v553 (z : Root.Vector) : ℝ := v552 z + v538 z

noncomputable def v554 (z : Root.Vector) : ℝ := -(v553 z)

noncomputable def v555 (z : Root.Vector) : ℝ := v551 z + v554 z

noncomputable def v556 (z : Root.Vector) : ℝ := v465 z + v133 z

noncomputable def v557 (z : Root.Vector) : ℝ := v472 z + v133 z

noncomputable def v558 (z : Root.Vector) : ℝ := v479 z + v133 z

noncomputable def v559 (z : Root.Vector) : ℝ := v481 z + v10 z

noncomputable def v560 (z : Root.Vector) : ℝ := v508 z + v212 z

noncomputable def v561 (z : Root.Vector) : ℝ := v510 z + v212 z

noncomputable def v562 (z : Root.Vector) : ℝ := v512 z + v31 z

noncomputable def v563 (z : Root.Vector) : ℝ := -(v484 z)

noncomputable def v564 (z : Root.Vector) : ℝ := v133 z + v563 z

noncomputable def v565 (z : Root.Vector) : ℝ := -(v486 z)

noncomputable def v566 (z : Root.Vector) : ℝ := v133 z + v565 z

noncomputable def v567 (z : Root.Vector) : ℝ := -(v488 z)

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Upper.StressChart
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Upper.StressChart

noncomputable def v568 (z : Root.Vector) : ℝ := v10 z + v567 z

noncomputable def v569 (z : Root.Vector) : ℝ := v133 z * v91 z

noncomputable def v570 (z : Root.Vector) : ℝ := v275 z * v71 z

noncomputable def v571 (z : Root.Vector) : ℝ := v77 z * v213 z

noncomputable def v572 (z : Root.Vector) : ℝ := v570 z + v571 z

noncomputable def v573 (z : Root.Vector) : ℝ := v133 z * v82 z

noncomputable def v574 (z : Root.Vector) : ℝ := v12 z * v412 z

noncomputable def v575 (z : Root.Vector) : ℝ := v573 z + v574 z

noncomputable def v576 (z : Root.Vector) : ℝ := v575 z * v78 z

noncomputable def v577 (z : Root.Vector) : ℝ := v89 z * v393 z

noncomputable def v578 (z : Root.Vector) : ℝ := v576 z + v577 z

noncomputable def v579 (z : Root.Vector) : ℝ := v572 z + v578 z

noncomputable def v580 (z : Root.Vector) : ℝ := v16 z * v579 z

noncomputable def v581 (z : Root.Vector) : ℝ := v569 z + v580 z

noncomputable def v582 (z : Root.Vector) : ℝ := v581 z * v96 z

noncomputable def v583 (z : Root.Vector) : ℝ := v275 z * v77 z

noncomputable def v584 (z : Root.Vector) : ℝ := v77 z * v275 z

noncomputable def v585 (z : Root.Vector) : ℝ := v583 z + v584 z

noncomputable def v586 (z : Root.Vector) : ℝ := v575 z * v82 z

noncomputable def v587 (z : Root.Vector) : ℝ := v89 z * v412 z

noncomputable def v588 (z : Root.Vector) : ℝ := v586 z + v587 z

noncomputable def v589 (z : Root.Vector) : ℝ := v585 z + v588 z

noncomputable def v590 (z : Root.Vector) : ℝ := v589 z * v96 z

noncomputable def v591 (z : Root.Vector) : ℝ := v590 z * v96 z

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Upper.StressChart
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Upper.StressChart

noncomputable def v592 (z : Root.Vector) : ℝ := -(v591 z)

noncomputable def v593 (z : Root.Vector) : ℝ := v92 z * v592 z

noncomputable def v594 (z : Root.Vector) : ℝ := v582 z + v593 z

noncomputable def v595 (z : Root.Vector) : ℝ := v594 z * v77 z

noncomputable def v596 (z : Root.Vector) : ℝ := v97 z * v275 z

noncomputable def v597 (z : Root.Vector) : ℝ := v595 z + v596 z

noncomputable def v598 (z : Root.Vector) : ℝ := -(v213 z)

noncomputable def v599 (z : Root.Vector) : ℝ := v597 z + v598 z

noncomputable def v600 (z : Root.Vector) : ℝ := v317 z * v71 z

noncomputable def v601 (z : Root.Vector) : ℝ := v600 z + v571 z

noncomputable def v602 (z : Root.Vector) : ℝ := v12 z * v425 z

noncomputable def v603 (z : Root.Vector) : ℝ := v573 z + v602 z

noncomputable def v604 (z : Root.Vector) : ℝ := v603 z * v78 z

noncomputable def v605 (z : Root.Vector) : ℝ := v604 z + v577 z

noncomputable def v606 (z : Root.Vector) : ℝ := v601 z + v605 z

noncomputable def v607 (z : Root.Vector) : ℝ := v16 z * v606 z

noncomputable def v608 (z : Root.Vector) : ℝ := v569 z + v607 z

noncomputable def v609 (z : Root.Vector) : ℝ := v608 z * v96 z

noncomputable def v610 (z : Root.Vector) : ℝ := v317 z * v77 z

noncomputable def v611 (z : Root.Vector) : ℝ := v77 z * v317 z

noncomputable def v612 (z : Root.Vector) : ℝ := v610 z + v611 z

noncomputable def v613 (z : Root.Vector) : ℝ := v603 z * v82 z

noncomputable def v614 (z : Root.Vector) : ℝ := v89 z * v425 z

noncomputable def v615 (z : Root.Vector) : ℝ := v613 z + v614 z

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Upper.StressChart
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Upper.StressChart

noncomputable def v616 (z : Root.Vector) : ℝ := v612 z + v615 z

noncomputable def v617 (z : Root.Vector) : ℝ := v616 z * v96 z

noncomputable def v618 (z : Root.Vector) : ℝ := v617 z * v96 z

noncomputable def v619 (z : Root.Vector) : ℝ := -(v618 z)

noncomputable def v620 (z : Root.Vector) : ℝ := v92 z * v619 z

noncomputable def v621 (z : Root.Vector) : ℝ := v609 z + v620 z

noncomputable def v622 (z : Root.Vector) : ℝ := v621 z * v77 z

noncomputable def v623 (z : Root.Vector) : ℝ := v97 z * v317 z

noncomputable def v624 (z : Root.Vector) : ℝ := v622 z + v623 z

noncomputable def v625 (z : Root.Vector) : ℝ := v624 z + v598 z

noncomputable def v626 (z : Root.Vector) : ℝ := v337 z * v71 z

noncomputable def v627 (z : Root.Vector) : ℝ := v626 z + v571 z

noncomputable def v628 (z : Root.Vector) : ℝ := v12 z * v435 z

noncomputable def v629 (z : Root.Vector) : ℝ := v573 z + v628 z

noncomputable def v630 (z : Root.Vector) : ℝ := v629 z * v78 z

noncomputable def v631 (z : Root.Vector) : ℝ := v630 z + v577 z

noncomputable def v632 (z : Root.Vector) : ℝ := v627 z + v631 z

noncomputable def v633 (z : Root.Vector) : ℝ := v16 z * v632 z

noncomputable def v634 (z : Root.Vector) : ℝ := v569 z + v633 z

noncomputable def v635 (z : Root.Vector) : ℝ := v634 z * v96 z

noncomputable def v636 (z : Root.Vector) : ℝ := v337 z * v77 z

noncomputable def v637 (z : Root.Vector) : ℝ := v77 z * v337 z

noncomputable def v638 (z : Root.Vector) : ℝ := v636 z + v637 z

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Upper.StressChart
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Upper.StressChart

noncomputable def v639 (z : Root.Vector) : ℝ := v629 z * v82 z

noncomputable def v640 (z : Root.Vector) : ℝ := v89 z * v435 z

noncomputable def v641 (z : Root.Vector) : ℝ := v639 z + v640 z

noncomputable def v642 (z : Root.Vector) : ℝ := v638 z + v641 z

noncomputable def v643 (z : Root.Vector) : ℝ := v642 z * v96 z

noncomputable def v644 (z : Root.Vector) : ℝ := v643 z * v96 z

noncomputable def v645 (z : Root.Vector) : ℝ := -(v644 z)

noncomputable def v646 (z : Root.Vector) : ℝ := v92 z * v645 z

noncomputable def v647 (z : Root.Vector) : ℝ := v635 z + v646 z

noncomputable def v648 (z : Root.Vector) : ℝ := v647 z * v77 z

noncomputable def v649 (z : Root.Vector) : ℝ := v97 z * v337 z

noncomputable def v650 (z : Root.Vector) : ℝ := v648 z + v649 z

noncomputable def v651 (z : Root.Vector) : ℝ := v650 z + v598 z

noncomputable def v652 (z : Root.Vector) : ℝ := v362 z * v71 z

noncomputable def v653 (z : Root.Vector) : ℝ := v77 z * v358 z

noncomputable def v654 (z : Root.Vector) : ℝ := v652 z + v653 z

noncomputable def v655 (z : Root.Vector) : ℝ := v12 z * v446 z

noncomputable def v656 (z : Root.Vector) : ℝ := v573 z + v655 z

noncomputable def v657 (z : Root.Vector) : ℝ := v656 z * v78 z

noncomputable def v658 (z : Root.Vector) : ℝ := v89 z * v442 z

noncomputable def v659 (z : Root.Vector) : ℝ := v657 z + v658 z

noncomputable def v660 (z : Root.Vector) : ℝ := v654 z + v659 z

noncomputable def v661 (z : Root.Vector) : ℝ := v16 z * v660 z

noncomputable def v662 (z : Root.Vector) : ℝ := v569 z + v661 z

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Upper.StressChart
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Upper.StressChart

noncomputable def v663 (z : Root.Vector) : ℝ := v662 z * v96 z

noncomputable def v664 (z : Root.Vector) : ℝ := v362 z * v77 z

noncomputable def v665 (z : Root.Vector) : ℝ := v77 z * v362 z

noncomputable def v666 (z : Root.Vector) : ℝ := v664 z + v665 z

noncomputable def v667 (z : Root.Vector) : ℝ := v656 z * v82 z

noncomputable def v668 (z : Root.Vector) : ℝ := v89 z * v446 z

noncomputable def v669 (z : Root.Vector) : ℝ := v667 z + v668 z

noncomputable def v670 (z : Root.Vector) : ℝ := v666 z + v669 z

noncomputable def v671 (z : Root.Vector) : ℝ := v670 z * v96 z

noncomputable def v672 (z : Root.Vector) : ℝ := v671 z * v96 z

noncomputable def v673 (z : Root.Vector) : ℝ := -(v672 z)

noncomputable def v674 (z : Root.Vector) : ℝ := v92 z * v673 z

noncomputable def v675 (z : Root.Vector) : ℝ := v663 z + v674 z

noncomputable def v676 (z : Root.Vector) : ℝ := v675 z * v77 z

noncomputable def v677 (z : Root.Vector) : ℝ := v97 z * v362 z

noncomputable def v678 (z : Root.Vector) : ℝ := v676 z + v677 z

noncomputable def v679 (z : Root.Vector) : ℝ := -(v358 z)

noncomputable def v680 (z : Root.Vector) : ℝ := v678 z + v679 z

noncomputable def v681 (z : Root.Vector) : ℝ := v386 z * v71 z

noncomputable def v682 (z : Root.Vector) : ℝ := v77 z * v383 z

noncomputable def v683 (z : Root.Vector) : ℝ := v681 z + v682 z

noncomputable def v684 (z : Root.Vector) : ℝ := v12 z * v456 z

noncomputable def v685 (z : Root.Vector) : ℝ := v573 z + v684 z

noncomputable def v686 (z : Root.Vector) : ℝ := v685 z * v78 z

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Upper.StressChart
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Upper.StressChart

noncomputable def v687 (z : Root.Vector) : ℝ := v89 z * v453 z

noncomputable def v688 (z : Root.Vector) : ℝ := v686 z + v687 z

noncomputable def v689 (z : Root.Vector) : ℝ := v683 z + v688 z

noncomputable def v690 (z : Root.Vector) : ℝ := v16 z * v689 z

noncomputable def v691 (z : Root.Vector) : ℝ := v569 z + v690 z

noncomputable def v692 (z : Root.Vector) : ℝ := v691 z * v96 z

noncomputable def v693 (z : Root.Vector) : ℝ := v386 z * v77 z

noncomputable def v694 (z : Root.Vector) : ℝ := v77 z * v386 z

noncomputable def v695 (z : Root.Vector) : ℝ := v693 z + v694 z

noncomputable def v696 (z : Root.Vector) : ℝ := v685 z * v82 z

noncomputable def v697 (z : Root.Vector) : ℝ := v89 z * v456 z

noncomputable def v698 (z : Root.Vector) : ℝ := v696 z + v697 z

noncomputable def v699 (z : Root.Vector) : ℝ := v695 z + v698 z

noncomputable def v700 (z : Root.Vector) : ℝ := v699 z * v96 z

noncomputable def v701 (z : Root.Vector) : ℝ := v700 z * v96 z

noncomputable def v702 (z : Root.Vector) : ℝ := -(v701 z)

noncomputable def v703 (z : Root.Vector) : ℝ := v92 z * v702 z

noncomputable def v704 (z : Root.Vector) : ℝ := v692 z + v703 z

noncomputable def v705 (z : Root.Vector) : ℝ := v704 z * v77 z

noncomputable def v706 (z : Root.Vector) : ℝ := v97 z * v386 z

noncomputable def v707 (z : Root.Vector) : ℝ := v705 z + v706 z

noncomputable def v708 (z : Root.Vector) : ℝ := -(v383 z)

noncomputable def v709 (z : Root.Vector) : ℝ := v707 z + v708 z

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Upper.StressChart
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Upper.StressChart

noncomputable def v710 (z : Root.Vector) : ℝ := v594 z * v82 z

noncomputable def v711 (z : Root.Vector) : ℝ := v97 z * v412 z

noncomputable def v712 (z : Root.Vector) : ℝ := v710 z + v711 z

noncomputable def v713 (z : Root.Vector) : ℝ := -(v393 z)

noncomputable def v714 (z : Root.Vector) : ℝ := v712 z + v713 z

noncomputable def v715 (z : Root.Vector) : ℝ := v621 z * v82 z

noncomputable def v716 (z : Root.Vector) : ℝ := v97 z * v425 z

noncomputable def v717 (z : Root.Vector) : ℝ := v715 z + v716 z

noncomputable def v718 (z : Root.Vector) : ℝ := v717 z + v713 z

noncomputable def v719 (z : Root.Vector) : ℝ := v647 z * v82 z

noncomputable def v720 (z : Root.Vector) : ℝ := v97 z * v435 z

noncomputable def v721 (z : Root.Vector) : ℝ := v719 z + v720 z

noncomputable def v722 (z : Root.Vector) : ℝ := v721 z + v713 z

noncomputable def v723 (z : Root.Vector) : ℝ := v675 z * v82 z

noncomputable def v724 (z : Root.Vector) : ℝ := v97 z * v446 z

noncomputable def v725 (z : Root.Vector) : ℝ := v723 z + v724 z

noncomputable def v726 (z : Root.Vector) : ℝ := -(v442 z)

noncomputable def v727 (z : Root.Vector) : ℝ := v725 z + v726 z

noncomputable def v728 (z : Root.Vector) : ℝ := v704 z * v82 z

noncomputable def v729 (z : Root.Vector) : ℝ := v97 z * v456 z

noncomputable def v730 (z : Root.Vector) : ℝ := v728 z + v729 z

noncomputable def v731 (z : Root.Vector) : ℝ := -(v453 z)

noncomputable def v732 (z : Root.Vector) : ℝ := v730 z + v731 z

noncomputable def v733 (z : Root.Vector) : ℝ := v10 z * v123 z

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Upper.StressChart
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Upper.StressChart

noncomputable def v734 (z : Root.Vector) : ℝ := v133 z + v733 z

noncomputable def v735 (_z : Root.Vector) : ℝ := ((-1 : ℚ) : ℝ)

noncomputable def v736 (z : Root.Vector) : ℝ := v735 z * v61 z

noncomputable def v737 (z : Root.Vector) : ℝ := v734 z + v736 z

noncomputable def v738 (z : Root.Vector) : ℝ := v10 z * v127 z

noncomputable def v739 (z : Root.Vector) : ℝ := v133 z + v738 z

noncomputable def v740 (z : Root.Vector) : ℝ := v735 z * v62 z

noncomputable def v741 (z : Root.Vector) : ℝ := v739 z + v740 z

noncomputable def v742 (_z : Root.Vector) : ℝ := ((-2 : ℚ) : ℝ)

noncomputable def v743 (z : Root.Vector) : ℝ := v742 z * v737 z

noncomputable def v744 (z : Root.Vector) : ℝ := v133 z * v741 z

noncomputable def v745 (z : Root.Vector) : ℝ := v743 z + v744 z

noncomputable def v746 (z : Root.Vector) : ℝ := v745 z + v212 z

noncomputable def v747 (z : Root.Vector) : ℝ := v133 z * v737 z

noncomputable def v748 (_z : Root.Vector) : ℝ := ((-6 : ℚ) : ℝ)

noncomputable def v749 (z : Root.Vector) : ℝ := v748 z * v741 z

noncomputable def v750 (z : Root.Vector) : ℝ := v747 z + v749 z

noncomputable def v751 (z : Root.Vector) : ℝ := v750 z + v212 z

noncomputable def v752 (z : Root.Vector) : ℝ := v747 z + v744 z

noncomputable def v753 (z : Root.Vector) : ℝ := v752 z + v212 z

noncomputable def v754 (z : Root.Vector) : ℝ := v16 z * v737 z

noncomputable def v755 (z : Root.Vector) : ℝ := v754 z + v744 z

noncomputable def v756 (z : Root.Vector) : ℝ := v755 z + v212 z

noncomputable def v757 (_z : Root.Vector) : ℝ := ((6 : ℚ) : ℝ)

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Upper.StressChart
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Upper.StressChart

noncomputable def v758 (z : Root.Vector) : ℝ := v757 z * v741 z

noncomputable def v759 (z : Root.Vector) : ℝ := v747 z + v758 z

noncomputable def v760 (z : Root.Vector) : ℝ := v759 z + v212 z

noncomputable def v761 (z : Root.Vector) : ℝ := -(v112 z)

noncomputable def v762 (z : Root.Vector) : ℝ := v752 z + v761 z

noncomputable def v763 (z : Root.Vector) : ℝ := v735 z * v85 z

noncomputable def v764 (z : Root.Vector) : ℝ := v734 z + v763 z

noncomputable def v765 (z : Root.Vector) : ℝ := v735 z * v86 z

noncomputable def v766 (z : Root.Vector) : ℝ := v739 z + v765 z

noncomputable def v767 (z : Root.Vector) : ℝ := v133 z * v764 z

noncomputable def v768 (z : Root.Vector) : ℝ := v133 z * v766 z

noncomputable def v769 (z : Root.Vector) : ℝ := v767 z + v768 z

noncomputable def v770 (z : Root.Vector) : ℝ := v769 z + v212 z

noncomputable def v771 (z : Root.Vector) : ℝ := v742 z * v764 z

noncomputable def v772 (z : Root.Vector) : ℝ := v771 z + v768 z

noncomputable def v773 (z : Root.Vector) : ℝ := v772 z + v212 z

noncomputable def v774 (z : Root.Vector) : ℝ := v748 z * v766 z

noncomputable def v775 (z : Root.Vector) : ℝ := v767 z + v774 z

noncomputable def v776 (z : Root.Vector) : ℝ := v775 z + v212 z

noncomputable def v777 (z : Root.Vector) : ℝ := v16 z * v764 z

noncomputable def v778 (z : Root.Vector) : ℝ := v777 z + v768 z

noncomputable def v779 (z : Root.Vector) : ℝ := v778 z + v212 z

noncomputable def v780 (z : Root.Vector) : ℝ := v757 z * v766 z

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Upper.StressChart
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Upper.StressChart

noncomputable def v781 (z : Root.Vector) : ℝ := v767 z + v780 z

noncomputable def v782 (z : Root.Vector) : ℝ := v781 z + v212 z

noncomputable def v783 (z : Root.Vector) : ℝ := v769 z + v761 z

noncomputable def v784 (z : Root.Vector) : ℝ := v735 z * v77 z

noncomputable def v785 (z : Root.Vector) : ℝ := v734 z + v784 z

noncomputable def v786 (z : Root.Vector) : ℝ := v10 z * v82 z

noncomputable def v787 (z : Root.Vector) : ℝ := v739 z + v786 z

noncomputable def v788 (z : Root.Vector) : ℝ := v133 z * v785 z

noncomputable def v789 (z : Root.Vector) : ℝ := v133 z * v787 z

noncomputable def v790 (z : Root.Vector) : ℝ := v788 z + v789 z

noncomputable def v791 (z : Root.Vector) : ℝ := v790 z + v212 z

noncomputable def v792 (z : Root.Vector) : ℝ := v742 z * v785 z

noncomputable def v793 (z : Root.Vector) : ℝ := v792 z + v789 z

noncomputable def v794 (z : Root.Vector) : ℝ := v793 z + v212 z

noncomputable def v795 (z : Root.Vector) : ℝ := v757 z * v787 z

noncomputable def v796 (z : Root.Vector) : ℝ := v788 z + v795 z

noncomputable def v797 (z : Root.Vector) : ℝ := v796 z + v212 z

noncomputable def v798 (z : Root.Vector) : ℝ := v16 z * v785 z

noncomputable def v799 (z : Root.Vector) : ℝ := v798 z + v789 z

noncomputable def v800 (z : Root.Vector) : ℝ := v799 z + v212 z

noncomputable def v801 (z : Root.Vector) : ℝ := v790 z + v761 z

noncomputable def v802 (z : Root.Vector) : ℝ := v10 z * v121 z

noncomputable def v803 (z : Root.Vector) : ℝ := v133 z + v802 z

noncomputable def v804 (z : Root.Vector) : ℝ := v803 z + v736 z

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Upper.StressChart
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Upper.StressChart

noncomputable def v805 (z : Root.Vector) : ℝ := v10 z * v125 z

noncomputable def v806 (z : Root.Vector) : ℝ := v133 z + v805 z

noncomputable def v807 (z : Root.Vector) : ℝ := v806 z + v740 z

noncomputable def v808 (z : Root.Vector) : ℝ := v742 z * v804 z

noncomputable def v809 (z : Root.Vector) : ℝ := v133 z * v807 z

noncomputable def v810 (z : Root.Vector) : ℝ := v808 z + v809 z

noncomputable def v811 (z : Root.Vector) : ℝ := v810 z + v212 z

noncomputable def v812 (z : Root.Vector) : ℝ := v133 z * v804 z

noncomputable def v813 (z : Root.Vector) : ℝ := v748 z * v807 z

noncomputable def v814 (z : Root.Vector) : ℝ := v812 z + v813 z

noncomputable def v815 (z : Root.Vector) : ℝ := v814 z + v212 z

noncomputable def v816 (z : Root.Vector) : ℝ := v812 z + v809 z

noncomputable def v817 (z : Root.Vector) : ℝ := v816 z + v212 z

noncomputable def v818 (z : Root.Vector) : ℝ := v16 z * v804 z

noncomputable def v819 (z : Root.Vector) : ℝ := v818 z + v809 z

noncomputable def v820 (z : Root.Vector) : ℝ := v819 z + v212 z

noncomputable def v821 (z : Root.Vector) : ℝ := v757 z * v807 z

noncomputable def v822 (z : Root.Vector) : ℝ := v812 z + v821 z

noncomputable def v823 (z : Root.Vector) : ℝ := v822 z + v212 z

noncomputable def v824 (z : Root.Vector) : ℝ := v816 z + v761 z

noncomputable def v825 (z : Root.Vector) : ℝ := v803 z + v763 z

noncomputable def v826 (z : Root.Vector) : ℝ := v806 z + v765 z

noncomputable def v827 (z : Root.Vector) : ℝ := v133 z * v825 z

noncomputable def v828 (z : Root.Vector) : ℝ := v133 z * v826 z

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Upper.StressChart
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Upper.StressChart

noncomputable def v829 (z : Root.Vector) : ℝ := v827 z + v828 z

noncomputable def v830 (z : Root.Vector) : ℝ := v829 z + v212 z

noncomputable def v831 (z : Root.Vector) : ℝ := v742 z * v825 z

noncomputable def v832 (z : Root.Vector) : ℝ := v831 z + v828 z

noncomputable def v833 (z : Root.Vector) : ℝ := v832 z + v212 z

noncomputable def v834 (z : Root.Vector) : ℝ := v748 z * v826 z

noncomputable def v835 (z : Root.Vector) : ℝ := v827 z + v834 z

noncomputable def v836 (z : Root.Vector) : ℝ := v835 z + v212 z

noncomputable def v837 (z : Root.Vector) : ℝ := v16 z * v825 z

noncomputable def v838 (z : Root.Vector) : ℝ := v837 z + v828 z

noncomputable def v839 (z : Root.Vector) : ℝ := v838 z + v212 z

noncomputable def v840 (z : Root.Vector) : ℝ := v757 z * v826 z

noncomputable def v841 (z : Root.Vector) : ℝ := v827 z + v840 z

noncomputable def v842 (z : Root.Vector) : ℝ := v841 z + v212 z

noncomputable def v843 (z : Root.Vector) : ℝ := v829 z + v761 z

noncomputable def v844 (z : Root.Vector) : ℝ := v735 z * v87 z

noncomputable def v845 (z : Root.Vector) : ℝ := v803 z + v844 z

noncomputable def v846 (z : Root.Vector) : ℝ := v133 z * v845 z

noncomputable def v847 (z : Root.Vector) : ℝ := v133 z * v806 z

noncomputable def v848 (z : Root.Vector) : ℝ := v846 z + v847 z

noncomputable def v849 (z : Root.Vector) : ℝ := v848 z + v212 z

noncomputable def v850 (z : Root.Vector) : ℝ := v742 z * v845 z

noncomputable def v851 (z : Root.Vector) : ℝ := v850 z + v847 z

noncomputable def v852 (z : Root.Vector) : ℝ := v851 z + v212 z

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Upper.StressChart
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Upper.StressChart

noncomputable def v853 (z : Root.Vector) : ℝ := v16 z * v845 z

noncomputable def v854 (z : Root.Vector) : ℝ := v853 z + v847 z

noncomputable def v855 (z : Root.Vector) : ℝ := v854 z + v212 z

noncomputable def v856 (z : Root.Vector) : ℝ := v757 z * v806 z

noncomputable def v857 (z : Root.Vector) : ℝ := v846 z + v856 z

noncomputable def v858 (z : Root.Vector) : ℝ := v857 z + v212 z

noncomputable def v859 (z : Root.Vector) : ℝ := v848 z + v761 z

noncomputable def v860 (_z : Root.Vector) : ℝ := (((-1 / 2) : ℚ) : ℝ)

noncomputable def v861 (z : Root.Vector) : ℝ := v860 z * v128 z

noncomputable def v862 (z : Root.Vector) : ℝ := v133 z + v861 z

noncomputable def v863 (_z : Root.Vector) : ℝ := (((1 / 2) : ℚ) : ℝ)

noncomputable def v864 (z : Root.Vector) : ℝ := v863 z * v83 z

noncomputable def v865 (z : Root.Vector) : ℝ := v862 z + v864 z

noncomputable def v866 (z : Root.Vector) : ℝ := v133 z * v865 z

noncomputable def v867 (z : Root.Vector) : ℝ := v866 z + v866 z

noncomputable def v868 (z : Root.Vector) : ℝ := v867 z + v212 z

noncomputable def v869 (z : Root.Vector) : ℝ := v10 z * v865 z

noncomputable def v870 (z : Root.Vector) : ℝ := v12 z * v865 z

noncomputable def v871 (z : Root.Vector) : ℝ := v869 z + v870 z

noncomputable def v872 (z : Root.Vector) : ℝ := v871 z + v212 z

noncomputable def v873 (z : Root.Vector) : ℝ := v735 z * v865 z

noncomputable def v874 (_z : Root.Vector) : ℝ := ((-3 : ℚ) : ℝ)

noncomputable def v875 (z : Root.Vector) : ℝ := v874 z * v865 z

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Upper.StressChart
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Upper.StressChart

noncomputable def v876 (z : Root.Vector) : ℝ := v873 z + v875 z

noncomputable def v877 (z : Root.Vector) : ℝ := v876 z + v212 z

noncomputable def v878 (z : Root.Vector) : ℝ := v867 z + v761 z

noncomputable def v879 (z : Root.Vector) : ℝ := v862 z + v763 z

noncomputable def v880 (z : Root.Vector) : ℝ := v10 z * v86 z

noncomputable def v881 (z : Root.Vector) : ℝ := v862 z + v880 z

noncomputable def v882 (z : Root.Vector) : ℝ := v133 z * v879 z

noncomputable def v883 (z : Root.Vector) : ℝ := v133 z * v881 z

noncomputable def v884 (z : Root.Vector) : ℝ := v882 z + v883 z

noncomputable def v885 (z : Root.Vector) : ℝ := v884 z + v212 z

noncomputable def v886 (z : Root.Vector) : ℝ := v742 z * v879 z

noncomputable def v887 (z : Root.Vector) : ℝ := v886 z + v883 z

noncomputable def v888 (z : Root.Vector) : ℝ := v887 z + v212 z

noncomputable def v889 (z : Root.Vector) : ℝ := v757 z * v881 z

noncomputable def v890 (z : Root.Vector) : ℝ := v882 z + v889 z

noncomputable def v891 (z : Root.Vector) : ℝ := v890 z + v212 z

noncomputable def v892 (z : Root.Vector) : ℝ := v735 z * v879 z

noncomputable def v893 (z : Root.Vector) : ℝ := v874 z * v881 z

noncomputable def v894 (z : Root.Vector) : ℝ := v892 z + v893 z

noncomputable def v895 (z : Root.Vector) : ℝ := v894 z + v212 z

noncomputable def v896 (z : Root.Vector) : ℝ := v884 z + v761 z

noncomputable def v897 (z : Root.Vector) : ℝ := v10 z * v130 z

noncomputable def v898 (z : Root.Vector) : ℝ := v133 z + v897 z

noncomputable def v899 (z : Root.Vector) : ℝ := v863 z * v84 z

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Upper.StressChart
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Upper.StressChart

noncomputable def v900 (z : Root.Vector) : ℝ := v898 z + v899 z

noncomputable def v901 (z : Root.Vector) : ℝ := v860 z * v84 z

noncomputable def v902 (z : Root.Vector) : ℝ := v133 z + v901 z

noncomputable def v903 (z : Root.Vector) : ℝ := v133 z * v900 z

noncomputable def v904 (z : Root.Vector) : ℝ := v133 z * v902 z

noncomputable def v905 (z : Root.Vector) : ℝ := v903 z + v904 z

noncomputable def v906 (z : Root.Vector) : ℝ := v905 z + v212 z

noncomputable def v907 (z : Root.Vector) : ℝ := v10 z * v900 z

noncomputable def v908 (z : Root.Vector) : ℝ := v874 z * v902 z

noncomputable def v909 (z : Root.Vector) : ℝ := v907 z + v908 z

noncomputable def v910 (z : Root.Vector) : ℝ := v909 z + v212 z

noncomputable def v911 (z : Root.Vector) : ℝ := v16 z * v900 z

noncomputable def v912 (z : Root.Vector) : ℝ := v911 z + v904 z

noncomputable def v913 (z : Root.Vector) : ℝ := v912 z + v212 z

noncomputable def v914 (z : Root.Vector) : ℝ := v905 z + v761 z

noncomputable def v915 (z : Root.Vector) : ℝ := v898 z + v844 z

noncomputable def v916 (z : Root.Vector) : ℝ := v133 z * v915 z

noncomputable def v917 (z : Root.Vector) : ℝ := v133 z * v133 z

noncomputable def v918 (z : Root.Vector) : ℝ := v916 z + v917 z

noncomputable def v919 (z : Root.Vector) : ℝ := v918 z + v212 z

noncomputable def v920 (z : Root.Vector) : ℝ := v742 z * v915 z

noncomputable def v921 (z : Root.Vector) : ℝ := v920 z + v917 z

noncomputable def v922 (z : Root.Vector) : ℝ := v921 z + v212 z

noncomputable def v923 (z : Root.Vector) : ℝ := v16 z * v915 z

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Upper.StressChart
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Upper.StressChart

noncomputable def v924 (z : Root.Vector) : ℝ := v923 z + v917 z

noncomputable def v925 (z : Root.Vector) : ℝ := v924 z + v212 z

noncomputable def v926 (z : Root.Vector) : ℝ := v918 z + v761 z

noncomputable def v927 (z : Root.Vector) : ℝ := v863 z * v132 z

noncomputable def v928 (z : Root.Vector) : ℝ := v133 z + v927 z

noncomputable def v929 (z : Root.Vector) : ℝ := v928 z + v899 z

noncomputable def v930 (z : Root.Vector) : ℝ := v860 z * v132 z

noncomputable def v931 (z : Root.Vector) : ℝ := v133 z + v930 z

noncomputable def v932 (z : Root.Vector) : ℝ := v931 z + v901 z

noncomputable def v933 (z : Root.Vector) : ℝ := v133 z * v929 z

noncomputable def v934 (z : Root.Vector) : ℝ := v133 z * v932 z

noncomputable def v935 (z : Root.Vector) : ℝ := v933 z + v934 z

noncomputable def v936 (z : Root.Vector) : ℝ := v935 z + v212 z

noncomputable def v937 (z : Root.Vector) : ℝ := v10 z * v929 z

noncomputable def v938 (z : Root.Vector) : ℝ := v874 z * v932 z

noncomputable def v939 (z : Root.Vector) : ℝ := v937 z + v938 z

noncomputable def v940 (z : Root.Vector) : ℝ := v939 z + v212 z

noncomputable def v941 (z : Root.Vector) : ℝ := v935 z + v761 z

noncomputable def v942 (z : Root.Vector) : ℝ := v928 z + v763 z

noncomputable def v943 (z : Root.Vector) : ℝ := v931 z + v765 z

noncomputable def v944 (z : Root.Vector) : ℝ := v133 z * v942 z

noncomputable def v945 (z : Root.Vector) : ℝ := v133 z * v943 z

noncomputable def v946 (z : Root.Vector) : ℝ := v944 z + v945 z

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Upper.StressChart
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Upper.StressChart

noncomputable def v947 (z : Root.Vector) : ℝ := v946 z + v212 z

noncomputable def v948 (z : Root.Vector) : ℝ := v742 z * v942 z

noncomputable def v949 (z : Root.Vector) : ℝ := v948 z + v945 z

noncomputable def v950 (z : Root.Vector) : ℝ := v949 z + v212 z

noncomputable def v951 (z : Root.Vector) : ℝ := v748 z * v943 z

noncomputable def v952 (z : Root.Vector) : ℝ := v944 z + v951 z

noncomputable def v953 (z : Root.Vector) : ℝ := v952 z + v212 z

noncomputable def v954 (z : Root.Vector) : ℝ := v10 z * v942 z

noncomputable def v955 (z : Root.Vector) : ℝ := v874 z * v943 z

noncomputable def v956 (z : Root.Vector) : ℝ := v954 z + v955 z

noncomputable def v957 (z : Root.Vector) : ℝ := v956 z + v212 z

noncomputable def v958 (z : Root.Vector) : ℝ := v946 z + v761 z

noncomputable def v959 (z : Root.Vector) : ℝ := v10 z + v736 z

noncomputable def v960 (z : Root.Vector) : ℝ := v133 z + v740 z

noncomputable def v961 (z : Root.Vector) : ℝ := v742 z * v959 z

noncomputable def v962 (z : Root.Vector) : ℝ := v133 z * v960 z

noncomputable def v963 (z : Root.Vector) : ℝ := v961 z + v962 z

noncomputable def v964 (z : Root.Vector) : ℝ := v963 z + v212 z

noncomputable def v965 (z : Root.Vector) : ℝ := v133 z * v959 z

noncomputable def v966 (z : Root.Vector) : ℝ := v748 z * v960 z

noncomputable def v967 (z : Root.Vector) : ℝ := v965 z + v966 z

noncomputable def v968 (z : Root.Vector) : ℝ := v967 z + v212 z

noncomputable def v969 (z : Root.Vector) : ℝ := v965 z + v962 z

noncomputable def v970 (z : Root.Vector) : ℝ := v969 z + v212 z

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Upper.StressChart
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Upper.StressChart

noncomputable def v971 (z : Root.Vector) : ℝ := v969 z + v761 z

noncomputable def v972 (z : Root.Vector) : ℝ := v10 z * v71 z

noncomputable def v973 (z : Root.Vector) : ℝ := v133 z + v972 z

noncomputable def v974 (z : Root.Vector) : ℝ := v973 z + v736 z

noncomputable def v975 (z : Root.Vector) : ℝ := v10 z * v73 z

noncomputable def v976 (z : Root.Vector) : ℝ := v133 z + v975 z

noncomputable def v977 (z : Root.Vector) : ℝ := v976 z + v740 z

noncomputable def v978 (z : Root.Vector) : ℝ := v742 z * v974 z

noncomputable def v979 (z : Root.Vector) : ℝ := v133 z * v977 z

noncomputable def v980 (z : Root.Vector) : ℝ := v978 z + v979 z

noncomputable def v981 (z : Root.Vector) : ℝ := v980 z + v212 z

noncomputable def v982 (z : Root.Vector) : ℝ := v133 z * v974 z

noncomputable def v983 (z : Root.Vector) : ℝ := v748 z * v977 z

noncomputable def v984 (z : Root.Vector) : ℝ := v982 z + v983 z

noncomputable def v985 (z : Root.Vector) : ℝ := v984 z + v212 z

noncomputable def v986 (z : Root.Vector) : ℝ := v982 z + v979 z

noncomputable def v987 (z : Root.Vector) : ℝ := v986 z + v212 z

noncomputable def v988 (z : Root.Vector) : ℝ := v16 z * v974 z

noncomputable def v989 (z : Root.Vector) : ℝ := v988 z + v979 z

noncomputable def v990 (z : Root.Vector) : ℝ := v989 z + v212 z

noncomputable def v991 (z : Root.Vector) : ℝ := v757 z * v977 z

noncomputable def v992 (z : Root.Vector) : ℝ := v982 z + v991 z

noncomputable def v993 (z : Root.Vector) : ℝ := v992 z + v212 z

noncomputable def v994 (z : Root.Vector) : ℝ := v986 z + v761 z

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Upper.StressChart
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Upper.StressChart

noncomputable def v995 (z : Root.Vector) : ℝ := v973 z + v784 z

noncomputable def v996 (z : Root.Vector) : ℝ := v976 z + v786 z

noncomputable def v997 (z : Root.Vector) : ℝ := v133 z * v995 z

noncomputable def v998 (z : Root.Vector) : ℝ := v133 z * v996 z

noncomputable def v999 (z : Root.Vector) : ℝ := v997 z + v998 z

noncomputable def v1000 (z : Root.Vector) : ℝ := v999 z + v212 z

noncomputable def v1001 (z : Root.Vector) : ℝ := v742 z * v995 z

noncomputable def v1002 (z : Root.Vector) : ℝ := v1001 z + v998 z

noncomputable def v1003 (z : Root.Vector) : ℝ := v1002 z + v212 z

noncomputable def v1004 (z : Root.Vector) : ℝ := v757 z * v996 z

noncomputable def v1005 (z : Root.Vector) : ℝ := v997 z + v1004 z

noncomputable def v1006 (z : Root.Vector) : ℝ := v1005 z + v212 z

noncomputable def v1007 (z : Root.Vector) : ℝ := v16 z * v995 z

noncomputable def v1008 (z : Root.Vector) : ℝ := v1007 z + v998 z

noncomputable def v1009 (z : Root.Vector) : ℝ := v1008 z + v212 z

noncomputable def v1010 (z : Root.Vector) : ℝ := v999 z + v761 z

noncomputable def v1011 (z : Root.Vector) : ℝ := v10 z * v100 z

noncomputable def v1012 (z : Root.Vector) : ℝ := v133 z + v1011 z

noncomputable def v1013 (z : Root.Vector) : ℝ := v1012 z + v784 z

noncomputable def v1014 (z : Root.Vector) : ℝ := v10 z * v103 z

noncomputable def v1015 (z : Root.Vector) : ℝ := v133 z + v1014 z

noncomputable def v1016 (z : Root.Vector) : ℝ := v735 z * v82 z

noncomputable def v1017 (z : Root.Vector) : ℝ := v1015 z + v1016 z

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Upper.StressChart
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Upper.StressChart

noncomputable def v1018 (z : Root.Vector) : ℝ := v133 z * v1013 z

noncomputable def v1019 (z : Root.Vector) : ℝ := v133 z * v1017 z

noncomputable def v1020 (z : Root.Vector) : ℝ := v1018 z + v1019 z

noncomputable def v1021 (z : Root.Vector) : ℝ := v1020 z + v212 z

noncomputable def v1022 (z : Root.Vector) : ℝ := v742 z * v1013 z

noncomputable def v1023 (z : Root.Vector) : ℝ := v1022 z + v1019 z

noncomputable def v1024 (z : Root.Vector) : ℝ := v1023 z + v212 z

noncomputable def v1025 (z : Root.Vector) : ℝ := v748 z * v1017 z

noncomputable def v1026 (z : Root.Vector) : ℝ := v1018 z + v1025 z

noncomputable def v1027 (z : Root.Vector) : ℝ := v1026 z + v212 z

noncomputable def v1028 (z : Root.Vector) : ℝ := v16 z * v1013 z

noncomputable def v1029 (z : Root.Vector) : ℝ := v1028 z + v1019 z

noncomputable def v1030 (z : Root.Vector) : ℝ := v1029 z + v212 z

noncomputable def v1031 (z : Root.Vector) : ℝ := v757 z * v1017 z

noncomputable def v1032 (z : Root.Vector) : ℝ := v1018 z + v1031 z

noncomputable def v1033 (z : Root.Vector) : ℝ := v1032 z + v212 z

noncomputable def v1034 (z : Root.Vector) : ℝ := v1020 z + v761 z

noncomputable def v1035 (z : Root.Vector) : ℝ := v1012 z + v864 z

noncomputable def v1036 (z : Root.Vector) : ℝ := v1015 z + v864 z

noncomputable def v1037 (z : Root.Vector) : ℝ := v133 z * v1035 z

noncomputable def v1038 (z : Root.Vector) : ℝ := v133 z * v1036 z

noncomputable def v1039 (z : Root.Vector) : ℝ := v1037 z + v1038 z

noncomputable def v1040 (z : Root.Vector) : ℝ := v1039 z + v212 z

noncomputable def v1041 (z : Root.Vector) : ℝ := v10 z * v1035 z

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Upper.StressChart
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Upper.StressChart

noncomputable def v1042 (z : Root.Vector) : ℝ := v12 z * v1036 z

noncomputable def v1043 (z : Root.Vector) : ℝ := v1041 z + v1042 z

noncomputable def v1044 (z : Root.Vector) : ℝ := v1043 z + v212 z

noncomputable def v1045 (z : Root.Vector) : ℝ := v16 z * v1035 z

noncomputable def v1046 (z : Root.Vector) : ℝ := v1045 z + v1038 z

noncomputable def v1047 (z : Root.Vector) : ℝ := v1046 z + v212 z

noncomputable def v1048 (z : Root.Vector) : ℝ := v757 z * v1036 z

noncomputable def v1049 (z : Root.Vector) : ℝ := v1037 z + v1048 z

noncomputable def v1050 (z : Root.Vector) : ℝ := v1049 z + v212 z

noncomputable def v1051 (z : Root.Vector) : ℝ := v1039 z + v761 z

noncomputable def v1052 (z : Root.Vector) : ℝ := v133 z * v973 z

noncomputable def v1053 (z : Root.Vector) : ℝ := v133 z * v976 z

noncomputable def v1054 (z : Root.Vector) : ℝ := v1052 z + v1053 z

noncomputable def v1055 (z : Root.Vector) : ℝ := v1054 z + v212 z

noncomputable def v1056 (z : Root.Vector) : ℝ := v16 z * v973 z

noncomputable def v1057 (z : Root.Vector) : ℝ := v1056 z + v1053 z

noncomputable def v1058 (z : Root.Vector) : ℝ := v1057 z + v212 z

noncomputable def v1059 (z : Root.Vector) : ℝ := v757 z * v976 z

noncomputable def v1060 (z : Root.Vector) : ℝ := v1052 z + v1059 z

noncomputable def v1061 (z : Root.Vector) : ℝ := v1060 z + v212 z

noncomputable def v1062 (z : Root.Vector) : ℝ := v133 z * v1012 z

noncomputable def v1063 (z : Root.Vector) : ℝ := v133 z * v1015 z

noncomputable def v1064 (z : Root.Vector) : ℝ := v1062 z + v1063 z

noncomputable def v1065 (z : Root.Vector) : ℝ := v1064 z + v212 z

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Upper.StressChart
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Upper.StressChart

noncomputable def v1066 (z : Root.Vector) : ℝ := v16 z * v1012 z

noncomputable def v1067 (z : Root.Vector) : ℝ := v1066 z + v1063 z

noncomputable def v1068 (z : Root.Vector) : ℝ := v1067 z + v212 z

noncomputable def v1069 (z : Root.Vector) : ℝ := v757 z * v1015 z

noncomputable def v1070 (z : Root.Vector) : ℝ := v1062 z + v1069 z

noncomputable def v1071 (z : Root.Vector) : ℝ := v1070 z + v212 z

noncomputable def v1072 (z : Root.Vector) : ℝ := v10 z * v791 z

noncomputable def v1073 (z : Root.Vector) : ℝ := v133 z + v1072 z

noncomputable def v1074 (z : Root.Vector) : ℝ := v10 z * v794 z

noncomputable def v1075 (z : Root.Vector) : ℝ := v133 z + v1074 z

noncomputable def v1076 (z : Root.Vector) : ℝ := v10 z * v797 z

noncomputable def v1077 (z : Root.Vector) : ℝ := v133 z + v1076 z

noncomputable def v1078 (z : Root.Vector) : ℝ := v10 z * v800 z

noncomputable def v1079 (z : Root.Vector) : ℝ := v133 z + v1078 z

noncomputable def v1082 (z : Root.Vector) : ℝ := v10 z * v849 z

noncomputable def v1083 (z : Root.Vector) : ℝ := v133 z + v1082 z

noncomputable def v1084 (z : Root.Vector) : ℝ := v10 z * v852 z

noncomputable def v1085 (z : Root.Vector) : ℝ := v133 z + v1084 z

noncomputable def v1086 (z : Root.Vector) : ℝ := v10 z * v855 z

noncomputable def v1087 (z : Root.Vector) : ℝ := v133 z + v1086 z

noncomputable def v1092 (z : Root.Vector) : ℝ := v10 z * v868 z

noncomputable def v1093 (z : Root.Vector) : ℝ := v133 z + v1092 z

noncomputable def v1094 (z : Root.Vector) : ℝ := v10 z * v872 z

noncomputable def v1095 (z : Root.Vector) : ℝ := v133 z + v1094 z

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Upper.StressChart
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Upper.StressChart

noncomputable def v1096 (z : Root.Vector) : ℝ := v10 z * v877 z

noncomputable def v1097 (z : Root.Vector) : ℝ := v133 z + v1096 z

noncomputable def v1100 (z : Root.Vector) : ℝ := v10 z * v885 z

noncomputable def v1101 (z : Root.Vector) : ℝ := v133 z + v1100 z

noncomputable def v1104 (z : Root.Vector) : ℝ := v10 z * v891 z

noncomputable def v1105 (z : Root.Vector) : ℝ := v133 z + v1104 z

noncomputable def v1106 (z : Root.Vector) : ℝ := v10 z * v895 z

noncomputable def v1107 (z : Root.Vector) : ℝ := v133 z + v1106 z

noncomputable def v1110 (z : Root.Vector) : ℝ := v10 z * v906 z

noncomputable def v1111 (z : Root.Vector) : ℝ := v133 z + v1110 z

noncomputable def v1114 (z : Root.Vector) : ℝ := v10 z * v913 z

noncomputable def v1115 (z : Root.Vector) : ℝ := v133 z + v1114 z

noncomputable def v1118 (z : Root.Vector) : ℝ := v10 z * v919 z

noncomputable def v1119 (z : Root.Vector) : ℝ := v133 z + v1118 z

noncomputable def v1120 (z : Root.Vector) : ℝ := v10 z * v922 z

noncomputable def v1121 (z : Root.Vector) : ℝ := v133 z + v1120 z

noncomputable def v1122 (z : Root.Vector) : ℝ := v10 z * v925 z

noncomputable def v1123 (z : Root.Vector) : ℝ := v133 z + v1122 z

noncomputable def v1126 (z : Root.Vector) : ℝ := v10 z * v936 z

noncomputable def v1127 (z : Root.Vector) : ℝ := v133 z + v1126 z

noncomputable def v1128 (z : Root.Vector) : ℝ := v10 z * v940 z

noncomputable def v1129 (z : Root.Vector) : ℝ := v133 z + v1128 z

noncomputable def v1132 (z : Root.Vector) : ℝ := v10 z * v947 z

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Upper.StressChart
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Upper.StressChart

noncomputable def v1133 (z : Root.Vector) : ℝ := v133 z + v1132 z

noncomputable def v1136 (z : Root.Vector) : ℝ := v10 z * v953 z

noncomputable def v1137 (z : Root.Vector) : ℝ := v133 z + v1136 z

noncomputable def v1138 (z : Root.Vector) : ℝ := v10 z * v957 z

noncomputable def v1139 (z : Root.Vector) : ℝ := v133 z + v1138 z

noncomputable def v1142 (z : Root.Vector) : ℝ := v10 z * v964 z

noncomputable def v1143 (z : Root.Vector) : ℝ := v133 z + v1142 z

noncomputable def v1146 (z : Root.Vector) : ℝ := v10 z * v970 z

noncomputable def v1147 (z : Root.Vector) : ℝ := v133 z + v1146 z

noncomputable def v1150 (z : Root.Vector) : ℝ := v10 z * v981 z

noncomputable def v1151 (z : Root.Vector) : ℝ := v133 z + v1150 z

noncomputable def v1154 (z : Root.Vector) : ℝ := v10 z * v987 z

noncomputable def v1155 (z : Root.Vector) : ℝ := v133 z + v1154 z

noncomputable def v1156 (z : Root.Vector) : ℝ := v10 z * v990 z

noncomputable def v1157 (z : Root.Vector) : ℝ := v133 z + v1156 z

noncomputable def v1158 (z : Root.Vector) : ℝ := v10 z * v993 z

noncomputable def v1159 (z : Root.Vector) : ℝ := v133 z + v1158 z

noncomputable def v1162 (z : Root.Vector) : ℝ := v10 z * v1055 z

noncomputable def v1163 (z : Root.Vector) : ℝ := v133 z + v1162 z

noncomputable def v1164 (z : Root.Vector) : ℝ := v10 z * v1058 z

noncomputable def v1165 (z : Root.Vector) : ℝ := v133 z + v1164 z

noncomputable def v1166 (z : Root.Vector) : ℝ := v10 z * v1061 z

noncomputable def v1167 (z : Root.Vector) : ℝ := v133 z + v1166 z

noncomputable def v1168 (z : Root.Vector) : ℝ := v10 z * v1065 z

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Upper.StressChart
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Upper.StressChart

noncomputable def v1169 (z : Root.Vector) : ℝ := v133 z + v1168 z

noncomputable def v1170 (z : Root.Vector) : ℝ := v10 z * v1068 z

noncomputable def v1171 (z : Root.Vector) : ℝ := v133 z + v1170 z

noncomputable def v1172 (z : Root.Vector) : ℝ := v10 z * v1071 z

noncomputable def v1173 (z : Root.Vector) : ℝ := v133 z + v1172 z

noncomputable def v1174 (z : Root.Vector) : ℝ := v10 z * v811 z

noncomputable def v1175 (z : Root.Vector) : ℝ := v133 z + v1174 z

noncomputable def v1176 (z : Root.Vector) : ℝ := v735 z * v770 z

noncomputable def v1177 (z : Root.Vector) : ℝ := v1175 z + v1176 z

noncomputable def v1181 (z : Root.Vector) : ℝ := v10 z * v817 z

noncomputable def v1182 (z : Root.Vector) : ℝ := v133 z + v1181 z

noncomputable def v1183 (z : Root.Vector) : ℝ := v1182 z + v1176 z

noncomputable def v1186 (z : Root.Vector) : ℝ := v735 z * v776 z

noncomputable def v1187 (z : Root.Vector) : ℝ := v1182 z + v1186 z

noncomputable def v1188 (z : Root.Vector) : ℝ := v735 z * v779 z

noncomputable def v1189 (z : Root.Vector) : ℝ := v1182 z + v1188 z

noncomputable def v1190 (z : Root.Vector) : ℝ := v735 z * v782 z

noncomputable def v1191 (z : Root.Vector) : ℝ := v1182 z + v1190 z

noncomputable def v1192 (z : Root.Vector) : ℝ := v10 z * v820 z

noncomputable def v1193 (z : Root.Vector) : ℝ := v133 z + v1192 z

noncomputable def v1194 (z : Root.Vector) : ℝ := v1193 z + v1176 z

noncomputable def v1202 (z : Root.Vector) : ℝ := v10 z * v830 z

noncomputable def v1203 (z : Root.Vector) : ℝ := v133 z + v1202 z

noncomputable def v1204 (z : Root.Vector) : ℝ := v735 z * v746 z

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Upper.StressChart
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Upper.StressChart

noncomputable def v1205 (z : Root.Vector) : ℝ := v1203 z + v1204 z

noncomputable def v1208 (z : Root.Vector) : ℝ := v735 z * v753 z

noncomputable def v1209 (z : Root.Vector) : ℝ := v1203 z + v1208 z

noncomputable def v1213 (z : Root.Vector) : ℝ := v10 z * v836 z

noncomputable def v1214 (z : Root.Vector) : ℝ := v133 z + v1213 z

noncomputable def v1215 (z : Root.Vector) : ℝ := v1214 z + v1208 z

noncomputable def v1216 (z : Root.Vector) : ℝ := v735 z * v756 z

noncomputable def v1217 (z : Root.Vector) : ℝ := v1203 z + v1216 z

noncomputable def v1218 (z : Root.Vector) : ℝ := v735 z * v760 z

noncomputable def v1219 (z : Root.Vector) : ℝ := v1203 z + v1218 z

noncomputable def v1220 (z : Root.Vector) : ℝ := v10 z * v839 z

noncomputable def v1221 (z : Root.Vector) : ℝ := v133 z + v1220 z

noncomputable def v1222 (z : Root.Vector) : ℝ := v1221 z + v1208 z

noncomputable def v1230 (z : Root.Vector) : ℝ := v10 z * v1000 z

noncomputable def v1231 (z : Root.Vector) : ℝ := v133 z + v1230 z

noncomputable def v1232 (z : Root.Vector) : ℝ := v1231 z + v1204 z

noncomputable def v1234 (z : Root.Vector) : ℝ := v10 z * v1003 z

noncomputable def v1235 (z : Root.Vector) : ℝ := v133 z + v1234 z

noncomputable def v1236 (z : Root.Vector) : ℝ := v1235 z + v1208 z

noncomputable def v1237 (z : Root.Vector) : ℝ := v10 z * v1006 z

noncomputable def v1238 (z : Root.Vector) : ℝ := v133 z + v1237 z

noncomputable def v1239 (z : Root.Vector) : ℝ := v1238 z + v1208 z

noncomputable def v1240 (z : Root.Vector) : ℝ := v1231 z + v1208 z

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Upper.StressChart
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Upper.StressChart

noncomputable def v1241 (z : Root.Vector) : ℝ := v1231 z + v1216 z

noncomputable def v1242 (z : Root.Vector) : ℝ := v1231 z + v1218 z

noncomputable def v1243 (z : Root.Vector) : ℝ := v10 z * v1009 z

noncomputable def v1244 (z : Root.Vector) : ℝ := v133 z + v1243 z

noncomputable def v1245 (z : Root.Vector) : ℝ := v1244 z + v1208 z

noncomputable def v1249 (z : Root.Vector) : ℝ := v10 z * v1021 z

noncomputable def v1250 (z : Root.Vector) : ℝ := v133 z + v1249 z

noncomputable def v1251 (z : Root.Vector) : ℝ := v1250 z + v1204 z

noncomputable def v1253 (z : Root.Vector) : ℝ := v10 z * v1024 z

noncomputable def v1254 (z : Root.Vector) : ℝ := v133 z + v1253 z

noncomputable def v1255 (z : Root.Vector) : ℝ := v1254 z + v1208 z

noncomputable def v1256 (z : Root.Vector) : ℝ := v10 z * v1027 z

noncomputable def v1257 (z : Root.Vector) : ℝ := v133 z + v1256 z

noncomputable def v1258 (z : Root.Vector) : ℝ := v1257 z + v1208 z

noncomputable def v1259 (z : Root.Vector) : ℝ := v1250 z + v1208 z

noncomputable def v1260 (z : Root.Vector) : ℝ := v1250 z + v1216 z

noncomputable def v1261 (z : Root.Vector) : ℝ := v1250 z + v1218 z

noncomputable def v1262 (z : Root.Vector) : ℝ := v10 z * v1030 z

noncomputable def v1263 (z : Root.Vector) : ℝ := v133 z + v1262 z

noncomputable def v1264 (z : Root.Vector) : ℝ := v1263 z + v1208 z

noncomputable def v1265 (z : Root.Vector) : ℝ := v10 z * v1033 z

noncomputable def v1266 (z : Root.Vector) : ℝ := v133 z + v1265 z

noncomputable def v1267 (z : Root.Vector) : ℝ := v1266 z + v1208 z

noncomputable def v18993 (z : Root.Vector) : ℝ := v206 z * v95 z

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Upper.StressChart
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Upper.StressChart

noncomputable def v18994 (z : Root.Vector) : ℝ := v66 z * v589 z

noncomputable def v18995 (z : Root.Vector) : ℝ := v18993 z + v18994 z

noncomputable def v18996 (z : Root.Vector) : ℝ := v66 z * v616 z

noncomputable def v18997 (z : Root.Vector) : ℝ := v18993 z + v18996 z

noncomputable def v18998 (z : Root.Vector) : ℝ := v66 z * v642 z

noncomputable def v18999 (z : Root.Vector) : ℝ := v18993 z + v18998 z

noncomputable def v19000 (z : Root.Vector) : ℝ := v352 z * v95 z

noncomputable def v19001 (z : Root.Vector) : ℝ := v66 z * v670 z

noncomputable def v19002 (z : Root.Vector) : ℝ := v19000 z + v19001 z

noncomputable def v19003 (z : Root.Vector) : ℝ := v377 z * v95 z

noncomputable def v19004 (z : Root.Vector) : ℝ := v66 z * v699 z

noncomputable def v19005 (z : Root.Vector) : ℝ := v19003 z + v19004 z

noncomputable def v19006 (z : Root.Vector) : ℝ := -(v463 z)

noncomputable def v19007 (z : Root.Vector) : ℝ := -(v470 z)

noncomputable def v19008 (z : Root.Vector) : ℝ := -(v477 z)

noncomputable def v19009 (z : Root.Vector) : ℝ := v19006 z * v24 z

noncomputable def v19010 (z : Root.Vector) : ℝ := v105 z * v235 z

noncomputable def v19011 (z : Root.Vector) : ℝ := v19009 z + v19010 z

noncomputable def v19012 (z : Root.Vector) : ℝ := v19007 z * v24 z

noncomputable def v19013 (z : Root.Vector) : ℝ := v19012 z + v19010 z

noncomputable def v19014 (z : Root.Vector) : ℝ := v19008 z * v24 z

noncomputable def v19015 (z : Root.Vector) : ℝ := v19014 z + v19010 z

noncomputable def v19016 (z : Root.Vector) : ℝ := v133 z * v4 z

noncomputable def v19017 (z : Root.Vector) : ℝ := v4 z * v133 z

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Upper.StressChart
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Upper.StressChart

noncomputable def v19018 (z : Root.Vector) : ℝ := v19016 z + v19017 z

noncomputable def v19019 (z : Root.Vector) : ℝ := v10 z * v4 z

noncomputable def v19020 (z : Root.Vector) : ℝ := v4 z * v10 z

noncomputable def v19021 (z : Root.Vector) : ℝ := v19019 z + v19020 z

noncomputable def v19022 (z : Root.Vector) : ℝ := v463 z * v40 z

noncomputable def v19023 (z : Root.Vector) : ℝ := v40 z * v463 z

noncomputable def v19024 (z : Root.Vector) : ℝ := v19022 z + v19023 z

noncomputable def v19025 (z : Root.Vector) : ℝ := v470 z * v40 z

noncomputable def v19026 (z : Root.Vector) : ℝ := v40 z * v470 z

noncomputable def v19027 (z : Root.Vector) : ℝ := v19025 z + v19026 z

noncomputable def v19028 (z : Root.Vector) : ℝ := v477 z * v40 z

noncomputable def v19029 (z : Root.Vector) : ℝ := v40 z * v477 z

noncomputable def v19030 (z : Root.Vector) : ℝ := v19028 z + v19029 z

noncomputable def v19031 (z : Root.Vector) : ℝ := v19024 z + v212 z

noncomputable def v19032 (z : Root.Vector) : ℝ := v19027 z + v212 z

noncomputable def v19033 (z : Root.Vector) : ℝ := v19030 z + v212 z

noncomputable def v19034 (z : Root.Vector) : ℝ := v19018 z * v109 z

noncomputable def v19035 (z : Root.Vector) : ℝ := v107 z * v19031 z

noncomputable def v19036 (z : Root.Vector) : ℝ := v19034 z + v19035 z

noncomputable def v19037 (z : Root.Vector) : ℝ := v107 z * v19032 z

noncomputable def v19038 (z : Root.Vector) : ℝ := v19034 z + v19037 z

noncomputable def v19039 (z : Root.Vector) : ℝ := v107 z * v19033 z

noncomputable def v19040 (z : Root.Vector) : ℝ := v19034 z + v19039 z

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Upper.StressChart
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Upper.StressChart

noncomputable def v19041 (z : Root.Vector) : ℝ := v19021 z * v109 z

noncomputable def v19042 (z : Root.Vector) : ℝ := v19041 z + v19039 z

noncomputable def v19043 (z : Root.Vector) : ℝ := v133 z + v19036 z

noncomputable def v19044 (z : Root.Vector) : ℝ := v133 z + v19038 z

noncomputable def v19045 (z : Root.Vector) : ℝ := v133 z + v19040 z

noncomputable def v19046 (z : Root.Vector) : ℝ := v133 z + v19042 z

noncomputable def v19047 (z : Root.Vector) : ℝ := v19016 z + v174 z

noncomputable def v19048 (z : Root.Vector) : ℝ := v19016 z + v181 z

noncomputable def v19049 (z : Root.Vector) : ℝ := v19011 z * v71 z

noncomputable def v19050 (z : Root.Vector) : ℝ := v106 z * v213 z

noncomputable def v19051 (z : Root.Vector) : ℝ := v19049 z + v19050 z

noncomputable def v19052 (z : Root.Vector) : ℝ := v19013 z * v71 z

noncomputable def v19053 (z : Root.Vector) : ℝ := v19052 z + v19050 z

noncomputable def v19054 (z : Root.Vector) : ℝ := v19015 z * v71 z

noncomputable def v19055 (z : Root.Vector) : ℝ := v19054 z + v19050 z

noncomputable def v19056 (z : Root.Vector) : ℝ := v106 z * v358 z

noncomputable def v19057 (z : Root.Vector) : ℝ := v19054 z + v19056 z

noncomputable def v19058 (z : Root.Vector) : ℝ := v106 z * v383 z

noncomputable def v19059 (z : Root.Vector) : ℝ := v19054 z + v19058 z

noncomputable def v19060 (z : Root.Vector) : ℝ := v133 z * v106 z

noncomputable def v19061 (z : Root.Vector) : ℝ := v12 z * v19011 z

noncomputable def v19062 (z : Root.Vector) : ℝ := v19060 z + v19061 z

noncomputable def v19063 (z : Root.Vector) : ℝ := v12 z * v19013 z

noncomputable def v19064 (z : Root.Vector) : ℝ := v19060 z + v19063 z

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Upper.StressChart
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Upper.StressChart

noncomputable def v19065 (z : Root.Vector) : ℝ := v12 z * v19015 z

noncomputable def v19066 (z : Root.Vector) : ℝ := v19060 z + v19065 z

noncomputable def v19067 (z : Root.Vector) : ℝ := v19062 z * v78 z

noncomputable def v19068 (z : Root.Vector) : ℝ := v114 z * v393 z

noncomputable def v19069 (z : Root.Vector) : ℝ := v19067 z + v19068 z

noncomputable def v19070 (z : Root.Vector) : ℝ := v19064 z * v78 z

noncomputable def v19071 (z : Root.Vector) : ℝ := v19070 z + v19068 z

noncomputable def v19072 (z : Root.Vector) : ℝ := v19066 z * v78 z

noncomputable def v19073 (z : Root.Vector) : ℝ := v19072 z + v19068 z

noncomputable def v19074 (z : Root.Vector) : ℝ := v114 z * v442 z

noncomputable def v19075 (z : Root.Vector) : ℝ := v19072 z + v19074 z

noncomputable def v19076 (z : Root.Vector) : ℝ := v114 z * v453 z

noncomputable def v19077 (z : Root.Vector) : ℝ := v19072 z + v19076 z

noncomputable def v19078 (z : Root.Vector) : ℝ := v19051 z + v19069 z

noncomputable def v19079 (z : Root.Vector) : ℝ := v19053 z + v19071 z

noncomputable def v19080 (z : Root.Vector) : ℝ := v19055 z + v19073 z

noncomputable def v19081 (z : Root.Vector) : ℝ := v19057 z + v19075 z

noncomputable def v19082 (z : Root.Vector) : ℝ := v19059 z + v19077 z

noncomputable def v19083 (z : Root.Vector) : ℝ := v19047 z * v116 z

noncomputable def v19084 (z : Root.Vector) : ℝ := v112 z * v19078 z

noncomputable def v19085 (z : Root.Vector) : ℝ := v19083 z + v19084 z

noncomputable def v19086 (z : Root.Vector) : ℝ := v112 z * v19079 z

noncomputable def v19087 (z : Root.Vector) : ℝ := v19083 z + v19086 z

noncomputable def v19088 (z : Root.Vector) : ℝ := v112 z * v19080 z

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Upper.StressChart
end
