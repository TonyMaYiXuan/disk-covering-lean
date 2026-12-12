module

public import DiskCovering.N27.Lower.Candidate.Stress.StressCircuit
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Checks.Part00
public import DiskCovering.N27.Lower.Candidate.Stress.Certificates.Checks.Part01

@[expose] public section

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.Links.Upper.StressChart.Circuit
open DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Upper.StressChart (v0 v1 v10 v11 v12 v13 v14 v15 v16 v17 v18 v19 v2 v20 v21 v22 v3 v4 v5 v6 v7 v8 v9)
open Bounds.Upper.StressChart.Circuit (sb0 sb1 sb10 sb11 sb12 sb13 sb14 sb15 sb16 sb17 sb18 sb19 sb2 sb20 sb21 sb22 sb3 sb4 sb5 sb6 sb7 sb8 sb9)

abbrev b0 : Exact.Interval.Bounds := sb0
theorem range0 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b0 (v0 z) :=
  Exact.Interval.subset (by decide +kernel : Exact.Interval.CheckSubset (Root.inputBounds 0) b0) (hz 0)

abbrev b1 : Exact.Interval.Bounds := sb1
theorem range1 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b1 (v1 z) :=
  Exact.Interval.subset (by decide +kernel : Exact.Interval.CheckSubset (Root.inputBounds 1) b1) (hz 1)

abbrev b2 : Exact.Interval.Bounds := sb2
theorem range2 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b2 (v2 z) :=
  Exact.Interval.subset (by decide +kernel : Exact.Interval.CheckSubset (Root.inputBounds 2) b2) (hz 2)

abbrev b3 : Exact.Interval.Bounds := sb3
theorem range3 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b3 (v3 z) :=
  Exact.Interval.subset (by decide +kernel : Exact.Interval.CheckSubset (Root.inputBounds 3) b3) (hz 3)

abbrev b4 : Exact.Interval.Bounds := sb4
theorem range4 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b4 (v4 z) :=
  Exact.Interval.subset (by decide +kernel : Exact.Interval.CheckSubset (Root.inputBounds 4) b4) (hz 4)

abbrev b5 : Exact.Interval.Bounds := sb5
theorem range5 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b5 (v5 z) :=
  Exact.Interval.subset (by decide +kernel : Exact.Interval.CheckSubset (Root.inputBounds 5) b5) (hz 5)

abbrev b6 : Exact.Interval.Bounds := sb6
theorem range6 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b6 (v6 z) :=
  Exact.Interval.subset (by decide +kernel : Exact.Interval.CheckSubset (Root.inputBounds 6) b6) (hz 6)

abbrev b7 : Exact.Interval.Bounds := sb7
theorem range7 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b7 (v7 z) :=
  Exact.Interval.subset (by decide +kernel : Exact.Interval.CheckSubset (Root.inputBounds 7) b7) (hz 7)

abbrev b8 : Exact.Interval.Bounds := sb8
theorem range8 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b8 (v8 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC000.sound 8) (range0 z hz) (range0 z hz)

abbrev b9 : Exact.Interval.Bounds := sb9
theorem range9 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b9 (v9 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC000.sound 9) (range8 z hz) (range0 z hz)

abbrev b10 : Exact.Interval.Bounds := sb10
theorem range10 (z : Root.Vector) (_hz : Root.InBox z) : Exact.Interval.Contains b10 (v10 z) :=
  Exact.Interval.subset (Checks.Upper.StressChart.Circuit.SC000.sound 10) (Exact.Interval.constant (1 : ℚ))

abbrev b11 : Exact.Interval.Bounds := sb11
theorem range11 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b11 (v11 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC000.sound 11) (range9 z hz) (range10 z hz)

abbrev b12 : Exact.Interval.Bounds := sb12
theorem range12 (z : Root.Vector) (_hz : Root.InBox z) : Exact.Interval.Contains b12 (v12 z) :=
  Exact.Interval.subset (Checks.Upper.StressChart.Circuit.SC000.sound 12) (Exact.Interval.constant (3 : ℚ))

abbrev b13 : Exact.Interval.Bounds := sb13
theorem range13 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b13 (v13 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC000.sound 13) (range12 z hz) (range1 z hz)

abbrev b14 : Exact.Interval.Bounds := sb14
theorem range14 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b14 (v14 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC000.sound 14) (range13 z hz) (range1 z hz)

abbrev b15 : Exact.Interval.Bounds := sb15
theorem range15 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b15 (v15 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC000.sound 15) (range10 z hz) (range14 z hz)

abbrev b16 : Exact.Interval.Bounds := sb16
theorem range16 (z : Root.Vector) (_hz : Root.InBox z) : Exact.Interval.Contains b16 (v16 z) :=
  Exact.Interval.subset (Checks.Upper.StressChart.Circuit.SC000.sound 16) (Exact.Interval.constant (2 : ℚ))

abbrev b17 : Exact.Interval.Bounds := sb17
theorem range17 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b17 (v17 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC000.sound 17) (range0 z hz) (range16 z hz)

abbrev b18 : Exact.Interval.Bounds := sb18
theorem range18 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b18 (v18 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC000.sound 18) (range0 z hz) (range17 z hz)

abbrev b19 : Exact.Interval.Bounds := sb19
theorem range19 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b19 (v19 z) :=
  Exact.Interval.inv (Checks.Upper.StressChart.Circuit.SC000.sound 19) (range11 z hz)

abbrev b20 : Exact.Interval.Bounds := sb20
theorem range20 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b20 (v20 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC000.sound 20) (range18 z hz) (range19 z hz)

abbrev b21 : Exact.Interval.Bounds := sb21
theorem range21 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b21 (v21 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC000.sound 21) (range17 z hz) (range19 z hz)

abbrev b22 : Exact.Interval.Bounds := sb22
theorem range22 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b22 (v22 z) :=
  Exact.Interval.neg (Checks.Upper.StressChart.Circuit.SC000.sound 22) (range20 z hz)

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.Links.Upper.StressChart.Circuit
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.Links.Upper.StressChart.Circuit
open DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Upper.StressChart (v23 v24 v25 v26 v27 v28 v29 v30 v31 v32 v33 v34 v35 v36 v37 v38 v39 v40 v41 v42 v43 v44 v45)
open Bounds.Upper.StressChart.Circuit (sb23 sb24 sb25 sb26 sb27 sb28 sb29 sb30 sb31 sb32 sb33 sb34 sb35 sb36 sb37 sb38 sb39 sb40 sb41 sb42 sb43 sb44 sb45)

abbrev b23 : Exact.Interval.Bounds := sb23
theorem range23 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b23 (v23 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC001.sound 0) (range10 z hz) (range22 z hz)

abbrev b24 : Exact.Interval.Bounds := sb24
theorem range24 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b24 (v24 z) :=
  Exact.Interval.inv (Checks.Upper.StressChart.Circuit.SC001.sound 1) (range16 z hz)

abbrev b25 : Exact.Interval.Bounds := sb25
theorem range25 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b25 (v25 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC001.sound 2) (range23 z hz) (range24 z hz)

abbrev b26 : Exact.Interval.Bounds := sb26
theorem range26 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b26 (v26 z) :=
  Exact.Interval.neg (Checks.Upper.StressChart.Circuit.SC001.sound 3) (range14 z hz)

abbrev b27 : Exact.Interval.Bounds := sb27
theorem range27 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b27 (v27 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC001.sound 4) (range10 z hz) (range26 z hz)

abbrev b28 : Exact.Interval.Bounds := sb28
theorem range28 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b28 (v28 z) :=
  Exact.Interval.inv (Checks.Upper.StressChart.Circuit.SC001.sound 5) (range15 z hz)

abbrev b29 : Exact.Interval.Bounds := sb29
theorem range29 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b29 (v29 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC001.sound 6) (range27 z hz) (range28 z hz)

abbrev b30 : Exact.Interval.Bounds := sb30
theorem range30 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b30 (v30 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC001.sound 7) (range25 z hz) (range29 z hz)

abbrev b31 : Exact.Interval.Bounds := sb31
theorem range31 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b31 (v31 z) :=
  Exact.Interval.neg (Checks.Upper.StressChart.Circuit.SC001.sound 8) (range10 z hz)

abbrev b32 : Exact.Interval.Bounds := sb32
theorem range32 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b32 (v32 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC001.sound 9) (range20 z hz) (range31 z hz)

abbrev b33 : Exact.Interval.Bounds := sb33
theorem range33 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b33 (v33 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC001.sound 10) (range32 z hz) (range24 z hz)

abbrev b34 : Exact.Interval.Bounds := sb34
theorem range34 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b34 (v34 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC001.sound 11) (range16 z hz) (range1 z hz)

abbrev b35 : Exact.Interval.Bounds := sb35
theorem range35 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b35 (v35 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC001.sound 12) (range34 z hz) (range28 z hz)

abbrev b36 : Exact.Interval.Bounds := sb36
theorem range36 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b36 (v36 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC001.sound 13) (range33 z hz) (range35 z hz)

abbrev b37 : Exact.Interval.Bounds := sb37
theorem range37 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b37 (v37 z) :=
  Exact.Interval.neg (Checks.Upper.StressChart.Circuit.SC001.sound 14) (range30 z hz)

abbrev b38 : Exact.Interval.Bounds := sb38
theorem range38 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b38 (v38 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC001.sound 15) (range22 z hz) (range37 z hz)

abbrev b39 : Exact.Interval.Bounds := sb39
theorem range39 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b39 (v39 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC001.sound 16) (range12 z hz) (range36 z hz)

abbrev b40 : Exact.Interval.Bounds := sb40
theorem range40 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b40 (v40 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC001.sound 17) (range38 z hz) (range39 z hz)

abbrev b41 : Exact.Interval.Bounds := sb41
theorem range41 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b41 (v41 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC001.sound 18) (range12 z hz) (range3 z hz)

abbrev b42 : Exact.Interval.Bounds := sb42
theorem range42 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b42 (v42 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC001.sound 19) (range41 z hz) (range3 z hz)

abbrev b43 : Exact.Interval.Bounds := sb43
theorem range43 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b43 (v43 z) :=
  Exact.Interval.neg (Checks.Upper.StressChart.Circuit.SC001.sound 20) (range42 z hz)

abbrev b44 : Exact.Interval.Bounds := sb44
theorem range44 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b44 (v44 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC001.sound 21) (range10 z hz) (range43 z hz)

abbrev b45 : Exact.Interval.Bounds := sb45
theorem range45 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b45 (v45 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC001.sound 22) (range10 z hz) (range42 z hz)

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.Links.Upper.StressChart.Circuit
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.Links.Upper.StressChart.Circuit
open DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Upper.StressChart (v46 v47 v48 v49 v50 v51 v52 v53 v54 v55 v56 v57 v58 v59 v60 v61 v62 v63 v64 v65 v66 v67 v68 v69)
open Bounds.Upper.StressChart.Circuit (sb46 sb47 sb48 sb49 sb50 sb51 sb52 sb53 sb54 sb55 sb56 sb57 sb58 sb59 sb60 sb61 sb62 sb63 sb64 sb65 sb66 sb67 sb68 sb69)

abbrev b46 : Exact.Interval.Bounds := sb46
theorem range46 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b46 (v46 z) :=
  Exact.Interval.inv (Checks.Upper.StressChart.Circuit.SC001.sound 23) (range45 z hz)

abbrev b47 : Exact.Interval.Bounds := sb47
theorem range47 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b47 (v47 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC002.sound 0) (range44 z hz) (range46 z hz)

abbrev b48 : Exact.Interval.Bounds := sb48
theorem range48 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b48 (v48 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC002.sound 1) (range16 z hz) (range3 z hz)

abbrev b49 : Exact.Interval.Bounds := sb49
theorem range49 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b49 (v49 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC002.sound 2) (range48 z hz) (range46 z hz)

abbrev b50 : Exact.Interval.Bounds := sb50
theorem range50 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b50 (v50 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC002.sound 3) (range12 z hz) (range2 z hz)

abbrev b51 : Exact.Interval.Bounds := sb51
theorem range51 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b51 (v51 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC002.sound 4) (range50 z hz) (range2 z hz)

abbrev b52 : Exact.Interval.Bounds := sb52
theorem range52 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b52 (v52 z) :=
  Exact.Interval.neg (Checks.Upper.StressChart.Circuit.SC002.sound 5) (range51 z hz)

abbrev b53 : Exact.Interval.Bounds := sb53
theorem range53 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b53 (v53 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC002.sound 6) (range10 z hz) (range52 z hz)

abbrev b54 : Exact.Interval.Bounds := sb54
theorem range54 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b54 (v54 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC002.sound 7) (range10 z hz) (range51 z hz)

abbrev b55 : Exact.Interval.Bounds := sb55
theorem range55 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b55 (v55 z) :=
  Exact.Interval.inv (Checks.Upper.StressChart.Circuit.SC002.sound 8) (range54 z hz)

abbrev b56 : Exact.Interval.Bounds := sb56
theorem range56 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b56 (v56 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC002.sound 9) (range53 z hz) (range55 z hz)

abbrev b57 : Exact.Interval.Bounds := sb57
theorem range57 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b57 (v57 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC002.sound 10) (range16 z hz) (range2 z hz)

abbrev b58 : Exact.Interval.Bounds := sb58
theorem range58 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b58 (v58 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC002.sound 11) (range57 z hz) (range55 z hz)

abbrev b59 : Exact.Interval.Bounds := sb59
theorem range59 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b59 (v59 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC002.sound 12) (range21 z hz) (range56 z hz)

abbrev b60 : Exact.Interval.Bounds := sb60
theorem range60 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b60 (v60 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC002.sound 13) (range4 z hz) (range47 z hz)

abbrev b61 : Exact.Interval.Bounds := sb61
theorem range61 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b61 (v61 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC002.sound 14) (range10 z hz) (range60 z hz)

abbrev b62 : Exact.Interval.Bounds := sb62
theorem range62 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b62 (v62 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC002.sound 15) (range4 z hz) (range49 z hz)

abbrev b63 : Exact.Interval.Bounds := sb63
theorem range63 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b63 (v63 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC002.sound 16) (range61 z hz) (range61 z hz)

abbrev b64 : Exact.Interval.Bounds := sb64
theorem range64 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b64 (v64 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC002.sound 17) (range12 z hz) (range62 z hz)

abbrev b65 : Exact.Interval.Bounds := sb65
theorem range65 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b65 (v65 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC002.sound 18) (range64 z hz) (range62 z hz)

abbrev b66 : Exact.Interval.Bounds := sb66
theorem range66 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b66 (v66 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC002.sound 19) (range63 z hz) (range65 z hz)

abbrev b67 : Exact.Interval.Bounds := sb67
theorem range67 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b67 (v67 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC002.sound 20) (range16 z hz) (range61 z hz)

abbrev b68 : Exact.Interval.Bounds := sb68
theorem range68 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b68 (v68 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC002.sound 21) (range67 z hz) (range61 z hz)

abbrev b69 : Exact.Interval.Bounds := sb69
theorem range69 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b69 (v69 z) :=
  Exact.Interval.inv (Checks.Upper.StressChart.Circuit.SC002.sound 22) (range66 z hz)

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.Links.Upper.StressChart.Circuit
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.Links.Upper.StressChart.Circuit
open DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Upper.StressChart (v70 v71 v72 v73 v74 v75 v76 v77 v78 v79 v80 v81 v82 v83 v84 v85 v86 v87 v88 v89 v90 v91 v92)
open Bounds.Upper.StressChart.Circuit (sb70 sb71 sb72 sb73 sb74 sb75 sb76 sb77 sb78 sb79 sb80 sb81 sb82 sb83 sb84 sb85 sb86 sb87 sb88 sb89 sb90 sb91 sb92)

abbrev b70 : Exact.Interval.Bounds := sb70
theorem range70 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b70 (v70 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC003.sound 0) (range68 z hz) (range69 z hz)

abbrev b71 : Exact.Interval.Bounds := sb71
theorem range71 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b71 (v71 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC003.sound 1) (range70 z hz) (range31 z hz)

abbrev b72 : Exact.Interval.Bounds := sb72
theorem range72 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b72 (v72 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC003.sound 2) (range67 z hz) (range62 z hz)

abbrev b73 : Exact.Interval.Bounds := sb73
theorem range73 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b73 (v73 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC003.sound 3) (range72 z hz) (range69 z hz)

abbrev b74 : Exact.Interval.Bounds := sb74
theorem range74 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b74 (v74 z) :=
  Exact.Interval.neg (Checks.Upper.StressChart.Circuit.SC003.sound 4) (range59 z hz)

abbrev b75 : Exact.Interval.Bounds := sb75
theorem range75 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b75 (v75 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC003.sound 5) (range30 z hz) (range74 z hz)

abbrev b76 : Exact.Interval.Bounds := sb76
theorem range76 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b76 (v76 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC003.sound 6) (range4 z hz) (range75 z hz)

abbrev b77 : Exact.Interval.Bounds := sb77
theorem range77 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b77 (v77 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC003.sound 7) (range71 z hz) (range76 z hz)

abbrev b78 : Exact.Interval.Bounds := sb78
theorem range78 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b78 (v78 z) :=
  Exact.Interval.neg (Checks.Upper.StressChart.Circuit.SC003.sound 8) (range73 z hz)

abbrev b79 : Exact.Interval.Bounds := sb79
theorem range79 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b79 (v79 z) :=
  Exact.Interval.neg (Checks.Upper.StressChart.Circuit.SC003.sound 9) (range36 z hz)

abbrev b80 : Exact.Interval.Bounds := sb80
theorem range80 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b80 (v80 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC003.sound 10) (range58 z hz) (range79 z hz)

abbrev b81 : Exact.Interval.Bounds := sb81
theorem range81 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b81 (v81 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC003.sound 11) (range4 z hz) (range80 z hz)

abbrev b82 : Exact.Interval.Bounds := sb82
theorem range82 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b82 (v82 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC003.sound 12) (range78 z hz) (range81 z hz)

abbrev b83 : Exact.Interval.Bounds := sb83
theorem range83 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b83 (v83 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC003.sound 13) (range4 z hz) (range40 z hz)

abbrev b84 : Exact.Interval.Bounds := sb84
theorem range84 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b84 (v84 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC003.sound 14) (range4 z hz) (range20 z hz)

abbrev b85 : Exact.Interval.Bounds := sb85
theorem range85 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b85 (v85 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC003.sound 15) (range4 z hz) (range30 z hz)

abbrev b86 : Exact.Interval.Bounds := sb86
theorem range86 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b86 (v86 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC003.sound 16) (range4 z hz) (range36 z hz)

abbrev b87 : Exact.Interval.Bounds := sb87
theorem range87 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b87 (v87 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC003.sound 17) (range4 z hz) (range21 z hz)

abbrev b88 : Exact.Interval.Bounds := sb88
theorem range88 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b88 (v88 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC003.sound 18) (range77 z hz) (range71 z hz)

abbrev b89 : Exact.Interval.Bounds := sb89
theorem range89 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b89 (v89 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC003.sound 19) (range12 z hz) (range82 z hz)

abbrev b90 : Exact.Interval.Bounds := sb90
theorem range90 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b90 (v90 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC003.sound 20) (range89 z hz) (range78 z hz)

abbrev b91 : Exact.Interval.Bounds := sb91
theorem range91 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b91 (v91 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC003.sound 21) (range88 z hz) (range90 z hz)

abbrev b92 : Exact.Interval.Bounds := sb92
theorem range92 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b92 (v92 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC003.sound 22) (range16 z hz) (range91 z hz)

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.Links.Upper.StressChart.Circuit
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.Links.Upper.StressChart.Circuit
open DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Upper.StressChart (v100 v101 v102 v103 v112 v120 v121 v122 v123 v124 v125 v126 v127 v128 v129 v130 v93 v94 v95 v96 v97 v98 v99)
open Bounds.Upper.StressChart.Circuit (sb100 sb101 sb102 sb103 sb104 sb105 sb106 sb107 sb108 sb109 sb110 sb111 sb112 sb113 sb114 sb73 sb93 sb94 sb95 sb96 sb97 sb98 sb99)

abbrev b93 : Exact.Interval.Bounds := sb93
theorem range93 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b93 (v93 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC003.sound 23) (range77 z hz) (range77 z hz)

abbrev b94 : Exact.Interval.Bounds := sb94
theorem range94 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b94 (v94 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC004.sound 0) (range89 z hz) (range82 z hz)

abbrev b95 : Exact.Interval.Bounds := sb95
theorem range95 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b95 (v95 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC004.sound 1) (range93 z hz) (range94 z hz)

abbrev b96 : Exact.Interval.Bounds := sb96
theorem range96 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b96 (v96 z) :=
  Exact.Interval.inv (Checks.Upper.StressChart.Circuit.SC004.sound 2) (range95 z hz)

abbrev b97 : Exact.Interval.Bounds := sb97
theorem range97 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b97 (v97 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC004.sound 3) (range92 z hz) (range96 z hz)

abbrev b98 : Exact.Interval.Bounds := sb98
theorem range98 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b98 (v98 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC004.sound 4) (range97 z hz) (range77 z hz)

abbrev b99 : Exact.Interval.Bounds := sb99
theorem range99 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b99 (v99 z) :=
  Exact.Interval.neg (Checks.Upper.StressChart.Circuit.SC004.sound 5) (range71 z hz)

abbrev b100 : Exact.Interval.Bounds := sb100
theorem range100 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b100 (v100 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC004.sound 6) (range98 z hz) (range99 z hz)

abbrev b101 : Exact.Interval.Bounds := sb101
theorem range101 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b101 (v101 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC004.sound 7) (range97 z hz) (range82 z hz)

abbrev b102 : Exact.Interval.Bounds := sb73
theorem range102 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b102 (v102 z) :=
  Exact.Interval.neg (Checks.Upper.StressChart.Circuit.SC004.sound 8) (range78 z hz)

abbrev b103 : Exact.Interval.Bounds := sb102
theorem range103 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b103 (v103 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC004.sound 9) (range101 z hz) (range102 z hz)

abbrev b112 : Exact.Interval.Bounds := sb103
theorem range112 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b112 (v112 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC004.sound 10) (range16 z hz) (range4 z hz)

abbrev b120 : Exact.Interval.Bounds := sb104
theorem range120 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b120 (v120 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC004.sound 11) (range61 z hz) (range85 z hz)

abbrev b121 : Exact.Interval.Bounds := sb105
theorem range121 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b121 (v121 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC004.sound 12) (range4 z hz) (range59 z hz)

abbrev b122 : Exact.Interval.Bounds := sb106
theorem range122 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b122 (v122 z) :=
  Exact.Interval.neg (Checks.Upper.StressChart.Circuit.SC004.sound 13) (range121 z hz)

abbrev b123 : Exact.Interval.Bounds := sb107
theorem range123 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b123 (v123 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC004.sound 14) (range120 z hz) (range122 z hz)

abbrev b124 : Exact.Interval.Bounds := sb108
theorem range124 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b124 (v124 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC004.sound 15) (range62 z hz) (range86 z hz)

abbrev b125 : Exact.Interval.Bounds := sb109
theorem range125 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b125 (v125 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC004.sound 16) (range4 z hz) (range58 z hz)

abbrev b126 : Exact.Interval.Bounds := sb110
theorem range126 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b126 (v126 z) :=
  Exact.Interval.neg (Checks.Upper.StressChart.Circuit.SC004.sound 17) (range125 z hz)

abbrev b127 : Exact.Interval.Bounds := sb111
theorem range127 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b127 (v127 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC004.sound 18) (range124 z hz) (range126 z hz)

abbrev b128 : Exact.Interval.Bounds := sb112
theorem range128 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b128 (v128 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC004.sound 19) (range83 z hz) (range4 z hz)

abbrev b129 : Exact.Interval.Bounds := sb113
theorem range129 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b129 (v129 z) :=
  Exact.Interval.neg (Checks.Upper.StressChart.Circuit.SC004.sound 20) (range4 z hz)

abbrev b130 : Exact.Interval.Bounds := sb114
theorem range130 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b130 (v130 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC004.sound 21) (range87 z hz) (range129 z hz)

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.Links.Upper.StressChart.Circuit
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.Links.Upper.StressChart.Circuit
open DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Upper.StressChart (v131 v132 v133 v135 v136 v137 v138 v139 v140 v144 v145 v146 v147 v153 v154 v155 v156 v157 v161 v162 v163 v164 v173 v174)
open Bounds.Upper.StressChart.Circuit (sb115 sb116 sb117 sb118 sb119 sb12 sb120 sb121 sb41)

abbrev b131 : Exact.Interval.Bounds := sb115
theorem range131 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b131 (v131 z) :=
  Exact.Interval.neg (Checks.Upper.StressChart.Circuit.SC004.sound 22) (range84 z hz)

abbrev b132 : Exact.Interval.Bounds := sb116
theorem range132 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b132 (v132 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC005.sound 0) (range4 z hz) (range131 z hz)

abbrev b133 : Exact.Interval.Bounds := sb117
theorem range133 (z : Root.Vector) (_hz : Root.InBox z) : Exact.Interval.Contains b133 (v133 z) :=
  Exact.Interval.subset (Checks.Upper.StressChart.Circuit.SC005.sound 1) (Exact.Interval.constant (0 : ℚ))

abbrev b135 : Exact.Interval.Bounds := sb117
theorem range135 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b135 (v135 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC005.sound 2) (range133 z hz) (range3 z hz)

abbrev b136 : Exact.Interval.Bounds := sb117
theorem range136 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b136 (v136 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC005.sound 3) (range12 z hz) (range133 z hz)

abbrev b137 : Exact.Interval.Bounds := sb117
theorem range137 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b137 (v137 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC005.sound 4) (range135 z hz) (range136 z hz)

abbrev b138 : Exact.Interval.Bounds := sb117
theorem range138 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b138 (v138 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC005.sound 2) (range137 z hz) (range3 z hz)

abbrev b139 : Exact.Interval.Bounds := sb117
theorem range139 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b139 (v139 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC005.sound 5) (range41 z hz) (range133 z hz)

abbrev b140 : Exact.Interval.Bounds := sb117
theorem range140 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b140 (v140 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC005.sound 4) (range138 z hz) (range139 z hz)

abbrev b144 : Exact.Interval.Bounds := sb117
theorem range144 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b144 (v144 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC005.sound 4) (range133 z hz) (range140 z hz)

abbrev b145 : Exact.Interval.Bounds := sb117
theorem range145 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b145 (v145 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC005.sound 7) (range144 z hz) (range46 z hz)

abbrev b146 : Exact.Interval.Bounds := sb117
theorem range146 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b146 (v146 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC005.sound 7) (range145 z hz) (range46 z hz)

abbrev b147 : Exact.Interval.Bounds := sb117
theorem range147 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b147 (v147 z) :=
  Exact.Interval.neg (Checks.Upper.StressChart.Circuit.SC005.sound 6) (range146 z hz)

abbrev b153 : Exact.Interval.Bounds := sb12
theorem range153 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b153 (v153 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC005.sound 9) (range12 z hz) (range10 z hz)

abbrev b154 : Exact.Interval.Bounds := sb12
theorem range154 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b154 (v154 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC005.sound 10) (range135 z hz) (range153 z hz)

abbrev b155 : Exact.Interval.Bounds := sb41
theorem range155 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b155 (v155 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC001.sound 18) (range154 z hz) (range3 z hz)

abbrev b156 : Exact.Interval.Bounds := sb41
theorem range156 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b156 (v156 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC005.sound 11) (range41 z hz) (range10 z hz)

abbrev b157 : Exact.Interval.Bounds := sb118
theorem range157 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b157 (v157 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC005.sound 12) (range155 z hz) (range156 z hz)

abbrev b161 : Exact.Interval.Bounds := sb118
theorem range161 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b161 (v161 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC005.sound 13) (range133 z hz) (range157 z hz)

abbrev b162 : Exact.Interval.Bounds := sb119
theorem range162 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b162 (v162 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC005.sound 14) (range161 z hz) (range46 z hz)

abbrev b163 : Exact.Interval.Bounds := sb120
theorem range163 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b163 (v163 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC005.sound 15) (range162 z hz) (range46 z hz)

abbrev b164 : Exact.Interval.Bounds := sb121
theorem range164 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b164 (v164 z) :=
  Exact.Interval.neg (Checks.Upper.StressChart.Circuit.SC005.sound 16) (range163 z hz)

abbrev b173 : Exact.Interval.Bounds := sb117
theorem range173 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b173 (v173 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC005.sound 17) (range133 z hz) (range49 z hz)

abbrev b174 : Exact.Interval.Bounds := sb117
theorem range174 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b174 (v174 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC005.sound 18) (range16 z hz) (range133 z hz)

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.Links.Upper.StressChart.Circuit
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.Links.Upper.StressChart.Circuit
open DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Upper.StressChart (v175 v176 v177 v178 v179 v180 v181 v182 v183 v184 v185 v186 v187 v188 v189 v212 v215 v216 v217 v218 v219 v220 v221)
open Bounds.Upper.StressChart.Circuit (sb10 sb117 sb122 sb123 sb124 sb125 sb126 sb127 sb128 sb16 sb17 sb49)

abbrev b175 : Exact.Interval.Bounds := sb117
theorem range175 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b175 (v175 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC005.sound 4) (range135 z hz) (range174 z hz)

abbrev b176 : Exact.Interval.Bounds := sb117
theorem range176 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b176 (v176 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC005.sound 7) (range175 z hz) (range46 z hz)

abbrev b177 : Exact.Interval.Bounds := sb117
theorem range177 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b177 (v177 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC005.sound 19) (range48 z hz) (range147 z hz)

abbrev b178 : Exact.Interval.Bounds := sb117
theorem range178 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b178 (v178 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC005.sound 4) (range176 z hz) (range177 z hz)

abbrev b179 : Exact.Interval.Bounds := sb117
theorem range179 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b179 (v179 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC005.sound 8) (range4 z hz) (range178 z hz)

abbrev b180 : Exact.Interval.Bounds := sb117
theorem range180 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b180 (v180 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC005.sound 4) (range173 z hz) (range179 z hz)

abbrev b181 : Exact.Interval.Bounds := sb16
theorem range181 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b181 (v181 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC005.sound 20) (range16 z hz) (range10 z hz)

abbrev b182 : Exact.Interval.Bounds := sb16
theorem range182 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b182 (v182 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC005.sound 21) (range135 z hz) (range181 z hz)

abbrev b183 : Exact.Interval.Bounds := sb122
theorem range183 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b183 (v183 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC005.sound 22) (range182 z hz) (range46 z hz)

abbrev b184 : Exact.Interval.Bounds := sb123
theorem range184 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b184 (v184 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC005.sound 23) (range48 z hz) (range164 z hz)

abbrev b185 : Exact.Interval.Bounds := sb124
theorem range185 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b185 (v185 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC006.sound 0) (range183 z hz) (range184 z hz)

abbrev b186 : Exact.Interval.Bounds := sb125
theorem range186 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b186 (v186 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC006.sound 1) (range4 z hz) (range185 z hz)

abbrev b187 : Exact.Interval.Bounds := sb125
theorem range187 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b187 (v187 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC006.sound 2) (range173 z hz) (range186 z hz)

abbrev b188 : Exact.Interval.Bounds := sb49
theorem range188 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b188 (v188 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC006.sound 3) (range10 z hz) (range49 z hz)

abbrev b189 : Exact.Interval.Bounds := sb49
theorem range189 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b189 (v189 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC006.sound 4) (range188 z hz) (range179 z hz)

abbrev b212 : Exact.Interval.Bounds := sb117
theorem range212 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b212 (v212 z) :=
  Exact.Interval.neg (Checks.Upper.StressChart.Circuit.SC005.sound 6) (range133 z hz)

abbrev b215 : Exact.Interval.Bounds := sb17
theorem range215 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b215 (v215 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC006.sound 5) (range10 z hz) (range17 z hz)

abbrev b216 : Exact.Interval.Bounds := sb10
theorem range216 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b216 (v216 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC006.sound 6) (range10 z hz) (range133 z hz)

abbrev b217 : Exact.Interval.Bounds := sb126
theorem range217 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b217 (v217 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC006.sound 7) (range0 z hz) (range216 z hz)

abbrev b218 : Exact.Interval.Bounds := sb127
theorem range218 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b218 (v218 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC006.sound 8) (range215 z hz) (range217 z hz)

abbrev b219 : Exact.Interval.Bounds := sb128
theorem range219 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b219 (v219 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC006.sound 9) (range218 z hz) (range19 z hz)

abbrev b220 : Exact.Interval.Bounds := sb126
theorem range220 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b220 (v220 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC006.sound 10) (range10 z hz) (range0 z hz)

abbrev b221 : Exact.Interval.Bounds := sb126
theorem range221 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b221 (v221 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC006.sound 7) (range0 z hz) (range10 z hz)

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.Links.Upper.StressChart.Circuit
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.Links.Upper.StressChart.Circuit
open DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Upper.StressChart (v222 v223 v224 v225 v226 v227 v228 v229 v230 v231 v232 v233 v234 v235 v236 v237 v238 v239 v240 v241 v242 v243 v244)
open Bounds.Upper.StressChart.Circuit (sb117 sb129 sb130 sb131 sb132 sb133 sb134 sb135 sb136 sb137)

abbrev b222 : Exact.Interval.Bounds := sb129
theorem range222 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b222 (v222 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC006.sound 11) (range220 z hz) (range221 z hz)

abbrev b223 : Exact.Interval.Bounds := sb130
theorem range223 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b223 (v223 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC006.sound 12) (range222 z hz) (range10 z hz)

abbrev b224 : Exact.Interval.Bounds := sb130
theorem range224 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b224 (v224 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC006.sound 13) (range223 z hz) (range133 z hz)

abbrev b225 : Exact.Interval.Bounds := sb131
theorem range225 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b225 (v225 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC006.sound 14) (range224 z hz) (range19 z hz)

abbrev b226 : Exact.Interval.Bounds := sb132
theorem range226 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b226 (v226 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC006.sound 15) (range225 z hz) (range19 z hz)

abbrev b227 : Exact.Interval.Bounds := sb133
theorem range227 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b227 (v227 z) :=
  Exact.Interval.neg (Checks.Upper.StressChart.Circuit.SC006.sound 16) (range226 z hz)

abbrev b228 : Exact.Interval.Bounds := sb134
theorem range228 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b228 (v228 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC006.sound 17) (range18 z hz) (range227 z hz)

abbrev b229 : Exact.Interval.Bounds := sb135
theorem range229 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b229 (v229 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC006.sound 18) (range219 z hz) (range228 z hz)

abbrev b230 : Exact.Interval.Bounds := sb136
theorem range230 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b230 (v230 z) :=
  Exact.Interval.neg (Checks.Upper.StressChart.Circuit.SC006.sound 19) (range229 z hz)

abbrev b231 : Exact.Interval.Bounds := sb136
theorem range231 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b231 (v231 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC006.sound 20) (range133 z hz) (range230 z hz)

abbrev b232 : Exact.Interval.Bounds := sb137
theorem range232 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b232 (v232 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC006.sound 21) (range231 z hz) (range24 z hz)

abbrev b233 : Exact.Interval.Bounds := sb117
theorem range233 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b233 (v233 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC006.sound 22) (range133 z hz) (range24 z hz)

abbrev b234 : Exact.Interval.Bounds := sb117
theorem range234 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b234 (v234 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC006.sound 22) (range233 z hz) (range24 z hz)

abbrev b235 : Exact.Interval.Bounds := sb117
theorem range235 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b235 (v235 z) :=
  Exact.Interval.neg (Checks.Upper.StressChart.Circuit.SC005.sound 6) (range234 z hz)

abbrev b236 : Exact.Interval.Bounds := sb117
theorem range236 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b236 (v236 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC007.sound 0) (range23 z hz) (range235 z hz)

abbrev b237 : Exact.Interval.Bounds := sb137
theorem range237 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b237 (v237 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC007.sound 1) (range232 z hz) (range236 z hz)

abbrev b238 : Exact.Interval.Bounds := sb117
theorem range238 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b238 (v238 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC007.sound 2) (range133 z hz) (range1 z hz)

abbrev b239 : Exact.Interval.Bounds := sb117
theorem range239 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b239 (v239 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC005.sound 4) (range238 z hz) (range136 z hz)

abbrev b240 : Exact.Interval.Bounds := sb117
theorem range240 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b240 (v240 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC007.sound 2) (range239 z hz) (range1 z hz)

abbrev b241 : Exact.Interval.Bounds := sb117
theorem range241 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b241 (v241 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC007.sound 3) (range13 z hz) (range133 z hz)

abbrev b242 : Exact.Interval.Bounds := sb117
theorem range242 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b242 (v242 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC005.sound 4) (range240 z hz) (range241 z hz)

abbrev b243 : Exact.Interval.Bounds := sb117
theorem range243 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b243 (v243 z) :=
  Exact.Interval.neg (Checks.Upper.StressChart.Circuit.SC005.sound 6) (range242 z hz)

abbrev b244 : Exact.Interval.Bounds := sb117
theorem range244 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b244 (v244 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC005.sound 4) (range133 z hz) (range243 z hz)

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.Links.Upper.StressChart.Circuit
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.Links.Upper.StressChart.Circuit
open DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Upper.StressChart (v245 v246 v247 v248 v249 v250 v251 v252 v256 v257 v258 v259 v260 v264 v265 v266 v267 v276 v277 v278 v279 v280 v281 v282)
open Bounds.Upper.StressChart.Circuit (sb117 sb137)

abbrev b245 : Exact.Interval.Bounds := sb117
theorem range245 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b245 (v245 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC007.sound 4) (range244 z hz) (range28 z hz)

abbrev b246 : Exact.Interval.Bounds := sb117
theorem range246 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b246 (v246 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC005.sound 4) (range133 z hz) (range242 z hz)

abbrev b247 : Exact.Interval.Bounds := sb117
theorem range247 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b247 (v247 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC007.sound 4) (range246 z hz) (range28 z hz)

abbrev b248 : Exact.Interval.Bounds := sb117
theorem range248 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b248 (v248 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC007.sound 4) (range247 z hz) (range28 z hz)

abbrev b249 : Exact.Interval.Bounds := sb117
theorem range249 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b249 (v249 z) :=
  Exact.Interval.neg (Checks.Upper.StressChart.Circuit.SC005.sound 6) (range248 z hz)

abbrev b250 : Exact.Interval.Bounds := sb117
theorem range250 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b250 (v250 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC007.sound 5) (range27 z hz) (range249 z hz)

abbrev b251 : Exact.Interval.Bounds := sb117
theorem range251 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b251 (v251 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC005.sound 4) (range245 z hz) (range250 z hz)

abbrev b252 : Exact.Interval.Bounds := sb137
theorem range252 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b252 (v252 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC007.sound 1) (range237 z hz) (range251 z hz)

abbrev b256 : Exact.Interval.Bounds := sb117
theorem range256 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b256 (v256 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC007.sound 6) (range133 z hz) (range2 z hz)

abbrev b257 : Exact.Interval.Bounds := sb117
theorem range257 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b257 (v257 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC005.sound 4) (range256 z hz) (range136 z hz)

abbrev b258 : Exact.Interval.Bounds := sb117
theorem range258 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b258 (v258 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC007.sound 6) (range257 z hz) (range2 z hz)

abbrev b259 : Exact.Interval.Bounds := sb117
theorem range259 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b259 (v259 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC007.sound 7) (range50 z hz) (range133 z hz)

abbrev b260 : Exact.Interval.Bounds := sb117
theorem range260 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b260 (v260 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC005.sound 4) (range258 z hz) (range259 z hz)

abbrev b264 : Exact.Interval.Bounds := sb117
theorem range264 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b264 (v264 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC005.sound 4) (range133 z hz) (range260 z hz)

abbrev b265 : Exact.Interval.Bounds := sb117
theorem range265 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b265 (v265 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC007.sound 8) (range264 z hz) (range55 z hz)

abbrev b266 : Exact.Interval.Bounds := sb117
theorem range266 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b266 (v266 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC007.sound 8) (range265 z hz) (range55 z hz)

abbrev b267 : Exact.Interval.Bounds := sb117
theorem range267 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b267 (v267 z) :=
  Exact.Interval.neg (Checks.Upper.StressChart.Circuit.SC005.sound 6) (range266 z hz)

abbrev b276 : Exact.Interval.Bounds := sb117
theorem range276 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b276 (v276 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC007.sound 9) (range133 z hz) (range17 z hz)

abbrev b277 : Exact.Interval.Bounds := sb117
theorem range277 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b277 (v277 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC005.sound 4) (range133 z hz) (range133 z hz)

abbrev b278 : Exact.Interval.Bounds := sb117
theorem range278 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b278 (v278 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC007.sound 10) (range0 z hz) (range277 z hz)

abbrev b279 : Exact.Interval.Bounds := sb117
theorem range279 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b279 (v279 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC005.sound 4) (range276 z hz) (range278 z hz)

abbrev b280 : Exact.Interval.Bounds := sb117
theorem range280 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b280 (v280 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC007.sound 11) (range279 z hz) (range19 z hz)

abbrev b281 : Exact.Interval.Bounds := sb117
theorem range281 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b281 (v281 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC007.sound 12) (range133 z hz) (range0 z hz)

abbrev b282 : Exact.Interval.Bounds := sb117
theorem range282 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b282 (v282 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC007.sound 10) (range0 z hz) (range133 z hz)

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.Links.Upper.StressChart.Circuit
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.Links.Upper.StressChart.Circuit
open DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Upper.StressChart (v283 v284 v285 v286 v287 v288 v289 v290 v291 v292 v293 v294 v295 v296 v297 v298 v299 v300 v301 v302 v303 v304 v305)
open Bounds.Upper.StressChart.Circuit (sb117 sb12 sb13 sb138 sb139 sb140 sb141 sb142 sb143)

abbrev b283 : Exact.Interval.Bounds := sb117
theorem range283 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b283 (v283 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC005.sound 4) (range281 z hz) (range282 z hz)

abbrev b284 : Exact.Interval.Bounds := sb117
theorem range284 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b284 (v284 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC005.sound 4) (range283 z hz) (range133 z hz)

abbrev b285 : Exact.Interval.Bounds := sb117
theorem range285 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b285 (v285 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC005.sound 4) (range284 z hz) (range133 z hz)

abbrev b286 : Exact.Interval.Bounds := sb117
theorem range286 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b286 (v286 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC007.sound 11) (range285 z hz) (range19 z hz)

abbrev b287 : Exact.Interval.Bounds := sb117
theorem range287 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b287 (v287 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC007.sound 11) (range286 z hz) (range19 z hz)

abbrev b288 : Exact.Interval.Bounds := sb117
theorem range288 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b288 (v288 z) :=
  Exact.Interval.neg (Checks.Upper.StressChart.Circuit.SC005.sound 6) (range287 z hz)

abbrev b289 : Exact.Interval.Bounds := sb117
theorem range289 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b289 (v289 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC007.sound 13) (range18 z hz) (range288 z hz)

abbrev b290 : Exact.Interval.Bounds := sb117
theorem range290 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b290 (v290 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC005.sound 4) (range280 z hz) (range289 z hz)

abbrev b291 : Exact.Interval.Bounds := sb117
theorem range291 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b291 (v291 z) :=
  Exact.Interval.neg (Checks.Upper.StressChart.Circuit.SC005.sound 6) (range290 z hz)

abbrev b292 : Exact.Interval.Bounds := sb117
theorem range292 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b292 (v292 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC005.sound 4) (range133 z hz) (range291 z hz)

abbrev b293 : Exact.Interval.Bounds := sb117
theorem range293 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b293 (v293 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC006.sound 22) (range292 z hz) (range24 z hz)

abbrev b294 : Exact.Interval.Bounds := sb117
theorem range294 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b294 (v294 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC005.sound 4) (range293 z hz) (range236 z hz)

abbrev b295 : Exact.Interval.Bounds := sb12
theorem range295 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b295 (v295 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC005.sound 10) (range238 z hz) (range153 z hz)

abbrev b296 : Exact.Interval.Bounds := sb13
theorem range296 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b296 (v296 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC000.sound 13) (range295 z hz) (range1 z hz)

abbrev b297 : Exact.Interval.Bounds := sb13
theorem range297 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b297 (v297 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC007.sound 14) (range13 z hz) (range10 z hz)

abbrev b298 : Exact.Interval.Bounds := sb138
theorem range298 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b298 (v298 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC007.sound 15) (range296 z hz) (range297 z hz)

abbrev b299 : Exact.Interval.Bounds := sb139
theorem range299 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b299 (v299 z) :=
  Exact.Interval.neg (Checks.Upper.StressChart.Circuit.SC007.sound 16) (range298 z hz)

abbrev b300 : Exact.Interval.Bounds := sb139
theorem range300 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b300 (v300 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC007.sound 17) (range133 z hz) (range299 z hz)

abbrev b301 : Exact.Interval.Bounds := sb140
theorem range301 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b301 (v301 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC007.sound 18) (range300 z hz) (range28 z hz)

abbrev b302 : Exact.Interval.Bounds := sb138
theorem range302 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b302 (v302 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC007.sound 19) (range133 z hz) (range298 z hz)

abbrev b303 : Exact.Interval.Bounds := sb141
theorem range303 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b303 (v303 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC007.sound 20) (range302 z hz) (range28 z hz)

abbrev b304 : Exact.Interval.Bounds := sb142
theorem range304 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b304 (v304 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC007.sound 21) (range303 z hz) (range28 z hz)

abbrev b305 : Exact.Interval.Bounds := sb143
theorem range305 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b305 (v305 z) :=
  Exact.Interval.neg (Checks.Upper.StressChart.Circuit.SC007.sound 22) (range304 z hz)

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.Links.Upper.StressChart.Circuit
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.Links.Upper.StressChart.Circuit
open DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Upper.StressChart (v306 v307 v308 v318 v319 v320 v321 v322 v326 v327 v328 v329 v395 v396 v397 v398 v426 v427 v428 v429 v482 v483 v484)
open Bounds.Upper.StressChart.Circuit (sb117 sb12 sb144 sb145 sb147 sb148 sb149 sb150 sb152 sb153 sb154 sb156 sb16 sb50)

abbrev b306 : Exact.Interval.Bounds := sb144
theorem range306 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b306 (v306 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC007.sound 23) (range27 z hz) (range305 z hz)

abbrev b307 : Exact.Interval.Bounds := sb145
theorem range307 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b307 (v307 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC008.sound 0) (range301 z hz) (range306 z hz)

abbrev b308 : Exact.Interval.Bounds := sb145
theorem range308 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b308 (v308 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC008.sound 1) (range294 z hz) (range307 z hz)

abbrev b318 : Exact.Interval.Bounds := sb117
theorem range318 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b318 (v318 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC005.sound 4) (range294 z hz) (range251 z hz)

abbrev b319 : Exact.Interval.Bounds := sb12
theorem range319 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b319 (v319 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC005.sound 10) (range256 z hz) (range153 z hz)

abbrev b320 : Exact.Interval.Bounds := sb50
theorem range320 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b320 (v320 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC002.sound 3) (range319 z hz) (range2 z hz)

abbrev b321 : Exact.Interval.Bounds := sb50
theorem range321 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b321 (v321 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC008.sound 4) (range50 z hz) (range10 z hz)

abbrev b322 : Exact.Interval.Bounds := sb147
theorem range322 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b322 (v322 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC008.sound 5) (range320 z hz) (range321 z hz)

abbrev b326 : Exact.Interval.Bounds := sb147
theorem range326 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b326 (v326 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC008.sound 6) (range133 z hz) (range322 z hz)

abbrev b327 : Exact.Interval.Bounds := sb148
theorem range327 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b327 (v327 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC008.sound 7) (range326 z hz) (range55 z hz)

abbrev b328 : Exact.Interval.Bounds := sb149
theorem range328 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b328 (v328 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC008.sound 8) (range327 z hz) (range55 z hz)

abbrev b329 : Exact.Interval.Bounds := sb150
theorem range329 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b329 (v329 z) :=
  Exact.Interval.neg (Checks.Upper.StressChart.Circuit.SC008.sound 9) (range328 z hz)

abbrev b395 : Exact.Interval.Bounds := sb117
theorem range395 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b395 (v395 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC005.sound 4) (range256 z hz) (range174 z hz)

abbrev b396 : Exact.Interval.Bounds := sb117
theorem range396 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b396 (v396 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC007.sound 8) (range395 z hz) (range55 z hz)

abbrev b397 : Exact.Interval.Bounds := sb117
theorem range397 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b397 (v397 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC008.sound 10) (range57 z hz) (range267 z hz)

abbrev b398 : Exact.Interval.Bounds := sb117
theorem range398 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b398 (v398 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC005.sound 4) (range396 z hz) (range397 z hz)

abbrev b426 : Exact.Interval.Bounds := sb16
theorem range426 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b426 (v426 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC005.sound 21) (range256 z hz) (range181 z hz)

abbrev b427 : Exact.Interval.Bounds := sb152
theorem range427 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b427 (v427 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC008.sound 13) (range426 z hz) (range55 z hz)

abbrev b428 : Exact.Interval.Bounds := sb153
theorem range428 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b428 (v428 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC008.sound 14) (range57 z hz) (range329 z hz)

abbrev b429 : Exact.Interval.Bounds := sb154
theorem range429 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b429 (v429 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC008.sound 15) (range427 z hz) (range428 z hz)

abbrev b482 : Exact.Interval.Bounds := sb117
theorem range482 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b482 (v482 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC008.sound 18) (range133 z hz) (range20 z hz)

abbrev b483 : Exact.Interval.Bounds := sb156
theorem range483 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b483 (v483 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC008.sound 19) (range4 z hz) (range229 z hz)

abbrev b484 : Exact.Interval.Bounds := sb156
theorem range484 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b484 (v484 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC008.sound 20) (range482 z hz) (range483 z hz)

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.Links.Upper.StressChart.Circuit
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.Links.Upper.StressChart.Circuit
open DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Upper.StressChart (v485 v486 v487 v488 v489 v490 v491 v492 v493 v494 v495 v496 v497 v537 v538 v539 v545 v546 v552 v553 v733 v734 v735 v736)
open Bounds.Upper.StressChart.Circuit (sb107 sb117 sb146 sb151 sb155 sb157 sb20 sb30 sb31 sb58)

abbrev b485 : Exact.Interval.Bounds := sb117
theorem range485 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b485 (v485 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC005.sound 8) (range4 z hz) (range290 z hz)

abbrev b486 : Exact.Interval.Bounds := sb117
theorem range486 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b486 (v486 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC005.sound 4) (range482 z hz) (range485 z hz)

abbrev b487 : Exact.Interval.Bounds := sb20
theorem range487 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b487 (v487 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC008.sound 21) (range10 z hz) (range20 z hz)

abbrev b488 : Exact.Interval.Bounds := sb20
theorem range488 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b488 (v488 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC008.sound 22) (range487 z hz) (range485 z hz)

abbrev b489 : Exact.Interval.Bounds := sb117
theorem range489 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b489 (v489 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC009.sound 0) (range133 z hz) (range30 z hz)

abbrev b490 : Exact.Interval.Bounds := sb151
theorem range490 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b490 (v490 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC008.sound 11) (range4 z hz) (range252 z hz)

abbrev b491 : Exact.Interval.Bounds := sb151
theorem range491 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b491 (v491 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC008.sound 12) (range489 z hz) (range490 z hz)

abbrev b492 : Exact.Interval.Bounds := sb146
theorem range492 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b492 (v492 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC008.sound 2) (range4 z hz) (range308 z hz)

abbrev b493 : Exact.Interval.Bounds := sb146
theorem range493 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b493 (v493 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC008.sound 3) (range489 z hz) (range492 z hz)

abbrev b494 : Exact.Interval.Bounds := sb117
theorem range494 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b494 (v494 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC005.sound 8) (range4 z hz) (range318 z hz)

abbrev b495 : Exact.Interval.Bounds := sb117
theorem range495 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b495 (v495 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC005.sound 4) (range489 z hz) (range494 z hz)

abbrev b496 : Exact.Interval.Bounds := sb30
theorem range496 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b496 (v496 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC009.sound 1) (range10 z hz) (range30 z hz)

abbrev b497 : Exact.Interval.Bounds := sb30
theorem range497 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b497 (v497 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC009.sound 2) (range496 z hz) (range494 z hz)

abbrev b537 : Exact.Interval.Bounds := sb117
theorem range537 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b537 (v537 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC009.sound 3) (range133 z hz) (range58 z hz)

abbrev b538 : Exact.Interval.Bounds := sb117
theorem range538 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b538 (v538 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC005.sound 8) (range4 z hz) (range398 z hz)

abbrev b539 : Exact.Interval.Bounds := sb117
theorem range539 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b539 (v539 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC005.sound 4) (range537 z hz) (range538 z hz)

abbrev b545 : Exact.Interval.Bounds := sb155
theorem range545 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b545 (v545 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC008.sound 16) (range4 z hz) (range429 z hz)

abbrev b546 : Exact.Interval.Bounds := sb155
theorem range546 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b546 (v546 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC008.sound 17) (range537 z hz) (range545 z hz)

abbrev b552 : Exact.Interval.Bounds := sb58
theorem range552 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b552 (v552 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC009.sound 4) (range10 z hz) (range58 z hz)

abbrev b553 : Exact.Interval.Bounds := sb58
theorem range553 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b553 (v553 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC009.sound 5) (range552 z hz) (range538 z hz)

abbrev b733 : Exact.Interval.Bounds := sb107
theorem range733 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b733 (v733 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC009.sound 6) (range10 z hz) (range123 z hz)

abbrev b734 : Exact.Interval.Bounds := sb107
theorem range734 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b734 (v734 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC009.sound 7) (range133 z hz) (range733 z hz)

abbrev b735 : Exact.Interval.Bounds := sb31
theorem range735 (z : Root.Vector) (_hz : Root.InBox z) : Exact.Interval.Contains b735 (v735 z) :=
  Exact.Interval.subset (Checks.Upper.StressChart.Circuit.SC009.sound 8) (Exact.Interval.constant (-1 : ℚ))

abbrev b736 : Exact.Interval.Bounds := sb157
theorem range736 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b736 (v736 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC009.sound 9) (range735 z hz) (range61 z hz)

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.Links.Upper.StressChart.Circuit
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.Links.Upper.StressChart.Circuit
open DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Upper.StressChart (v737 v738 v739 v740 v741 v742 v743 v744 v745 v746 v747 v748 v749 v750 v751 v752 v753 v754 v755 v756 v757 v758 v759)
open Bounds.Upper.StressChart.Circuit (sb111 sb117 sb158 sb159 sb160 sb161 sb162 sb163 sb164 sb165 sb166 sb167)

abbrev b737 : Exact.Interval.Bounds := sb158
theorem range737 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b737 (v737 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC009.sound 10) (range734 z hz) (range736 z hz)

abbrev b738 : Exact.Interval.Bounds := sb111
theorem range738 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b738 (v738 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC009.sound 11) (range10 z hz) (range127 z hz)

abbrev b739 : Exact.Interval.Bounds := sb111
theorem range739 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b739 (v739 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC009.sound 12) (range133 z hz) (range738 z hz)

abbrev b740 : Exact.Interval.Bounds := sb159
theorem range740 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b740 (v740 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC009.sound 13) (range735 z hz) (range62 z hz)

abbrev b741 : Exact.Interval.Bounds := sb160
theorem range741 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b741 (v741 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC009.sound 14) (range739 z hz) (range740 z hz)

abbrev b742 : Exact.Interval.Bounds := sb161
theorem range742 (z : Root.Vector) (_hz : Root.InBox z) : Exact.Interval.Contains b742 (v742 z) :=
  Exact.Interval.subset (Checks.Upper.StressChart.Circuit.SC009.sound 15) (Exact.Interval.constant (-2 : ℚ))

abbrev b743 : Exact.Interval.Bounds := sb162
theorem range743 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b743 (v743 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC009.sound 16) (range742 z hz) (range737 z hz)

abbrev b744 : Exact.Interval.Bounds := sb117
theorem range744 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b744 (v744 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC009.sound 17) (range133 z hz) (range741 z hz)

abbrev b745 : Exact.Interval.Bounds := sb162
theorem range745 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b745 (v745 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC009.sound 18) (range743 z hz) (range744 z hz)

abbrev b746 : Exact.Interval.Bounds := sb162
theorem range746 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b746 (v746 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC009.sound 18) (range745 z hz) (range212 z hz)

abbrev b747 : Exact.Interval.Bounds := sb117
theorem range747 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b747 (v747 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC009.sound 19) (range133 z hz) (range737 z hz)

abbrev b748 : Exact.Interval.Bounds := sb163
theorem range748 (z : Root.Vector) (_hz : Root.InBox z) : Exact.Interval.Contains b748 (v748 z) :=
  Exact.Interval.subset (Checks.Upper.StressChart.Circuit.SC009.sound 20) (Exact.Interval.constant (-6 : ℚ))

abbrev b749 : Exact.Interval.Bounds := sb164
theorem range749 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b749 (v749 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC009.sound 21) (range748 z hz) (range741 z hz)

abbrev b750 : Exact.Interval.Bounds := sb164
theorem range750 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b750 (v750 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC009.sound 22) (range747 z hz) (range749 z hz)

abbrev b751 : Exact.Interval.Bounds := sb164
theorem range751 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b751 (v751 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC009.sound 23) (range750 z hz) (range212 z hz)

abbrev b752 : Exact.Interval.Bounds := sb117
theorem range752 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b752 (v752 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC005.sound 4) (range747 z hz) (range744 z hz)

abbrev b753 : Exact.Interval.Bounds := sb117
theorem range753 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b753 (v753 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC005.sound 4) (range752 z hz) (range212 z hz)

abbrev b754 : Exact.Interval.Bounds := sb165
theorem range754 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b754 (v754 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC010.sound 0) (range16 z hz) (range737 z hz)

abbrev b755 : Exact.Interval.Bounds := sb165
theorem range755 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b755 (v755 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC010.sound 1) (range754 z hz) (range744 z hz)

abbrev b756 : Exact.Interval.Bounds := sb165
theorem range756 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b756 (v756 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC010.sound 1) (range755 z hz) (range212 z hz)

abbrev b757 : Exact.Interval.Bounds := sb166
theorem range757 (z : Root.Vector) (_hz : Root.InBox z) : Exact.Interval.Contains b757 (v757 z) :=
  Exact.Interval.subset (Checks.Upper.StressChart.Circuit.SC010.sound 2) (Exact.Interval.constant (6 : ℚ))

abbrev b758 : Exact.Interval.Bounds := sb167
theorem range758 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b758 (v758 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC010.sound 3) (range757 z hz) (range741 z hz)

abbrev b759 : Exact.Interval.Bounds := sb167
theorem range759 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b759 (v759 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC010.sound 4) (range747 z hz) (range758 z hz)

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.Links.Upper.StressChart.Circuit
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.Links.Upper.StressChart.Circuit
open DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Upper.StressChart (v760 v761 v762 v763 v764 v765 v766 v767 v768 v769 v770 v771 v772 v773 v774 v775 v776 v777 v778 v779 v780 v781 v782)
open Bounds.Upper.StressChart.Circuit (sb117 sb167 sb168 sb169 sb170 sb171 sb172 sb173 sb174 sb175 sb176)

abbrev b760 : Exact.Interval.Bounds := sb167
theorem range760 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b760 (v760 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC010.sound 5) (range759 z hz) (range212 z hz)

abbrev b761 : Exact.Interval.Bounds := sb168
theorem range761 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b761 (v761 z) :=
  Exact.Interval.neg (Checks.Upper.StressChart.Circuit.SC010.sound 6) (range112 z hz)

abbrev b762 : Exact.Interval.Bounds := sb168
theorem range762 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b762 (v762 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC010.sound 7) (range752 z hz) (range761 z hz)

abbrev b763 : Exact.Interval.Bounds := sb169
theorem range763 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b763 (v763 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC010.sound 8) (range735 z hz) (range85 z hz)

abbrev b764 : Exact.Interval.Bounds := sb170
theorem range764 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b764 (v764 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC010.sound 9) (range734 z hz) (range763 z hz)

abbrev b765 : Exact.Interval.Bounds := sb171
theorem range765 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b765 (v765 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC010.sound 10) (range735 z hz) (range86 z hz)

abbrev b766 : Exact.Interval.Bounds := sb172
theorem range766 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b766 (v766 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC010.sound 11) (range739 z hz) (range765 z hz)

abbrev b767 : Exact.Interval.Bounds := sb117
theorem range767 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b767 (v767 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC010.sound 12) (range133 z hz) (range764 z hz)

abbrev b768 : Exact.Interval.Bounds := sb117
theorem range768 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b768 (v768 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC010.sound 13) (range133 z hz) (range766 z hz)

abbrev b769 : Exact.Interval.Bounds := sb117
theorem range769 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b769 (v769 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC005.sound 4) (range767 z hz) (range768 z hz)

abbrev b770 : Exact.Interval.Bounds := sb117
theorem range770 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b770 (v770 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC005.sound 4) (range769 z hz) (range212 z hz)

abbrev b771 : Exact.Interval.Bounds := sb173
theorem range771 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b771 (v771 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC010.sound 14) (range742 z hz) (range764 z hz)

abbrev b772 : Exact.Interval.Bounds := sb173
theorem range772 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b772 (v772 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC010.sound 15) (range771 z hz) (range768 z hz)

abbrev b773 : Exact.Interval.Bounds := sb173
theorem range773 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b773 (v773 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC010.sound 15) (range772 z hz) (range212 z hz)

abbrev b774 : Exact.Interval.Bounds := sb174
theorem range774 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b774 (v774 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC010.sound 16) (range748 z hz) (range766 z hz)

abbrev b775 : Exact.Interval.Bounds := sb174
theorem range775 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b775 (v775 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC010.sound 17) (range767 z hz) (range774 z hz)

abbrev b776 : Exact.Interval.Bounds := sb174
theorem range776 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b776 (v776 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC010.sound 18) (range775 z hz) (range212 z hz)

abbrev b777 : Exact.Interval.Bounds := sb175
theorem range777 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b777 (v777 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC010.sound 19) (range16 z hz) (range764 z hz)

abbrev b778 : Exact.Interval.Bounds := sb175
theorem range778 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b778 (v778 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC010.sound 20) (range777 z hz) (range768 z hz)

abbrev b779 : Exact.Interval.Bounds := sb175
theorem range779 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b779 (v779 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC010.sound 20) (range778 z hz) (range212 z hz)

abbrev b780 : Exact.Interval.Bounds := sb176
theorem range780 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b780 (v780 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC010.sound 21) (range757 z hz) (range766 z hz)

abbrev b781 : Exact.Interval.Bounds := sb176
theorem range781 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b781 (v781 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC010.sound 22) (range767 z hz) (range780 z hz)

abbrev b782 : Exact.Interval.Bounds := sb176
theorem range782 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b782 (v782 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC011.sound 0) (range781 z hz) (range212 z hz)

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.Links.Upper.StressChart.Circuit
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.Links.Upper.StressChart.Circuit
open DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Upper.StressChart (v783 v784 v785 v786 v787 v788 v789 v790 v791 v792 v793 v794 v795 v796 v797 v798 v799 v800 v801 v802 v803 v804 v805 v806)
open Bounds.Upper.StressChart.Circuit (sb105 sb109 sb117 sb168 sb177 sb178 sb179 sb180 sb181 sb182 sb183 sb82)

abbrev b783 : Exact.Interval.Bounds := sb168
theorem range783 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b783 (v783 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC010.sound 7) (range769 z hz) (range761 z hz)

abbrev b784 : Exact.Interval.Bounds := sb177
theorem range784 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b784 (v784 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC011.sound 1) (range735 z hz) (range77 z hz)

abbrev b785 : Exact.Interval.Bounds := sb178
theorem range785 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b785 (v785 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC011.sound 2) (range734 z hz) (range784 z hz)

abbrev b786 : Exact.Interval.Bounds := sb82
theorem range786 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b786 (v786 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC011.sound 3) (range10 z hz) (range82 z hz)

abbrev b787 : Exact.Interval.Bounds := sb179
theorem range787 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b787 (v787 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC011.sound 4) (range739 z hz) (range786 z hz)

abbrev b788 : Exact.Interval.Bounds := sb117
theorem range788 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b788 (v788 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC011.sound 5) (range133 z hz) (range785 z hz)

abbrev b789 : Exact.Interval.Bounds := sb117
theorem range789 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b789 (v789 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC011.sound 6) (range133 z hz) (range787 z hz)

abbrev b790 : Exact.Interval.Bounds := sb117
theorem range790 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b790 (v790 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC005.sound 4) (range788 z hz) (range789 z hz)

abbrev b791 : Exact.Interval.Bounds := sb117
theorem range791 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b791 (v791 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC005.sound 4) (range790 z hz) (range212 z hz)

abbrev b792 : Exact.Interval.Bounds := sb180
theorem range792 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b792 (v792 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC011.sound 7) (range742 z hz) (range785 z hz)

abbrev b793 : Exact.Interval.Bounds := sb180
theorem range793 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b793 (v793 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC011.sound 8) (range792 z hz) (range789 z hz)

abbrev b794 : Exact.Interval.Bounds := sb180
theorem range794 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b794 (v794 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC011.sound 8) (range793 z hz) (range212 z hz)

abbrev b795 : Exact.Interval.Bounds := sb181
theorem range795 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b795 (v795 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC011.sound 9) (range757 z hz) (range787 z hz)

abbrev b796 : Exact.Interval.Bounds := sb181
theorem range796 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b796 (v796 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC011.sound 10) (range788 z hz) (range795 z hz)

abbrev b797 : Exact.Interval.Bounds := sb181
theorem range797 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b797 (v797 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC011.sound 11) (range796 z hz) (range212 z hz)

abbrev b798 : Exact.Interval.Bounds := sb182
theorem range798 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b798 (v798 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC011.sound 12) (range16 z hz) (range785 z hz)

abbrev b799 : Exact.Interval.Bounds := sb182
theorem range799 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b799 (v799 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC011.sound 13) (range798 z hz) (range789 z hz)

abbrev b800 : Exact.Interval.Bounds := sb182
theorem range800 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b800 (v800 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC011.sound 13) (range799 z hz) (range212 z hz)

abbrev b801 : Exact.Interval.Bounds := sb168
theorem range801 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b801 (v801 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC010.sound 7) (range790 z hz) (range761 z hz)

abbrev b802 : Exact.Interval.Bounds := sb105
theorem range802 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b802 (v802 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC011.sound 14) (range10 z hz) (range121 z hz)

abbrev b803 : Exact.Interval.Bounds := sb105
theorem range803 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b803 (v803 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC011.sound 15) (range133 z hz) (range802 z hz)

abbrev b804 : Exact.Interval.Bounds := sb183
theorem range804 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b804 (v804 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC011.sound 16) (range803 z hz) (range736 z hz)

abbrev b805 : Exact.Interval.Bounds := sb109
theorem range805 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b805 (v805 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC011.sound 17) (range10 z hz) (range125 z hz)

abbrev b806 : Exact.Interval.Bounds := sb109
theorem range806 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b806 (v806 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC011.sound 18) (range133 z hz) (range805 z hz)

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.Links.Upper.StressChart.Circuit
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.Links.Upper.StressChart.Circuit
open DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Upper.StressChart (v807 v808 v809 v810 v811 v812 v813 v814 v815 v816 v817 v818 v819 v820 v821 v822 v823 v824 v825 v826 v827 v828 v829)
open Bounds.Upper.StressChart.Circuit (sb117 sb168 sb184 sb185 sb186 sb187 sb188 sb189 sb190)

abbrev b807 : Exact.Interval.Bounds := sb184
theorem range807 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b807 (v807 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC011.sound 19) (range806 z hz) (range740 z hz)

abbrev b808 : Exact.Interval.Bounds := sb185
theorem range808 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b808 (v808 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC011.sound 20) (range742 z hz) (range804 z hz)

abbrev b809 : Exact.Interval.Bounds := sb117
theorem range809 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b809 (v809 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC011.sound 21) (range133 z hz) (range807 z hz)

abbrev b810 : Exact.Interval.Bounds := sb185
theorem range810 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b810 (v810 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC011.sound 22) (range808 z hz) (range809 z hz)

abbrev b811 : Exact.Interval.Bounds := sb185
theorem range811 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b811 (v811 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC011.sound 22) (range810 z hz) (range212 z hz)

abbrev b812 : Exact.Interval.Bounds := sb117
theorem range812 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b812 (v812 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC011.sound 23) (range133 z hz) (range804 z hz)

abbrev b813 : Exact.Interval.Bounds := sb186
theorem range813 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b813 (v813 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC012.sound 0) (range748 z hz) (range807 z hz)

abbrev b814 : Exact.Interval.Bounds := sb186
theorem range814 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b814 (v814 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC012.sound 1) (range812 z hz) (range813 z hz)

abbrev b815 : Exact.Interval.Bounds := sb186
theorem range815 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b815 (v815 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC012.sound 2) (range814 z hz) (range212 z hz)

abbrev b816 : Exact.Interval.Bounds := sb117
theorem range816 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b816 (v816 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC005.sound 4) (range812 z hz) (range809 z hz)

abbrev b817 : Exact.Interval.Bounds := sb117
theorem range817 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b817 (v817 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC005.sound 4) (range816 z hz) (range212 z hz)

abbrev b818 : Exact.Interval.Bounds := sb187
theorem range818 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b818 (v818 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC012.sound 3) (range16 z hz) (range804 z hz)

abbrev b819 : Exact.Interval.Bounds := sb187
theorem range819 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b819 (v819 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC012.sound 4) (range818 z hz) (range809 z hz)

abbrev b820 : Exact.Interval.Bounds := sb187
theorem range820 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b820 (v820 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC012.sound 4) (range819 z hz) (range212 z hz)

abbrev b821 : Exact.Interval.Bounds := sb188
theorem range821 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b821 (v821 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC012.sound 5) (range757 z hz) (range807 z hz)

abbrev b822 : Exact.Interval.Bounds := sb188
theorem range822 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b822 (v822 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC012.sound 6) (range812 z hz) (range821 z hz)

abbrev b823 : Exact.Interval.Bounds := sb188
theorem range823 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b823 (v823 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC012.sound 7) (range822 z hz) (range212 z hz)

abbrev b824 : Exact.Interval.Bounds := sb168
theorem range824 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b824 (v824 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC010.sound 7) (range816 z hz) (range761 z hz)

abbrev b825 : Exact.Interval.Bounds := sb189
theorem range825 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b825 (v825 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC012.sound 8) (range803 z hz) (range763 z hz)

abbrev b826 : Exact.Interval.Bounds := sb190
theorem range826 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b826 (v826 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC012.sound 9) (range806 z hz) (range765 z hz)

abbrev b827 : Exact.Interval.Bounds := sb117
theorem range827 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b827 (v827 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC012.sound 10) (range133 z hz) (range825 z hz)

abbrev b828 : Exact.Interval.Bounds := sb117
theorem range828 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b828 (v828 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC012.sound 11) (range133 z hz) (range826 z hz)

abbrev b829 : Exact.Interval.Bounds := sb117
theorem range829 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b829 (v829 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC005.sound 4) (range827 z hz) (range828 z hz)

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.Links.Upper.StressChart.Circuit
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.Links.Upper.StressChart.Circuit
open DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Upper.StressChart (v830 v831 v832 v833 v834 v835 v836 v837 v838 v839 v840 v841 v842 v843 v844 v845 v846 v847 v848 v849 v850 v851 v852)
open Bounds.Upper.StressChart.Circuit (sb117 sb168 sb191 sb192 sb193 sb194 sb195 sb196 sb197)

abbrev b830 : Exact.Interval.Bounds := sb117
theorem range830 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b830 (v830 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC005.sound 4) (range829 z hz) (range212 z hz)

abbrev b831 : Exact.Interval.Bounds := sb191
theorem range831 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b831 (v831 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC012.sound 12) (range742 z hz) (range825 z hz)

abbrev b832 : Exact.Interval.Bounds := sb191
theorem range832 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b832 (v832 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC012.sound 13) (range831 z hz) (range828 z hz)

abbrev b833 : Exact.Interval.Bounds := sb191
theorem range833 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b833 (v833 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC012.sound 13) (range832 z hz) (range212 z hz)

abbrev b834 : Exact.Interval.Bounds := sb192
theorem range834 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b834 (v834 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC012.sound 14) (range748 z hz) (range826 z hz)

abbrev b835 : Exact.Interval.Bounds := sb192
theorem range835 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b835 (v835 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC012.sound 15) (range827 z hz) (range834 z hz)

abbrev b836 : Exact.Interval.Bounds := sb192
theorem range836 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b836 (v836 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC012.sound 16) (range835 z hz) (range212 z hz)

abbrev b837 : Exact.Interval.Bounds := sb193
theorem range837 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b837 (v837 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC012.sound 17) (range16 z hz) (range825 z hz)

abbrev b838 : Exact.Interval.Bounds := sb193
theorem range838 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b838 (v838 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC012.sound 18) (range837 z hz) (range828 z hz)

abbrev b839 : Exact.Interval.Bounds := sb193
theorem range839 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b839 (v839 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC012.sound 18) (range838 z hz) (range212 z hz)

abbrev b840 : Exact.Interval.Bounds := sb194
theorem range840 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b840 (v840 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC012.sound 19) (range757 z hz) (range826 z hz)

abbrev b841 : Exact.Interval.Bounds := sb194
theorem range841 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b841 (v841 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC012.sound 20) (range827 z hz) (range840 z hz)

abbrev b842 : Exact.Interval.Bounds := sb194
theorem range842 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b842 (v842 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC012.sound 21) (range841 z hz) (range212 z hz)

abbrev b843 : Exact.Interval.Bounds := sb168
theorem range843 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b843 (v843 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC010.sound 7) (range829 z hz) (range761 z hz)

abbrev b844 : Exact.Interval.Bounds := sb195
theorem range844 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b844 (v844 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC012.sound 22) (range735 z hz) (range87 z hz)

abbrev b845 : Exact.Interval.Bounds := sb196
theorem range845 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b845 (v845 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC013.sound 0) (range803 z hz) (range844 z hz)

abbrev b846 : Exact.Interval.Bounds := sb117
theorem range846 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b846 (v846 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC013.sound 1) (range133 z hz) (range845 z hz)

abbrev b847 : Exact.Interval.Bounds := sb117
theorem range847 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b847 (v847 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC013.sound 2) (range133 z hz) (range806 z hz)

abbrev b848 : Exact.Interval.Bounds := sb117
theorem range848 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b848 (v848 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC005.sound 4) (range846 z hz) (range847 z hz)

abbrev b849 : Exact.Interval.Bounds := sb117
theorem range849 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b849 (v849 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC005.sound 4) (range848 z hz) (range212 z hz)

abbrev b850 : Exact.Interval.Bounds := sb197
theorem range850 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b850 (v850 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC013.sound 3) (range742 z hz) (range845 z hz)

abbrev b851 : Exact.Interval.Bounds := sb197
theorem range851 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b851 (v851 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC013.sound 4) (range850 z hz) (range847 z hz)

abbrev b852 : Exact.Interval.Bounds := sb197
theorem range852 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b852 (v852 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC013.sound 4) (range851 z hz) (range212 z hz)

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.Links.Upper.StressChart.Circuit
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.Links.Upper.StressChart.Circuit
open DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Upper.StressChart (v853 v854 v855 v856 v857 v858 v859 v860 v861 v862 v863 v864 v865 v866 v867 v868 v869 v870 v871 v872 v873 v874 v875 v876)
open Bounds.Upper.StressChart.Circuit (sb117 sb168 sb198 sb199 sb200 sb201 sb202 sb203 sb204 sb205 sb206 sb207 sb208 sb209 sb24)

abbrev b853 : Exact.Interval.Bounds := sb198
theorem range853 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b853 (v853 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC013.sound 5) (range16 z hz) (range845 z hz)

abbrev b854 : Exact.Interval.Bounds := sb198
theorem range854 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b854 (v854 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC013.sound 6) (range853 z hz) (range847 z hz)

abbrev b855 : Exact.Interval.Bounds := sb198
theorem range855 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b855 (v855 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC013.sound 6) (range854 z hz) (range212 z hz)

abbrev b856 : Exact.Interval.Bounds := sb199
theorem range856 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b856 (v856 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC013.sound 7) (range757 z hz) (range806 z hz)

abbrev b857 : Exact.Interval.Bounds := sb199
theorem range857 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b857 (v857 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC013.sound 8) (range846 z hz) (range856 z hz)

abbrev b858 : Exact.Interval.Bounds := sb199
theorem range858 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b858 (v858 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC013.sound 9) (range857 z hz) (range212 z hz)

abbrev b859 : Exact.Interval.Bounds := sb168
theorem range859 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b859 (v859 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC010.sound 7) (range848 z hz) (range761 z hz)

abbrev b860 : Exact.Interval.Bounds := sb200
theorem range860 (z : Root.Vector) (_hz : Root.InBox z) : Exact.Interval.Contains b860 (v860 z) :=
  Exact.Interval.subset (Checks.Upper.StressChart.Circuit.SC013.sound 10) (Exact.Interval.constant ((-1 / 2) : ℚ))

abbrev b861 : Exact.Interval.Bounds := sb201
theorem range861 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b861 (v861 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC013.sound 11) (range860 z hz) (range128 z hz)

abbrev b862 : Exact.Interval.Bounds := sb201
theorem range862 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b862 (v862 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC013.sound 12) (range133 z hz) (range861 z hz)

abbrev b863 : Exact.Interval.Bounds := sb24
theorem range863 (z : Root.Vector) (_hz : Root.InBox z) : Exact.Interval.Contains b863 (v863 z) :=
  Exact.Interval.subset (Checks.Upper.StressChart.Circuit.SC013.sound 13) (Exact.Interval.constant ((1 / 2) : ℚ))

abbrev b864 : Exact.Interval.Bounds := sb202
theorem range864 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b864 (v864 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC013.sound 14) (range863 z hz) (range83 z hz)

abbrev b865 : Exact.Interval.Bounds := sb203
theorem range865 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b865 (v865 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC013.sound 15) (range862 z hz) (range864 z hz)

abbrev b866 : Exact.Interval.Bounds := sb117
theorem range866 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b866 (v866 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC013.sound 16) (range133 z hz) (range865 z hz)

abbrev b867 : Exact.Interval.Bounds := sb117
theorem range867 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b867 (v867 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC005.sound 4) (range866 z hz) (range866 z hz)

abbrev b868 : Exact.Interval.Bounds := sb117
theorem range868 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b868 (v868 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC005.sound 4) (range867 z hz) (range212 z hz)

abbrev b869 : Exact.Interval.Bounds := sb203
theorem range869 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b869 (v869 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC013.sound 17) (range10 z hz) (range865 z hz)

abbrev b870 : Exact.Interval.Bounds := sb204
theorem range870 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b870 (v870 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC013.sound 18) (range12 z hz) (range865 z hz)

abbrev b871 : Exact.Interval.Bounds := sb205
theorem range871 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b871 (v871 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC013.sound 19) (range869 z hz) (range870 z hz)

abbrev b872 : Exact.Interval.Bounds := sb205
theorem range872 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b872 (v872 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC013.sound 20) (range871 z hz) (range212 z hz)

abbrev b873 : Exact.Interval.Bounds := sb206
theorem range873 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b873 (v873 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC013.sound 21) (range735 z hz) (range865 z hz)

abbrev b874 : Exact.Interval.Bounds := sb207
theorem range874 (z : Root.Vector) (_hz : Root.InBox z) : Exact.Interval.Contains b874 (v874 z) :=
  Exact.Interval.subset (Checks.Upper.StressChart.Circuit.SC013.sound 22) (Exact.Interval.constant (-3 : ℚ))

abbrev b875 : Exact.Interval.Bounds := sb208
theorem range875 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b875 (v875 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC013.sound 23) (range874 z hz) (range865 z hz)

abbrev b876 : Exact.Interval.Bounds := sb209
theorem range876 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b876 (v876 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC014.sound 0) (range873 z hz) (range875 z hz)

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.Links.Upper.StressChart.Circuit
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.Links.Upper.StressChart.Circuit
open DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Upper.StressChart (v877 v878 v879 v880 v881 v882 v883 v884 v885 v886 v887 v888 v889 v890 v891 v892 v893 v894 v895 v896 v897 v898 v899)
open Bounds.Upper.StressChart.Circuit (sb114 sb117 sb168 sb209 sb210 sb211 sb212 sb213 sb214 sb215 sb216 sb217 sb86)

abbrev b877 : Exact.Interval.Bounds := sb209
theorem range877 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b877 (v877 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC014.sound 1) (range876 z hz) (range212 z hz)

abbrev b878 : Exact.Interval.Bounds := sb168
theorem range878 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b878 (v878 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC010.sound 7) (range867 z hz) (range761 z hz)

abbrev b879 : Exact.Interval.Bounds := sb210
theorem range879 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b879 (v879 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC014.sound 2) (range862 z hz) (range763 z hz)

abbrev b880 : Exact.Interval.Bounds := sb86
theorem range880 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b880 (v880 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC014.sound 3) (range10 z hz) (range86 z hz)

abbrev b881 : Exact.Interval.Bounds := sb211
theorem range881 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b881 (v881 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC014.sound 4) (range862 z hz) (range880 z hz)

abbrev b882 : Exact.Interval.Bounds := sb117
theorem range882 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b882 (v882 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC014.sound 5) (range133 z hz) (range879 z hz)

abbrev b883 : Exact.Interval.Bounds := sb117
theorem range883 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b883 (v883 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC014.sound 6) (range133 z hz) (range881 z hz)

abbrev b884 : Exact.Interval.Bounds := sb117
theorem range884 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b884 (v884 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC005.sound 4) (range882 z hz) (range883 z hz)

abbrev b885 : Exact.Interval.Bounds := sb117
theorem range885 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b885 (v885 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC005.sound 4) (range884 z hz) (range212 z hz)

abbrev b886 : Exact.Interval.Bounds := sb212
theorem range886 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b886 (v886 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC014.sound 7) (range742 z hz) (range879 z hz)

abbrev b887 : Exact.Interval.Bounds := sb212
theorem range887 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b887 (v887 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC014.sound 8) (range886 z hz) (range883 z hz)

abbrev b888 : Exact.Interval.Bounds := sb212
theorem range888 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b888 (v888 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC014.sound 8) (range887 z hz) (range212 z hz)

abbrev b889 : Exact.Interval.Bounds := sb213
theorem range889 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b889 (v889 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC014.sound 9) (range757 z hz) (range881 z hz)

abbrev b890 : Exact.Interval.Bounds := sb213
theorem range890 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b890 (v890 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC014.sound 10) (range882 z hz) (range889 z hz)

abbrev b891 : Exact.Interval.Bounds := sb213
theorem range891 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b891 (v891 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC014.sound 11) (range890 z hz) (range212 z hz)

abbrev b892 : Exact.Interval.Bounds := sb214
theorem range892 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b892 (v892 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC014.sound 12) (range735 z hz) (range879 z hz)

abbrev b893 : Exact.Interval.Bounds := sb215
theorem range893 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b893 (v893 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC014.sound 13) (range874 z hz) (range881 z hz)

abbrev b894 : Exact.Interval.Bounds := sb216
theorem range894 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b894 (v894 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC014.sound 14) (range892 z hz) (range893 z hz)

abbrev b895 : Exact.Interval.Bounds := sb216
theorem range895 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b895 (v895 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC014.sound 15) (range894 z hz) (range212 z hz)

abbrev b896 : Exact.Interval.Bounds := sb168
theorem range896 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b896 (v896 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC010.sound 7) (range884 z hz) (range761 z hz)

abbrev b897 : Exact.Interval.Bounds := sb114
theorem range897 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b897 (v897 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC014.sound 16) (range10 z hz) (range130 z hz)

abbrev b898 : Exact.Interval.Bounds := sb114
theorem range898 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b898 (v898 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC014.sound 17) (range133 z hz) (range897 z hz)

abbrev b899 : Exact.Interval.Bounds := sb217
theorem range899 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b899 (v899 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC014.sound 18) (range863 z hz) (range84 z hz)

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.Links.Upper.StressChart.Circuit
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.Links.Upper.StressChart.Circuit
open DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Upper.StressChart (v900 v901 v902 v903 v904 v905 v906 v907 v908 v909 v910 v911 v912 v913 v914 v915 v916 v917 v918 v919 v920 v921 v922)
open Bounds.Upper.StressChart.Circuit (sb117 sb168 sb218 sb219 sb220 sb221 sb222 sb223 sb224)

abbrev b900 : Exact.Interval.Bounds := sb218
theorem range900 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b900 (v900 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC014.sound 19) (range898 z hz) (range899 z hz)

abbrev b901 : Exact.Interval.Bounds := sb219
theorem range901 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b901 (v901 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC014.sound 20) (range860 z hz) (range84 z hz)

abbrev b902 : Exact.Interval.Bounds := sb219
theorem range902 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b902 (v902 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC014.sound 21) (range133 z hz) (range901 z hz)

abbrev b903 : Exact.Interval.Bounds := sb117
theorem range903 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b903 (v903 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC014.sound 22) (range133 z hz) (range900 z hz)

abbrev b904 : Exact.Interval.Bounds := sb117
theorem range904 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b904 (v904 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC015.sound 0) (range133 z hz) (range902 z hz)

abbrev b905 : Exact.Interval.Bounds := sb117
theorem range905 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b905 (v905 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC005.sound 4) (range903 z hz) (range904 z hz)

abbrev b906 : Exact.Interval.Bounds := sb117
theorem range906 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b906 (v906 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC005.sound 4) (range905 z hz) (range212 z hz)

abbrev b907 : Exact.Interval.Bounds := sb218
theorem range907 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b907 (v907 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC015.sound 1) (range10 z hz) (range900 z hz)

abbrev b908 : Exact.Interval.Bounds := sb220
theorem range908 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b908 (v908 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC015.sound 2) (range874 z hz) (range902 z hz)

abbrev b909 : Exact.Interval.Bounds := sb221
theorem range909 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b909 (v909 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC015.sound 3) (range907 z hz) (range908 z hz)

abbrev b910 : Exact.Interval.Bounds := sb221
theorem range910 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b910 (v910 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC015.sound 4) (range909 z hz) (range212 z hz)

abbrev b911 : Exact.Interval.Bounds := sb222
theorem range911 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b911 (v911 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC015.sound 5) (range16 z hz) (range900 z hz)

abbrev b912 : Exact.Interval.Bounds := sb222
theorem range912 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b912 (v912 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC015.sound 6) (range911 z hz) (range904 z hz)

abbrev b913 : Exact.Interval.Bounds := sb222
theorem range913 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b913 (v913 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC015.sound 6) (range912 z hz) (range212 z hz)

abbrev b914 : Exact.Interval.Bounds := sb168
theorem range914 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b914 (v914 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC010.sound 7) (range905 z hz) (range761 z hz)

abbrev b915 : Exact.Interval.Bounds := sb223
theorem range915 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b915 (v915 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC015.sound 7) (range898 z hz) (range844 z hz)

abbrev b916 : Exact.Interval.Bounds := sb117
theorem range916 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b916 (v916 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC015.sound 8) (range133 z hz) (range915 z hz)

abbrev b917 : Exact.Interval.Bounds := sb117
theorem range917 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b917 (v917 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC015.sound 9) (range133 z hz) (range133 z hz)

abbrev b918 : Exact.Interval.Bounds := sb117
theorem range918 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b918 (v918 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC005.sound 4) (range916 z hz) (range917 z hz)

abbrev b919 : Exact.Interval.Bounds := sb117
theorem range919 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b919 (v919 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC005.sound 4) (range918 z hz) (range212 z hz)

abbrev b920 : Exact.Interval.Bounds := sb224
theorem range920 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b920 (v920 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC015.sound 10) (range742 z hz) (range915 z hz)

abbrev b921 : Exact.Interval.Bounds := sb224
theorem range921 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b921 (v921 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC015.sound 11) (range920 z hz) (range917 z hz)

abbrev b922 : Exact.Interval.Bounds := sb224
theorem range922 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b922 (v922 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC015.sound 11) (range921 z hz) (range212 z hz)

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.Links.Upper.StressChart.Circuit
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.Links.Upper.StressChart.Circuit
open DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Upper.StressChart (v923 v924 v925 v926 v927 v928 v929 v930 v931 v932 v933 v934 v935 v936 v937 v938 v939 v940 v941 v942 v943 v944 v945 v946)
open Bounds.Upper.StressChart.Circuit (sb117 sb168 sb225 sb226 sb227 sb228 sb229 sb230 sb231 sb232 sb233)

abbrev b923 : Exact.Interval.Bounds := sb225
theorem range923 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b923 (v923 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC015.sound 12) (range16 z hz) (range915 z hz)

abbrev b924 : Exact.Interval.Bounds := sb225
theorem range924 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b924 (v924 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC015.sound 13) (range923 z hz) (range917 z hz)

abbrev b925 : Exact.Interval.Bounds := sb225
theorem range925 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b925 (v925 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC015.sound 13) (range924 z hz) (range212 z hz)

abbrev b926 : Exact.Interval.Bounds := sb168
theorem range926 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b926 (v926 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC010.sound 7) (range918 z hz) (range761 z hz)

abbrev b927 : Exact.Interval.Bounds := sb226
theorem range927 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b927 (v927 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC015.sound 14) (range863 z hz) (range132 z hz)

abbrev b928 : Exact.Interval.Bounds := sb226
theorem range928 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b928 (v928 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC015.sound 15) (range133 z hz) (range927 z hz)

abbrev b929 : Exact.Interval.Bounds := sb227
theorem range929 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b929 (v929 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC015.sound 16) (range928 z hz) (range899 z hz)

abbrev b930 : Exact.Interval.Bounds := sb228
theorem range930 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b930 (v930 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC015.sound 17) (range860 z hz) (range132 z hz)

abbrev b931 : Exact.Interval.Bounds := sb228
theorem range931 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b931 (v931 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC015.sound 18) (range133 z hz) (range930 z hz)

abbrev b932 : Exact.Interval.Bounds := sb229
theorem range932 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b932 (v932 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC015.sound 19) (range931 z hz) (range901 z hz)

abbrev b933 : Exact.Interval.Bounds := sb117
theorem range933 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b933 (v933 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC015.sound 20) (range133 z hz) (range929 z hz)

abbrev b934 : Exact.Interval.Bounds := sb117
theorem range934 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b934 (v934 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC015.sound 21) (range133 z hz) (range932 z hz)

abbrev b935 : Exact.Interval.Bounds := sb117
theorem range935 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b935 (v935 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC005.sound 4) (range933 z hz) (range934 z hz)

abbrev b936 : Exact.Interval.Bounds := sb117
theorem range936 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b936 (v936 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC005.sound 4) (range935 z hz) (range212 z hz)

abbrev b937 : Exact.Interval.Bounds := sb227
theorem range937 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b937 (v937 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC015.sound 22) (range10 z hz) (range929 z hz)

abbrev b938 : Exact.Interval.Bounds := sb230
theorem range938 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b938 (v938 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC015.sound 23) (range874 z hz) (range932 z hz)

abbrev b939 : Exact.Interval.Bounds := sb231
theorem range939 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b939 (v939 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC016.sound 0) (range937 z hz) (range938 z hz)

abbrev b940 : Exact.Interval.Bounds := sb231
theorem range940 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b940 (v940 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC016.sound 1) (range939 z hz) (range212 z hz)

abbrev b941 : Exact.Interval.Bounds := sb168
theorem range941 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b941 (v941 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC010.sound 7) (range935 z hz) (range761 z hz)

abbrev b942 : Exact.Interval.Bounds := sb232
theorem range942 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b942 (v942 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC016.sound 2) (range928 z hz) (range763 z hz)

abbrev b943 : Exact.Interval.Bounds := sb233
theorem range943 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b943 (v943 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC016.sound 3) (range931 z hz) (range765 z hz)

abbrev b944 : Exact.Interval.Bounds := sb117
theorem range944 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b944 (v944 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC016.sound 4) (range133 z hz) (range942 z hz)

abbrev b945 : Exact.Interval.Bounds := sb117
theorem range945 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b945 (v945 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC016.sound 5) (range133 z hz) (range943 z hz)

abbrev b946 : Exact.Interval.Bounds := sb117
theorem range946 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b946 (v946 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC005.sound 4) (range944 z hz) (range945 z hz)

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.Links.Upper.StressChart.Circuit
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.Links.Upper.StressChart.Circuit
open DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Upper.StressChart (v947 v948 v949 v950 v951 v952 v953 v954 v955 v956 v957 v958 v959 v960 v961 v962 v963 v964 v965 v966 v967 v968 v969)
open Bounds.Upper.StressChart.Circuit (sb117 sb159 sb168 sb232 sb234 sb235 sb236 sb237 sb238 sb239 sb240)

abbrev b947 : Exact.Interval.Bounds := sb117
theorem range947 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b947 (v947 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC005.sound 4) (range946 z hz) (range212 z hz)

abbrev b948 : Exact.Interval.Bounds := sb234
theorem range948 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b948 (v948 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC016.sound 6) (range742 z hz) (range942 z hz)

abbrev b949 : Exact.Interval.Bounds := sb234
theorem range949 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b949 (v949 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC016.sound 7) (range948 z hz) (range945 z hz)

abbrev b950 : Exact.Interval.Bounds := sb234
theorem range950 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b950 (v950 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC016.sound 7) (range949 z hz) (range212 z hz)

abbrev b951 : Exact.Interval.Bounds := sb235
theorem range951 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b951 (v951 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC016.sound 8) (range748 z hz) (range943 z hz)

abbrev b952 : Exact.Interval.Bounds := sb235
theorem range952 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b952 (v952 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC016.sound 9) (range944 z hz) (range951 z hz)

abbrev b953 : Exact.Interval.Bounds := sb235
theorem range953 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b953 (v953 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC016.sound 10) (range952 z hz) (range212 z hz)

abbrev b954 : Exact.Interval.Bounds := sb232
theorem range954 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b954 (v954 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC016.sound 11) (range10 z hz) (range942 z hz)

abbrev b955 : Exact.Interval.Bounds := sb236
theorem range955 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b955 (v955 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC016.sound 12) (range874 z hz) (range943 z hz)

abbrev b956 : Exact.Interval.Bounds := sb237
theorem range956 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b956 (v956 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC016.sound 13) (range954 z hz) (range955 z hz)

abbrev b957 : Exact.Interval.Bounds := sb237
theorem range957 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b957 (v957 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC016.sound 14) (range956 z hz) (range212 z hz)

abbrev b958 : Exact.Interval.Bounds := sb168
theorem range958 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b958 (v958 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC010.sound 7) (range946 z hz) (range761 z hz)

abbrev b959 : Exact.Interval.Bounds := sb238
theorem range959 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b959 (v959 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC016.sound 15) (range10 z hz) (range736 z hz)

abbrev b960 : Exact.Interval.Bounds := sb159
theorem range960 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b960 (v960 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC016.sound 16) (range133 z hz) (range740 z hz)

abbrev b961 : Exact.Interval.Bounds := sb239
theorem range961 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b961 (v961 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC016.sound 17) (range742 z hz) (range959 z hz)

abbrev b962 : Exact.Interval.Bounds := sb117
theorem range962 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b962 (v962 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC016.sound 18) (range133 z hz) (range960 z hz)

abbrev b963 : Exact.Interval.Bounds := sb239
theorem range963 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b963 (v963 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC016.sound 19) (range961 z hz) (range962 z hz)

abbrev b964 : Exact.Interval.Bounds := sb239
theorem range964 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b964 (v964 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC016.sound 19) (range963 z hz) (range212 z hz)

abbrev b965 : Exact.Interval.Bounds := sb117
theorem range965 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b965 (v965 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC016.sound 20) (range133 z hz) (range959 z hz)

abbrev b966 : Exact.Interval.Bounds := sb240
theorem range966 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b966 (v966 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC016.sound 21) (range748 z hz) (range960 z hz)

abbrev b967 : Exact.Interval.Bounds := sb240
theorem range967 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b967 (v967 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC016.sound 22) (range965 z hz) (range966 z hz)

abbrev b968 : Exact.Interval.Bounds := sb240
theorem range968 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b968 (v968 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC017.sound 0) (range967 z hz) (range212 z hz)

abbrev b969 : Exact.Interval.Bounds := sb117
theorem range969 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b969 (v969 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC005.sound 4) (range965 z hz) (range962 z hz)

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.Links.Upper.StressChart.Circuit
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.Links.Upper.StressChart.Circuit
open DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Upper.StressChart (v970 v971 v972 v973 v974 v975 v976 v977 v978 v979 v980 v981 v982 v983 v984 v985 v986 v987 v988 v989 v990 v991 v992)
open Bounds.Upper.StressChart.Circuit (sb117 sb168 sb241 sb242 sb243 sb244 sb245 sb246 sb71 sb73)

abbrev b970 : Exact.Interval.Bounds := sb117
theorem range970 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b970 (v970 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC005.sound 4) (range969 z hz) (range212 z hz)

abbrev b971 : Exact.Interval.Bounds := sb168
theorem range971 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b971 (v971 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC010.sound 7) (range969 z hz) (range761 z hz)

abbrev b972 : Exact.Interval.Bounds := sb71
theorem range972 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b972 (v972 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC017.sound 1) (range10 z hz) (range71 z hz)

abbrev b973 : Exact.Interval.Bounds := sb71
theorem range973 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b973 (v973 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC017.sound 2) (range133 z hz) (range972 z hz)

abbrev b974 : Exact.Interval.Bounds := sb241
theorem range974 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b974 (v974 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC017.sound 3) (range973 z hz) (range736 z hz)

abbrev b975 : Exact.Interval.Bounds := sb73
theorem range975 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b975 (v975 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC017.sound 4) (range10 z hz) (range73 z hz)

abbrev b976 : Exact.Interval.Bounds := sb73
theorem range976 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b976 (v976 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC017.sound 5) (range133 z hz) (range975 z hz)

abbrev b977 : Exact.Interval.Bounds := sb242
theorem range977 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b977 (v977 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC017.sound 6) (range976 z hz) (range740 z hz)

abbrev b978 : Exact.Interval.Bounds := sb243
theorem range978 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b978 (v978 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC017.sound 7) (range742 z hz) (range974 z hz)

abbrev b979 : Exact.Interval.Bounds := sb117
theorem range979 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b979 (v979 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC017.sound 8) (range133 z hz) (range977 z hz)

abbrev b980 : Exact.Interval.Bounds := sb243
theorem range980 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b980 (v980 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC017.sound 9) (range978 z hz) (range979 z hz)

abbrev b981 : Exact.Interval.Bounds := sb243
theorem range981 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b981 (v981 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC017.sound 9) (range980 z hz) (range212 z hz)

abbrev b982 : Exact.Interval.Bounds := sb117
theorem range982 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b982 (v982 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC017.sound 10) (range133 z hz) (range974 z hz)

abbrev b983 : Exact.Interval.Bounds := sb244
theorem range983 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b983 (v983 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC017.sound 11) (range748 z hz) (range977 z hz)

abbrev b984 : Exact.Interval.Bounds := sb244
theorem range984 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b984 (v984 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC017.sound 12) (range982 z hz) (range983 z hz)

abbrev b985 : Exact.Interval.Bounds := sb244
theorem range985 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b985 (v985 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC017.sound 13) (range984 z hz) (range212 z hz)

abbrev b986 : Exact.Interval.Bounds := sb117
theorem range986 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b986 (v986 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC005.sound 4) (range982 z hz) (range979 z hz)

abbrev b987 : Exact.Interval.Bounds := sb117
theorem range987 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b987 (v987 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC005.sound 4) (range986 z hz) (range212 z hz)

abbrev b988 : Exact.Interval.Bounds := sb245
theorem range988 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b988 (v988 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC017.sound 14) (range16 z hz) (range974 z hz)

abbrev b989 : Exact.Interval.Bounds := sb245
theorem range989 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b989 (v989 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC017.sound 15) (range988 z hz) (range979 z hz)

abbrev b990 : Exact.Interval.Bounds := sb245
theorem range990 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b990 (v990 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC017.sound 15) (range989 z hz) (range212 z hz)

abbrev b991 : Exact.Interval.Bounds := sb246
theorem range991 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b991 (v991 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC017.sound 16) (range757 z hz) (range977 z hz)

abbrev b992 : Exact.Interval.Bounds := sb246
theorem range992 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b992 (v992 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC017.sound 17) (range982 z hz) (range991 z hz)

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.Links.Upper.StressChart.Circuit
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.Links.Upper.StressChart.Circuit
open DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Upper.StressChart (v1000 v1001 v1002 v1003 v1004 v1005 v1006 v1007 v1008 v1009 v1010 v1011 v1012 v1013 v1014 v1015 v1016 v993 v994 v995 v996 v997 v998 v999)
open Bounds.Upper.StressChart.Circuit (sb100 sb102 sb117 sb168 sb246 sb247 sb248 sb249 sb250 sb251 sb252 sb253)

abbrev b993 : Exact.Interval.Bounds := sb246
theorem range993 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b993 (v993 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC017.sound 18) (range992 z hz) (range212 z hz)

abbrev b994 : Exact.Interval.Bounds := sb168
theorem range994 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b994 (v994 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC010.sound 7) (range986 z hz) (range761 z hz)

abbrev b995 : Exact.Interval.Bounds := sb247
theorem range995 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b995 (v995 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC017.sound 19) (range973 z hz) (range784 z hz)

abbrev b996 : Exact.Interval.Bounds := sb248
theorem range996 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b996 (v996 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC017.sound 20) (range976 z hz) (range786 z hz)

abbrev b997 : Exact.Interval.Bounds := sb117
theorem range997 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b997 (v997 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC017.sound 21) (range133 z hz) (range995 z hz)

abbrev b998 : Exact.Interval.Bounds := sb117
theorem range998 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b998 (v998 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC017.sound 22) (range133 z hz) (range996 z hz)

abbrev b999 : Exact.Interval.Bounds := sb117
theorem range999 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b999 (v999 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC005.sound 4) (range997 z hz) (range998 z hz)

abbrev b1000 : Exact.Interval.Bounds := sb117
theorem range1000 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b1000 (v1000 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC005.sound 4) (range999 z hz) (range212 z hz)

abbrev b1001 : Exact.Interval.Bounds := sb249
theorem range1001 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b1001 (v1001 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC017.sound 23) (range742 z hz) (range995 z hz)

abbrev b1002 : Exact.Interval.Bounds := sb249
theorem range1002 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b1002 (v1002 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC018.sound 0) (range1001 z hz) (range998 z hz)

abbrev b1003 : Exact.Interval.Bounds := sb249
theorem range1003 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b1003 (v1003 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC018.sound 0) (range1002 z hz) (range212 z hz)

abbrev b1004 : Exact.Interval.Bounds := sb250
theorem range1004 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b1004 (v1004 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC018.sound 1) (range757 z hz) (range996 z hz)

abbrev b1005 : Exact.Interval.Bounds := sb250
theorem range1005 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b1005 (v1005 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC018.sound 2) (range997 z hz) (range1004 z hz)

abbrev b1006 : Exact.Interval.Bounds := sb250
theorem range1006 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b1006 (v1006 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC018.sound 3) (range1005 z hz) (range212 z hz)

abbrev b1007 : Exact.Interval.Bounds := sb251
theorem range1007 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b1007 (v1007 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC018.sound 4) (range16 z hz) (range995 z hz)

abbrev b1008 : Exact.Interval.Bounds := sb251
theorem range1008 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b1008 (v1008 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC018.sound 5) (range1007 z hz) (range998 z hz)

abbrev b1009 : Exact.Interval.Bounds := sb251
theorem range1009 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b1009 (v1009 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC018.sound 5) (range1008 z hz) (range212 z hz)

abbrev b1010 : Exact.Interval.Bounds := sb168
theorem range1010 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b1010 (v1010 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC010.sound 7) (range999 z hz) (range761 z hz)

abbrev b1011 : Exact.Interval.Bounds := sb100
theorem range1011 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b1011 (v1011 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC018.sound 6) (range10 z hz) (range100 z hz)

abbrev b1012 : Exact.Interval.Bounds := sb100
theorem range1012 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b1012 (v1012 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC018.sound 7) (range133 z hz) (range1011 z hz)

abbrev b1013 : Exact.Interval.Bounds := sb252
theorem range1013 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b1013 (v1013 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC018.sound 8) (range1012 z hz) (range784 z hz)

abbrev b1014 : Exact.Interval.Bounds := sb102
theorem range1014 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b1014 (v1014 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC018.sound 9) (range10 z hz) (range103 z hz)

abbrev b1015 : Exact.Interval.Bounds := sb102
theorem range1015 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b1015 (v1015 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC018.sound 10) (range133 z hz) (range1014 z hz)

abbrev b1016 : Exact.Interval.Bounds := sb253
theorem range1016 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b1016 (v1016 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC018.sound 11) (range735 z hz) (range82 z hz)

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.Links.Upper.StressChart.Circuit
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.Links.Upper.StressChart.Circuit
open DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Upper.StressChart (v1017 v1018 v1019 v1020 v1021 v1022 v1023 v1024 v1025 v1026 v1027 v1028 v1029 v1030 v1031 v1032 v1033 v1034 v1035 v1036 v1037 v1038 v1039)
open Bounds.Upper.StressChart.Circuit (sb117 sb168 sb254 sb255 sb256 sb257 sb258 sb259 sb260)

abbrev b1017 : Exact.Interval.Bounds := sb254
theorem range1017 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b1017 (v1017 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC018.sound 12) (range1015 z hz) (range1016 z hz)

abbrev b1018 : Exact.Interval.Bounds := sb117
theorem range1018 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b1018 (v1018 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC018.sound 13) (range133 z hz) (range1013 z hz)

abbrev b1019 : Exact.Interval.Bounds := sb117
theorem range1019 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b1019 (v1019 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC018.sound 14) (range133 z hz) (range1017 z hz)

abbrev b1020 : Exact.Interval.Bounds := sb117
theorem range1020 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b1020 (v1020 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC005.sound 4) (range1018 z hz) (range1019 z hz)

abbrev b1021 : Exact.Interval.Bounds := sb117
theorem range1021 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b1021 (v1021 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC005.sound 4) (range1020 z hz) (range212 z hz)

abbrev b1022 : Exact.Interval.Bounds := sb255
theorem range1022 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b1022 (v1022 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC018.sound 15) (range742 z hz) (range1013 z hz)

abbrev b1023 : Exact.Interval.Bounds := sb255
theorem range1023 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b1023 (v1023 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC018.sound 16) (range1022 z hz) (range1019 z hz)

abbrev b1024 : Exact.Interval.Bounds := sb255
theorem range1024 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b1024 (v1024 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC018.sound 16) (range1023 z hz) (range212 z hz)

abbrev b1025 : Exact.Interval.Bounds := sb256
theorem range1025 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b1025 (v1025 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC018.sound 17) (range748 z hz) (range1017 z hz)

abbrev b1026 : Exact.Interval.Bounds := sb256
theorem range1026 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b1026 (v1026 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC018.sound 18) (range1018 z hz) (range1025 z hz)

abbrev b1027 : Exact.Interval.Bounds := sb256
theorem range1027 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b1027 (v1027 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC018.sound 19) (range1026 z hz) (range212 z hz)

abbrev b1028 : Exact.Interval.Bounds := sb257
theorem range1028 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b1028 (v1028 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC018.sound 20) (range16 z hz) (range1013 z hz)

abbrev b1029 : Exact.Interval.Bounds := sb257
theorem range1029 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b1029 (v1029 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC018.sound 21) (range1028 z hz) (range1019 z hz)

abbrev b1030 : Exact.Interval.Bounds := sb257
theorem range1030 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b1030 (v1030 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC018.sound 21) (range1029 z hz) (range212 z hz)

abbrev b1031 : Exact.Interval.Bounds := sb258
theorem range1031 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b1031 (v1031 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC018.sound 22) (range757 z hz) (range1017 z hz)

abbrev b1032 : Exact.Interval.Bounds := sb258
theorem range1032 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b1032 (v1032 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC019.sound 0) (range1018 z hz) (range1031 z hz)

abbrev b1033 : Exact.Interval.Bounds := sb258
theorem range1033 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b1033 (v1033 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC019.sound 1) (range1032 z hz) (range212 z hz)

abbrev b1034 : Exact.Interval.Bounds := sb168
theorem range1034 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b1034 (v1034 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC010.sound 7) (range1020 z hz) (range761 z hz)

abbrev b1035 : Exact.Interval.Bounds := sb259
theorem range1035 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b1035 (v1035 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC019.sound 2) (range1012 z hz) (range864 z hz)

abbrev b1036 : Exact.Interval.Bounds := sb260
theorem range1036 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b1036 (v1036 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC019.sound 3) (range1015 z hz) (range864 z hz)

abbrev b1037 : Exact.Interval.Bounds := sb117
theorem range1037 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b1037 (v1037 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC019.sound 4) (range133 z hz) (range1035 z hz)

abbrev b1038 : Exact.Interval.Bounds := sb117
theorem range1038 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b1038 (v1038 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC019.sound 5) (range133 z hz) (range1036 z hz)

abbrev b1039 : Exact.Interval.Bounds := sb117
theorem range1039 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b1039 (v1039 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC005.sound 4) (range1037 z hz) (range1038 z hz)

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.Links.Upper.StressChart.Circuit
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.Links.Upper.StressChart.Circuit
open DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Upper.StressChart (v1040 v1041 v1042 v1043 v1044 v1045 v1046 v1047 v1051 v1052 v1053 v1054 v1055 v1056 v1057 v1058 v1059 v1060 v1061 v1062 v1063 v1064 v1065)
open Bounds.Upper.StressChart.Circuit (sb117 sb168 sb259 sb261 sb262 sb263 sb264 sb265)

abbrev b1040 : Exact.Interval.Bounds := sb117
theorem range1040 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b1040 (v1040 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC005.sound 4) (range1039 z hz) (range212 z hz)

abbrev b1041 : Exact.Interval.Bounds := sb259
theorem range1041 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b1041 (v1041 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC019.sound 6) (range10 z hz) (range1035 z hz)

abbrev b1042 : Exact.Interval.Bounds := sb261
theorem range1042 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b1042 (v1042 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC019.sound 7) (range12 z hz) (range1036 z hz)

abbrev b1043 : Exact.Interval.Bounds := sb262
theorem range1043 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b1043 (v1043 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC019.sound 8) (range1041 z hz) (range1042 z hz)

abbrev b1044 : Exact.Interval.Bounds := sb262
theorem range1044 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b1044 (v1044 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC019.sound 9) (range1043 z hz) (range212 z hz)

abbrev b1045 : Exact.Interval.Bounds := sb263
theorem range1045 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b1045 (v1045 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC019.sound 10) (range16 z hz) (range1035 z hz)

abbrev b1046 : Exact.Interval.Bounds := sb263
theorem range1046 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b1046 (v1046 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC019.sound 11) (range1045 z hz) (range1038 z hz)

abbrev b1047 : Exact.Interval.Bounds := sb263
theorem range1047 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b1047 (v1047 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC019.sound 11) (range1046 z hz) (range212 z hz)

abbrev b1051 : Exact.Interval.Bounds := sb168
theorem range1051 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b1051 (v1051 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC010.sound 7) (range1039 z hz) (range761 z hz)

abbrev b1052 : Exact.Interval.Bounds := sb117
theorem range1052 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b1052 (v1052 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC019.sound 12) (range133 z hz) (range973 z hz)

abbrev b1053 : Exact.Interval.Bounds := sb117
theorem range1053 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b1053 (v1053 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC019.sound 13) (range133 z hz) (range976 z hz)

abbrev b1054 : Exact.Interval.Bounds := sb117
theorem range1054 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b1054 (v1054 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC005.sound 4) (range1052 z hz) (range1053 z hz)

abbrev b1055 : Exact.Interval.Bounds := sb117
theorem range1055 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b1055 (v1055 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC005.sound 4) (range1054 z hz) (range212 z hz)

abbrev b1056 : Exact.Interval.Bounds := sb264
theorem range1056 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b1056 (v1056 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC019.sound 14) (range16 z hz) (range973 z hz)

abbrev b1057 : Exact.Interval.Bounds := sb264
theorem range1057 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b1057 (v1057 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC019.sound 15) (range1056 z hz) (range1053 z hz)

abbrev b1058 : Exact.Interval.Bounds := sb264
theorem range1058 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b1058 (v1058 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC019.sound 15) (range1057 z hz) (range212 z hz)

abbrev b1059 : Exact.Interval.Bounds := sb265
theorem range1059 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b1059 (v1059 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC019.sound 16) (range757 z hz) (range976 z hz)

abbrev b1060 : Exact.Interval.Bounds := sb265
theorem range1060 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b1060 (v1060 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC019.sound 17) (range1052 z hz) (range1059 z hz)

abbrev b1061 : Exact.Interval.Bounds := sb265
theorem range1061 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b1061 (v1061 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC019.sound 18) (range1060 z hz) (range212 z hz)

abbrev b1062 : Exact.Interval.Bounds := sb117
theorem range1062 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b1062 (v1062 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC019.sound 19) (range133 z hz) (range1012 z hz)

abbrev b1063 : Exact.Interval.Bounds := sb117
theorem range1063 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b1063 (v1063 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC019.sound 20) (range133 z hz) (range1015 z hz)

abbrev b1064 : Exact.Interval.Bounds := sb117
theorem range1064 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b1064 (v1064 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC005.sound 4) (range1062 z hz) (range1063 z hz)

abbrev b1065 : Exact.Interval.Bounds := sb117
theorem range1065 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b1065 (v1065 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC005.sound 4) (range1064 z hz) (range212 z hz)

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.Links.Upper.StressChart.Circuit
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.Links.Upper.StressChart.Circuit
open DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Upper.StressChart (v1066 v1067 v1068 v1069 v1070 v1071 v1072 v1073 v1074 v1075 v1076 v1077 v1078 v1079 v1082 v1083 v1084 v1085 v1086 v1087 v1092 v1093 v1094 v1095)
open Bounds.Upper.StressChart.Circuit (sb117 sb180 sb181 sb182 sb197 sb198 sb205 sb266 sb267)

abbrev b1066 : Exact.Interval.Bounds := sb266
theorem range1066 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b1066 (v1066 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC019.sound 21) (range16 z hz) (range1012 z hz)

abbrev b1067 : Exact.Interval.Bounds := sb266
theorem range1067 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b1067 (v1067 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC019.sound 22) (range1066 z hz) (range1063 z hz)

abbrev b1068 : Exact.Interval.Bounds := sb266
theorem range1068 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b1068 (v1068 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC019.sound 22) (range1067 z hz) (range212 z hz)

abbrev b1069 : Exact.Interval.Bounds := sb267
theorem range1069 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b1069 (v1069 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC019.sound 23) (range757 z hz) (range1015 z hz)

abbrev b1070 : Exact.Interval.Bounds := sb267
theorem range1070 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b1070 (v1070 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC020.sound 0) (range1062 z hz) (range1069 z hz)

abbrev b1071 : Exact.Interval.Bounds := sb267
theorem range1071 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b1071 (v1071 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC020.sound 1) (range1070 z hz) (range212 z hz)

abbrev b1072 : Exact.Interval.Bounds := sb117
theorem range1072 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b1072 (v1072 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC020.sound 2) (range10 z hz) (range791 z hz)

abbrev b1073 : Exact.Interval.Bounds := sb117
theorem range1073 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b1073 (v1073 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC005.sound 4) (range133 z hz) (range1072 z hz)

abbrev b1074 : Exact.Interval.Bounds := sb180
theorem range1074 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b1074 (v1074 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC020.sound 3) (range10 z hz) (range794 z hz)

abbrev b1075 : Exact.Interval.Bounds := sb180
theorem range1075 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b1075 (v1075 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC020.sound 4) (range133 z hz) (range1074 z hz)

abbrev b1076 : Exact.Interval.Bounds := sb181
theorem range1076 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b1076 (v1076 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC020.sound 5) (range10 z hz) (range797 z hz)

abbrev b1077 : Exact.Interval.Bounds := sb181
theorem range1077 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b1077 (v1077 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC011.sound 10) (range133 z hz) (range1076 z hz)

abbrev b1078 : Exact.Interval.Bounds := sb182
theorem range1078 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b1078 (v1078 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC020.sound 6) (range10 z hz) (range800 z hz)

abbrev b1079 : Exact.Interval.Bounds := sb182
theorem range1079 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b1079 (v1079 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC020.sound 7) (range133 z hz) (range1078 z hz)

abbrev b1082 : Exact.Interval.Bounds := sb117
theorem range1082 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b1082 (v1082 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC020.sound 2) (range10 z hz) (range849 z hz)

abbrev b1083 : Exact.Interval.Bounds := sb117
theorem range1083 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b1083 (v1083 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC005.sound 4) (range133 z hz) (range1082 z hz)

abbrev b1084 : Exact.Interval.Bounds := sb197
theorem range1084 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b1084 (v1084 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC020.sound 8) (range10 z hz) (range852 z hz)

abbrev b1085 : Exact.Interval.Bounds := sb197
theorem range1085 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b1085 (v1085 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC020.sound 9) (range133 z hz) (range1084 z hz)

abbrev b1086 : Exact.Interval.Bounds := sb198
theorem range1086 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b1086 (v1086 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC020.sound 10) (range10 z hz) (range855 z hz)

abbrev b1087 : Exact.Interval.Bounds := sb198
theorem range1087 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b1087 (v1087 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC020.sound 11) (range133 z hz) (range1086 z hz)

abbrev b1092 : Exact.Interval.Bounds := sb117
theorem range1092 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b1092 (v1092 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC020.sound 2) (range10 z hz) (range868 z hz)

abbrev b1093 : Exact.Interval.Bounds := sb117
theorem range1093 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b1093 (v1093 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC005.sound 4) (range133 z hz) (range1092 z hz)

abbrev b1094 : Exact.Interval.Bounds := sb205
theorem range1094 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b1094 (v1094 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC020.sound 12) (range10 z hz) (range872 z hz)

abbrev b1095 : Exact.Interval.Bounds := sb205
theorem range1095 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b1095 (v1095 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC020.sound 13) (range133 z hz) (range1094 z hz)

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.Links.Upper.StressChart.Circuit
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.Links.Upper.StressChart.Circuit
open DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Upper.StressChart (v1096 v1097 v1100 v1101 v1104 v1105 v1106 v1107 v1110 v1111 v1114 v1115 v1118 v1119 v1120 v1121 v1122 v1123 v1126 v1127 v1128 v1129 v1132)
open Bounds.Upper.StressChart.Circuit (sb117 sb209 sb213 sb216 sb222 sb224 sb225 sb231)

abbrev b1096 : Exact.Interval.Bounds := sb209
theorem range1096 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b1096 (v1096 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC020.sound 14) (range10 z hz) (range877 z hz)

abbrev b1097 : Exact.Interval.Bounds := sb209
theorem range1097 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b1097 (v1097 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC020.sound 15) (range133 z hz) (range1096 z hz)

abbrev b1100 : Exact.Interval.Bounds := sb117
theorem range1100 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b1100 (v1100 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC020.sound 2) (range10 z hz) (range885 z hz)

abbrev b1101 : Exact.Interval.Bounds := sb117
theorem range1101 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b1101 (v1101 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC005.sound 4) (range133 z hz) (range1100 z hz)

abbrev b1104 : Exact.Interval.Bounds := sb213
theorem range1104 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b1104 (v1104 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC020.sound 16) (range10 z hz) (range891 z hz)

abbrev b1105 : Exact.Interval.Bounds := sb213
theorem range1105 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b1105 (v1105 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC014.sound 10) (range133 z hz) (range1104 z hz)

abbrev b1106 : Exact.Interval.Bounds := sb216
theorem range1106 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b1106 (v1106 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC020.sound 17) (range10 z hz) (range895 z hz)

abbrev b1107 : Exact.Interval.Bounds := sb216
theorem range1107 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b1107 (v1107 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC020.sound 18) (range133 z hz) (range1106 z hz)

abbrev b1110 : Exact.Interval.Bounds := sb117
theorem range1110 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b1110 (v1110 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC020.sound 2) (range10 z hz) (range906 z hz)

abbrev b1111 : Exact.Interval.Bounds := sb117
theorem range1111 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b1111 (v1111 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC005.sound 4) (range133 z hz) (range1110 z hz)

abbrev b1114 : Exact.Interval.Bounds := sb222
theorem range1114 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b1114 (v1114 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC020.sound 19) (range10 z hz) (range913 z hz)

abbrev b1115 : Exact.Interval.Bounds := sb222
theorem range1115 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b1115 (v1115 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC020.sound 20) (range133 z hz) (range1114 z hz)

abbrev b1118 : Exact.Interval.Bounds := sb117
theorem range1118 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b1118 (v1118 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC020.sound 2) (range10 z hz) (range919 z hz)

abbrev b1119 : Exact.Interval.Bounds := sb117
theorem range1119 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b1119 (v1119 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC005.sound 4) (range133 z hz) (range1118 z hz)

abbrev b1120 : Exact.Interval.Bounds := sb224
theorem range1120 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b1120 (v1120 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC020.sound 21) (range10 z hz) (range922 z hz)

abbrev b1121 : Exact.Interval.Bounds := sb224
theorem range1121 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b1121 (v1121 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC020.sound 22) (range133 z hz) (range1120 z hz)

abbrev b1122 : Exact.Interval.Bounds := sb225
theorem range1122 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b1122 (v1122 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC021.sound 0) (range10 z hz) (range925 z hz)

abbrev b1123 : Exact.Interval.Bounds := sb225
theorem range1123 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b1123 (v1123 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC021.sound 1) (range133 z hz) (range1122 z hz)

abbrev b1126 : Exact.Interval.Bounds := sb117
theorem range1126 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b1126 (v1126 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC020.sound 2) (range10 z hz) (range936 z hz)

abbrev b1127 : Exact.Interval.Bounds := sb117
theorem range1127 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b1127 (v1127 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC005.sound 4) (range133 z hz) (range1126 z hz)

abbrev b1128 : Exact.Interval.Bounds := sb231
theorem range1128 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b1128 (v1128 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC021.sound 2) (range10 z hz) (range940 z hz)

abbrev b1129 : Exact.Interval.Bounds := sb231
theorem range1129 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b1129 (v1129 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC021.sound 3) (range133 z hz) (range1128 z hz)

abbrev b1132 : Exact.Interval.Bounds := sb117
theorem range1132 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b1132 (v1132 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC020.sound 2) (range10 z hz) (range947 z hz)

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.Links.Upper.StressChart.Circuit
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.Links.Upper.StressChart.Circuit
open DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Upper.StressChart (v1133 v1136 v1137 v1138 v1139 v1142 v1143 v1146 v1147 v1150 v1151 v1154 v1155 v1156 v1157 v1158 v1159 v1162 v1163 v1164 v1165 v1166 v1167)
open Bounds.Upper.StressChart.Circuit (sb117 sb235 sb237 sb239 sb243 sb245 sb246 sb264 sb265)

abbrev b1133 : Exact.Interval.Bounds := sb117
theorem range1133 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b1133 (v1133 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC005.sound 4) (range133 z hz) (range1132 z hz)

abbrev b1136 : Exact.Interval.Bounds := sb235
theorem range1136 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b1136 (v1136 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC021.sound 4) (range10 z hz) (range953 z hz)

abbrev b1137 : Exact.Interval.Bounds := sb235
theorem range1137 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b1137 (v1137 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC016.sound 9) (range133 z hz) (range1136 z hz)

abbrev b1138 : Exact.Interval.Bounds := sb237
theorem range1138 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b1138 (v1138 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC021.sound 5) (range10 z hz) (range957 z hz)

abbrev b1139 : Exact.Interval.Bounds := sb237
theorem range1139 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b1139 (v1139 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC021.sound 6) (range133 z hz) (range1138 z hz)

abbrev b1142 : Exact.Interval.Bounds := sb239
theorem range1142 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b1142 (v1142 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC021.sound 7) (range10 z hz) (range964 z hz)

abbrev b1143 : Exact.Interval.Bounds := sb239
theorem range1143 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b1143 (v1143 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC021.sound 8) (range133 z hz) (range1142 z hz)

abbrev b1146 : Exact.Interval.Bounds := sb117
theorem range1146 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b1146 (v1146 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC020.sound 2) (range10 z hz) (range970 z hz)

abbrev b1147 : Exact.Interval.Bounds := sb117
theorem range1147 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b1147 (v1147 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC005.sound 4) (range133 z hz) (range1146 z hz)

abbrev b1150 : Exact.Interval.Bounds := sb243
theorem range1150 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b1150 (v1150 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC021.sound 9) (range10 z hz) (range981 z hz)

abbrev b1151 : Exact.Interval.Bounds := sb243
theorem range1151 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b1151 (v1151 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC021.sound 10) (range133 z hz) (range1150 z hz)

abbrev b1154 : Exact.Interval.Bounds := sb117
theorem range1154 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b1154 (v1154 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC020.sound 2) (range10 z hz) (range987 z hz)

abbrev b1155 : Exact.Interval.Bounds := sb117
theorem range1155 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b1155 (v1155 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC005.sound 4) (range133 z hz) (range1154 z hz)

abbrev b1156 : Exact.Interval.Bounds := sb245
theorem range1156 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b1156 (v1156 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC021.sound 11) (range10 z hz) (range990 z hz)

abbrev b1157 : Exact.Interval.Bounds := sb245
theorem range1157 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b1157 (v1157 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC021.sound 12) (range133 z hz) (range1156 z hz)

abbrev b1158 : Exact.Interval.Bounds := sb246
theorem range1158 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b1158 (v1158 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC021.sound 13) (range10 z hz) (range993 z hz)

abbrev b1159 : Exact.Interval.Bounds := sb246
theorem range1159 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b1159 (v1159 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC017.sound 17) (range133 z hz) (range1158 z hz)

abbrev b1162 : Exact.Interval.Bounds := sb117
theorem range1162 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b1162 (v1162 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC020.sound 2) (range10 z hz) (range1055 z hz)

abbrev b1163 : Exact.Interval.Bounds := sb117
theorem range1163 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b1163 (v1163 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC005.sound 4) (range133 z hz) (range1162 z hz)

abbrev b1164 : Exact.Interval.Bounds := sb264
theorem range1164 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b1164 (v1164 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC021.sound 14) (range10 z hz) (range1058 z hz)

abbrev b1165 : Exact.Interval.Bounds := sb264
theorem range1165 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b1165 (v1165 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC021.sound 15) (range133 z hz) (range1164 z hz)

abbrev b1166 : Exact.Interval.Bounds := sb265
theorem range1166 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b1166 (v1166 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC021.sound 16) (range10 z hz) (range1061 z hz)

abbrev b1167 : Exact.Interval.Bounds := sb265
theorem range1167 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b1167 (v1167 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC019.sound 17) (range133 z hz) (range1166 z hz)

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.Links.Upper.StressChart.Circuit
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.Links.Upper.StressChart.Circuit
open DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Upper.StressChart (v1168 v1169 v1170 v1171 v1172 v1173 v1174 v1175 v1176 v1177 v1181 v1182 v1183 v1186 v1187 v1188 v1189 v1190 v1191 v1192 v1193 v1194 v1202 v1203)
open Bounds.Upper.StressChart.Circuit (sb117 sb173 sb174 sb176 sb185 sb187 sb266 sb267)

abbrev b1168 : Exact.Interval.Bounds := sb117
theorem range1168 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b1168 (v1168 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC020.sound 2) (range10 z hz) (range1065 z hz)

abbrev b1169 : Exact.Interval.Bounds := sb117
theorem range1169 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b1169 (v1169 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC005.sound 4) (range133 z hz) (range1168 z hz)

abbrev b1170 : Exact.Interval.Bounds := sb266
theorem range1170 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b1170 (v1170 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC021.sound 17) (range10 z hz) (range1068 z hz)

abbrev b1171 : Exact.Interval.Bounds := sb266
theorem range1171 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b1171 (v1171 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC021.sound 18) (range133 z hz) (range1170 z hz)

abbrev b1172 : Exact.Interval.Bounds := sb267
theorem range1172 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b1172 (v1172 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC021.sound 19) (range10 z hz) (range1071 z hz)

abbrev b1173 : Exact.Interval.Bounds := sb267
theorem range1173 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b1173 (v1173 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC020.sound 0) (range133 z hz) (range1172 z hz)

abbrev b1174 : Exact.Interval.Bounds := sb185
theorem range1174 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b1174 (v1174 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC021.sound 20) (range10 z hz) (range811 z hz)

abbrev b1175 : Exact.Interval.Bounds := sb185
theorem range1175 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b1175 (v1175 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC021.sound 21) (range133 z hz) (range1174 z hz)

abbrev b1176 : Exact.Interval.Bounds := sb117
theorem range1176 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b1176 (v1176 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC021.sound 22) (range735 z hz) (range770 z hz)

abbrev b1177 : Exact.Interval.Bounds := sb185
theorem range1177 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b1177 (v1177 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC011.sound 22) (range1175 z hz) (range1176 z hz)

abbrev b1181 : Exact.Interval.Bounds := sb117
theorem range1181 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b1181 (v1181 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC020.sound 2) (range10 z hz) (range817 z hz)

abbrev b1182 : Exact.Interval.Bounds := sb117
theorem range1182 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b1182 (v1182 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC005.sound 4) (range133 z hz) (range1181 z hz)

abbrev b1183 : Exact.Interval.Bounds := sb117
theorem range1183 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b1183 (v1183 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC005.sound 4) (range1182 z hz) (range1176 z hz)

abbrev b1186 : Exact.Interval.Bounds := sb176
theorem range1186 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b1186 (v1186 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC021.sound 23) (range735 z hz) (range776 z hz)

abbrev b1187 : Exact.Interval.Bounds := sb176
theorem range1187 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b1187 (v1187 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC010.sound 22) (range1182 z hz) (range1186 z hz)

abbrev b1188 : Exact.Interval.Bounds := sb173
theorem range1188 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b1188 (v1188 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC022.sound 0) (range735 z hz) (range779 z hz)

abbrev b1189 : Exact.Interval.Bounds := sb173
theorem range1189 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b1189 (v1189 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC022.sound 1) (range1182 z hz) (range1188 z hz)

abbrev b1190 : Exact.Interval.Bounds := sb174
theorem range1190 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b1190 (v1190 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC022.sound 2) (range735 z hz) (range782 z hz)

abbrev b1191 : Exact.Interval.Bounds := sb174
theorem range1191 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b1191 (v1191 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC010.sound 17) (range1182 z hz) (range1190 z hz)

abbrev b1192 : Exact.Interval.Bounds := sb187
theorem range1192 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b1192 (v1192 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC022.sound 3) (range10 z hz) (range820 z hz)

abbrev b1193 : Exact.Interval.Bounds := sb187
theorem range1193 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b1193 (v1193 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC022.sound 4) (range133 z hz) (range1192 z hz)

abbrev b1194 : Exact.Interval.Bounds := sb187
theorem range1194 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b1194 (v1194 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC012.sound 4) (range1193 z hz) (range1176 z hz)

abbrev b1202 : Exact.Interval.Bounds := sb117
theorem range1202 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b1202 (v1202 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC020.sound 2) (range10 z hz) (range830 z hz)

abbrev b1203 : Exact.Interval.Bounds := sb117
theorem range1203 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b1203 (v1203 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC005.sound 4) (range133 z hz) (range1202 z hz)

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.Links.Upper.StressChart.Circuit
end

section
namespace DiskCovering.N27.Lower.Candidate.Stress.Certificates.Links.Upper.StressChart.Circuit
open DiskCovering.N27.Lower.Candidate.Stress.Certificates.Circuit.Upper.StressChart (v1204 v1205 v1208 v1209 v1213 v1214 v1215 v1216 v1217 v1218 v1219 v1220 v1221 v1222 v1230 v1231 v1232 v1234 v1235 v1236 v1237 v1238 v1239)
open Bounds.Upper.StressChart.Circuit (sb117 sb162 sb164 sb165 sb192 sb193 sb249 sb250)

abbrev b1204 : Exact.Interval.Bounds := sb165
theorem range1204 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b1204 (v1204 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC022.sound 5) (range735 z hz) (range746 z hz)

abbrev b1205 : Exact.Interval.Bounds := sb165
theorem range1205 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b1205 (v1205 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC022.sound 6) (range1203 z hz) (range1204 z hz)

abbrev b1208 : Exact.Interval.Bounds := sb117
theorem range1208 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b1208 (v1208 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC021.sound 22) (range735 z hz) (range753 z hz)

abbrev b1209 : Exact.Interval.Bounds := sb117
theorem range1209 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b1209 (v1209 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC005.sound 4) (range1203 z hz) (range1208 z hz)

abbrev b1213 : Exact.Interval.Bounds := sb192
theorem range1213 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b1213 (v1213 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC022.sound 7) (range10 z hz) (range836 z hz)

abbrev b1214 : Exact.Interval.Bounds := sb192
theorem range1214 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b1214 (v1214 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC012.sound 15) (range133 z hz) (range1213 z hz)

abbrev b1215 : Exact.Interval.Bounds := sb192
theorem range1215 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b1215 (v1215 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC012.sound 16) (range1214 z hz) (range1208 z hz)

abbrev b1216 : Exact.Interval.Bounds := sb162
theorem range1216 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b1216 (v1216 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC022.sound 8) (range735 z hz) (range756 z hz)

abbrev b1217 : Exact.Interval.Bounds := sb162
theorem range1217 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b1217 (v1217 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC022.sound 9) (range1203 z hz) (range1216 z hz)

abbrev b1218 : Exact.Interval.Bounds := sb164
theorem range1218 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b1218 (v1218 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC022.sound 10) (range735 z hz) (range760 z hz)

abbrev b1219 : Exact.Interval.Bounds := sb164
theorem range1219 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b1219 (v1219 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC009.sound 22) (range1203 z hz) (range1218 z hz)

abbrev b1220 : Exact.Interval.Bounds := sb193
theorem range1220 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b1220 (v1220 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC022.sound 11) (range10 z hz) (range839 z hz)

abbrev b1221 : Exact.Interval.Bounds := sb193
theorem range1221 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b1221 (v1221 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC022.sound 12) (range133 z hz) (range1220 z hz)

abbrev b1222 : Exact.Interval.Bounds := sb193
theorem range1222 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b1222 (v1222 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC012.sound 18) (range1221 z hz) (range1208 z hz)

abbrev b1230 : Exact.Interval.Bounds := sb117
theorem range1230 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b1230 (v1230 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC020.sound 2) (range10 z hz) (range1000 z hz)

abbrev b1231 : Exact.Interval.Bounds := sb117
theorem range1231 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b1231 (v1231 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC005.sound 4) (range133 z hz) (range1230 z hz)

abbrev b1232 : Exact.Interval.Bounds := sb165
theorem range1232 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b1232 (v1232 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC022.sound 6) (range1231 z hz) (range1204 z hz)

abbrev b1234 : Exact.Interval.Bounds := sb249
theorem range1234 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b1234 (v1234 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC022.sound 13) (range10 z hz) (range1003 z hz)

abbrev b1235 : Exact.Interval.Bounds := sb249
theorem range1235 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b1235 (v1235 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC022.sound 14) (range133 z hz) (range1234 z hz)

abbrev b1236 : Exact.Interval.Bounds := sb249
theorem range1236 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b1236 (v1236 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC018.sound 0) (range1235 z hz) (range1208 z hz)

abbrev b1237 : Exact.Interval.Bounds := sb250
theorem range1237 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b1237 (v1237 z) :=
  Exact.Interval.mul (Checks.Upper.StressChart.Circuit.SC022.sound 15) (range10 z hz) (range1006 z hz)

abbrev b1238 : Exact.Interval.Bounds := sb250
theorem range1238 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b1238 (v1238 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC018.sound 2) (range133 z hz) (range1237 z hz)

abbrev b1239 : Exact.Interval.Bounds := sb250
theorem range1239 (z : Root.Vector) (hz : Root.InBox z) : Exact.Interval.Contains b1239 (v1239 z) :=
  Exact.Interval.add (Checks.Upper.StressChart.Circuit.SC018.sound 3) (range1238 z hz) (range1208 z hz)

end DiskCovering.N27.Lower.Candidate.Stress.Certificates.Links.Upper.StressChart.Circuit
end
