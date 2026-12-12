module

public import DiskCovering.N26.Upper.Patches
public import DiskCovering.Exact.Interval.IntervalArithmetic

@[expose] public section

namespace DiskCovering.N26.Upper
open Geometry.Basic (cross dot length vsub)
open Exact.Interval

def ib (scale : ℕ) (a b : ℤ) : Bounds := ⟨(a : ℚ)/scale,(b : ℚ)/scale⟩

private theorem bsub {a b c : Bounds} {x y : ℝ}
    (h : CheckSubset (subBounds a b) c) (hx : Contains a x) (hy : Contains b y) :
    Contains c (x-y) := subset h (subBounds_contains hx hy)
private theorem bdiv {a b c : Bounds} {x y : ℝ}
    (hn : 0 < b.lo ∨ b.hi < 0)
    (h : CheckMul a ⟨b.hi⁻¹,b.lo⁻¹⟩ c) (hx : Contains a x) (hy : Contains b y) :
    Contains c (x/y) := by
  have hi : CheckInv b ⟨b.hi⁻¹,b.lo⁻¹⟩ := ⟨hn,le_rfl,le_rfl⟩
  simpa only [div_eq_mul_inv] using mul h hx (inv hi hy)
private theorem bsq {a c : Bounds} {x : ℝ} (h : CheckMul a a c) (hx : Contains a x) :
    Contains c (x^2) := by simpa only [pow_two] using mul h hx hx

def vertexBounds : ℕ → Bounds × Bounds
  | 0 => ⟨(ib 100000 97206 97207),(ib 100000 0 0)⟩
  | 1 => ⟨(ib 100000 76080 76081),(ib 100000 33693 33694)⟩
  | 2 => ⟨(ib 100000 62152 62153),(ib 100000 67533 67534)⟩
  | 3 => ⟨(ib 100000 28576 28577),(ib 100000 75807 75808)⟩
  | 4 => ⟨(ib 100000 0 0),(ib 100000 86538 86539)⟩
  | 5 => ⟨(ib 100000 (-28577) (-28576)),(ib 100000 75807 75808)⟩
  | 6 => ⟨(ib 100000 (-62153) (-62152)),(ib 100000 67533 67534)⟩
  | 7 => ⟨(ib 100000 (-76081) (-76080)),(ib 100000 33693 33694)⟩
  | 8 => ⟨(ib 100000 (-97207) (-97206)),(ib 100000 0 0)⟩
  | 9 => ⟨(ib 100000 (-76081) (-76080)),(ib 100000 (-33694) (-33693))⟩
  | 10 => ⟨(ib 100000 (-62153) (-62152)),(ib 100000 (-67534) (-67533))⟩
  | 11 => ⟨(ib 100000 (-28577) (-28576)),(ib 100000 (-75808) (-75807))⟩
  | 12 => ⟨(ib 100000 0 0),(ib 100000 (-86539) (-86538))⟩
  | 13 => ⟨(ib 100000 28576 28577),(ib 100000 (-75808) (-75807))⟩
  | 14 => ⟨(ib 100000 62152 62153),(ib 100000 (-67534) (-67533))⟩
  | 15 => ⟨(ib 100000 76080 76081),(ib 100000 (-33694) (-33693))⟩
  | 16 => ⟨(ib 100000 54953 54954),(ib 100000 0 0)⟩
  | 17 => ⟨(ib 100000 34397 34398),(ib 100000 34795 34796)⟩
  | 18 => ⟨(ib 100000 0 0),(ib 100000 42424 42425)⟩
  | 19 => ⟨(ib 100000 (-34398) (-34397)),(ib 100000 34795 34796)⟩
  | 20 => ⟨(ib 100000 (-54954) (-54953)),(ib 100000 0 0)⟩
  | 21 => ⟨(ib 100000 (-34398) (-34397)),(ib 100000 (-34796) (-34795))⟩
  | 22 => ⟨(ib 100000 0 0),(ib 100000 (-42425) (-42424))⟩
  | 23 => ⟨(ib 100000 34397 34398),(ib 100000 (-34796) (-34795))⟩
  | 24 => ⟨(ib 100000 13840 13841),(ib 100000 0 0)⟩
  | 25 => ⟨(ib 100000 (-13841) (-13840)),(ib 100000 0 0)⟩
  | 26 => ⟨(ib 100000 97206 97207),(ib 100000 23470 23471)⟩
  | 27 => ⟨(ib 100000 82708 82709),(ib 100000 56207 56208)⟩
  | 28 => ⟨(ib 100000 49162 49163),(ib 100000 87080 87081)⟩
  | 29 => ⟨(ib 100000 20556 20557),(ib 100000 97864 97865)⟩
  | 30 => ⟨(ib 100000 (-20557) (-20556)),(ib 100000 97864 97865)⟩
  | 31 => ⟨(ib 100000 (-49163) (-49162)),(ib 100000 87080 87081)⟩
  | 32 => ⟨(ib 100000 (-82709) (-82708)),(ib 100000 56207 56208)⟩
  | 33 => ⟨(ib 100000 (-97207) (-97206)),(ib 100000 23470 23471)⟩
  | 34 => ⟨(ib 100000 (-97207) (-97206)),(ib 100000 (-23471) (-23470))⟩
  | 35 => ⟨(ib 100000 (-82709) (-82708)),(ib 100000 (-56208) (-56207))⟩
  | 36 => ⟨(ib 100000 (-49163) (-49162)),(ib 100000 (-87081) (-87080))⟩
  | 37 => ⟨(ib 100000 (-20557) (-20556)),(ib 100000 (-97865) (-97864))⟩
  | 38 => ⟨(ib 100000 20556 20557),(ib 100000 (-97865) (-97864))⟩
  | 39 => ⟨(ib 100000 49162 49163),(ib 100000 (-87081) (-87080))⟩
  | 40 => ⟨(ib 100000 82708 82709),(ib 100000 (-56208) (-56207))⟩
  | 41 => ⟨(ib 100000 97206 97207),(ib 100000 (-23471) (-23470))⟩
  | _ => ⟨ib 1 0 0,ib 1 0 0⟩

structure BranchBounds (z : Root.Variables) : Prop where
  t : Contains (ib 100000 5508 5509) (z 2)
  r : Contains (ib 100000 23470 23471) (Real.sqrt (z 2))
  a : Contains (ib 100000 97206 97207) ((Root.quarter z).c0.1)
  d : Contains (ib 100000 54953 54954) (z 0)
  g : Contains (ib 100000 13840 13841) (z 1)
  gap0 : Contains (ib 100000 1045 1046) (z 2 - ((Root.quarter z).c0.1-z 0)^2/4)
  gap1 : Contains (ib 100000 1282 1283) (z 2 - (z 0-z 1)^2/4)
  gap2 : Contains (ib 100000 3592 3593) (z 2 - (z 1)^2)
  length : Contains (ib 100000 19292 19293) (dot (vsub (Root.quarter z).w3 (Root.quarter z).q2) (vsub (Root.quarter z).w3 (Root.quarter z).q2))
  height : Contains (ib 100000 685 686) (z 2 - (dot (vsub (Root.quarter z).w3 (Root.quarter z).q2) (vsub (Root.quarter z).w3 (Root.quarter z).q2))/4)
  axis : Contains (ib 100000 1282 1283) (z 2 - (Root.quarter z).q3.1^2)
  norm1 : Contains (ib 100000 69234 69235) (dot (Root.quarter z).c1 (Root.quarter z).c1)
  norm2 : Contains (ib 100000 84236 84237) (dot (Root.quarter z).c2 (Root.quarter z).c2)
  norm3 : Contains (ib 100000 65633 65634) (dot (Root.quarter z).c3 (Root.quarter z).c3)
  cross3 : Contains (ib 100000 12606 12607) (cross (vsub (Root.quarter z).c4 (Root.quarter z).c3) (vsub (Root.quarter z).c18 (Root.quarter z).c3))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem enclose (z : Root.Variables) (hz : z ∈ Root.box) :
    BranchBounds z ∧ ∀ i : ℕ, Contains (vertexBounds i).1 (vertex z i).1 ∧
      Contains (vertexBounds i).2 (vertex z i).2 := by
  let v0 : ℝ := z 0
  have h0 : Contains (ib 1000000000000000 549537221439405 549537221439406) v0 := by
    obtain ⟨hl,hu⟩ := abs_le.mp (hz (0 : Fin 3))
    norm_num [v0,Root.midpoint,Root.halfWidth,Contains,ib] at hl hu ⊢ ; constructor <;> linarith
  let v1 : ℝ := z 1
  have h1 : Contains (ib 1000000000000000 138408020720943 138408020720944) v1 := by
    obtain ⟨hl,hu⟩ := abs_le.mp (hz (1 : Fin 3))
    norm_num [v1,Root.midpoint,Root.halfWidth,Contains,ib] at hl hu ⊢ ; constructor <;> linarith
  let v2 : ℝ := z 2
  have h2 : Contains (ib 1000000000000000 55084132433978 55084132433979) v2 := by
    obtain ⟨hl,hu⟩ := abs_le.mp (hz (2 : Fin 3))
    norm_num [v2,Root.midpoint,Root.halfWidth,Contains,ib] at hl hu ⊢ ; constructor <;> linarith
  let v3 : ℝ := Real.sqrt v2
  have h3 : Contains (ib 1000000000000000 234700090400447 234700090400450) v3 := sqrt (by decide +kernel) h2
  let v4 : ℝ := 1
  have h4 : Contains (ib 1000000000000000 1000000000000000 1000000000000000) v4 := by norm_num [v4,Contains,ib]
  let v5 : ℝ := v4 - v2
  have h5 : Contains (ib 1000000000000000 944915867566021 944915867566022) v5 := bsub (by decide +kernel) h4 h2
  let v6 : ℝ := Real.sqrt v5
  have h6 : Contains (ib 1000000000000000 972067830743318 972067830743320) v6 := sqrt (by decide +kernel) h5
  let v7 : ℝ := v6 + v0
  have h7 : Contains (ib 1000000000000000 1521605052182723 1521605052182726) v7 := add (by decide +kernel) h6 h0
  let v8 : ℝ := 2
  have h8 : Contains (ib 1000000000000000 2000000000000000 2000000000000000) v8 := by norm_num [v8,Contains,ib]
  let v9 : ℝ := v7 / v8
  have h9 : Contains (ib 1000000000000000 760802526091361 760802526091363) v9 := bdiv (by decide +kernel) (by decide +kernel) h7 h8
  let v10 : ℝ := v6 - v0
  have h10 : Contains (ib 1000000000000000 422530609303912 422530609303915) v10 := bsub (by decide +kernel) h6 h0
  let v11 : ℝ := v10^2
  have h11 : Contains (ib 1000000000000000 178532115798735 178532115798738) v11 := bsq (by decide +kernel) h10
  let v12 : ℝ := 4
  have h12 : Contains (ib 1000000000000000 4000000000000000 4000000000000000) v12 := by norm_num [v12,Contains,ib]
  let v13 : ℝ := v11 / v12
  have h13 : Contains (ib 1000000000000000 44633028949683 44633028949685) v13 := bdiv (by decide +kernel) (by decide +kernel) h11 h12
  let v14 : ℝ := v2 - v13
  have h14 : Contains (ib 1000000000000000 10451103484293 10451103484296) v14 := bsub (by decide +kernel) h2 h13
  let v15 : ℝ := Real.sqrt v14
  have h15 : Contains (ib 1000000000000000 102230638676929 102230638676945) v15 := sqrt (by decide +kernel) h14
  let v16 : ℝ := v3 + v15
  have h16 : Contains (ib 1000000000000000 336930729077376 336930729077395) v16 := add (by decide +kernel) h3 h15
  let v17 : ℝ := v0 + v1
  have h17 : Contains (ib 1000000000000000 687945242160348 687945242160350) v17 := add (by decide +kernel) h0 h1
  let v18 : ℝ := v17 / v8
  have h18 : Contains (ib 1000000000000000 343972621080174 343972621080175) v18 := bdiv (by decide +kernel) (by decide +kernel) h17 h8
  let v19 : ℝ := v0 - v1
  have h19 : Contains (ib 1000000000000000 411129200718461 411129200718463) v19 := bsub (by decide +kernel) h0 h1
  let v20 : ℝ := v19^2
  have h20 : Contains (ib 1000000000000000 169027219683400 169027219683403) v20 := bsq (by decide +kernel) h19
  let v21 : ℝ := v20 / v12
  have h21 : Contains (ib 1000000000000000 42256804920850 42256804920851) v21 := bdiv (by decide +kernel) (by decide +kernel) h20 h12
  let v22 : ℝ := v2 - v21
  have h22 : Contains (ib 1000000000000000 12827327513127 12827327513129) v22 := bsub (by decide +kernel) h2 h21
  let v23 : ℝ := Real.sqrt v22
  have h23 : Contains (ib 1000000000000000 113257792284358 113257792284368) v23 := sqrt (by decide +kernel) h22
  let v24 : ℝ := v3 + v23
  have h24 : Contains (ib 1000000000000000 347957882684805 347957882684818) v24 := add (by decide +kernel) h3 h23
  let v25 : ℝ := 0
  have h25 : Contains (ib 1000000000000000 0 0) v25 := by norm_num [v25,Contains,ib]
  let v26 : ℝ := v1^2
  have h26 : Contains (ib 1000000000000000 19156780199888 19156780199890) v26 := bsq (by decide +kernel) h1
  let v27 : ℝ := v2 - v26
  have h27 : Contains (ib 1000000000000000 35927352234088 35927352234091) v27 := bsub (by decide +kernel) h2 h26
  let v28 : ℝ := Real.sqrt v27
  have h28 : Contains (ib 1000000000000000 189545119256835 189545119256844) v28 := sqrt (by decide +kernel) h27
  let v29 : ℝ := v3 + v28
  have h29 : Contains (ib 1000000000000000 424245209657282 424245209657294) v29 := add (by decide +kernel) h3 h28
  let v30 : ℝ := v9 * v6
  have h30 : Contains (ib 1000000000000000 739551661161665 739551661161670) v30 := mul (by decide +kernel) h9 h6
  let v31 : ℝ := v16 * v3
  have h31 : Contains (ib 1000000000000000 79077672573148 79077672573155) v31 := mul (by decide +kernel) h16 h3
  let v32 : ℝ := v30 + v31
  have h32 : Contains (ib 1000000000000000 818629333734813 818629333734825) v32 := add (by decide +kernel) h30 h31
  let v33 : ℝ := v8 * v32
  have h33 : Contains (ib 1000000000000000 1637258667469626 1637258667469650) v33 := mul (by decide +kernel) h8 h32
  let v34 : ℝ := v9 * v9
  have h34 : Contains (ib 1000000000000000 578820483706996 578820483707000) v34 := mul (by decide +kernel) h9 h9
  let v35 : ℝ := v16 * v16
  have h35 : Contains (ib 1000000000000000 113522316196612 113522316196625) v35 := mul (by decide +kernel) h16 h16
  let v36 : ℝ := v34 + v35
  have h36 : Contains (ib 1000000000000000 692342799903608 692342799903625) v36 := add (by decide +kernel) h34 h35
  let v37 : ℝ := v33 / v36
  have h37 : Contains (ib 1000000000000000 2364809264568844 2364809264568938) v37 := bdiv (by decide +kernel) (by decide +kernel) h33 h36
  let v38 : ℝ := v37 * v9
  have h38 : Contains (ib 1000000000000000 1799152862208230 1799152862208307) v38 := mul (by decide +kernel) h37 h9
  let v39 : ℝ := v37 * v16
  have h39 : Contains (ib 1000000000000000 796776909640113 796776909640191) v39 := mul (by decide +kernel) h37 h16
  let v40 : ℝ := v38 - v6
  have h40 : Contains (ib 1000000000000000 827085031464910 827085031464989) v40 := bsub (by decide +kernel) h38 h6
  let v41 : ℝ := v39 - v3
  have h41 : Contains (ib 1000000000000000 562076819239663 562076819239744) v41 := bsub (by decide +kernel) h39 h3
  let v42 : ℝ := v9 + v18
  have h42 : Contains (ib 1000000000000000 1104775147171535 1104775147171538) v42 := add (by decide +kernel) h9 h18
  let v43 : ℝ := v16 + v24
  have h43 : Contains (ib 1000000000000000 684888611762181 684888611762213) v43 := add (by decide +kernel) h16 h24
  let v44 : ℝ := v42 - v0
  have h44 : Contains (ib 1000000000000000 555237925732129 555237925732133) v44 := bsub (by decide +kernel) h42 h0
  let v45 : ℝ := v43 - v3
  have h45 : Contains (ib 1000000000000000 450188521361731 450188521361766) v45 := bsub (by decide +kernel) h43 h3
  let v46 : ℝ := v40 + v44
  have h46 : Contains (ib 1000000000000000 1382322957197039 1382322957197122) v46 := add (by decide +kernel) h40 h44
  let v47 : ℝ := v41 + v45
  have h47 : Contains (ib 1000000000000000 1012265340601394 1012265340601510) v47 := add (by decide +kernel) h41 h45
  let v48 : ℝ := v46 - v9
  have h48 : Contains (ib 1000000000000000 621520431105676 621520431105761) v48 := bsub (by decide +kernel) h46 h9
  let v49 : ℝ := v47 - v16
  have h49 : Contains (ib 1000000000000000 675334611523999 675334611524134) v49 := bsub (by decide +kernel) h47 h16
  let v50 : ℝ := v48 * v40
  have h50 : Contains (ib 1000000000000000 514050245317122 514050245317242) v50 := mul (by decide +kernel) h48 h40
  let v51 : ℝ := v49 * v41
  have h51 : Contains (ib 1000000000000000 379589930367862 379589930367994) v51 := mul (by decide +kernel) h49 h41
  let v52 : ℝ := v50 + v51
  have h52 : Contains (ib 1000000000000000 893640175684984 893640175685236) v52 := add (by decide +kernel) h50 h51
  let v53 : ℝ := v8 * v52
  have h53 : Contains (ib 1000000000000000 1787280351369968 1787280351370472) v53 := mul (by decide +kernel) h8 h52
  let v54 : ℝ := v48 * v48
  have h54 : Contains (ib 1000000000000000 386287646281785 386287646281892) v54 := mul (by decide +kernel) h48 h48
  let v55 : ℝ := v49 * v49
  have h55 : Contains (ib 1000000000000000 456076837522270 456076837522453) v55 := mul (by decide +kernel) h49 h49
  let v56 : ℝ := v54 + v55
  have h56 : Contains (ib 1000000000000000 842364483804055 842364483804345) v56 := add (by decide +kernel) h54 h55
  let v57 : ℝ := v53 / v56
  have h57 : Contains (ib 1000000000000000 2121742292953910 2121742292955240) v57 := bdiv (by decide +kernel) (by decide +kernel) h53 h56
  let v58 : ℝ := v57 * v48
  have h58 : Contains (ib 1000000000000000 1318706184611859 1318706184612867) v58 := mul (by decide +kernel) h57 h48
  let v59 : ℝ := v57 * v49
  have h59 : Contains (ib 1000000000000000 1432886007166067 1432886007167253) v59 := mul (by decide +kernel) h57 h49
  let v60 : ℝ := v58 - v40
  have h60 : Contains (ib 1000000000000000 491621153146870 491621153147957) v60 := bsub (by decide +kernel) h58 h40
  let v61 : ℝ := v59 - v41
  have h61 : Contains (ib 1000000000000000 870809187926323 870809187927590) v61 := bsub (by decide +kernel) h59 h41
  let v62 : ℝ := v18 + v25
  have h62 : Contains (ib 1000000000000000 343972621080174 343972621080175) v62 := add (by decide +kernel) h18 h25
  let v63 : ℝ := v24 + v29
  have h63 : Contains (ib 1000000000000000 772203092342087 772203092342112) v63 := add (by decide +kernel) h24 h29
  let v64 : ℝ := v62 - v1
  have h64 : Contains (ib 1000000000000000 205564600359230 205564600359232) v64 := bsub (by decide +kernel) h62 h1
  let v65 : ℝ := v63 - v3
  have h65 : Contains (ib 1000000000000000 537503001941637 537503001941665) v65 := bsub (by decide +kernel) h63 h3
  let v66 : ℝ := v64 - v60
  have h66 : Contains (ib 1000000000000000 (-286056552788727) (-286056552787638)) v66 := bsub (by decide +kernel) h64 h60
  let v67 : ℝ := v65 - v61
  have h67 : Contains (ib 1000000000000000 (-333306185985953) (-333306185984658)) v67 := bsub (by decide +kernel) h65 h61
  let v68 : ℝ := v66 * v66
  have h68 : Contains (ib 1000000000000000 81828351392746 81828351393370) v68 := mul (by decide +kernel) h66 h66
  let v69 : ℝ := v67 * v67
  have h69 : Contains (ib 1000000000000000 111093013615639 111093013616503) v69 := mul (by decide +kernel) h67 h67
  let v70 : ℝ := v68 + v69
  have h70 : Contains (ib 1000000000000000 192921365008385 192921365009873) v70 := add (by decide +kernel) h68 h69
  let v71 : ℝ := v70 / v12
  have h71 : Contains (ib 1000000000000000 48230341252096 48230341252469) v71 := bdiv (by decide +kernel) (by decide +kernel) h70 h12
  let v72 : ℝ := v2 - v71
  have h72 : Contains (ib 1000000000000000 6853791181509 6853791181883) v72 := bsub (by decide +kernel) h2 h71
  let v73 : ℝ := v72 / v70
  have h73 : Contains (ib 1000000000000000 35526346090067 35526346092281) v73 := bdiv (by decide +kernel) (by decide +kernel) h72 h70
  let v74 : ℝ := Real.sqrt v73
  have h74 : Contains (ib 1000000000000000 188484339110884 188484339116758) v74 := sqrt (by decide +kernel) h73
  let v75 : ℝ := 1/2
  have h75 : Contains (ib 1000000000000000 500000000000000 500000000000000) v75 := by norm_num [v75,Contains,ib]
  let v76 : ℝ := v60 + v64
  have h76 : Contains (ib 1000000000000000 697185753506100 697185753507189) v76 := add (by decide +kernel) h60 h64
  let v77 : ℝ := v61 + v65
  have h77 : Contains (ib 1000000000000000 1408312189867960 1408312189869255) v77 := add (by decide +kernel) h61 h65
  let v78 : ℝ := v75 * v76
  have h78 : Contains (ib 1000000000000000 348592876753050 348592876753595) v78 := mul (by decide +kernel) h75 h76
  let v79 : ℝ := v75 * v77
  have h79 : Contains (ib 1000000000000000 704156094933980 704156094934628) v79 := mul (by decide +kernel) h75 h77
  let v80 : ℝ := -v67
  have h80 : Contains (ib 1000000000000000 333306185984658 333306185985953) v80 := neg (by decide +kernel) h67
  let v81 : ℝ := v74 * v80
  have h81 : Contains (ib 1000000000000000 62822996186887 62822996189090) v81 := mul (by decide +kernel) h74 h80
  let v82 : ℝ := v74 * v66
  have h82 : Contains (ib 1000000000000000 (-53917180302402) (-53917180300515)) v82 := mul (by decide +kernel) h74 h66
  let v83 : ℝ := v78 - v81
  have h83 : Contains (ib 1000000000000000 285769880563960 285769880566708) v83 := bsub (by decide +kernel) h78 h81
  let v84 : ℝ := v79 - v82
  have h84 : Contains (ib 1000000000000000 758073275234495 758073275237030) v84 := bsub (by decide +kernel) h79 h82
  let v85 : ℝ := v83 * v60
  have h85 : Contains (ib 1000000000000000 140490518217497 140490518219159) v85 := mul (by decide +kernel) h83 h60
  let v86 : ℝ := v84 * v61
  have h86 : Contains (ib 1000000000000000 660137173195598 660137173198767) v86 := mul (by decide +kernel) h84 h61
  let v87 : ℝ := v85 + v86
  have h87 : Contains (ib 1000000000000000 800627691413095 800627691417926) v87 := add (by decide +kernel) h85 h86
  let v88 : ℝ := v8 * v87
  have h88 : Contains (ib 1000000000000000 1601255382826190 1601255382835852) v88 := mul (by decide +kernel) h8 h87
  let v89 : ℝ := v83 * v83
  have h89 : Contains (ib 1000000000000000 81664424637539 81664424639111) v89 := mul (by decide +kernel) h83 h83
  let v90 : ℝ := v84 * v84
  have h90 : Contains (ib 1000000000000000 574675090624754 574675090628598) v90 := mul (by decide +kernel) h84 h84
  let v91 : ℝ := v89 + v90
  have h91 : Contains (ib 1000000000000000 656339515262293 656339515267709) v91 := add (by decide +kernel) h89 h90
  let v92 : ℝ := v88 / v91
  have h92 : Contains (ib 1000000000000000 2439675420385236 2439675420420089) v92 := bdiv (by decide +kernel) (by decide +kernel) h88 h91
  let v93 : ℝ := v92 * v83
  have h93 : Contains (ib 1000000000000000 697185753498317 697185753514982) v93 := mul (by decide +kernel) h92 h83
  let v94 : ℝ := v92 * v84
  have h94 : Contains (ib 1000000000000000 1849452736440529 1849452736473136) v94 := mul (by decide +kernel) h92 h84
  let v95 : ℝ := v93 - v60
  have h95 : Contains (ib 1000000000000000 205564600350360 205564600368112) v95 := bsub (by decide +kernel) h93 h60
  let v96 : ℝ := v94 - v61
  have h96 : Contains (ib 1000000000000000 978643548512939 978643548546813) v96 := bsub (by decide +kernel) h94 h61
  let v97 : ℝ := v95^2
  have h97 : Contains (ib 1000000000000000 42256804917203 42256804924502) v97 := bsq (by decide +kernel) h95
  let v98 : ℝ := v2 - v97
  have h98 : Contains (ib 1000000000000000 12827327509476 12827327516776) v98 := bsub (by decide +kernel) h2 h97
  let v99 : ℝ := Real.sqrt v98
  have h99 : Contains (ib 1000000000000000 113257792268240 113257792300469) v99 := sqrt (by decide +kernel) h98
  let v100 : ℝ := v96 - v99
  have h100 : Contains (ib 1000000000000000 865385756212470 865385756278573) v100 := bsub (by decide +kernel) h96 h99
  let v101 : ℝ := -v83
  have h101 : Contains (ib 1000000000000000 (-285769880566708) (-285769880563960)) v101 := neg (by decide +kernel) h83
  let v102 : ℝ := -v48
  have h102 : Contains (ib 1000000000000000 (-621520431105761) (-621520431105676)) v102 := neg (by decide +kernel) h48
  let v103 : ℝ := -v9
  have h103 : Contains (ib 1000000000000000 (-760802526091363) (-760802526091361)) v103 := neg (by decide +kernel) h9
  let v104 : ℝ := -v6
  have h104 : Contains (ib 1000000000000000 (-972067830743320) (-972067830743318)) v104 := neg (by decide +kernel) h6
  let v105 : ℝ := -v16
  have h105 : Contains (ib 1000000000000000 (-336930729077395) (-336930729077376)) v105 := neg (by decide +kernel) h16
  let v106 : ℝ := -v49
  have h106 : Contains (ib 1000000000000000 (-675334611524134) (-675334611523999)) v106 := neg (by decide +kernel) h49
  let v107 : ℝ := -v84
  have h107 : Contains (ib 1000000000000000 (-758073275237030) (-758073275234495)) v107 := neg (by decide +kernel) h84
  let v108 : ℝ := -v100
  have h108 : Contains (ib 1000000000000000 (-865385756278573) (-865385756212470)) v108 := neg (by decide +kernel) h100
  let v109 : ℝ := -v18
  have h109 : Contains (ib 1000000000000000 (-343972621080175) (-343972621080174)) v109 := neg (by decide +kernel) h18
  let v110 : ℝ := -v0
  have h110 : Contains (ib 1000000000000000 (-549537221439406) (-549537221439405)) v110 := neg (by decide +kernel) h0
  let v111 : ℝ := -v24
  have h111 : Contains (ib 1000000000000000 (-347957882684818) (-347957882684805)) v111 := neg (by decide +kernel) h24
  let v112 : ℝ := -v29
  have h112 : Contains (ib 1000000000000000 (-424245209657294) (-424245209657282)) v112 := neg (by decide +kernel) h29
  let v113 : ℝ := -v1
  have h113 : Contains (ib 1000000000000000 (-138408020720944) (-138408020720943)) v113 := neg (by decide +kernel) h1
  let v114 : ℝ := -v95
  have h114 : Contains (ib 1000000000000000 (-205564600368112) (-205564600350360)) v114 := neg (by decide +kernel) h95
  let v115 : ℝ := -v60
  have h115 : Contains (ib 1000000000000000 (-491621153147957) (-491621153146870)) v115 := neg (by decide +kernel) h60
  let v116 : ℝ := -v40
  have h116 : Contains (ib 1000000000000000 (-827085031464989) (-827085031464910)) v116 := neg (by decide +kernel) h40
  let v117 : ℝ := -v3
  have h117 : Contains (ib 1000000000000000 (-234700090400450) (-234700090400447)) v117 := neg (by decide +kernel) h3
  let v118 : ℝ := -v41
  have h118 : Contains (ib 1000000000000000 (-562076819239744) (-562076819239663)) v118 := neg (by decide +kernel) h41
  let v119 : ℝ := -v61
  have h119 : Contains (ib 1000000000000000 (-870809187927590) (-870809187926323)) v119 := neg (by decide +kernel) h61
  let v120 : ℝ := -v96
  have h120 : Contains (ib 1000000000000000 (-978643548546813) (-978643548512939)) v120 := neg (by decide +kernel) h96
  let v121 : ℝ := v25 - v83
  have h121 : Contains (ib 1000000000000000 (-285769880566708) (-285769880563960)) v121 := bsub (by decide +kernel) h25 h83
  let v122 : ℝ := v29 - v84
  have h122 : Contains (ib 1000000000000000 (-333828065579748) (-333828065577201)) v122 := bsub (by decide +kernel) h29 h84
  let v123 : ℝ := v121 * v122
  have h123 : Contains (ib 1000000000000000 95398006428894 95398006430540) v123 := mul (by decide +kernel) h121 h122
  let v124 : ℝ := v100 - v84
  have h124 : Contains (ib 1000000000000000 107312480975440 107312481044078) v124 := bsub (by decide +kernel) h100 h84
  let v125 : ℝ := v124 * v121
  have h125 : Contains (ib 1000000000000000 (-30666674891284) (-30666674871373)) v125 := mul (by decide +kernel) h124 h121
  let v126 : ℝ := v123 - v125
  have h126 : Contains (ib 1000000000000000 126064681300267 126064681321824) v126 := bsub (by decide +kernel) h123 h125
  constructor
  · constructor
    · exact subset (by decide +kernel) h2
    · exact subset (by decide +kernel) h3
    · exact subset (by decide +kernel) h6
    · exact subset (by decide +kernel) h0
    · exact subset (by decide +kernel) h1
    · exact subset (by decide +kernel) h14
    · exact subset (by decide +kernel) h22
    · exact subset (by decide +kernel) h27
    · exact subset (by decide +kernel) h70
    · exact subset (by decide +kernel) h72
    · exact subset (by decide +kernel) h98
    · exact subset (by decide +kernel) h36
    · exact subset (by decide +kernel) h56
    · exact subset (by decide +kernel) h91
    · exact subset (by decide +kernel) h126
  · intro n
    by_cases hn : n < 42
    · interval_cases n
      · exact ⟨subset (by decide +kernel) h6,subset (by decide +kernel) h25⟩
      · exact ⟨subset (by decide +kernel) h9,subset (by decide +kernel) h16⟩
      · exact ⟨subset (by decide +kernel) h48,subset (by decide +kernel) h49⟩
      · exact ⟨subset (by decide +kernel) h83,subset (by decide +kernel) h84⟩
      · exact ⟨subset (by decide +kernel) h25,subset (by decide +kernel) h100⟩
      · exact ⟨subset (by decide +kernel) h101,subset (by decide +kernel) h84⟩
      · exact ⟨subset (by decide +kernel) h102,subset (by decide +kernel) h49⟩
      · exact ⟨subset (by decide +kernel) h103,subset (by decide +kernel) h16⟩
      · exact ⟨subset (by decide +kernel) h104,subset (by decide +kernel) h25⟩
      · exact ⟨subset (by decide +kernel) h103,subset (by decide +kernel) h105⟩
      · exact ⟨subset (by decide +kernel) h102,subset (by decide +kernel) h106⟩
      · exact ⟨subset (by decide +kernel) h101,subset (by decide +kernel) h107⟩
      · exact ⟨subset (by decide +kernel) h25,subset (by decide +kernel) h108⟩
      · exact ⟨subset (by decide +kernel) h83,subset (by decide +kernel) h107⟩
      · exact ⟨subset (by decide +kernel) h48,subset (by decide +kernel) h106⟩
      · exact ⟨subset (by decide +kernel) h9,subset (by decide +kernel) h105⟩
      · exact ⟨subset (by decide +kernel) h0,subset (by decide +kernel) h25⟩
      · exact ⟨subset (by decide +kernel) h18,subset (by decide +kernel) h24⟩
      · exact ⟨subset (by decide +kernel) h25,subset (by decide +kernel) h29⟩
      · exact ⟨subset (by decide +kernel) h109,subset (by decide +kernel) h24⟩
      · exact ⟨subset (by decide +kernel) h110,subset (by decide +kernel) h25⟩
      · exact ⟨subset (by decide +kernel) h109,subset (by decide +kernel) h111⟩
      · exact ⟨subset (by decide +kernel) h25,subset (by decide +kernel) h112⟩
      · exact ⟨subset (by decide +kernel) h18,subset (by decide +kernel) h111⟩
      · exact ⟨subset (by decide +kernel) h1,subset (by decide +kernel) h25⟩
      · exact ⟨subset (by decide +kernel) h113,subset (by decide +kernel) h25⟩
      · exact ⟨subset (by decide +kernel) h6,subset (by decide +kernel) h3⟩
      · exact ⟨subset (by decide +kernel) h40,subset (by decide +kernel) h41⟩
      · exact ⟨subset (by decide +kernel) h60,subset (by decide +kernel) h61⟩
      · exact ⟨subset (by decide +kernel) h95,subset (by decide +kernel) h96⟩
      · exact ⟨subset (by decide +kernel) h114,subset (by decide +kernel) h96⟩
      · exact ⟨subset (by decide +kernel) h115,subset (by decide +kernel) h61⟩
      · exact ⟨subset (by decide +kernel) h116,subset (by decide +kernel) h41⟩
      · exact ⟨subset (by decide +kernel) h104,subset (by decide +kernel) h3⟩
      · exact ⟨subset (by decide +kernel) h104,subset (by decide +kernel) h117⟩
      · exact ⟨subset (by decide +kernel) h116,subset (by decide +kernel) h118⟩
      · exact ⟨subset (by decide +kernel) h115,subset (by decide +kernel) h119⟩
      · exact ⟨subset (by decide +kernel) h114,subset (by decide +kernel) h120⟩
      · exact ⟨subset (by decide +kernel) h95,subset (by decide +kernel) h120⟩
      · exact ⟨subset (by decide +kernel) h60,subset (by decide +kernel) h119⟩
      · exact ⟨subset (by decide +kernel) h40,subset (by decide +kernel) h118⟩
      · exact ⟨subset (by decide +kernel) h6,subset (by decide +kernel) h117⟩
    · have h26 : ¬n < 26 := by omega
      have hb : vertexBounds n = (ib 1 0 0,ib 1 0 0) := by
        obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' (show 42 ≤ n by omega)
        rfl
      rw [hb]
      simp [vertex,h26,hn,Contains,ib]

end DiskCovering.N26.Upper
