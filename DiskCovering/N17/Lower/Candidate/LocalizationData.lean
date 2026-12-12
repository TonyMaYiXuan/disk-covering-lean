module

public import DiskCovering.N17.Root.OriginalData
meta import DiskCovering.N17.Root.OriginalData
public import DiskCovering.Geometry.Circle.CirclePhaseBall
meta import DiskCovering.Geometry.Circle.CirclePhaseBall

@[expose] public section

/-! Generated exact final-phase-box certificates. Source SHA256: 66d4b39d56eeb3922fc26c715c2f0b9b55dc673d2ecab10cf1c2ba66b3937377
Only the final ball transport is proved here; establishing these phase
bounds from the 26 Gram certificates remains a separate semantic theorem. -/

namespace DiskCovering.N17.Lower.Candidate.Localization

open Geometry.Circle.CirclePhaseBall
open scoped BigOperators

def cert1 : Geometry.Circle.CirclePhaseBall.Certificate where
  lo := (116659 / 2000000)
  hi := (136861 / 2000000)
  cosLo := (115218685807 / 125000000000)
  cosHi := (921749486457 / 1000000000000)
  sinLo := (387785874183 / 1000000000000)
  sinHi := (48473234273 / 125000000000)
  xError := (21888717 / 125000000000)
  yError := (41596529 / 100000000000)
  midpointError := (451321 / 1000000000)
  sourceX := Root.OriginalData.center 0
  sourceY := Root.OriginalData.center 1
  sourceError := Root.OriginalData.boxRadius

theorem cert1_check : Geometry.Circle.CirclePhaseBall.check cert1 = true := by
  native_decide

def cert2 : Geometry.Circle.CirclePhaseBall.Certificate where
  lo := (61237 / 400000)
  hi := (327687 / 2000000)
  cosLo := (543929211091 / 1000000000000)
  cosHi := (135982302773 / 250000000000)
  sinLo := (839131106157 / 1000000000000)
  sinHi := (419565553079 / 500000000000)
  xError := (837730999 / 1000000000000)
  yError := (542428171 / 1000000000000)
  midpointError := (998009 / 1000000000)
  sourceX := Root.OriginalData.center 2
  sourceY := Root.OriginalData.center 3
  sourceError := Root.OriginalData.boxRadius

theorem cert2_check : Geometry.Circle.CirclePhaseBall.check cert2 = true := by
  native_decide

def cert3 : Geometry.Circle.CirclePhaseBall.Certificate where
  lo := (493667 / 2000000)
  hi := (515927 / 2000000)
  cosLo := (-15069649529 / 1000000000000)
  cosHi := (-1883706191 / 125000000000)
  sinLo := (62492902899 / 62500000000)
  sinHi := (199977289277 / 200000000000)
  xError := (13533533 / 20000000000)
  yError := (2085493 / 200000000000)
  midpointError := (676757 / 1000000000)
  sourceX := Root.OriginalData.center 4
  sourceY := Root.OriginalData.center 5
  sourceError := Root.OriginalData.boxRadius

theorem cert3_check : Geometry.Circle.CirclePhaseBall.check cert3 = true := by
  native_decide

def cert4 : Geometry.Circle.CirclePhaseBall.Certificate where
  lo := (644161 / 2000000)
  hi := (132331 / 400000)
  cosLo := (-115527863827 / 250000000000)
  cosHi := (-462111455307 / 1000000000000)
  sinLo := (886821855207 / 1000000000000)
  sinHi := (110852731901 / 125000000000)
  xError := (286717263 / 200000000000)
  yError := (748497981 / 1000000000000)
  midpointError := (808613 / 500000000)
  sourceX := Root.OriginalData.center 6
  sourceY := Root.OriginalData.center 7
  sourceError := Root.OriginalData.boxRadius

theorem cert4_check : Geometry.Circle.CirclePhaseBall.check cert4 = true := by
  native_decide

def cert5 : Geometry.Circle.CirclePhaseBall.Certificate where
  lo := (825069 / 2000000)
  hi := (168747 / 400000)
  cosLo := (-867699177579 / 1000000000000)
  cosHi := (-433849588789 / 500000000000)
  sinLo := (62136208399 / 125000000000)
  sinHi := (497089667193 / 1000000000000)
  xError := (496182737 / 1000000000000)
  yError := (173424003 / 200000000000)
  midpointError := (999047 / 1000000000)
  sourceX := Root.OriginalData.center 8
  sourceY := Root.OriginalData.center 9
  sourceError := Root.OriginalData.boxRadius

theorem cert5_check : Geometry.Circle.CirclePhaseBall.check cert5 = true := by
  native_decide

def cert6 : Geometry.Circle.CirclePhaseBall.Certificate where
  lo := (195679 / 400000)
  hi := (997061 / 2000000)
  cosLo := (-999256901049 / 1000000000000)
  cosHi := (-124907112631 / 125000000000)
  sinLo := (9636018713 / 250000000000)
  sinHi := (38544074853 / 1000000000000)
  xError := (42779789 / 1000000000000)
  yError := (273382989 / 250000000000)
  midpointError := (1094369 / 1000000000)
  sourceX := Root.OriginalData.center 10
  sourceY := Root.OriginalData.center 11
  sourceError := Root.OriginalData.boxRadius

theorem cert6_check : Geometry.Circle.CirclePhaseBall.check cert6 = true := by
  native_decide

def cert7 : Geometry.Circle.CirclePhaseBall.Certificate where
  lo := (46419 / 80000)
  hi := (1177969 / 2000000)
  cosLo := (-107747954121 / 125000000000)
  cosHi := (-861983632967 / 1000000000000)
  sinLo := (-506936106917 / 1000000000000)
  sinHi := (-126734026729 / 250000000000)
  xError := (866887743 / 1000000000000)
  yError := (1476930613 / 1000000000000)
  midpointError := (428137 / 250000000)
  sourceX := Root.OriginalData.center 12
  sourceY := Root.OriginalData.center 13
  sourceError := Root.OriginalData.boxRadius

theorem cert7_check : Geometry.Circle.CirclePhaseBall.check cert7 = true := by
  native_decide

def cert8 : Geometry.Circle.CirclePhaseBall.Certificate where
  lo := (1306203 / 2000000)
  hi := (1328463 / 2000000)
  cosLo := (-542882213689 / 1000000000000)
  cosHi := (-67860276711 / 125000000000)
  sinLo := (-33592353941 / 40000000000)
  sinHi := (-209952212131 / 250000000000)
  xError := (129647327 / 200000000000)
  yError := (13106189 / 31250000000)
  midpointError := (772079 / 1000000000)
  sourceX := Root.OriginalData.center 14
  sourceY := Root.OriginalData.center 15
  sourceError := Root.OriginalData.boxRadius

theorem cert8_check : Geometry.Circle.CirclePhaseBall.check cert8 = true := by
  native_decide

def cert9 : Geometry.Circle.CirclePhaseBall.Certificate where
  lo := (1494443 / 2000000)
  hi := (303189 / 400000)
  cosLo := (8158354071 / 500000000000)
  cosHi := (16316708143 / 1000000000000)
  sinLo := (-999866873657 / 1000000000000)
  sinHi := (-124983359207 / 125000000000)
  xError := (546597247 / 500000000000)
  yError := (8620973 / 500000000000)
  midpointError := (1093331 / 1000000000)
  sourceX := Root.OriginalData.center 16
  sourceY := Root.OriginalData.center 17
  sourceError := Root.OriginalData.boxRadius

theorem cert9_check : Geometry.Circle.CirclePhaseBall.check cert9 = true := by
  native_decide

def cert10 : Geometry.Circle.CirclePhaseBall.Certificate where
  lo := (1685269 / 2000000)
  hi := (1705471 / 2000000)
  cosLo := (71994483979 / 125000000000)
  cosHi := (575955871833 / 1000000000000)
  sinLo := (-817480784913 / 1000000000000)
  sinHi := (-51092549057 / 62500000000)
  xError := (223477913 / 500000000000)
  yError := (314719843 / 1000000000000)
  midpointError := (546643 / 1000000000)
  sourceX := Root.OriginalData.center 18
  sourceY := Root.OriginalData.center 19
  sourceError := Root.OriginalData.boxRadius

theorem cert10_check : Geometry.Circle.CirclePhaseBall.check cert10 = true := by
  native_decide

def cert11 : Geometry.Circle.CirclePhaseBall.Certificate where
  lo := (910203 / 1000000)
  hi := (911927 / 1000000)
  cosLo := (847894529889 / 1000000000000)
  cosHi := (84789452989 / 100000000000)
  sinLo := (-16567654451 / 31250000000)
  sinHi := (-530164942431 / 1000000000000)
  xError := (10108013 / 200000000000)
  yError := (40410161 / 500000000000)
  midpointError := (47661 / 500000000)
  sourceX := Root.OriginalData.center 20
  sourceY := Root.OriginalData.center 21
  sourceError := Root.OriginalData.boxRadius

theorem cert11_check : Geometry.Circle.CirclePhaseBall.check cert11 = true := by
  native_decide

def actual (i : Fin 11) : Geometry.Circle.CirclePhaseBall.Certificate :=
  match i.val with
  | 0 => cert1
  | 1 => cert2
  | 2 => cert3
  | 3 => cert4
  | 4 => cert5
  | 5 => cert6
  | 6 => cert7
  | 7 => cert8
  | 8 => cert9
  | 9 => cert10
  | 10 => cert11
  | _ => cert1

theorem actual_check (i : Fin 11) : Geometry.Circle.CirclePhaseBall.check (actual i) = true := by
  fin_cases i
  · exact cert1_check
  · exact cert2_check
  · exact cert3_check
  · exact cert4_check
  · exact cert5_check
  · exact cert6_check
  · exact cert7_check
  · exact cert8_check
  · exact cert9_check
  · exact cert10_check
  · exact cert11_check

def budget : ℚ := (65122517999253243 / 6125000000000000000)

theorem actual_budget : (∑ i : Fin 11, Geometry.Circle.CirclePhaseBall.distanceBound (actual i)^2) = budget := by
  native_decide

theorem budget_lt_local : budget < (27/250 : ℚ)^2 := by
  native_decide

theorem actual_sourceX (i : Fin 11) :
    (actual i).sourceX = Root.OriginalData.center ⟨2*i.val, by omega⟩ := by
  fin_cases i <;> rfl

theorem actual_sourceY (i : Fin 11) :
    (actual i).sourceY = Root.OriginalData.center ⟨2*i.val+1, by omega⟩ := by
  fin_cases i <;> rfl

theorem actual_sourceError (i : Fin 11) :
    (actual i).sourceError = Root.OriginalData.boxRadius := by
  fin_cases i <;> rfl

noncomputable def PhaseBox (u : Fin 11 → ℝ) : Prop :=
  ∀ i, ((actual i).lo : ℝ) ≤ u i ∧ u i ≤ ((actual i).hi : ℝ)

/-- Exact bounds for all 11 independent phases and all 22 actual root-box
coordinates imply the full anchor ball.  No midpoint-only or symmetry
premise appears in this statement. -/
theorem final_box_in_ball (x : Fin 157 → ℝ) (hx : Root.OriginalData.Box x)
    (u : Fin 11 → ℝ) (hu : PhaseBox u) :
    (∑ i : Fin 11, sqDist (Geometry.Circle.CirclePhaseBall.point (u i))
      (Root.OriginalData.anchors x i.succ)) < (27/250 : ℝ)^2 := by
  have hp (i : Fin 11) : Geometry.Circle.CirclePhaseBall.SourceContains (actual i)
      (Root.OriginalData.anchors x i.succ) := by
    dsimp only [Geometry.Circle.CirclePhaseBall.SourceContains]
    rw [actual_sourceX, actual_sourceY, actual_sourceError]
    have hindex : i.succ.val ≠ 0 := by simp
    simpa [Root.OriginalData.anchors, Root.OriginalData.node, hindex] using
      And.intro (hx ⟨2*i.val, by omega⟩) (hx ⟨2*i.val+1, by omega⟩)
  have he := Geometry.Circle.CirclePhaseBall.sum_sqDist_le actual actual_check u
    (fun i => Root.OriginalData.anchors x i.succ) hu hp
  rw [actual_budget] at he
  have hb : (budget : ℝ) < (((27/250 : ℚ)^2 : ℚ) : ℝ) := by
    exact_mod_cast budget_lt_local
  push_cast at hb
  exact he.trans_lt hb

end DiskCovering.N17.Lower.Candidate.Localization
