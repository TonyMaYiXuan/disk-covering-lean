module

public import DiskCovering.N27.Lower.B16.Elimination.EightRelabel
public import DiskCovering.N27.Lower.Residual.BoundaryGraphRealization
public import DiskCovering.N27.Lower.Residual.FramedSourceGraphMap
public import DiskCovering.N27.Lower.Residual.OrdinaryRodTable
public import DiskCovering.Exact.Certificate.FiniteTable
public import DiskCovering.N27.Lower.Residual.PhysicalNetwork
public import DiskCovering.N27.Lower.Exact.Bundle00
public import DiskCovering.N27.Lower.B16.PhaseClosure.CompactSourcesSupport

@[expose] public section

section
namespace DiskCovering.N27.Lower.B16.Elimination.Residual.B16EightGraphTransport
open DiskCovering.Geometry.Basic (length)

open DiskCovering.N27.Lower.Classification DiskCovering.N27.Lower.B16.Elimination.Residual.B16EightRelabel Classification.BoundaryGraph

abbrev Label := Fin 24
abbrev G := DiskCovering.N27.Lower.Residual.SourceGraphMap.Graph 16 24
abbrev M := DiskCovering.N27.Lower.Residual.SourceGraphMap.Map 24

private theorem center_owner (r : DiskCovering.N27.Lower.B16.Elimination.Residual.B16EightRelabel.Data) (i : Fin 16) :
    center r (ownerLabel (k := 8) i)=ownerLabel (k := 8) (owner r i) := by
  simp only [center,ownerLabel,Fin.addCases_left]

private theorem center_shell (r : DiskCovering.N27.Lower.B16.Elimination.Residual.B16EightRelabel.Data) (i : Fin 8) :
    center r (shellLabel (b := 16) i)=shellLabel (b := 16) (shell r i) := by
  simp only [center,shellLabel,Fin.addCases_right]

private theorem corner_map (u : Support) (r : DiskCovering.N27.Lower.B16.Elimination.Residual.B16EightRelabel.Data) (j : Fin 8) (k : Fin 3) :
    ∃ l : Fin 3, center r (corner u j k)=corner (transport r u) (DiskCovering.N27.Lower.B16.Elimination.Residual.B16EightRelabel.edge r j) l := by
  fin_cases k
  · rcases shell_edge r j with ⟨_,h⟩ | ⟨_,h⟩
    · refine ⟨0,?_⟩
      change center r (shellLabel (b := 16) (finRotate 8 j))=shellLabel (b := 16) (finRotate 8 (DiskCovering.N27.Lower.B16.Elimination.Residual.B16EightRelabel.edge r j))
      simp only [center_shell,rotate_shell,h]
    · refine ⟨1,?_⟩
      change center r (shellLabel (b := 16) (finRotate 8 j))=shellLabel (b := 16) (DiskCovering.N27.Lower.B16.Elimination.Residual.B16EightRelabel.edge r j)
      rw [center_shell,rotate_shell,h]
  · rcases shell_edge r j with ⟨h,_⟩ | ⟨h,_⟩
    · refine ⟨1,?_⟩
      change center r (shellLabel (b := 16) j)=shellLabel (b := 16) (DiskCovering.N27.Lower.B16.Elimination.Residual.B16EightRelabel.edge r j)
      rw [center_shell,h]
    · refine ⟨0,?_⟩
      change center r (shellLabel (b := 16) j)=shellLabel (b := 16) (finRotate 8 (DiskCovering.N27.Lower.B16.Elimination.Residual.B16EightRelabel.edge r j))
      rw [center_shell,rotate_shell,h]
  · refine ⟨2,?_⟩
    change center r (ownerLabel (k := 8) (u j))=ownerLabel (k := 8) (transport r u (DiskCovering.N27.Lower.B16.Elimination.Residual.B16EightRelabel.edge r j))
    simp only [center_owner,transport,edge_left]

private theorem anchor_map (r : DiskCovering.N27.Lower.B16.Elimination.Residual.B16EightRelabel.Data) (j : Fin 16) {v : Label}
    (h : v=ownerLabel (k := 8) j ∨ v=ownerLabel (k := 8) (finRotate 16 j)) :
    center r v=ownerLabel (k := 8) ((frame r).anchor j) ∨
      center r v=ownerLabel (k := 8) (finRotate 16 ((frame r).anchor j)) := by
  rcases h with rfl|rfl <;> rcases owner_edge r j with ⟨ha,hb⟩|⟨ha,hb⟩ <;>
    · simp only [center_owner,rotate_owner,frame,ha,hb]
      simp

private def target (u : Support) (r : DiskCovering.N27.Lower.B16.Elimination.Residual.B16EightRelabel.Data) : G :=
  (DiskCovering.N27.Lower.Residual.BoundaryGraphRealization.graph (transport r u)).reframe (frame r)

private theorem related_map (u : Support) (r : DiskCovering.N27.Lower.B16.Elimination.Residual.B16EightRelabel.Data) (a b : Label)
    (h : (DiskCovering.N27.Lower.Residual.BoundaryGraphRealization.graph u).Related a b) :
    (target u r).Related (center r a) (center r b) := by
  rcases h with eq|adj
  · exact Or.inl (congrArg (center r) eq)
  by_cases same : center r a=center r b
  · exact Or.inl same
  right
  change Classification.BoundaryGraph.edge (transport r u) (center r a) (center r b) = true
  apply (Classification.BoundaryGraph.edge_iff _ _ _).mpr
  refine ⟨same,?_⟩
  rcases ((Classification.BoundaryGraph.edge_iff u a b).mp adj).2 with ⟨i,hi⟩|⟨j,k,l,ha,hb⟩
  · refine Or.inl ⟨anchor r i,?_⟩
    rcases hi with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
      rcases owner_edge r i with ⟨left,right⟩|⟨left,right⟩ <;>
      · simp only [center_owner,rotate_owner,left,right]
        simp
  · obtain ⟨k',hk⟩ := corner_map u r j k
    obtain ⟨l',hl⟩ := corner_map u r j l
    exact Or.inr ⟨DiskCovering.N27.Lower.B16.Elimination.Residual.B16EightRelabel.edge r j,k',l',(congrArg (center r) ha).trans hk,
      (congrArg (center r) hb).trans hl⟩

def relabel (r : DiskCovering.N27.Lower.B16.Elimination.Residual.B16EightRelabel.Data) (m : M) : M where
  center := fun v => center r (m.center v)
  image := fun f j => center r (m.image f j)

theorem checked (r : DiskCovering.N27.Lower.B16.Elimination.Residual.B16EightRelabel.Data) (u : Support) (m : M) (d : DiskCovering.N27.Lower.Residual.Data)
    (h : m.check (DiskCovering.N27.Lower.Residual.BoundaryGraphRealization.graph u) d=true) :
    (relabel r m).check ((DiskCovering.N27.Lower.Residual.BoundaryGraphRealization.graph (transport r u)).reframe (frame r)) d=true := by
  have valid := (m.check_valid _ d h).2
  apply Bool.and_eq_true_iff.mpr
  refine ⟨(Bool.and_eq_true_iff.mp h).1,decide_eq_true ?_⟩
  intro e he
  have src := valid e he
  rcases hr : d.geometry.rods.get e with ⟨hub,v⟩
  rw [hr] at src
  cases hub with
  | anchor a =>
    obtain ⟨j,hj,hv⟩ := src
    exact ⟨j,hj,anchor_map r j hv⟩
  | face f =>
    obtain ⟨⟨j,hj⟩,hh⟩ := src
    exact ⟨⟨j,congrArg (center r) hj⟩,fun k l => related_map u r _ _ (hh k l)⟩

/-- Materialize adjacency and physical rods once for the five canonical graphs. -/
def baseGate (m : M) (g : G) (d : DiskCovering.N27.Lower.Residual.Data) : Bool :=
  let table := DiskCovering.N27.Lower.Residual.OrdinaryRodTable.materialize d.geometry
  let adj := DiskCovering.Exact.Certificate.FiniteTable.materialize g.adjacency
  d.check && (List.finRange d.geometry.rods.length).all (fun e =>
    if d.Required e then
      match DiskCovering.N27.Lower.Residual.OrdinaryRodTable.arm table e with
      | (.anchor a,v) => if ha : a<16 then
          decide (m.center v=g.owner ⟨a,ha⟩ 0 ∨ m.center v=g.owner ⟨a,ha⟩ 1)
        else false
      | (.face f,v) => decide ((∃ j : Fin 3,m.center v=m.image f j) ∧
          ∀ i j,m.image f i=m.image f j ∨ adj.get (m.image f i) (m.image f j)=true)
    else true)

theorem base_checked (m : M) (g : G) (d : DiskCovering.N27.Lower.Residual.Data) (h : baseGate m g d=true) :
    m.check g d=true := by
  unfold baseGate at h
  obtain ⟨well,arms⟩ := Bool.and_eq_true_iff.mp h
  apply Bool.and_eq_true_iff.mpr
  refine ⟨well,decide_eq_true ?_⟩
  intro e he
  have ar := List.all_eq_true.mp arms e (List.mem_finRange e)
  simp only [ite_eq_left he,DiskCovering.N27.Lower.Residual.OrdinaryRodTable.arm_eq,DiskCovering.Exact.Certificate.FiniteTable.materialize_get] at ar
  rcases hr : d.geometry.rods.get e with ⟨hub,v⟩
  rw [hr] at ar
  cases hub with
  | anchor a =>
    by_cases ha : a<16
    · exact ⟨⟨a,ha⟩,rfl,of_decide_eq_true (by simpa only [dite_eq_left ha] using ar)⟩
    · simp [ha] at ar
  | face f => exact of_decide_eq_true ar

end DiskCovering.N27.Lower.B16.Elimination.Residual.B16EightGraphTransport
end

section
/-! Original B16 source 230 and compound source 2245. -/
namespace DiskCovering.N27.Lower.B16.Elimination.Residual
open DiskCovering.N27.Lower.Residual (Data)

def b16Positive230 : Data :=
  { geometry := { B := 16, N := 27, faces := [[16, 17, 0], [17, 18, 0], [18, 19, 2], [19, 20, 3], [20, 21, 5], [21, 22, 7], [22, 23, 9], [23, 24, 11], [24, 16, 13], [21, 22, 26], [24, 17, 26]] },
    weights := [248, 146, 359, 191, 102, 169, 102, 60, 86, 60, 185, 156, 185, 326, 266, 194, 178, 252, 240, 183, 240, 183, 335, 320, 206, 248, 250, 246, 147, 276, 260, 324, 276, 475, 0, 0, 188, 206, 225, 142, 0, 0, 206, 164, 0, 0, 170, 171, 0, 0, 163, 177, 0, 0, 227, 160, 0, 0, 210, 58, 0, 0, 0, 0, 56], denominator := 9997, positiveScope := true }

def b16CompoundReference : Data :=
  { geometry := { B := 16, N := 27, faces := [[16, 17, 0], [17, 18, 1], [18, 19, 3], [19, 20, 5], [20, 21, 7], [21, 22, 8], [22, 23, 10], [23, 24, 12], [24, 16, 14], [17, 0, 1], [18, 1, 2], [18, 2, 3], [19, 3, 4], [19, 4, 5], [20, 5, 6], [20, 6, 7], [21, 7, 8], [22, 8, 9], [22, 9, 10], [23, 10, 11], [23, 11, 12], [24, 12, 13], [24, 13, 14], [16, 14, 15], [16, 15, 0], [16, 17, 26], [17, 18, 25], [18, 19, 25], [19, 20, 25], [20, 21, 25], [21, 22, 26], [22, 23, 26], [23, 24, 26], [24, 16, 26], [25, 26, 17], [25, 26, 21]] },
    weights := [7871888, 6946974, 11967213, 15502806, 13854967, 21126084, 12369278, 14415224, 12752979, 14415247, 12369293, 12752995, 13854970, 15502802, 21126071, 6946970, 7871888, 11967215, 9370068, 9103802, 11805632, 14669912, 14669921, 15964949, 9103797, 9370062, 11805641, 0, 0, 0, 2995924, 2744761, 2308647, 0, 0, 0, 1140366, 1046351, 991923, 1140325, 991898, 1046320, 0, 0, 0, 2995928, 2308643, 2744763, 0, 0, 0, 14070397, 11677159, 7787629, 0, 0, 0, 4183081, 3353096, 3345799, 0, 0, 0, 0, 0, 0, 4183085, 3345800, 3353108, 0, 0, 0, 14070380, 7787635, 11677133, 8082257, 9541966, 14244015, 0, 0, 0, 5439736, 3678773, 4569944, 3678766, 5439727, 4569937, 0, 0, 0, 9541961, 8082235, 14243995, 12751084, 9322576, 14348432, 0, 0, 0, 9322575, 12751057, 14348399, 5164358, 7444703, 9493815, 5164363, 7444695, 9493806, 21662630, 21169409, 11889673, 7866339, 8851667, 12299960, 9722435, 6993631, 6993644, 9722452, 12299943, 8851654, 7866327, 11889662, 21169394, 21662665, 8269301, 6322517, 10004752, 12621584, 8354984, 5847960, 7349008, 11308159, 11308146, 7348997, 5847951, 8354989, 12621595, 10004744, 6322535, 8269319], denominator := 1000000000, positiveScope := false }

def b16CompoundAlternatives : List Data := [
  { geometry := b16CompoundReference.geometry, weights := [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 18100123, 20591326, 20843986, 21667539, 25485048, 23885393, 13880626, 11616309, 16809484, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 33301403, 31866694, 11605725, 23409105, 22477912, 11224957, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8130421, 5723452, 7272664, 0, 0, 0, 47082772, 17410474, 44206839, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 33301423, 18038973, 43147722, 2970863, 2295140, 2879503, 0, 0, 0, 18026651, 44033361, 45189824, 0, 14, 7, 0, 17, 0, 46156305, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 39880491, 22269212, 25861699, 14877315, 11833938, 17603422, 20715636, 17697518, 0, 0, 19489315, 18770744, 10335841, 7367013, 14056560, 22932898, 20724997, 10793155, 12158187], denominator := 999999998, positiveScope := false },
  { geometry := b16CompoundReference.geometry, weights := [7771406, 4714253, 10779098, 10144258, 6134383, 10449434, 5729337, 6140495, 6115979, 5765361, 5188614, 6197735, 6209786, 11343308, 12990853, 723061, 1213721, 1641000, 183129, 432400, 448158, 21276546, 27639493, 22143350, 22483877, 18955396, 22081150, 0, 0, 0, 0, 0, 0, 0, 84, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9064426, 5841476, 4408232, 17958688, 17851968, 9992194, 20992788, 22316510, 9068055, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 32767780, 12961685, 32585836, 11550030, 9059597, 17645414, 0, 0, 0, 778453, 655687, 745198, 1520759, 2012191, 2033889, 0, 0, 0, 10240204, 9727351, 16691076, 18345494, 11607579, 20455302, 0, 0, 0, 8954984, 19619876, 17595710, 2184173, 3224118, 3741012, 881814, 1461477, 1642960, 45871035, 6250584, 6877766, 70, 0, 5087331, 4788671, 0, 0, 4731754, 5406246, 0, 0, 7747911, 8211554, 7372233, 0, 34481188, 23494565, 26949640, 14991152, 12487890, 17784015, 21997697, 18577718, 0, 0, 18625922, 21708559, 18745628, 11357074, 13374143], denominator := 999999997, positiveScope := false },
  { geometry := b16CompoundReference.geometry, weights := [3226261, 2169848, 4814074, 4955632, 2937102, 5249036, 2023906, 2309756, 2479888, 2309940, 2024089, 2480117, 2937168, 4955776, 5249187, 2170128, 3226707, 4814722, 12572802, 14968762, 16141143, 23349537, 23349521, 22137681, 14968739, 12572747, 16141117, 2544692, 1522967, 1520394, 0, 0, 0, 712689, 655681, 557389, 519006, 452797, 413839, 518832, 413705, 452663, 712519, 557284, 655530, 0, 0, 0, 2544609, 1520328, 1522930, 38336660, 36639016, 14165987, 0, 0, 0, 5829791, 5465660, 4560486, 0, 0, 0, 0, 0, 0, 5829791, 4560500, 5465659, 0, 0, 0, 38337206, 14166035, 36639564, 8022275, 5761980, 12278689, 0, 0, 0, 1384563, 1099318, 1434273, 1099160, 1384403, 1434080, 0, 0, 0, 5761949, 8022257, 12278645, 28931822, 11126030, 27438107, 0, 0, 0, 11126041, 28931970, 27438250, 1710157, 2712403, 3200784, 1710315, 2712674, 3201099, 43736024, 2808893, 4798744, 1868887, 1553758, 2551223, 2429707, 1781221, 1781276, 2429789, 2551311, 1553358, 1868434, 4798748, 2809004, 43736044, 11895045, 10127498, 17986891, 20548171, 12474542, 9414506, 11754600, 17005207, 17005214, 11754613, 9414489, 12474515, 20548144, 17986897, 10127449, 11894954], denominator := 999999995, positiveScope := false },
  { geometry := b16CompoundReference.geometry, weights := [7871888, 6946974, 11967213, 15502806, 13854967, 21126084, 12369278, 14415224, 12752979, 14415247, 12369293, 12752995, 13854970, 15502802, 21126071, 6946970, 7871888, 11967215, 9370068, 9103802, 11805632, 14669912, 14669921, 15964949, 9103797, 9370062, 11805641, 0, 0, 0, 2995924, 2744761, 2308647, 0, 0, 0, 1140366, 1046351, 991923, 1140325, 991898, 1046320, 0, 0, 0, 2995928, 2308643, 2744763, 0, 0, 0, 14070397, 11677159, 7787629, 0, 0, 0, 4183081, 3353096, 3345799, 0, 0, 0, 0, 0, 0, 4183085, 3345800, 3353108, 0, 0, 0, 14070380, 7787635, 11677133, 8082257, 9541966, 14244015, 0, 0, 0, 5439736, 3678773, 4569944, 3678766, 5439727, 4569937, 0, 0, 0, 9541961, 8082235, 14243995, 12751084, 9322576, 14348432, 0, 0, 0, 9322575, 12751057, 14348399, 5164358, 7444703, 9493815, 5164363, 7444695, 9493806, 21662630, 21169409, 11889673, 7866339, 8851667, 12299960, 9722435, 6993631, 6993644, 9722452, 12299943, 8851654, 7866327, 11889662, 21169394, 21662665, 8269301, 6322517, 10004752, 12621584, 8354984, 5847960, 7349008, 11308159, 11308146, 7348997, 5847951, 8354989, 12621595, 10004744, 6322535, 8269319], denominator := 1000000000, positiveScope := false }]

def b16CompoundCuts : Fin 3 → DiskCovering.N27.Lower.Exact.PhaseDifference.Difference 16 := ![⟨0, 6, (330885957541 / 1000000000000)⟩, ⟨0, 8, (456969512960 / 1000000000000)⟩, ⟨0, 7, (418454451642 / 1000000000000)⟩]

end DiskCovering.N27.Lower.B16.Elimination.Residual
end

section
/-! All 194 original positive B16 support sources, read from the compact
provider by their unchanged original index. The paired endpoint uses the
same source twice, so its actual premise is supplied by the one original
framed incidence, with definitionally equal physical center maps. -/
namespace DiskCovering.N27.Lower.B16.Elimination.Residual.B16SupportPhaseBatchFamily
open DiskCovering.N27.Lower.Residual (Data)
open DiskCovering.N27.Lower.Classification
def key (i : Fin 194) : DiskCovering.N27.Lower.Residual.PhaseBatch.Key := ⟨"b16-support", i.val, none⟩
def data : Fin 194 → Data := DiskCovering.N27.Lower.Residual.PhaseClosure.CompactSources.supportData
theorem all_excluded (i : Fin 194) : DiskCovering.N27.Lower.Residual.PhaseClosure.FramedSourceFamily.Excluded 15 (data i) := by
  intro R C hcount frame hframe I
  exact PhaseClosure.CompactSourcesExclusion.support_excluded i C hcount frame hframe I I rfl

end DiskCovering.N27.Lower.B16.Elimination.Residual.B16SupportPhaseBatchFamily
end

section
/-! The positive-scope source and the compound source share physical points. -/
namespace DiskCovering.N27.Lower.B16.Elimination.Residual
open DiskCovering.N27.Lower.Residual (Data Placement checkList checkList_sound)

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem b16Positive230_checked : b16Positive230.check = true := by decide +kernel

theorem b16Positive230_scope : b16Positive230.positiveScope = true := by decide +kernel

theorem b16CompoundReference_checked : b16CompoundReference.check = true := by
  decide +kernel

theorem b16CompoundAlternatives_checked :
    checkList b16CompoundAlternatives = true := by decide +kernel

theorem b16CompoundReference_full :
    b16CompoundReference.positiveScope = false := by decide +kernel

theorem b16CompoundAlternatives_geometry {d : Data}
    (hd : d ∈ b16CompoundAlternatives) :
    d.geometry = b16CompoundReference.geometry := by
  simp only [b16CompoundAlternatives, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl <;> rfl

theorem b16CompoundAlternatives_energy_le {d : Data}
    (hd : d ∈ b16CompoundAlternatives) {n : ℕ} (c : Fin n → Point)
    (p : Placement n) (r : ℝ) (h : p.Premises b16CompoundReference c r) :
    p.energy d c ≤ r ^ 2 := by
  apply DiskCovering.N27.Lower.Residual.Placement.energy_le_sq (checkList_sound b16CompoundAlternatives_checked d hd)
  exact DiskCovering.N27.Lower.Residual.Placement.transport_full b16CompoundReference_full
    (b16CompoundAlternatives_geometry hd).symm h

end DiskCovering.N27.Lower.B16.Elimination.Residual
end
