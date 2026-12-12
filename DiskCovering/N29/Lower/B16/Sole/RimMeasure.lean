module

public import Mathlib.Data.Vector.Basic
public import DiskCovering.Exact.Interval.Interval
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Data.Rat.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import DiskCovering.N29.Lower.B16.Sole.Circle
public import DiskCovering.N29.Lower.B17.K10.FanEndpoints
public import DiskCovering.N29.Lower.B17.K10.FanStepOriginal
public import DiskCovering.N29.Lower.B16.SmallEarGeometry
public import DiskCovering.N29.Lower.B16.Sole.RimCounts
public import DiskCovering.N29.Lower.B15.ClusterEdges
public import DiskCovering.N29.Lower.B17.K11.MarkedEndpoints
public import DiskCovering.N29.Lower.B16.Sole.CurveData

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.RimCounts
def nineCounts : Vector (ℕ×ℕ×ℕ×ℕ) 4 := #v[(0,0,3,6),(0,1,2,7),(0,2,1,8),(1,0,2,8)]
def tariffs : Vector (ℕ×ℕ×ℕ) 3 := #v[(108,38509,106481),(112,35967,103591),(117,32880,100020)]
def selected : Vector (Fin 3) 4 := #v[0,1,2,2]
end DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.RimCounts
namespace DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.PolynomialFan
structure StripRow where
  shell : Exact.Interval.Bounds
  g : Fin 4
  lam : ℚ
def strips : Vector StripRow 6 := #v[⟨⟨47/10,49/10⟩,1,3/4⟩,
  ⟨⟨47/10,49/10⟩,2,0⟩,
  ⟨⟨47/10,49/10⟩,3,0⟩,
  ⟨⟨91/20,47/10⟩,2,1⟩,
  ⟨⟨91/20,47/10⟩,3,0⟩,
  ⟨⟨22/5,91/20⟩,3,0⟩]
end DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.PolynomialFan
namespace DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Central
structure Fee where
  w1 : ℤ
  w2 : ℤ
  w3 : ℤ
  angle : ℤ
  node : ℤ
  roof : ℤ
  deriving DecidableEq, Inhabited
def fees : Vector (Vector Fee 8) 4 := #v[#v[⟨0,0,0,-50000,18729562,187341⟩,⟨-8700,0,0,-50000,15707966,157131⟩,⟨0,0,0,0,12986895,129915⟩,⟨-8454,0,0,0,10635165,106402⟩,⟨-11197,-11197,0,0,6599747,66057⟩,⟨8700,0,0,65000,8999582,90047⟩,⟨8454,0,0,65000,8936100,89412⟩,⟨11197,0,0,65000,9653113,96584⟩],#v[⟨0,0,0,-17400,14869424,148740⟩,⟨-10943,0,0,-17400,11620726,116260⟩,⟨0,0,0,0,12986895,129915⟩,⟨-8454,0,0,0,10635165,106402⟩,⟨-11197,-11197,0,0,6599747,66057⟩,⟨10943,0,0,65000,9585199,95904⟩,⟨8454,0,0,65000,8936100,89412⟩,⟨11197,0,0,65000,9653113,96584⟩],#v[⟨0,0,0,26300,10363882,103684⟩,⟨-4924,0,0,26300,9133311,91382⟩,⟨0,0,0,0,12986895,129915⟩,⟨-8454,0,0,0,10635165,106402⟩,⟨-11197,-11197,0,0,6599747,66057⟩,⟨4924,0,0,65000,8067734,80726⟩,⟨8454,0,0,65000,8936100,89412⟩,⟨11197,0,0,65000,9653113,96584⟩],#v[⟨0,0,0,75000,6180898,61855⟩,⟨1265,0,0,75000,6433583,64382⟩,⟨0,0,0,0,12986895,129915⟩,⟨-8454,0,0,0,10635165,106402⟩,⟨-11197,-11197,0,0,6599747,66057⟩,⟨-1265,0,0,65000,6712981,67176⟩,⟨8454,0,0,65000,8936100,89412⟩,⟨11197,0,0,65000,9653113,96584⟩]]
end DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Central
namespace DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole
open DiskCovering.N29.Lower.Classification (PhysicalDiagram Rim positiveOwners)
open Geometry.Basic (length length_nonneg length_sq sqNorm vadd)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord DiskCovering.N29.Lower.Classification.OwnerAnnulus DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide
open DiskCovering.N29.Lower.Classification.TenInnerRadial Geometry.Wheel.RelativeBoundaryAngle Geometry.Circle.HarmonicCircleMass MeasureTheory
open scoped BigOperators Classical
noncomputable section

def covered (X Y : Point) (c : ℝ) : Set ℝ :=
  {θ | sqDist (vadd X (unitPoint θ)) Y≤c^2}
def weight (X : Point) := density (-2) 1 X
def capDensity (X Y : Point) (c : ℝ) := (covered X Y c).indicator (weight X)
def mass (X Y : Point) (c : ℝ) := (∫ θ in 0..2*Real.pi,capDensity X Y c θ)/2

theorem weight_integrable (X : Point) : IntervalIntegrable (weight X) volume 0 (2*Real.pi) :=
  (show Continuous (weight X) by fun_prop [weight,density]).intervalIntegrable _ _

theorem cap_integrable (X Y : Point) (c : ℝ) : IntervalIntegrable (capDensity X Y c) volume 0 (2*Real.pi) := by
  have measurable : MeasurableSet (covered X Y c) := (isClosed_le
    (show Continuous (fun θ => sqDist (vadd X (unitPoint θ)) Y) by
      fun_prop [sqDist,vadd,unitPoint,Geometry.Wheel.PolarChordDistance.polarPoint]) continuous_const).measurableSet
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)]
  exact (weight_integrable X).1.indicator measurable

theorem total (X : Point) : (∫ θ in 0..2*Real.pi,weight X θ)=2*Real.pi := by
  change (∫ θ in 0..2*Real.pi,density (-2) 1 X θ)=2*Real.pi
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=primitive (-2) 1 X)
    (fun θ _ => primitive_hasDeriv _ _ _ θ) (weight_integrable X)]
  have eq:=primitive_period (-2) 1 X 0
  rw [zero_add] at eq
  linarith only [eq]

variable {n m : ℕ} [NeZero m] {d : Fin n→Point} {mark : Fin n→Rim} {r : ℝ}
variable {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)} {x : Fin n}
variable {v o : Fin m→Fin n} {hb : (positiveOwners d).card=16}
def share (W : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o) (x : Fin n) (w : ℝ) (fee : O→ℝ) (j : Fin m) : ℝ :=
  if label W j∈neighbors D.labels.1 x then (if W.g j=0 then w-fee (DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Arcs.endAt W.g j) else w) else 0

theorem group_budget (C : Circle D Q x) (A : Full D Q v o) (W : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o)
    (hr : 0<r) (w : ℝ) (hw : 0≤w) (fee : O→ℝ) (fees : ∀ i,0≤fee i ∧ fee i≤w) :
    let X:=unitCenter d r x
    w*Real.pi ≤ (∑ j,share W x w fee j*mass X (unitCenter d r (label W j)) 1)+
      ∑ i,fee i*mass X (unitCenter d r (provider W i)) 3 := by
  let X:=unitCenter d r x
  let S:=fun j => unitCenter d r (label W j)
  let B:=fun i => unitCenter d r (provider W i)
  let s:=share W x w fee
  have dens (θ) : 0≤weight X θ := by
    have mx : length X≤49/100:=C.inside.trans (by norm_num [q])
    have xx : sqNorm X≤(49/100:ℝ)^2 := (length_sq X) ▸ pow_le_pow_left₀ (length_nonneg _) mx 2
    exact (show 0≤densityMinimum (-2) 1 (49/100) by norm_num [densityMinimum,minimumPoint,max_def,min_def]).trans
      (density_ge_minimum (by norm_num) (by norm_num) xx θ)
  have nonneg (Y c θ) : 0≤capDensity X Y c θ := by
    by_cases h : θ∈covered X Y c <;> simp [capDensity,h,dens]
  have hs (j) : 0≤s j := by
    unfold s share
    split_ifs <;> first | exact hw | exact sub_nonneg.mpr (fees _).2 | rfl
  let f := fun j θ => s j*capDensity X (S j) 1 θ
  let g := fun i θ => fee i*capDensity X (B i) 3 θ
  have fi (j) : IntervalIntegrable (f j) volume 0 (2*Real.pi):=(cap_integrable X (S j) 1).const_mul _
  have gi (i) : IntervalIntegrable (g i) volume 0 (2*Real.pi):=(cap_integrable X (B i) 3).const_mul _
  have fh (j θ) : 0≤f j θ:=mul_nonneg (hs j) (nonneg _ _ _)
  have gh (i θ) : 0≤g i θ:=mul_nonneg (fees i).1 (nonneg _ _ _)
  have pointwise (θ) : w*weight X θ≤(∑ j,f j θ)+∑ i,g i θ := by
    obtain ⟨j,edge,hit⟩:=inner_cover C A W _ (unitPoint_sqNorm θ)
    have mem : θ∈covered X (S j) 1 := by simpa only [covered,Set.mem_ofPred_eq,one_pow] using hit
    have shellBound:=Finset.single_le_sum (fun k _ => fh k θ) (Finset.mem_univ j)
    by_cases zero : W.g j=0
    · have hit3:=radius_three W hr j _ hit
      have in3 : θ∈covered X (B (DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Arcs.endAt W.g j)) 3 := by
        change sqDist _ _≤(3:ℝ)^2
        simpa only [show (3:ℝ)^2=9 by norm_num] using hit3
      have providerBound:=Finset.single_le_sum (fun k _ => gh k θ) (Finset.mem_univ (DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Arcs.endAt W.g j))
      have paid:=add_le_add shellBound providerBound
      dsimp only [f,g,s] at paid
      rw [share,ite_eq_left edge,ite_eq_left zero,capDensity,Set.indicator_of_mem mem,
        capDensity,Set.indicator_of_mem in3] at paid
      linarith only [paid]
    · have bound:=add_le_add shellBound (Finset.sum_nonneg (s:=Finset.univ) (fun i _ => gh i θ))
      dsimp only [f,s] at bound
      rw [share,ite_eq_left edge,ite_eq_right zero,capDensity,Set.indicator_of_mem mem] at bound
      linarith only [bound]
  have fis : IntervalIntegrable (fun θ => ∑ j,f j θ) volume 0 (2*Real.pi) := by
    have eq : (fun θ => ∑ j,f j θ)=∑ j,f j := by
      funext θ
      rw [Finset.sum_apply]
    rw [eq]
    exact IntervalIntegrable.sum Finset.univ (fun j _ => fi j)
  have gis : IntervalIntegrable (fun θ => ∑ i,g i θ) volume 0 (2*Real.pi) := by
    have eq : (fun θ => ∑ i,g i θ)=∑ i,g i := by
      funext θ
      rw [Finset.sum_apply]
    rw [eq]
    exact IntervalIntegrable.sum Finset.univ (fun i _ => gi i)
  have integrated:=intervalIntegral.integral_mono_on (by positivity : 0≤2*Real.pi)
    ((weight_integrable X).const_mul w) (fis.add gis) (fun θ _ => pointwise θ)
  rw [intervalIntegral.integral_const_mul,total,intervalIntegral.integral_add fis gis,
    intervalIntegral.integral_finsetSum (fun j _ => fi j),intervalIntegral.integral_finsetSum (fun i _ => gi i)] at integrated
  dsimp only [f,g] at integrated
  simp only [intervalIntegral.integral_const_mul] at integrated
  change w*Real.pi≤(∑ j,s j*mass X (S j) 1)+∑ i,fee i*mass X (B i) 3
  simp only [mass,←mul_div_assoc,←Finset.sum_div]
  linarith only [integrated]

def Accounts (D : PhysicalDiagram d mark r) (Q : Finset (Fin n)) (hb : (positiveOwners d).card=16)
    (m : ℕ) [NeZero m] : Prop :=
  ∃ x,Circle D Q x ∧ ∀ (v o : Fin m→Fin n),Full D Q v o → ∀ (W : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o)
    (w : ℝ),0≤w → ∀ fee : O→ℝ,(∀ i,0≤fee i ∧ fee i≤w) →
      w*Real.pi≤(∑ j,share W x w fee j*mass (unitCenter d r x) (unitCenter d r (label W j)) 1)+
        ∑ i,fee i*mass (unitCenter d r x) (unitCenter d r (provider W i)) 3

theorem account (D : PhysicalDiagram d mark r) (hb : (positiveOwners d).card=16) (m : ℕ) [NeZero m]
    (hr : 0<r) (one : ∃ x,Circle D Q x) : Accounts D Q hb m := by
  obtain ⟨x,C⟩:=one
  exact ⟨x,C,fun _ _ A W w hw fee fees => group_budget C A W hr w hw fee fees⟩

end
end DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole
namespace DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Fan
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum Orientation PhysicalDiagram Rim cycleNext positiveOwners switchPoint tripleArea)
open Geometry.Rod (orient)
open Geometry.Basic (cross length vsmul vsub)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord DiskCovering.N29.Lower.Classification.OriginalArea Geometry.Basic.VectorAngle DiskCovering.N29.Lower.Classification.OwnerAnnulus DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen
open B17.K11.Classification.SeventeenEleven B17.Classification.SeventeenEleven B17.Classification.SeventeenEleven.Domain B17.K11.Classification.SeventeenEleven.Domain B17.K10.Classification.SeventeenTen.DeepRim B17.K10.Classification.SeventeenTen.FanLength
open B17.B17Unit22 B17.Fan.B17Unit22.FanOuter DiskCovering.N29.Lower.Classification.B17Unit22.FanOuter B17.Fan.B17Unit22.FanProduct B17.Fan.B17Unit22.FanLedger B17.Fan.B17Unit22.FanChord
open DiskCovering.Energy.SupportCapacity.SupportCapacityGeometry Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
open scoped BigOperators Classical
noncomputable section
variable {n m : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {v o : Fin m→Fin n} {hb : (positiveOwners d).card=16}

abbrev apex (A : Full D Q v o) (hb : (positiveOwners d).card=16) (i : O) := A.third (slot hb i)
abbrev triangle (A : Full D Q v o) (hb : (positiveOwners d).card=16) (i : O) := side D A.third (slot hb i)
def pointAt (D : PhysicalDiagram d mark r) (hb : (positiveOwners d).card=16) (i : O) := scaled d (ownerAt D hb i)
def debit (A : Full D Q v o) (hb : (positiveOwners d).card=16) (T : Orientation D.labels) (i : O) :=
  cross (pointAt D hb i) (pointAt D hb (i+1))/2-area T d (triangle A hb i)-
    (slope:ℝ)*DiskCovering.N29.Lower.B16.Classification.SixteenSmallEar.turn D hb i-(eta:ℝ)*DiskCovering.N29.Lower.Classification.OriginalAngles.corner d (triangle A hb i) (apex A hb i)

theorem actual (A : Full D Q v o) (i : O) :
    triangle A hb i={apex A hb i,ownerAt D hb i,ownerAt D hb (i+1)} ∧ triangle A hb i∈D.labels.1 := by
  refine ⟨?_,A.rimFaces _⟩
  simp only [side,apex,ownerAt,show cycleNext (slot hb i) = slot hb (i+1) from slot_next hb i]

theorem outside (A : Full D Q v o) (B : Autonomous d mark r D.labels Q) (i : O) :
    apex A hb i∉positiveOwners d:=by
  have s:=A.labels.2.1 ▸ A.onShell (slot hb i)
  exact Finset.disjoint_left.mp B.nonowners (Finset.mem_filter.mp s).1

theorem common (M : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ)) (i : O) :
    ∃ w,length w=(B18.Classification.Eighteen.Chord.q:ℝ) ∧ sqDist w (pointAt D hb i)≤1 ∧ sqDist w (pointAt D hb (i+1))≤1:=by
  obtain ⟨s,tie,leg⟩:=D.arcs.closed_arcs.switch_incidence M.covering (slot hb i)
  rw [show cycleNext (slot hb i)=slot hb (i+1) from slot_next hb i] at tie
  let w:=vsmul (B18.Classification.Eighteen.Chord.q:ℝ) (switchPoint D.turns (slot hb i))
  refine ⟨w,?_,B17.K11.Classification.SeventeenEleven.Domain.small M cap leg,B17.K11.Classification.SeventeenEleven.Domain.small M cap (tie ▸ leg)⟩
  change length (vsmul _ _)=(B18.Classification.Eighteen.Chord.q:ℝ)
  rw [Geometry.Wheel.RelativeLiftAngle.length_smul (by norm_num [B18.Classification.Eighteen.Chord.q] : (0:ℝ)≤B18.Classification.Eighteen.Chord.q)]
  simp [length,s]

theorem original_signs (A : Full D Q v o) (B : Autonomous d mark r D.labels Q)
    (M : CappedMinimum 29 n r d) (i : O) :
    0<cross (pointAt D hb i) (pointAt D hb (i+1)) ∧
      0<orient (scaled d (apex A hb i)) (pointAt D hb i) (pointAt D hb (i+1)) := by
  let a:=ownerAt D hb i;let b:=ownerAt D hb (i+1);let z:=apex A hb i
  have own (j : O) : ownerAt D hb j∈positiveOwners d := (DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Cut.rim16 D hb).2.1 ▸ Finset.mem_image_of_mem _ (Finset.mem_univ j)
  have ab : a≠b:=(DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Cut.rim16 D hb).1.ne ((by decide : ∀ t : O,t≠t+1) i)
  have za : z≠a := by
    intro eq
    apply outside A B i
    change z ∈ positiveOwners d
    rw [eq]
    exact own i
  have zb : z≠b := by
    intro eq
    apply outside A B i
    change z ∈ positiveOwners d
    rw [eq]
    exact own (i+1)
  have face : ({a,b,z}:Finset (Fin n))∈D.labels.1:=by
    have eq : triangle A hb i = ({z,a,b} : Finset (Fin n)) := (actual A i).1
    have rotate : ({z,a,b} : Finset (Fin n)) = {a,b,z} := by
      rw [Finset.insert_comm z a,Finset.pair_comm z b]
    exact (eq.trans rotate) ▸ (actual A i).2
  have pair : (a,b)∈D.labels.2:= (DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Cut.rim16 D hb).2.2.symm ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have y:=rim_positive M D.incidences.recurs face pair ab za.symm zb.symm
  have next : cycleNext (slot hb i) = slot hb (i+1) := slot_next hb i
  have ab' : D.owner (slot hb i)≠D.owner (cycleNext (slot hb i)) := by
    rw [next]
    exact ab
  have f:=DiskCovering.N29.Lower.Classification.B17Unit22.FanAdvance.actual_cross M D.arcs ab'
  rw [next] at f
  have sc : cross (pointAt D hb i) (pointAt D hb (i+1))=(B18.Classification.Eighteen.Chord.q:ℝ)^2*cross (d a) (d b):=by dsimp [pointAt,scaled,cross,vsmul,a,b];ring
  rw [sc]
  refine ⟨mul_pos (by norm_num [B18.Classification.Eighteen.Chord.q]) f,?_⟩
  change 0 < orient (vsmul (DiskCovering.N29.Lower.Classification.B17Unit22.OrdinaryFoot.q : ℝ) (d z))
    (vsmul (DiskCovering.N29.Lower.Classification.B17Unit22.OrdinaryFoot.q : ℝ) (d a)) (vsmul (DiskCovering.N29.Lower.Classification.B17Unit22.OrdinaryFoot.q : ℝ) (d b))
  rw [scaled_orient,←orient_rotate (d z) (d a) (d b)]
  exact mul_pos (by norm_num [DiskCovering.N29.Lower.Classification.B17Unit22.OrdinaryFoot.q]) y

/-- The ordinary edge uses the intact boundary handover and the same
circumradius at its true apex in this sixteen-owner disk. -/
theorem ordinary (A : Full D Q v o) (B : Autonomous d mark r D.labels Q) (M : CappedMinimum 29 n r d)
    (coarse : 10/49≤r) (cap : r≤(Root.cap:ℝ)) (T : Orientation D.labels) (pos : ∀ f,0<tripleArea d (T.val f))
    (i : O) : -(2317/1000:ℝ)<debit A hb T i := by
  let a:=ownerAt D hb i;let b:=ownerAt D hb (i+1);let z:=apex A hb i
  let u:=pointAt D hb i;let v':=pointAt D hb (i+1)
  have own (j : O) : ownerAt D hb j∈positiveOwners d:=(DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Cut.rim16 D hb).2.1 ▸ Finset.mem_image_of_mem _ (Finset.mem_univ j)
  have ab : a≠b:=(DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Cut.rim16 D hb).1.ne ((by decide : ∀ t : O,t≠t+1) i)
  have za : z≠a := by
    intro eq
    apply outside A B i
    change z ∈ positiveOwners d
    rw [eq]
    exact own i
  have zb : z≠b := by
    intro eq
    apply outside A B i
    change z ∈ positiveOwners d
    rw [eq]
    exact own (i+1)
  have id : triangle A hb i={z,a,b}:=(actual A i).1
  have mem : ({z,a,b}:Finset (Fin n))∈D.labels.1:=id ▸ (actual A i).2
  let θ:=DiskCovering.N29.Lower.Classification.OriginalAngles.corner d {z,a,b} z
  obtain ⟨R,dp,r0,r1,ang,side,ar⟩:=DiskCovering.N29.Lower.Classification.AnnularPrice.original_apex D M cap T pos za zb ab mem
  let h:=edgeLength u v'/2
  have half : h=R*Real.sin θ:=by change length (vsub (p d a) (p d b))/2=_;linarith only [side]
  obtain ⟨h0,h1,areaLim⟩:=side_area r0 r1 ⟨ang.1.le,ang.2.le⟩ half ar
  have rad (j : O) : (DiskCovering.N29.Lower.Classification.B17Unit22.OrdinaryFoot.q:ℝ)-1≤length (pointAt D hb j):=by
    simpa [pointAt,ownerRange,B17.Classification.SeventeenEleven.Domain.far,B18.Classification.Eighteen.Chord.q,DiskCovering.N29.Lower.Classification.B17Unit22.OrdinaryFoot.q] using (DiskCovering.N29.Lower.B16.Classification.SixteenSmallEar.radii D hb M coarse cap j).1
  obtain ⟨m,x,law,turn,line⟩:=exact_coordinates false u v' (area T d {z,a,b}) ⟨rad i,rad (i+1)⟩
    (fun _=>common M cap i) (original_signs A B M i).1.le h0 h1 areaLim
  obtain ⟨s,inside,charge⟩:=B17.Fan.B17Unit22.FanChord.transfer dp ⟨r0,r1⟩ ang side
  let len:=length (vsub (p d a) (p d b))
  have ceil : (numerator (normBand s):ℝ)≤(top (physSlot (len^2)):ℝ):=by
    exact_mod_cast (of_decide_eq_true (List.all_eq_true.mp (bank_checked.2.2 s) _ inside))
  have scale : 4*h^2=len^2:=by change 4*(len/2)^2=len^2;ring
  have body : (unit:ℝ)*(area T d {z,a,b}+(eta:ℝ)*θ)≤(top (physSlot (4*h^2)):ℝ):=by
    rw [scale]
    exact (mul_le_mul_of_nonneg_left (add_le_add ar (le_refl ((eta : ℝ)*θ)))
      (by norm_num [unit] : (0:ℝ)≤unit)).trans (charge.trans ceil)
  have paid:=B17.K10.Classification.SeventeenTen.FanLength.sound law (show Exact.Interval.Contains ⟨0,1⟩ h by simpa [Exact.Interval.Contains] using And.intro h0 h1)
    body B17.K10.Classification.SeventeenTen.FanLength.checked.1
  rw [turn,line] at paid
  unfold debit;rw [id]
  change -(2317/1000:ℝ)<cross u v'/2-area T d {z,a,b}-(slope:ℝ)*angle u v'-(eta:ℝ)*θ
  norm_num [B17.K10.Classification.SeventeenTen.FanLength.limit] at paid
  linarith
end
end DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Fan
namespace DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Tariff
structure Price where
  mass : ℤ
  tag : ℤ
  proxy : Vector ℤ 4
  receiver : Vector ℤ 4
  zero : Vector ℤ 4
  positive : Vector ℤ 4
  transfer : Vector ℤ 16
  steps : Vector Bool 4
  arities : Vector Bool 4
def cuts : Vector ℕ 16 := #v[153,155,158,161,165,169,173,178,183,189,195,202,209,217,226,238]
def prices : Vector Price 5 := #v[
  ⟨130733,9293,#v[0,0,111863,58352],#v[0,0,126735,105128],#v[0,64792,97,29103],#v[0,317713,605523,893121],#v[1391,5302,5176,3757,6126,3414,2219,597,0,0,0,0,0,0,0,0],#v[false,true,true,true],#v[true,true,true,true]⟩,
  ⟨25518,1029,#v[0,0,23113,12823],#v[0,0,22775,19902],#v[0,11672,24,4814],#v[0,310653,606033,881167],#v[0,1306,1010,738,1191,1144,881,716,243,0,0,0,0,0,0,0],#v[false,true,true,true],#v[true,true,true,true]⟩,
  ⟨58481,3178,#v[0,48430,52417,0],#v[0,27798,32280,-5000000],#v[0,2525,75,39741],#v[0,-4998016,604523,886631],#v[0,515,398,0,760,272,209,0,0,0,0,0,0,0,0,0],#v[false,false,true,true],#v[true,true,true,false]⟩,
  ⟨75437,5627,#v[0,0,0,0],#v[0,0,-5000000,-5000000],#v[0,32460,32460,32460],#v[0,-4998730,603808,887068],#v[2333,1529,2987,1664,4039,3290,2693,1766,512,0,0,0,0,0,0,0],#v[false,false,true,true],#v[true,true,false,false]⟩,
  ⟨274497,28710,#v[0,65866,0,234046],#v[0,43287,-5000000,199207],#v[0,129631,180384,372],#v[0,-4986464,616075,895752],#v[1251,820,359,0,0,0,0,0,0,0,0,0,0,0,0,0],#v[false,false,true,true],#v[true,true,false,true]⟩]
structure Key where
  degree : ℕ
  advances : Vector ℕ 4
  providers : Vector ℕ 4
  deriving DecidableEq
def keys : Vector (Key × Fin 5) 248 := #v[
  (⟨5,#v[3,2,7,0],#v[6,3,0,0]⟩,0),
  (⟨5,#v[3,2,7,0],#v[7,1,1,0]⟩,0),
  (⟨5,#v[3,2,7,0],#v[8,0,0,1]⟩,0),
  (⟨5,#v[3,3,5,1],#v[6,3,0,0]⟩,0),
  (⟨5,#v[3,3,5,1],#v[7,1,1,0]⟩,0),
  (⟨5,#v[3,3,5,1],#v[8,0,0,1]⟩,0),
  (⟨5,#v[3,4,3,2],#v[6,3,0,0]⟩,0),
  (⟨5,#v[3,4,3,2],#v[7,1,1,0]⟩,0),
  (⟨5,#v[3,4,3,2],#v[8,0,0,1]⟩,0),
  (⟨5,#v[4,0,8,0],#v[4,4,0,0]⟩,0),
  (⟨5,#v[4,0,8,0],#v[5,2,1,0]⟩,0),
  (⟨5,#v[4,0,8,0],#v[6,0,2,0]⟩,2),
  (⟨5,#v[4,0,8,0],#v[6,1,0,1]⟩,4),
  (⟨5,#v[4,1,6,1],#v[4,4,0,0]⟩,0),
  (⟨5,#v[4,1,6,1],#v[5,2,1,0]⟩,0),
  (⟨5,#v[4,1,6,1],#v[6,0,2,0]⟩,0),
  (⟨5,#v[4,1,6,1],#v[6,1,0,1]⟩,0),
  (⟨5,#v[4,2,4,2],#v[4,4,0,0]⟩,0),
  (⟨5,#v[4,2,4,2],#v[5,2,1,0]⟩,0),
  (⟨5,#v[4,2,4,2],#v[6,0,2,0]⟩,0),
  (⟨5,#v[4,2,4,2],#v[6,1,0,1]⟩,0),
  (⟨5,#v[5,0,5,2],#v[2,5,0,0]⟩,3),
  (⟨5,#v[5,0,5,2],#v[3,3,1,0]⟩,2),
  (⟨5,#v[5,0,5,2],#v[4,1,2,0]⟩,2),
  (⟨5,#v[5,0,5,2],#v[4,2,0,1]⟩,4),
  (⟨6,#v[3,2,7,0],#v[6,3,0,0]⟩,0),
  (⟨6,#v[3,2,7,0],#v[7,1,1,0]⟩,0),
  (⟨6,#v[3,2,7,0],#v[8,0,0,1]⟩,0),
  (⟨6,#v[3,3,5,1],#v[6,3,0,0]⟩,0),
  (⟨6,#v[3,3,5,1],#v[7,1,1,0]⟩,0),
  (⟨6,#v[3,3,5,1],#v[8,0,0,1]⟩,0),
  (⟨6,#v[3,4,3,2],#v[6,3,0,0]⟩,0),
  (⟨6,#v[3,4,3,2],#v[7,1,1,0]⟩,0),
  (⟨6,#v[3,4,3,2],#v[8,0,0,1]⟩,0),
  (⟨6,#v[3,5,1,3],#v[6,3,0,0]⟩,0),
  (⟨6,#v[3,5,1,3],#v[7,1,1,0]⟩,0),
  (⟨6,#v[3,5,1,3],#v[8,0,0,1]⟩,0),
  (⟨6,#v[4,0,8,0],#v[4,4,0,0]⟩,0),
  (⟨6,#v[4,0,8,0],#v[5,2,1,0]⟩,0),
  (⟨6,#v[4,0,8,0],#v[6,0,2,0]⟩,2),
  (⟨6,#v[4,0,8,0],#v[6,1,0,1]⟩,4),
  (⟨6,#v[4,1,6,1],#v[4,4,0,0]⟩,0),
  (⟨6,#v[4,1,6,1],#v[5,2,1,0]⟩,0),
  (⟨6,#v[4,1,6,1],#v[6,0,2,0]⟩,0),
  (⟨6,#v[4,1,6,1],#v[6,1,0,1]⟩,0),
  (⟨6,#v[4,2,4,2],#v[4,4,0,0]⟩,0),
  (⟨6,#v[4,2,4,2],#v[5,2,1,0]⟩,0),
  (⟨6,#v[4,2,4,2],#v[6,0,2,0]⟩,0),
  (⟨6,#v[4,2,4,2],#v[6,1,0,1]⟩,0),
  (⟨6,#v[4,3,2,3],#v[4,4,0,0]⟩,0),
  (⟨6,#v[4,3,2,3],#v[5,2,1,0]⟩,0),
  (⟨6,#v[4,3,2,3],#v[6,0,2,0]⟩,0),
  (⟨6,#v[4,3,2,3],#v[6,1,0,1]⟩,0),
  (⟨6,#v[5,0,5,2],#v[2,5,0,0]⟩,3),
  (⟨6,#v[5,0,5,2],#v[3,3,1,0]⟩,2),
  (⟨6,#v[5,0,5,2],#v[4,1,2,0]⟩,2),
  (⟨6,#v[5,0,5,2],#v[4,2,0,1]⟩,4),
  (⟨6,#v[5,1,3,3],#v[2,5,0,0]⟩,1),
  (⟨6,#v[5,1,3,3],#v[3,3,1,0]⟩,1),
  (⟨6,#v[5,1,3,3],#v[4,1,2,0]⟩,1),
  (⟨6,#v[5,1,3,3],#v[4,2,0,1]⟩,1),
  (⟨7,#v[3,2,7,0],#v[6,3,0,0]⟩,0),
  (⟨7,#v[3,2,7,0],#v[7,1,1,0]⟩,0),
  (⟨7,#v[3,2,7,0],#v[8,0,0,1]⟩,0),
  (⟨7,#v[3,3,5,1],#v[6,3,0,0]⟩,0),
  (⟨7,#v[3,3,5,1],#v[7,1,1,0]⟩,0),
  (⟨7,#v[3,3,5,1],#v[8,0,0,1]⟩,0),
  (⟨7,#v[3,4,3,2],#v[6,3,0,0]⟩,0),
  (⟨7,#v[3,4,3,2],#v[7,1,1,0]⟩,0),
  (⟨7,#v[3,4,3,2],#v[8,0,0,1]⟩,0),
  (⟨7,#v[3,5,1,3],#v[6,3,0,0]⟩,0),
  (⟨7,#v[3,5,1,3],#v[7,1,1,0]⟩,0),
  (⟨7,#v[3,5,1,3],#v[8,0,0,1]⟩,0),
  (⟨7,#v[4,0,8,0],#v[4,4,0,0]⟩,0),
  (⟨7,#v[4,0,8,0],#v[5,2,1,0]⟩,0),
  (⟨7,#v[4,0,8,0],#v[6,0,2,0]⟩,2),
  (⟨7,#v[4,0,8,0],#v[6,1,0,1]⟩,4),
  (⟨7,#v[4,1,6,1],#v[4,4,0,0]⟩,0),
  (⟨7,#v[4,1,6,1],#v[5,2,1,0]⟩,0),
  (⟨7,#v[4,1,6,1],#v[6,0,2,0]⟩,0),
  (⟨7,#v[4,1,6,1],#v[6,1,0,1]⟩,0),
  (⟨7,#v[4,2,4,2],#v[4,4,0,0]⟩,0),
  (⟨7,#v[4,2,4,2],#v[5,2,1,0]⟩,0),
  (⟨7,#v[4,2,4,2],#v[6,0,2,0]⟩,0),
  (⟨7,#v[4,2,4,2],#v[6,1,0,1]⟩,0),
  (⟨7,#v[4,3,2,3],#v[4,4,0,0]⟩,0),
  (⟨7,#v[4,3,2,3],#v[5,2,1,0]⟩,0),
  (⟨7,#v[4,3,2,3],#v[6,0,2,0]⟩,0),
  (⟨7,#v[4,3,2,3],#v[6,1,0,1]⟩,0),
  (⟨7,#v[5,0,5,2],#v[2,5,0,0]⟩,3),
  (⟨7,#v[5,0,5,2],#v[3,3,1,0]⟩,2),
  (⟨7,#v[5,0,5,2],#v[4,1,2,0]⟩,2),
  (⟨7,#v[5,0,5,2],#v[4,2,0,1]⟩,4),
  (⟨7,#v[5,1,3,3],#v[2,5,0,0]⟩,1),
  (⟨7,#v[5,1,3,3],#v[3,3,1,0]⟩,1),
  (⟨7,#v[5,1,3,3],#v[4,1,2,0]⟩,1),
  (⟨7,#v[5,1,3,3],#v[4,2,0,1]⟩,1),
  (⟨8,#v[3,2,7,0],#v[6,3,0,0]⟩,0),
  (⟨8,#v[3,2,7,0],#v[7,1,1,0]⟩,0),
  (⟨8,#v[3,2,7,0],#v[8,0,0,1]⟩,0),
  (⟨8,#v[3,3,5,1],#v[6,3,0,0]⟩,0),
  (⟨8,#v[3,3,5,1],#v[7,1,1,0]⟩,0),
  (⟨8,#v[3,3,5,1],#v[8,0,0,1]⟩,0),
  (⟨8,#v[3,4,3,2],#v[6,3,0,0]⟩,0),
  (⟨8,#v[3,4,3,2],#v[7,1,1,0]⟩,0),
  (⟨8,#v[3,4,3,2],#v[8,0,0,1]⟩,0),
  (⟨8,#v[4,0,8,0],#v[4,4,0,0]⟩,0),
  (⟨8,#v[4,0,8,0],#v[5,2,1,0]⟩,0),
  (⟨8,#v[4,0,8,0],#v[6,0,2,0]⟩,2),
  (⟨8,#v[4,0,8,0],#v[6,1,0,1]⟩,4),
  (⟨8,#v[4,1,6,1],#v[4,4,0,0]⟩,0),
  (⟨8,#v[4,1,6,1],#v[5,2,1,0]⟩,0),
  (⟨8,#v[4,1,6,1],#v[6,0,2,0]⟩,0),
  (⟨8,#v[4,1,6,1],#v[6,1,0,1]⟩,0),
  (⟨8,#v[4,2,4,2],#v[4,4,0,0]⟩,0),
  (⟨8,#v[4,2,4,2],#v[5,2,1,0]⟩,0),
  (⟨8,#v[4,2,4,2],#v[6,0,2,0]⟩,0),
  (⟨8,#v[4,2,4,2],#v[6,1,0,1]⟩,0),
  (⟨8,#v[5,0,5,2],#v[2,5,0,0]⟩,3),
  (⟨8,#v[5,0,5,2],#v[3,3,1,0]⟩,2),
  (⟨8,#v[5,0,5,2],#v[4,1,2,0]⟩,2),
  (⟨8,#v[5,0,5,2],#v[4,2,0,1]⟩,1),
  (⟨5,#v[0,8,4,0],#v[12,0,0,0]⟩,0),
  (⟨5,#v[0,9,2,1],#v[12,0,0,0]⟩,0),
  (⟨5,#v[0,10,0,2],#v[12,0,0,0]⟩,0),
  (⟨5,#v[1,6,5,0],#v[10,1,0,0]⟩,0),
  (⟨5,#v[1,7,3,1],#v[10,1,0,0]⟩,0),
  (⟨5,#v[1,8,1,2],#v[10,1,0,0]⟩,0),
  (⟨5,#v[2,4,6,0],#v[8,2,0,0]⟩,0),
  (⟨5,#v[2,4,6,0],#v[9,0,1,0]⟩,0),
  (⟨5,#v[2,5,4,1],#v[8,2,0,0]⟩,0),
  (⟨5,#v[2,5,4,1],#v[9,0,1,0]⟩,0),
  (⟨5,#v[2,6,2,2],#v[8,2,0,0]⟩,0),
  (⟨5,#v[2,6,2,2],#v[9,0,1,0]⟩,0),
  (⟨5,#v[2,7,0,3],#v[8,2,0,0]⟩,0),
  (⟨5,#v[2,7,0,3],#v[9,0,1,0]⟩,0),
  (⟨5,#v[3,5,1,3],#v[6,3,0,0]⟩,0),
  (⟨5,#v[3,5,1,3],#v[7,1,1,0]⟩,0),
  (⟨5,#v[3,5,1,3],#v[8,0,0,1]⟩,0),
  (⟨5,#v[4,3,2,3],#v[4,4,0,0]⟩,0),
  (⟨5,#v[4,3,2,3],#v[5,2,1,0]⟩,0),
  (⟨5,#v[4,3,2,3],#v[6,0,2,0]⟩,0),
  (⟨5,#v[4,3,2,3],#v[6,1,0,1]⟩,0),
  (⟨5,#v[4,4,0,4],#v[4,4,0,0]⟩,0),
  (⟨5,#v[4,4,0,4],#v[5,2,1,0]⟩,0),
  (⟨5,#v[4,4,0,4],#v[6,0,2,0]⟩,0),
  (⟨5,#v[4,4,0,4],#v[6,1,0,1]⟩,0),
  (⟨5,#v[5,1,3,3],#v[2,5,0,0]⟩,1),
  (⟨5,#v[5,1,3,3],#v[3,3,1,0]⟩,1),
  (⟨5,#v[5,1,3,3],#v[4,1,2,0]⟩,1),
  (⟨5,#v[5,1,3,3],#v[4,2,0,1]⟩,1),
  (⟨5,#v[5,2,1,4],#v[2,5,0,0]⟩,1),
  (⟨5,#v[5,2,1,4],#v[3,3,1,0]⟩,1),
  (⟨5,#v[5,2,1,4],#v[4,1,2,0]⟩,1),
  (⟨5,#v[5,2,1,4],#v[4,2,0,1]⟩,1),
  (⟨5,#v[6,0,2,4],#v[0,6,0,0]⟩,1),
  (⟨5,#v[6,0,2,4],#v[1,4,1,0]⟩,1),
  (⟨5,#v[6,1,0,5],#v[0,6,0,0]⟩,1),
  (⟨5,#v[6,1,0,5],#v[1,4,1,0]⟩,1),
  (⟨6,#v[0,8,4,0],#v[12,0,0,0]⟩,0),
  (⟨6,#v[0,9,2,1],#v[12,0,0,0]⟩,0),
  (⟨6,#v[0,10,0,2],#v[12,0,0,0]⟩,0),
  (⟨6,#v[1,6,5,0],#v[10,1,0,0]⟩,0),
  (⟨6,#v[1,7,3,1],#v[10,1,0,0]⟩,0),
  (⟨6,#v[1,8,1,2],#v[10,1,0,0]⟩,0),
  (⟨6,#v[2,4,6,0],#v[8,2,0,0]⟩,0),
  (⟨6,#v[2,4,6,0],#v[9,0,1,0]⟩,0),
  (⟨6,#v[2,5,4,1],#v[8,2,0,0]⟩,0),
  (⟨6,#v[2,5,4,1],#v[9,0,1,0]⟩,0),
  (⟨6,#v[2,6,2,2],#v[8,2,0,0]⟩,0),
  (⟨6,#v[2,6,2,2],#v[9,0,1,0]⟩,0),
  (⟨6,#v[2,7,0,3],#v[8,2,0,0]⟩,0),
  (⟨6,#v[2,7,0,3],#v[9,0,1,0]⟩,0),
  (⟨6,#v[4,4,0,4],#v[4,4,0,0]⟩,1),
  (⟨6,#v[4,4,0,4],#v[5,2,1,0]⟩,1),
  (⟨6,#v[4,4,0,4],#v[6,0,2,0]⟩,1),
  (⟨6,#v[4,4,0,4],#v[6,1,0,1]⟩,1),
  (⟨6,#v[5,2,1,4],#v[2,5,0,0]⟩,1),
  (⟨6,#v[5,2,1,4],#v[3,3,1,0]⟩,1),
  (⟨6,#v[5,2,1,4],#v[4,1,2,0]⟩,1),
  (⟨6,#v[5,2,1,4],#v[4,2,0,1]⟩,1),
  (⟨6,#v[6,0,2,4],#v[0,6,0,0]⟩,1),
  (⟨6,#v[6,0,2,4],#v[1,4,1,0]⟩,1),
  (⟨6,#v[6,1,0,5],#v[0,6,0,0]⟩,1),
  (⟨6,#v[6,1,0,5],#v[1,4,1,0]⟩,1),
  (⟨7,#v[0,8,4,0],#v[12,0,0,0]⟩,0),
  (⟨7,#v[0,9,2,1],#v[12,0,0,0]⟩,0),
  (⟨7,#v[0,10,0,2],#v[12,0,0,0]⟩,0),
  (⟨7,#v[1,6,5,0],#v[10,1,0,0]⟩,0),
  (⟨7,#v[1,7,3,1],#v[10,1,0,0]⟩,0),
  (⟨7,#v[1,8,1,2],#v[10,1,0,0]⟩,0),
  (⟨7,#v[2,4,6,0],#v[8,2,0,0]⟩,0),
  (⟨7,#v[2,4,6,0],#v[9,0,1,0]⟩,0),
  (⟨7,#v[2,5,4,1],#v[8,2,0,0]⟩,0),
  (⟨7,#v[2,5,4,1],#v[9,0,1,0]⟩,0),
  (⟨7,#v[2,6,2,2],#v[8,2,0,0]⟩,0),
  (⟨7,#v[2,6,2,2],#v[9,0,1,0]⟩,0),
  (⟨7,#v[2,7,0,3],#v[8,2,0,0]⟩,0),
  (⟨7,#v[2,7,0,3],#v[9,0,1,0]⟩,0),
  (⟨7,#v[4,4,0,4],#v[4,4,0,0]⟩,1),
  (⟨7,#v[4,4,0,4],#v[5,2,1,0]⟩,1),
  (⟨7,#v[4,4,0,4],#v[6,0,2,0]⟩,1),
  (⟨7,#v[4,4,0,4],#v[6,1,0,1]⟩,1),
  (⟨7,#v[5,2,1,4],#v[2,5,0,0]⟩,1),
  (⟨7,#v[5,2,1,4],#v[3,3,1,0]⟩,1),
  (⟨7,#v[5,2,1,4],#v[4,1,2,0]⟩,1),
  (⟨7,#v[5,2,1,4],#v[4,2,0,1]⟩,1),
  (⟨7,#v[6,0,2,4],#v[0,6,0,0]⟩,1),
  (⟨7,#v[6,0,2,4],#v[1,4,1,0]⟩,1),
  (⟨7,#v[6,1,0,5],#v[0,6,0,0]⟩,1),
  (⟨7,#v[6,1,0,5],#v[1,4,1,0]⟩,1),
  (⟨8,#v[0,8,4,0],#v[12,0,0,0]⟩,0),
  (⟨8,#v[0,9,2,1],#v[12,0,0,0]⟩,0),
  (⟨8,#v[0,10,0,2],#v[12,0,0,0]⟩,0),
  (⟨8,#v[1,6,5,0],#v[10,1,0,0]⟩,0),
  (⟨8,#v[1,7,3,1],#v[10,1,0,0]⟩,0),
  (⟨8,#v[1,8,1,2],#v[10,1,0,0]⟩,0),
  (⟨8,#v[2,4,6,0],#v[8,2,0,0]⟩,0),
  (⟨8,#v[2,4,6,0],#v[9,0,1,0]⟩,0),
  (⟨8,#v[2,5,4,1],#v[8,2,0,0]⟩,0),
  (⟨8,#v[2,5,4,1],#v[9,0,1,0]⟩,0),
  (⟨8,#v[2,6,2,2],#v[8,2,0,0]⟩,0),
  (⟨8,#v[2,6,2,2],#v[9,0,1,0]⟩,0),
  (⟨8,#v[2,7,0,3],#v[8,2,0,0]⟩,0),
  (⟨8,#v[2,7,0,3],#v[9,0,1,0]⟩,0),
  (⟨8,#v[3,5,1,3],#v[6,3,0,0]⟩,0),
  (⟨8,#v[3,5,1,3],#v[7,1,1,0]⟩,0),
  (⟨8,#v[3,5,1,3],#v[8,0,0,1]⟩,0),
  (⟨8,#v[4,3,2,3],#v[4,4,0,0]⟩,1),
  (⟨8,#v[4,3,2,3],#v[5,2,1,0]⟩,1),
  (⟨8,#v[4,3,2,3],#v[6,0,2,0]⟩,0),
  (⟨8,#v[4,3,2,3],#v[6,1,0,1]⟩,1),
  (⟨8,#v[4,4,0,4],#v[4,4,0,0]⟩,1),
  (⟨8,#v[4,4,0,4],#v[5,2,1,0]⟩,1),
  (⟨8,#v[4,4,0,4],#v[6,0,2,0]⟩,1),
  (⟨8,#v[4,4,0,4],#v[6,1,0,1]⟩,1),
  (⟨8,#v[5,1,3,3],#v[2,5,0,0]⟩,1),
  (⟨8,#v[5,1,3,3],#v[3,3,1,0]⟩,1),
  (⟨8,#v[5,1,3,3],#v[4,1,2,0]⟩,1),
  (⟨8,#v[5,1,3,3],#v[4,2,0,1]⟩,1),
  (⟨8,#v[5,2,1,4],#v[2,5,0,0]⟩,1),
  (⟨8,#v[5,2,1,4],#v[3,3,1,0]⟩,1),
  (⟨8,#v[5,2,1,4],#v[4,1,2,0]⟩,1),
  (⟨8,#v[5,2,1,4],#v[4,2,0,1]⟩,1),
  (⟨8,#v[6,0,2,4],#v[0,6,0,0]⟩,1),
  (⟨8,#v[6,0,2,4],#v[1,4,1,0]⟩,1),
  (⟨8,#v[6,1,0,5],#v[0,6,0,0]⟩,1),
  (⟨8,#v[6,1,0,5],#v[1,4,1,0]⟩,1)]
end DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Tariff
namespace DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.RimCounts
open DiskCovering.N29.Lower.Classification (Autonomous PhysicalDiagram Rim ShellPatch positiveOwners)
open B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen
def mu (j : Fin 4) : ℚ := ((tariffs.get (selected.get j)).1:ℚ)/100
def ordinary (j : Fin 4) : ℚ := ((tariffs.get (selected.get j)).2.1:ℚ)/100000
def joined (j : Fin 4) : ℚ := ((tariffs.get (selected.get j)).2.2:ℚ)/100000
def fixedPart (j : Fin 4) : ℚ :=
  let (a,b,c,h):=nineCounts.get j
  let tri:ℚ:=1299039/1000000
  h*joined j+(9-h:ℕ)*ordinary j+a*tri+b*(195737/100000)+c*(tri+2*(66794/100000))
def limit (j : Fin 4) (pi : ℝ) : ℝ := (fixedPart j:ℝ)+2*(mu j:ℝ)*pi

theorem identified (t : ℕ×ℕ×ℕ×ℕ) (m : t∈rows9) : ∃ j : Fin 4,nineCounts.get j=t := by
  simp only [rows9,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩
  · exact ⟨2,rfl⟩
  · exact ⟨3,rfl⟩

theorem gaps : ∀ j : Fin 4,0≤mu j ∧
    fixedPart j+2*mu j*(3141593/1000000)+3/50<20*(3141592/1000000)-16*(633/250) := by decide +kernel

theorem separation (j : Fin 4) : limit j Real.pi+3/50<20*Real.pi-16*(633/250) := by
  obtain ⟨m,g⟩:=gaps j
  have mr : 0≤(mu j:ℝ):=by exact_mod_cast m
  have gr := (Rat.cast_lt (K:=ℝ)).mpr g
  push_cast at gr
  have up:=mul_le_mul_of_nonneg_left Real.pi_lt_d6.le (mul_nonneg (by norm_num : 0≤(2:ℝ)) mr)
  unfold limit
  linarith only [up,gr,Real.pi_gt_d6]

variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
variable {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)} {x : Fin n}
def Account (P : ShellPatch (positiveOwners d) Q D.labels.1) (x : Fin n) : Prop :=
  let S:=pure D Q x;let G:=stars D Q x
  ∃ j : Fin 4,nineCounts.get j=(cells P S 0,cells P S 1,cells P S 2,cells P G 1) ∧
    ∀ T : ℝ,20*Real.pi-16*(633/250)≤T → T≤limit j Real.pi → False

theorem account (P : ShellPatch (positiveOwners d) Q D.labels.1) (A : Autonomous d mark r D.labels Q)
    (attach : n<(positiveOwners d).card+Q.card+4) (C : Circle D Q x)
    (size : P.size=12) (cardQ : Q.card=13) (degree : (neighbors D.labels.1 x).card=9) : Account P x := by
  obtain ⟨j,whereAt⟩:=identified _ (nine P A attach C size cardQ degree)
  exact ⟨j,whereAt,fun T low high=>by linarith only [separation j,low,high]⟩
end DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.RimCounts
namespace DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole
open DiskCovering.N29.Lower.Classification (PhysicalDiagram Rim diskEdges ownerShell positiveOwners)
open Geometry.Basic (dot length length_sq length_vsub_triangle sqDist_eq sqNorm vadd vsub)
open DiskCovering.N29.Lower.Classification.OwnerAnnulus DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide DiskCovering.N29.Lower.Classification.TenInnerRadial B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord
open Geometry.Wheel.PolarChordDistance Geometry.Wheel.RelativeBoundaryAngle Geometry.Circle.HarmonicCircleMass MeasureTheory
open scoped Classical BigOperators
noncomputable section

def threshold (s c : ℝ) : ℝ := (s^2+1-c^2)/(2*s)
def footprint (t s y c : ℝ) : ℝ :=
  let C:=threshold s c
  let b:=(t^2-s^2-y)/(2*s)
  Real.arccos C+Real.sqrt (1-C^2)*(-2*b+2*C*(b^2-y/2))

private theorem periodic (X Y : Point) (c : ℝ) :
    Function.Periodic (capDensity X Y c) (2*Real.pi) := by
  intro θ
  have w : weight X (θ+2*Real.pi)=weight X θ := by
    simp only [weight,density_eq_quadratic,unitPoint_add_two_pi]
  by_cases h : θ∈covered X Y c
  · have h' : θ+2*Real.pi∈covered X Y c := by simpa only [covered,Set.mem_ofPred_eq,unitPoint_add_two_pi] using h
    simp only [capDensity,Set.indicator_of_mem h,Set.indicator_of_mem h',w]
  · have h' : θ+2*Real.pi∉covered X Y c := by simpa only [covered,Set.mem_ofPred_eq,unitPoint_add_two_pi] using h
    simp only [capDensity,Set.indicator_of_notMem h,Set.indicator_of_notMem h']

/-- Cut the integration interval at the antipode of this very disk's direction.
The two rays at the seam and a tangent singleton carry their genuine Lebesgue mass. -/
theorem mass_eq_footprint (X Y : Point) (c : ℝ) (pos : 0<length (vsub Y X))
    (bottom : -1≤threshold (length (vsub Y X)) c) :
    mass X Y c=footprint (length Y) (length (vsub Y X)) (sqNorm X) c := by
  let s:=length (vsub Y X)
  let φ:=Geometry.CentralPatch.DiskRayCone.phase (vsub Y X)
  let C:=threshold s c
  let a:=Real.arccos C
  have hs : 0<s:=pos
  have rep : vsub Y X=polarPoint s φ:=Geometry.CentralPatch.DiskRayCone.phase_rep _ pos
  have criterion (θ) : θ∈covered X Y c ↔ C≤Real.cos (θ-φ) := by
    have delta : sqDist (vadd X (unitPoint θ)) Y=sqDist (unitPoint θ) (vsub Y X) := by
      dsimp [sqDist,vadd,vsub,sqNorm];ring
    have prod : dot (unitPoint θ) (vsub Y X)=s*Real.cos (θ-φ) := by
      rw [rep,Real.cos_sub];dsimp [unitPoint,polarPoint,dot];ring
    change sqDist (vadd X (unitPoint θ)) Y≤c^2 ↔ (s^2+1-c^2)/(2*s)≤_
    rw [delta,sqDist_eq,unitPoint_sqNorm,←length_sq,prod,div_le_iff₀ (by positivity)]
    change 1+s^2-2*(s*Real.cos (θ-φ))≤c^2 ↔ _
    constructor <;> intro h <;> linarith only [h]
  by_cases outside : 1<C
  · have empty : covered X Y c=∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro θ h
      linarith only [(criterion θ).mp h,Real.cos_le_one (θ-φ),outside]
    have angle : Real.arccos C=0:=Real.arccos_of_one_le outside.le
    have root : Real.sqrt (1-C^2)=0:=Real.sqrt_eq_zero_of_nonpos (by nlinarith [outside])
    change mass X Y c=a+Real.sqrt (1-C^2)*_
    simp [mass,capDensity,empty,a,angle,root]
  have hc : C≤1:=le_of_not_gt outside
  have lo : 0≤a:=Real.arccos_nonneg _
  have hi : a≤Real.pi:=Real.arccos_le_pi _
  have ca : Real.cos a=C:=Real.cos_arccos bottom hc
  have cut : Set.Icc (φ-a) (φ+a)⊆Set.Icc (φ-Real.pi) (φ+Real.pi) :=
    Set.Icc_subset_Icc (by linarith) (by linarith)
  have seam := (periodic X Y c).intervalIntegral_add_eq 0 (φ-Real.pi)
  rw [zero_add,show φ-Real.pi+2*Real.pi=φ+Real.pi by ring] at seam
  have arc : (∫ θ in φ-Real.pi..φ+Real.pi,capDensity X Y c θ)=
      ∫ θ in φ-a..φ+a,weight X θ := by
    have eqInd : (∫ θ in φ-Real.pi..φ+Real.pi,capDensity X Y c θ)=
        ∫ θ in φ-Real.pi..φ+Real.pi,(Set.Icc (φ-a) (φ+a)).indicator (weight X) θ := by
      apply intervalIntegral.integral_congr
      intro θ hθ
      rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hθ
      have absθ : |θ-φ|≤Real.pi:=abs_le.mpr ⟨by linarith [hθ.1],by linarith [hθ.2]⟩
      have mem : θ∈covered X Y c ↔ θ∈Set.Icc (φ-a) (φ+a) := by
        rw [criterion,←ca,←Real.cos_abs (θ-φ),Real.strictAntiOn_cos.le_iff_ge ⟨lo,hi⟩ ⟨abs_nonneg _,absθ⟩,abs_le]
        change _ ↔ _ ≤ _ ∧ _ ≤ _
        constructor <;> rintro ⟨l,h⟩ <;> constructor <;> linarith
      by_cases h : θ∈covered X Y c
      · simp [capDensity,h,mem.mp h]
      · simp [capDensity,h,mt mem.mpr h]
    rw [eqInd,intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
      ←MeasureTheory.integral_Icc_eq_integral_Ioc,MeasureTheory.setIntegral_indicator measurableSet_Icc,
      Set.inter_eq_right.mpr cut,MeasureTheory.integral_Icc_eq_integral_Ioc,
      intervalIntegral.integral_of_le (by linarith)]
  have proj : dot X (unitPoint φ)=(length Y^2-s^2-sqNorm X)/(2*s) := by
    have pr : dot X (vsub Y X)=s*dot X (unitPoint φ) := by
      rw [rep];dsimp [dot,polarPoint,unitPoint];ring
    have gram : length Y^2-s^2-sqNorm X=2*dot X (vsub Y X) := by
      dsimp [s];rw [length_sq,length_sq];dsimp [sqNorm,dot,vsub];ring
    rw [gram,pr];field_simp [hs.ne']
  change (∫ θ in 0..2*Real.pi,capDensity X Y c θ)/2=a+Real.sqrt (1-C^2)*_
  rw [seam,arc,weight,intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=primitive (-2) 1 X)
    (fun θ _ => primitive_hasDeriv _ _ _ θ)
    ((show Continuous (weight X) by fun_prop [weight,density]).intervalIntegrable _ _),
    halfMass_formula,Real.sin_two_mul,ca,proj]
  have sa : Real.sin a=Real.sqrt (1-C^2):=Real.sin_arccos _
  rw [sa]
  ring

variable {n m : ℕ} [NeZero m] {d : Fin n→Point} {mark : Fin n→Rim} {r : ℝ}
variable {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)} {x : Fin n}
variable {v o : Fin m→Fin n} {hb : (positiveOwners d).card=16}

def radialMass (X Y : Point) (c : ℝ) := footprint (length Y) (length (vsub Y X)) (sqNorm X) c

theorem physical_caps (H : Circle D Q x) (A : Full D Q v o) (W : DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Wide.Paths.Original D hb v o) :
    let X:=unitCenter d r x
    (∀ j,let S:=unitCenter d r (label W j);mass X S 1=radialMass X S 1) ∧
    ∀ i,let B:=unitCenter d r (provider W i);mass X B 3=radialMass X B 3 := by
  let X:=unitCenter d r x
  have distant (Y : Point) : length Y≤length (vsub Y X)+length X := by
    simpa only [Geometry.Rod.TwoLayerBoundaryCount.length_vsub_zero] using length_vsub_triangle Y X (0,0)
  have val : (q:ℝ)=3609/800:=by norm_num [q]
  have ecc : length X≤5-(3609/800:ℝ):=val ▸ H.inside
  constructor
  · intro j
    let S:=unitCenter d r (label W j)
    have mem : label W j∈DiskCovering.N29.Lower.Classification.Eighteen.shell Q (positiveOwners d) D.labels.1 := by
      change v (W.perm j)∈ownerShell Q (positiveOwners d) (diskEdges D.labels.1)
      rw [←A.labels.2.1]
      exact Finset.mem_image_of_mem v (Finset.mem_univ (W.perm j))
    have shell:=H.shellFar (label W j) mem
    rw [val] at shell
    change 3609/800-3≤length S at shell
    have gap : 1<length (vsub S X):=by linarith only [ecc,shell,distant S]
    apply mass_eq_footprint X S 1 (by linarith)
    unfold threshold
    apply (le_div_iff₀ (show 0<2*length (vsub S X) by linarith)).mpr
    nlinarith only [gap,sq_nonneg (length (vsub S X))]
  · intro i
    let B:=unitCenter d r (provider W i)
    have own:=H.ownerFar (provider W i) (D.listed.2.1 ▸ Finset.mem_image_of_mem D.owner (Finset.mem_univ _))
    rw [val] at own
    change 3609/800-1≤length B at own
    have gap : 3<length (vsub B X):=by linarith only [ecc,own,distant B]
    apply mass_eq_footprint X B 3 (by linarith)
    unfold threshold
    apply (le_div_iff₀ (show 0<2*length (vsub B X) by linarith)).mpr
    nlinarith only [gap,sq_nonneg (length (vsub B X)-3)]
end
end DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole
namespace DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Fan
open DiskCovering.N29.Lower.Classification (Autonomous CappedMinimum Orientation PhysicalDiagram Rim positiveOwners tripleArea)
open Geometry.Rod (orient)
open Geometry.Basic (Rotation cross length length_nonneg length_sq length_vsub_triangle sqNorm vsmul vsub)
open Geometry.Radial (length_vsmul_nonneg)
open DiskCovering.N29.Lower.Classification.OriginalArea B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord DiskCovering.N29.Lower.Classification.OwnerAnnulus DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
open B17.K11.Classification.SeventeenEleven B17.Classification.SeventeenEleven B17.Classification.SeventeenEleven.Domain B17.K11.Classification.SeventeenEleven.Domain B17.K10.Classification.SeventeenTen.FanLength B17.B17Unit22 B17.Fan.B17Unit22.FanOuter DiskCovering.N29.Lower.Classification.B17Unit22.FanOuter
open B17.Fan.B17Unit22.FanLedger B17.Fan.B17Unit22.FanProduct Geometry.Basic.VectorAngle
open scoped BigOperators Classical
noncomputable section
variable {n m : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {v o : Fin m→Fin n} {hb : (positiveOwners d).card=16}

/-- Rotate about the actual shell apex once for the entire fan, including
both closed end rays. All intermediate contributions then cancel. -/
theorem fixed (A : Full D Q v o) (B : Autonomous d mark r D.labels Q) (M : CappedMinimum 29 n r d)
    (coarse : 10/49≤r) (cap : r≤(Root.cap:ℝ)) (T : Orientation D.labels) (pos : ∀ f,0<tripleArea d (T.val f))
    (z : Fin n) (used : ∃ i : O,apex A hb i=z) :
    ∃ G : O→ℝ,∀ i,apex A hb i=z → debit A hb T i=G (i+1)-G i ∧
      |G i|≤366511/100000 ∧ |G (i+1)|≤366511/100000 := by
  let Z:=scaled d z
  let u:=pointAt D hb
  let o':=ownerAt D hb
  obtain ⟨i₀,id₀⟩:=used
  have no : z∉positiveOwners d:=id₀ ▸ outside A B i₀
  have zo (j : O) : z≠o' j:=fun eq=>no (eq.symm ▸ ((DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Cut.rim16 D hb).2.1 ▸ Finset.mem_image_of_mem _ (Finset.mem_univ j)))
  have radi (i : O) : (351125/100000:ℝ)≤length (u i) ∧ length (u i)≤441631/100000:=by
    change (351125/100000:ℝ)≤length (scaled d (ownerAt D hb i)) ∧
      length (scaled d (ownerAt D hb i))≤441631/100000
    have h := DiskCovering.N29.Lower.B16.Classification.SixteenSmallEar.radii D hb M coarse cap i
    have low : ((ownerRange.lo : ℚ) : ℝ) = 351125/100000 := by
      norm_num [ownerRange,B18.Classification.Eighteen.Chord.q]
    obtain ⟨lo,hi⟩ := h
    rw [low] at lo
    exact ⟨lo,by simpa [ownerRange,B17.Classification.SeventeenEleven.Domain.far] using hi⟩
  have fmem (i : O) (id : apex A hb i=z) : ({z,o' i,o' (i+1)}:Finset (Fin n))∈D.labels.1:=
    id ▸ ((actual A i).1 ▸ (actual A i).2)
  have leg (i : O) (id : apex A hb i=z) (j : O) (half : j=i ∨ j=i+1) :
      length (vsub (u j) Z)≤2:=by
    apply edge_legs D M.covering cap
    apply adjacent_of_face (fmem i id) (zo j).symm
    · rcases half with rfl|rfl <;> simp
    · simp
  have tri : length (u i₀)≤length (vsub (u i₀) Z)+length Z:=by simpa [vsub] using length_vsub_triangle (u i₀) Z (0,0)
  have sl : 151125/100000≤length Z:=by linarith only [tri,(radi i₀).1,leg i₀ id₀ i₀ (Or.inl rfl)]
  have sh : length Z≤441631/100000:=by
    change length (vsmul (B18.Classification.Eighteen.Chord.q:ℝ) (d z))≤_
    rw [length_vsmul_nonneg _ _ (by norm_num [B18.Classification.Eighteen.Chord.q])]
    have wall:=mul_le_mul_of_nonneg_left (M.radial_wall z) (sq_nonneg (B18.Classification.Eighteen.Chord.q:ℝ))
    rw [←length_sq] at wall
    have k:=pow_le_pow_left₀ (by norm_num : (0:ℝ)≤10/49) coarse 2
    norm_num [B18.Classification.Eighteen.Chord.q] at wall ⊢;nlinarith only [wall,k,length_nonneg (d z)]
  have sp : 0<length Z:=by linarith only [sl]
  have ns : 0<sqNorm Z:=by rw [←length_sq];exact sq_pos_of_pos sp
  let rot:=Geometry.Basic.Rotation.align Z ns
  have axis : rot.apply Z=(length Z,0):=Geometry.Basic.Rotation.align_axis Z ns
  let G:=fun k=>potential (length Z) (rot.apply (u k))
  refine ⟨G,?_⟩
  intro i id
  have f : triangle A hb i={z,o' i,o' (i+1)}:=id ▸ (actual A i).1
  have form:=fmem i id
  let j:=i+1
  have radiRot (k : O) : length (rot.apply (u k))=length (u k):=by simp only [length,Geometry.Basic.Rotation.sqNorm_apply]
  have prox (k : O) (h : k=i ∨ k=j) : sqDist (rot.apply (u k)) (length Z,0)≤4:=by
    rw [←axis,Geometry.Basic.Rotation.sqDist_apply]
    change sqNorm (vsub (u k) Z) ≤ 4
    simpa only [length_sq,show (2:ℝ)^2=4 by norm_num] using (pow_le_pow_left₀ (length_nonneg _) (leg i id k h) 2 :
      length (vsub (u k) Z)^2≤(2:ℝ)^2)
  have costs (k : O) (h : k=i ∨ k=j) : |G k|≤366511/100000:=by
    apply B17.K10.Classification.SeventeenTen.FanLength.endpoint_cap (u:=length (rot.apply (u k))) sl sh
    · rw [radiRot];exact (radi k).1
    · rw [radiRot];exact (radi k).2
    · exact endpoint_domain sp (by rw [radiRot];linarith only [(radi k).1]) (prox k h)
  refine ⟨?_,costs i (Or.inl rfl),costs j (Or.inr rfl)⟩
  have sub (a b : Point) : rot.apply (vsub a b)=vsub (rot.apply a) (rot.apply b):=by ext <;> dsimp [Geometry.Basic.Rotation.apply,vsub] <;> ring
  obtain ⟨advance,sign⟩:=original_signs A B M (hb:=hb) i
  rw [id] at sign
  change 0<orient Z (u i) (u j) at sign
  have right (k : O) (h : k=i ∨ k=j) : 0<(rot.apply (u k)).1:=endpoint_right sp.le
    (by rw [radiRot];linarith only [(radi k).1]) (prox k h)
  have «local»:=endpoint_step (length Z) (rot.apply (u i)) (rot.apply (u j)) (right _ (Or.inl rfl)) (right _ (Or.inr rfl))
    (by rw [Geometry.Basic.SignedAngle.rotation_cross];exact advance) (by rw [←axis,←sub,←sub,Geometry.Basic.SignedAngle.rotation_cross];exact sign)
  have distinct : o' i≠o' j:=(DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Cut.rim16 D hb).1.ne ((by decide : ∀ t : O,t≠t+1) i)
  have ang : Geometry.Basic.VectorAngle.angle (vsub (rot.apply (u i)) (length Z,0)) (vsub (rot.apply (u j)) (length Z,0))=
      DiskCovering.N29.Lower.Classification.OriginalAngles.corner d (triangle A hb i) z:=by
    have eq:=congrArg abs (Geometry.Basic.SignedAngle.rotation_value rot (vsub (u i) Z) (vsub (u j) Z))
    rw [Geometry.Basic.SignedAngle.abs_value,Geometry.Basic.SignedAngle.abs_value,sub,sub,axis] at eq
    rw [eq]
    apply B15.Classification.AnnularPrice.Cluster.angle_original M (actual A i).2 (i := z) (j := o' i) (k := o' j)
    · rw [f]; simp
    · rw [f]; simp
    · rw [f]; simp [j]
    · exact zo i
    · exact zo j
    · exact distinct
  have signed : Geometry.Basic.SignedAngle.value (u i) (u j)=DiskCovering.N29.Lower.B16.Classification.SixteenSmallEar.turn D hb i:=ite_eq_left advance.le
  rw [Geometry.Basic.SignedAngle.rotation_value,ang,signed] at «local»
  have areaId : area T d (triangle A hb i)=orient Z (u i) (u j)/2:=by
    rw [f,area_three T pos form];change |orient Z (u i) (u j)|/2=_;rw [abs_of_pos sign]
  have det (k) : cross Z (u k)=length Z*(rot.apply (u k)).2:=by rw [←Geometry.Basic.SignedAngle.rotation_cross rot Z (u k),axis];simp [cross]
  have geo : cross (u i) (u j)/2-orient Z (u i) (u j)/2=(cross Z (u j)-cross Z (u i))/2:=by dsimp [cross,orient,vsub];ring
  unfold debit
  rw [id,areaId,geo,det,det]
  change _=potential (length Z) (rot.apply (u j))-potential (length Z) (rot.apply (u i))
  norm_num [B17.K10.Classification.SeventeenTen.FanLength.slope,B17.Fan.B17Unit22.FanLedger.price,eta] at «local» ⊢
  linarith only [«local»]
end
end DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Fan
namespace DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Curve
open Exact.Interval DiskCovering.N29.Lower.Classification.TenInnerRadial B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord B15.Classification.Eighteen.Chord
open B17.K11.Classification.SeventeenEleven.Domain.OriginalMark (projection projection_mono)
open scoped BigOperators

def E : ℚ := 5-q
def cosine {K : Type*} [Field K] (c s : K) := (s^2+1-c^2)/(2*s)
def cosBox (c : ℚ) (S : Bounds) : Bounds := ⟨cosine c S.lo,cosine c S.hi⟩
def radicand (B : Bounds) : Bounds := ⟨1-B.hi^2,1-B.lo^2⟩
def rad (B : Bounds) : Bounds := ⟨lowerRoot (radicand B).lo,lowerRoot (radicand B).hi+1/rootScale⟩
def gap (T S : Bounds) : Bounds := ⟨max (-E) (T.lo-S.hi),min E (T.hi-S.lo)⟩
def proj (T S : Bounds) : Bounds := ⟨max (-E) (projection E T.lo S.hi),min E (projection E T.hi S.lo)⟩
def term {K : Type*} [Field K] (k z C b : K) := -2*b+C*(k*b^2-z)
def corners (k z : ℚ) (B W : Bounds) :=
  max (max (term k z B.lo W.lo) (term k z B.hi W.lo))
    (max (term k z B.lo W.hi) (term k z B.hi W.hi))
def peak (B T S : Bounds) := max (corners 1 0 B (gap T S)) (corners 2 (E^2) B (proj T S))
def upper (B T S : Bounds) := proposeAngle B.lo+max ((rad B).lo*peak B T S) ((rad B).hi*peak B T S)
def paid (c cap : ℚ) (T S : Bounds) :=
  let B:=cosBox c S
  decide (1≤c ∧ E≤T.lo ∧ 0<S.lo ∧ 0≤B.lo ∧ CheckSqrt (radicand B) (rad B) ∧ upper B T S≤cap) &&
    Exact.Interval.InverseTrigUpper.acosCheck B.lo (proposeAngle B.lo)

private theorem cos_mono {c s u : ℝ} (one : 1≤c) (pos : 0<s) (ord : s≤u) :
    cosine c s≤cosine c u := by
  have up:=pos.trans_le ord
  have num : 0≤c^2-1:=by nlinarith only [one,sq_nonneg (c-1)]
  have dec:=div_le_div_of_nonneg_left num (show 0<2*s by positivity) (show 2*s≤2*u by linarith)
  have form (a : ℝ) (h : 0<a) : cosine c a=a/2-(c^2-1)/(2*a) := by
    unfold cosine;field_simp [h.ne']; ring
  rw [form s pos,form u up];linarith only [dec,ord]

private theorem corner_cap {k z : ℚ} {B W : Bounds} {C b : ℝ} (k0 : 0≤k)
    (c0 : 0≤C) (hc : Contains B C) (hb : Contains W b) :
    term (k:ℝ) (z:ℝ) C b≤(corners k z B W:ℝ) := by
  let bound:ℝ:=corners k z B W
  have ends (v : ℚ) (edge : v=W.lo ∨ v=W.hi) :
      term (k:ℝ) (z:ℝ) (B.lo:ℝ) (v:ℝ)≤bound ∧ term (k:ℝ) (z:ℝ) (B.hi:ℝ) (v:ℝ)≤bound := by
    rcases edge with rfl|rfl <;> dsimp [bound,corners,term] <;> push_cast <;> constructor <;>
      first | exact (le_max_left _ _).trans (le_max_left _ _)
            | exact (le_max_right _ _).trans (le_max_left _ _)
            | exact (le_max_left _ _).trans (le_max_right _ _)
            | exact (le_max_right _ _).trans (le_max_right _ _)
  have fixed (v : ℚ) (edge : v=W.lo ∨ v=W.hi) : term (k:ℝ) (z:ℝ) C (v:ℝ)≤bound := by
    obtain ⟨l,h⟩:=ends v edge
    unfold term at *
    by_cases sign : 0≤(k:ℝ)*(v:ℝ)^2-(z:ℝ)
    · linarith only [h,mul_le_mul_of_nonneg_right hc.2 sign]
    · linarith only [l,mul_le_mul_of_nonpos_right hc.1 (le_of_not_ge sign)]
  have l:=fixed _ (Or.inl rfl);have h:=fixed _ (Or.inr rfl)
  have kk : 0≤(k:ℝ):=by exact_mod_cast k0
  unfold term at l h ⊢
  have mx:=Geometry.Circle.HarmonicCapEnvelope.quadratic_le_of_endpoints (a:=C*(k:ℝ)) (b:= -2) (c:= -C*(z:ℝ))
    (bound:=bound) (mul_nonneg c0 kk) hb (by linarith only [l]) (by linarith only [h])
  linarith only [mx]

theorem footprint_endpoints {t s c y low high bound : ℝ} (hs : 0<s)
    (hc : 0≤threshold s c) (hy : y∈Set.Icc low high)
    (l : footprint t s low c≤bound) (h : footprint t s high c≤bound) : footprint t s y c≤bound := by
  let C:=threshold s c
  let v:=Real.sqrt (1-C^2)
  let m:=t^2-s^2
  let a:=v*C/(2*s^2)
  let b:=v*(1/s-C*m/s^2-C)
  let e:=Real.arccos C+v*(-m/s+C*m^2/(2*s^2))
  have form (w : ℝ) : footprint t s w c=a*w^2+b*w+e := by
    change Real.arccos C+v*(-2*((m-w)/(2*s))+2*C*(((m-w)/(2*s))^2-w/2))=_
    dsimp only [a,b,e];field_simp [hs.ne'];ring
  have pos : 0≤a:=div_nonneg (mul_nonneg (Real.sqrt_nonneg _) hc) (by positivity)
  rw [form] at l h ⊢
  exact Geometry.Circle.HarmonicCapEnvelope.quadratic_le_of_endpoints pos hy l h

theorem paid_sound {c cap : ℚ} {T S : Bounds} {t s y : ℝ} (ok : paid c cap T S=true)
    (ht : Contains T t) (hs : Contains S s) (lo : (t-s)^2≤y) (hi : y≤(E:ℝ)^2) :
    footprint t s y c≤(cap:ℝ) := by
  obtain ⟨num,angle⟩:=Bool.and_eq_true_iff.mp ok
  obtain ⟨one,te,sp,cn,roots,bill⟩:=of_decide_eq_true num
  let B:=cosBox c S
  let C:=threshold s c
  have e0 : 0≤(E:ℝ):=by norm_num [E,q]
  have t0 : (E:ℝ)≤T.lo:=by exact_mod_cast te
  have s0 : 0<(S.lo:ℝ):=by exact_mod_cast sp
  have ss:=s0.trans_le hs.1
  have cr : 1≤(c:ℝ):=by exact_mod_cast one
  have co : Contains B C := by
    have l:=cos_mono cr s0 hs.1;have h:=cos_mono cr ss hs.2
    simpa [Contains,B,C,cosBox,threshold,cosine] using And.intro l h
  have b0 : 0≤(B.lo:ℝ):=by exact_mod_cast cn
  have c0:=b0.trans co.1
  have absw : |t-s|≤(E:ℝ) := by
    by_contra! bad
    have sq:=mul_self_lt_mul_self e0 bad
    rw [abs_mul_abs_self] at sq
    nlinarith only [lo,hi,sq]
  obtain ⟨wl,wh⟩:=_root_.abs_le.mp absw
  have gp : Contains (gap T S) (t-s) := by
    constructor <;> dsimp [gap] <;> push_cast
    · exact max_le wl (by linarith only [ht.1,hs.2])
    · exact le_min wh (by linarith only [ht.2,hs.1])
  have pl:=projection_mono e0 t0 ht.1 ss hs.2
  have ph:=projection_mono e0 (t0.trans ht.1) ht.2 s0 hs.1
  have low : -(E:ℝ)≤projection (E:ℝ) t s := by
    unfold projection;apply (le_div_iff₀ (by positivity)).mpr
    nlinarith only [mul_nonneg (show 0≤t-s+(E:ℝ) by linarith) (show 0≤t+s-(E:ℝ) by linarith [t0.trans ht.1])]
  have high : projection (E:ℝ) t s≤(E:ℝ) := by
    unfold projection;apply (div_le_iff₀ (by positivity)).mpr
    nlinarith only [mul_nonneg (show 0≤s+(E:ℝ)-t by linarith) (show 0≤s+(E:ℝ)+t by linarith [t0.trans ht.1])]
  have projIn : Contains (proj T S) (projection (E:ℝ) t s) := by
    simpa [Contains,proj,projection] using And.intro (max_le low pl) (le_min high ph)
  have near:=corner_cap (by norm_num : (0:ℚ)≤1) c0 co gp (z:=0)
  have far:=corner_cap (by norm_num : (0:ℚ)≤2) c0 co projIn (z:=E^2)
  have u0 : (corners 1 0 B (gap T S):ℝ)≤(peak B T S:ℝ) := by unfold peak;push_cast;exact le_max_left _ _
  have u1 : (corners 2 (E^2) B (proj T S):ℝ)≤(peak B T S:ℝ) := by unfold peak;push_cast;exact le_max_right _ _
  have radical:=Exact.Interval.sqrt roots (x:=1-C^2) (by
    constructor <;> dsimp [radicand] <;> push_cast <;>
      nlinarith only [pow_le_pow_left₀ b0 co.1 2,pow_le_pow_left₀ c0 co.2 2])
  have ang:=Exact.Interval.InverseTrigUpper.acos_sound angle co.1
  have finish {w : ℝ} (bound : w≤(peak B T S:ℝ)) : Real.arccos C+Real.sqrt (1-C^2)*w≤(cap:ℝ) := by
    have top : (upper B T S:ℝ)≤(cap:ℝ):=by exact_mod_cast bill
    have mult:=mul_le_mul_of_nonneg_left bound (Real.sqrt_nonneg (1-C^2))
    unfold upper at top;push_cast at top
    by_cases positive : 0≤(peak B T S:ℝ)
    · exact (add_le_add ang (mult.trans ((mul_le_mul_of_nonneg_right radical.2 positive).trans (le_max_right _ _)))).trans top
    · exact (add_le_add ang (mult.trans ((mul_le_mul_of_nonpos_right radical.1 (le_of_not_ge positive)).trans (le_max_left _ _)))).trans top
  apply footprint_endpoints ss c0 ⟨lo,hi⟩
  · have id : (t^2-s^2-(t-s)^2)/(2*s)=t-s:=by field_simp [ss.ne'];ring
    unfold footprint;rw [id]
    apply finish
    have bound:=near.trans u0
    dsimp [term] at bound
    norm_num at bound
    change -2*(t-s)+2*C*((t-s)^2-(t-s)^2/2)≤_
    nlinarith only [bound]
  · apply finish
    have bound:=far.trans u1
    dsimp [term,projection] at bound
    push_cast at bound
    nlinarith only [bound]
end DiskCovering.N29.Lower.B16.Sole.Classification.SixteenSole.Curve
