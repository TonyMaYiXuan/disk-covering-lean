module

public import DiskCovering.N24.Lower.B16.StressRodWindows
public import DiskCovering.Geometry.Rod.CyclicBoundaryFrame
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

namespace DiskCovering.N24.Lower.B16.CyclicClock
open DiskCovering.N24.Lower.Minimality (comparisonRadius)
open DiskCovering.Geometry.UnitDiskVoronoi (VoronoiCell)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.BoundaryPhase DiskCovering.Geometry.Radial.BoundaryPhase DiskCovering.N24.Lower.B16.OriginalRodLabels DiskCovering.N24.Lower.B16.PathExclusion
open DiskCovering.N24.Lower.Exact.Kernels.RodWindows DiskCovering.N24.Lower.Exact.Kernels.SignedBudget DiskCovering.Exact.Root.IntegerDifferenceClosure
open scoped BigOperators
noncomputable section

/-- A cut labels the original beginning of an owner arc. A forward-labelled
switch lies one cut beyond its owner; a reversed switch is at its owner's cut. -/
def indices (s : Port) (reversed : Bool) : CyclicMap 16 :=
  ⟨if reversed then s else finRotate 16 s,reversed⟩

def owner (s : Port) (rev : Bool) (i : Port) : Port :=
  ⟨(if rev then s.val+16-i.val else s.val+i.val)%16,by omega⟩

def cut (s : Port) (rev : Bool) (i : Port) : Port :=
  ⟨(indices s rev).index i.val,(indices s rev).index_lt _⟩

private theorem forward (s i : Port) :
    cut s false i=finRotate 16 (owner s false i) ∧
      owner s false (finRotate 16 i)=finRotate 16 (owner s false i) := by
  constructor <;> apply Fin.ext <;>
    simp only [cut,indices,DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap.index,owner,Bool.false_eq_true,ite_false,Fin.val_mk,
      DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val] <;> omega

private theorem backward (s i : Port) :
    cut s true i=owner s true i ∧ finRotate 16 (owner s true (finRotate 16 i))=owner s true i := by
  constructor <;> apply Fin.ext <;>
    simp only [cut,indices,DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap.index,owner,ite_true,Fin.val_mk,DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val]
  have hs := s.isLt
  have hi := i.isLt
  omega

variable {N : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover N R) (hb : D.B=16)

def raw (k : ℕ) := D.boundary.turns ⟨min k 16,by change min k 16 < D.B + 1; omega⟩

theorem raw_period : raw D hb 16=raw D hb 0+1 := by
  have a : (⟨min 16 16,by omega⟩:Fin (D.B+1))=Fin.last D.B := Fin.ext (by simp;omega)
  have b : (⟨min 0 16,by omega⟩:Fin (D.B+1))=0 := Fin.ext rfl
  simp only [raw,a,b,D.boundary.period]
  rfl

theorem raw_step (i : Port) : raw D hb (i.val+1)-raw D hb i.val=(Energy.Analytic.RadialStrictVoronoiCover.arc D) (port D hb i) := by
  have a : (⟨min (i.val+1) 16,by omega⟩:Fin (D.B+1))=(port D hb i).succ :=
    Fin.ext (Nat.min_eq_left (by omega))
  have b : (⟨min i.val 16,by omega⟩:Fin (D.B+1))=(port D hb i).castSucc :=
    Fin.ext (Nat.min_eq_left i.isLt.le)
  simp only [raw,a,b,Energy.Analytic.RadialStrictVoronoiCover.arc]

def turn (s : Port) (rev : Bool) := (indices s rev).turn (raw D hb)
def pose (s : Port) (rev : Bool) := (indices s rev).frame (raw D hb)
def physicalPin (s : Port) (rev : Bool) (i : Port) :=
  boundaryPoint (raw D hb (cut s rev i).val)

theorem pin_point (s : Port) (rev : Bool) (i : Port) :
    pose D hb s rev (physicalPin D hb s rev i)=boundaryPoint (turn D hb s rev i.val) :=
  (indices s rev).frame_point (raw D hb) i.val

theorem pin_cells (s : Port) (rev : Bool) (i : Port) :
    VoronoiCell D.center (D.boundary.owner (port D hb (owner s rev i))) (physicalPin D hb s rev i) ∧
    VoronoiCell D.center (D.boundary.owner (port D hb (owner s rev (finRotate 16 i))))
      (physicalPin D hb s rev i) := by
  have cutpoint (j : Port) : raw D hb j.val=D.boundary.turns (port D hb j).castSucc := by
    unfold raw
    exact congrArg D.boundary.turns (Fin.ext (Nat.min_eq_left j.isLt.le))
  cases rev
  · obtain ⟨cutIndex,next⟩ := forward s i
    have p : physicalPin D hb s false i=D.boundary.switch (port D hb (owner s false i)) := by
      rw [physicalPin,cutpoint,cutIndex,D.boundary.switch_eq_next_start,DiskCovering.N24.Lower.B16.OriginalSwitchEnergy.next_port]
    rw [p,next,←DiskCovering.N24.Lower.B16.OriginalSwitchEnergy.next_port]
    exact D.boundary.switch_cells _
  · obtain ⟨cutIndex,next⟩ := backward s i
    have p : physicalPin D hb s true i=D.boundary.switch (port D hb (owner s true (finRotate 16 i))) := by
      rw [physicalPin,cutpoint,cutIndex,D.boundary.switch_eq_next_start,DiskCovering.N24.Lower.B16.OriginalSwitchEnergy.next_port,next]
    obtain ⟨a,b⟩:=D.boundary.switch_cells (port D hb (owner s true (finRotate 16 i)))
    rw [DiskCovering.N24.Lower.B16.OriginalSwitchEnergy.next_port,next] at b
    rw [p]
    exact ⟨b,a⟩

structure Clock where
  t : ℕ → ℝ
  period : t 16=t 0+1
  gaps : ∀ i : Port, t (i.val+1)-t i.val∈Set.Icc (0:ℝ) (9861/125000)

def physical (hu : D.rho≤comparisonRadius) (s : Port) (rev : Bool) : Clock where
  t := turn D hb s rev
  period := (indices s rev).turn_period _
  gaps i := by
    change (indices s rev).turn (raw D hb) (i.val+1) -
      (indices s rev).turn (raw D hb) i.val ∈ _
    rw [(indices s rev).turn_step _ (raw_period D hb)]
    let j : Port := ⟨(indices s rev).gapIndex i,(indices s rev).gapIndex_lt i⟩
    change raw D hb (j.val+1)-raw D hb j.val ∈ _
    rw [raw_step]
    exact ⟨((Energy.Analytic.RadialStrictVoronoiCover.arc_pos D) _).le,original_gap_cap D hu _⟩

namespace Clock
variable (C : Clock)
def θ (i : Port) := C.t i.val
theorem mono {i j : ℕ} (h : i≤j) (hj : j≤16) : C.t i≤C.t j := by
  induction j with
  | zero =>
    have e : i = 0 := by omega
    simp [e]
  | succ j ih =>
    by_cases e : i=j+1
    · simp [e]
    · exact (ih (by omega) (by omega)).trans (sub_nonneg.mp (C.gaps ⟨j,by omega⟩).1)

theorem order (i j : Port) (h : i<j) : C.θ j-C.θ i∈Set.Icc (0:ℝ) 1 := by
  have l:=C.mono (show 0 ≤ i.val from Nat.zero_le _) i.isLt.le
  have u:=C.mono j.isLt.le (le_refl 16)
  exact ⟨sub_nonneg.mpr (C.mono (Fin.le_def.mp h.le) j.isLt.le),by dsimp [θ];linarith [C.period]⟩

theorem step (i j : Port) (h : (i.val+1)%16=j.val) :
    C.θ j-C.θ i+(if j.val=0 then 1 else 0)=C.t (i.val+1)-C.t i.val := by
  by_cases seam : j.val=0
  · have e : i.val+1=16 := by have := i.isLt;omega
    simp [θ,seam,e,C.period];ring
  · have e : i.val+1=j.val := by have := i.isLt;omega
    simp [θ,seam,e]

theorem base_bounds : Bounds (fun i => (unit:ℝ)*C.θ i) base := by
  intro i j
  rw [DiskCovering.N24.Lower.Exact.Kernels.RodWindows.read, base, matrixOfFn_get]
  by_cases same : i=j
  · simp [same]
  simp only [same,ite_false]
  by_cases forward : (i.val+1)%16=j.val
  · have eq := C.step i j forward
    have b := (C.gaps i).2
    simp only [forward,ite_true]
    by_cases w : j.val=0 <;> simp [w,unit] at eq ⊢ <;> linarith
  simp only [forward,ite_false]
  by_cases reverse : (j.val+1)%16=i.val
  · have eq := C.step j i reverse
    have b := (C.gaps j).1
    simp only [reverse,ite_true]
    by_cases w : i.val=0 <;> simp [w,unit] at eq ⊢ <;> linarith
  simp only [reverse,ite_false]
  rcases lt_or_gt_of_ne same with a|b
  · have h := (C.order i j a).2;norm_num [top,unit];linarith
  · have h := (C.order j i b).1;norm_num [top,unit];linarith

theorem edge_floor (z : V → Point) (h : ∀ i,z (pin i)=boundaryPoint (C.θ i)) :
    (energyFloor:ℝ)≤(DiskCovering.N24.Lower.B16.StressPacket.edges.map (edgeEnergy z)).sum := by
  let g (i : Port) := 2*Real.pi*(C.t (i.val+1)-C.t i.val)
  have total : ∑ i : Port,g i=2*Real.pi := by
    rw [show (∑ i : Port,g i)=2*Real.pi*(∑ i,DiskCovering.Geometry.Radial.BoundaryPhase.gap 16 C.t i) by rw [Finset.mul_sum];rfl,
      DiskCovering.Geometry.Radial.BoundaryPhase.sum_gap_of_period C.period,mul_one]
  have hj (i : Port) : g i∈Set.Icc (0:ℝ) (1/2) := by
    obtain ⟨lo,hi⟩ := C.gaps i
    have u := mul_le_mul_of_nonneg_left hi Real.pi_pos.le
    dsimp [g]
    constructor
    · exact mul_nonneg (by positivity) lo
    · nlinarith only [u,Real.pi_lt_d2]
  have hm : Real.pi/8∈Set.Icc (0:ℝ) (1/2) := by constructor <;> linarith [Real.pi_pos,Real.pi_lt_four]
  have H:=Finset.sum_le_sum (s:=Finset.univ) (fun (i : Port) _ => energy_tangent hm (hj i))
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,← Finset.mul_sum,Finset.sum_sub_distrib,total] at H
  have low : (energyFloor:ℝ)≤∑ i,arcEnergy (g i) := by norm_num at H;nlinarith [energy_at_mean]
  have es : DiskCovering.N24.Lower.B16.StressPacket.edges=List.ofFn (fun i : Port => (pin i,pin (finRotate 16 i))) := by decide +kernel
  rw [es,List.map_ofFn,List.sum_ofFn]
  apply low.trans_eq
  refine Finset.sum_congr rfl ?_
  intro i _
  let j:=finRotate 16 i
  have e : boundaryPoint (C.t (i.val+1))=boundaryPoint (C.θ j) := by
    by_cases hi : i.val+1<16
    · have hv : j.val=i.val+1 := by
        change (finRotate 16 i).val = _
        rw [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val, Nat.mod_eq_of_lt hi]
      simp [θ,hv]
    · have hv : i.val+1=16 := by have := i.isLt;omega
      have hj : j.val=0 := by
        change (finRotate 16 i).val = _
        rw [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val, hv]
      simp [θ,hj,hv,C.period,boundaryPoint_period_one]
  change arcEnergy (2*Real.pi*(C.t (i.val+1)-C.t i.val))=edgeEnergy z (pin i,pin j)
  rw [edgeEnergy,h,h,←e,consecutive_energy]
  rfl

end Clock
end
end DiskCovering.N24.Lower.B16.CyclicClock
