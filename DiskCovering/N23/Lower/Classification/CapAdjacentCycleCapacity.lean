module

public import DiskCovering.N23.Lower.Classification.EarCapAdjacentCycle
public import DiskCovering.N23.Lower.Classification.OriginEarChordDistance

@[expose] public section

/-! Exact original charge and phase data for the adjacent-patch cycle.
The two patch faces retain separate original phases and their common
physical spoke has one paired radius. The main demand interface accepts
a joint bound for each whole patch; it does not force a split into two
independent half-J capacities. -/
namespace DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar.CapAdjacentCycle
open Root (U)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarBudget Energy.SupportCapacity
open scoped BigOperators Classical
noncomputable section
variable {D : StrictVoronoiCover} {S : OriginStar D} {fC : PatchFace D S}
variable (C : CapAdjacentCycle D S fC)

def arcs (hz : ShellNeighbors D S) : Fin 7→ℝ :=
  ![portArc D S hz (C.face 2,0),portArc D S hz (C.face 3,0),
    portArc D S hz (C.face 4,0),
    portArc D S hz (C.face 0,C.outgoing 0),
    portArc D S hz (C.face 1,C.incoming 1),
    portArc D S hz (C.face 0,C.incoming 0),
    portArc D S hz (C.face 1,C.outgoing 1)]

def phases : Fin 5→ℝ := fun i=>edgePhase D S (C.face i)

def portOwner (hz : ShellNeighbors D S) (i : Fin 5) (j : Fin 2) : Fin D.B :=
  D.supportOwner (portEdge D S hz (C.face i) j)

@[simp] theorem arcs_zero (hz : ShellNeighbors D S) :
    C.arcs hz 0=portArc D S hz (C.face 2,0) := rfl
@[simp] theorem arcs_one (hz : ShellNeighbors D S) :
    C.arcs hz 1=portArc D S hz (C.face 3,0) := rfl
@[simp] theorem arcs_two (hz : ShellNeighbors D S) :
    C.arcs hz 2=portArc D S hz (C.face 4,0) := rfl
@[simp] theorem arcs_three (hz : ShellNeighbors D S) :
    C.arcs hz 3=portArc D S hz (C.face 0,C.outgoing 0) := rfl
@[simp] theorem arcs_four (hz : ShellNeighbors D S) :
    C.arcs hz 4=portArc D S hz (C.face 1,C.incoming 1) := rfl
@[simp] theorem arcs_five (hz : ShellNeighbors D S) :
    C.arcs hz 5=portArc D S hz (C.face 0,C.incoming 0) := rfl
@[simp] theorem arcs_six (hz : ShellNeighbors D S) :
    C.arcs hz 6=portArc D S hz (C.face 1,C.outgoing 1) := rfl

theorem arcs_mem (hz : ShellNeighbors D S) (i : Fin 7) :
    C.arcs hz i∈physicalDomain U := by
  fin_cases i <;> exact portArc_mem D S hz _

theorem phases_mem (i : Fin 5) : C.phases i∈Set.Icc (0 : ℝ) (1/2) :=
  edgePhase_mem D S _

theorem phases_sum : (∑ i : Fin 5,C.phases i)≤2 := by
  change (∑ i : Fin 5,edgePhase D S (C.face i))≤2
  rw [Equiv.sum_comp C.face (edgePhase D S)]
  exact edgePhase_budget D S

theorem paired_left_pp (hz : ShellNeighbors D S) :
    pairedArc D S hz (C.face 0,C.outgoing 0)=max (C.arcs hz 3) (C.arcs hz 4) := by
  rw [pairedArc,C.mate_outgoing,show finRotate 5 0=(1 : Fin 5) from by decide]
  rfl

theorem paired_right_pp (hz : ShellNeighbors D S) :
    pairedArc D S hz (C.face 1,C.incoming 1)=max (C.arcs hz 3) (C.arcs hz 4) := by
  rw [pairedArc,C.mate_incoming,show (finRotate 5).symm 1=(0 : Fin 5) from by decide]
  change max (C.arcs hz 4) (C.arcs hz 3)=max (C.arcs hz 3) (C.arcs hz 4)
  exact max_comm _ _

theorem paired_left_np (hz : ShellNeighbors D S) :
    pairedArc D S hz (C.face 0,C.incoming 0)=max (C.arcs hz 2) (C.arcs hz 5) := by
  rw [pairedArc,C.mate_incoming,show (finRotate 5).symm 0=(4 : Fin 5) from by decide,
    normal_portArc_shared D S hz (C.face 4) C.normal_four (C.outgoing 4)]
  change max (C.arcs hz 5) (C.arcs hz 2)=max (C.arcs hz 2) (C.arcs hz 5)
  exact max_comm _ _

theorem paired_right_np (hz : ShellNeighbors D S) :
    pairedArc D S hz (C.face 1,C.outgoing 1)=max (C.arcs hz 0) (C.arcs hz 6) := by
  rw [pairedArc,C.mate_outgoing,show finRotate 5 1=(2 : Fin 5) from by decide,
    normal_portArc_shared D S hz (C.face 2) C.normal_two (C.incoming 2)]
  change max (C.arcs hz 6) (C.arcs hz 0)=max (C.arcs hz 0) (C.arcs hz 6)
  exact max_comm _ _

private theorem sum_five (v : Fin 5→ℝ) :
    (∑ i,v i)=v 0+v 1+v 2+v 3+v 4 := by
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,Fin.isValue]
  change v 0+(v 1+(v 2+(v 3+(v 4+(0))))) = v 0+v 1+v 2+v 3+v 4
  ring

private theorem sum_seven (v : Fin 7→ℝ) :
    (∑ i,v i)=v 0+v 1+v 2+v 3+v 4+v 5+v 6 := by
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,Fin.isValue]
  change v 0+(v 1+(v 2+(v 3+(v 4+(v 5+(v 6+(0))))))) = v 0+v 1+v 2+v 3+v 4+v 5+v 6
  ring

/-- A bijective reordering of all seven original charge arcs. -/
theorem charge_arc_sum (hz : ShellNeighbors D S) :
    (∑ c : Charge D S,(Energy.Analytic.RadialStrictVoronoiCover.arc D) (chargeOwner D S hz c))=∑ i : Fin 7,C.arcs hz i := by
  have hc:=port_cost_sum D S hz (fun a=>a)
  have hs:=Equiv.sum_comp C.face (fun f : Face D S=>
    if normal D S f then portArc D S hz (f,0) else
      ∑ j : Fin 2,portArc D S hz (f,j))
  rw [←hc,←hs,sum_five]
  simp only [ite_eq_right C.patch_zero,ite_eq_right C.patch_one,ite_eq_left C.normal_two,
    ite_eq_left C.normal_three,ite_eq_left C.normal_four,Fin.sum_univ_two]
  rw [C.port_sum 0 (fun j=>portArc D S hz (C.face 0,j)),
    C.port_sum 1 (fun j=>portArc D S hz (C.face 1,j)),sum_seven]
  simp only [C.arcs_zero,C.arcs_one,C.arcs_two,C.arcs_three,C.arcs_four,
    C.arcs_five,C.arcs_six]
  ring

/-- This interface keeps each original patch as one geometric object.
A stronger common-chord, shared-root or ear-witness inequality may be
substituted for b0 or b1 without redoing any face or charge bookkeeping. -/
theorem capacity_demand_of_patch_bounds (hz : ShellNeighbors D S) {b0 b1 : ℝ}
    (h0 : edgeView D S (C.face 0)≤b0)
    (h1 : edgeView D S (C.face 1)≤b1) :
    1≤E U (C.arcs hz 0) (C.phases 2)+E U (C.arcs hz 1) (C.phases 3)+
      E U (C.arcs hz 2) (C.phases 4)+b0+b1 := by
  have h2 : edgeView D S (C.face 2)≤E U (C.arcs hz 0) (C.phases 2) := by
    rw [C.arcs_zero,normal_portArc D S hz (C.face 2) C.normal_two 0]
    exact normal_capacity D S ⟨C.face 2,C.normal_two⟩
  have h3 : edgeView D S (C.face 3)≤E U (C.arcs hz 1) (C.phases 3) := by
    rw [C.arcs_one,normal_portArc D S hz (C.face 3) C.normal_three 0]
    exact normal_capacity D S ⟨C.face 3,C.normal_three⟩
  have h4 : edgeView D S (C.face 4)≤E U (C.arcs hz 2) (C.phases 4) := by
    rw [C.arcs_two,normal_portArc D S hz (C.face 4) C.normal_four 0]
    exact normal_capacity D S ⟨C.face 4,C.normal_four⟩
  have hd:=edgeView_demand D S hz
  have hs:=Equiv.sum_comp C.face (edgeView D S)
  rw [←hs,sum_five] at hd
  linarith only [hd,h0,h1,h2,h3,h4]

/-- A single phase price is charged once per original face. Stronger
joint patch bounds may be supplied without changing the three normal
terms or replacing the original five-face phase sum. -/
theorem priced_demand_of_patch_bounds (hz : ShellNeighbors D S) {η b0 b1 : ℝ}
    (hη : η∈Set.Icc (0 : ℝ) (3/10))
    (h0 : edgeView D S (C.face 0)≤b0+η*C.phases 0)
    (h1 : edgeView D S (C.face 1)≤b1+η*C.phases 1) :
    1≤pricedEnvelope .E U η (C.arcs hz 0)+pricedEnvelope .E U η (C.arcs hz 1)+
      pricedEnvelope .E U η (C.arcs hz 2)+b0+b1+η*(∑ i : Fin 5,C.phases i) := by
  have hd:=C.capacity_demand_of_patch_bounds hz h0 h1
  have hE0:=DiskCovering.N23.Lower.Geometry.EarCurvature.pricedEnvelope_maximum .E
    (C.arcs_mem hz 0) hη (C.phases_mem 2)
  have hE1:=DiskCovering.N23.Lower.Geometry.EarCurvature.pricedEnvelope_maximum .E
    (C.arcs_mem hz 1) hη (C.phases_mem 3)
  have hE2:=DiskCovering.N23.Lower.Geometry.EarCurvature.pricedEnvelope_maximum .E
    (C.arcs_mem hz 2) hη (C.phases_mem 4)
  rw [sum_five]
  change E U (C.arcs hz 0) (C.phases 2)-η*C.phases 2≤_ at hE0
  change E U (C.arcs hz 1) (C.phases 3)-η*C.phases 3≤_ at hE1
  change E U (C.arcs hz 2) (C.phases 4)-η*C.phases 4≤_ at hE2
  linarith only [hd,hE0,hE1,hE2]

/-- The original two patch inequalities still share one phase within
each face. The two different patch phases are never identified. -/
theorem paired_patch_demands (hz : ShellNeighbors D S) :
    edgeView D S (C.face 0)≤
      (J U (max (C.arcs hz 3) (C.arcs hz 4)) (C.phases 0)+
        J U (max (C.arcs hz 2) (C.arcs hz 5)) (C.phases 0))/2 ∧
    edgeView D S (C.face 1)≤
      (J U (max (C.arcs hz 3) (C.arcs hz 4)) (C.phases 1)+
        J U (max (C.arcs hz 0) (C.arcs hz 6)) (C.phases 1))/2 := by
  have h0:=paired_patch_capacity D S hz (C.face 0)
  have h1:=paired_patch_capacity D S hz (C.face 1)
  have hs0:=C.port_sum 0 (fun j=>J U (pairedArc D S hz (C.face 0,j)) (C.phases 0))
  have hs1:=C.port_sum 1 (fun j=>J U (pairedArc D S hz (C.face 1,j)) (C.phases 1))
  change edgeView D S (C.face 0)≤
    (J U (pairedArc D S hz (C.face 0,0)) (C.phases 0)+
      J U (pairedArc D S hz (C.face 0,1)) (C.phases 0))/2 at h0
  change edgeView D S (C.face 1)≤
    (J U (pairedArc D S hz (C.face 1,0)) (C.phases 1)+
      J U (pairedArc D S hz (C.face 1,1)) (C.phases 1))/2 at h1
  rw [hs0,C.paired_left_np,C.paired_left_pp] at h0
  rw [hs1,C.paired_right_pp,C.paired_right_np] at h1
  constructor
  · linarith only [h0]
  · exact h1

/-- Whole-patch unequal-radii chord bounds on the two original faces.
The common PP endpoint appears in both bounds through one actual max,
while the two independent original face phases remain distinct. -/
theorem full_patch_demands (hz : ShellNeighbors D S) :
    edgeView D S (C.face 0)≤DiskCovering.N23.Lower.Geometry.EarChordDistance.fullChord
      (max (C.arcs hz 3) (C.arcs hz 4)) (max (C.arcs hz 2) (C.arcs hz 5)) (C.phases 0) ∧
    edgeView D S (C.face 1)≤DiskCovering.N23.Lower.Geometry.EarChordDistance.fullChord
      (max (C.arcs hz 3) (C.arcs hz 4)) (max (C.arcs hz 0) (C.arcs hz 6)) (C.phases 1) := by
  have h0:=full_patch_capacity_reorder D S hz (C.face 0)
    (C.outgoing 0) (C.incoming 0) (C.ports_ne 0).symm
  have h1:=full_patch_capacity_reorder D S hz (C.face 1)
    (C.incoming 1) (C.outgoing 1) (C.ports_ne 1)
  rw [C.paired_left_pp,C.paired_left_np] at h0
  rw [C.paired_right_pp,C.paired_right_np] at h1
  exact ⟨h0,h1⟩

end
end DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar.CapAdjacentCycle

