module

public import DiskCovering.N23.Lower.Classification.EarSixChargeAlternatingCycle
public import DiskCovering.N23.Lower.Classification.SixChargeAdjacentCapacity

@[expose] public section

/-! Six original charges and four original phases for P0,N1,P2,N3.
The selected cap port of P0 is the incoming port fixed by the cycle.
All four paired max parameters follow the alternating mate relation;
there is no PP endpoint or invented common endpoint between the patches.
-/
namespace DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar.SixChargeAlternatingCycle
open Root (U)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarBudget Energy.SupportCapacity
open scoped BigOperators Classical
noncomputable section
variable {D : StrictVoronoiCover} {S : OriginStar D}
variable {fC : PatchFace D S} {jC : Fin 2}
variable (C : SixChargeAlternatingCycle D S fC jC)

/-- Order is c,d,x,y,u,v: N3, N1, P0 incoming, P0 outgoing,
P2 incoming (near N1), P2 outgoing (near N3). -/
def arcs (hz : ShellNeighbors D S) : Fin 6→ℝ :=
  ![portArc D S hz (C.face 3,0),portArc D S hz (C.face 1,0),
    portArc D S hz (C.face 0,C.incoming 0),
    portArc D S hz (C.face 0,C.outgoing 0),
    portArc D S hz (C.face 2,C.incoming 2),
    portArc D S hz (C.face 2,C.outgoing 2)]

def phases : Fin 4→ℝ := fun i=>edgePhase D S (C.face i)

def portOwner (hz : ShellNeighbors D S) (i : Fin 4) (j : Fin 2) : Fin D.B :=
  D.supportOwner (portEdge D S hz (C.face i) j)

@[simp] theorem arcs_zero (hz : ShellNeighbors D S) :
    C.arcs hz 0=portArc D S hz (C.face 3,0) := rfl
@[simp] theorem arcs_one (hz : ShellNeighbors D S) :
    C.arcs hz 1=portArc D S hz (C.face 1,0) := rfl
@[simp] theorem arcs_two (hz : ShellNeighbors D S) :
    C.arcs hz 2=portArc D S hz (C.face 0,C.incoming 0) := rfl
@[simp] theorem arcs_three (hz : ShellNeighbors D S) :
    C.arcs hz 3=portArc D S hz (C.face 0,C.outgoing 0) := rfl
@[simp] theorem arcs_four (hz : ShellNeighbors D S) :
    C.arcs hz 4=portArc D S hz (C.face 2,C.incoming 2) := rfl
@[simp] theorem arcs_five (hz : ShellNeighbors D S) :
    C.arcs hz 5=portArc D S hz (C.face 2,C.outgoing 2) := rfl

theorem arcs_mem (hz : ShellNeighbors D S) (i : Fin 6) :
    C.arcs hz i∈physicalDomain U := by
  fin_cases i <;> exact portArc_mem D S hz _

theorem phases_mem (i : Fin 4) : C.phases i∈Set.Icc (0 : ℝ) (1/2) :=
  edgePhase_mem D S _

theorem phases_sum : (∑ i : Fin 4,C.phases i)≤2 := by
  change (∑ i : Fin 4,edgePhase D S (C.face i))≤2
  rw [Equiv.sum_comp C.face (edgePhase D S)]
  exact edgePhase_budget D S

theorem portOwner_selected (hz : ShellNeighbors D S) (i : Fin 4) (j : Fin 2) :
    C.portOwner hz i j∈selectedUsedOwners D S hz :=
  portOwner_mem_selected D S hz (C.face i,j)

/-- The orientation records this same selected physical port. -/
theorem cap_endpoint :
    other (C.face 0) (C.incoming 0)=other fC.val jC := by
  rw [C.cap_face,C.cap_incoming]

theorem cap_owner (hz : ShellNeighbors D S) :
    C.portOwner hz 0 (C.incoming 0)=chargeOwner D S hz (.inr (fC,jC)) := by
  rw [portOwner,C.cap_face,C.cap_incoming]
  rfl

theorem cap_mate_owner (hz : ShellNeighbors D S) :
    D.supportOwner (portEdge D S hz (mate D S (fC.val,jC)).1
      (mate D S (fC.val,jC)).2)=C.portOwner hz 3 0 := by
  have hm : mate D S (fC.val,jC)=(C.face 3,C.outgoing 3) := by
    simpa only [show (finRotate 4).symm 0=(3 : Fin 4) from by decide,
      C.cap_face,C.cap_incoming] using C.mate_incoming 0
  rw [hm]
  change D.supportOwner (portEdge D S hz (C.face 3) (C.outgoing 3))=
    D.supportOwner (portEdge D S hz (C.face 3) 0)
  rw [normal_portEdge D S hz (C.face 3) C.normal_three (C.outgoing 3),
    normal_portEdge D S hz (C.face 3) C.normal_three 0]

theorem paired_cap_in (hz : ShellNeighbors D S) :
    pairedArc D S hz (C.face 0,C.incoming 0)=max (C.arcs hz 0) (C.arcs hz 2) := by
  rw [pairedArc,C.mate_incoming,show (finRotate 4).symm 0=(3 : Fin 4) from by decide,
    normal_portArc_shared D S hz (C.face 3) C.normal_three (C.outgoing 3)]
  change max (C.arcs hz 2) (C.arcs hz 0)=max (C.arcs hz 0) (C.arcs hz 2)
  exact max_comm _ _

theorem paired_cap_out (hz : ShellNeighbors D S) :
    pairedArc D S hz (C.face 0,C.outgoing 0)=max (C.arcs hz 1) (C.arcs hz 3) := by
  rw [pairedArc,C.mate_outgoing,show finRotate 4 0=(1 : Fin 4) from by decide,
    normal_portArc_shared D S hz (C.face 1) C.normal_one (C.incoming 1)]
  change max (C.arcs hz 3) (C.arcs hz 1)=max (C.arcs hz 1) (C.arcs hz 3)
  exact max_comm _ _

theorem paired_other_in (hz : ShellNeighbors D S) :
    pairedArc D S hz (C.face 2,C.incoming 2)=max (C.arcs hz 1) (C.arcs hz 4) := by
  rw [pairedArc,C.mate_incoming,show (finRotate 4).symm 2=(1 : Fin 4) from by decide,
    normal_portArc_shared D S hz (C.face 1) C.normal_one (C.outgoing 1)]
  change max (C.arcs hz 4) (C.arcs hz 1)=max (C.arcs hz 1) (C.arcs hz 4)
  exact max_comm _ _

theorem paired_other_out (hz : ShellNeighbors D S) :
    pairedArc D S hz (C.face 2,C.outgoing 2)=max (C.arcs hz 0) (C.arcs hz 5) := by
  rw [pairedArc,C.mate_outgoing,show finRotate 4 2=(3 : Fin 4) from by decide,
    normal_portArc_shared D S hz (C.face 3) C.normal_three (C.incoming 3)]
  change max (C.arcs hz 5) (C.arcs hz 0)=max (C.arcs hz 0) (C.arcs hz 5)
  exact max_comm _ _

private theorem sum_four (v : Fin 4→ℝ) :
    (∑ i,v i)=v 0+v 1+v 2+v 3 := by
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,Fin.isValue]
  change v 0+(v 1+(v 2+(v 3+0)))=_
  ring

private theorem sum_six (v : Fin 6→ℝ) :
    (∑ i,v i)=v 0+v 1+v 2+v 3+v 4+v 5 := by
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,Fin.isValue]
  change v 0+(v 1+(v 2+(v 3+(v 4+(v 5+0)))))=_
  ring

/-- The sum is over all six original charges, once each. -/
theorem charge_arc_sum (hz : ShellNeighbors D S) :
    (∑ c : Charge D S,(Energy.Analytic.RadialStrictVoronoiCover.arc D) (chargeOwner D S hz c))=∑ i : Fin 6,C.arcs hz i := by
  have hc:=port_cost_sum D S hz (fun a=>a)
  have hs:=Equiv.sum_comp C.face (fun f : Face D S=>
    if normal D S f then portArc D S hz (f,0) else
      ∑ j : Fin 2,portArc D S hz (f,j))
  rw [←hc,←hs,sum_four]
  simp only [ite_eq_right C.patch_zero,ite_eq_right C.patch_two,ite_eq_left C.normal_one,
    ite_eq_left C.normal_three,Fin.sum_univ_two]
  rw [C.port_sum 0 (fun j=>portArc D S hz (C.face 0,j)),
    C.port_sum 2 (fun j=>portArc D S hz (C.face 2,j)),sum_six]
  simp only [C.arcs_zero,C.arcs_one,C.arcs_two,C.arcs_three,C.arcs_four,C.arcs_five]
  ring

theorem capacity_demand_of_patch_bounds (hz : ShellNeighbors D S) {b0 b2 : ℝ}
    (h0 : edgeView D S (C.face 0)≤b0)
    (h2 : edgeView D S (C.face 2)≤b2) :
    1≤E U (C.arcs hz 0) (C.phases 3)+E U (C.arcs hz 1) (C.phases 1)+b0+b2 := by
  have h1 : edgeView D S (C.face 1)≤E U (C.arcs hz 1) (C.phases 1) := by
    rw [C.arcs_one,normal_portArc D S hz (C.face 1) C.normal_one 0]
    exact normal_capacity D S ⟨C.face 1,C.normal_one⟩
  have h3 : edgeView D S (C.face 3)≤E U (C.arcs hz 0) (C.phases 3) := by
    rw [C.arcs_zero,normal_portArc D S hz (C.face 3) C.normal_three 0]
    exact normal_capacity D S ⟨C.face 3,C.normal_three⟩
  have hd:=edgeView_demand D S hz
  have hs:=Equiv.sum_comp C.face (edgeView D S)
  rw [←hs,sum_four] at hd
  linarith only [hd,h0,h1,h2,h3]

/-- Exactly four original phase terms enter the same original demand. -/
theorem priced_demand_of_patch_bounds (hz : ShellNeighbors D S) {η b0 b2 : ℝ}
    (hη : η∈Set.Icc (0 : ℝ) (3/10))
    (h0 : edgeView D S (C.face 0)≤b0+η*C.phases 0)
    (h2 : edgeView D S (C.face 2)≤b2+η*C.phases 2) :
    1≤pricedEnvelope .E U η (C.arcs hz 0)+pricedEnvelope .E U η (C.arcs hz 1)+
      b0+b2+η*(∑ i : Fin 4,C.phases i) := by
  have hd:=C.capacity_demand_of_patch_bounds hz h0 h2
  have hE0:=DiskCovering.N23.Lower.Geometry.EarCurvature.pricedEnvelope_maximum .E
    (C.arcs_mem hz 0) hη (C.phases_mem 3)
  have hE1:=DiskCovering.N23.Lower.Geometry.EarCurvature.pricedEnvelope_maximum .E
    (C.arcs_mem hz 1) hη (C.phases_mem 1)
  rw [sum_four]
  nlinarith only [hd,hE0,hE1]

end
end DiskCovering.N23.Lower.Classification.StrictVoronoiCover.OriginEarStar.SixChargeAlternatingCycle

