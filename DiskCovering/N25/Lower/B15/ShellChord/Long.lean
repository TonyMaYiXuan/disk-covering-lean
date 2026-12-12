module

public import DiskCovering.N25.Lower.B15.ShellChord.Chart
public import DiskCovering.N25.Lower.B15.DoubleFan.Central

@[expose] public section

/-! Witnesses four shell edges apart split the actual one-turn walk into
two paths of eight halfsteps. Each path contributes at most 0.608 turns.
A shared chord would bound the same witness separation by 0.37 turns. -/
namespace DiskCovering.N25.Lower.B15.ShellChord

open DiskCovering.N25.Lower.Classification Classification.B16CandidateSource DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.N25.Lower.B15.ShellChord.Chart
open scoped BigOperators Classical
noncomputable section

variable {ρ : ℝ} {C : Prepared25 ρ}

private theorem window (P : Frame C) :
    49/125≤P.Y 0+P.X 1+P.Y 1+P.X 2+P.Y 2+P.X 3+P.Y 3+P.X 4 ∧
    P.Y 0+P.X 1+P.Y 1+P.X 2+P.Y 2+P.X 3+P.Y 3+P.X 4≤76/125 := by
  have hb (i : Fin 8) : P.X i≤19/250 ∧ P.Y i≤19/250 := by
    obtain ⟨a,b⟩ := P.caps i
    exact ⟨(le_abs_self _).trans ((P.abs_oriented (P.A i)).le.trans a),
      (le_abs_self _).trans ((P.abs_oriented (P.B i)).le.trans b)⟩
  have hh := P.xy_winding
  simp only [Fin.sum_univ_eight] at hh
  constructor <;> linarith only [hh,(hb 0).1,(hb 0).2,(hb 1).1,(hb 1).2,(hb 2).1,(hb 2).2,
    (hb 3).1,(hb 3).2,(hb 4).1,(hb 4).2,(hb 5).1,(hb 5).2,(hb 6).1,(hb 6).2,(hb 7).1,(hb 7).2]

theorem no_opposite (P : Frame C) (i j : Fin 8) (left : i=0 ∨ i=1) (right : j=4 ∨ j=5)
    (edge : VoronoiAdjacent C.center (P.shell i) (P.shell j)) : False := by
  have li : P.shell i∈(P.outside 0).val := by rw [P.outside_vertices]; rcases left with rfl|rfl <;> simp [nextShell]
  have rj : P.shell j∈(P.outside 4).val := by rw [P.outside_vertices]; rcases right with rfl|rfl <;> simp [nextShell]
  have hc := DiskCovering.Energy.SupportCapacity.SupportCapacityGeometry.boundary_witness_chord_C C.boundary C.normalizedCover
    (Classification.CapacityGeometry.radius_lt_half C) (Classification.CapacityGeometry.cover_upper C)
    Residual.Capacity.upper_pos Residual.Capacity.upper_sq (P.ownerIndex 0) (P.ownerIndex 4)
    (P.outside 0) (P.outside 4) (by rw [P.outside_vertices]; simp) (by rw [P.outside_vertices]; simp)
    _ _ li rj edge
  have bound : |DiskCovering.Geometry.Basic.SignedAngle.turn (node P 1) (node P 9)|≤37/100 := by
    rw [DiskCovering.Geometry.Basic.SignedAngle.abs_turn]
    change DiskCovering.Energy.SupportCapacity.SupportCapacityGeometry.viewShare (P.outside 0).witness (P.outside 4).witness≤_
    linarith only [hc,Frame.C_coarse _ (P.arc_physical 0),Frame.C_coarse _ (P.arc_physical 4)]
  let L := DiskCovering.Geometry.Basic.PrincipalAngleLift.actual (n:=16) (node P) (fun i _=>node_positive P i)
  have step (j : Nat) (hj : j<16) :
      P.orientation*(L.angle (j+1)-L.angle j)=half P j := by rw [L.principal j hj,node_turn]
  have p1 : P.orientation*(L.angle 2-L.angle 1)=P.Y 0 := by simpa [half,show shellSlot 1 = 0 by decide] using step 1 (by decide)
  have p2 : P.orientation*(L.angle 3-L.angle 2)=P.X 1 := by simpa [half,show shellSlot 2 = 1 by decide] using step 2 (by decide)
  have p3 : P.orientation*(L.angle 4-L.angle 3)=P.Y 1 := by simpa [half,show shellSlot 3 = 1 by decide] using step 3 (by decide)
  have p4 : P.orientation*(L.angle 5-L.angle 4)=P.X 2 := by simpa [half,show shellSlot 4 = 2 by decide] using step 4 (by decide)
  have p5 : P.orientation*(L.angle 6-L.angle 5)=P.Y 2 := by simpa [half,show shellSlot 5 = 2 by decide] using step 5 (by decide)
  have p6 : P.orientation*(L.angle 7-L.angle 6)=P.X 3 := by simpa [half,show shellSlot 6 = 3 by decide] using step 6 (by decide)
  have p7 : P.orientation*(L.angle 8-L.angle 7)=P.Y 3 := by simpa [half,show shellSlot 7 = 3 by decide] using step 7 (by decide)
  have p8 : P.orientation*(L.angle 9-L.angle 8)=P.X 4 := by simpa [half,show shellSlot 8 = 4 by decide] using step 8 (by decide)
  obtain ⟨z,hz⟩ := L.chord_integer (i:=1) (j:=9) (by decide) (by decide) (node_positive P 1) (node_positive P 9)
  obtain ⟨low,high⟩ := abs_le.mp bound
  obtain ⟨lo,hi⟩ := window P
  have e : P.orientation*(L.angle 9-L.angle 1)=P.Y 0+P.X 1+P.Y 1+P.X 2+P.Y 2+P.X 3+P.Y 3+P.X 4 := by
    linear_combination p1+p2+p3+p4+p5+p6+p7+p8
  cases hr : P.reversed with
  | false =>
    simp only [Frame.orientation,hr,Bool.false_eq_true,ite_false,one_mul] at e
    have ha : (-1:ℤ)<z := by exact_mod_cast (show (-1:ℝ)<(z:ℝ) by linarith only [hz,low,hi,e])
    have hb : z<(0:ℤ) := by exact_mod_cast (show (z:ℝ)<0 by linarith only [hz,high,lo,e])
    omega
  | true =>
    simp only [Frame.orientation,hr,ite_true,neg_one_mul] at e
    have ha : (0:ℤ)<z := by exact_mod_cast (show (0:ℝ)<(z:ℝ) by linarith only [hz,low,lo,e])
    have hb : z<(1:ℤ) := by exact_mod_cast (show (z:ℝ)<1 by linarith only [hz,high,hi,e])
    omega

open Classification.GeneralCentralCore

def source (C : Prepared25 ρ) (hB : C.boundary.count=15) (hd : (DiskCovering.Geometry.CentralPatch.CentralBarrier.deepSites C.center).card=2)
    (j : Fin 8) (b : Bool) : Frame C :=
  ⟨Classification.GeneralCentralCoreActual.boundary_size C C.centralBoundary (DoubleFan.Central.parameters C hB hd),hB,j,b⟩

theorem site_forward (C : Prepared25 ρ) (hB : C.boundary.count=15) (hd : (DiskCovering.Geometry.CentralPatch.CentralBarrier.deepSites C.center).card=2)
    (j i : Fin 8) : (source C hB hd j false).shell i=DoubleFan.Central.site C hB hd (DoubleFan.Central.shell (j+i)) := by
  change _=Classification.GeneralCentralCoreActual.label C C.centralBoundary (DoubleFan.Central.parameters C hB hd) (shellVertex (j+i))
  rw [Classification.GeneralCentralCoreActual.label_shell]
  apply congrArg C.centralBoundary.vertex
  apply Fin.ext
  simp only [Frame.index,Frame.shellIndex,source,Fin.val_cast,
    Classification.B16CoreModel.turnVertex,i.isLt,ite_eq_left,Bool.false_eq_true,ite_false,Fin.val_add]

private theorem routes : ∀i j : Fin 8,i≠j → ¬DoubleFan.Central.near i j →
    ∃s : Fin 8,(i=s ∧ j=s+2) ∨ (j=s ∧ i=s+2) ∨
      ((i=s ∨ i=s+1) ∧ (j=s+4 ∨ j=s+5)) := by decide +kernel

theorem chord_ear (C : Prepared25 ρ) (hB : C.boundary.count=15)
    (hd : (DiskCovering.Geometry.CentralPatch.CentralBarrier.deepSites C.center).card=2) (chord : DoubleFan.Central.Chord C hB hd) :
    ∃s : Fin 8,(source C hB hd s false).Ear 0 := by
  obtain ⟨i,j,adj,far⟩ := chord
  have ne : i≠j := by
    rintro rfl
    exact Classification.GeneralCentralCoreActual.graph_loop C C.centralBoundary (DoubleFan.Central.parameters C hB hd) _ adj
  obtain ⟨s,route⟩ := routes i j ne far
  let P := source C hB hd s false
  have hsite (a : Fin 8) : P.shell a=DoubleFan.Central.site C hB hd (DoubleFan.Central.shell (s+a)) := site_forward C hB hd s a
  have rim (a b : Fin 8) (near : DoubleFan.Central.near a b) :
      VoronoiAdjacent C.center (DoubleFan.Central.site C hB hd (DoubleFan.Central.shell a)) (DoubleFan.Central.site C hB hd (DoubleFan.Central.shell b)) :=
    Classification.GeneralCentralCoreActual.graph_rim C C.centralBoundary (DoubleFan.Central.parameters C hB hd) _ _ near
  have nn : ∀ a : Fin 8,DoubleFan.Central.near a (a+1) ∧ DoubleFan.Central.near (a+1) (a+2) := by decide +kernel
  have small (uv : VoronoiAdjacent C.center (DoubleFan.Central.site C hB hd (DoubleFan.Central.shell s))
      (DoubleFan.Central.site C hB hd (DoubleFan.Central.shell (s+2)))) : P.Ear 0 := by
    change {P.shell 0,P.shell 1,P.shell 2}∈voronoiFaces C.center
    rw [hsite,hsite,hsite,add_zero]
    exact DiskCovering.Geometry.UnitDiskVoronoi.VoronoiNoSeparatingTriangle.normalized_three_cycle_mem_faces C.normalizedCover C.private_points
      (rim _ _ (nn s).1) (rim _ _ (nn s).2) uv.symm
  refine ⟨s,?_⟩
  rcases route with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨l,r⟩
  · exact small adj
  · exact small adj.symm
  · exfalso
    rcases l with rfl|rfl <;> rcases r with rfl|rfl
    · apply no_opposite P 0 4 (Or.inl rfl) (Or.inl rfl)
      rw [hsite,hsite,add_zero]; exact adj
    · apply no_opposite P 0 5 (Or.inl rfl) (Or.inr rfl)
      rw [hsite,hsite,add_zero]; exact adj
    · apply no_opposite P 1 4 (Or.inr rfl) (Or.inl rfl)
      rw [hsite,hsite]; exact adj
    · apply no_opposite P 1 5 (Or.inr rfl) (Or.inr rfl)
      rw [hsite,hsite]; exact adj

end
end DiskCovering.N25.Lower.B15.ShellChord
