module

public import DiskCovering.N26.Lower.B16.K9.Linked.Phase
public import DiskCovering.N26.Lower.B16.K9.FullWindows

@[expose] public section

namespace DiskCovering.N26.Lower.B16.K9.Linked.Residual.B16NineLinked
open DiskCovering.N26.Lower.Exact (workingUpper)
open DiskCovering.Geometry.Basic (length length_le_of_sq_le length_vsub_swap length_vsub_triangle vsub)
open DiskCovering.Geometry.UnitDiskVoronoi (VoronoiCell cell_distance_le)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Wheel.RelativeBoundaryAngle DiskCovering.Geometry.Wheel.PolarChordDistance DiskCovering.N26.Lower.B16.K9.Residual.B16Nine DiskCovering.N26.Lower.B16.K9.Residual.B16Nine.OriginalWinding DiskCovering.N26.Lower.B16.K9.Residual.B16Nine.PocketTurns
open DiskCovering.N26.Lower.Classification Classification.ActualCentral DiskCovering.N26.Lower.Candidate DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock
open scoped BigOperators Classical
noncomputable section

def at16 (n : Nat) : Anchor := ⟨n%16,by omega⟩
def at9 (n : Nat) : Shell := ⟨n%9,by omega⟩
def leftPin (n : Nat) : Anchor := (finRotate 16).symm (at16 n)

private theorem rotate16 (n : Nat) : finRotate 16 (at16 n)=at16 (n+1) := by
  apply Fin.ext
  rw [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val]
  change ((n%16)+1)%16=(n+1)%16
  rw [Nat.mod_add_mod]
private theorem rotate9 (n : Nat) : finRotate 9 (at9 n)=at9 (n+1) := by
  apply Fin.ext
  rw [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val]
  change ((n%9)+1)%9=(n+1)%9
  rw [Nat.mod_add_mod]

def mark (w : List Nat) (i : Nat) := (w.take i).sum

variable {R : ℝ} {D : RadialStrictVoronoiCover 26 R} (A : Frame D.center D.rho D.boundary)
  (s9 : A.rim.size=9) (hb : D.B=16)

def arc (i : Anchor) := (Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.arcShare D.boundary) (pinMap A s9 hb i)
def origin := D.boundary.turns (pinMap A s9 hb (leftPin 0)).succ
def alpha (k : Nat) := origin A s9 hb + ∑ j∈Finset.range k, arc A s9 hb (at16 j)

theorem exact_anchors (n : Nat) : actualPin A s9 hb (leftPin n)=boundaryPoint (alpha A s9 hb n) := by
  induction n with
  | zero => simp [alpha,origin,actualPin,DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.switch]
  | succ n ih =>
    have step : finRotate 16 (leftPin n)=at16 n := (finRotate 16).apply_symm_apply _
    have endId : leftPin (n+1)=at16 n := by rw [leftPin,←rotate16,Equiv.symm_apply_apply]
    have succ : D.boundary.next (pinMap A s9 hb (leftPin n))=pinMap A s9 hb (at16 n) := by
      rw [←pinMap_forward,step]
    rw [endId,show alpha A s9 hb (n+1)=alpha A s9 hb n+arc A s9 hb (at16 n) by
      simp [alpha,Finset.sum_range_succ,add_assoc],←rotatePoint_boundaryPoint,←ih]
    simp only [actualPin,D.boundary.switch_eq_next_start (pinMap A s9 hb (leftPin n)),succ,rotatePoint_boundaryPoint]
    unfold DiskCovering.Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.switch arc Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.arcShare
    congr 1
    ring

theorem actual_arcs (cap : R≤workingUpper) :
    (∀ i, 0≤arc A s9 hb i ∧ arc A s9 hb i≤(Classification.SupportTangents.arcCap:ℝ)) ∧
    ∑i,arc A s9 hb i=1 := by
  refine ⟨fun i => ⟨((Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.arcShare_pos D.boundary) _).le,?_⟩,?_⟩
  · exact ((Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.arcShare_physical D.boundary) D.normalizedCover D.rho_half
      (DiskCovering.Geometry.Radial.RadialNormalization.covers_mono_radius D.covering (D.rho_lt.le.trans cap)) _).2.trans Classification.SupportTangents.max_arc_le
  · exact ((pinMap A s9 hb).sum_comp (Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.arcShare D.boundary)).trans (Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.arcShare_sum D.boundary)

theorem spread (cap : R≤workingUpper) (n d : Nat) :
    |alpha A s9 hb (n+d)-alpha A s9 hb n|≤d*(Classification.SupportTangents.arcCap:ℝ) := by
  have pos := (actual_arcs A s9 hb cap).1
  rw [show alpha A s9 hb (n+d)-alpha A s9 hb n=∑j∈Finset.range d,arc A s9 hb (at16 (n+j)) by
    simp only [alpha,Finset.sum_range_add];ring]
  rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ => (pos _).1)]
  calc _ ≤ ∑ _j∈Finset.range d,(Classification.SupportTangents.arcCap:ℝ) := Finset.sum_le_sum fun _ _ => (pos _).2
       _ = _ := by simp

def shellPhase (w : List Nat) (i : Nat) :=
  localPhase (site A s9 (at9 i)) (alpha A s9 hb (mark w i))
def witnessPhase (w : List Nat) (i : Nat) :=
  localPhase (face A s9 (at9 i)).witness (alpha A s9 hb (mark w (i+1)))

def Window (w : List Nat) (full : originalBlock A.root=DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.interiorSites D.center) : Prop :=
  w.length=9 ∧ w.sum=16 ∧ (∀i : Fin 10, position A s9 hb (at9 i.val)=at16 (mark w i.val)) ∧
  ∀i : Shell, mark w i.val≤mark w (i.val+1) ∧ mark w (i.val+1)≤mark w i.val+5 ∧
    ∀u, mark w i.val≤u → u≤mark w (i.val+1)+1 → leftPin u∈starPins A s9 hb full i

theorem near_s {x : Point} {a : ℝ} (h : length (vsub x (boundaryPoint a))≤3*workingUpper) :
    represents x (localPhase x a) ∧ 0<length x ∧ |localPhase x a-a|≤(sc:ℝ) := by
  have row := local_near (by norm_num [workingUpper] : 0≤3*workingUpper) (by norm_num [workingUpper]) h
  exact ⟨row.1,row.2.1,row.2.2.trans ((div_le_iff₀ (by positivity : 0<2*Real.pi)).mpr
    (by linarith only [aperture_bounds.2]))⟩

theorem near_w {x : Point} {a : ℝ} (h : length (vsub x (boundaryPoint a))≤2*workingUpper) :
    represents x (localPhase x a) ∧ 0<length x ∧ |localPhase x a-a|≤(wc:ℝ) := by
  have row := local_near (by norm_num [workingUpper] : 0≤2*workingUpper) (by norm_num [workingUpper]) h
  exact ⟨row.1,row.2.1,row.2.2.trans ((div_le_iff₀ (by positivity : 0<2*Real.pi)).mpr
    (by linarith only [aperture_bounds.1]))⟩

theorem shell_rows (cap : R≤workingUpper) {w : List Nat} {full} (geo : Window A s9 hb w full)
    (i : Shell) (u : Nat) (lo : mark w i.val≤u) (hi : u≤mark w (i.val+1)+1) :
    represents (site A s9 i) (shellPhase A s9 hb w i.val) ∧
    0<length (site A s9 i) ∧ |shellPhase A s9 hb w i.val-alpha A s9 hb u|≤(sc:ℝ) := by
  have fan := geo.2.2.2 i
  have id : at9 i.val=i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  have atPin (v : Nat) (l : mark w i.val≤v) (h : v≤mark w (i.val+1)+1) := by
    have d := starPin_near A s9 hb full i (fan.2.2 v l h)
    rw [exact_anchors,length_vsub_swap] at d
    exact near_s (x:=site A s9 i) (a:=alpha A s9 hb v)
      (d.trans (mul_le_mul_of_nonneg_left (D.rho_lt.le.trans cap) (by norm_num)))
  have start := atPin (mark w i.val) le_rfl (by omega)
  have stop := atPin u lo hi
  simp only [shellPhase,id]
  refine ⟨start.1,start.2.1,transfer_window start.2.1 start.1 stop.1 (u:=(sc:ℝ)+6*Classification.SupportTangents.arcCap) ?_ stop.2.2 ?_⟩
  · have b := spread A s9 hb cap (mark w i.val) (u-mark w i.val)
    rw [Nat.add_sub_of_le lo,abs_sub_comm] at b
    have six : ((u-mark w i.val:Nat):ℝ)≤6 := by exact_mod_cast (show u-mark w i.val≤6 by omega)
    exact (abs_sub_le _ (alpha A s9 hb (mark w i.val)) _).trans (add_le_add start.2.2
      (b.trans (mul_le_mul_of_nonneg_right six (by norm_num [Classification.SupportTangents.arcCap]))))
  · norm_num [sc,Classification.SupportTangents.arcCap]

theorem witness_rows (cap : R≤workingUpper) {w : List Nat} {full} (geo : Window A s9 hb w full)
    (i : Shell) :
    let e := mark w (i.val+1)
    let h := witnessPhase A s9 hb w i.val
    represents (face A s9 i).witness h ∧ 0<length (face A s9 i).witness ∧
      |h-alpha A s9 hb e|≤(wc:ℝ) ∧ |h-alpha A s9 hb (e+1)|≤(wc:ℝ) := by
  let e := mark w (i.val+1)
  have id : at9 i.val=i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
  have next := geo.2.2.1 ⟨i.val+1,by omega⟩
  have rot : at9 (i.val+1)=finRotate 9 i := by rw [←rotate9,id]
  rw [rot] at next
  have eq : pinMap A s9 hb (at16 e)=owner A s9 i := by
    rw [←next]
    have turn : Fin.cast s9.symm (finRotate 9 i)=finRotate A.rim.size (Fin.cast s9.symm i) :=
      DiskCovering.Geometry.FiniteComplex.FiniteCyclicRecurrence.finCongr_rotate s9.symm i
    simp only [position,owner,turn,Equiv.apply_symm_apply,DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.previous,Equiv.symm_apply_apply]
  have h (j : Nat) (edge : leftPin j=leftPin e ∨ leftPin j=at16 e) :
      length (vsub (face A s9 i).witness (boundaryPoint (alpha A s9 hb j)))≤2*workingUpper := by
    rw [←exact_anchors]
    have cells := D.boundary.switch_cells (pinMap A s9 hb (leftPin j))
    have own : VoronoiCell D.center (D.boundary.owner (owner A s9 i)) (actualPin A s9 hb (leftPin j)) := by
      rcases edge with l|r
      · have a : D.boundary.next (pinMap A s9 hb (leftPin j))=owner A s9 i := by
          rw [←pinMap_forward,l,leftPin,Equiv.apply_symm_apply,eq]
        simpa only [a,actualPin] using cells.2
      · simpa only [r,eq,actualPin] using cells.1
    have b : length (vsub (actualPin A s9 hb (leftPin j)) (D.center (D.boundary.owner (owner A s9 i))))≤D.rho :=
      length_le_of_sq_le D.radius_nonneg (cell_distance_le D.covering own)
    rw [length_vsub_swap] at b
    have a : length (vsub (face A s9 i).witness (D.center (D.boundary.owner (owner A s9 i))))≤D.rho :=
      D.witness_rod_length (face A s9 i) (owner_in A s9 i)
    linarith only [length_vsub_triangle (face A s9 i).witness (D.center (D.boundary.owner (owner A s9 i)))
      (actualPin A s9 hb (leftPin j)),a,b,D.rho_lt.le.trans cap]
  have start := near_w (h e (Or.inl rfl))
  have stop := near_w (h (e+1) (Or.inr (by rw [leftPin,←rotate16,Equiv.symm_apply_apply])))
  simp only [witnessPhase,id]
  refine ⟨start.1,start.2.1,start.2.2,transfer_window start.2.1 start.1 stop.1
    (u:=(wc:ℝ)+Classification.SupportTangents.arcCap) ?_ stop.2.2 ?_⟩
  · have b := spread A s9 hb cap e 1
    rw [abs_sub_comm] at b
    exact (abs_sub_le _ (alpha A s9 hb e) _).trans (add_le_add start.2.2 (by simpa using b))
  · norm_num [wc,Classification.SupportTangents.arcCap]

end
end DiskCovering.N26.Lower.B16.K9.Linked.Residual.B16NineLinked
