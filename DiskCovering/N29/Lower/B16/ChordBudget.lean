module

public import DiskCovering.N29.Lower.B16.ChordShell
public import DiskCovering.Energy.SupportCapacity.CircumcircleChordBudget
public import DiskCovering.N29.Lower.Classification.SharpShellArea
meta import DiskCovering.N29.Lower.B16.ChordShell
meta import DiskCovering.N29.Lower.Classification.SharpShellArea

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Cut
open DiskCovering.N29.Lower.Classification (CappedMinimum PhysicalDiagram Rim arcStart arcTurnCap positiveOwners)
open Geometry.Basic (dot length length_nonneg length_sq sqDist_eq sqNorm vsub)
open DiskCovering.N29.Lower.Classification B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen B18.Classification.Eighteen.Chord B18.K9.Classification.Eighteen.Chord
open Geometry.Rod.TwoLayerBoundaryCount Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi
open Residual.Bridge.Receiver.BridgeLeaf (steps liftDiff)
open scoped BigOperators Classical
noncomputable section

variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
variable (D : PhysicalDiagram d mark r) (hb : (positiveOwners d).card=16)
def stepFoot (i : Slot) := DiskCovering.N29.Lower.Classification.EightPrice.footprintAt DiskCovering.N29.Lower.Classification.SharpShell.scale d (ownerAt D hb i)
def jumpFoot (i : Slot) := Real.arcsin (1/DiskCovering.N29.Lower.Classification.EightPrice.radialAt DiskCovering.N29.Lower.Classification.SharpShell.scale d (ownerAt D hb i))
def outside (i j k : Slot) : Prop := steps (j+1) k<steps (j+1) i
instance (i j k : Slot) : Decidable (outside i j k) := by unfold outside; infer_instance
def successor (i j k : Slot) := if k=i then j+1 else if outside i j k then k+1 else k

private theorem permutation : ∀ i j : Slot,steps i j=2 ∨ steps i j=3 →
    ∀ k l : Slot,successor i j k=successor i j l → k=l := by native_decide
private theorem wraps : ∀ i j : Slot,steps i j=2 ∨ steps i j=3 →
    (∑ k,DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Window.wrap k (successor i j k))=1 := by native_decide

private theorem budget_one (i j : Slot) (step : steps i j=2 ∨ steps i j=3) :
    ∑ k,chordJump D hb k (successor i j k)=1 := by
  let E : Slot ≃ Slot := Equiv.ofBijective (successor i j)
    ⟨permutation i j step,Finite.surjective_of_injective (permutation i j step)⟩
  have eq := E.sum_comp (DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Window.turn D hb)
  change (∑ k,DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Window.turn D hb (successor i j k))=∑ k,DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Window.turn D hb k at eq
  have W : (∑ k,(DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Window.wrap k (successor i j k):ℝ))=1 := by exact_mod_cast wraps i j step
  simp only [chordJump,DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Window.delta,Finset.sum_add_distrib,Finset.sum_sub_distrib,eq,sub_self,zero_add,W]

private theorem triangle (p q z : Point) : Geometry.Basic.VectorAngle.angle p z≤Geometry.Basic.VectorAngle.angle p q+Geometry.Basic.VectorAngle.angle q z := by
  simp only [Energy.SupportCapacity.CircumcircleChordBudget.angle_eq_inner]
  exact InnerProductGeometry.angle_le_angle_add_angle _ _ _

private theorem actual_turn (i j : Slot) (upper : chordJump D hb i j≤1/2) :
    2*Real.pi*chordJump D hb i j=Geometry.Basic.VectorAngle.angle (knot D hb i) (knot D hb j) := by
  let a := DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Window.turn D hb i
  let b := DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Window.turn D hb j+(DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Window.wrap i j:ℝ)
  have same : boundaryPoint b=knot D hb j := by
    by_cases lt : j.val< i.val <;> simp [b,knot,DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Window.turn,DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Window.wrap,lt,arcStart,slot,boundaryPoint_period_one]
  have rep : chordJump D hb i j=b-a := by unfold chordJump; rw [DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Window.delta]; dsimp [a,b]; ring
  have zero : 0≤chordJump D hb i j := by rw [chordJump,DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Window.delta]; exact DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Window.nonnegative (D:=D) (hb:=hb) _ _
  have val : 2*Real.pi*(b-a)∈Set.Icc (0:ℝ) Real.pi := by
    rw [←rep]
    refine ⟨mul_nonneg (by positivity) zero,?_⟩
    linarith only [mul_le_mul_of_nonneg_left upper (show 0≤2*Real.pi by positivity)]
  rw [←same,rep]
  change 2*Real.pi*(b-a)=Real.arccos (dot (boundaryPoint a) (boundaryPoint b)/(length (boundaryPoint a)*length (boundaryPoint b)))
  simp only [boundaryPoint_dot,length,boundaryPoint_sqNorm,Real.sqrt_one,one_mul,div_one,
    show 2*Real.pi*(a-b)=-(2*Real.pi*(b-a)) by ring,Real.cos_neg,Real.arccos_cos val.1 val.2]

private theorem contact (M : CappedMinimum 29 n r d) (hu : r≤(Root.cap:ℝ)) (k : Slot) (p : Point)
    (up : sqNorm p=1) (hit : length (vsub p (d (ownerAt D hb k)))≤r) :
    Geometry.Basic.VectorAngle.angle p (d (ownerAt D hb k))≤stepFoot D hb k := by
  let q := (DiskCovering.N29.Lower.Classification.SharpShell.scale:ℝ)
  let c := d (ownerAt D hb k)
  have q0 : 0<q := by norm_num [q,DiskCovering.N29.Lower.Classification.SharpShell.scale]
  have r1 : r≤1/q := hu.trans (by norm_num [Root.cap,q,DiskCovering.N29.Lower.Classification.SharpShell.scale])
  have owns : ownerAt D hb k∈positiveOwners d := (rim16 D hb).2.1 ▸ Finset.mem_image_of_mem _ (Finset.mem_univ k)
  have qr : q*r≤1 := by simpa [mul_comm] using (le_div_iff₀ q0).mp r1
  have radi := (DiskCovering.N29.Lower.Classification.EightPrice.owner_domain_at (by norm_num [DiskCovering.N29.Lower.Classification.SharpShell.scale]) M qr owns).1
  have pos : 0<length c := by
    change (DiskCovering.N29.Lower.Classification.SharpShell.scale:ℝ)-1≤(DiskCovering.N29.Lower.Classification.SharpShell.scale:ℝ)*length c at radi
    norm_num [DiskCovering.N29.Lower.Classification.SharpShell.scale] at radi; linarith
  have len : length p=1 := by simp [length,up]
  have d2 := pow_le_pow_left₀ (length_nonneg _) (hit.trans r1) 2
  rw [length_sq] at d2
  change sqDist p c≤(1/q)^2 at d2
  rw [sqDist_eq,up,←length_sq] at d2
  unfold stepFoot DiskCovering.N29.Lower.Classification.EightPrice.footprintAt DiskCovering.N29.Lower.Classification.TenInnerRadial.beta
  rw [Geometry.Circle.CircleDiskCapacity.width,div_mul_cancel₀ _ Real.pi_ne_zero,one_pow]
  change Geometry.Basic.VectorAngle.angle p c≤Real.arccos (((q*length c)^2+q^2-1)/(2*(q*length c)*q))
  unfold Geometry.Basic.VectorAngle.angle
  rw [len,one_mul]
  apply Real.arccos_le_arccos
  apply (div_le_div_iff₀ (by positivity : 0<2*(q*length c)*q) pos).mpr
  have h := (le_div_iff₀ (sq_pos_of_pos q0)).mp (show 1+length c^2-2*dot p c ≤ 1/q^2 by simpa [div_pow] using d2)
  nlinarith only [mul_le_mul_of_nonneg_right h pos.le]

private theorem edge_angle (M : CappedMinimum 29 n r d) (hu : r≤(Root.cap:ℝ)) {i j : Slot}
    (edge : ownerAt D hb j∈neighbors D.labels.1 (ownerAt D hb i)) :
    Geometry.Basic.VectorAngle.angle (d (ownerAt D hb i)) (d (ownerAt D hb j))≤jumpFoot D hb i+jumpFoot D hb j := by
  let q := (DiskCovering.N29.Lower.Classification.SharpShell.scale:ℝ)
  let c := fun k => d (ownerAt D hb k)
  let s := Energy.SupportCapacity.SupportCapacityGeometry.edgeLength (c i) (c j)/2
  have q0 : 0<q := by norm_num [q,DiskCovering.N29.Lower.Classification.SharpShell.scale]
  have qr : q*r≤1 := by norm_num [q,DiskCovering.N29.Lower.Classification.SharpShell.scale,Root.cap] at hu ⊢; linarith
  have far (k : Slot) : r<length (c k) := by
    have owns : ownerAt D hb k∈positiveOwners d := (rim16 D hb).2.1 ▸ Finset.mem_image_of_mem _ (Finset.mem_univ k)
    have H := (DiskCovering.N29.Lower.Classification.EightPrice.owner_domain_at (by norm_num [DiskCovering.N29.Lower.Classification.SharpShell.scale]) M qr owns).1
    change q-1≤q*length (c k) at H
    norm_num [q,DiskCovering.N29.Lower.Classification.SharpShell.scale] at H; norm_num [Root.cap] at hu; linarith
  have near : s≤r := by
    have e := edge_length D M.covering edge
    change length (vsub (c i) (c j))/2≤r; linarith only [e]
  have cost (k : Slot) : Real.arcsin (s/length (c k))≤jumpFoot D hb k := by
    apply Real.arcsin_le_arcsin
    have p := M.covering.1.trans_lt (far k)
    change s/length (c k)≤1/(q*length (c k))
    apply (div_le_div_iff₀ p (mul_pos q0 p)).mpr
    have H := (mul_le_mul_of_nonneg_left near q0.le).trans qr
    nlinarith only [mul_le_mul_of_nonneg_right H p.le]
  have g := Energy.SupportCapacity.SupportCapacityGeometry.angle_le_arcsin_endpoints (M.covering.1.trans_lt (far i))
    (M.covering.1.trans_lt (far j)) (near.trans (far i).le) (near.trans (far j).le)
  exact g.trans (add_le_add (cost i) (cost j))

/-- An actual short OO chord bypasses all strictly intervening owner
cells in this angular budget. Its endpoints pay their own genuine disk
footprints *and* their two half-chord prices. Owners skipped by the cut
retain their actual roles in all other constraints. -/
theorem pruned_budget (M : CappedMinimum 29 n r d) (hu : r≤(Root.cap:ℝ)) {i j : Slot}
    (edge : ownerAt D hb j∈neighbors D.labels.1 (ownerAt D hb i)) (step : steps i j=2 ∨ steps i j=3) :
    2*Real.pi ≤ (∑ k : Slot,if outside i j k then 2*stepFoot D hb k else 0)+
      (stepFoot D hb i+jumpFoot D hb i)+(stepFoot D hb j+jumpFoot D hb j) := by
  let arm := fun k => stepFoot D hb k+jumpFoot D hb k
  let c := fun k => d (ownerAt D hb k)
  have circ (k) : sqNorm (knot D hb k)=1 := boundaryPoint_sqNorm _
  have pay (k : Slot) : 2*Real.pi*chordJump D hb k (successor i j k)≤
      (if outside i j k then 2*stepFoot D hb k else 0)+(if k=i then arm i+arm j else 0) := by
    by_cases start : k=i
    · subst k
      have out : ¬outside i j i := by simp [outside]
      have f := four_owner_turn D hb M.covering hu edge ((by native_decide :
        ∀ i j : Slot,steps i j=2 ∨ steps i j=3 → (steps i (j+1):ℚ)*arcTurnCap<1-fourLimit) i j step)
      rw [successor,ite_eq_left rfl,ite_eq_right out,ite_eq_left rfl,zero_add,actual_turn D hb i (j+1) (f.le.trans (by norm_num [fourLimit]))]
      have A := contact D hb M hu i _ (circ i) (two_rods D hb M.covering i).1
      have B := contact D hb M hu j _ (circ (j+1)) (two_rods D hb M.covering j).2
      have t := triangle (knot D hb i) (c i) (knot D hb (j+1))
      have s := triangle (c i) (c j) (knot D hb (j+1))
      rw [Geometry.Basic.VectorAngle.angle_symm (c j) (knot D hb (j+1))] at s
      dsimp only [arm]
      linarith only [t,s,A,B,edge_angle D hb M hu edge]
    · by_cases outside' : outside i j k
      · simp only [successor,ite_eq_right start,ite_eq_left outside',add_zero]
        have max := jump_upper D hb k (k+1)
        rw [(by decide : ∀ j : Slot,steps j (j+1)=1) k] at max
        rw [actual_turn D hb k (k+1) (max.trans (by norm_num [arcTurnCap]))]
        have A := contact D hb M hu k _ (circ k) (two_rods D hb M.covering k).1
        have B := contact D hb M hu k _ (circ (k+1)) (two_rods D hb M.covering k).2
        have t := triangle (knot D hb k) (c k) (knot D hb (k+1))
        rw [Geometry.Basic.VectorAngle.angle_symm (c k) (knot D hb (k+1))] at t
        linarith only [A,B,t]
      · simp [successor,start,outside',chordJump,liftDiff]
  have H := Finset.sum_le_sum (s:=Finset.univ) (fun k _ => pay k)
  rw [←Finset.mul_sum,budget_one D hb i j step,Finset.sum_add_distrib] at H
  simpa [arm,add_assoc] using H

end
end DiskCovering.N29.Lower.B16.Classification.OwnerAnnulus.Sixteen.Cut
