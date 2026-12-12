module

public import DiskCovering.N29.Lower.B15.Four.CrossedRing
meta import DiskCovering.N29.Lower.B15.Four.CrossedRing

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Crossed
open DiskCovering.N29.Lower.Classification (CappedMinimum PhysicalDiagram Rim cover_radius_pos cycleNext)
open K10.Classification.OwnerAnnulus.Fifteen.Ten (Placement Site centers inside outside)
open DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Ten (Id S gAt hit)
open DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen (O ownerAt slot slot_next)
open Geometry.Rod (orient)
open Geometry.Rod.TwoLayerBoundaryCount Geometry.Basic.VectorAngle
open scoped Classical BigOperators Fin.NatCast

/-- SOO rows are ordered by the edge of the outer 15-cycle. Each owner edge
has one and only one handover and an actual third shell center. -/
def pick (g : S→ℕ) (i : O) : S×ℕ :=
  ((List.finRange 10).flatMap fun j => (List.range (g j)).map (fun t=>(j,t))).getD i.val (0,0)

set_option maxHeartbeats 0 in
theorem pick_ok : ∀ (idx : Id) (i : O),let k:=pick (gAt idx) i
    k.2<gAt idx k.1 ∧ ((DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Paths.startAt (gAt idx) k.1.val+k.2:ℕ):O)=i := by native_decide

noncomputable section
variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
variable {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)}
def leg {idx : Id} (U : Placement (gAt idx) r) (i : O) :=
  sqDist (U.anchor i) (U.center (inside (pick (gAt idx) i).1))
def sideSq {idx : Id} (U : Placement (gAt idx) r) (i : O) :=
  sqDist (U.center (outside i)) (U.center (outside (i+1)))

private theorem turn_order (f : Bool) (s : O) (z : O→Point) :
    (∑ i,angle (Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient f (z (if f then s-i else s+i))) (Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient f (z (if f then s-(i+1) else s+(i+1)))))=
      ∑ i,angle (z i) (z (i+1)) := by
  let j:=fun i : O=>if f then s-i-1 else s+i
  have bij : Function.Bijective j := (by decide : ∀ (s : O) (f : Bool),
    Function.Bijective (fun i : O=>if f then s-i-1 else s+i)) s f
  let e:=Equiv.ofBijective j bij
  have eq (i : O) : angle (Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient f (z (if f then s-i else s+i)))
      (Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient f (z (if f then s-(i+1) else s+(i+1))))=angle (z (e i)) (z (e i+1)) := by
    change _=angle (z (j i)) (z (j i+1))
    cases f
    · simp [j,Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient,add_assoc]
    · have a : s-(i+1)=s-i-1 := by abel
      have b : s-i-1+1=s-i := by abel
      change angle (Geometry.Basic.OrthogonalPhase.reflect (z (s-i))) (Geometry.Basic.OrthogonalPhase.reflect (z (s-(i+1))))=
        angle (z (s-i-1)) (z (s-i-1+1))
      rw [Geometry.Basic.OrthogonalPhase.reflect_angle,a,b,angle_symm]
  simp_rw [eq]
  exact e.sum_comp (fun i=>angle (z i) (z (i+1)))

theorem turns {idx : Id} {U : Placement (gAt idx) r} (C : Drawing D Q U) (M : CappedMinimum 29 n r d) :
    2*Real.pi≤∑ i,angle (U.center (outside i)) (U.center (outside (i+1))) := by
  obtain ⟨hb,s,owners⟩:=C.owners
  let z:=fun i : O=>d (ownerAt D hb i)
  have base:=DiskCovering.N29.Lower.Classification.AnnularPrice.owner_turns D M (by omega)
  simp only [DiskCovering.N29.Lower.Classification.OriginalArea.p,Geometry.Basic.OrthogonalPhase.scale_angle
    (show 0<(DiskCovering.N29.Lower.Classification.B17Unit22.OrdinaryFoot.q:ℝ) by norm_num [DiskCovering.N29.Lower.Classification.B17Unit22.OrdinaryFoot.q])] at base
  have reorder:=(slot hb).sum_comp (fun i=>angle (d (D.owner i)) (d (D.owner (cycleNext i))))
  simp only [slot,slot_next hb] at reorder
  have physical : 2*Real.pi≤∑ i,angle (z i) (z (i+1)) := by
    change 2*Real.pi≤∑ i,angle (d (D.owner (finCongr hb.symm i))) (d (D.owner (finCongr hb.symm (i+1))))
    rw [reorder];exact base
  simp_rw [owners]
  rw [turn_order C.reflection s (fun i=>d (ownerAt D hb i))]
  exact physical

structure Wallet {idx : Id} (U : Placement (gAt idx) r) : Prop where
  average : (∑ i,leg U i)<15*(107/25)*r^2
  first : ∀ i,leg U i+(9/4)*sideSq U i≤(54/5)*r^2
  second : ∀ i,leg U i+(23/13)*sideSq U i≤(1219/130)*r^2

theorem wallet {idx : Id} {U : Placement (gAt idx) r} (C : Drawing D Q U)
    (M : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ)) : Wallet U := by
  let ang:=fun i : O=>angle (U.center (outside i)) (U.center (outside (i+1)))
  have rp:=cover_radius_pos M.covering
  have slope (i : O) : (1/r)^2*leg U i+41*ang i<21453/1000 := by
    let k:=pick (gAt idx) i
    obtain ⟨live,same⟩:=pick_ok idx i
    let F : Finset K10.Classification.OwnerAnnulus.Fifteen.Ten.Site:={inside k.1,outside i,outside (i+1)}
    have faced : F∈centers (gAt idx) := by
      apply Finset.mem_union_left
      apply Finset.mem_biUnion.mpr
      refine ⟨k.1,Finset.mem_univ _,Finset.mem_image.mpr ⟨k.2,Finset.mem_range.mpr live,?_⟩⟩
      change ({inside k.1,outside ((DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Paths.startAt (gAt idx) k.1.val+k.2:ℕ):O),outside (((DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Paths.startAt (gAt idx) k.1.val+k.2:ℕ):O)+1)}:Finset K10.Classification.OwnerAnnulus.Fifteen.Ten.Site)=_
      rw [show ((DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Paths.startAt (gAt idx) k.1.val+k.2:ℕ):O)=i from same]
    obtain ⟨w,hit⟩:=U.face _ faced
    exact original_step rp cap (U.order.unit_length i) (U.seam i).1 (U.seam i).2
      (hit (outside i) (by simp [F])) (hit (outside (i+1)) (by simp [F])) (hit (inside k.1) (by simp [F]))
  have sum:=Finset.sum_lt_sum (s:=Finset.univ) (fun i _=>(slope i).le)
    (show ∃ i∈(Finset.univ : Finset O),(1/r)^2*leg U i+41*ang i<21453/1000 from ⟨0,Finset.mem_univ _,slope 0⟩)
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_ofNat] at sum
  have turn : 2*Real.pi≤∑ i,ang i := turns C M
  have av : (1/r)^2*(∑ i,leg U i)<15*(107/25) := by linarith only [sum,turn,Real.pi_gt_d4]
  have norm:=mul_lt_mul_of_pos_right av (sq_pos_of_pos rp)
  have factor : (1/r)^2*r^2=1 := by field_simp [rp.ne']
  have «local» (i : O) (h : ℝ) (hp : 0<h) :
      leg U i+(1+1/(2*h))*sideSq U i≤(5+2*h+2/h)*r^2 := by
    let k:=pick (gAt idx) i
    obtain ⟨live,same⟩:=pick_ok idx i
    have ans:=(actual U rp.le k.1 k.2 live).2 h hp
    change sqDist (U.anchor ((DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Paths.startAt (gAt idx) k.1.val+k.2:ℕ):O)) (U.center (inside k.1))+
      (1+1/(2*h))*sideSq U ((DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Paths.startAt (gAt idx) k.1.val+k.2:ℕ):O)≤_ at ans
    rw [show ((DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.Paths.startAt (gAt idx) k.1.val+k.2:ℕ):O)=i from same] at ans
    exact ans
  refine ⟨?_,fun i=>by convert «local» i (2/5) (by norm_num) using 1 <;> ring,
    fun i=>by convert «local» i (13/20) (by norm_num) using 1 <;> ring⟩
  rw [mul_right_comm ((1/r)^2) _ (r^2),factor,one_mul] at norm
  exact norm

def Charges (D : PhysicalDiagram d mark r) (Q : Finset (Fin n)) :=
  ∀ (idx : Id) (U : Placement (gAt idx) r),Drawing D Q U→Wallet U

theorem charges (M : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ)) : Charges D Q :=
  fun _ _ C=>wallet C M cap

end
end DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Crossed
