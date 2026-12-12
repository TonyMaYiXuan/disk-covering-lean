module

public import DiskCovering.N24.Lower.B15.Rings.OriginalRods

@[expose] public section

namespace DiskCovering.N24.Lower.B15.Rings
open DiskCovering.N24.Lower.Minimality (comparisonRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (cross)
open DiskCovering.N24.Lower.B15.SharpMap B14.PlacedStress DiskCovering.N24.Lower.Exact.Kernels.SignedBudget DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.UnitDiskVoronoi
open scoped BigOperators

def pin15 (i : Fin 15) : Fin 80 := ⟨24+i.val,by have :=i.isLt;omega⟩
def ring15 : List (Fin 80×Fin 80) := List.ofFn (fun i : Fin 15=>(pin15 i,pin15 (i+1)))

noncomputable section
variable {R : ℝ} {D : RadialStrictVoronoiCover 24 R} {hb : D.B=15} {fs : List ℕ}
variable (P : Placed D hb fs) (r : DiskCovering.N24.Lower.B15.Packet.Row)

theorem coords_pin (i : Fin 15) : coords P r (pin15 i)=D.boundary.switch (seam P i) := by
  have h := i.isLt
  simp [coords,pin15,label15,Nat.mod_eq_of_lt h,show 24+i.val<39 by omega]

def edgeOwner (i : Fin 15) :=
  port D hb (if P.reversed then P.cut.val+15-(i.val+1) else P.cut.val+i.val+1)

theorem next_seam (i : Fin 15) :
    (if P.reversed then D.boundary.next (seam P (i+1)) else D.boundary.next (seam P i))=edgeOwner P i := by
  have a:=i.isLt
  have b:=P.cut.isLt
  have v : (i+1).val=(i.val+1)%15 := by simp [Fin.val_add]
  cases hr : P.reversed with
  | false => simp [seam,edgeOwner,hr,next_port]
  | true =>
    simp only [seam,edgeOwner,hr,ite_true,next_port]
    apply Fin.ext;dsimp only [port];rw [v];omega

theorem end_seam (i : Fin 15) :
    (if P.reversed then seam P i else seam P (i+1))=edgeOwner P i := by
  have v : (i+1).val=(i.val+1)%15 := by simp [Fin.val_add]
  cases hr : P.reversed with
  | false =>
    simp only [seam,edgeOwner,hr,Bool.false_eq_true,ite_false]
    apply Fin.ext;dsimp only [port];rw [v];omega
  | true => simp [seam,edgeOwner,hr]

theorem edge_match (i : Fin 15) :
    Matches P.reversed (coords P r (pin15 i)) (coords P r (pin15 (i+1)))
      (boundaryPoint (D.boundary.turns (edgeOwner P i).castSucc)) (D.boundary.switch (edgeOwner P i)) := by
  have next:=next_seam P i
  have last:=end_seam P i
  rw [coords_pin,coords_pin]
  cases hr : P.reversed <;> simp only [hr,Bool.false_eq_true,ite_false,ite_true,Matches] at next last ⊢
  · exact ⟨(D.boundary.switch_eq_next_start _).trans (by rw [next]),congrArg D.boundary.switch last⟩
  · exact ⟨congrArg D.boundary.switch last,(D.boundary.switch_eq_next_start _).trans (by rw [next])⟩

theorem owner_injective : Function.Injective (edgeOwner P) := by
  intro i j eq
  have v:=congrArg Fin.val eq
  have a:=i.isLt
  have b:=j.isLt
  have c:=P.cut.isLt
  apply Fin.ext
  cases hr : P.reversed <;> simp only [edgeOwner,port,hr,Bool.false_eq_true,ite_false,ite_true] at v <;> omega

theorem polygon_floor (hR : D.rho≤comparisonRadius) :
    (energyFloor:ℝ) ≤ (ring15.map (edgeEnergy (fun i=>view P.reversed (coords P r i)))).sum := by
  let perm (i : Fin 15) := Fin.cast hb (edgeOwner P i)
  have inj : Function.Injective perm := by
    intro i j eq
    apply owner_injective P
    apply Fin.ext
    exact congrArg (fun x : Fin 15 => x.val) eq
  let h := Equiv.ofBijective perm (Finite.injective_iff_bijective.mp inj)
  let toOwner := h.trans (finCongr hb.symm)
  have real (i : Fin 15) : toOwner i=edgeOwner P i := rfl
  have cycle : B14.PlacedStress.Cycle P.reversed (coords P r) ring15
      (fun i : Fin 15=>boundaryPoint (D.boundary.turns (toOwner i).castSucc))
      (fun i : Fin 15=>D.boundary.switch (toOwner i)) :=
    ⟨Equiv.refl _,fun i=>(pin15 i,pin15 (i+1)),rfl,fun i=>by simpa only [Equiv.refl_apply,real] using edge_match P r i⟩
  rw [energy_cycle cycle,toOwner.sum_comp (fun i=>cross (boundaryPoint (D.boundary.turns i.castSucc))
    (D.boundary.switch i)/2+sqDist (boundaryPoint (D.boundary.turns i.castSucc)) (D.boundary.switch i)/5)]
  apply (arc_floor D hR hb).trans_eq
  apply Finset.sum_congr rfl
  intro i _
  change DiskCovering.N24.Lower.B16.arcEnergy (2*D.halfArc i)=cross (boundaryPoint _) (boundaryPoint (D.boundary.turns i.succ))/2+
    sqDist (boundaryPoint _) (boundaryPoint (D.boundary.turns i.succ))/5
  rw [DiskCovering.N24.Lower.B16.consecutive_energy,(DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.halfArc_eq_pi_mul D)]
  unfold DiskCovering.Energy.Analytic.RadialStrictVoronoiCover.arc
  ring_nf

end
end DiskCovering.N24.Lower.B15.Rings
