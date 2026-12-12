module

public import DiskCovering.N30.Lower.B17.Ears.EarFloor
public import DiskCovering.N30.Lower.B17.Rings.RingArea

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Rings.RingTariff
open Root (radius_lt_upperRadius)
open DiskCovering.Geometry.Basic (cross dot sqNorm)
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.Outer.SeventeenProfile DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.N30.Lower.B17.Rings.RingMesh DiskCovering.N30.Lower.B17.Rings.RingRows
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary
open scoped BigOperators

noncomputable section
def fee (a b : Point) : ℝ := cross a b/2+sqDist a b/8

theorem unit (a b : Point) (ha : sqNorm a=1) (hb : sqNorm b=1) :
    fee a b=cross a b/2+(1-dot a b)/4 := by
  unfold fee sqDist dot sqNorm at *;nlinarith only [ha,hb]

theorem reverse (a b : Point) : fee (DiskCovering.N30.Lower.B17.Rings.RingRows.mirror true b) (DiskCovering.N30.Lower.B17.Rings.RingRows.mirror true a)=fee a b := by
  simp only [fee,cross,sqDist,DiskCovering.N30.Lower.B17.Rings.RingRows.mirror,ite_true];ring
variable {k : ℕ} [NeZero k] {ρ : ℝ} (M : StrictModel ρ)
variable (P : Data M.diagram.center (originalBlock M.root)) (hk : P.size=k)
variable (hb : M.diagram.B=17) (p : Motion k)
local notation "D" => M.diagram

theorem ring :
    (∑i : Fin 17,fee (pinPoint M P hk hb p i) (pinPoint M P hk hb p (i+1)))=
      ∑i,fee (M.diagram.boundary.switch i) (M.diagram.boundary.switch (M.diagram.boundary.next i)) := by
  let a:=entry M P hk hb p 0
  let V:=fun i : Fin 17=>M.diagram.boundary.switch (i.cast hb.symm)
  let F:=fun i : Fin 17=>fee (V i) (V (i+1))
  have nx (i : Fin 17) : M.diagram.boundary.next (i.cast hb.symm)=(i+1).cast hb.symm:=Ears.EarOriginal.nextIx D hb i
  have orig:(∑i,F i)=∑i,fee (M.diagram.boundary.switch i) (M.diagram.boundary.switch (M.diagram.boundary.next i)):=by
    simpa only [F,V,finCongr_apply,nx] using (finCongr hb.symm).sum_comp
      (fun i=>fee (M.diagram.boundary.switch i) (M.diagram.boundary.switch (M.diagram.boundary.next i)))
  rw [←orig]
  cases b:p.back
  · simpa [pinPoint,DiskCovering.N30.Lower.B17.Rings.RingRows.mirror,pinIndex,DiskCovering.N30.Lower.B17.Rings.RingMesh.shift,b,F,V,a,add_assoc] using Equiv.sum_comp (Equiv.addLeft a) F
  · let E : Fin 17 ≃ Fin 17:=⟨fun i=>a-(i+1+1),fun i=>a-(i+1+1),
      fun x=>by dsimp only; rw [add_assoc (a-(x+1+1)),sub_add_eq_sub_sub,sub_sub_cancel,add_assoc,add_sub_cancel_right],
      fun x=>by dsimp only; rw [add_assoc (a-(x+1+1)),sub_add_eq_sub_sub,sub_sub_cancel,add_assoc,add_sub_cancel_right]⟩
    calc
      _=∑i,F (E i):=by
        apply Finset.sum_congr rfl;intro i _
        have e : E i+1=a-(i+1):=by change a-(i+1+1)+1=_;rw [sub_add_eq_sub_sub,sub_add_cancel]
        change fee (DiskCovering.N30.Lower.B17.Rings.RingRows.mirror p.back _) (DiskCovering.N30.Lower.B17.Rings.RingRows.mirror p.back _)=_
        rw [b,reverse]
        simp only [F,V,pinIndex,DiskCovering.N30.Lower.B17.Rings.RingMesh.shift,b,ite_true];rw [e];rfl
      _=_:=E.sum_comp F

theorem physical (hm : M.diagram.m=30) :
    ((if ears D=1 then Ears.EarPartition.target else BareCollar.ChordFloor.lower : ℚ):ℝ)≤
      ∑i : Fin 17,fee (pinPoint M P hk hb p i) (pinPoint M P hk hb p (i+1)) := by
  rw [ring]
  simp_rw [unit _ _ (M.diagram.boundary.switch_unit _) (M.diagram.boundary.switch_unit _)]
  split
  next one=>
    have h := (Ears.EarFloor.actual M hm hb one).le
    have ht : (Ears.EarPartition.target : ℝ) = (67167/20000 : ℝ) := by norm_num [Ears.EarPartition.target]
    rw [ht]; exact h
  next _=>exact BareCollar.ChordFloor.physical D hb (M.diagram.rho_lt.trans radius_lt_upperRadius)

end
end DiskCovering.N30.Lower.B17.Rings.RingTariff
