module

public import DiskCovering.N26.Lower.B15.K9.Dispatch.Original
public import DiskCovering.N26.Lower.B15.Core.ShellDegree

@[expose] public section

namespace DiskCovering.N26.Lower.B15.K9.Dispatch.Residual.B15NineDispatch
open DiskCovering.N26.Lower.Exact (workingUpper)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (length)

open Classification.ActualCentral DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.N26.Lower.Minimality
open DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles DiskCovering.Geometry.Rod.FiniteDirectedCycles Macro.Residual.B15Macro DiskCovering.N26.Lower.Residual.FanTopology

/-- The rows in the order used by the central screen. The join for shell
site i ends its own sector. Its two owner incidences use successive prefix sums. -/
def fixedRows (k : Nat) (fan : Fan) (origin : Pin) : Faces :=
  (List.finRange k).flatMap fun i =>
    let ws := fan.getD i.val []
    let addr := fun j => (origin.val + (advanceBefore (fan.map List.sum) i.val + advanceBefore ws j)) % 15
    (⟨addr ws.length,15+(finRotate k i).val,15+i.val⟩ : Face) ::
      (List.finRange ws.length).flatMap fun j =>
        let a := addr j.val
        (⟨a,addr (j.val+1),15+i.val⟩ : Face) ::
          (if ws[j]=2 then [⟨a,(a+1)%15,(a+2)%15⟩] else [])

noncomputable section

variable {R : ℝ} (D : RadialStrictVoronoiCover 26 R) (A : Frame D.center D.rho D.boundary)
    (hb : D.B=15) (full : originalBlock A.root=interiorSites D.center)

def startPin : Pin := finCongr hb (Minimality.FanAddress.first D A (Minimality.SignedFan.base D A))

private theorem base_step (i : Fin A.rim.size) :
    Minimality.FullRim.sector A (Minimality.SignedFan.base D A) i.val=i := by
  apply Fin.ext
  simp only [Minimality.FullRim.sector,finRotate_iterate_val,Minimality.SignedFan.base,Nat.zero_add,
    Nat.mod_eq_of_lt i.isLt]

private theorem fan_widths (i : Fin A.rim.size) :
    (Minimality.SignedFan.realFan D A hb full).getD i.val []=Minimality.FanDomain.steps D A hb full i := by
  simp [Minimality.SignedFan.realFan,Minimality.FanDomain.fans,List.getD,i.isLt,base_step]

private theorem pin_val (m : Nat) :
    (D.boundary.next^[m] (Minimality.FanAddress.first D A (Minimality.SignedFan.base D A))).val=
      ((startPin D A hb).val+m)%15 := by
  rw [show D.boundary.next=finRotate D.B by funext i; exact (DiskCovering.N26.Lower.Geometry.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.next_eq_finRotate D.boundary) i,finRotate_iterate_val]
  exact congrArg (fun n => ((Minimality.FanAddress.first D A (Minimality.SignedFan.base D A)).val+m)%n) hb

private theorem owner_prefix (cap : R≤workingUpper) (i : Fin A.rim.size) (j : Nat) (hj : j≤A.advance i) :
    (Minimality.NineFans.ownerAt D A hb full i ⟨j,by omega⟩).val =
      ((startPin D A hb).val + (advanceBefore ((Minimality.SignedFan.realFan D A hb full).map List.sum) i.val +
        advanceBefore (Minimality.FanDomain.steps D A hb full i) j)) % 15 := by
  let b := Minimality.SignedFan.base D A
  have hi : i.val<A.rim.size := i.isLt
  have hj' : j≤A.advance (Minimality.FullRim.sector A b i.val) := by simpa only [b,base_step] using hj
  have eq := Minimality.FanAddress.past D A hb full b cap i.val j hi hj'
  have sectorEq : Minimality.FullRim.sector A b i.val=i := base_step D A i
  have addressEq {s : Fin A.rim.size} (hs : s=i) (h : j≤A.advance s) :
      A.ownerAt full s ⟨j,Nat.lt_succ_of_le h⟩=A.ownerAt full i ⟨j,Nat.lt_succ_of_le hj⟩ := by
    subst s
    rfl
  dsimp only at eq
  rw [congrArg (Minimality.FanDomain.steps D A hb full) sectorEq,addressEq sectorEq hj'] at eq
  rw [←pin_val D A hb]
  exact (congrArg Fin.val eq).symm

theorem fixedRows_actual (cap : R≤workingUpper) :
    fixedRows A.rim.size (Minimality.SignedFan.realFan D A hb full) (startPin D A hb)=Minimality.PhysicalFans.rows D A hb full := by
  unfold fixedRows Minimality.PhysicalFans.rows
  apply List.flatMap_congr
  intro i _
  let front (ws : List Nat) : Faces :=
    let addr := fun j => ((startPin D A hb).val +
      (advanceBefore ((Minimality.SignedFan.realFan D A hb full).map List.sum) i.val + advanceBefore ws j))%15
    (⟨addr ws.length,15+(finRotate A.rim.size i).val,15+i.val⟩ : Face) ::
      (List.finRange ws.length).flatMap fun j =>
        (⟨addr j.val,addr (j.val+1),15+i.val⟩ : Face) ::
          (if ws[j]=2 then [⟨addr j.val,(addr j.val+1)%15,(addr j.val+2)%15⟩] else [])
  change front ((Minimality.SignedFan.realFan D A hb full).getD i.val [])=_
  rw [fan_widths]
  let ws := Minimality.FanDomain.steps D A hb full i
  have size : ws.length=A.advance i := List.length_ofFn
  change front ws=_
  dsimp only [front]
  let addr := fun j => ((startPin D A hb).val +
    (advanceBefore ((Minimality.SignedFan.realFan D A hb full).map List.sum) i.val + advanceBefore ws j))%15
  have owner (j : Fin (A.advance i+1)) : addr j.val=(Minimality.NineFans.ownerAt D A hb full i j).val :=
    (owner_prefix D A hb full cap i j.val (by omega)).symm
  have last : addr (A.advance i)=(Minimality.EightOrder.mark D hb A i).val :=
    (owner (Fin.last _)).trans (congrArg (fun x => (finCongr hb x).val) (A.ownerAt_last full i))
  apply congrArg₂ List.cons
  · have head : addr ws.length=(Minimality.EightOrder.mark D hb A i).val := size.symm ▸ last
    exact congrArg (fun x => (⟨x,15+(finRotate A.rim.size i).val,15+i.val⟩ : Face)) head
  · have reindex {n m : ℕ} (h : n=m) : (List.finRange n).map (finCongr h)=List.finRange m := by
      subst m
      simp
    rw [←reindex size,List.flatMap_map]
    apply List.flatMap_congr
    intro j _
    let k := finCongr size j
    have left : addr j.val=(Minimality.NineFans.ownerAt D A hb full i k.castSucc).val := owner k.castSucc
    have right : addr (j.val+1)=(Minimality.NineFans.ownerAt D A hb full i k.succ).val := owner k.succ
    have width : ws[j]=Minimality.NineFans.width D A hb full i k := List.getElem_ofFn _
    change (⟨addr j.val,addr (j.val+1),15+i.val⟩ : Face) ::
      (if ws[j]=2 then [⟨addr j.val,(addr j.val+1)%15,(addr j.val+2)%15⟩] else [])=
      Minimality.PhysicalFans.ordinary D A hb full i k ::
        (if Minimality.NineFans.width D A hb full i k=2 then [Minimality.PhysicalFans.cap D A hb full i k] else [])
    simp only [width,Minimality.PhysicalFans.ordinary,Minimality.PhysicalFans.cap,left,right,finRotate_val,
      Nat.mod_add_mod,Nat.add_assoc]

/-- The same code, in its actual shell numbering, passes all three integer screens. -/
theorem fixed_checks (hm : D.m=26) (cap : R≤workingUpper) :
    let front := fixedRows A.rim.size (Minimality.SignedFan.realFan D A hb full) (startPin D A hb)
    let n := Minimality.SignedFan.realMask D A hb
    Core.Residual.B15Core.admissible A.rim.size front n=true ∧ Core.Residual.B15Core.noSharedChord A.rim.size front n=true ∧
      Core.Residual.B15Core.degreeFilter A.rim.size front n=true := by
  dsimp only
  rw [fixedRows_actual D A hb full cap]
  exact ⟨Core.Residual.B15Core.actual_screen D A hb full cap, Core.Residual.B15Core.actual_chords D A hb full cap hm,
    Core.Residual.B15Core.actual_degrees D A hb full hm⟩

end
end DiskCovering.N26.Lower.B15.K9.Dispatch.Residual.B15NineDispatch
