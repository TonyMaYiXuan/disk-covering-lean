module

public import DiskCovering.N26.Lower.B15.K9.Dispatch.Original
public import DiskCovering.N26.Lower.B15.Core.ShellDegree

@[expose] public section

namespace DiskCovering.N26.Residual.B15NineDispatch

open Classification.ActualCentral UnitDiskVoronoi CentralRootBlock TwoLayerBoundaryCount Minimality
open FiniteDirectedCycles B15Macro FanTopology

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

def startPin : Pin := finCongr hb (FanAddress.first D A (SignedFan.base D A))

private theorem base_step (i : Fin A.rim.size) :
    FullRim.sector A (SignedFan.base D A) i.val=i := by
  apply Fin.ext
  simp only [FullRim.sector,finRotate_iterate_val,SignedFan.base,Nat.zero_add,
    Nat.mod_eq_of_lt i.isLt]

private theorem fan_widths (i : Fin A.rim.size) :
    (SignedFan.realFan D A hb full).getD i.val []=FanDomain.steps D A hb full i := by
  simp [SignedFan.realFan,FanDomain.fans,List.getD,i.isLt,base_step]

private theorem pin_val (m : Nat) :
    (D.boundary.next^[m] (FanAddress.first D A (SignedFan.base D A))).val=
      ((startPin D A hb).val+m)%15 := by
  rw [show D.boundary.next=finRotate D.B by funext i; exact D.boundary.next_eq_finRotate i,finRotate_iterate_val]
  exact congrArg (fun n => ((FanAddress.first D A (SignedFan.base D A)).val+m)%n) hb

private theorem owner_prefix (cap : R≤workingUpper) (i : Fin A.rim.size) (j : Nat) (hj : j≤A.advance i) :
    (NineFans.ownerAt D A hb full i ⟨j,by omega⟩).val =
      ((startPin D A hb).val + (advanceBefore ((SignedFan.realFan D A hb full).map List.sum) i.val +
        advanceBefore (FanDomain.steps D A hb full i) j)) % 15 := by
  let b := SignedFan.base D A
  have hi : i.val<A.rim.size := i.isLt
  have hj' : j≤A.advance (FullRim.sector A b i.val) := by simpa only [b,base_step] using hj
  have eq := FanAddress.past D A hb full b cap i.val j hi hj'
  have sectorEq : FullRim.sector A b i.val=i := base_step D A i
  have addressEq {s : Fin A.rim.size} (hs : s=i) (h : j≤A.advance s) :
      A.ownerAt full s ⟨j,Nat.lt_succ_of_le h⟩=A.ownerAt full i ⟨j,Nat.lt_succ_of_le hj⟩ := by
    subst s
    rfl
  dsimp only at eq
  rw [congrArg (FanDomain.steps D A hb full) sectorEq,addressEq sectorEq hj'] at eq
  rw [←pin_val D A hb]
  exact (congrArg Fin.val eq).symm

theorem fixedRows_actual (cap : R≤workingUpper) :
    fixedRows A.rim.size (SignedFan.realFan D A hb full) (startPin D A hb)=PhysicalFans.rows D A hb full := by
  unfold fixedRows PhysicalFans.rows
  apply List.flatMap_congr
  intro i _
  let front (ws : List Nat) : Faces :=
    let addr := fun j => ((startPin D A hb).val +
      (advanceBefore ((SignedFan.realFan D A hb full).map List.sum) i.val + advanceBefore ws j))%15
    (⟨addr ws.length,15+(finRotate A.rim.size i).val,15+i.val⟩ : Face) ::
      (List.finRange ws.length).flatMap fun j =>
        (⟨addr j.val,addr (j.val+1),15+i.val⟩ : Face) ::
          (if ws[j]=2 then [⟨addr j.val,(addr j.val+1)%15,(addr j.val+2)%15⟩] else [])
  change front ((SignedFan.realFan D A hb full).getD i.val [])=_
  rw [fan_widths]
  let ws := FanDomain.steps D A hb full i
  have size : ws.length=A.advance i := List.length_ofFn
  change front ws=_
  dsimp only [front]
  let addr := fun j => ((startPin D A hb).val +
    (advanceBefore ((SignedFan.realFan D A hb full).map List.sum) i.val + advanceBefore ws j))%15
  have owner (j : Fin (A.advance i+1)) : addr j.val=(NineFans.ownerAt D A hb full i j).val :=
    (owner_prefix D A hb full cap i j.val (by omega)).symm
  have last : addr (A.advance i)=(EightOrder.mark D hb A i).val :=
    (owner (Fin.last _)).trans (congrArg (fun x => (finCongr hb x).val) (A.ownerAt_last full i))
  apply congrArg₂ List.cons
  · have head : addr ws.length=(EightOrder.mark D hb A i).val := size.symm ▸ last
    exact congrArg (fun x => (⟨x,15+(finRotate A.rim.size i).val,15+i.val⟩ : Face)) head
  · have reindex {n m : ℕ} (h : n=m) : (List.finRange n).map (finCongr h)=List.finRange m := by
      subst m
      simp
    rw [←reindex size,List.flatMap_map]
    apply List.flatMap_congr
    intro j _
    let k := finCongr size j
    have left : addr j.val=(NineFans.ownerAt D A hb full i k.castSucc).val := owner k.castSucc
    have right : addr (j.val+1)=(NineFans.ownerAt D A hb full i k.succ).val := owner k.succ
    have width : ws[j]=NineFans.width D A hb full i k := List.getElem_ofFn _
    change (⟨addr j.val,addr (j.val+1),15+i.val⟩ : Face) ::
      (if ws[j]=2 then [⟨addr j.val,(addr j.val+1)%15,(addr j.val+2)%15⟩] else [])=
      PhysicalFans.ordinary D A hb full i k ::
        (if NineFans.width D A hb full i k=2 then [PhysicalFans.cap D A hb full i k] else [])
    simp only [width,PhysicalFans.ordinary,PhysicalFans.cap,left,right,finRotate_val,
      Nat.mod_add_mod,Nat.add_assoc]

/-- The same code, in its actual shell numbering, passes all three integer screens. -/
theorem fixed_checks (hm : D.m=26) (cap : R≤workingUpper) :
    let front := fixedRows A.rim.size (SignedFan.realFan D A hb full) (startPin D A hb)
    let n := SignedFan.realMask D A hb
    B15Core.admissible A.rim.size front n=true ∧ B15Core.noSharedChord A.rim.size front n=true ∧
      B15Core.degreeFilter A.rim.size front n=true := by
  dsimp only
  rw [fixedRows_actual D A hb full cap]
  exact ⟨B15Core.actual_screen D A hb full cap, B15Core.actual_chords D A hb full cap hm,
    B15Core.actual_degrees D A hb full hm⟩

end
end DiskCovering.N26.Residual.B15NineDispatch
