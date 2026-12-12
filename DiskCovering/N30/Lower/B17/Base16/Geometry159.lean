module

public import DiskCovering.N30.Lower.B17.Base16.Geometry158
public import DiskCovering.N30.Lower.B17.Base16.OriginalText

@[expose] public section
section
namespace DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Far
open Root (radius)
open DiskCovering.N30.Lower.B16.LongCells (Anchors MinimumCell)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.FaceStressModel Classification.ShortSeparator Classification.ShortCaps Classification.MinimumStress Classification.MinimumWeights
open B15.PositiveCells DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double Double.Source DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles DiskCovering.Geometry.Rod.FiniteDirectedCycles
open scoped Classical BigOperators
noncomputable section

variable {n : ℕ} {D : RadialStrictVoronoiCover n radius} {a : Fin D.B} {x : Fin D.m} (R : Ring D a x)
local notation "stepsAt" => fun j=>R.count (atSlot R j)
local notation "prefixAt" => walked R

private theorem next_sum (j : ℕ) : prefixAt (j+1)=prefixAt j+stepsAt j:=Finset.sum_range_succ _ _
private theorem rising {i j : ℕ} (h : i≤j) : prefixAt i≤prefixAt j:=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr h) (fun _ _ _=>Nat.zero_le _)
private theorem first_sum : prefixAt 1=3:=by simp [walked,atSlot,R.center]

def atEnds : Prop:=∀i:Fin R.K,i≠R.mark → R.count i=3 → R.base i=path D a 3 ∨ R.base i=path D a 13

theorem prefix_pair (hb : D.B=16) (ends : atEnds R) {j : ℕ} (pos : 0<j) (bound : j<R.K) (three : stepsAt j=3) :
    prefixAt j=3 ∨ prefixAt j=13:=by
  let z : Fin R.K:=⟨0,by omega⟩
  let t : Fin R.K:=⟨j,bound⟩
  have ne : atSlot R j≠R.mark:=by
    intro same
    have equal : rotateAt R.mark t=rotateAt R.mark z:=same
    have eq:=congrArg Fin.val ((rotateAt_bijective R.mark).injective equal)
    change j=0 at eq
    omega
  have next:=rising R (show j+1≤R.K from bound)
  rw [next_sum,all_steps,three] at next
  have ids:=ends (atSlot R j) ne three
  rw [at_base] at ids
  have inj:=path_injOn D a (k:=16) hb.ge (Finset.mem_range.mpr (by omega : prefixAt j<16))
  exact ids.imp (fun eq=>inj (Finset.mem_range.mpr (by decide : 3<16)) eq)
    (fun eq=>inj (Finset.mem_range.mpr (by decide : 13<16)) eq)

def crossed (k total : ℕ) := if k<total then 1 else 0

/-- On an interval traversing at most one possible triple start, the total load is at most twice
the number of slots plus one. The crossing counter changes at most once, including zero slots. -/
theorem single_extra (k b len : ℕ) (peaks : ∀j,b≤j → j<b+len → stepsAt j=3 → prefixAt j=k) :
    prefixAt (b+len)+crossed k (prefixAt b)≤prefixAt b+2*len+crossed k (prefixAt (b+len)):=by
  induction len with
  | zero=>simp
  | succ len ih=>
    have pre:=ih (fun j lo hi=>peaks j lo (by omega))
    have fee:=R.width (atSlot R (b+len))
    have edge:=peaks (b+len) (by omega) (by omega)
    have advance:=next_sum R (b+len)
    simp only [Nat.add_succ,Nat.add_zero] at *
    unfold crossed at *
    split_ifs at * <;> omega

/-- Every further three-face fan is reached along a consecutive chain of zero slots from the
marked fan. After reflection the chain contains at most five vertices, all on the original rim. -/
def zeroArms : Prop:=∀ (j : ℕ),0<j → j<R.K → stepsAt j=3 →
    (prefixAt j=3 ∧ j-1≤5 ∧ ∀h,0<h → h<j → stepsAt h=0) ∨
    (prefixAt j=13 ∧ R.K-(j+1)≤5 ∧ ∀h,j<h → h<R.K → stepsAt h=0)

theorem arms (hb : D.B=16) (ends : atEnds R) : zeroArms R:=by
  intro j pos lt three
  have cut:=prefix_pair R hb ends pos lt three
  have head:=first_sum R
  have all:=all_steps R
  have sizes:=R.size
  have next:=next_sum R j
  rw [three] at next
  rcases cut with start|last
  · have room:=single_extra R 13 (j+1) (R.K-(j+1)) (fun h lo hi t=>by
      have ht : h<R.K:=by omega
      have pair:=prefix_pair R hb ends (j:=h) (by omega) ht t
      have inc:=rising R lo
      omega)
    rw [show j+1+(R.K-(j+1))=R.K by omega,all] at room
    have from_j : prefixAt (j+1)=6:=by omega
    rw [from_j] at room
    norm_num [crossed] at room
    refine Or.inl ⟨start,by omega,?_⟩
    intro h hi end'
    have small:=rising R (show 1≤h from hi)
    have big:=rising R (show h+1≤j from end')
    rw [next_sum] at big
    omega
  · have room:=single_extra R 3 1 (j-1) (fun h lo hi t=>by
      have ht : h<j:=by omega
      have pair:=prefix_pair R hb ends (j:=h) (by omega) (by omega) t
      have inc:=rising R (show h+1≤j from ht)
      rw [next_sum,t] at inc
      omega)
    rw [show 1+(j-1)=j by omega,last,head] at room
    norm_num [crossed] at room
    refine Or.inr ⟨last,by omega,?_⟩
    intro h hi end'
    have small:=rising R (show j+1≤h from hi)
    have big:=rising R (show h+1≤R.K from end')
    rw [next_sum,all] at big
    omega

variable {ρ : ℝ} (M : StrictModel ρ) {w : Leg (Classification.MinimumStress.original M).val→ℝ}

def BoundedArms (w : Leg (Classification.MinimumStress.original M).val→ℝ) : Prop:=∀(C : MinimumCell M w) (h : C.band=.six),C.inside=2 →
  ∃ B f g, ∃ (_F : Double.PairedTen.Six M C h B f g) (R : Ring (Classification.MinimumStress.original M).val ((((Classification.MinimumStress.original M).val).boundary.next) C.first) B.middle),
    DiskCovering.N30.Lower.B17.Base16.B16.LongCells.CapThree.Filling (Classification.MinimumStress.original M).val B 0 ∧ atEnds R ∧ zeroArms R

theorem bounded_arms (hn : M.diagram.m=30) (hB : M.diagram.B=16) (S : DiskCovering.N30.Lower.B16.LongCells.ReactionSum.Gaps M w) (A : Anchors M w) :
    BoundedArms M w:=by
  intro C six two
  obtain ⟨B,f,g,F,R,fill,ends⟩:=near M hn hB S A C six two
  exact ⟨B,f,g,F,R,fill,ends,arms R (M.trace_initial.symm ▸ hB) ends⟩

end
end DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Far
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Walk
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.B17Profile.Outer.SeventeenProfile Classification.EighteenFan.OuterPairs
open Classification.ShortSeparator Classification.ShortCaps Classification.BoundaryFacePrices
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink B15.PositiveCells.ShellFan
open DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles DiskCovering.Geometry.Rod.FiniteDirectedCycles
open scoped Classical BigOperators
noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ)
local notation "D" => M.diagram
variable (P : Data M.diagram.center (originalBlock M.root)) (full : originalBlock M.root=interiorSites M.diagram.center)
variable (Z : DiskCovering.N30.Lower.B17.Base16.B16.OneEarSource.Source M P full)

def shell (k : ℕ) := (finRotate P.size)^[k] Z.root
def advance (k : ℕ) := ∑ j∈Finset.range k,steps M P full (shell M P full Z j)

theorem slot (i : Fin (P.size-1)) : DiskCovering.N30.Lower.B17.Base16.B16.OneEarWords.slot M P full Z i.succ=shell M P full Z (i.val+1) := rfl

/-- A prefix within one shell crosses two original owner edges precisely
at the ear. Every other original SOO port advances one owner. -/
theorem local_offset (i : Fin P.size) (k : ℕ) (fit : k≤width M P full i) :
    offset M P full i k=k+(if i=Z.root ∧ Z.seam.val<k then 1 else 0) := by
  induction k with
  | zero => simp [offset]
  | succ k prev =>
    let j : Fin (width M P full i):=⟨k,by omega⟩
    have step:=next_offset M P full i j
    change offset M P full i (k+1)=offset M P full i k+jump M P full i j at step
    rw [step,prev (by omega)]
    by_cases root : i=Z.root
    · subst i
      by_cases hit : k=Z.seam.val
      · have eq : j=Z.seam:=Fin.ext hit
        rw [eq,Z.skip]
        simp [hit]
      · have ne : (⟨Z.root,j⟩ : Port M P full)≠⟨Z.root,Z.seam⟩ := by
          intro h
          exact hit (congrArg (fun p : Port M P full=>p.2.val) h)
        rw [(Z.ordinary _ _ ne).1]
        by_cases before : Z.seam.val<k
        · simp [before,show Z.seam.val<k+1 by omega]
        · simp [before,show ¬Z.seam.val<k+1 by omega]
    · have ne : (⟨i,j⟩ : Port M P full)≠⟨Z.root,Z.seam⟩:=fun eq=>root (congrArg Sigma.fst eq)
      rw [(Z.ordinary _ _ ne).1]
      simp [root]

private theorem next_start (few : ears D≤1) (i : Fin P.size) :
    first M P (finRotate P.size i)=path D (first M P i) (steps M P full i) := by
  have e:=serial_at M P full few i _ (le_refl (width M P full i))
  change serial M P full i ⟨width M P full i,_⟩=path D (first M P i) (steps M P full i) at e
  rw [last_serial] at e
  change index M P ((finRotate P.size).symm (finRotate P.size i))=_
  rw [Equiv.symm_apply_apply]
  exact e

theorem absolute_start (few : ears D≤1) (k : ℕ) :
    first M P (shell M P full Z k)=path D (first M P Z.root) (advance M P full Z k) := by
  induction k with
  | zero => simp [advance,shell,path]
  | succ k prev =>
    have step : shell M P full Z (k+1)=finRotate P.size (shell M P full Z k) :=
      Function.iterate_succ_apply' _ _ _
    rw [step,next_start M P full few,prev,B15.PositiveCells.ShellFan.path_add M]
    exact congrArg _ (Finset.sum_range_succ (fun j=>steps M P full (shell M P full Z j)) k).symm

def offsetFromEar (k j : ℕ) :=
  let i:=shell M P full Z k
  advance M P full Z k+j+(if i=Z.root ∧ Z.seam.val<j then 1 else 0)+16-Z.seam.val

structure Positions : Prop where
  anchor : DiskCovering.N30.Lower.B17.Base16.B16.OneEarSource.start M P full Z=path D (first M P Z.root) Z.seam.val
  port : ∀ k (j : Fin (width M P full (shell M P full Z k))),
    left M P full (shell M P full Z k) j=path D (DiskCovering.N30.Lower.B17.Base16.B16.OneEarSource.start M P full Z) (offsetFromEar M P full Z k j.val)
  nextShell : ∀ k,first M P (shell M P full Z (k+1))=path D (first M P Z.root) (advance M P full Z (k+1))

theorem positions (hb : M.diagram.B=16) (few : ears D≤1) : Positions M P full Z := by
  have anchor : DiskCovering.N30.Lower.B17.Base16.B16.OneEarSource.start M P full Z=path D (first M P Z.root) Z.seam.val := by
    rw [DiskCovering.N30.Lower.B17.Base16.B16.OneEarSource.start,local_offset M P full Z _ _ Z.seam.isLt.le]
    simp
  refine ⟨anchor,?_,fun k=>absolute_start M P full Z few _⟩
  intro k j
  let i:=shell M P full Z k
  let n:=advance M P full Z k+j.val+(if i=Z.root ∧ Z.seam.val<j.val then 1 else 0)
  have step:=serial_at M P full few i j.val j.isLt.le
  change left M P full i j=path D (first M P i) (offset M P full i j.val) at step
  have absolute : left M P full i j=path D (first M P Z.root) n := by
    rw [step,local_offset M P full Z _ _ j.isLt.le,absolute_start M P full Z few,B15.PositiveCells.ShellFan.path_add M]
    exact congrArg _ (Nat.add_assoc _ _ _).symm
  have place : Z.seam.val+(n+16-Z.seam.val)=n+16 := by
    have sides:=Z.flanks
    have size:=Z.seam.isLt
    rcases sides with x|x|x <;> omega
  have cyc (t : Fin M.diagram.B) : path D t 16=t := by
    apply Fin.ext
    simp only [path,finRotate_iterate_val,←hb,Nat.add_mod_right,Nat.mod_eq_of_lt t.isLt]
  change left M P full i j=path D (DiskCovering.N30.Lower.B17.Base16.B16.OneEarSource.start M P full Z) (n+16-Z.seam.val)
  rw [absolute,anchor,B15.PositiveCells.ShellFan.path_add M,place,←B15.PositiveCells.ShellFan.path_add M _ n 16,cyc]

end
end DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Walk
end
