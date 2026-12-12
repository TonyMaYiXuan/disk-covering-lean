module

public import DiskCovering.N30.Lower.B18.K9.Shell.Long.Data
public import DiskCovering.N30.Lower.B18.K9.Shell.PhaseChart
meta import DiskCovering.N30.Lower.B18.K9.Shell.Long.Data
meta import DiskCovering.N30.Lower.B18.K9.Shell.PhaseChart

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K9.Shell.Long.B18Actual.NineLong
open Root (radius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)

open DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NinePhaseChart Planar.Phases.B18Actual DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.EighteenFan.Dominant.Triangle Classification.B17Profile.Outer.SeventeenProfile

def form (high a b i : Fin 9) : Nat := if i=high then 4 else if i=a ∨ i=b then 1 else 2
def word (high a b : Fin 9) := List.ofFn (form high a b)

def key (w : List Nat) := (w.idxOf 4,w.foldl (fun a n=>5*a+n) 0)
def better (w : List Nat) (p q : Pose) :=
  let k:=key (viewed w p)
  let l:=key (viewed w q)
  if l.1<k.1 ∨ (l.1=k.1 ∧ l.2<k.2) then q else p

def chart (w : List Nat) := poses.foldl (better w) ⟨0,false⟩

def correct (w : List Nat) :=
  let p:=chart w
  let v:=viewed w p
  let i:=selected v
  mounts w p && decide (i<book.size) && PhasePaths.attaches (rows v) (book.getD i default)

private theorem covers : ∀h a b : Fin 9,h≠a → h≠b → a<b → correct (word h a b)=true := by
  native_decide

noncomputable section

private theorem at_word {n : Nat} {V : RadialStrictVoronoiCover n radius} {hb : V.B=18}
    (w : List Nat) (T : DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineSource.Table V hb (rows w)) (hc : correct w = true) : False := by
  let p:=chart w
  let i:=selected (viewed w p)
  rw [correct] at hc
  obtain ⟨left,bond⟩:=Bool.and_eq_true_iff.mp hc
  obtain ⟨mount,size⟩:=Bool.and_eq_true_iff.mp left
  have idx : i<book.size:=of_decide_eq_true size
  obtain ⟨F⟩:=frame w p T mount
  exact PhasePaths.excluded (V:=V) F atlas known book[i] (paid ⟨i,idx⟩)
    (by rw [Array.getD_eq_getD_getElem?,Array.getElem?_eq_getElem idx,Option.getD_some] at bond; exact bond)

theorem at_table {n : Nat} {V : RadialStrictVoronoiCover n radius} {hb : V.B=18} (h a b : Fin 9)
    (ha : h≠a) (hb' : h≠b) (ab : a<b) (T : DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineSource.Table V hb (rows (word h a b))) : False :=
  at_word (word h a b) T (covers h a b ha hb' ab)

variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
    (hk : P.size=9) (whole : originalBlock M.root=interiorSites M.diagram.center) (hb : M.diagram.B=18)

include hb in
/-- A physical uncut equal fan with one four-step receiver, two distinct one-step receivers
and two steps on each other receiver cannot occur, in either cyclic orientation. -/
theorem original (T : Marking M P hk 3 3) (zero : ears M.diagram=0)
    (h a b : Fin 9) (ha : h≠a) (hb' : h≠b) (ab : a<b)
    (observed : ∀i,DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.word T whole i=form h a b i) : False := by
  have few : ears M.diagram≤1:=by omega
  have straight : DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineSource.JumpWord T whole (DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineSource.neutral 0 0):=by
    rcases DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineRing.cut_word whole few with ⟨_,plain⟩|⟨one,_,_⟩
    · intro i j;simpa [DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineSource.neutral] using plain _ j
    · omega
  let A:=DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineSource.original_table T whole hb (by simp [DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineSource.Shape]) few
    (DiskCovering.N30.Lower.B18.K9.Shell.B18Actual.NineSource.neutral 0 0) rfl rfl straight
  have read (i : Fin 9) : widths (word h a b) i=form h a b i:=by
    unfold widths word
    rw [List.getD_eq_getElem _ _ (by simp),List.getElem_ofFn]
  apply at_table h a b ha hb' ab (hb:=hb) (V:=M.diagram)
  simpa only [rows,funext read,funext observed] using A

end
end DiskCovering.N30.Lower.B18.K9.Shell.Long.B18Actual.NineLong
