module

public import DiskCovering.N30.Lower.B17.Unmarked.Model.ZeroFanClosure
public import DiskCovering.N30.Lower.B17.Unmarked.Three.ZeroThreeElevenFront

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Unmarked.Eleven.ZeroElevenFan
open DiskCovering.N30.Lower.B17.Unmarked.Eleven.ZeroElevenBase Model.ZeroBareRows DiskCovering.N30.Lower.B17.Unmarked.ZeroLocal DiskCovering.N30.Lower.B17.Unmarked.ZeroTaxAtlas Rings.RingMesh Leaves.K9.LeafNineTariff
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.Outer.SeventeenProfile DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary

def possible (m : Fin 664) (w : Code 11) :=
  let v:=List.ofFn (advance w)
  if DiskCovering.N30.Lower.B17.Unmarked.ZeroBareChart.Fits 11 v (core m) (eleven m) then
    Model.ZeroFanClosure.possible 11 (source 11 v (core m)) v
  else true

section FastClosure
open DiskCovering.N30.Lower.B17.Unmarked.Model.ZeroFanClosure
open DiskCovering.N30.Lower.B17.Unmarked.Model.ZeroFanWindow
open DiskCovering.N30.Lower.B17.Unmarked.Model.ZeroFanEmbed
open DiskCovering.N30.Lower.B17.Unmarked.Model.ZeroFanFrame
open DiskCovering.N30.Lower.B17.Unmarked.ZeroAngles

def flatVal (t : Array Int) (i j : Fin 17) : Int :=
  t.getD (i.val * 17 + j.val) grid

def flatRelaxGrid (M : Array Int) (k : Fin 17) : Array Int :=
  let kBase := k.val * 17
  Array.ofFn fun idx : Fin 289 =>
    let i := idx.val / 17
    let j := idx.val % 17
    min (M.getD idx.val grid) (M.getD (i * 17 + k.val) grid + M.getD (kBase + j) grid)

def flatCloseGrid (M : Array Int) (ks : List (Fin 17)) : Array Int :=
  ks.foldl flatRelaxGrid M

def basicInit (micro : Array Int) : Array Int :=
  Array.ofFn fun idx : Fin 289 =>
    let i : Fin 17 := ⟨idx.val / 17, by omega⟩
    let j : Fin 17 := ⟨idx.val % 17, by omega⟩
    min (1000 * ZeroAngles.flatGet micro i j)
      (((j - i).val : ℤ) * 69966142 - seam i j * grid)

def basicFlat (S : Source) : Array Int :=
  flatCloseGrid (basicInit (ZeroAngles.closedFlat S.edges)) (List.finRange 17)

def flatCut (t : Array Int) (i j : Fin 17) (v : Int) : Array Int :=
  let jb := j.val * 17
  Array.ofFn fun idx : Fin 289 =>
    let a := idx.val / 17
    let b := idx.val % 17
    min (t.getD idx.val grid) (t.getD (a * 17 + i.val) grid + v + t.getD (jb + b) grid)

def winLowOk (w : Window) : Bool :=
  decide (w.low ≤ (priceTick w : ℚ) / grid)

def workFlat (v : List Nat) (S : Source) (t : Array Int) (job : Window × Axis 11) : Array Int :=
  let w := job.1
  let a := job.2
  if spells v a w then
    let e := pair (first v a) a.back w.h
    let current := flatVal t e.1 e.2 + seam e.1 e.2 * grid
    if decide (current * (w.high.den : Int) ≤ w.high.num * grid) && winLowOk w && fits S v a w then
      flatCut t e.1 e.2 (priceTick w - seam e.1 e.2 * grid)
    else t
  else t

def possibleClosure (S : Source) (v : List Nat) : Bool :=
  let m := (jobs 11).foldl (workFlat v S) (basicFlat S)
  (List.finRange 17).all fun i => decide (0 ≤ flatVal m i i)

private theorem flatVal_ofFn (f : Fin 289 → Int) (i j : Fin 17) :
    flatVal (Array.ofFn f) i j = f ⟨i.val * 17 + j.val, by omega⟩ := by
  have hlt : i.val * 17 + j.val < 289 := by omega
  simp [flatVal, Array.getD, Array.size_ofFn, hlt]

private theorem flatRelaxGrid_eq (M : Array Int) (T : Table)
    (hMT : ∀ i j : Fin 17, flatVal M i j = value T i j) (k : Fin 17) :
    ∀ i j : Fin 17, flatVal (flatRelaxGrid M k) i j =
      value (Exact.Root.IntegerDifferenceClosure.relax grid T k) i j := by
  intro i j
  unfold flatRelaxGrid Exact.Root.IntegerDifferenceClosure.relax value
  rw [flatVal_ofFn, Exact.Root.IntegerDifferenceClosure.matrixOfFn_get]
  have hdiv : (i.val * 17 + j.val) / 17 = i.val := by omega
  have hmod : (i.val * 17 + j.val) % 17 = j.val := by omega
  simp only [hdiv, hmod]
  change min (flatVal M i j) (flatVal M i k + flatVal M k j) =
    min (value T i j) (value T i k + value T k j)
  rw [hMT i j, hMT i k, hMT k j]

private theorem basicFlat_eq (S : Source) :
    ∀ i j : Fin 17, flatVal (basicFlat S) i j = value (basic S) i j := by
  have hinit : ∀ i j : Fin 17,
      flatVal (basicInit (ZeroAngles.closedFlat S.edges)) i j =
      value (Exact.Root.IntegerDifferenceClosure.matrixOfFn fun i j : Fin 17 =>
        min (1000 * Exact.Root.IntegerDifferenceClosure.matrixGet ZeroAngles.scale (ZeroAngles.closed S.edges) i j)
          (((j - i).val : ℤ) * 69966142 - seam i j * grid)) i j := by
    intro i j
    unfold basicInit ZeroAngles.closed
    rw [flatVal_ofFn]
    unfold value
    rw [Exact.Root.IntegerDifferenceClosure.matrixOfFn_get, Exact.Root.IntegerDifferenceClosure.matrixOfFn_get]
    have hdiv : (i.val * 17 + j.val) / 17 = i.val := by omega
    have hmod : (i.val * 17 + j.val) % 17 = j.val := by omega
    have hfi : (⟨(i.val * 17 + j.val) / 17, by omega⟩ : Fin 17) = i := Fin.ext hdiv
    have hfj : (⟨(i.val * 17 + j.val) % 17, by omega⟩ : Fin 17) = j := Fin.ext hmod
    dsimp only
    generalize ZeroAngles.closedFlat S.edges = micro
    rw [hfi, hfj]
  suffices h : ∀ (ks : List (Fin 17)) (M : Array Int) (T : Table),
      (∀ i j : Fin 17, flatVal M i j = value T i j) →
      ∀ i j : Fin 17, flatVal (flatCloseGrid M ks) i j =
        value (ks.foldl (Exact.Root.IntegerDifferenceClosure.relax grid) T) i j by
    intro i j
    unfold basicFlat basic Exact.Root.IntegerDifferenceClosure.closeFrom
    dsimp only
    exact h (List.finRange 17) _ _ hinit i j
  intro ks
  induction ks with
  | nil => intro M T hMT i j; exact hMT i j
  | cons k ks ih =>
    intro M T hMT i j
    unfold flatCloseGrid
    rw [List.foldl_cons, List.foldl_cons]
    exact ih (flatRelaxGrid M k) (Exact.Root.IntegerDifferenceClosure.relax grid T k)
      (flatRelaxGrid_eq M T hMT k) i j

private theorem rat_div_grid_le_iff (c : Int) (q : ℚ) :
    (c : ℚ) / (grid : ℚ) ≤ q ↔ c * (q.den : Int) ≤ q.num * grid := by
  have hg : (0 : ℚ) < (grid : ℚ) := by norm_num [grid]
  have hd : (0 : ℚ) < (q.den : ℚ) := by exact_mod_cast q.pos
  conv_lhs => rhs; rw [← q.num_div_den]
  rw [div_le_div_iff₀ hg hd]
  norm_cast

private theorem workFlat_eq (v : List Nat) (S : Source) (M : Array Int) (T : Table)
    (hMT : ∀ i j : Fin 17, flatVal M i j = value T i j) (job : Window × Axis 11) :
    ∀ i j : Fin 17, flatVal (workFlat v S M job) i j = value (work v S T job) i j := by
  intro i j
  unfold workFlat work
  dsimp only
  have hcur : flatVal M (pair (first v job.2) job.2.back job.1.h).1 (pair (first v job.2) job.2.back job.1.h).2 +
      seam (pair (first v job.2) job.2.back job.1.h).1 (pair (first v job.2) job.2.back job.1.h).2 * grid =
      value T (pair (first v job.2) job.2.back job.1.h).1 (pair (first v job.2) job.2.back job.1.h).2 +
      seam (pair (first v job.2) job.2.back job.1.h).1 (pair (first v job.2) job.2.back job.1.h).2 * grid := by
    rw [hMT]
  rw [hcur]
  set cur := value T (pair (first v job.2) job.2.back job.1.h).1 (pair (first v job.2) job.2.back job.1.h).2 +
      seam (pair (first v job.2) job.2.back job.1.h).1 (pair (first v job.2) job.2.back job.1.h).2 * grid
  have hq : (decide (cur * (job.1.high.den : Int) ≤ job.1.high.num * grid) && winLowOk job.1) =
      decide ((cur : ℚ) / grid ≤ job.1.high ∧ job.1.low ≤ (priceTick job.1 : ℚ) / grid) := by
    unfold winLowOk
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true, decide_eq_true_eq, rat_div_grid_le_iff]
  by_cases hsp : spells v job.2 job.1 = true
  · simp only [hsp, ite_true, Bool.true_and]
    rw [← hq]
    by_cases hcond : (decide (cur * (job.1.high.den : Int) ≤ job.1.high.num * grid) && winLowOk job.1 &&
        fits S v job.2 job.1) = true
    · simp only [hcond, ite_true]
      unfold flatCut cut value
      rw [flatVal_ofFn, Exact.Root.IntegerDifferenceClosure.matrixOfFn_get]
      have hdiv : (i.val * 17 + j.val) / 17 = i.val := by omega
      have hmod : (i.val * 17 + j.val) % 17 = j.val := by omega
      simp only [hdiv, hmod]
      change min (flatVal M i j) (flatVal M i _ + _ + flatVal M _ j) =
        min (value T i j) (value T i _ + _ + value T _ j)
      rw [hMT i j, hMT i _, hMT _ j]
    · have hcond' : (decide (cur * (job.1.high.den : Int) ≤ job.1.high.num * grid) && winLowOk job.1 &&
          fits S v job.2 job.1) = false := by
        cases h : (decide (cur * (job.1.high.den : Int) ≤ job.1.high.num * grid) && winLowOk job.1 &&
            fits S v job.2 job.1) <;> simp_all
      simp only [hcond']
      exact hMT i j
  · have hsp' : spells v job.2 job.1 = false := by
      cases h : spells v job.2 job.1 <;> simp_all
    simp only [hsp', Bool.false_and]
    exact hMT i j

theorem possibleClosure_eq (S : Source) (v : List Nat) :
    possibleClosure S v = Model.ZeroFanClosure.possible 11 S v := by
  suffices h : ∀ (js : List (Window × Axis 11)) (M : Array Int) (T : Table),
      (∀ i j : Fin 17, flatVal M i j = value T i j) →
      ∀ i j : Fin 17, flatVal (js.foldl (workFlat v S) M) i j = value (js.foldl (work v S) T) i j by
    have hfin := h (jobs 11) (basicFlat S) (basic S) (basicFlat_eq S)
    unfold possibleClosure Model.ZeroFanClosure.possible Model.ZeroFanClosure.table
    exact congrArg (List.all (List.finRange 17)) (funext fun i =>
      decide_eq_decide.mpr (by rw [hfin i i]))
  intro js
  induction js with
  | nil => intro M T hMT i j; exact hMT i j
  | cons job js ih =>
    intro M T hMT i j
    simp only [List.foldl_cons]
    exact ih (workFlat v S M job) (work v S T job) (workFlat_eq v S M T hMT job) i j

def possibleWith (coreM : List Triangle) (fs : Cells) (w : Code 11) : Bool :=
  let v := List.ofFn (advance w)
  if possibleClosure (source 11 v coreM) v then true
  else !decide (DiskCovering.N30.Lower.B17.Unmarked.ZeroBareChart.Fits 11 v coreM fs)

theorem possibleWith_eq (m : Fin 664) (w : Code 11) :
    possibleWith (core m) (eleven m) w = possible m w := by
  unfold possibleWith possible
  dsimp only
  rw [possibleClosure_eq]
  by_cases hfit : DiskCovering.N30.Lower.B17.Unmarked.ZeroBareChart.Fits 11 (List.ofFn (advance w)) (core m) (eleven m)
  · simp only [hfit, decide_true, Bool.not_true, ↓reduceIte]
    cases Model.ZeroFanClosure.possible 11 (source 11 (List.ofFn (advance w)) (core m)) (List.ofFn (advance w)) <;> rfl
  · simp only [hfit, decide_false, Bool.not_false, ↓reduceIte]
    cases Model.ZeroFanClosure.possible 11 (source 11 (List.ofFn (advance w)) (core m)) (List.ofFn (advance w)) <;> rfl

def possibleFast (m : Fin 664) (w : Code 11) : Bool :=
  possibleWith (core m) (eleven m) w

@[csimp] theorem possible_eq_fast : possible = possibleFast := by
  funext m w
  exact (possibleWith_eq m w).symm

end FastClosure

theorem word_roundtrip {k : Nat} [NeZero k] (w : Code k) (no:w.ear=Option.none):
    code (u k (List.ofFn (advance w)))=w:=by
  cases w with
  | mk step flag=>
    change flag=Option.none at no
    subst flag
    dsimp only [DiskCovering.N30.Lower.B17.Unmarked.ZeroLocal.code,u]
    congr 1
    funext i;apply Fin.ext
    simp [advance,List.getD_eq_getElem?_getD,i.isLt]

noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
variable (hk : P.size=11) (hb : M.diagram.B=17) (whole : originalBlock M.root=Q M.diagram)
local notation "D" => M.diagram

include hb in
theorem physical {m : Fin 664} {p : Motion 11} {w : Code 11} {inside : Fin 13→Fin M.diagram.m}
    (N : DiskCovering.N30.Lower.B17.Unmarked.ZeroTaxPhysical.Network M P hk p (eleven m) inside) (H:Synchronized M P hk p whole w)
    (none : ears D=0) : possible m w=true:=by
  unfold possible;dsimp only
  split
  next good=>
    have missing:w.ear=Option.none:=by have h:=H.flag;cases e:w.ear <;> simp_all
    have mesh:=Rings.RingMesh.mesh M P hk hb p whole H (by omega)
    let v:=List.ofFn (advance w)
    have net:Mesh M P hk hb p (code (u 11 v)):=(word_roundtrip w missing).symm ▸ mesh
    exact Model.ZeroFanClosure.necessary D hb (DiskCovering.N30.Lower.B17.Unmarked.ZeroBareChart.chart M P hk hb p N good net (by decide)) v
      (Leaves.K9.LeafNineArea.original_radius M)
  next _=>rfl

end
end DiskCovering.N30.Lower.B17.Unmarked.Eleven.ZeroElevenFan
