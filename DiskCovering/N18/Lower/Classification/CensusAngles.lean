module

public import DiskCovering.N18.Lower.Classification.NormalForms
public import DiskCovering.N18.Lower.NativeKernel
public import DiskCovering.Exact.Root.IntegerDifferenceBoundsSound
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

@[expose] public section

/-!
Exact short-window angle pruning. Each matrix entry is an integer bound on
`x j - x i`, in units of 1/100000 turn. Matrix updates are evaluated in Lean;
their soundness is proved for arbitrary real angle vectors. Actual four- and
six-rod geometry is required to establish `AngleRealization`.
-/
namespace DiskCovering.N18.Lower.Classification.Census

structure CyclicWindow where
  first : Int
  span : Nat
  cap : Int
  deriving DecidableEq, Repr

structure WindowState where
  position : Nat
  previous : Nat
  first : Nat
  windows : List CyclicWindow
  deriving DecidableEq, Repr

def addCapWindows (s : WindowState) (c : Cap) : WindowState :=
  let step := capWeight c
  let short : List CyclicWindow :=
    if 0 < c.removed then [⟨s.position, step, 19708⟩] else []
  let adjacent : List CyclicWindow :=
    if 0 < s.previous then
      [⟨(s.position : Int) - (s.previous : Int), s.previous + step, 33621⟩]
    else []
  { position := s.position + step
    previous := step
    first := if s.first = 0 then step else s.first
    windows := s.windows ++ short ++ adjacent }

def addFanWindows (s : WindowState) (fan : Fan) : WindowState :=
  let next : WindowState := { s with
    windows := s.windows ++ [⟨s.position, fanWeight fan, 33621⟩] }
  fan.foldl addCapWindows next

def modelWindows (m : NormalForm) : List CyclicWindow :=
  let s := m.fans.foldl addFanWindows ⟨0, 0, 0, []⟩
  s.windows ++ [⟨(m.kernel.branch.B : Int) - (s.previous : Int),
    s.previous + s.first, 33621⟩]

abbrev IntDBM := Exact.Root.IntegerDifferenceBounds.Matrix

def cacheMatrix {n : Nat} (M : IntDBM n) : IntDBM n :=
  Exact.Root.IntegerDifferenceBounds.cache M

theorem cacheMatrix_eq {n : Nat} (M : IntDBM n) : cacheMatrix M = M :=
  Exact.Root.IntegerDifferenceBounds.cache_eq M

abbrev DifferenceEdge := Exact.Root.IntegerDifferenceBounds.Edge

def cyclicIndex (B : Nat) (hB : 0 < B) (z : Int) : Fin B :=
  ⟨(z % (B : Int)).toNat, by
    have hp : (0 : Int) < B := by exact_mod_cast hB
    have hl := Int.emod_lt_of_pos z hp
    have hn := Int.emod_nonneg z (by omega : (B : Int) ≠ 0)
    omega⟩

def windowEdge (B : Nat) (hB : 0 < B) (w : CyclicWindow) : DifferenceEdge B :=
  { source := cyclicIndex B hB (w.first - 1)
    target := cyclicIndex B hB (w.first + (w.span : Int))
    weight := w.cap - (((w.first + (w.span : Int)) / (B : Int)) -
      ((w.first - 1) / (B : Int))) * 100000 }

def baseMatrix (B : Nat) : IntDBM B := fun i j =>
  if i = j then 0 else
    ((min (((j.val + B - i.val) % B) * 9372) 100000 : Nat) : Int) -
      (if j.val < i.val then 100000 else 0 : Int)

def modelEdges (m : NormalForm) (hB : 0 < m.kernel.branch.B) :
    List (DifferenceEdge m.kernel.branch.B) :=
  (modelWindows m).map (windowEdge m.kernel.branch.B hB)

def angularCheck (m : NormalForm) : Bool :=
  if hB : 0 < m.kernel.branch.B then
    match Exact.Root.IntegerDifferenceBounds.close (modelEdges m hB) (cacheMatrix (baseMatrix m.kernel.branch.B)) with
    | none => false
    | some M => (List.finRange m.kernel.branch.B).all fun i => decide (0 ≤ M i i)
  else false

/-- Semantic input to the pruning theorem. These inequalities refer to the
actual ordered anchors: `x` is their angle vector multiplied by 100000.
The geometry proving the four/six-rod window inequalities is separate. -/
structure AngleRealization (m : NormalForm) where
  boundary_pos : 0 < m.kernel.branch.B
  x : Fin m.kernel.branch.B → ℝ
  base : (baseMatrix m.kernel.branch.B).Contains x
  windows : ∀ e ∈ modelEdges m boundary_pos,
    x e.target - x e.source ≤ (e.weight : ℝ)

theorem angularCheck_of_realization {m : NormalForm} (h : AngleRealization m) :
    angularCheck m = true := by
  have hb : (cacheMatrix (baseMatrix m.kernel.branch.B)).Contains h.x := by
    simpa only [cacheMatrix_eq] using h.base
  obtain ⟨last, hlast, hbound⟩ := Exact.Root.IntegerDifferenceBounds.close_preserves
    (modelEdges m h.boundary_pos) _ hb h.windows
  simp only [angularCheck, dite_eq_left h.boundary_pos, hlast]
  apply List.all_eq_true.mpr
  intro i _
  simp only [decide_eq_true_eq]
  have hi := hbound i i
  have hz : (0 : ℝ) ≤ (last i i : ℝ) := by linarith
  exact_mod_cast hz

/-- All bounded cap/fan parameters surviving exact closed angular windows. -/
def angularDomain : List NormalForm := fullDomain.filter angularCheck

theorem admissible_mem_angularDomain {m : NormalForm}
    (h : Admissible m) (angles : AngleRealization m) : m ∈ angularDomain := by
  exact List.mem_filter.mpr ⟨admissible_mem_fullDomain h,
    angularCheck_of_realization angles⟩

private def winToTuple (w : CyclicWindow) : Int × Nat × Int := (w.first, w.span, w.cap)

private theorem foldl_capWeight (fan : Fan) (init : Nat) :
    (fan.map Cap.removed).foldl (fun acc r => acc + (r + 1)) init = init + fanWeight fan := by
  induction fan generalizing init with
  | nil => simp [fanWeight]
  | cons c rest ih =>
      simp only [List.map_cons, List.foldl_cons, ih, fanWeight, List.sum_cons, capWeight]
      omega

private theorem addCapWinNat_eq (s : WindowState) (c : Cap) :
    DiskCovering.N18.Lower.NativeKernel.addCapWinNat s.position s.previous s.first (s.windows.map winToTuple) c.removed =
      let s' := addCapWindows s c
      (s'.position, s'.previous, s'.first, s'.windows.map winToTuple) := by
  simp only [DiskCovering.N18.Lower.NativeKernel.addCapWinNat, addCapWindows, capWeight]
  by_cases hr : 0 < c.removed <;> by_cases hp : 0 < s.previous <;> by_cases hf : s.first = 0 <;>
    simp [hr, hp, hf, List.map_append, winToTuple]

private theorem foldl_addCapWinNat (fan : Fan) (s : WindowState) :
    (fan.map Cap.removed).foldl (fun (p, pr, fi, ws) r => DiskCovering.N18.Lower.NativeKernel.addCapWinNat p pr fi ws r)
      (s.position, s.previous, s.first, s.windows.map winToTuple) =
      let s' := fan.foldl addCapWindows s
      (s'.position, s'.previous, s'.first, s'.windows.map winToTuple) := by
  induction fan generalizing s with
  | nil => rfl
  | cons c rest ih =>
      simp only [List.map_cons, List.foldl_cons]
      rw [addCapWinNat_eq]
      exact ih (addCapWindows s c)

private theorem foldl_addFanWinNat (fans : Fans) (s : WindowState) :
    (fans.map fun f => f.map Cap.removed).foldl DiskCovering.N18.Lower.NativeKernel.addFanWinNat
      (s.position, s.previous, s.first, s.windows.map winToTuple) =
      let s' := fans.foldl addFanWindows s
      (s'.position, s'.previous, s'.first, s'.windows.map winToTuple) := by
  induction fans generalizing s with
  | nil => rfl
  | cons fan rest ih =>
      simp only [List.map_cons, List.foldl_cons, DiskCovering.N18.Lower.NativeKernel.addFanWinNat, foldl_capWeight, Nat.zero_add]
      let next : WindowState := { s with
        windows := s.windows ++ [⟨s.position, fanWeight fan, 33621⟩] }
      have hwin : s.windows.map winToTuple ++ [(Int.ofNat s.position, fanWeight fan, 33621)] =
          next.windows.map winToTuple := by
        simp [next, winToTuple]
      rw [hwin]
      have hcap := foldl_addCapWinNat fan next
      change (fan.map Cap.removed).foldl
        (fun (p, pr, fi, ws) r => DiskCovering.N18.Lower.NativeKernel.addCapWinNat p pr fi ws r)
        (next.position, next.previous, next.first, next.windows.map winToTuple) = _ at hcap
      rw [hcap]
      exact ih (addFanWindows s fan)

theorem modelEdgesNat_eq (m : NormalForm) (hB : 0 < m.kernel.branch.B) :
    DiskCovering.N18.Lower.NativeKernel.modelEdgesNat m.kernel.branch.B (m.fans.map fun f => f.map Cap.removed) =
      (modelEdges m hB).map fun e => (e.source.val, e.target.val, e.weight) := by
  unfold DiskCovering.N18.Lower.NativeKernel.modelEdgesNat modelEdges modelWindows
  have hfold := foldl_addFanWinNat m.fans ⟨0, 0, 0, []⟩
  simp only [List.map_nil] at hfold
  rw [hfold]
  simp only [List.map_map, List.map_append, List.map_cons, List.map_nil, windowEdge, cyclicIndex]
  rfl

theorem baseMatrixNative_eq (B : Nat) :
    DiskCovering.N18.Lower.NativeKernel.baseMatrixNative B = Exact.Root.IntegerDifferenceBounds.ofMatrix (baseMatrix B) := by
  unfold DiskCovering.N18.Lower.NativeKernel.baseMatrixNative Exact.Root.IntegerDifferenceBounds.ofMatrix baseMatrix
  congr 1; funext i; congr 1; funext j
  by_cases hij : i = j
  · subst hij; simp
  · have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
    simp [hij, hne]

theorem stepTableNative_eq {B : Nat} (t : Exact.Root.IntegerDifferenceBounds.Table) (e : DifferenceEdge B) :
    DiskCovering.N18.Lower.NativeKernel.stepTableNative B t e.source.val e.target.val e.weight =
      Exact.Root.IntegerDifferenceBounds.stepTable t e := by
  unfold DiskCovering.N18.Lower.NativeKernel.stepTableNative Exact.Root.IntegerDifferenceBounds.stepTable
  simp only [DiskCovering.N18.Lower.NativeKernel.dbmGet, Exact.Root.IntegerDifferenceBounds.view, Exact.Root.IntegerDifferenceBounds.ofMatrix]
  split_ifs <;> rfl

theorem closeTableNative_eq {B : Nat} (es : List (DifferenceEdge B))
    (t : Exact.Root.IntegerDifferenceBounds.Table) :
    DiskCovering.N18.Lower.NativeKernel.closeTableNative B (es.map fun e => (e.source.val, e.target.val, e.weight)) t =
      Exact.Root.IntegerDifferenceBounds.closeTable es t := by
  induction es generalizing t with
  | nil => rfl
  | cons e rest ih =>
      simp only [List.map_cons, DiskCovering.N18.Lower.NativeKernel.closeTableNative, Exact.Root.IntegerDifferenceBounds.closeTable,
        stepTableNative_eq]
      cases Exact.Root.IntegerDifferenceBounds.stepTable t e with
      | none => rfl
      | some next => exact ih next

private theorem checkDiagNonnegAux_eq {B : Nat} (t : Exact.Root.IntegerDifferenceBounds.Table) :
    ∀ r ≤ B, DiskCovering.N18.Lower.NativeKernel.checkDiagNonnegAux B t r =
      ((List.finRange B).drop (B - r)).all fun i => decide (0 ≤ Exact.Root.IntegerDifferenceBounds.view t i i)
  | 0, _ => by
      have hdrop : (List.finRange B).drop B = [] := List.drop_of_length_le (by simp)
      simp [DiskCovering.N18.Lower.NativeKernel.checkDiagNonnegAux, hdrop]
  | r + 1, hr => by
      have hidx : B - (r + 1) < (List.finRange B).length := by simp; omega
      rw [List.drop_eq_getElem_cons hidx]
      simp only [DiskCovering.N18.Lower.NativeKernel.checkDiagNonnegAux, List.all_cons, List.getElem_finRange,
        DiskCovering.N18.Lower.NativeKernel.dbmGet, Exact.Root.IntegerDifferenceBounds.view]
      congr 1
      have hdrop : B - (r + 1) + 1 = B - r := by omega
      rw [hdrop]
      exact checkDiagNonnegAux_eq t r (by omega)

def angularCheckFast (m : NormalForm) : Bool :=
  DiskCovering.N18.Lower.NativeKernel.angularCheckFansNative m.kernel.branch.B (m.fans.map fun f => f.map Cap.removed)

@[csimp] theorem angularCheck_eq_fast : angularCheck = angularCheckFast := by
  funext m
  unfold angularCheck angularCheckFast DiskCovering.N18.Lower.NativeKernel.angularCheckFansNative
  by_cases hB : 0 < m.kernel.branch.B
  · simp only [hB, ↓reduceDIte, ↓reduceIte]
    rw [modelEdgesNat_eq m hB, baseMatrixNative_eq, closeTableNative_eq]
    rw [cacheMatrix_eq, Exact.Root.IntegerDifferenceBounds.close_eq_fast]
    unfold Exact.Root.IntegerDifferenceBounds.closeFast
    cases hc : Exact.Root.IntegerDifferenceBounds.closeTable (modelEdges m hB)
        (Exact.Root.IntegerDifferenceBounds.ofMatrix (baseMatrix m.kernel.branch.B)) with
    | none => rfl
    | some M =>
        simp only [Option.map_some]
        have h := checkDiagNonnegAux_eq M m.kernel.branch.B (Nat.le_refl _)
        simpa using h.symm
  · simp [hB]

end DiskCovering.N18.Lower.Classification.Census
