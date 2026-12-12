module

public import DiskCovering.N29.Lower.B17.Unit22
public import DiskCovering.N29.Lower.B17.SwitchMatrixLDL
meta import DiskCovering.N29.Lower.B17.Unit22
meta import DiskCovering.N29.Lower.B17.SwitchMatrixLDL

@[expose] public section

/-! Bind the checked integers to the same point assignment as the original word
and path charge. Matrices use x0,y0,x1,y1,... with unpermuted physical labels. -/
namespace DiskCovering.N29.Lower.B17.B17Unit22.SwitchMatrix
open Geometry.Basic (cross length length_sq sqNorm vsub)

open scoped BigOperators
open Energy.Graph.JointQuadraticForm

def xx (v : Nat) : Coord := ⟨2*(v%85),by omega⟩
def yy (v : Nat) : Coord := ⟨2*(v%85)+1,by omega⟩

noncomputable def vector (p : Nat → Point) (i : Coord) : ℝ :=
  if i.val%2=0 then (p (i.val/2)).1 else (p (i.val/2)).2

theorem vector_x (p : Nat → Point) {v : Nat} (h : v < 85) :
    vector p (xx v) = (p v).1 := by
  simp [vector,xx,Nat.mod_eq_of_lt h]
theorem vector_y (p : Nat → Point) {v : Nat} (h : v < 85) :
    vector p (yy v) = (p v).2 := by
  have hdiv : (2*v+1)/2 = v := by omega
  have hmod : (2*v+1)%2 = 1 := by omega
  simp [vector,yy,Nat.mod_eq_of_lt h,hdiv,hmod]

def unitVec (a j : Coord) : ℚ := if j=a then 1 else 0
def atom (a b : Coord) : MatrixQ := symOuter (unitVec a) (unitVec b)

def atomExecutable (a b : Coord) : MatrixQ := fun i j =>
  if i = a ∧ j = b then
    if a = b then 1 else 1/2
  else if i = b ∧ j = a then 1/2
  else 0

@[csimp] theorem atom_eq_executable : atom = atomExecutable := by
  funext a b i j
  by_cases ha : a = b
  · subst b
    by_cases hi : i = a <;> by_cases hj : j = a <;>
      norm_num [atom, atomExecutable, symOuter, unitVec, hi, hj]
  · by_cases hi : i = a <;> by_cases hj : j = b <;>
      by_cases hi' : i = b <;> by_cases hj' : j = a <;>
      simp_all [atom, atomExecutable, symOuter, unitVec]

def plus (A B : MatrixQ) : MatrixQ := fun i j => A i j + B i j
def times (q : ℚ) (A : MatrixQ) : MatrixQ := fun i j => q*A i j
def cycle (f : Fin 17 → MatrixQ) : MatrixQ := fun i j => ∑ v, f v i j

@[simp] theorem eval_atom (a b : Coord) (x : Coord → ℝ) :
    qEval (atom a b) x = x a*x b := by
  rw [atom,eval_symOuter]
  simp [Energy.Graph.JointQuadraticForm.dot,unitVec,apply_ite,ite_mul]
@[simp] theorem eval_plus (A B : MatrixQ) (x : Coord → ℝ) :
    qEval (plus A B) x = qEval A x + qEval B x := eval_add A B x
@[simp] theorem eval_times (q : ℚ) (A : MatrixQ) (x : Coord → ℝ) :
    qEval (times q A) x = (q:ℝ)*qEval A x := eval_smul q A x
@[simp] theorem eval_cycle (f : Fin 17 → MatrixQ) (x : Coord → ℝ) :
    qEval (cycle f) x = ∑ v, qEval (f v) x := eval_sum f x

def dotForm (u v : Nat) := plus (atom (xx u) (xx v)) (atom (yy u) (yy v))
def normForm (u : Nat) := dotForm u u
def crossForm (u v : Nat) := plus (atom (xx u) (yy v)) (times (-1) (atom (yy u) (xx v)))

theorem eval_dot (p : Nat → Point) {u v : Nat} (hu : u < 85) (hv : v < 85) :
    qEval (dotForm u v) (vector p) = (p u).1*(p v).1+(p u).2*(p v).2 := by
  simp [dotForm,vector_x p hu,vector_y p hu,vector_x p hv,vector_y p hv]

theorem eval_norm (p : Nat → Point) {v : Nat} (hv : v < 85) :
    qEval (normForm v) (vector p) = sqNorm (p v) := by
  simp [normForm,eval_dot p hv hv,sqNorm,pow_two]

theorem eval_cross (p : Nat → Point) {u v : Nat} (hu : u < 85) (hv : v < 85) :
    qEval (crossForm u v) (vector p) = cross (p u) (p v) := by
  simp [crossForm,vector_x p hu,vector_y p hu,vector_x p hv,vector_y p hv,cross,sub_eq_add_neg]

def rodForm (e : Price) : MatrixQ :=
  times e.weight (plus (plus (normForm e.start) (normForm e.stop))
    (times (-2) (dotForm e.start e.stop)))

def rodsForm : List Price → MatrixQ
  | [] => fun _ _ => 0
  | e :: es => plus (rodForm e) (rodsForm es)

theorem eval_rods (p : Nat → Point) (es : List Price)
    (hr : ∀ e ∈ es, e.start < 85 ∧ e.stop < 85) :
    qEval (rodsForm es) (vector p) = energy p es := by
  induction es with
  | nil => simp [rodsForm,qEval,energy]
  | cons e es ih =>
    obtain ⟨ha,hb⟩ := hr e (by simp)
    have ht := ih (fun a h => hr a (by simp [h]))
    simp only [rodsForm,eval_plus,ht,energy,rodForm,eval_times,eval_norm p ha,
      eval_norm p hb,eval_dot p ha hb,length_sq]
    push_cast
    simp only [sqNorm,vsub]
    ring

def centerForm (w : CenteredForm) : MatrixQ :=
  cycle fun i =>
    let j := (i.val+w.step)%17
    plus (plus (times w.diag (normForm i.val)) (times (2*w.re) (dotForm i.val j)))
      (times (-2*w.im) (crossForm i.val j))

theorem eval_center (w : CenteredForm) (p : Nat → Point) :
    qEval (centerForm w) (vector p) = centered w p := by
  rw [centerForm,eval_cycle,centered]
  apply Finset.sum_congr rfl
  intro i _
  have hi : i.val < 85 := by omega
  have hj : (i.val+w.step)%17 < 85 := by omega
  simp only [eval_plus,eval_times,eval_norm p hi,eval_dot p hi hj,eval_cross p hi hj]
  push_cast
  ring

def areaForm (s : Nat) : MatrixQ :=
  times (1/2) (cycle fun i => crossForm (s+i.val) (s+(i.val+1)%17))

theorem eval_area (p : Nat → Point) {s : Nat} (hs : s ≤ 17) :
    qEval (areaForm s) (vector p) = cycleArea p s := by
  simp only [areaForm,eval_times,eval_cycle,cycleArea,Energy.Analytic.CircleAnchorArea.area]
  push_cast
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  exact eval_cross p (by omega) (by omega)

def lowerForm : MatrixQ := times (lowerArea/17) (cycle fun i => normForm i.val)
def diagForm (pack : Packet) : MatrixQ :=
  cycle fun i => times (pack.diagonal.getD i.val 0) (normForm i.val)

def complete (p : Packet) : MatrixQ :=
  let m (i : Nat) : ℚ := p.multipliers.getD i 0
  plus (plus (plus (plus (plus (plus (plus (plus (rodsForm p.priced)
    (times p.priceScale (centerForm w2)))
    (times (m 0) (plus lowerForm (times (-1) (areaForm 0)))))
    (times (m 1) (areaForm 17)))
    (times (m 2) (centerForm w1)))
    (times (m 3) (centerForm w3)))
    (times (m 4) (centerForm w4)))
    (times (m 5) (plus (normForm 44) (normForm 45))))
    (diagForm p)

def EndpointChecks (pack : Packet) : Prop :=
  (∀ e ∈ pack.priced, e.start < 85 ∧ e.stop < 85) ∧
  (∑ i : Fin 17, pack.diagonal.getD i.val 0) = pack.diagonal.sum

instance (pack : Packet) : Decidable (EndpointChecks pack) := by unfold EndpointChecks; infer_instance

theorem eval_complete (pack : Packet) (hpack : EndpointChecks pack) (p : Nat → Point)
    (hu : ∀ i : Fin 17, sqNorm (p i.val) = 1) :
    qEval (complete pack) (vector p) = jointEnergy pack p := by
  have hn (i : Fin 17) : qEval (normForm i.val) (vector p) = 1 :=
    (eval_norm p (by omega)).trans (hu i)
  have hl : qEval lowerForm (vector p) = (lowerArea : ℝ) := by
    simp [lowerForm,hn]
  have hd : qEval (diagForm pack) (vector p) = (pack.diagonal.sum : ℝ) := by
    simp only [diagForm,eval_cycle,eval_times,hn,mul_one,Rat.cast_intCast]
    exact_mod_cast hpack.2
  simp only [complete,jointEnergy,eval_plus,eval_times,eval_rods p _ hpack.1,eval_center,
    eval_area p (show 0 ≤ 17 by decide),eval_area p (show 17 ≤ 17 by decide),
    eval_norm p (show 44 < 85 by decide),eval_norm p (show 45 < 85 by decide),hl,hd]
  push_cast
  ring

/-- The lower/upper matrix triangles are both checked, including all four real
blocks of the Hermitian lift, directly against the current word-price packet. -/
def boundCheck (pack : Packet) (w : DiskCovering.N29.Lower.B17.B17Unit22.SwitchData.Witness) : Bool :=
  let t := tables w
  decide (EndpointChecks pack ∧ ∀ i j, complete pack i j =
    (hEntry t i j : ℚ)/w.denominator)

theorem bound_group0 : boundCheck group0 DiskCovering.N29.Lower.B17.B17Unit22.SwitchData.group0 = true := by native_decide
theorem bound_group1 : boundCheck group1 DiskCovering.N29.Lower.B17.B17Unit22.SwitchData.group1 = true := by native_decide

theorem nonneg_of_checks (pack : Packet) (w : DiskCovering.N29.Lower.B17.B17Unit22.SwitchData.Witness)
    (hw : check w = true) (hp : boundCheck pack w = true)
    (p : Nat → Point) (hu : ∀ i : Fin 17, sqNorm (p i.val) = 1) :
    0 ≤ jointEnergy pack p := by
  have h : EndpointChecks pack ∧ ∀ i j, complete pack i j = matrix w i j :=
    of_decide_eq_true hp
  rw [← eval_complete pack h.1 p hu, show complete pack = matrix w from funext fun i => funext (h.2 i)]
  exact matrix_nonneg w hw (vector p)

theorem group0_nonneg (p : Nat → Point) (hu : ∀ i : Fin 17, sqNorm (p i.val) = 1) :
    0 ≤ jointEnergy group0 p :=
  nonneg_of_checks _ _ check_group0 bound_group0 p hu

theorem group1_nonneg (p : Nat → Point) (hu : ∀ i : Fin 17, sqNorm (p i.val) = 1) :
    0 ≤ jointEnergy group1 p :=
  nonneg_of_checks _ _ check_group1 bound_group1 p hu

theorem switch_nonneg (pack : Packet) (hp : pack ∈ switchPackets.toList) (p : Nat → Point)
    (hu : ∀ i : Fin 17, sqNorm (p i.val) = 1) : 0 ≤ jointEnergy pack p := by
  have h : pack = group0 ∨ pack = group1 := by simpa [switchPackets] using hp
  rcases h with rfl | rfl
  · exact group0_nonneg p hu
  · exact group1_nonneg p hu

theorem actual_switch_contradiction {p : Nat → Point} {r : ℝ} {pack : Packet} {c : PaidWord}
    (hp : pack ∈ switchPackets.toList) (hc : c ∈ pack.cases) (hr : 0 ≤ r)
    (hu : r ≤ (upperBound : ℝ))
    (actual : ∀ uv ∈ rods faces c.word, length (vsub (p uv.1) (p uv.2)) ≤ r)
    (unit : ∀ i : Fin 17, sqNorm (p i.val) = 1)
    (anchor : (areaFloor : ℝ) ≤ cycleArea p 0)
    (owner : cycleArea p 17 ≤ 39*(ownerFaceArea : ℝ)*upperBound^2)
    (deep : sqNorm (p 44)+sqNorm (p 45) ≤ (deepUnitBudget : ℝ))
    (a2 : centered w2 p ≤ 0) (a1 : centered w1 p ≤ 0)
    (a3 : centered w3 p ≤ 0) (a4 : centered w4 p ≤ 0) : False :=
  switch_contradiction hp hc hr hu actual anchor owner deep a2 a1 a3 a4
    (switch_nonneg pack hp p unit)

end DiskCovering.N29.Lower.B17.B17Unit22.SwitchMatrix
