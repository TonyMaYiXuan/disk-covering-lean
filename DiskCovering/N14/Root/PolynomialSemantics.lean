module

public import DiskCovering.N14.Root.Definition
public import DiskCovering.Exact.Root.PolynomialListCertificate

@[expose] public section

/-! A division-free polynomial program and its real interpretation. The
certificate contains ordinary rational quotient polynomials. Neither an
algebraic-number field nor irreducibility is required. -/
namespace DiskCovering.N14.Root.PolynomialSemantics


@[simp] theorem evaluate_nil (x : ℝ) : evaluate [] x = 0 := rfl
@[simp] theorem evaluate_cons (c : ℚ) (cs : List ℚ) (x : ℝ) :
    evaluate (c :: cs) x = (c : ℝ) + x * evaluate cs x := rfl

@[simp] theorem evaluate_add (a b : List ℚ) (x : ℝ) :
    evaluate (DiskCovering.PolynomialListCertificate.add a b) x = evaluate a x + evaluate b x := by
  induction a generalizing b with
  | nil => simp [DiskCovering.PolynomialListCertificate.add]
  | cons c a ih =>
    cases b with
    | nil => simp [DiskCovering.PolynomialListCertificate.add]
    | cons d b =>
      simp only [DiskCovering.PolynomialListCertificate.add, evaluate_cons, ih, Rat.cast_add]
      ring

@[simp] theorem evaluate_scale (c : ℚ) (a : List ℚ) (x : ℝ) :
    evaluate (DiskCovering.PolynomialListCertificate.scale c a) x = (c : ℝ) * evaluate a x := by
  induction a with
  | nil => simp [DiskCovering.PolynomialListCertificate.scale]
  | cons d a ih =>
    simp only [DiskCovering.PolynomialListCertificate.scale, evaluate_cons, ih, Rat.cast_mul]
    ring

@[simp] theorem evaluate_mul (a b : List ℚ) (x : ℝ) :
    evaluate (DiskCovering.PolynomialListCertificate.mul a b) x = evaluate a x * evaluate b x := by
  induction a with
  | nil => simp [DiskCovering.PolynomialListCertificate.mul]
  | cons c a ih =>
    simp only [DiskCovering.PolynomialListCertificate.mul, evaluate_add, evaluate_scale, evaluate_cons, ih, Rat.cast_zero]
    ring

theorem evaluate_append_zeros (a : List ℚ) (n : ℕ) (x : ℝ) :
    evaluate (a ++ List.replicate n 0) x = evaluate a x := by
  induction a with
  | nil =>
    induction n with
    | zero => rfl
    | succ n ih =>
        change evaluate (List.replicate n 0) x = 0 at ih
        change evaluate (List.replicate (n+1) 0) x = 0
        rw [List.replicate_succ, evaluate_cons, ih]
        norm_num
  | cons c a ih => simp only [List.cons_append, evaluate_cons, ih]

theorem coeffEq_evaluate {a b : List ℚ} (h : DiskCovering.PolynomialListCertificate.coeffEq a b = true) (x : ℝ) :
    evaluate a x = evaluate b x := by
  have he : a ++ List.replicate b.length 0 = b ++ List.replicate a.length 0 := by
    exact of_decide_eq_true h
  have hv := congrArg (fun cs => evaluate cs x) he
  simpa only [evaluate_append_zeros] using hv

inductive Expr where
  | atom (coefficients : List ℚ)
  | const (value : ℚ)
  | add (left right : Expr)
  | neg (value : Expr)
  | mul (left right : Expr)
  deriving Repr

instance : Add Expr := ⟨Expr.add⟩
instance : Neg Expr := ⟨Expr.neg⟩
instance : Sub Expr := ⟨fun a b => Expr.add a (Expr.neg b)⟩
instance : Mul Expr := ⟨Expr.mul⟩
instance (n : ℕ) : OfNat Expr n := ⟨Expr.const (n : ℚ)⟩

def Expr.coefficients : Expr → List ℚ
  | .atom p => p
  | .const q => [q]
  | .add a b => DiskCovering.PolynomialListCertificate.add a.coefficients b.coefficients
  | .neg a => DiskCovering.PolynomialListCertificate.scale (-1) a.coefficients
  | .mul a b => DiskCovering.PolynomialListCertificate.mul a.coefficients b.coefficients

noncomputable def Expr.eval (x : ℝ) : Expr → ℝ
  | .atom p => evaluate p x
  | .const q => (q : ℝ)
  | .add a b => a.eval x + b.eval x
  | .neg a => -a.eval x
  | .mul a b => a.eval x * b.eval x

@[simp] theorem Expr.eval_add (a b : Expr) (x : ℝ) :
    (a+b).eval x = a.eval x+b.eval x := rfl
@[simp] theorem Expr.eval_neg (a : Expr) (x : ℝ) :
    (-a).eval x = -a.eval x := rfl
@[simp] theorem Expr.eval_sub (a b : Expr) (x : ℝ) :
    (a-b).eval x = a.eval x-b.eval x := by
  change a.eval x + -b.eval x = _
  rw [sub_eq_add_neg]
@[simp] theorem Expr.eval_mul (a b : Expr) (x : ℝ) :
    (a*b).eval x = a.eval x*b.eval x := rfl

@[simp] theorem Expr.coefficients_sound (e : Expr) (x : ℝ) :
    evaluate e.coefficients x = e.eval x := by
  induction e with
  | atom p => rfl
  | const q => simp [Expr.coefficients, Expr.eval]
  | add a b ha hb => simp only [Expr.coefficients, evaluate_add, ha, hb, Expr.eval]
  | neg a ha => simp [Expr.coefficients, evaluate_scale, ha, Expr.eval]
  | mul a b ha hb => simp only [Expr.coefficients, evaluate_mul, ha, hb, Expr.eval]

/-- Every row is checked, and both lists must end together. -/
def checkIdentities (modulus : List ℚ) : List Expr → List (List ℚ) → Bool
  | [], [] => true
  | e :: es, q :: qs =>
    DiskCovering.PolynomialListCertificate.coeffEq e.coefficients (DiskCovering.PolynomialListCertificate.mul modulus q) && checkIdentities modulus es qs
  | _, _ => false

theorem checkIdentities_sound {modulus : List ℚ} {x : ℝ}
    (hroot : evaluate modulus x = 0) (expressions : List Expr) (quotients : List (List ℚ))
    (checked : checkIdentities modulus expressions quotients = true) :
    ∀ e ∈ expressions, e.eval x = 0 := by
  induction expressions generalizing quotients with
  | nil => simp
  | cons e es ih =>
    cases quotients with
    | nil => simp [checkIdentities] at checked
    | cons q qs =>
      have hcheck : DiskCovering.PolynomialListCertificate.coeffEq e.coefficients (DiskCovering.PolynomialListCertificate.mul modulus q) = true ∧
          checkIdentities modulus es qs = true := by
        simpa only [checkIdentities, Bool.and_eq_true] using checked
      have he := coeffEq_evaluate hcheck.1 x
      simp only [Expr.coefficients_sound, evaluate_mul, hroot, zero_mul] at he
      intro f hf
      rcases List.mem_cons.mp hf with hfe | hfs
      · simpa only [hfe] using he
      · exact ih qs hcheck.2 f hfs

end DiskCovering.N14.Root.PolynomialSemantics
