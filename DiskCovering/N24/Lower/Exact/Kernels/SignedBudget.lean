module

public import DiskCovering.N24.Lower.Exact.Kernels.OriginalRods
public import DiskCovering.Energy.Schur.SharedSchurKernel
public import DiskCovering.Exact.Certificate.IndexedListBlocks
public import DiskCovering.Exact.Certificate.DecodedBlocks
public import DiskCovering.Exact.Certificate.FinsetCheck

@[expose] public section

namespace DiskCovering.N24.Lower.Exact.Kernels.SignedBudget
open DiskCovering.Geometry.Basic (cross dot sqNorm)
open Energy.Schur.Exact.HermitianSchur

structure Group (n : ℕ) where
  witness : Fin n
  prices : List (Fin n × ℚ)

structure Span (n : ℕ) where
  left : Fin n
  right : Fin n
  cosCoeff : ℚ
  sinCoeff : ℚ
  lower : ℚ
  price : ℚ

structure Stress (n : ℕ) where
  rods : List (Group n)
  units : List (Fin n × ℚ)
  inner : List (Fin n × ℚ)
  spans : List (Span n)
  polygon : List (Fin n × Fin n)

def Group.terms {n : ℕ} (g : Group n) : Terms n :=
  g.prices.map fun ⟨i,p⟩ => (p, .rod g.witness i)

def unitTerms {n : ℕ} (xs : List (Fin n × ℚ)) : Terms n :=
  xs.map fun ⟨i,p⟩ => (p, .norm i)

/-- Polarization expresses a dot product using only the original three
atom kinds; no Cartesian Gram matrix is stored. -/
def Span.terms {n : ℕ} (s : Span n) : Terms n :=
  let a := -s.price*s.cosCoeff/2
  [(a, .norm s.left),(a, .norm s.right),(-a, .rod s.left s.right),
    (-s.price*s.sinCoeff, .cross s.left s.right)]

def negEdge {n : ℕ} (e : Fin n × Fin n) : Terms n :=
  [(-1/2, .cross e.1 e.2),(-1/5, .rod e.1 e.2)]

def Stress.terms {n : ℕ} (c : Stress n) : Terms n :=
  c.rods.flatMap Group.terms ++ unitTerms c.units ++ unitTerms c.inner ++
    c.spans.flatMap Span.terms ++ c.polygon.flatMap negEdge

def Stress.cost {n : ℕ} (c : Stress n) (u : ℚ) : ℚ :=
  ((c.rods.map (fun g => totalPrice g.prices)).sum + totalPrice c.inner) * u^2 +
    totalPrice c.units - (c.spans.map (fun s => s.price*s.lower)).sum

def Stress.check {n : ℕ} (c : Stress n) (u floor : ℚ) : Bool :=
  (((c.rods.all (fun g => decide (0 ≤ totalPrice g.prices)) &&
     c.inner.all (fun e => decide (0 ≤ e.2))) &&
     c.spans.all (fun s => decide (0 ≤ s.price))) &&
     decide (c.cost u < floor)) && Energy.Schur.Exact.HermitianSchur.check c.terms

noncomputable section

def edgeEnergy {n : ℕ} (z : Fin n → Point) (e : Fin n × Fin n) : ℝ :=
  cross (z e.1) (z e.2)/2 + sqDist (z e.1) (z e.2)/5

def projection {n : ℕ} (z : Fin n → Point) (s : Span n) : ℝ :=
  (s.cosCoeff:ℝ)*dot (z s.left) (z s.right) + (s.sinCoeff:ℝ)*cross (z s.left) (z s.right)

theorem eval_append {n : ℕ} (z : Fin n → Point) (a b : Terms n) :
    eval z (a++b) = eval z a + eval z b :=
  Energy.Schur.SharedSchurKernel.eval_append z a b

theorem eval_flat {α : Type*} {n : ℕ} (z : Fin n → Point) (f : α → Terms n) (xs : List α) :
    eval z (xs.flatMap f) = (xs.map (fun x => eval z (f x))).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]

theorem group_eval {n : ℕ} (z : Fin n → Point) (g : Group n) :
    eval z g.terms = rodPrice z (z g.witness) g.prices := by
  rcases g with ⟨w,xs⟩
  induction xs with
  | nil => rfl
  | cons x xs ih => rcases x with ⟨i,p⟩; simp_all [Group.terms,eval,Energy.Schur.Exact.HermitianSchur.Atom.eval,rodPrice]

theorem eval_span {n : ℕ} (z : Fin n → Point) (s : Span n) :
    eval z s.terms = -(s.price:ℝ)*projection z s := by
  simp [Span.terms,eval,Energy.Schur.Exact.HermitianSchur.Atom.eval,projection,sqNorm,sqDist,dot]
  ring

theorem eval_negEdge {n : ℕ} (z : Fin n → Point) (e : Fin n × Fin n) :
    eval z (negEdge e) = -edgeEnergy z e := by
  simp [negEdge,eval,Energy.Schur.Exact.HermitianSchur.Atom.eval,edgeEnergy]
  ring

theorem sum_prices {α : Type*} (xs : List (α × ℚ)) :
    (totalPrice xs : ℝ) = (xs.map (fun p => (p.2:ℝ))).sum := by
  induction xs with
  | nil => simp [totalPrice]
  | cons p xs ih => rcases p with ⟨i,w⟩; simp [totalPrice,ih]

theorem unit_budget {n : ℕ} (z : Fin n → Point) (xs : List (Fin n × ℚ)) (cap : ℝ)
    (h : ∀ e ∈ xs, (e.2:ℝ)*sqNorm (z e.1) ≤ (e.2:ℝ)*cap) :
    eval z (unitTerms xs) ≤ (totalPrice xs : ℝ)*cap := by
  induction xs with
  | nil => simp [unitTerms,eval,totalPrice]
  | cons p xs ih =>
    rcases p with ⟨j,w⟩
    have hh := h (j,w) (by simp)
    have ht := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    simp only [unitTerms,List.map_cons,eval,Energy.Schur.Exact.HermitianSchur.Atom.eval,totalPrice,Rat.cast_add,add_mul]
    exact add_le_add hh ht

theorem sum_bound {α : Type*} (xs : List α) (f g : α → ℝ)
    (h : ∀ x ∈ xs, f x ≤ g x) : (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact add_le_add (h x (by simp)) (ih (fun y hy => h y (List.mem_cons_of_mem _ hy)))

private theorem castSumMul {α : Type*} (xs : List α) (p : α → ℚ) (m : ℝ) :
    (xs.map (fun i => (p i : ℝ)*m)).sum = ((xs.map p).sum:ℝ)*m := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih,add_mul]

theorem physical_budget {n : ℕ} (c : Stress n) {u : ℚ}
    (hp : ∀ g ∈ c.rods, 0 ≤ totalPrice g.prices)
    (hi : ∀ e ∈ c.inner, 0 ≤ e.2) (hs : ∀ s ∈ c.spans, 0 ≤ s.price)
    (z : Fin n → Point)
    (hgroup : ∀ g ∈ c.rods, ∃ r : ℝ, r ≤ (u:ℝ)^2 ∧
      ∀ i p, (i,p) ∈ g.prices → sqDist (z g.witness) (z i) = r)
    (hunit : ∀ e ∈ c.units, sqNorm (z e.1) = 1)
    (hinner : ∀ e ∈ c.inner, sqNorm (z e.1) ≤ (u:ℝ)^2)
    (hspan : ∀ s ∈ c.spans, (s.lower:ℝ) ≤ projection z s)
    : eval z c.terms + (c.polygon.map (edgeEnergy z)).sum ≤ (c.cost u:ℝ) := by
  have groups := sum_bound c.rods (fun g => eval z g.terms)
    (fun g => (totalPrice g.prices:ℝ)*(u:ℝ)^2) (by
      intro g hg
      obtain ⟨r,hr,he⟩ := hgroup g hg
      rw [group_eval,rodPrice_eq _ _ r _ he]
      exact mul_le_mul_of_nonneg_left hr (by exact_mod_cast hp g hg))
  rw [castSumMul] at groups
  have units := unit_budget z c.units 1 (by intro e he; rw [hunit e he])
  have inner := unit_budget z c.inner ((u:ℝ)^2) (by
    intro e he
    exact mul_le_mul_of_nonneg_left (hinner e he) (by exact_mod_cast hi e he))
  have spans := sum_bound c.spans (fun s => eval z s.terms)
    (fun s => ((s.price*s.lower:ℚ):ℝ)*(-1)) (by
      intro s h
      rw [eval_span]
      push_cast
      nlinarith [mul_le_mul_of_nonneg_left (hspan s h) (show (0:ℝ) ≤ s.price by exact_mod_cast hs s h)])
  rw [castSumMul] at spans
  have hneg : (c.polygon.map (fun e => eval z (negEdge e))).sum =
      -(c.polygon.map (edgeEnergy z)).sum := by
    induction c.polygon with
    | nil => simp
    | cons e tail ih =>
      simp only [List.map_cons, List.sum_cons, eval_negEdge] at ih ⊢
      linarith only [ih]
  simp only [Stress.terms,eval_append,eval_flat,hneg,Stress.cost]
  push_cast at groups units inner spans ⊢
  linarith only [groups, units, inner, spans]

theorem sound {n : ℕ} (c : Stress n) {u floor : ℚ} (hc : c.check u floor = true)
    (z : Fin n → Point)
    (hgroup : ∀ g ∈ c.rods, ∃ r : ℝ, r ≤ (u:ℝ)^2 ∧
      ∀ i p, (i,p) ∈ g.prices → sqDist (z g.witness) (z i) = r)
    (hunit : ∀ e ∈ c.units, sqNorm (z e.1) = 1)
    (hinner : ∀ e ∈ c.inner, sqNorm (z e.1) ≤ (u:ℝ)^2)
    (hspan : ∀ s ∈ c.spans, (s.lower:ℝ) ≤ projection z s)
    (hfloor : (floor:ℝ) ≤ (c.polygon.map (edgeEnergy z)).sum) : False := by
  simp only [Stress.check,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨hp,hi⟩,hs⟩,hcost⟩,hschur⟩ := hc
  exact schur_refutes c.terms z hschur (physical_budget c hp hi hs z hgroup hunit hinner hspan)
    hfloor (by exact_mod_cast hcost)

end
end DiskCovering.N24.Lower.Exact.Kernels.SignedBudget
