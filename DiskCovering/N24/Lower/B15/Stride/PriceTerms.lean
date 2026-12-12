module

public import DiskCovering.N24.Lower.B15.Stride.Support
public import DiskCovering.N24.Lower.B15.Stride.Coefficients
public import DiskCovering.N24.Lower.B15.Stride.ActualFrame
public import DiskCovering.Energy.Graph.RationalGramRemainder
public import DiskCovering.Energy.Schur.HermitianSchur

@[expose] public section

namespace DiskCovering.N24.Lower.B15.Stride.RadialCost
open DiskCovering.N24.Lower.B15.Stride.Cells
open scoped BigOperators
abbrev Port (c : Cell) := Fin (m c)
abbrev cosUnit : Int := 10^9
abbrev matrixScale : Int := (DiskCovering.N24.Lower.B15.Circle.massScale:ℤ)*cosUnit

def lft (c : Cell) (p : Pair) := pairIndex c (ends (cellModel c) p).1
def rgt (c : Cell) (p : Pair) := pairIndex c (ends (cellModel c) p).2
def weight (c : Cell) (p : Pair) : ℚ := (stiffness (cellModel c) p:ℚ)/DiskCovering.N24.Lower.B15.Circle.massScale
def expanded (c : Cell) := cellWord c 3 == 1
def priceDen (c : Cell) := if expanded c then tariff c 0 else tariff c 1
def globalPrice (c : Cell) : ℚ := ((if expanded c then tariff c 1 else tariff c 0):ℚ)/priceDen c
def nu (c : Cell) (i : Port c) : ℚ := if expanded c then (tariff c (2+i.val):ℚ)/priceDen c else 0
def price (c : Cell) (i : Port c) := globalPrice c+(nu c ((finRotate _).symm i)+nu c i)/2
def gapSample (c : Cell) (β : List ℕ) (i : Port c) : ℚ :=
  (β.map (fun h=>vertex c h (i.val+1)-vertex c h i.val)).sum / (degree c:ℚ)
def credit (c : Cell) (β : List ℕ) : ℚ :=
  globalPrice c*(1-(15-(m c:ℚ))*(78888/10^6))+
    ∑ i : Port c,nu c i*(gapSample c β i-((steps c i.val-1:ℕ):ℚ)*(78888/10^6))

theorem prices_nonneg (c : Cell) : 0≤globalPrice c ∧ (∀ i,0≤nu c i) ∧ ∀ i,0≤price c i := by
  have g : 0≤globalPrice c := by unfold globalPrice;positivity
  have u (i) : 0≤nu c i := by unfold nu;split <;> positivity
  exact ⟨g,u,fun i=>add_nonneg g (div_nonneg (add_nonneg (u _) (u _)) (by norm_num))⟩

theorem gap_perm (c : Cell) {u v : List ℕ} (h : u.Perm v) (i : Port c) :
    gapSample c u i=gapSample c v i := by unfold gapSample;rw [(h.map _).sum_eq]
theorem credit_perm (c : Cell) {u v : List ℕ} (h : u.Perm v) : credit c u=credit c v := by
  simp only [credit,gap_perm c h]

noncomputable def quadratic (c : Cell) (β : List ℕ) (r : Port c→ℝ) :=
  ∑ p : Pair,(weight c p:ℝ)*(r (lft c p)^2+r (rgt c p)^2-2*(co c β p:ℝ)*r (lft c p)*r (rgt c p))

def ticks (c : Cell) (β : List ℕ) (p : Pair) : Int :=
  (template c p).values.getD (rank (β.map (classOf c p))) 0

structure QEdge (n : ℕ) where
  i : Fin n
  j : Fin n
  w : Int
  t : Int

def edges (c : Cell) (β : List ℕ) : Vector (QEdge (m c)) 28 := Vector.ofFn (fun p : Pair=>
  QEdge.mk (lft c p) (rgt c p) (stiffness (cellModel c) p) (ticks c β p))

def entry {n : ℕ} (e : QEdge n) (i j : Fin n) :=
  (if i=e.i ∧ j=e.i then e.w*cosUnit else 0)+(if i=e.j ∧ j=e.j then e.w*cosUnit else 0)-
  (if i=e.i ∧ j=e.j then e.w*e.t else 0)-(if i=e.j ∧ j=e.i then e.w*e.t else 0)

def gram {n : ℕ} (es : Vector (QEdge n) 28) (i j : Fin n) := ∑ a : Pair,entry es[a.val] i j

noncomputable def quadraticQ {n : ℕ} (A : Fin n→Fin n→ℤ) (r : Fin n→ℝ) := ∑ i,∑ j,(A i j:ℝ)*r i*r j

private theorem pair_apply {n : ℕ} (e : QEdge n) (v : Fin n→ℝ) :
    (∑ i,∑ j,(entry e i j:ℝ)*v i*v j)=
    (e.w:ℝ)*((cosUnit:ℝ)*v e.i^2+(cosUnit:ℝ)*v e.j^2-2*(e.t:ℝ)*v e.i*v e.j) := by
  classical
  simp only [entry,Int.cast_sub,Int.cast_add,Int.cast_ite,Int.cast_zero,Int.cast_mul,add_mul,sub_mul,
    ite_and,ite_mul,zero_mul,Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_ite_irrel,
    Finset.sum_const_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  ring

theorem quadratic_gram (c : Cell) (β : List ℕ) (r : Port c→ℝ) :
    quadraticQ (gram (edges c β)) r=(matrixScale:ℝ)*quadratic c β r := by
  let es:=edges c β
  have eval : quadraticQ (gram es) r =
      ∑ a : Pair,(es[a.val].w:ℝ)*((cosUnit:ℝ)*r es[a.val].i^2+(cosUnit:ℝ)*r es[a.val].j^2-
        2*(es[a.val].t:ℝ)*r es[a.val].i*r es[a.val].j) := by
    unfold quadraticQ gram
    simp only [Int.cast_sum,Finset.sum_mul]
    conv_lhs => enter [2,i];rw [Finset.sum_comm]
    rw [Finset.sum_comm];simp_rw [pair_apply]
  rw [eval]
  unfold quadratic
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  simp only [es,edges,Vector.getElem_ofFn]
  change (stiffness (cellModel c) p:ℝ)*(cosUnit*r (lft c p)^2+cosUnit*r (rgt c p)^2-
    2*ticks c β p*r (lft c p)*r (rgt c p))=_
  unfold weight co Template.upper ticks
  push_cast
  norm_num [DiskCovering.N24.Lower.B15.Circle.massScale,matrixScale,cosUnit];ring

end DiskCovering.N24.Lower.B15.Stride.RadialCost
