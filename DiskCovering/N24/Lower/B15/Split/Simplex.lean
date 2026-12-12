module

public import DiskCovering.N24.Lower.B15.Circle.RadialFrame

@[expose] public section

namespace DiskCovering.N24.Lower.B15.Split
open scoped BigOperators
open DiskCovering.N24.Lower.B15.Circle

abbrev Cell := Port → Port → ℚ

def root : Cell := fun j k => if j=k then 1 else 0
def child (V : Cell) (a b : Port) : Cell :=
  fun j k => if j=a then (V a k+V b k)/2 else V j k

def eval (x : Port → ℝ) (V : Cell) (k : Port) := ∑ j,x j*(V j k:ℝ)

structure Representation (x : Port → ℝ) (V : Cell) where
  y : Port → ℝ
  nonneg : ∀ i,0≤y i
  total : ∑ i,y i=1
  rebuild : ∀ i,x i=eval y V i

theorem root_representation (x : Port → ℝ) (nn : ∀ i,0≤x i) (total : ∑ i,x i=1) :
    Nonempty (Representation x root) :=
  ⟨⟨x,nn,total,by
    classical
    intro i
    unfold eval
    have point (j : Port) : x j * (root j i : ℝ) = if j=i then x j else 0 := by
      by_cases h : j=i <;> simp [root,h]
    simp only [point,Finset.sum_ite_eq',Finset.mem_univ,ite_true]⟩⟩

private def moved (y : Port → ℝ) (a b i : Port) :=
  y i + (if i=a then y a else 0) - (if i=b then y a else 0)

private theorem moved_sum (y f : Port → ℝ) (a b : Port) :
    (∑ i,moved y a b i*f i)=(∑ i,y i*f i)+y a*f a-y a*f b := by
  classical
  simp [moved,sub_mul,add_mul,ite_mul,Finset.sum_add_distrib,Finset.sum_sub_distrib]

theorem smaller {x : Port → ℝ} {V : Cell} (X : Representation x V) (a b : Port)
    (ne : a≠b) (small : X.y a≤X.y b) : Nonempty (Representation x (child V a b)) := by
  classical
  let y:=X.y
  have ya : moved y a b a=2*y a := by simp [moved,ne]; ring
  have nn (i) : 0≤moved y a b i := by
    by_cases ha : i=a
    · subst i; rw [ya]; exact mul_nonneg (by norm_num) (X.nonneg _)
    by_cases hb : i=b
    · subst i; simp [moved,ha,y,small]
    · simpa [moved,ha,hb,y] using X.nonneg i
  have sum : ∑ i,moved y a b i=1 := by
    simpa [X.total,y] using moved_sum y (fun _=>1) a b
  refine ⟨⟨_,nn,sum,?_⟩⟩
  intro k
  rw [X.rebuild]
  change (∑ i,y i*(V i k:ℝ))=∑ i,moved y a b i*(child V a b i k:ℝ)
  let f : Port → ℝ:=fun i=>(V i k:ℝ)
  have point (i : Port) : moved y a b i*(child V a b i k:ℝ) =
      moved y a b i*f i+(if i=a then y a*(f b-f a) else 0) := by
    by_cases eq : i=a
    · subst i; rw [ya]; simp only [child,ite_true,Rat.cast_div,Rat.cast_add,Rat.cast_ofNat,f]; ring
    · simp [eq,child,f]
  simp_rw [point]
  rw [Finset.sum_add_distrib,moved_sum]
  simp only [Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  change _=(∑ i,y i*(V i k:ℝ))+_ - _ + _
  dsimp [f]
  ring

inductive Tree where
  | leaf : ℕ → Tree
  | branch : Port → Port → Tree → Tree → Tree
deriving Repr, DecidableEq

def test (P : ℕ → Cell → Bool) : Tree → Cell → Bool
  | .leaf l,V => P l V
  | .branch a b L R,V => decide (a≠b) && test P L (child V a b) && test P R (child V b a)

theorem locate (P : ℕ → Cell → Bool) (T : Tree) (V : Cell) (x : Port → ℝ)
    (X : Representation x V) (ok : test P T V=true) :
    ∃ l W, P l W=true ∧ Nonempty (Representation x W) := by
  induction T generalizing V with
  | leaf l => exact ⟨l,V,ok,⟨X⟩⟩
  | branch a b L R ihL ihR =>
    simp only [test,Bool.and_eq_true,decide_eq_true_eq] at ok
    rcases le_total (X.y a) (X.y b) with h|h
    · obtain ⟨Y⟩:=smaller X a b ok.1.1 h
      exact ihL _ Y ok.1.2
    · obtain ⟨Y⟩:=smaller X b a ok.1.1.symm h
      exact ihR _ Y ok.2

end DiskCovering.N24.Lower.B15.Split
