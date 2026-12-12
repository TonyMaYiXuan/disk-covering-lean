module

public import DiskCovering.N24.Lower.B15.Split.Simplex
public import DiskCovering.N24.Lower.B15.Circle.RadialSound

@[expose] public section

namespace DiskCovering.N24.Lower.B15.Split
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N24.Lower.B15.Circle
open Radial.DirectPrice (expect expect_split expect_zero expect_add expect_scale expect_five)
open scoped BigOperators

def chance (V : Cell) (p : Pair) (i : Port) (b : Bool) : ℚ :=
  ∑ k,if inside p k=b then V i k else 0

def baseCos (p : Pair) (n : ℕ) : ℚ := 1-(chord p n:ℚ)/(2*coeffScale)

def kernel (A : Port → Bool → ℚ) (f : ℕ → ℚ) : List Port → ℕ → ℚ
  | [], n => f n
  | i::L, n => A i false*kernel A f L n + A i true*kernel A f L (n+1)

def cosine (V : Cell) (p : Pair) (v : Index) := kernel (chance V p) (baseCos p) (List.ofFn v) 0

theorem kernel_perm (A : Port → Bool → ℚ) (f : ℕ → ℚ) {L M : List Port}
    (h : L.Perm M) : ∀ n,kernel A f L n=kernel A f M n := by
  induction h with
  | nil => simp
  | cons i _ ih => intro n; simp only [kernel,ih]
  | swap i j L => intro n; simp only [kernel]; ring
  | trans _ _ h₁ h₂ => intro n; exact (h₁ n).trans (h₂ n)

theorem sorted_cosine (V : Cell) (p : Pair) (v : Index) :
    cosine V p (sorted v)=cosine V p v := kernel_perm _ _ (sorted_perm v).symm 0

noncomputable section
def iter (q : Bool → ℝ) (f : ℕ → ℚ) : ℕ → ℕ → ℝ
  | 0,n => f n
  | d+1,n => q false*iter q f d n + q true*iter q f d (n+1)

private theorem average_kernel (A : Port → Bool → ℚ) (f : ℕ → ℚ) (y : Port → ℝ)
    (d n : ℕ) :
    expect y (fun v : Fin d → Port => (kernel A f (List.ofFn v) n:ℝ)) =
      iter (fun b => ∑ i,y i*(A i b:ℝ)) f d n := by
  induction d generalizing n with
  | zero => rw [expect_zero]; simp [iter,kernel]
  | succ d ih =>
    rw [expect_split y 0]
    have tail (i : Port) (v : Fin d → Port) :
        List.ofFn ((0 : Fin (d+1)).insertNth i v) = i::List.ofFn v := by
      rw [Fin.insertNth_zero',List.ofFn_succ]; simp
    simp_rw [tail,kernel,Rat.cast_add,Rat.cast_mul,expect_add,expect_scale,ih]
    simp only [iter,mul_add,Finset.sum_add_distrib,←mul_assoc,←Finset.sum_mul]

private theorem root_chance (p : Pair) (i : Port) (b : Bool) :
    chance root p i b = if inside p i=b then 1 else 0 := by
  classical
  rw [chance,Finset.sum_eq_single i]
  · simp [root]
  · intro j _ ne; simp [root,Ne.symm ne]
  · simp

private theorem root_kernel (p : Pair) (f : ℕ → ℚ) (L : List Port) (n : ℕ) :
    kernel (chance root p) f L n=f (n+(L.filter (inside p)).length) := by
  induction L generalizing n with
  | nil => simp [kernel]
  | cons i L ih =>
    cases e : inside p i
    · simp [kernel,root_chance,ih,e]
    · simp [kernel,root_chance,ih,e,Nat.add_assoc,Nat.one_add]

theorem mean_cosine {x : Port → ℝ} {V : Cell} (X : Representation x V) (p : Pair) :
    expect X.y (fun v => (cosine V p v:ℝ)) =
      expect x (fun v : Index => (Circle.RadiusPrice.co v p:ℝ)) := by
  have law (b : Bool) : (∑ i,X.y i*(chance V p i b:ℝ))=∑ i,x i*(chance root p i b:ℝ) := by
    simp_rw [root_chance,chance,Rat.cast_sum,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro k _
    by_cases hk : inside p k=b
    · simp only [hk,ite_true]
      simpa [eval] using (X.rebuild k).symm
    · simp [hk]
  have row (v : Index) : cosine root p v=Circle.RadiusPrice.co v p := by
    simp only [cosine,root_kernel,Nat.zero_add,Circle.RadiusPrice.co,baseCos,count]
  simp_rw [←row]
  unfold cosine
  rw [average_kernel,average_kernel]
  exact congrArg (fun q=>iter q (baseCos p) 5 0) (funext law)

theorem cosine_upper {x : Port → ℝ} {V : Cell} (X : Representation x V)
    (hn : ∀ i,0≤x i) (hs : ∑ i,x i=1) (p : Pair) :
    mode x p ≤ Energy.Simplex.QuinticSimplex.average5 X.y (fun a b c d e => (cosine V p (tuple a b c d e):ℝ)) := by
  have pull:=mean_cosine X p
  rw [expect_five,expect_five] at pull
  change Energy.Simplex.QuinticSimplex.average5 X.y (fun a b c d e=>(cosine V p (tuple a b c d e):ℝ))=
    Energy.Simplex.QuinticSimplex.average5 x (fun a b c d e=>(Circle.RadiusPrice.co (tuple a b c d e) p:ℝ)) at pull
  rw [pull]
  have gap:=chord_lower x hn hs p
  let f:=fun a b c d e : Port=>(chord p (count (tuple a b c d e) p):ℝ)/coeffScale
  change Energy.Simplex.QuinticSimplex.average5 x f≤2*(1-mode x p) at gap
  have eq (a b c d e : Port) : (Circle.RadiusPrice.co (tuple a b c d e) p:ℝ)=
      1+(-1/2)*f a b c d e := by
    unfold Circle.RadiusPrice.co f
    push_cast
    norm_num [coeffScale]; ring
  simp_rw [eq]
  rw [Energy.Simplex.QuinticSimplex.average5_add,Energy.Simplex.QuinticSimplex.average5_const _ hs,Energy.Simplex.QuinticSimplex.average5_smul]
  linarith

end
end DiskCovering.N24.Lower.B15.Split
