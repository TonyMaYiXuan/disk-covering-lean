module

public import DiskCovering.N29.Lower.B17.K11.JetRows

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet
open Exact.Interval
open scoped BigOperators

def upper (a : Form) := a.center+rad a
def lower (a : Form) := a.center-rad a
def pairForm (B : FaceBox) (i j : Fin 5) (a b : ℚ) :=
  plus (times a ((forms B).get i)) (times b ((forms B).get j))
def pairCheck (B : FaceBox) (i j : Fin 5) (a b : ℚ) :=
  decide (0≤a ∧ 0≤b ∧ upper (pairForm B i j a b)<0)

theorem pair_sound {B : FaceBox} {t : Vars} (h : Inside B t) (e : Edges t)
    {i j : Fin 5} {a b : ℚ} (test : pairCheck B i j a b=true) : False := by
  obtain ⟨ha,hb,strict⟩:=of_decide_eq_true test
  have f:=plus_sound (times_sound a (enclose h i)) (times_sound b (enclose h j))
  have u:=(abs_le.mp (reach (normalizes h).1 f)).2
  have pos:=add_nonneg (mul_nonneg (by exact_mod_cast ha : (0:ℝ)≤a) (feasible e i))
    (mul_nonneg (by exact_mod_cast hb : (0:ℝ)≤b) (feasible e j))
  have cost : ((pairForm B i j a b).center:ℝ)+rad (pairForm B i j a b)<0 := by exact_mod_cast strict
  change (a:ℝ)*(rows t).get i+(b:ℝ)*(rows t).get j-((pairForm B i j a b).center:ℝ)≤rad (pairForm B i j a b) at u
  linarith only [u,pos,cost]

/-- Bounding the other four normalized coordinates gives a mandatory projection for this coordinate.
It is valid after any previous outward restriction on the same physical coordinate vector. -/
def rest (g : Vector ℚ 5) (lo hi : Vector ℚ 5) (i : Fin 5) :=
  ∑ j∈Finset.univ.erase i,max (g.get j*lo.get j) (g.get j*hi.get j)
def majorant (f : Form) := f.center+f.error
theorem necessary {B : FaceBox} {t : Vars} (h : Inside B t) (e : Edges t) (i : Fin 5) :
    0≤(majorant ((forms B).get i):ℝ)+lpart ((forms B).get i) (normalized B t) := by
  have b:=(abs_le.mp (enclose h i)).2
  dsimp only [majorant];push_cast;linarith only [b,feasible e i]
theorem projected {f : Form} {z : Fin 5→ℝ} {lo hi : Vector ℚ 5}
    (inside : ∀ j,(lo.get j:ℝ)≤z j ∧ z j≤hi.get j)
    (hold : 0≤(majorant f:ℝ)+lpart f z) (i : Fin 5) :
    -((majorant f:ℝ)+rest f.grad lo hi i)≤(f.grad.get i:ℝ)*z i := by
  have branch (j : Fin 5) : (f.grad.get j:ℝ)*z j≤
      ((max (f.grad.get j*lo.get j) (f.grad.get j*hi.get j):ℚ):ℝ) := by
    push_cast
    by_cases p : 0≤(f.grad.get j:ℝ)
    · exact (mul_le_mul_of_nonneg_left (inside j).2 p).trans (le_max_right _ _)
    · exact (mul_le_mul_of_nonpos_left (inside j).1 (le_of_not_ge p)).trans (le_max_left _ _)
  have others:=Finset.sum_le_sum (s:=Finset.univ.erase i) (fun j _=>branch j)
  have add:=Finset.sum_erase_add Finset.univ (fun j=>(f.grad.get j:ℝ)*z j) (Finset.mem_univ i)
  unfold rest;push_cast
  unfold lpart at hold
  push_cast at others
  linarith only [add,others,hold]

end DiskCovering.N29.Lower.B17.K11.Classification.SeventeenEleven.Domain.Jet
