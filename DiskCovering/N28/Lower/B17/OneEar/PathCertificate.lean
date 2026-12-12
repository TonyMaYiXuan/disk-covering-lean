module

public import DiskCovering.Exact.Certificate.FiniteTable
public import Mathlib.Tactic

@[expose] public section

namespace DiskCovering.N28.Lower.B17.OneEar.PathCertificate

private theorem transition_iff (u v : ℤ) (w : ℚ) :
    (u-v)*(w.den:ℤ) ≤ w.num*1000000 ↔ (u:ℚ)/10^6 ≤ w+(v:ℚ)/10^6 := by
  have hd : (0:ℚ)<w.den := by exact_mod_cast w.den_pos
  have hn := (div_eq_iff hd.ne').mp (Rat.num_div_den w)
  have rearrange : (w.num:ℚ)*1000000=(w*1000000)*(w.den:ℚ) := by
    rw [hn]
    ring
  constructor
  · intro h
    have q : ((u:ℚ)-(v:ℚ))*(w.den:ℚ) ≤ (w.num:ℚ)*1000000 := by exact_mod_cast h
    rw [rearrange, mul_le_mul_iff_left₀ hd] at q
    linarith only [q]
  · intro h
    have q : (u:ℚ)-(v:ℚ) ≤ w*1000000 := by linarith only [h]
    have z := (mul_le_mul_iff_left₀ hd).mpr q
    rw [←rearrange] at z
    exact_mod_cast z

def stepCheck (u v : ℤ) (w : ℚ) : Bool :=
  decide ((u-v)*(w.den:ℤ) ≤ w.num*1000000)

theorem step_iff (u v : ℤ) (w : ℚ) :
    stepCheck u v w = true ↔ (u:ℚ)/10^6 ≤ w+(v:ℚ)/10^6 :=
  (⟨of_decide_eq_true, decide_eq_true⟩ : stepCheck u v w = true ↔
    (u-v)*(w.den:ℤ) ≤ w.num*1000000).trans (transition_iff u v w)


def numerator {cells : Nat} (paths : Array Int) (n : Nat) (i : Fin cells) : ℤ :=
  (paths[n*cells+i.val]?).getD 0

@[noinline] private def scan {cells : Nat} (steps : Nat) (prices : Fin cells → Fin cells → ℚ)
    (paths : Array Int) : Bool :=
  (List.finRange cells).all fun i => (List.finRange cells).all fun j =>
    let w := prices i j
    (List.finRange steps).all fun n =>
      decide ((numerator paths (n.val+1) i-numerator paths n.val j)*(w.den:ℤ)
        ≤ w.num*1000000)

private theorem scan_sound {cells steps : Nat} {prices : Fin cells → Fin cells → ℚ}
    {paths : Array Int} (pass : scan steps prices paths = true)
    (n : Fin steps) (i j : Fin cells) :
    (numerator paths (n.val+1) i:ℚ)/10^6 ≤ prices i j+(numerator paths n.val j:ℚ)/10^6 := by
  have a := List.all_eq_true.mp pass i (List.mem_finRange i)
  have b := List.all_eq_true.mp a j (List.mem_finRange j)
  have c := of_decide_eq_true (List.all_eq_true.mp b n (List.mem_finRange n))
  exact (transition_iff _ _ _).mp c

private def upperPrices {cells : Nat} (edge : Fin cells → Fin cells → ℚ) :=
  Exact.Certificate.FiniteTable.materialize fun i j => if i ≤ j then edge i j else 0

private def symmetricAt {cells : Nat} (prices : Exact.Certificate.FiniteTable.FiniteMatrix ℚ cells cells)
    (i j : Fin cells) : ℚ :=
  if i ≤ j then prices.get i j else prices.get j i

/-- Each directed price is read once, then checked at every path length. -/
@[no_expose] def check {cells : Nat} (steps : Nat) (edge : Fin cells → Fin cells → ℚ) (paths : Array Int) : Bool :=
  scan steps (Exact.Certificate.FiniteTable.materialize edge).get paths

theorem sound {cells steps : Nat} {edge : Fin cells → Fin cells → ℚ} {paths : Array Int}
    (pass : check steps edge paths = true) (n : Fin steps) (i j : Fin cells) :
    (numerator paths (n.val+1) i:ℚ)/10^6 ≤ edge i j+(numerator paths n.val j:ℚ)/10^6 := by
  unfold check at pass
  simpa only [Exact.Certificate.FiniteTable.materialize_get] using scan_sound pass n i j

/-- The upper triangle suffices when the original prices are symmetric. -/
@[no_expose] def checkSymmetric {cells : Nat} (steps : Nat) (edge : Fin cells → Fin cells → ℚ)
    (paths : Array Int) : Bool :=
  scan steps (symmetricAt (upperPrices edge)) paths

theorem sound_symmetric {cells steps : Nat} {edge : Fin cells → Fin cells → ℚ}
    {paths : Array Int} (symmetry : ∀ i j, edge i j = edge j i)
    (pass : checkSymmetric steps edge paths = true) (n : Fin steps) (i j : Fin cells) :
    (numerator paths (n.val+1) i:ℚ)/10^6 ≤ edge i j+(numerator paths n.val j:ℚ)/10^6 := by
  have price : symmetricAt (upperPrices edge) i j = edge i j := by
    by_cases h : i ≤ j
    · simp [symmetricAt, upperPrices, Exact.Certificate.FiniteTable.materialize_get, h]
    · have h' : j ≤ i := le_of_not_ge h
      simp only [symmetricAt, upperPrices, Exact.Certificate.FiniteTable.materialize_get, ite_eq_right h, ite_eq_left h']
      exact symmetry j i
  unfold checkSymmetric at pass
  simpa only [price] using scan_sound pass n i j

end DiskCovering.N28.Lower.B17.OneEar.PathCertificate
