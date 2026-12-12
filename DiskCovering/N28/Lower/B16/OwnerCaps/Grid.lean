module

public import DiskCovering.N28.Lower.B16.OwnerCaps.Data
public import DiskCovering.N28.Lower.B16.LowDegree.FourStep.Visit
public import DiskCovering.N28.Lower.B15.OwnerChords
meta import DiskCovering.N28.Lower.B16.OwnerCaps.Data
meta import DiskCovering.N28.Lower.B16.LowDegree.FourStep.Visit
meta import DiskCovering.N28.Lower.B15.OwnerChords

@[expose] public section

namespace DiskCovering.N28.Lower.B16.OwnerCaps
open Radial.Grid Minimality.ThreeFan

def cuts:=read Data.cuts
def vals:=read Data.values
def mins:=read Data.minima
attribute [irreducible] cuts vals mins
def maxTurn (i j : Cell):=num cuts (i.val+j.val)
def energy (i j : Cell) (s L : ℚ) := min 0 (r i*r j*(s-s^3/6)/2-L*s)
def slope (m : Fin 4) : ℚ:=![20,7,19,11] m
def steps (m : Fin 4) : Nat:=![13,3,12,15] m
def offset (m : Fin 4) : Nat:=![0,14,18,31] m
def potential (m : Fin 4) (n : Nat) (i : Cell) :=num vals ((offset m+n)*256+i.val)
def lb (m : Fin 4) (n : Nat) :=num mins (offset m+n)
def base (m : Fin 4):=potential m 0

theorem cap_ok : ∀ i j : Cell,
  let t:=maxTurn i j/2
  0≤maxTurn i j ∧ maxTurn i j≤1 ∧ 2≤(r i+r j)*(t-t^3/6) := by native_decide
theorem tips : ∀ i j : Cell,
    (base 0 i+base 1 i)+(base 0 j+base 1 j)≤ -13*maxTurn i j ∧
    base 2 i+base 2 j≤energy i j (maxTurn i j) 19 := by native_decide
theorem transition (m : Fin 4) (k : Fin (steps m)) : ∀ i j : Cell,
    potential m (k.val+1) i≤energy i j (ang i+ang j) (slope m)+potential m k.val j := by
  revert m k; native_decide
theorem end_ok (m : Fin 4) (n : Fin (steps m+1)) : ∀ i : Cell,lb m n.val≤base m i+potential m n.val i := by
  revert m n; native_decide
theorem final_three : 38*upperA < lb 0 13+lb 1 3+40*(3141592/10^6) := by native_decide
theorem final_two : ∀ j : Fin 13,36*upperA < lb 2 j.val+lb 2 (12-j.val)+38*(3141592/10^6) := by native_decide

def shortLimit (m : Nat) : ℚ := min (5/4) (m*(45541/100000))
theorem unanchored : ∀ i : Cell, base 3 i=0 ∧ r 0≤r i := by native_decide
theorem final_cap (m : Nat) (hl : 1≤m) (hu : m≤3) :
    30*upperA<lb 3 (16-m)+energy 0 0 (shortLimit m) 11+22*(3141592/10^6)-2 := by
  interval_cases m <;> native_decide

noncomputable section
open scoped BigOperators
theorem angle {i j : Cell} {x y θ : ℝ} (hx : (r i:ℝ)≤x) (hy : (r j:ℝ)≤y)
    (_positive : 0≤θ) (small : θ≤Real.pi) (chord : (x+y)*Real.sin (θ/2)≤2) : θ≤(maxTurn i j:ℝ) := by
  obtain ⟨p,q,v⟩:=cap_ok i j
  let t:ℝ:=maxTurn i j
  have p' : 0≤t := by
    simpa only [Rat.cast_zero] using (Rat.cast_le (K := ℝ)).2 p
  have q' : t≤1 := by
    simpa only [Rat.cast_one] using (Rat.cast_le (K := ℝ)).2 q
  have v' : 2≤((r i:ℝ)+r j)*(t/2-(t/2)^3/6) := by
    have h := (Rat.cast_le (K := ℝ)).2 v
    push_cast at h
    exact h
  by_contra! h
  have monotone:=Real.strictMonoOn_sin (a:=t/2) (b:=θ/2)
    (show t/2∈Set.Icc (-(Real.pi/2)) (Real.pi/2) by constructor <;> linarith [Real.pi_gt_three])
    (show θ/2∈Set.Icc (-(Real.pi/2)) (Real.pi/2) by constructor <;> linarith [Real.pi_pos])
    (by change t<θ at h; linarith)
  have sn:=Real.sin_nonneg_of_nonneg_of_le_pi (show 0≤θ/2 by linarith) (by linarith [Real.pi_pos])
  have ri : 0<(r i:ℝ):=by exact_mod_cast (radii_ok i).1
  have rj : 0<(r j:ℝ):=by exact_mod_cast (radii_ok j).1
  have strict:=mul_lt_mul_of_pos_left ((Real.sin_ge_sub_cube (show 0≤t/2 by linarith)).trans_lt monotone) (add_pos ri rj)
  linarith only [chord,v',strict,mul_le_mul_of_nonneg_right (add_le_add hx hy) sn]

theorem term {i j : Cell} (L t : ℚ) {x y θ : ℝ} (hx : (r i:ℝ)≤x) (hy : (r j:ℝ)≤y)
    (h0 : 0≤θ) (ht : θ≤(t:ℝ)) (h1 : θ≤Real.pi) :
    (energy i j t L:ℝ)≤x*y*Real.sin θ/2-(L:ℝ)*θ := by
  let M:ℝ:=(r i:ℝ)*r j
  have ri : 0≤(r i:ℝ):=by exact_mod_cast (radii_ok i).1.le
  have rj : 0≤(r j:ℝ):=by exact_mod_cast (radii_ok j).1.le
  have m : 0≤M:=mul_nonneg ri rj
  have sn:=Real.sin_nonneg_of_mem_Icc ⟨h0,h1⟩
  have v:=mul_le_mul_of_nonneg_right (mul_le_mul hx hy rj (ri.trans hx)) sn
  have cub:=mul_le_mul_of_nonneg_left (Real.sin_ge_sub_cube h0) m
  have sq:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h0 ht 2) (show 0≤M/12 by positivity)
  have tmp:=mul_le_mul_of_nonneg_left (by linarith only [sq] :
    M/2-(L:ℝ)-M/12*(t:ℝ)^2≤M/2-(L:ℝ)-M/12*θ^2) h0
  let coeff:=M/2-(L:ℝ)-M/12*(t:ℝ)^2
  have bot : min 0 ((t:ℝ)*coeff)≤θ*coeff:=by
    by_cases pos : 0≤coeff
    · exact (min_le_left ..).trans (mul_nonneg h0 pos)
    · exact (min_le_right ..).trans (mul_le_mul_of_nonpos_right ht (le_of_not_ge pos))
  have eq:(energy i j t L:ℝ)=min 0 ((t:ℝ)*coeff):=by
    unfold energy;push_cast;dsimp [coeff,M];congr 1; ring
  rw [eq]
  dsimp only [coeff,M] at *
  nlinarith only [v,cub,tmp,bot]

theorem path (m : Fin 4) (n : Nat) (hn : n≤steps m) (cells : Nat→Cell) (cost : Nat→ℝ)
    (h : ∀ j<n,(energy (cells j) (cells (j+1)) (ang (cells j)+ang (cells (j+1))) (slope m):ℝ)≤cost j) :
    (lb m n:ℝ)≤(base m (cells 0):ℝ)+(∑ j∈Finset.range n,cost j)+(base m (cells n):ℝ) := by
  have residual (l : Nat) (hl : l≤n) (st : Nat) (stop : st+l=n) :
      (potential m l (cells st):ℝ)≤(∑ j∈Finset.range l,cost (st+j))+(base m (cells n):ℝ) := by
    induction l generalizing st with
    | zero => simp [base,show st=n by omega]
    | succ l ih =>
      have r:=ih (by omega) (st+1) (by omega)
      have t:=transition m ⟨l,by omega⟩ (cells st) (cells (st+1))
      have tr : (potential m (l+1) (cells st):ℝ)≤
          (energy (cells st) (cells (st+1)) (ang (cells st)+ang (cells (st+1))) (slope m):ℝ)+(potential m l (cells (st+1)):ℝ):=by exact_mod_cast t
      rw [Finset.sum_range_succ',Nat.add_zero]
      have ss : (∑ j∈Finset.range l,cost (st+(j+1)))=∑ j∈Finset.range l,cost ((st+1)+j):=by
        congr 1;ext j;congr 1;omega
      rw [ss]
      simp only [Nat.add_zero]
      linarith only [r,tr,h st (by omega)]
  have first:=residual n (le_refl _) 0 (by omega)
  have end' : (lb m n:ℝ)≤(base m (cells 0):ℝ)+(potential m n (cells 0):ℝ):=by
    exact_mod_cast end_ok m ⟨n,by omega⟩ (cells 0)
  simpa only [Nat.zero_add] using (show (lb m n:ℝ)≤(base m (cells 0):ℝ)+
    (∑j∈Finset.range n,cost (0+j))+(base m (cells n):ℝ) by linarith only [first,end'])

end
end DiskCovering.N28.Lower.B16.OwnerCaps
