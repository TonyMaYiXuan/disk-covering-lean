module

public import DiskCovering.N29.Lower.B15.Four.Interpolation

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tariff.Mesh

private theorem one (a b c x X y Y z Z u : ℝ) (a0 : 0≤a) (b0 : 0≤b) (c0 : 0≤c) (sum : a+b+c=1)
    (sA : X+y+z≤u) (sB : x+Y+z≤u) (sC : x+y+Z≤u) :
    (1-a)*x+a*X+((1-b)*y+b*Y)+((1-c)*z+c*Z)≤u := by
  have first:=mul_le_mul_of_nonneg_left sA a0
  have second:=mul_le_mul_of_nonneg_left sB b0
  have third:=mul_le_mul_of_nonneg_left sC c0
  have eqc : c=1-a-b:=by linarith only [sum]
  rw [eqc] at third ⊢
  linarith only [first,second,third]

private theorem two (a b c x X y Y z Z u : ℝ) (a1 : a≤1) (b1 : b≤1) (c1 : c≤1) (sum : a+b+c=2)
    (sA : x+Y+Z≤u) (sB : X+y+Z≤u) (sC : X+Y+z≤u) :
    (1-a)*x+a*X+((1-b)*y+b*Y)+((1-c)*z+c*Z)≤u := by
  have h:=one (1-a) (1-b) (1-c) X x Y y Z z u (sub_nonneg.mpr a1) (sub_nonneg.mpr b1)
    (sub_nonneg.mpr c1) (by linarith only [sum]) sA sB sC
  linarith only [h]

noncomputable def f (u x : ℝ):=Real.sin (2*x)/2+u*x
private theorem cell {h x : ℝ} (hp : 0<h) (xp : 0≤x) :
    ∃ (i : ℕ) (a : ℝ),0≤a ∧ a<1 ∧ x=i*h+a*h := by
  let t:=x/h
  let i:=⌊t⌋₊
  have u := Nat.floor_le (show 0≤t by dsimp [t];positivity)
  have v:=Nat.lt_floor_add_one t
  refine ⟨i,t-i,by exact sub_nonneg.mpr u,by dsimp [i];linarith only [v],?_⟩
  dsimp only [t]; field_simp [hp.ne']; ring

/-- Scalar interpolation on a common angle simplex. The three functions may have
different first derivatives and different interpolation remainders. -/
theorem simplex_of_lines {N : ℕ} {h x y z U : ℝ} (f g t : ℝ→ℝ) (ef eg et : ℝ)
    (hp : 0<h) (ef0 : 0≤ef) (eg0 : 0≤eg) (et0 : 0≤et)
    (x0 : 0≤x) (y0 : 0≤y) (z0 : 0≤z) (total : x+y+z=N*h)
    (grid : ∀ i j k : ℕ,i+j+k=N → f (i*h)+g (j*h)+t (k*h)≤U)
    (Lf : ∀ (n : Nat) (s : ℝ),0≤s → s<1 → f (n*h+s*h)≤(1-s)*f (n*h)+s*f ((n+1:Nat)*h)+ef)
    (Lg : ∀ (n : Nat) (s : ℝ),0≤s → s<1 → g (n*h+s*h)≤(1-s)*g (n*h)+s*g ((n+1:Nat)*h)+eg)
    (Lt : ∀ (n : Nat) (s : ℝ),0≤s → s<1 → t (n*h+s*h)≤(1-s)*t (n*h)+s*t ((n+1:Nat)*h)+et) :
    f x+g y+t z≤U+ef+eg+et :=by
  obtain ⟨i,a,a0,a1,hx⟩:=cell hp x0
  obtain ⟨j,b,b0,b1,hy⟩:=cell hp y0
  obtain ⟨k,c,c0,c1,hz⟩:=cell hp z0
  have lin : ((i:ℝ)+j+k+(a+b+c))*h=N*h:=by linarith only [hx,hy,hz,total]
  have eq : (i:ℝ)+j+k+(a+b+c)=N:=mul_right_cancel₀ hp.ne' lin
  have lo : (i:ℝ)+j+k≤N:=by linarith only [eq,a0,b0,c0]
  have hi : (N:ℝ)<(i:ℝ)+j+k+3:=by linarith only [eq,a1,b1,c1]
  have lower : i+j+k≤N:=by exact_mod_cast lo
  have upper : N < i+j+k+3:=by exact_mod_cast hi
  have cases : i+j+k=N ∨ i+j+k+1=N ∨ i+j+k+2=N:=by omega
  have A:=Lf i a a0 a1
  have B:=Lg j b b0 b1
  have C:=Lt k c c0 c1
  rw [hx,hy,hz]
  rcases cases with no|step|pair
  · have same : (i:ℝ)+j+k=N:=by exact_mod_cast no
    have aa : a=0:=by linarith only [eq,same,a0,b0,c0]
    have bb : b=0:=by linarith only [eq,same,a0,b0,c0]
    have cc : c=0:=by linarith only [eq,same,a0,b0,c0]
    simp only [aa,bb,cc,zero_mul,add_zero]
    linarith only [grid i j k no,ef0,eg0,et0]
  · have same : (i:ℝ)+j+k+1=N:=by exact_mod_cast step
    have v:=one a b c (f (i*h)) (f ((i+1:ℕ)*h)) (g (j*h)) (g ((j+1:ℕ)*h))
      (t (k*h)) (t ((k+1:ℕ)*h)) U a0 b0 c0 (by linarith only [eq,same])
      (grid (i+1) j k (by omega)) (grid i (j+1) k (by omega)) (grid i j (k+1) (by omega))
    linarith only [A,B,C,v]
  · have same : (i:ℝ)+j+k+2=N:=by exact_mod_cast pair
    have v:=two a b c (f (i*h)) (f ((i+1:ℕ)*h)) (g (j*h)) (g ((j+1:ℕ)*h))
      (t (k*h)) (t ((k+1:ℕ)*h)) U a1.le b1.le c1.le (by linarith only [eq,same])
      (grid i (j+1) (k+1) (by omega)) (grid (i+1) j (k+1) (by omega)) (grid (i+1) (j+1) k (by omega))
    linarith only [A,B,C,v]

/-- The three coupled grid vertices retain the exact integer sum. The
sum of their three coordinate interpolation deficits is at most 3h²/4. -/
theorem simplex {N : ℕ} {h x y z U : ℝ} (p q r : ℝ) (hp : 0<h)
    (x0 : 0≤x) (y0 : 0≤y) (z0 : 0≤z) (total : x+y+z=N*h)
    (grid : ∀ i j k : ℕ,i+j+k=N → f p (i*h)+f q (j*h)+f r (k*h)≤U) :
    f p x+f q y+f r z≤U+3*h^2/4 := by
  have bound (u : ℝ) (n : ℕ) (s : ℝ) (s0 : 0≤s) (s1 : s<1) :
      f u (n*h+s*h)≤(1-s)*f u (n*h)+s*f u ((n+1:ℕ)*h)+h^2/4:=by
    have e:=triangle_term u ((n:ℝ)*h) h s s0 s1.le
    dsimp only [f]
    push_cast
    convert e using 1; ring_nf
  have H:=simplex_of_lines (f p) (f q) (f r) (h^2/4) (h^2/4) (h^2/4) hp
    (by positivity) (by positivity) (by positivity) x0 y0 z0 total grid (bound p) (bound q) (bound r)
  linarith only [H]

end DiskCovering.N29.Lower.B15.Four.Classification.OwnerAnnulus.Fifteen.Ten.Census.Tariff.Mesh
