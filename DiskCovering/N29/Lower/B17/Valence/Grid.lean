module

public import DiskCovering.N29.Lower.B17.Valence.Interpolation

@[expose] public section

namespace DiskCovering.N29.Lower.B17.Valence.B17Unit22.ValenceBudget.Grid
open Fan.B17Unit22.FanScalar

noncomputable def step : ℝ := Real.pi/128
theorem step_pos : 0<step := div_pos Real.pi_pos (by norm_num)
noncomputable def knot (q r s : Coeff) (i j : Nat) :=
  val q ((i:ℝ)*step)+val r (((j:ℝ)-i)*step)+val s ((128-(j:ℝ))*step)
private noncomputable def cut (x : ℝ) := min 127 ⌊x⌋₊
private theorem bin {x : ℝ} (x0 : 0≤x) (xm : x≤128) : (cut x:ℝ)≤x ∧ x≤(cut x:ℝ)+1 := by
  have lo := Nat.floor_le x0
  have hi := Nat.lt_floor_add_one x
  by_cases bound : ⌊x⌋₊≤127
  · simpa [cut,min_eq_right bound] using And.intro lo hi.le
  · rw [cut,min_eq_left (by omega : 127≤⌊x⌋₊)]
    have n : 128≤⌊x⌋₊ := by omega
    have cast : (128:ℝ)≤(⌊x⌋₊:ℝ) := by exact_mod_cast n
    constructor <;> norm_num <;> linarith

private theorem scaled (q : Coeff) {a b c x y z t l : ℝ} (a0 : 0≤a) (b0 : 0≤b) (c0 : 0≤c)
    (sum : a+b+c=1) (mean : a*x+b*y+c*z=t)
    (px : x∈Set.Icc l (l+1)) (py : y∈Set.Icc l (l+1)) (pz : z∈Set.Icc l (l+1)) :
    val q (t*step)≤a*val q (x*step)+b*val q (y*step)+c*val q (z*step)+(errorFactor q:ℝ)*step^2/4 := by
  have convertRange {u : ℝ} (mem : u∈Set.Icc l (l+1)) : u*step∈Set.Icc (l*step) ((l+1)*step) :=
    ⟨mul_le_mul_of_nonneg_right mem.1 step_pos.le,mul_le_mul_of_nonneg_right mem.2 step_pos.le⟩
  have M : a*(x*step)+b*(y*step)+c*(z*step)=t*step := by rw [←mean];ring
  have h := interpolate q a0 b0 c0 sum M (convertRange px) (convertRange py) (convertRange pz)
  rwa [show (l+1)*step-l*step=step by ring] at h

private theorem blendNodes (q r s : Coeff) (i j k l m n : Nat)
    {a b c x y A B C cap : ℝ} (a0 : 0≤a) (b0 : 0≤b) (c0 : 0≤c) (sum : a+b+c=1)
    (mx : a*i+b*k+c*m=x) (my : a*j+b*l+c*n=y)
    (h1 : (i:ℝ)∈Set.Icc A (A+1) ∧ (k:ℝ)∈Set.Icc A (A+1) ∧ (m:ℝ)∈Set.Icc A (A+1))
    (h2 : (j:ℝ)-i∈Set.Icc B (B+1) ∧ (l:ℝ)-k∈Set.Icc B (B+1) ∧ (n:ℝ)-m∈Set.Icc B (B+1))
    (h3 : 128-(j:ℝ)∈Set.Icc C (C+1) ∧ 128-(l:ℝ)∈Set.Icc C (C+1) ∧ 128-(n:ℝ)∈Set.Icc C (C+1))
    (p1 : knot q r s i j≤cap) (p2 : knot q r s k l≤cap) (p3 : knot q r s m n≤cap) :
    val q (x*step)+val r ((y-x)*step)+val s ((128-y)*step)≤cap+
      ((errorFactor q:ℝ)+errorFactor r+errorFactor s)*step^2/4 := by
  have myx : a*((j:ℝ)-i)+b*((l:ℝ)-k)+c*((n:ℝ)-m)=y-x := by linarith only [mx,my]
  have mz : a*(128-(j:ℝ))+b*(128-(l:ℝ))+c*(128-(n:ℝ))=128-y := by linarith only [my,sum]
  have qa:=scaled q a0 b0 c0 sum mx h1.1 h1.2.1 h1.2.2
  have rb:=scaled r a0 b0 c0 sum myx h2.1 h2.2.1 h2.2.2
  have sc:=scaled s a0 b0 c0 sum mz h3.1 h3.2.1 h3.2.2
  unfold knot at p1 p2 p3
  have up1:=mul_le_mul_of_nonneg_left p1 a0
  have up2:=mul_le_mul_of_nonneg_left p2 b0
  have up3:=mul_le_mul_of_nonneg_left p3 c0
  have total := congrArg (fun t : ℝ=>t*cap) sum
  linarith only [qa,rb,sc,up1,up2,up3,total]

/-- Complete interpolation on the original triangular 128-subgrid, including both diagonals and the three endpoints. -/
theorem simplex (q r s : Coeff) {a b c cap : ℝ} (a0 : 0≤a) (b0 : 0≤b) (c0 : 0≤c)
    (sum : a+b+c=Real.pi) (grid : ∀ i j : Nat,i≤j→j≤128→knot q r s i j≤cap) :
    val q a+val r b+val s c≤cap+((errorFactor q:ℝ)+errorFactor r+errorFactor s)*step^2/4 := by
  let x:=a/step
  let y:=(a+b)/step
  have sweep : (128:ℝ)*step=Real.pi := by unfold step;ring
  have xx : x*step=a := div_mul_cancel₀ _ step_pos.ne'
  have yy : y*step=a+b := div_mul_cancel₀ _ step_pos.ne'
  have nr : 0≤x := div_nonneg a0 step_pos.le
  have order : x≤y := div_le_div_of_nonneg_right (by linarith) step_pos.le
  have last : y≤128 := (div_le_iff₀ step_pos).mpr (by rw [sweep];linarith)
  let i:=cut x
  let j:=cut y
  let u:=x-(i:ℝ)
  let v:=y-(j:ℝ)
  obtain ⟨lx,ux⟩:=bin nr (order.trans last)
  obtain ⟨ly,uy⟩:=bin (nr.trans order) last
  change (i:ℝ)≤x at lx
  change x≤(i:ℝ)+1 at ux
  change (j:ℝ)≤y at ly
  change y≤(j:ℝ)+1 at uy
  have ij : i≤j := min_le_min_left _ (Nat.floor_mono order)
  have edge : j≤127 := min_le_left _ _
  have restored : (y-x)*step=b ∧ (128-y)*step=c := by constructor <;> linarith only [xx,yy,sweep,sum]
  rw [←xx,←restored.1,←restored.2]
  by_cases uv : u≤v
  · apply blendNodes q r s i j i (j+1) (i+1) (j+1)
      (a:=1-v) (b:=v-u) (c:=u) (A:=(i:ℝ)) (B:=(j:ℝ)-i) (C:=127-(j:ℝ))
    all_goals first | exact grid _ _ (by omega) (by omega)
                    | (dsimp only [u,v] at *;push_cast;ring;done)
                    | (dsimp only [u,v] at *;push_cast;linarith)
                    | (simp only [Set.mem_Icc,Nat.cast_add,Nat.cast_one]
                       exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩)
  · have strict : i<j := by
      by_contra! rev
      have eq : i=j := le_antisymm ij rev
      have bad : u≤v := by dsimp only [u,v];rw [eq];linarith
      exact uv bad
    apply blendNodes q r s i j (i+1) j (i+1) (j+1)
      (a:=1-u) (b:=u-v) (c:=v) (A:=(i:ℝ)) (B:=(j:ℝ)-i-1) (C:=127-(j:ℝ))
    all_goals first | exact grid _ _ (by omega) (by omega)
                    | (dsimp only [u,v] at *;push_cast;ring;done)
                    | (dsimp only [u,v] at *;push_cast;linarith)
                    | (simp only [Set.mem_Icc,Nat.cast_add,Nat.cast_one]
                       exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩)
end DiskCovering.N29.Lower.B17.Valence.B17Unit22.ValenceBudget.Grid
