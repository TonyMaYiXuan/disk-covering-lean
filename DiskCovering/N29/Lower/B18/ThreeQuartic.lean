module

public import DiskCovering.N29.Lower.B18.ThreeData
public import DiskCovering.N29.Lower.B18.PortQuartic
meta import DiskCovering.N29.Lower.B18.ThreeData
meta import DiskCovering.N29.Lower.B18.PortQuartic

@[expose] public section

namespace DiskCovering.N29.Lower.B18.Classification.Eighteen.Three
open DiskCovering.N29.Lower.B18.Classification.Eighteen.PortRow DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord K9.Classification.Eighteen.Chord DiskCovering.N29.Lower.B18.Classification.Eighteen.Ports
open scoped BigOperators

def stepId (p : Fin 36) : Fin 8 := ⟨steps p-1,(show ∀ p : Fin 36,steps p-1<8 by native_decide) p⟩
def power (p : Fin 36) : ℚ := 2*DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q^2*g.get p
def bank : DiskCovering.N29.Lower.B18.Classification.Eighteen.PortQuartic.Bank := ⟨surplusApprox/2,ceilingAngle,power,
  fun p => scalarLower.get (stepId p),kernel.get,14530000⟩

theorem table : ports=portData ∧ DiskCovering.N29.Lower.B18.Classification.Eighteen.PortQuartic.Checks bank := by native_decide

noncomputable section
theorem angular (x : Fin 9→ℝ) (hx : ∀ i,0≤x i) (one : ∑ i,x i=1) :
    1453/1000≤∑ p : Fin 36,(power p:ℝ)*(1-Real.cos ((ceilingAngle p:ℝ)-surplus*share p x)) := by
  have close : |surplus-2*(bank.radius:ℝ)|≤(eps:ℝ) := by
    have id : 2*(bank.radius:ℝ)=(surplusApprox:ℝ) := by norm_num [bank,surplusApprox]
    rw [id]; exact approx
  have lower := DiskCovering.N29.Lower.B18.Classification.Eighteen.PortQuartic.angular bank table.2 surplus close x hx one
  change ((14530000:ℤ):ℝ)/10000000≤_ at lower
  have numerical : ((14530000:ℤ):ℝ)/10000000 = 1453/1000 := by norm_num
  rw [numerical] at lower
  exact lower
end
end DiskCovering.N29.Lower.B18.Classification.Eighteen.Three
