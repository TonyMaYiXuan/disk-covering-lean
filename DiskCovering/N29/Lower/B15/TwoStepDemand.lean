module

public import DiskCovering.N29.Lower.B15.ClusterCharges

@[expose] public section

namespace DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.TwoStep.Slab
open DiskCovering.N29.Lower.Classification (Orientation PhysicalDiagram Rim ShellPatch onBlock positiveOwners tripleArea)

open DiskCovering.N29.Lower.Classification.OriginalArea AnnularPrice.Cluster
open scoped BigOperators
noncomputable section

def fanFloor (k : ℕ) : ℝ :=
  -(38967/10000)*(15-2*(k:ℝ))-(3843/1000)*(2*(k:ℝ))

def ringFloor (m : ℕ) : ℝ := fanFloor (15-m)

def requiredAt (k : ℕ) : ℝ := fanFloor k+2*(3141592/1000000)*(99/8+77/100)

def required (m : ℕ) : ℝ := requiredAt (15-m)

/-- The same oriented original inside faces and their actual paired outer
faces must pay the demand left by the outside ring. -/
def Central {n : ℕ} {d : Fin n → Point} {r : ℝ} {mark : Fin n → Rim}
    {D : PhysicalDiagram d mark r} {Q : Finset (Fin n)}
    (P : ShellPatch (positiveOwners d) Q D.labels.1) : Prop :=
  ∀ (T : Orientation D.labels), (∀ f,0<tripleArea d (T.val f)) →
    required P.size≤(∑ f∈onBlock D.labels.1 Q,pay T f)+(∑ i,pay T (outerFace P i))

theorem eleven_demand : (49143:ℝ)/2000 ≤ required 11 := by
  norm_num [required, requiredAt, fanFloor]

end
end DiskCovering.N29.Lower.B15.Classification.OwnerAnnulus.Fifteen.TwoStep.Slab
