module

public import DiskCovering.N27.Lower.Residual.PathDomain

@[expose] public section

/-! One indexed representation for paths in any source geometry. The path
checker still verifies every actual rod, endpoint and orientation. -/
namespace DiskCovering.N27.Lower.Residual.CompactPath
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N27.Lower.Residual.PathDomain

def vertex (d : Data) (v : ℕ) : Vertex :=
  if v < d.geometry.B then .inl (.anchor v)
  else if v < d.geometry.B + d.geometry.N then .inr (v-d.geometry.B)
  else .inl (.face (v-(d.geometry.B+d.geometry.N)))

def make {d : Data} {length steps : ℕ} (hlen : d.geometry.rods.length = length)
    (nodes : Fin (steps+1) → ℕ) (arms : Fin steps → Fin length)
    (reversed : Fin steps → Bool) : Path d where
  steps := steps
  node := fun i => vertex d (nodes i)
  arm := fun i => ⟨(arms i).val, by simpa only [hlen] using (arms i).isLt⟩
  reversed := reversed

end DiskCovering.N27.Lower.Residual.CompactPath
