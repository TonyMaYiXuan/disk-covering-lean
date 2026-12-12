module

public import DiskCovering.N24.Lower.Candidate.WeightExpressions
public import DiskCovering.N24.Root.ContactBinding
public import DiskCovering.N24.Root.Multipliers
public import DiskCovering.N24.Upper.CoordinateBounds

@[expose] public section

namespace DiskCovering.N24.Lower.Candidate
open Geometry.Rod (orient)
open Geometry.Basic (cross sqNorm vsub)
open Exact.Interval
open scoped BigOperators
noncomputable section

def Contact.witness : Contact → Point
  | .boundary a b => Upper.contactAnchor (centers a) (centers b) (Root.exactRoot 23)
  | .triangle a b c => Upper.faceWitness (centers a) (centers b) (centers c)

def Contact.residual : Contact → ℝ
  | .boundary a b => Upper.pairResidual (centers a) (centers b) (Root.exactRoot 23)
  | .triangle a b c => Upper.triResidual (centers a) (centers b) (centers c) (Root.exactRoot 23)

def Contact.det : Contact → ℝ
  | .boundary a b => cross (centers a) (centers b)
  | .triangle a b c => orient (centers a) (centers b) (centers c)

def detBounds : Contact → Bounds
  | .boundary a b => Upper.detB (Upper.centerBox a) (Upper.centerBox b)
  | .triangle a b c => Upper.orientB (Upper.centerBox a) (Upper.centerBox b) (Upper.centerBox c)

theorem determinant_mem (c : Contact) : Contains (detBounds c) c.det := by
  cases c with
  | boundary a b => exact Upper.detB_sound (Upper.center_mem a) (Upper.center_mem b)
  | triangle a b d => exact Upper.orientB_sound (Upper.center_mem a) (Upper.center_mem b) (Upper.center_mem d)

theorem determinant_nonzero (j : Fin 35) : (contacts j).det ≠ 0 := by
  have hcheck : ∀ k : Fin 35, Upper.NonzeroB (detBounds (contacts k)) := by decide +kernel
  have h := determinant_mem (contacts j)
  rcases hcheck j with hp | hn
  · exact (Upper.pos_sound h hp).ne'
  · exact (lt_of_le_of_lt h.2 (by exact_mod_cast hn)).ne

theorem triangle_exact {a b c : Point} {t : ℝ} (hd : orient a b c ≠ 0)
    (he : Upper.triResidual a b c t = 0) :
    sqDist (Upper.faceWitness a b c) a = t ∧ sqDist (Upper.faceWitness a b c) b = t ∧
      sqDist (Upper.faceWitness a b c) c = t := by
  have first : (sqDist (Upper.faceWitness a b c) a - t)*(2*orient a b c)^2 = Upper.triResidual a b c t := by
    dsimp [Upper.faceWitness,Upper.triResidual,sqDist,sqNorm,vsub]
    field_simp [hd]
    dsimp [orient,cross,vsub]
    ring
  have left : sqDist (Upper.faceWitness a b c) a = t :=
    sub_eq_zero.mp ((mul_eq_zero.mp (first.trans he)).resolve_right
      (pow_ne_zero _ (mul_ne_zero (by norm_num) hd)))
  refine ⟨left,?_,?_⟩
  all_goals
    rw [←left]
    dsimp [Upper.faceWitness,sqDist,sqNorm,vsub]
    field_simp [hd]
    dsimp [orient,cross,vsub]
    ring

def criticalNodes (v : Vertex) : Point :=
  Fin.addCases (motive := fun _ => Point) (fun i => (contacts (boundarySource i)).witness)
    (fun j : Fin 43 => Fin.addCases (motive := fun _ => Point)
      (fun i => centers (activeCenter i)) (fun i => (contacts (triangleSource i)).witness) j) v

theorem witness_lookup (j : Fin 35) : criticalNodes (contactVertex j) = (contacts j).witness := by
  fin_cases j <;> rfl

theorem center_lookup (j : Fin 23) : criticalNodes (centerVertex j) = centers (activeCenter j) := by
  fin_cases j <;> rfl

def share (c : Contact) (slot : Fin 3) : ℝ :=
  WeightExpr.portion c slot ((WeightExpr.firstShare c).eval Root.exactRoot)
    ((WeightExpr.secondShare c).eval Root.exactRoot)

abbrev orbitMass := Root.orbitWeight

def criticalWeight (e : Rod) : ℝ :=
  let rod := rodAddress e
  let address := orbitAddress rod.source
  orbitMass address.1 / (address.2 : ℝ) * share (contacts rod.source) rod.slot

end
end DiskCovering.N24.Lower.Candidate
