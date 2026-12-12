module

public import DiskCovering.N26.Lower.B15.Priced.Catalog
public import DiskCovering.N26.Lower.B15.Priced.Rotation

@[expose] public section

namespace DiskCovering.N26.Lower.B15.Priced.Residual.B15Priced
open DiskCovering.N26.Lower.Exact (workingUpper)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (Rotation sqNorm)
open Macro.Residual.B15Macro DiskCovering.N26.Lower.Candidate Energy.Schur.Exact.HermitianSchur

def node (i : Pin) : Fin 16 := ⟨i.val+1,by omega⟩
inductive AnchorAngle where
  | common (j : Pin)
  | comparison (i j : Pin)
  deriving DecidableEq

def AnchorAngle.ends : AnchorAngle → Fin 16 × Fin 16
  | .common j => (0,node j)
  | .comparison i j => (node i,node j)

def AnchorAngle.low (c : Chart) : AnchorAngle → ℚ
  | .common j => c.lower j
  | .comparison i j => -c.entry j i

def AnchorAngle.high (c : Chart) : AnchorAngle → ℚ
  | .common j => c.upper j
  | .comparison i j => c.entry i j

noncomputable section
variable {R : ℝ} {D : RadialStrictVoronoiCover 26 R}

def actualAngles (c : Chart) (T : Realization D c.pattern) : Prop :=
  ∃ z : Fin 16 → Point, (∀ i,z (node i)=pinPoint T i) ∧ sqNorm (z 0)=1 ∧
    ∀ (a : AnchorAngle) (p : Rotation), p.valid=true → p.left≤a.low c → a.high c≤p.right →
      eval z (p.terms a.ends.1 a.ends.2)≤(p.upper:ℝ)

theorem all_rotations (c : Chart) (T : Realization D c.pattern) (cap : R≤workingUpper) : actualAngles c T := by
  obtain ⟨θ,points,pairBounds,centerBounds⟩ := chart_bounds c T cap
  let β := 2*Real.pi*reference θ
  let α : Fin 16 → ℝ := fun n => if h : n.val=0 then β else θ ⟨n.val-1,by omega⟩
  let z := fun n => unitAt (α n)
  have ref : α 0=β := by simp [α]
  have angle (i : Pin) : α (node i)=θ i := by simp [α,node]
  refine ⟨z,fun i => (congrArg unitAt (angle i)).trans (points i).symm,unitAt_norm _,?_⟩
  intro a p pass lo hi
  apply DiskCovering.N26.Lower.B15.Priced.Residual.B15Priced.Rotation.sound p z a.ends.1 a.ends.2 (α a.ends.1) (α a.ends.2) rfl rfl pass
  have low : (p.left:ℝ)≤(a.low c:ℝ) := by exact_mod_cast lo
  have high : (a.high c:ℝ)≤(p.right:ℝ) := by exact_mod_cast hi
  cases a with
  | common j =>
    rw [AnchorAngle.ends,ref,angle]
    have e : (θ j-β)/(2*Real.pi)=θ j/(2*Real.pi)-reference θ := by dsimp [β]; field_simp
    rw [e]
    exact ⟨low.trans (centerBounds j).1,(centerBounds j).2.trans high⟩
  | comparison i j =>
    rw [AnchorAngle.ends,angle,angle,sub_div]
    change (p.left:ℝ)≤((-c.entry j i : ℚ):ℝ) at low
    rw [Rat.cast_neg] at low
    change (c.entry i j:ℝ)≤(p.right:ℝ) at high
    exact ⟨by linarith only [low,pairBounds j i],(pairBounds i j).trans high⟩

end
end DiskCovering.N26.Lower.B15.Priced.Residual.B15Priced
