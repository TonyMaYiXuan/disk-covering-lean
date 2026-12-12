module

public import DiskCovering.N30.Lower.Classification.B16Profile.PathNet.Net
public import DiskCovering.N30.Lower.Classification.OwnerRealizations
public import DiskCovering.N30.Lower.Classification.ShortSeparator

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.B16Profile.PathNet.SixteenProfile.Net
open Root (upperRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles
noncomputable section

def carry (start i : Fin 16) : ℕ:=if start+i<start then 1 else 0
def seam (i : Fin 16) : ℕ:=if i+1 < i then 1 else 0

private theorem cyclic_carry : ∀ s i : Fin 16,
    carry s (i+1)+seam i=carry s i+seam (s+i) := by decide +kernel

def lifted (turn : Fin 16→ℝ) (s i : Fin 16) := turn (s+i)+(carry s i:ℝ)

private theorem shift_gap (turn : Fin 16→ℝ) (s i : Fin 16) :
    gap (lifted turn s) i=DiskCovering.N30.Lower.Classification.OwnerRealizations.gap turn (s+i) := by
  have h : (carry s (i+1):ℝ)+(seam i:ℝ)=(carry s i:ℝ)+(seam (s+i):ℝ) := by exact_mod_cast cyclic_carry s i
  have id (j : Fin 16) : (seam j:ℝ)=(if j+1<j then 1 else 0):=by unfold seam; split <;> norm_num
  rw [id,id] at h
  simp only [gap,lifted,DiskCovering.N30.Lower.Classification.OwnerRealizations.gap,←add_assoc s i 1]
  linarith only [h]

variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)

def pinIndex (hb : D.B=16) (s i : Fin 16) : Fin D.B := (s+i).cast hb.symm

def pinTurns (hb : D.B=16) (s : Fin 16) := lifted (DiskCovering.N30.Lower.Classification.OwnerRealizations.turn D (k:=15) hb) s

theorem pin_coordinate (hb : D.B=16) (s i : Fin 16) :
    D.boundary.switch (pinIndex D hb s i)=circle (2*Real.pi*pinTurns D hb s i) := by
  let a:=DiskCovering.N30.Lower.Classification.OwnerRealizations.turn D (k:=15) hb (s+i)
  have orig : D.boundary.switch (pinIndex D hb s i)=circle (2*Real.pi*a):=rfl
  rw [orig]
  change circle (2*Real.pi*a)=circle (2*Real.pi*(a+(carry s i:ℝ)))
  unfold carry
  split <;> norm_num [circle,mul_add,Real.cos_add_two_pi,Real.sin_add_two_pi]

theorem pin_bounds (hb : D.B=16) (hU : D.rho<upperRadius) (s i : Fin 16) :
    0≤gap (pinTurns D hb s) i ∧ gap (pinTurns D hb s) i≤7/100 := by
  rw [pinTurns,shift_gap,DiskCovering.N30.Lower.Classification.OwnerRealizations.gap_eq_arc D (k:=15) hb (by decide)]
  exact ⟨((Energy.Analytic.RadialStrictVoronoiCover.arc_pos D) _).le,(owner_arc_cap D hU _).le⟩

theorem pin_path (hb : D.B=16) (s : Fin D.B) (i : Fin 16) :
    pinIndex D hb (s.cast hb) i=DiskCovering.N30.Lower.Classification.ShortSeparator.path D s i.val := by
  apply Fin.ext
  rw [DiskCovering.N30.Lower.Classification.ShortSeparator.path,finRotate_iterate_val]
  change (s.val+i.val)%16=(s.val+i.val)%D.B
  exact congrArg (fun b : ℕ => (s.val + i.val) % b) hb.symm

/-- An arbitrary cyclic start is allowed. Every joint and site is taken from
the same diagram as all sixteen original switches. -/
def of_incident (hb : D.B=16) (hU : D.rho<upperRadius) (s : Fin D.B) {k : Fin 3} {t : Word}
    (nodes : Node→DiskCovering.N30.Lower.Classification.OwnerRealizations.Node D)
    (pinSite : ∀ i : Fin 16,nodes (node i.val)=.pin (DiskCovering.N30.Lower.Classification.ShortSeparator.path D s i.val))
    (marks : ∀ e∈edges k t, DiskCovering.N30.Lower.Classification.OwnerRealizations.Incident D (nodes e.1) (nodes e.2)) : System k t where
  z j:=(nodes j).point
  pins:=pinTurns D hb (s.cast hb)
  pin i:=by rw [pinSite,←pin_path D hb s i]; exact pin_coordinate D hb (s.cast hb) i
  bounds:=pin_bounds D hb hU (s.cast hb)
  rod e he:=(marks e he).bound.trans (pow_le_pow_left₀ D.radius_nonneg hU.le _)

end
end DiskCovering.N30.Lower.Classification.B16Profile.PathNet.SixteenProfile.Net
