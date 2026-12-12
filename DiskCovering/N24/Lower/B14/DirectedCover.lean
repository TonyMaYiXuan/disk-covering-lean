module

public import DiskCovering.N24.Lower.B14.ShellArea
public import DiskCovering.Exact.Certificate.DecodedBlocks
public import DiskCovering.Exact.Certificate.IndexedListBlocks
public import DiskCovering.Exact.Certificate.FinsetCheck

@[expose] public section

namespace DiskCovering.N24.Lower.B14
open Geometry.Radial (RadialStrictVoronoiCover)
open Geometry.Basic (sqNorm)
open Geometry.UnitDiskVoronoi Geometry.CentralPatch.CentralBarrier
noncomputable section

/-- Source triangle names are injective in their ordered center labels. -/
def tripleCode (a b c : Fin 24) : ℕ := (a.val*24+b.val)*24+c.val

theorem tripleCode_inj {a b c i j k : Fin 24} (h : tripleCode a b c = tripleCode i j k) :
    a=i ∧ b=j ∧ c=k := by
  unfold tripleCode at h
  have ha := a.isLt
  have hb := b.isLt
  have hc := c.isLt
  have hi := i.isLt
  have hj := j.isLt
  have hk := k.isLt
  exact ⟨Fin.ext (by omega),Fin.ext (by omega),Fin.ext (by omega)⟩

/-- Realizes the encoded triangle by three actual centers of one original
Voronoi face of this particular competitor. -/
def HasOriginalFace {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (site : Fin 24 ↪ Fin D.m) (code : ℕ) : Prop :=
  ∃ (a b c : Fin 24) (f : D.Face), a < b ∧ b < c ∧ code=tripleCode a b c ∧
    f.val = {site a,site b,site c}

structure Choice where
  required : List ℕ
  origin : Option (Fin 24)
  deriving DecidableEq

def Choice.permits (row : Choice) (src : List ℕ) (deep : Fin 24) : Bool :=
  row.required.all (fun f => decide (f ∈ src)) &&
    (row.origin.isNone || row.origin == some deep)

def Choice.Applies {n : ℕ} {R : ℝ} (row : Choice) (D : RadialStrictVoronoiCover n R)
    (site : Fin 24 ↪ Fin D.m) : Prop :=
  (∀ f ∈ row.required, HasOriginalFace D site f) ∧
    ∀ j, row.origin=some j → sqNorm (D.center (site j)) ≤ D.rho^2

theorem permits_sound {n : ℕ} {R : ℝ} {D : RadialStrictVoronoiCover n R}
    {site : Fin 24 ↪ Fin D.m} {row : Choice} {src : List ℕ} {deep : Fin 24}
    (h : row.permits src deep = true)
    (hsrc : ∀ f ∈ src, HasOriginalFace D site f)
    (hdeep : sqNorm (D.center (site deep)) ≤ D.rho^2) : row.Applies D site := by
  obtain ⟨hc,ho⟩ := Bool.and_eq_true_iff.mp h
  constructor
  · intro f hf
    exact hsrc f (of_decide_eq_true (List.all_eq_true.mp hc f hf))
  · intro j hj
    cases eq : row.origin with
    | none => simp [eq] at hj
    | some v =>
      have hv : v = deep := by simpa [eq] using ho
      have hvj : v = j := by simpa [eq] using hj
      simpa only [←hvj,hv] using hdeep

/-- Complete the one- or two-deep choice using the original center that
covers the origin. The alternatives do not share an assumed identity. -/
theorem selected_budget_sound {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (site : Fin 24 ↪ Fin D.m) (src : List ℕ) (deep : List (Fin 24)) (rows : List Choice)
    (hsmall : D.rho < 1/4)
    (hsrc : ∀ f ∈ src, HasOriginalFace D site f)
    (hlabels : ∀ i ∈ deepSites D.center, ∃ j ∈ deep, site j=i)
    (selection : deep.all (fun j => rows.any (fun row => row.permits src j)) = true)
    (budgets : ∀ row ∈ rows, row.Applies D site → False) : False := by
  obtain ⟨i,hi,hrod⟩ := deep_origin_rod D hsmall
  obtain ⟨j,hj,rfl⟩ := hlabels i hi
  obtain ⟨row,hr,hperm⟩ := List.any_eq_true.mp (List.all_eq_true.mp selection j hj)
  exact budgets row hr (permits_sound hperm hsrc hrod)

end
end DiskCovering.N24.Lower.B14
