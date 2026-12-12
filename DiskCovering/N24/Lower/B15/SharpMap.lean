module

public import DiskCovering.N24.Lower.Candidate.Bernstein.WholeSimplex
public import DiskCovering.Energy.Analytic.RadialBoundaryArcBounds
public import DiskCovering.N24.Lower.Geometry.RadialBoundarySwitches

@[expose] public section

namespace DiskCovering.N24.Lower.B15.SharpMap
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (length_le_of_sq_le)
open DiskCovering.Geometry.UnitDiskVoronoi (VoronoiCell cell_distance_le)
open DiskCovering.N24.Lower.Candidate Candidate.CenterBalance DiskCovering.Geometry.UnitDiskVoronoi
noncomputable section

/-- All center images share the original site's coordinates, including when a
source triangle degenerates to an edge or a single site. -/
structure Frame {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) where
  site : Fin 24 → Fin D.m
  angle : ℕ → ℝ
  wrap : angle 15 = angle 0+2*Real.pi
  gaps : ∀ i : Anchor, angle (i.val+1)-angle i.val ∈ Set.Icc 0 (2*Real.arcsin D.rho)
  pose : Point → Point
  isometry : ∀ p q, sqDist (pose p) (pose q) = sqDist p q
  pin : Anchor → Point
  pin_eq : ∀ i, pose (pin i) = (Real.cos (angle i.val),Real.sin (angle i.val))
  first : ∀ i : Anchor, VoronoiCell D.center (site (i.castLE (by decide))) (pin i)
  second : ∀ i : Anchor, VoronoiCell D.center (site ((i+1).castLE (by decide))) (pin i)

inductive Pin where
  | anchor (a : Anchor)
  | site (s : Fin 24)
  | face (f : Fin 20)
  deriving DecidableEq, Repr
structure MapRow where
  place : Vertex → Pin
  face : Fin 20 → List (Fin 24)

def MapRow.incident (r : MapRow) (i j : Pin) : Bool :=
  match i,j with
  | .anchor a,.site v => decide (v.val=a.val ∨ v.val=(a.val+1)%15)
  | .face f,.site v => decide (v∈r.face f)
  | _,_ => false

def MapRow.check (r : MapRow) : Bool :=
  decide (∀ i : Anchor, r.place (Fin.castAdd 43 i) = .anchor i) &&
    decide (∀ e : Rod, r.incident (r.place (edges e).1) (r.place (edges e).2)=true)

def MapRow.reading {n : ℕ} {R : ℝ} (r : MapRow) {D : RadialStrictVoronoiCover n R}
    (F : Frame D) := ∀ i : Fin 20, ∃ f : D.Face, ∀ s∈r.face i, F.site s∈f.val

theorem physical {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) (F : Frame D)
    (r : MapRow) (h : r.check = true) (hface : r.reading F) : Nonempty (Physical D.rho) := by
  classical
  let fs (i : Fin 20) := Classical.choose (hface i)
  let pos : Pin → Point := fun p => match p with
    | .anchor i => F.pin i | .site j => D.center (F.site j) | .face f => D.witness (fs f)
  unfold MapRow.check at h
  obtain ⟨ha,he⟩ := Bool.and_eq_true_iff.mp h
  refine ⟨⟨F.angle,F.wrap,fun i => (F.gaps i).1,fun i => (F.gaps i).2,
    fun v => F.pose (pos (r.place v)),fun i => ?_,fun e => ?_⟩⟩
  · rw [of_decide_eq_true ha i]; exact F.pin_eq i
  · apply length_le_of_sq_le D.radius_nonneg
    change sqDist (F.pose _) (F.pose _) ≤ _
    rw [F.isometry]
    have H : r.incident (r.place (edges e).1) (r.place (edges e).2)=true := (of_decide_eq_true he) e
    generalize a : r.place (edges e).1 = p at H ⊢
    generalize b : r.place (edges e).2 = q at H ⊢
    cases p with
    | anchor i =>
      cases q with
      | anchor _ => simp only [MapRow.incident, Bool.false_eq_true] at H
      | face _ => simp only [MapRow.incident, Bool.false_eq_true] at H
      | site v =>
        unfold MapRow.incident at H
        rcases of_decide_eq_true H with hl|hr
        · have hv : v = i.castLE (by decide) := Fin.ext hl
          subst v
          exact cell_distance_le D.covering (F.first i)
        · have hv : v = (i+1).castLE (by decide) := Fin.ext (by
            change v.val=(i+1).val
            simpa [Fin.val_add] using hr)
          subst v
          exact cell_distance_le D.covering (F.second i)
    | site _ => cases q <;> simp only [MapRow.incident, Bool.false_eq_true] at H
    | face f =>
      cases q with
      | anchor _ => simp only [MapRow.incident, Bool.false_eq_true] at H
      | face _ => simp only [MapRow.incident, Bool.false_eq_true] at H
      | site v =>
        unfold MapRow.incident at H
        exact D.witness_rods (fs f) (Classical.choose_spec (hface f) v (of_decide_eq_true H))

theorem sharp_exit {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) (F : Frame D)
    (r : MapRow) (h : r.check=true) (hf : r.reading F) :
    radius ≤ D.rho := by
  obtain ⟨z⟩ := physical D F r h hf
  exact Candidate.Bernstein.physical_lower z

end
end DiskCovering.N24.Lower.B15.SharpMap
