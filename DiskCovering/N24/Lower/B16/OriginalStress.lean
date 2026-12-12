module

public import DiskCovering.N24.Lower.B16.AnchorObjective
public import DiskCovering.N24.Lower.Exact.Kernels.DirectedSpan

@[expose] public section

namespace DiskCovering.N24.Lower.B16
open DiskCovering.N24.Lower.Minimality (comparisonQ comparisonRadius)
open DiskCovering.Geometry.Basic (sqNorm)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.UnitDiskVoronoi (cell_distance_le)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.N24.Lower.Exact.Kernels DiskCovering.N24.Lower.Exact.Kernels.SignedBudget
open scoped BigOperators
noncomputable section

/-- A pin is identified with an actual original face or a boundary switch.
All labels of each priced group refer to the same physical pin. -/
def PinsOnCover {n k : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (z : Fin k → Point) (g : Group k) : Prop :=
  (∃ i : Fin D.B, z g.witness = D.boundary.switch i ∧ ∀ j p, (j,p) ∈ g.prices →
    z j = D.center (D.boundary.owner i) ∨ z j = D.center (D.boundary.owner (D.boundary.next i))) ∨
  (∃ f : D.Face, z g.witness = D.witness f ∧
    ∀ j p, (j,p) ∈ g.prices → ∃ i ∈ f.val, z j = D.center i)

theorem pins_have_one_radius {n k : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (z : Fin k → Point) (g : Group k) (h : PinsOnCover D z g) :
    ∃ t : ℝ, t ≤ D.rho^2 ∧ ∀ j p, (j,p) ∈ g.prices → sqDist (z g.witness) (z j) = t := by
  rcases h with ⟨i,hw,hl⟩ | ⟨f,hw,hl⟩
  · obtain ⟨ha,hb⟩ := D.boundary.switch_cells i
    refine ⟨_,cell_distance_le D.covering ha,?_⟩
    intro j p hp
    rw [hw]
    rcases hl j p hp with eq | eq
    · rw [eq]
    · rw [eq]
      exact le_antisymm (hb.2 _) (ha.2 _)
  · let a := f.labels 0
    have ha : a ∈ f.val := f.labels_mem 0
    refine ⟨_,D.witness_rods f ha,?_⟩
    intro j p hp
    obtain ⟨i,hi,eq⟩ := hl j p hp
    rw [hw,eq]
    exact D.witness_equal_distance f hi ha

/-- Original consecutive boundary anchors, in the row's own coordinate
numbering. The index equality binds the polygon edge order including wrap. -/
def OriginalPolygon {n k : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (z : Fin k → Point) (poly : List (Fin k × Fin k)) : Prop :=
  ∃ e : Fin D.B → Fin k × Fin k, poly = List.ofFn e ∧
    ∀ i, z (e i).1 = boundaryPoint (D.boundary.turns i.castSucc) ∧ z (e i).2 = D.boundary.switch i

theorem original_floor {n k : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (z : Fin k → Point) (p : List (Fin k × Fin k)) (hp : OriginalPolygon D z p)
    (hρ : D.rho ≤ comparisonRadius) (hb : D.B = 16) :
    (energyFloor : ℝ) ≤ (p.map (edgeEnergy z)).sum := by
  obtain ⟨e,rfl,hh⟩ := hp
  rw [List.map_ofFn, List.sum_ofFn]
  apply (original_polygon_floor D hρ hb).trans_eq
  apply Finset.sum_congr rfl
  intro i _
  simp only [Function.comp_apply,edgeEnergy,(hh i).1,(hh i).2]

/-- All hypotheses describe named original pins or the scalar turn window.
The checked Schur matrix uses these same coordinates. -/
theorem excludes_original {n k : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
    (hρ : D.rho ≤ comparisonRadius) (hb : D.B = 16) (c : Stress k)
    (hc : c.check comparisonQ energyFloor = true) (z : Fin k → Point)
    (rods : ∀ g ∈ c.rods, PinsOnCover D z g)
    (units : ∀ e ∈ c.units, ∃ i, z e.1 = D.boundary.switch i)
    (origin : ∀ e ∈ c.inner, ∃ i, z e.1 = D.center i ∧ sqDist (0,0) (D.center i) ≤ D.rho^2)
    (proj : ∀ s ∈ c.spans, ∃ q : DiskCovering.N24.Lower.Exact.Kernels.DirectedSpan.Certificate, ∃ u v : ℝ,
      DiskCovering.N24.Lower.Exact.Kernels.DirectedSpan.check q = true ∧ s.cosCoeff=q.x ∧ s.sinCoeff=q.y ∧ s.lower=q.b ∧
      z s.left=boundaryPoint u ∧ z s.right=boundaryPoint v ∧
      v-u ∈ Set.Icc (q.lo:ℝ) q.hi)
    (polygon : OriginalPolygon D z c.polygon) : False := by
  have hu : D.rho^2 ≤ (comparisonQ:ℝ)^2 :=
    sq_le_sq' (by dsimp [comparisonRadius] at hρ; linarith [D.radius_nonneg]) hρ
  apply DiskCovering.N24.Lower.Exact.Kernels.SignedBudget.sound c hc z
  · intro g hg
    obtain ⟨r,hr,he⟩ := pins_have_one_radius D z g (rods g hg)
    exact ⟨r,hr.trans hu,he⟩
  · intro e he
    obtain ⟨i,hi⟩ := units e he
    rw [hi]
    exact D.boundary.switch_unit _
  · intro e he
    obtain ⟨i,rfl',hi⟩ := origin e he
    rw [rfl']
    apply le_trans _ hu
    convert hi using 1; dsimp [sqNorm,sqDist]; ring
  · intro s hs
    obtain ⟨q,u,v,hq,hx,hy,hb',hl,hr,hgap⟩ := proj s hs
    simpa [projection,hx,hy,hb',hl,hr] using DiskCovering.N24.Lower.Exact.Kernels.DirectedSpan.on_boundary q hq hgap
  · exact original_floor D z c.polygon polygon hρ hb

end
end DiskCovering.N24.Lower.B16
