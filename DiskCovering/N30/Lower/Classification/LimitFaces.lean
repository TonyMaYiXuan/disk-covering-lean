module

public import DiskCovering.N30.Lower.Classification.LimitDiagram
public import DiskCovering.N30.Lower.Classification.StrictCases

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.LimitDiagram
open DiskCovering.Geometry.Basic (cross dot dot_comm sqDist_pos sqNorm unitDisk_iff vsub)
open DiskCovering.Geometry.Rod (orient)
open DiskCovering.Geometry.UnitDiskVoronoi (VoronoiCell cell_distance_le private_centers_injective)
open Filter DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
open scoped Topology Classical
noncomputable section

variable {m : ℕ} {R : ℝ}

def vertices (t : Triple m) : Finset (Fin m) := {t.1,t.2.1,t.2.2}

theorem face_sample (D : Diagram m R) {t : Triple m} (ht : t ∈ (shape D).1) :
    ∃ f : D.val.Face, labels D f = t ∧ face (points D) t = D.val.witness f := by
  obtain ⟨f,_,hf⟩ := Finset.mem_image.mp ht
  have hex : ∃ f : D.val.Face, labels D f = t := ⟨f,hf⟩
  exact ⟨hex.choose,hex.choose_spec,by simp [face,points,hex]⟩

theorem face_rows (D : Diagram m R) {t : Triple m} (ht : t ∈ (shape D).1) :
    0 < orient (sites (points D) t.1) (sites (points D) t.2.1) (sites (points D) t.2.2) ∧
    ∀ j ∈ vertices t, sqDist (face (points D) t) (sites (points D) j) ≤ D.val.rho^2 ∧
      ∀ l, sqDist (face (points D) t) (sites (points D) j) ≤
        sqDist (face (points D) t) (sites (points D) l) := by
  obtain ⟨f,hf,hw⟩ := face_sample D ht
  rw [hw,← hf]
  constructor
  · simpa [sites,points,labels] using positiveTriangle_positive D.val.normalizedCover f
  intro j hj
  let tri := positiveTriangle f
  have hj' : Fin.cast D.property.symm j ∈ f.val := by
    rw [←positiveTriangle_vertices f]
    simp only [vertices,labels,Finset.mem_insert,Finset.mem_singleton] at hj
    rcases hj with h|h|h <;> subst j <;> simp [DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices]
  exact ⟨D.val.witness_rods f hj', fun l => (D.val.witness_nearest f hj').2 (Fin.cast D.property.symm l)⟩

theorem switch_rows (D : Diagram m R) (j : Fin m) {a b : Fin m} (h : (shape D).2 j = some (a,b)) :
    sqNorm (pin (points D) j) = 1 ∧
    ∀ i ∈ ({a,b} : Finset (Fin m)), sqDist (pin (points D) j) (sites (points D) i) ≤ D.val.rho^2 ∧
      ∀ l, sqDist (pin (points D) j) (sites (points D) i) ≤ sqDist (pin (points D) j) (sites (points D) l) := by
  change ownerPair D j = some (a,b) at h
  unfold ownerPair at h
  split at h
  next hj =>
    let k : Fin D.val.B := ⟨j.val,hj⟩
    have he := Option.some.inj h
    have h1 := (D.val.boundary.switch_cells k).1
    have h2 := (D.val.boundary.switch_cells k).2
    have ha := congrArg Prod.fst he
    have hb := congrArg Prod.snd he
    simp only at ha hb
    subst a
    subst b
    refine ⟨by simpa [pin,points,hj,k] using D.val.boundary.switch_unit k, ?_⟩
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · simpa [pin,sites,points,hj,k] using
        And.intro (cell_distance_le D.val.covering h1) (fun l : Fin m => h1.2 (Fin.cast D.property.symm l))
    · obtain rfl := Finset.mem_singleton.mp hi
      simpa [pin,sites,points,hj,k] using
        And.intro (cell_distance_le D.val.covering h2) (fun l : Fin m => h2.2 (Fin.cast D.property.symm l))
  next => cases h

private theorem distance_limit {u : ℕ → Slot m → Point} {p : Slot m → Point}
    (h : Tendsto u atTop (𝓝 p)) (a b : Slot m) :
    Tendsto (fun k => sqDist (u k a) (u k b)) atTop (𝓝 (sqDist (p a) (p b))) := by
  exact ((show Continuous (fun z : Slot m → Point => sqDist (z a) (z b)) by fun_prop [sqDist]).tendsto p).comp h

/-- Distinct equal-distance sites cannot become a flat triangle in a bounded
circumcenter limit. The two determinant identities eliminate the common normal. -/
theorem orient_ne_of_equal_distances (a b c w : Point) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h1 : sqDist w a = sqDist w b) (h2 : sqDist w a = sqDist w c) : orient a b c ≠ 0 := by
  intro hz
  let u := vsub b a
  let v := vsub c a
  let z := vsub w a
  have A : 0 < sqNorm u := sqDist_pos hab.symm
  have B : 0 < sqNorm v := sqDist_pos hac.symm
  have hu : dot z u = sqNorm u/2 := by
    dsimp [dot,sqNorm,vsub,z,u,sqDist] at h1 ⊢
    linarith only [h1]
  have hv : dot z v = sqNorm v/2 := by
    dsimp [dot,sqNorm,vsub,z,v,sqDist] at h2 ⊢
    linarith only [h2]
  have gram (p q s : Point) : sqNorm p*dot s q-dot p q*dot s p = cross p q*cross p s := by
    dsimp [sqNorm,dot,cross]; ring
  have p := gram u v z
  have q := gram v u z
  change cross u v=0 at hz
  have hneg : cross v u = 0 := by rw [show cross v u = -cross u v by dsimp [cross]; ring,hz,neg_zero]
  rw [hu,hv,hz,zero_mul] at p
  rw [hu,hv,hneg,zero_mul,dot_comm v u] at q
  have hA : sqNorm u*(sqNorm v-dot u v)=0 := by nlinarith only [p]
  have hB : sqNorm v*(sqNorm u-dot u v)=0 := by nlinarith only [q]
  have hA' := (mul_eq_zero.mp hA).resolve_left A.ne'
  have hB' := (mul_eq_zero.mp hB).resolve_left B.ne'
  have he : sqDist b c = sqNorm u + sqNorm v - 2*dot u v := by
    dsimp [sqDist,sqNorm,dot,u,v,vsub]; ring
  linarith only [hA', hB',he,sqDist_pos hbc]

theorem limit_contacts {ρ : ℝ} (M : StrictModel ρ) (t : Triple M.count)
    (ht : t ∈ (shape (M.trace 0)).1) :
    0 < orient (M.minimizer t.1) (M.minimizer t.2.1) (M.minimizer t.2.2) ∧
    ∀ j ∈ vertices t, sqDist (face M.positions t) (M.minimizer j) ≤ (optimalRadius M.count)^2 ∧
      VoronoiCell M.minimizer j (face M.positions t) := by
  rw [← M.trace_sites]
  have mem (k : ℕ) : t ∈ (shape (M.trace k)).1 := (M.frozen k).symm ▸ ht
  have rows (k : ℕ) := face_rows (M.trace k) (mem k)
  have hdist := distance_limit M.trace_points
  have data (j : Fin M.count) (hj : j ∈ vertices t) :
      sqDist (face M.positions t) (sites M.positions j) ≤ (optimalRadius M.count)^2 ∧
      VoronoiCell (sites M.positions) j (face M.positions t) := by
    refine ⟨le_of_tendsto_of_tendsto' (hdist _ _) (M.trace_minimum.pow 2)
      (fun k => ((rows k).2 j hj).1), ?_, ?_⟩
    · exact (unitDisk_iff _).mpr (le_of_tendsto_of_tendsto'
        (((show Continuous (fun p : Slot M.count → Point => sqNorm (face p t)) by fun_prop [face,sqNorm]).tendsto _).comp M.trace_points)
        tendsto_const_nhds (fun k => (unitDisk_iff _).mp (points_unit (M.trace k) (.inr (.inr t)))))
    · intro l
      exact le_of_tendsto_of_tendsto' (hdist _ _) (hdist _ _) (fun k => ((rows k).2 j hj).2 l)
  have orientation := (((show Continuous (fun p : Slot M.count → Point =>
    orient (sites p t.1) (sites p t.2.1) (sites p t.2.2)) by fun_prop [orient,cross,vsub,sites]).tendsto _).comp M.trace_points)
  have hpos := le_of_tendsto_of_tendsto' tendsto_const_nhds orientation (fun k => (rows k).1.le)
  have dA := (data t.1 (by simp [vertices])).2
  have dB := (data t.2.1 (by simp [vertices])).2
  have dC := (data t.2.2 (by simp [vertices])).2
  obtain ⟨f,hf,_⟩ := face_sample (M.trace 0) ht
  have hids : t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 := by
    have hh := positiveTriangle_valid (M.trace 0).val.normalizedCover f
    rw [←hf]
    simpa [labels] using And.intro hh.1.1 (And.intro hh.2.2.1.symm hh.2.1.1)
  have hinj : Function.Injective (sites M.positions) := M.trace_sites.symm ▸ private_centers_injective M.private_minimum
  exact ⟨lt_of_le_of_ne hpos (Ne.symm (orient_ne_of_equal_distances _ _ _ _ (hinj.ne hids.1)
    (hinj.ne hids.2.1) (hinj.ne hids.2.2) (le_antisymm (dA.2 _) (dB.2 _))
    (le_antisymm (dA.2 _) (dC.2 _)))), data⟩

theorem limit_switch {ρ : ℝ} (M : StrictModel ρ) (j a b : Fin M.count)
    (hab : (shape (M.trace 0)).2 j = some (a,b)) :
    sqNorm (pin M.positions j) = 1 ∧
    ∀ i ∈ ({a,b} : Finset (Fin M.count)),
      sqDist (pin M.positions j) (M.minimizer i) ≤ (optimalRadius M.count)^2 ∧
      VoronoiCell M.minimizer i (pin M.positions j) := by
  rw [←M.trace_sites]
  have rows (k : ℕ) := switch_rows (M.trace k) j ((M.frozen k).symm ▸ hab)
  have hn := (((show Continuous (fun p : Slot M.count → Point => sqNorm (pin p j)) by
    fun_prop [pin,sqNorm]).tendsto _).comp M.trace_points)
  have unit : sqNorm (pin M.positions j) = 1 := tendsto_nhds_unique hn
    (tendsto_const_nhds.congr (fun k => (rows k).1.symm))
  have hd := distance_limit M.trace_points
  refine ⟨unit, fun i hi => ⟨le_of_tendsto_of_tendsto' (hd _ _) (M.trace_minimum.pow 2)
    (fun k => ((rows k).2 i hi).1), (unitDisk_iff _).mpr unit.le, fun l =>
    le_of_tendsto_of_tendsto' (hd _ _) (hd _ _) (fun k => ((rows k).2 i hi).2 l)⟩⟩

/-- Interior radial wall on the very same limit centers that own the labelled
empty circumcircles. Strictness follows from the positive lower radius. -/
theorem minimum_wall {ρ : ℝ} (M : StrictModel ρ) (j : Fin M.count) :
    sqNorm (M.minimizer j) ≤ 1 - (optimalRadius M.count)^2 ∧ sqNorm (M.minimizer j) < 1 := by
  rw [← M.trace_sites]
  have h := le_of_tendsto_of_tendsto'
    (((show Continuous (fun p : Slot M.count → Point => sqNorm (sites p j)) by
      fun_prop [sites,sqNorm]).tendsto _).comp M.trace_points)
    (tendsto_const_nhds.sub (M.trace_minimum.pow 2))
    (fun k => ((M.trace k).val.radial_wall (Fin.cast (M.trace k).property.symm j)).le)
  have ha : 0 < optimalRadius M.count := lt_trans (by norm_num : (0:ℝ) < 1/5) M.above_fifth
  exact ⟨h,by linarith [sq_pos_of_pos ha]⟩

end
end DiskCovering.N30.Lower.Classification.LimitDiagram
