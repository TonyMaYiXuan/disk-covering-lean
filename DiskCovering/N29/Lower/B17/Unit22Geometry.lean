module

public import DiskCovering.N29.Lower.B17.Unit22FaceArea
public import DiskCovering.N29.Lower.Classification.ArcLength
meta import DiskCovering.N29.Lower.B17.Unit22FaceArea
meta import DiskCovering.N29.Lower.Classification.ArcLength

@[expose] public section

/-! Consume stabilized original Voronoi witnesses and original boundary arcs
for the two switch families of the marked one-ear branch. -/

namespace DiskCovering.N29.Lower.B17.B17Unit22.SwitchMatrix
open Geometry.Basic (length sqNorm unitDisk_iff vsub)
open Geometry.UnitDiskVoronoi (cell_distance_le)
open DiskCovering.N29.Lower.Classification Geometry.Radial.UnitDiskVoronoi Geometry.UnitDiskVoronoi Geometry.Rod.TwoLayerBoundaryCount
open scoped BigOperators

def site (v : Nat) : Fin 29 := ⟨v%29,Nat.mod_lt _ (by decide)⟩

def rimOrder {n : Nat} (label : Fin 29 ↪ Fin n) (i : Fin 17) : Fin n :=
  label (site i.val)

def labelledTriangle {n : Nat} (label : Fin 29 ↪ Fin n) (vs : List Nat) : Finset (Fin n) :=
  vs.toFinset.image (fun v => label (site v))

def validFaces (cuts : List Int) : Bool :=
  let fs := faceSites faces cuts
  decide (fs.length = 39) && fs.all (fun vs => vs.all fun v => decide (v < 29))

private theorem switch_valid_faces :
    switchPackets.toList.all (fun pack => pack.cases.all fun c => validFaces c.word) = true := by
  native_decide

noncomputable section

theorem assigned_anchor (q : Fin 17 → Point) (d : Fin 29 → Point)
    (f : Fin 39 → Point) (i : Fin 17) : assignment q d f i.val = q i := by
  simp [assignment,i.isLt]

theorem assigned_center (q : Fin 17 → Point) (d : Fin 29 → Point)
    (f : Fin 39 → Point) (v : Nat) (h : v < 29) : assignment q d f (17+v) = d (site v) := by
  have lo : ¬17+v<17 := by omega
  have hi : 17+v<46 := by omega
  simp [assignment,site,lo,hi,Nat.mod_eq_of_lt h]

theorem assigned_witness (q : Fin 17 → Point) (d : Fin 29 → Point)
    (f : Fin 39 → Point) (i : Fin 39) : assignment q d f (46+i.val) = f i := by
  have h₁ : ¬46+i.val<17 := by omega
  have h₂ : ¬46+i.val<46 := by omega
  have h₃ : 46+i.val<85 := by omega
  simp [assignment,h₁,h₂,h₃]

def forward (t : TurnBox 17) (i : Fin 17) : ℝ := 2*Real.pi*arcGap t (i+1)

theorem from_original_arcs {n : Nat} {d : Fin n → Point} {o : Fin 17 → Fin n}
    {t : TurnBox 17} (H : StrictArcFamily o d t) (c : Fin 29 → Point) (f : Fin 39 → Point) :
    PhysicalGaps (assignment (switchPoint t) c f) (forward t) := by
  let next := fun i : Fin 17 => i+1
  have hnext (i : Fin 17) : next i = cycleNext i := rfl
  have hs : (∑ i,arcGap t (next i)) = ∑ i,arcGap t i :=
    Equiv.sum_comp (Equiv.addRight (1 : Fin 17)) (arcGap t)
  refine ⟨?_,?_,?_,?_⟩
  · intro i
    rw [assigned_anchor]
    exact boundaryPoint_sqNorm _
  · intro i
    exact ⟨mul_nonneg (by positivity) (H.gap_positive (next i)).le,
      mul_le_mul_of_nonneg_left (H.gap_capped (next i)).le (by positivity)⟩
  · change ∑ i,2*Real.pi*arcGap t (next i) = _
    rw [← Finset.mul_sum,hs,H.degree_one,mul_one]
  · intro i
    rw [assigned_anchor,assigned_anchor]
    change switchPoint t (next i) = rotatePoint (arcGap t (next i)) (switchPoint t i)
    rw [H.closed_arcs.switch_next (next i),H.closed_arcs.switch_next i,← hnext i]
    exact H.closed_arcs.arc_transport (next i)

/-- The original face/rim construction is independent of the price used below.
The two last equalities preserve the actual labels of both deep centers. -/
theorem realize_original_word_sites {n : Nat} {d : Fin n → Point} {r : ℝ}
    {mark : Fin n → Rim} {K : DiagramLabels n} {t : TurnBox 17}
    {label : Fin 29 ↪ Fin n} {w : List Int}
    (freq : Recurs d mark r K) (cover : covers n d r) (vf : validFaces w = true)
    (H : StrictArcFamily (rimOrder label) d t)
    (actualFaces : ∀ i : Fin 39, labelledTriangle label ((faceSites faces w).getD i.val []) ∈ K.1) :
    ∃ (p : Nat → Point) (g : Fin 17 → ℝ), PhysicalGaps p g ∧
      (∀ uv ∈ rods faces w, length (vsub (p uv.1) (p uv.2)) ≤ r) ∧
      p 44 = d (label (site 27)) ∧ p 45 = d (label (site 28)) ∧ (∀ j, sqNorm (p j) ≤ 1) ∧ (∀ v : Fin 29, p (17+v.val) = d (label v)) := by
  let fs := faceSites faces w
  let q := switchPoint t
  let e := fun i : Fin 29 => d (label i)
  change (decide (fs.length = 39) && fs.all (fun vs => vs.all fun v => decide (v < 29))) = true at vf
  have checks : decide (fs.length = 39) = true ∧
      fs.all (fun vs => vs.all fun v => decide (v < 29)) = true := Bool.and_eq_true_iff.mp vf
  obtain ⟨hlen,hbound⟩ := checks
  have num : fs.length = 39 := of_decide_eq_true hlen
  have has (i : Fin 39) : ∃ z : Point, sqNorm z ≤ 1 ∧ ∀ v ∈ fs.getD i.val [], length (vsub z (d (label (site v)))) ≤ r := by
    obtain ⟨_,z,hz,hn⟩ := freq.face_incidences (actualFaces i)
    refine ⟨z,(unitDisk_iff _).mp hz,?_⟩
    intro v hv
    apply length_le_radius_of_sqDist_le cover.1
    apply cell_distance_le cover
    refine ⟨hz,hn _ ?_⟩
    exact Finset.mem_image.mpr ⟨v,List.mem_toFinset.mpr hv,rfl⟩
  choose f hdisc hf using has
  let p := assignment q e f
  have rodsFit : ∀ uv ∈ rods faces w, length (vsub (p uv.1) (p uv.2)) ≤ r := by
    apply rods_of_contacts
    · intro j hj
      let i : Fin 17 := ⟨j,hj⟩
      have hnext : (cycleNext i).val = (j+1)%17 := rfl
      have rr := H.closed_arcs.switch_cells i
      have r₁ := length_le_radius_of_sqDist_le cover.1 (cell_distance_le cover rr.1)
      have r₂ := length_le_radius_of_sqDist_le cover.1 (cell_distance_le cover rr.2)
      have hq : p j = q i := assigned_anchor _ _ _ i
      rw [hq,show p (17+j) = e (site j) from assigned_center _ _ _ _ (by omega),
        show p (17+(j+1)%17) = e (site ((j+1)%17)) from assigned_center _ _ _ _ (by omega)]
      exact ⟨r₁,by simpa only [rimOrder,hnext] using r₂⟩
    · intro i vs hi v hv
      obtain ⟨hi',_⟩ := List.getElem?_eq_some_iff.mp hi
      have i39 : i < 39 := by change i < fs.length at hi'; omega
      let k : Fin 39 := ⟨i,i39⟩
      have vsEq : fs.getD k.val [] = vs := by rw [List.getD_eq_getElem?_getD]; simp [k,fs,hi]
      have hvm : vs ∈ fs := List.mem_iff_getElem?.mpr ⟨i,hi⟩
      have v29 : v < 29 := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp hbound vs hvm) v hv)
      have u₁ : p (46+i) = f k := assigned_witness _ _ _ k
      have u₂ : p (17+v) = e (site v) := assigned_center _ _ _ _ v29
      rw [u₁,u₂]
      exact hf k v (vsEq.symm ▸ hv)
  have deep₁ : p 44 = e (site 27) := assigned_center _ _ _ 27 (by decide)
  have deep₂ : p 45 = e (site 28) := assigned_center _ _ _ 28 (by decide)
  have centers (i : Fin n) : sqNorm (d i) ≤ 1 := by
    apply freq.at_original (A := {c | sqNorm (c i) ≤ 1}) (isClosed_le (by fun_prop [sqNorm]) continuous_const)
    intro c C ε ha _ _ _
    change sqNorm (c i) ≤ 1
    linarith [ha.normalized.radial_wall i,sq_nonneg (r+2*ε)]
  refine ⟨p,forward t,from_original_arcs H e f,rodsFit,deep₁,deep₂,?_,?_⟩
  · intro j
    dsimp only [p,assignment]
    split
    · exact (boundaryPoint_sqNorm _).le
    split
    · exact centers _
    split
    · exact hdisc _
    · norm_num [sqNorm]
  · intro v
    have eq : site v.val = v := Fin.ext (Nat.mod_eq_of_lt v.isLt)
    exact (assigned_center q e f v.val v.isLt).trans (by rw [eq])

theorem realize_original_word_bounded {n : Nat} {d : Fin n → Point} {r : ℝ}
    {mark : Fin n → Rim} {K : DiagramLabels n} {t : TurnBox 17}
    {label : Fin 29 ↪ Fin n} {w : List Int}
    (freq : Recurs d mark r K) (cover : covers n d r) (vf : validFaces w = true)
    (H : StrictArcFamily (rimOrder label) d t)
    (actualFaces : ∀ i : Fin 39, labelledTriangle label ((faceSites faces w).getD i.val []) ∈ K.1) :
    ∃ (p : Nat → Point) (g : Fin 17 → ℝ), PhysicalGaps p g ∧
      (∀ uv ∈ rods faces w, length (vsub (p uv.1) (p uv.2)) ≤ r) ∧
      p 44 = d (label (site 27)) ∧ p 45 = d (label (site 28)) ∧ ∀ j, sqNorm (p j) ≤ 1 := by
  obtain ⟨p,g,hg,rods,h₁,h₂,disk,_⟩ := realize_original_word_sites freq cover vf H actualFaces
  exact ⟨p,g,hg,rods,h₁,h₂,disk⟩

theorem realize_original_word {n : Nat} {d : Fin n → Point} {r : ℝ}
    {mark : Fin n → Rim} {K : DiagramLabels n} {t : TurnBox 17}
    {label : Fin 29 ↪ Fin n} {w : List Int}
    (freq : Recurs d mark r K) (cover : covers n d r) (vf : validFaces w = true)
    (H : StrictArcFamily (rimOrder label) d t)
    (actualFaces : ∀ i : Fin 39, labelledTriangle label ((faceSites faces w).getD i.val []) ∈ K.1) :
    ∃ (p : Nat → Point) (g : Fin 17 → ℝ), PhysicalGaps p g ∧
      (∀ uv ∈ rods faces w, length (vsub (p uv.1) (p uv.2)) ≤ r) ∧
      p 44 = d (label (site 27)) ∧ p 45 = d (label (site 28)) := by
  obtain ⟨p,g,hg,rods,h₁,h₂,_⟩ := realize_original_word_bounded freq cover vf H actualFaces
  exact ⟨p,g,hg,rods,h₁,h₂⟩

/-- A non-matrix consumer on an original closed cover. Membership in the
stabilized triangle set gives one real empty-circle witness for each original
face. The 17 directed owner labels identify the adjacent boundary contacts. -/
theorem exclude_original_switch {n : Nat} {d : Fin n → Point} {r : ℝ}
    {mark : Fin n → Rim} {K : DiagramLabels n} {t : TurnBox 17}
    {label : Fin 29 ↪ Fin n} {pack : Packet} {c : PaidWord}
    (freq : Recurs d mark r K) (cover : covers n d r) (cap : r ≤ (Root.cap : ℝ))
    (hp : pack ∈ switchPackets.toList) (hc : c ∈ pack.cases)
    (H : StrictArcFamily (rimOrder label) d t)
    (actualFaces : ∀ i : Fin 39,
      labelledTriangle label ((faceSites faces c.word).getD i.val []) ∈ K.1)
    (far : (3609/800 : ℝ)*max (length (d (label (site 27)))) (length (d (label (site 28)))) ≤ 3609/800-3)
    (total : (3609/800 : ℝ)*(length (d (label (site 27)))+length (d (label (site 28)))) ≤ 2) : False := by
  have vf := List.all_eq_true.mp (List.all_eq_true.mp switch_valid_faces pack hp) c hc
  obtain ⟨p,g,hg,hr,h₁,h₂⟩ := realize_original_word freq cover vf H actualFaces
  exact physical_switch_of_deep_radii hp hc cover.1 cap hr hg (by rwa [h₁,h₂]) (by rwa [h₁,h₂])

end
end DiskCovering.N29.Lower.B17.B17Unit22.SwitchMatrix
