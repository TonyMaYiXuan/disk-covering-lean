module

public import DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink
public import DiskCovering.Geometry.FiniteComplex.FiniteSectorPacking
public import DiskCovering.Geometry.Circle.CircleTriangleSine
public import DiskCovering.Geometry.Radial.RadialProjectionNonexpansive
public import DiskCovering.Geometry.Wheel.FiniteWheelArea

@[expose] public section

/-!
Actual closed-star angle and opposite-edge budgets.

The cone between the other two sites of a face is a normal cone of the
central Voronoi cell at the SAME face witness.  Overlapping positive cones
force the two witnesses to coincide, hence the two faces coincide.  Finite
sector packing supplies the full angle budget without an assumed winding
or a supplied geometric ordering of the neighbor cycle.  The opposite-edge
length then uses the actual three equidistances, not merely three rods.
-/

namespace DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarBudget
open DiskCovering.Geometry.Radial (sqDist_swap)
open DiskCovering.Geometry.Basic (cross dot length length_nonneg length_sq length_vsub_swap sqDist_pos vadd vsmul vsub)

open Radial.RadialNormalization Basic.VectorAngle FiniteComplex.FiniteSectorPacking
open scoped BigOperators Classical
noncomputable section

abbrev IncidentFace {n : ℕ} (c : Fin n → Point) (z : Fin n) :=
  {f : VoronoiFace c // z∈f.val}

def otherSet {n : ℕ} {c : Fin n → Point} {z : Fin n} (f : IncidentFace c z) :
    Finset (Fin n) := f.val.val.erase z

theorem other_card {n : ℕ} {c : Fin n → Point} {z : Fin n} (f : IncidentFace c z) :
    (otherSet f).card=2 := by
  have h := Finset.card_erase_add_one f.property
  rw [f.val.card] at h
  dsimp [otherSet]
  omega

def other {n : ℕ} {c : Fin n → Point} {z : Fin n} (f : IncidentFace c z) :
    Fin 2 ↪o Fin n := (otherSet f).orderEmbOfFin (other_card f)

theorem other_mem {n : ℕ} {c : Fin n → Point} {z : Fin n}
    (f : IncidentFace c z) (i : Fin 2) : other f i∈f.val.val :=
  (Finset.mem_erase.mp ((otherSet f).orderEmbOfFin_mem (other_card f) i)).2

theorem other_ne {n : ℕ} {c : Fin n → Point} {z : Fin n}
    (f : IncidentFace c z) (i : Fin 2) : other f i≠z :=
  (Finset.mem_erase.mp ((otherSet f).orderEmbOfFin_mem (other_card f) i)).1

theorem other_distinct {n : ℕ} {c : Fin n → Point} {z : Fin n}
    (f : IncidentFace c z) : other f 0≠other f 1 := (other f).injective.ne (by decide)

theorem face_eq {n : ℕ} {c : Fin n → Point} {z : Fin n} (f : IncidentFace c z) :
    f.val.val={z,other f 0,other f 1} := by
  have hsub : ({z,other f 0,other f 1} : Finset (Fin n))⊆f.val.val := by
    intro i hi
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl
    · exact f.property
    · exact other_mem f 0
    · exact other_mem f 1
  apply (Finset.eq_of_subset_of_card_le hsub ?_).symm
  rw [f.val.card]
  simp [Ne.symm (other_ne f 0),Ne.symm (other_ne f 1),other_distinct f]

def ray₀ {n : ℕ} {c : Fin n → Point} {z : Fin n} (f : IncidentFace c z) : Point :=
  vsub (c (other f 0)) (c z)
def ray₁ {n : ℕ} {c : Fin n → Point} {z : Fin n} (f : IncidentFace c z) : Point :=
  vsub (c (other f 1)) (c z)
def faceAngle {n : ℕ} {c : Fin n → Point} {z : Fin n} (f : IncidentFace c z) : ℝ :=
  angle (ray₀ f) (ray₁ f)
def oppositeLength {n : ℕ} {c : Fin n → Point} {z : Fin n}
    (f : IncidentFace c z) : ℝ := length (vsub (c (other f 0)) (c (other f 1)))
def faceRadius {n : ℕ} {c : Fin n → Point} {z : Fin n}
    (f : IncidentFace c z) : ℝ := length (vsub (c z) f.val.witness)

theorem face_cross_ne {n : ℕ} {c : Fin n → Point} {r : ℝ}
    (h : NormalizedCover c r) {z : Fin n} (f : IncidentFace c z) :
    cross (ray₀ f) (ray₁ f)≠0 :=
  h.no_three_collinear z (other f 0) (other f 1)
    (other_ne f 0).symm (other_distinct f) (other_ne f 1).symm

theorem normal_support {n : ℕ} {c : Fin n → Point} {z a : Fin n} {p q : Point}
    (hpz : VoronoiCell c z p) (hpa : VoronoiCell c a p)
    (hqz : VoronoiCell c z q) : dot (vsub q p) (vsub (c a) (c z))≤0 := by
  have heq := le_antisymm (hpz.2 a) (hpa.2 z)
  have hineq := hqz.2 a
  have hid : 2*dot (vsub q p) (vsub (c a) (c z))=
      (sqDist q (c z)-sqDist q (c a))-(sqDist p (c z)-sqDist p (c a)) := by
    dsimp [dot,vsub,sqDist]
    ring
  rw [heq] at hid
  linarith

theorem cone_support {n : ℕ} {c : Fin n → Point} {r : ℝ}
    (h : NormalizedCover c r) {z : Fin n} (f : IncidentFace c z)
    {q w : Point} (hq : VoronoiCell c z q)
    (hw : PositiveCone (ray₀ f) (ray₁ f) w) :
    dot (vsub q f.val.witness) w≤0 := by
  obtain ⟨a,b,ha,hb,rfl⟩ := hw
  have h₀ := normal_support (f.val.witness_mem h.no_three_collinear z f.property)
    (f.val.witness_mem h.no_three_collinear _ (other_mem f 0)) hq
  have h₁ := normal_support (f.val.witness_mem h.no_three_collinear z f.property)
    (f.val.witness_mem h.no_three_collinear _ (other_mem f 1)) hq
  have he : dot (vsub q f.val.witness) (vadd (vsmul a (ray₀ f)) (vsmul b (ray₁ f)))=
      a*dot (vsub q f.val.witness) (ray₀ f)+b*dot (vsub q f.val.witness) (ray₁ f) := by
    dsimp [dot,vadd,vsmul]
    ring
  rw [he]
  exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha.le h₀)
    (mul_nonpos_of_nonneg_of_nonpos hb.le h₁)

theorem cones_disjoint {n : ℕ} {c : Fin n → Point} {r : ℝ}
    (h : NormalizedCover c r) {z : Fin n}
    (f g : IncidentFace c z) (hfg : f≠g) (w : Point)
    (hf : PositiveCone (ray₀ f) (ray₁ f) w)
    (hg : PositiveCone (ray₀ g) (ray₁ g) w) : False := by
  let p := f.val.witness
  let q := g.val.witness
  have hp : VoronoiCell c z p := f.val.witness_mem h.no_three_collinear z f.property
  have hq : VoronoiCell c z q := g.val.witness_mem h.no_three_collinear z g.property
  have hneg := cone_support h f hq hf
  have hpos := cone_support h g hp hg
  have hswap : dot (vsub p q) w= -dot (vsub q p) w := by dsimp [dot,vsub]; ring
  change dot (vsub q p) w≤0 at hneg
  change dot (vsub p q) w≤0 at hpos
  rw [hswap] at hpos
  have hzero : dot (vsub q p) w=0 := by linarith
  obtain ⟨a,b,ha,hb,hw⟩ := hf
  have h₀ : dot (vsub q p) (ray₀ f)≤0 := normal_support hp
    (f.val.witness_mem h.no_three_collinear _ (other_mem f 0)) hq
  have h₁ : dot (vsub q p) (ray₁ f)≤0 := normal_support hp
    (f.val.witness_mem h.no_three_collinear _ (other_mem f 1)) hq
  have hsum : a*dot (vsub q p) (ray₀ f)+b*dot (vsub q p) (ray₁ f)=0 := by
    rw [hw] at hzero
    convert hzero using 1
    dsimp [dot,vadd,vsmul]
    ring
  have h₀eq : dot (vsub q p) (ray₀ f)=0 := by
    apply le_antisymm h₀
    by_contra! hbad
    have hstrict := mul_neg_of_pos_of_neg ha hbad
    have hle := mul_nonpos_of_nonneg_of_nonpos hb.le h₁
    linarith
  have h₁eq : dot (vsub q p) (ray₁ f)=0 := by
    apply le_antisymm h₁
    by_contra! hbad
    have hstrict := mul_neg_of_pos_of_neg hb hbad
    have hle := mul_nonpos_of_nonneg_of_nonpos ha.le h₀
    linarith
  have hcross := face_cross_ne h f
  have hx : cross (ray₀ f) (ray₁ f)*(q.1-p.1)=0 := by
    have hid : cross (ray₀ f) (ray₁ f)*(q.1-p.1)=
        dot (vsub q p) (ray₀ f)*(ray₁ f).2-
        dot (vsub q p) (ray₁ f)*(ray₀ f).2 := by
      dsimp [cross,dot,vsub]
      ring
    rw [hid,h₀eq,h₁eq]
    ring
  have hy : cross (ray₀ f) (ray₁ f)*(q.2-p.2)=0 := by
    have hid : cross (ray₀ f) (ray₁ f)*(q.2-p.2)=
        dot (vsub q p) (ray₁ f)*(ray₀ f).1-
        dot (vsub q p) (ray₀ f)*(ray₁ f).1 := by
      dsimp [cross,dot,vsub]
      ring
    rw [hid,h₀eq,h₁eq]
    ring
  have hpq : p=q := by
    have hx' := (mul_eq_zero.mp hx).resolve_left hcross
    have hy' := (mul_eq_zero.mp hy).resolve_left hcross
    apply Prod.ext <;> linarith
  have hfaces : f.val=g.val := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFace.witness_injective
    h.no_three_collinear h.no_four_cocircular h.no_boundary_circumcenter hpq
  exact hfg (Subtype.ext hfaces)

/-- The sum covers every original face incident to z, with no repeated
face and no cyclic-order or total-turn premise. -/
theorem angle_budget {n : ℕ} {c : Fin n → Point} {r : ℝ}
    (h : NormalizedCover c r) (z : Fin n) :
    (∑ f : IncidentFace c z, faceAngle f)≤2*Real.pi := by
  classical
  cases isEmpty_or_nonempty (IncidentFace c z) with
  | inl he =>
      let := he
      simp only [Finset.univ_eq_empty,Finset.sum_empty]
      positivity
  | inr he =>
      let := he
      let e := Fintype.equivFin (IncidentFace c z)
      have hk : 0<Fintype.card (IncidentFace c z) := Fintype.card_pos
      have hsum := FiniteComplex.FiniteSectorPacking.angle_sum_le_two_pi hk
        (fun i => ray₀ (e.symm i)) (fun i => ray₁ (e.symm i))
        (fun i => face_cross_ne h (e.symm i))
        (fun i j hij w hi hj => cones_disjoint h (e.symm i) (e.symm j)
          (fun heq => hij (e.symm.injective heq)) w hi hj)
      change (∑ i, faceAngle (e.symm i))≤2*Real.pi at hsum
      rw [Equiv.sum_comp e.symm faceAngle] at hsum
      exact hsum

theorem radius_bound {n : ℕ} {c : Fin n → Point} {r : ℝ}
    (h : NormalizedCover c r) {z : Fin n} (f : IncidentFace c z) :
    0≤faceRadius f ∧ faceRadius f≤r := by
  have hdist := cell_distance_le h.covering
    (f.val.witness_mem h.no_three_collinear z f.property)
  have he : (faceRadius f)^2=sqDist f.val.witness (c z) := by
    unfold faceRadius
    rw [length_sq]
    exact sqDist_swap _ _
  have hn : 0≤faceRadius f := length_nonneg _
  exact ⟨hn,by nlinarith [h.covering.1]⟩

theorem face_equidistances {n : ℕ} {c : Fin n → Point} {r : ℝ}
    (h : NormalizedCover c r) {z : Fin n} (f : IncidentFace c z) :
    sqDist (c z) f.val.witness=(faceRadius f)^2 ∧
    sqDist (c (other f 0)) f.val.witness=(faceRadius f)^2 ∧
    sqDist (c (other f 1)) f.val.witness=(faceRadius f)^2 := by
  have hz := f.val.witness_mem h.no_three_collinear z f.property
  have h₀ := f.val.witness_mem h.no_three_collinear _ (other_mem f 0)
  have h₁ := f.val.witness_mem h.no_three_collinear _ (other_mem f 1)
  have he : sqDist (c z) f.val.witness=(faceRadius f)^2 :=
    (length_sq (vsub (c z) f.val.witness)).symm
  refine ⟨he,?_,?_⟩
  · rw [sqDist_swap,le_antisymm (h₀.2 z) (hz.2 (other f 0)),←sqDist_swap]
    exact he
  · rw [sqDist_swap,le_antisymm (h₁.2 z) (hz.2 (other f 1)),←sqDist_swap]
    exact he

/-- True sine law for the physical edge opposite z in its actual face. -/
theorem opposite_sine {n : ℕ} {c : Fin n → Point} {r : ℝ}
    (h : NormalizedCover c r) {z : Fin n} (f : IncidentFace c z) :
    oppositeLength f=2*faceRadius f*Real.sin (faceAngle f) := by
  obtain ⟨hz,ha,hb⟩ := face_equidistances h f
  have hcross := face_cross_ne h f
  have hl₀ : 0<length (ray₀ f) := by
    apply Real.sqrt_pos.mpr
    exact sqDist_pos (fun he => (other_ne f 0) (h.distinct he))
  have hl₁ : 0<length (ray₁ f) := by
    apply Real.sqrt_pos.mpr
    exact sqDist_pos (fun he => (other_ne f 1) (h.distinct he))
  by_cases hp : 0≤cross (ray₀ f) (ray₁ f)
  · exact Circle.CircleTriangleSine.chord_eq_two_radius_sine (radius_bound h f).1
      hz ha hb hl₀ hl₁ (angle_mem_Icc _ _) (cross_eq_of_nonneg hp)
  · have hrev : 0≤cross (ray₁ f) (ray₀ f) := by
      have he : cross (ray₁ f) (ray₀ f)= -cross (ray₀ f) (ray₁ f) := by
        dsimp [cross]; ring
      rw [he]
      linarith
    have hh := Circle.CircleTriangleSine.chord_eq_two_radius_sine (radius_bound h f).1
      hz hb ha hl₁ hl₀ (angle_mem_Icc _ _) (cross_eq_of_nonneg hrev)
    simpa only [faceAngle,oppositeLength,ray₀,ray₁,angle_symm,
      length_vsub_swap] using hh

theorem chord_ratio_le_sine {n : ℕ} {c : Fin n → Point} {r U : ℝ}
    (h : NormalizedCover c r) (hU : 0<U) (hrU : r≤U)
    {z : Fin n} (f : IncidentFace c z) :
    oppositeLength f/(2*U)≤Real.sin (faceAngle f) := by
  have hsin := Real.sin_nonneg_of_nonneg_of_le_pi
    (angle_mem_Icc (ray₀ f) (ray₁ f)).1 (angle_mem_Icc (ray₀ f) (ray₁ f)).2
  change 0 ≤ Real.sin (faceAngle f) at hsin
  have hrad := (radius_bound h f).2.trans hrU
  apply (div_le_iff₀ (by positivity : 0<2*U)).mpr
  rw [opposite_sine h f]
  nlinarith [mul_nonneg (sub_nonneg.mpr hrad) hsin]

theorem normalized_chord_mem {n : ℕ} {c : Fin n → Point} {r U : ℝ}
    (h : NormalizedCover c r) (hU : 0<U) (hrU : r≤U)
    {z : Fin n} (f : IncidentFace c z) :
    oppositeLength f/(2*U)∈Set.Icc (0 : ℝ) 1 :=
  ⟨div_nonneg (length_nonneg _) (by positivity),
    (chord_ratio_le_sine h hU hrU f).trans (Real.sin_le_one _)⟩

theorem edge_arcsin_le {n : ℕ} {c : Fin n → Point} {r U : ℝ}
    (h : NormalizedCover c r) (hU : 0<U) (hrU : r≤U)
    {z : Fin n} (f : IncidentFace c z) :
    Real.arcsin (oppositeLength f/(2*U))≤faceAngle f := by
  by_cases ha : faceAngle f≤Real.pi/2
  · have hh := Real.arcsin_le_arcsin (chord_ratio_le_sine h hU hrU f)
    have ha0 : 0 ≤ faceAngle f := (angle_mem_Icc (ray₀ f) (ray₁ f)).1
    rw [Real.arcsin_sin (by linarith [Real.pi_pos] : -(Real.pi/2)≤faceAngle f) ha] at hh
    exact hh
  · exact (Real.arcsin_le_pi_div_two _).trans (le_of_not_ge ha)

/-- The actual arcsine edge resource used by E/J phase prices.  Principal
arcsine is only bounded above by the true face angle, including obtuse faces. -/
theorem arcsin_budget {n : ℕ} {c : Fin n → Point} {r U : ℝ}
    (h : NormalizedCover c r) (hU : 0<U) (hrU : r≤U) (z : Fin n) :
    (∑ f : IncidentFace c z, Real.arcsin (oppositeLength f/(2*U)))≤2*Real.pi :=
  (Finset.sum_le_sum (fun f _ => edge_arcsin_le h hU hrU f)).trans (angle_budget h z)

theorem phase_budget {n : ℕ} {c : Fin n → Point} {r U : ℝ}
    (h : NormalizedCover c r) (hU : 0<U) (hrU : r≤U) (z : Fin n) :
    (∑ f : IncidentFace c z, Real.arcsin (oppositeLength f/(2*U))/Real.pi)≤2 := by
  rw [←Finset.sum_div]
  exact (div_le_iff₀ Real.pi_pos).mpr (by simpa [mul_comm] using arcsin_budget h hU hrU z)

theorem phase_mem {n : ℕ} {c : Fin n → Point} {r U : ℝ}
    (h : NormalizedCover c r) (hU : 0<U) (hrU : r≤U)
    {z : Fin n} (f : IncidentFace c z) :
    Real.arcsin (oppositeLength f/(2*U))/Real.pi∈Set.Icc (0 : ℝ) (1/2) := by
  have hx := normalized_chord_mem h hU hrU f
  have hlo : 0≤Real.arcsin (oppositeLength f/(2*U)) := by
    simpa only [Real.arcsin_zero] using Real.arcsin_le_arcsin hx.1
  have hhi := Real.arcsin_le_pi_div_two (oppositeLength f/(2*U))
  exact ⟨div_nonneg hlo Real.pi_pos.le,
    (div_le_iff₀ Real.pi_pos).mpr (by linarith [hhi])⟩

theorem normalized_length_mem {n : ℕ} {c : Fin n → Point} {r U : ℝ}
    (h : NormalizedCover c r) (hU : 0<U) (hrU : r≤U)
    {z : Fin n} (f : IncidentFace c z) :
    oppositeLength f/U∈Set.Icc (0 : ℝ) 2 := by
  have hh := normalized_chord_mem h hU hrU f
  have he : oppositeLength f/U=2*(oppositeLength f/(2*U)) := by ring
  rw [he]
  constructor <;> linarith [hh.1,hh.2]

/-- Double-count actual face-neighbor incidences.  Every face has two
other labels, and every actual interior edge has exactly two faces. -/
theorem incident_card_eq_neighbor_card {n : ℕ} {c : Fin n → Point} {r : ℝ}
    (h : NormalizedCover c r) {z : Fin n} (hz : z∉unitBoundaryCells c) :
    Fintype.card (IncidentFace c z)=(DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors c z).card := by
  classical
  let N := DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink.Neighbor c z
  have row (f : IncidentFace c z) :
      (Finset.univ.filter (fun j : N => j.val∈f.val.val)).card=2 := by
    let a : N := ⟨other f 0,(other_ne f 0).symm,f.val.witness,
      f.val.witness_mem h.no_three_collinear z f.property,
      f.val.witness_mem h.no_three_collinear _ (other_mem f 0)⟩
    let b : N := ⟨other f 1,(other_ne f 1).symm,f.val.witness,
      f.val.witness_mem h.no_three_collinear z f.property,
      f.val.witness_mem h.no_three_collinear _ (other_mem f 1)⟩
    have hab : a≠b := by
      intro he
      have hv : a.val = b.val := congrArg (fun j : N => j.val) he
      exact other_distinct f hv
    have he : Finset.univ.filter (fun j : N => j.val∈f.val.val)={a,b} := by
      ext j
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,
        Finset.mem_insert,Finset.mem_singleton,face_eq]
      constructor
      · intro hj
        rcases hj with hj | hj | hj
        · exact False.elim (j.property.1 hj.symm)
        · exact Or.inl (Subtype.ext hj)
        · exact Or.inr (Subtype.ext hj)
      · rintro (rfl | rfl)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
    rw [he]
    simp [hab]
  have col (j : N) :
      (Finset.univ.filter (fun f : IncidentFace c z => j.val∈f.val.val)).card=2 := by
    let T := Finset.univ.filter (fun f : IncidentFace c z => j.val∈f.val.val)
    let S := Finset.univ.filter (fun f : VoronoiFace c => z∈f.val ∧ j.val∈f.val)
    have himage : T.image Subtype.val=S := by
      ext f
      simp only [T,S,Finset.mem_image,Finset.mem_filter,Finset.mem_univ,true_and]
      constructor
      · rintro ⟨g,hg,rfl⟩
        exact ⟨g.property,hg⟩
      · rintro ⟨hfg,hfj⟩
        exact ⟨⟨f,hfg⟩,hfj,rfl⟩
    have hc : T.card=S.card := by
      rw [←himage,Finset.card_image_of_injective _ Subtype.val_injective]
    exact hc.trans (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink.interior_pair_faces_card h hz j.property)
  have hcount : 2*Fintype.card (IncidentFace c z)=2*Fintype.card N := by
    calc
      _ = ∑ _f : IncidentFace c z,(2 : ℕ) := by simp [Nat.mul_comm]
      _ = ∑ f : IncidentFace c z, ∑ j : N, if j.val∈f.val.val then (1 : ℕ) else 0 := by
        apply Finset.sum_congr rfl
        intro f _
        rw [←Finset.card_filter,row f]
      _ = ∑ j : N, ∑ f : IncidentFace c z, if j.val∈f.val.val then (1 : ℕ) else 0 :=
        Finset.sum_comm
      _ = ∑ _j : N,(2 : ℕ) := by
        apply Finset.sum_congr rfl
        intro j _
        rw [←Finset.card_filter,col j]
      _ = _ := by simp [Nat.mul_comm]
  have hcards : Fintype.card (IncidentFace c z)=Fintype.card N := by omega
  let e : N ≃ (DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors c z) :=
    { toFun := fun j => ⟨j.val,DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.mem_neighbors.mpr j.property⟩
      invFun := fun j => ⟨j.val,DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.mem_neighbors.mp j.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact hcards.trans (by simpa using Fintype.card_congr e)

/-- A finite-star perimeter bound.  The explicit cardinality condition is
the ordinary minimum-degree condition on the actual closed star. -/
theorem perimeter_budget {n : ℕ} {c : Fin n → Point} {r U : ℝ}
    (h : NormalizedCover c r) (hU : 0<U) (hrU : r≤U) (z : Fin n)
    (hk : 4≤Fintype.card (IncidentFace c z)) :
    (∑ f : IncidentFace c z, oppositeLength f)≤
      2*U*(Fintype.card (IncidentFace c z) : ℝ)*
        Real.sin (2*Real.pi/(Fintype.card (IncidentFace c z) : ℝ)) := by
  let k : ℝ := Fintype.card (IncidentFace c z)
  let a := 2*Real.pi/k
  have hk4 : (4 : ℝ)≤k := by
    dsimp only [k]
    exact_mod_cast hk
  have hk0 : 0<k := by linarith
  have ha0 : 0≤a := by dsimp [a]; positivity
  have hahi : a≤Real.pi/2 := by
    apply (div_le_iff₀ hk0).mpr
    nlinarith [Real.pi_pos]
  have ha : a∈Set.Icc (0 : ℝ) Real.pi := ⟨ha0,by linarith [Real.pi_pos]⟩
  have hcos : 0≤Real.cos a := Real.cos_nonneg_of_mem_Icc
    ⟨by linarith [Real.pi_pos],hahi⟩
  have hsum := Finset.sum_le_sum (fun f (_ : f∈(Finset.univ : Finset (IncidentFace c z))) =>
    Wheel.FiniteWheelArea.sin_le_tangent ha (angle_mem_Icc (ray₀ f) (ray₁ f)))
  have hmean : k*a=2*Real.pi := by dsimp [a]; field_simp [hk0.ne']
  have hsin : (∑ f : IncidentFace c z, Real.sin (faceAngle f))≤k*Real.sin a := by
    have hs : (∑ f : IncidentFace c z, Real.sin (faceAngle f))≤k*Real.sin a+
        Real.cos a*((∑ f : IncidentFace c z,faceAngle f)-k*a) := by
      calc
        _ ≤ ∑ f : IncidentFace c z, (Real.sin a + Real.cos a*(faceAngle f-a)) := hsum
        _ = _ := by
          simp only [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_sub_distrib,
            Finset.sum_const,Finset.card_univ,nsmul_eq_mul,k]
    rw [hmean] at hs
    have hn := mul_nonpos_of_nonneg_of_nonpos hcos (sub_nonpos.mpr (angle_budget h z))
    linarith
  have hterm : ∀ f : IncidentFace c z, oppositeLength f≤2*U*Real.sin (faceAngle f) := by
    intro f
    simpa [mul_comm] using
      (div_le_iff₀ (by positivity : 0<2*U)).mp (chord_ratio_le_sine h hU hrU f)
  calc
    _ ≤ ∑ f : IncidentFace c z,2*U*Real.sin (faceAngle f) :=
      Finset.sum_le_sum (fun f _ => hterm f)
    _ = 2*U*(∑ f : IncidentFace c z,Real.sin (faceAngle f)) := by rw [Finset.mul_sum]
    _ ≤ 2*U*(k*Real.sin a) := mul_le_mul_of_nonneg_left hsin (by positivity)
    _ = _ := by dsimp [k,a]; ring

/-- The minimum-cardinality premise is discharged for an actual private
interior cell.  The perimeter counts every edge of its original full link. -/
theorem interior_perimeter_budget {n : ℕ} {c : Fin n → Point} {r U : ℝ}
    (h : NormalizedCover c r) (hprivate : PrivateWitnesses c r)
    (hU : 0<U) (hrU : r≤U) {z : Fin n} (hz : z∉unitBoundaryCells c) :
    (∑ f : IncidentFace c z, oppositeLength f)≤
      2*U*(Fintype.card (IncidentFace c z) : ℝ)*
        Real.sin (2*Real.pi/(Fintype.card (IncidentFace c z) : ℝ)) := by
  apply perimeter_budget h hU hrU z
  rw [incident_card_eq_neighbor_card h hz]
  exact DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.interior_degree_at_least_four h hprivate z hz


end
end DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarBudget
