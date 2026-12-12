module

public import DiskCovering.N14.Lower.Classification.EarScalar
public import DiskCovering.N14.Lower.Classification.Fan5Consumer
public import DiskCovering.N14.Lower.Classification.BoundaryEars
public import DiskCovering.N14.Lower.Classification.EarIsolation

@[expose] public section

/-! The three B11 ear capacity exclusions use only actual original faces,
owner labels and responsibility arcs.  EarData is a thin identity record;
all rod, footprint and numerical budget facts are produced below. -/
namespace DiskCovering.N14.Lower.Classification.EarCapacity
open DiskCovering.Geometry.Basic (length length_le_of_sq_le length_nonneg length_sq length_vsub_swap length_vsub_triangle sqNorm vsub)
open DiskCovering.Geometry.UnitDiskVoronoi (cell_distance_le)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.Radial.SmallCarrierRadial DiskCovering.N14.Lower.Classification.RadialCapacity DiskCovering.Geometry.Radial.BoundaryPhase DiskCovering.Geometry.Rod.BoundaryPhase
open scoped BigOperators
noncomputable section
variable {ρ : ℝ} {D : ActualBoundaryData ρ}

structure EarData (D : ActualBoundaryData ρ) where
  start : Fin D.boundaryCount
  face : D.prepared.toPreparedCover.Face
  face_val : face.val={D.earLabel start 0,D.earLabel start 1,D.earLabel start 2}

def block (D : ActualBoundaryData ρ) (start : Fin D.boundaryCount) (n : ℕ) :
    Finset (Fin D.boundaryCount) := Finset.univ.image (fun i : Fin n => D.cyclicIndex start i.val)

def mass (D : ActualBoundaryData ρ) (S : Finset (Fin D.boundaryCount)) : ℝ :=
  ∑ i ∈ S, D.responsibility i

def EarData.owners (E : EarData D) : Finset (Fin D.boundaryCount) := block D E.start 3
def EarData.arc (E : EarData D) : ℝ := D.cyclicTurn E.start 3
def EarData.witness (E : EarData D) : Point := D.prepared.toPreparedCover.faceWitness E.face

theorem cyclic_injective (hB : D.boundaryCount=11) (start : Fin D.boundaryCount)
    (n : ℕ) (hn : n≤11) : Function.Injective (fun i : Fin n => D.cyclicIndex start i.val) := by
  intro i j hij
  have h := congrArg Fin.val hij
  have hi := i.isLt
  have hj := j.isLt
  have hs := start.isLt
  simp only [DiskCovering.N14.Lower.Classification.ActualBoundaryData.cyclicIndex] at h
  simp only [hB] at h hs
  apply Fin.ext
  omega

theorem block_card (hB : D.boundaryCount=11) (start : Fin D.boundaryCount)
    (n : ℕ) (hn : n≤11) : (block D start n).card=n := by
  rw [block,Finset.card_image_of_injective Finset.univ (cyclic_injective hB start n hn)]
  simp

theorem mass_image {n : ℕ} (f : Fin n → Fin D.boundaryCount) (hf : Function.Injective f) :
    mass D (Finset.univ.image f)=∑ i, D.responsibility (f i) := by
  unfold mass
  exact Finset.sum_image (fun i _ j _ hij => hf hij)

theorem block_mass (hB : D.boundaryCount=11) (start : Fin D.boundaryCount)
    (n : ℕ) (hn : n≤11) : mass D (block D start n)=D.cyclicTurn start n := by
  rw [block,mass_image _ (cyclic_injective hB start n hn)]
  have ht := DiskCovering.Geometry.Radial.BoundaryPhase.prefix_gap n (D.cyclicTurn start) n le_rfl
  simp only [Fin.isLt,ite_true,DiskCovering.Geometry.Radial.BoundaryPhase.gap,D.cyclicTurn_zero,sub_zero] at ht
  have he (i : Fin n) : D.responsibility (D.cyclicIndex start i.val)=
      D.cyclicTurn start (i.val+1)-D.cyclicTurn start i.val :=
    (D.cyclicTurn_gap start ⟨i.val,by have := i.isLt; omega⟩).symm
  simpa only [he] using ht

theorem mass_union {S T : Finset (Fin D.boundaryCount)} (h : Disjoint S T) :
    mass D (S∪T)=mass D S+mass D T := by
  exact Finset.sum_union h

/-- Every unlisted owner retains its one physical responsibility arc. -/
theorem omitted_budget (hρ : ρ<radiusMajorant) (S : Finset (Fin D.boundaryCount))
    (n : ℕ) (hcount : S.card+n=D.boundaryCount) : 1-(n : ℝ)*responsibilityCap ≤ mass D S := by
  let T := Finset.univ\S
  have hdis : Disjoint S T := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    exact (Finset.mem_sdiff.mp hj).2 hi
  have hunion : S∪T=Finset.univ := by ext i; simp [T]
  have hsum : mass D S+mass D T=1 := by
    rw [← mass_union hdis,hunion]
    exact D.responsibility_sum
  have hcard : T.card=n := by
    dsimp [T]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S),Finset.card_univ,Fintype.card_fin]
    omega
  have htail : mass D T ≤ (n : ℝ)*responsibilityCap := by
    calc
      _ ≤ ∑ i ∈ T, responsibilityCap := Finset.sum_le_sum (fun i _ => (D.responsibility_lt_cap hρ i).le)
      _ = _ := by simp [hcard]
  linarith

theorem EarData.rods (E : EarData D) (i : Fin 3) :
    sqDist E.witness (D.prepared.center (D.earLabel E.start i)) ≤ ρ^2 := by
  apply D.actual_face_rods E.face
  rw [E.face_val]
  fin_cases i <;> simp

theorem EarData.anchor_rods (E : EarData D) :
    ∀ i≤3, length (vsub E.witness
      (boundaryPoint (D.cycle.turns (D.cyclicIndex E.start i).castSucc))) ≤ 2*ρ := by
  intro i hi
  have hρ0 := D.prepared.cover.1
  by_cases hil : i<3
  · let j : Fin 3 := ⟨i,hil⟩
    have hr := E.rods j
    have hb := cell_distance_le D.prepared.cover
      (D.cycle.arc_endpoints (D.cyclicIndex E.start i)).1
    have h := DiskCovering.Geometry.Wheel.TwoDiskFiveCycle.same_disk_sqDist_le hr hb
    apply length_le_of_sq_le (by linarith)
    change sqDist E.witness _ ≤ (2*ρ)^2
    nlinarith only [h]
  · have hei : i=3 := by omega
    subst i
    have hr := E.rods 2
    have hb := cell_distance_le D.prepared.cover
      (D.cycle.switch_cells (D.cyclicIndex E.start 2)).1
    rw [D.cycle.switch_eq_next_start,← D.cyclicIndex_next E.start 2] at hb
    have h := DiskCovering.Geometry.Wheel.TwoDiskFiveCycle.same_disk_sqDist_le hr hb
    apply length_le_of_sq_le (by linarith)
    change sqDist E.witness _ ≤ (2*ρ)^2
    nlinarith only [h]

theorem EarData.arc_bounds (E : EarData D) (hρ : ρ<radiusMajorant)
    (hB : D.boundaryCount=11) :
    0 ≤ E.arc ∧ E.arc ≤ Real.arcsin (2*ρ)/Real.pi ∧ E.arc < fourRodCap := by
  have hb := D.cyclicTurn_bounds hρ E.start 3 (by omega)
  have hf := D.cyclic_footprint_span hρ E.start 3 (by omega) E.witness (2*ρ)
    (by linarith [D.prepared.cover.1]) (by linarith [radiusMajorant_lt_one_third]) E.anchor_rods
  exact ⟨hb.1,hf,hf.trans_lt (arcsin_two_rods_lt D.prepared.cover.1 hρ)⟩

def guardSet (K : DiskCovering.N14.Lower.Classification.SmallCore.TriangleCore D) : Finset (Fin D.boundaryCount) :=
  Finset.univ.image (fun i : Fin 3 => (K.edge i).guard)

theorem guards_injective (K : DiskCovering.N14.Lower.Classification.SmallCore.TriangleCore D) (hρ : ρ<radiusMajorant) :
    Function.Injective (fun i => (K.edge i).guard) :=
  DiskCovering.N14.Lower.Classification.CycleGuards.triangle_guards_injective hρ K.label K.edge K.edge_left K.edge_right K.radial

theorem guard_card (K : DiskCovering.N14.Lower.Classification.SmallCore.TriangleCore D) (hρ : ρ<radiusMajorant) :
    (guardSet K).card=3 := by
  rw [guardSet,Finset.card_image_of_injective Finset.univ (guards_injective K hρ)]
  simp

theorem guard_mass (K : DiskCovering.N14.Lower.Classification.SmallCore.TriangleCore D) (hρ : ρ<radiusMajorant) :
    mass D (guardSet K)=∑ i : Fin 3, D.responsibility (K.edge i).guard :=
  mass_image _ (guards_injective K hρ)

theorem triangle_F_budget (K : DiskCovering.N14.Lower.Classification.SmallCore.TriangleCore D) (hρ : ρ<radiusMajorant) :
    1 ≤ ∑ i : Fin 3, DiskCovering.N14.Lower.Classification.CapacityScalar.F radiusMajorant (D.responsibility (K.edge i).guard) :=
  (edge_budget hρ K.edge K.radial).trans
    (Finset.sum_le_sum (fun i _ => edge_capacity_le_F hρ (K.edge i)))

theorem triangle_F_affine (K : DiskCovering.N14.Lower.Classification.SmallCore.TriangleCore D) (hρ : ρ<radiusMajorant) :
    (∑ i : Fin 3, DiskCovering.N14.Lower.Classification.CapacityScalar.F radiusMajorant (D.responsibility (K.edge i).guard)) <
      81/50-3*(∑ i : Fin 3, D.responsibility (K.edge i).guard) := by
  have h (i : Fin 3) := DiskCovering.N14.Lower.Classification.CapacityScalar.F_affine (D.responsibility_physical_domain hρ (K.edge i).guard)
  have hs : (∑ i : Fin 3, DiskCovering.N14.Lower.Classification.CapacityScalar.F radiusMajorant (D.responsibility (K.edge i).guard)) <
      ∑ i : Fin 3, (27/50-3*D.responsibility (K.edge i).guard) := by
    apply Finset.sum_lt_sum
    · intro i _; exact (h i).le
    · exact ⟨0,Finset.mem_univ _,h 0⟩
  have he : (∑ i : Fin 3, (27/50-3*D.responsibility (K.edge i).guard)) =
      81/50-3*(∑ i : Fin 3, D.responsibility (K.edge i).guard) := by
    simp only [Finset.sum_sub_distrib,Finset.mul_sum,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    ring
  exact hs.trans_eq he

/-- Every actual ear contains a core guard.  Its three-owner footprint
and the five omitted ordinary owner arcs are both derived internally. -/
theorem zero_guard_impossible (K : DiskCovering.N14.Lower.Classification.SmallCore.TriangleCore D) (E : EarData D)
    (hρ : ρ<radiusMajorant) (hB : D.boundaryCount=11)
    (havoid : ∀ i : Fin 3, (K.edge i).guard ∉ E.owners) : False := by
  have hdis : Disjoint E.owners (guardSet K) := by
    apply Finset.disjoint_left.mpr
    intro j hj hg
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hg
    exact havoid i hj
  have hcardE : E.owners.card=3 := block_card hB E.start 3 (by norm_num)
  have hcard : (E.owners∪guardSet K).card+5=D.boundaryCount := by
    rw [Finset.card_union_of_disjoint hdis,hcardE,guard_card K hρ,hB]
  have hb := omitted_budget hρ (E.owners∪guardSet K) 5 hcard
  rw [mass_union hdis,guard_mass K hρ] at hb
  have hE : mass D E.owners=E.arc := block_mass hB E.start 3 (by norm_num)
  rw [hE] at hb
  have hear := (E.arc_bounds hρ hB).2.2
  have hcap := triangle_F_budget K hρ
  have hline := triangle_F_affine K hρ
  norm_num [fourRodCap,fourRodCapRat,responsibilityCap,responsibilityCapRat] at hear hb
  linarith

theorem ear_has_guard (K : DiskCovering.N14.Lower.Classification.SmallCore.TriangleCore D) (E : EarData D)
    (hρ : ρ<radiusMajorant) (hB : D.boundaryCount=11) :
    ∃ i : Fin 3, (K.edge i).guard ∈ E.owners := by
  by_contra hn
  push Not at hn
  exact zero_guard_impossible K E hρ hB hn

theorem cyclic_add (start : Fin D.boundaryCount) (i j : ℕ) :
    D.cyclicIndex (D.cyclicIndex start i) j=D.cyclicIndex start (i+j) := by
  apply Fin.ext
  simp only [DiskCovering.N14.Lower.Classification.ActualBoundaryData.cyclicIndex]
  calc
    ((start.val+i)%D.boundaryCount+j)%D.boundaryCount =
        ((start.val+i)%D.boundaryCount+j%D.boundaryCount)%D.boundaryCount := by
      simpa only [Nat.mod_mod] using
        Nat.add_mod ((start.val+i)%D.boundaryCount) j D.boundaryCount
    _ = ((start.val+i)+j)%D.boundaryCount :=
      (Nat.add_mod (start.val+i) j D.boundaryCount).symm
    _ = (start.val+(i+j))%D.boundaryCount := by rw [Nat.add_assoc]

theorem mem_block {start : Fin D.boundaryCount} {n : ℕ}
    {j : Fin D.boundaryCount} : j∈block D start n ↔
      ∃ i : Fin n, j=D.cyclicIndex start i.val := by
  simp only [block,Finset.mem_image,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨i,hi⟩; exact ⟨i,hi.symm⟩
  · rintro ⟨i,hi⟩; exact ⟨i,hi.symm⟩

theorem EarData.isEar (E : EarData D) (hB : D.boundaryCount=11) :
    D.IsEar (D.cyclicIndex E.start 1) := by
  have hp : D.previous (D.cyclicIndex E.start 1)=D.cyclicIndex E.start 0 := by
    rw [D.cyclicIndex_next E.start 0,D.previous_next]
  have hn : D.cycle.next (D.cyclicIndex E.start 1)=D.cyclicIndex E.start 2 :=
    (D.cyclicIndex_next E.start 1).symm
  change VoronoiAdjacent D.prepared.center _ _
  rw [hp,hn]
  apply D.face_pair E.face
  · apply D.cycle.owner_injective.ne
    exact fun h => (show (0 : Fin 3)≠2 by decide) (cyclic_injective hB E.start 3 (by omega) h)
  · rw [E.face_val]; simp [DiskCovering.N14.Lower.Classification.ActualBoundaryData.earLabel]
  · rw [E.face_val]; simp [DiskCovering.N14.Lower.Classification.ActualBoundaryData.earLabel]

def EarData.ofEar (hρ : ρ<radiusMajorant) (hB : D.boundaryCount=11)
    (mid : Fin D.boundaryCount) (hm : D.IsEar mid) : EarData D where
  start := D.previous mid
  face := D.earFace hρ hB mid hm
  face_val := by
    rw [D.earFace_val]
    norm_num [DiskCovering.N14.Lower.Classification.ActualBoundaryData.earLabel,D.cyclicIndex_zero,
      D.cyclicIndex_next,D.next_previous]

theorem EarData.mem_owners (E : EarData D) (j : Fin D.boundaryCount) :
    j∈E.owners ↔ j=E.start ∨ j=D.cyclicIndex E.start 1 ∨ j=D.cyclicIndex E.start 2 := by
  change j∈block D E.start 3 ↔ _
  rw [mem_block]
  constructor
  · rintro ⟨k,hk⟩
    have hkv : k.val=0 ∨ k.val=1 ∨ k.val=2 := by have := k.isLt; omega
    rcases hkv with h|h|h
    · exact Or.inl (by simpa only [h,D.cyclicIndex_zero] using hk)
    · exact Or.inr (Or.inl (by simpa only [h] using hk))
    · exact Or.inr (Or.inr (by simpa only [h] using hk))
  · rintro (h|h|h)
    · exact ⟨0,by simpa [D.cyclicIndex_zero] using h⟩
    · exact ⟨1,h⟩
    · exact ⟨2,h⟩

theorem EarData.ofEar_owners (hρ : ρ<radiusMajorant) (hB : D.boundaryCount=11)
    (mid : Fin D.boundaryCount) (hm : D.IsEar mid) :
    (EarData.ofEar hρ hB mid hm).owners={D.previous mid,mid,D.cycle.next mid} := by
  ext j
  rw [EarData.mem_owners]
  simp only [EarData.ofEar,D.cyclicIndex_next,D.cyclicIndex_zero,D.next_previous,
    Finset.mem_insert,Finset.mem_singleton]

theorem EarData.guard_endpoint (E : EarData D) (K : DiskCovering.N14.Lower.Classification.SmallCore.TriangleCore D)
    (hρ : ρ<radiusMajorant) (hB : D.boundaryCount=11) (i : Fin 3)
    (hi : (K.edge i).guard∈E.owners) :
    (K.edge i).guard=E.start ∨ (K.edge i).guard=D.cyclicIndex E.start 2 := by
  obtain ⟨k,hk⟩ := mem_block.mp hi
  have hnot := D.ear_not_guard K hρ hB (D.cyclicIndex E.start 1) (E.isEar hB) i
  have hkv : k.val=0 ∨ k.val=2 := by
    have hlt := k.isLt
    have hne : k.val≠1 := fun h => hnot (by simpa only [h] using hk)
    omega
  rcases hkv with h|h
  · exact Or.inl (by simpa only [h,D.cyclicIndex_zero] using hk)
  · exact Or.inr (by simpa only [h] using hk)

/-- All four original anchors have a three-rod path to each of the
three original owners of this actual BBB face. -/
theorem EarData.owner_three_rods (E : EarData D) (k : Fin 3) :
    ∀ i≤3, length (vsub (D.prepared.center (D.earLabel E.start k))
      (boundaryPoint (D.cycle.turns (D.cyclicIndex E.start i).castSucc))) ≤ 3*ρ := by
  intro i hi
  have hrod : length (vsub E.witness (D.prepared.center (D.earLabel E.start k)))≤ρ :=
    length_le_of_sq_le D.prepared.cover.1 (E.rods k)
  have ha := E.anchor_rods i hi
  have ht := length_vsub_triangle (D.prepared.center (D.earLabel E.start k))
    E.witness (boundaryPoint (D.cycle.turns (D.cyclicIndex E.start i).castSucc))
  rw [length_vsub_swap (D.prepared.center (D.earLabel E.start k)) E.witness] at ht
  linarith

private theorem square_rod {p q : Point} {r : ℝ}
    (h : length (vsub p q)≤r) : sqDist p q≤r^2 := by
  have hs := pow_le_pow_left₀ (length_nonneg _) h 2
  change sqNorm (vsub p q) ≤ r^2
  simpa only [length_sq] using hs

/-- Each endpoint guard of an ear of span at least hmin is farther
than 3/4 from the origin. The one-rod and three-rod constraints belong
to this same owner and this same pair of outer anchors. -/
theorem EarData.endpoint_norm (E : EarData D) (hρ : ρ<radiusMajorant)
    (hB : D.boundaryCount=11) (j : Fin D.boundaryCount)
    (hj : j=E.start ∨ j=D.cyclicIndex E.start 2)
    (hmin : (DiskCovering.N14.Lower.Classification.EarInput.hmin : ℝ)≤E.arc) :
    3/4<length (D.prepared.center (D.cycle.owner j)) := by
  let g := D.prepared.center (D.cycle.owner j)
  let frame := (D.cyclicMap E.start).frame D.liftedTurn
  have hρ0 := D.prepared.cover.1
  have hU2 := pow_le_pow_left₀ hρ0 hρ.le 2
  have hb := E.arc_bounds hρ hB
  have hhalf : E.arc≤1/2 := by
    have h := hb.2.2
    norm_num [fourRodCap,fourRodCapRat] at h
    linarith
  have hs : DiskCovering.N14.Lower.Classification.Fan5Scalar.S E.arc≤2*radiusMajorant := by
    have harg : Real.pi*E.arc≤Real.arcsin (2*ρ) := by
      have h := (le_div_iff₀ Real.pi_pos).mp hb.2.1
      nlinarith only [h]
    have hsin := Real.sin_le_sin_of_le_of_le_pi_div_two
      (show -(Real.pi/2)≤Real.pi*E.arc by
        have hp := mul_nonneg Real.pi_pos.le hb.1
        linarith [Real.pi_pos]) (Real.arcsin_le_pi_div_two (2*ρ)) harg
    rw [Real.sin_arcsin (by linarith) (by linarith [radiusMajorant_lt_one_third])] at hsin
    exact hsin.trans (by linarith)
  have hframe (i : ℕ) : sqDist (frame g) (boundaryPoint (D.cyclicTurn E.start i))=
      sqDist g (boundaryPoint (D.cycle.turns (D.cyclicIndex E.start i).castSucc)) := by
    rw [← D.cyclic_anchor E.start i,(D.cyclicMap E.start).frame_sqDist]
  have hlen : length (frame g)=length g := by
    dsimp [length,frame]
    rw [(D.cyclicMap E.start).frame_norm]
  have hresult : 3/4<length (frame g) := by
    rcases hj with hj|hj
    · have hnear := cell_distance_le D.prepared.cover (D.cycle.arc_endpoints E.start).1
      have hfar := square_rod (E.owner_three_rods 0 3 (by omega))
      have hn : sqDist (frame g) (boundaryPoint 0)≤radiusMajorant^2 := by
        rw [← D.cyclicTurn_zero E.start,hframe,D.cyclicIndex_zero]
        have he : sqDist g (boundaryPoint (D.cycle.turns E.start.castSucc))=
            sqDist (boundaryPoint (D.cycle.turns E.start.castSucc))
              (D.prepared.center (D.cycle.owner E.start)) := by
          dsimp [g]; rw [hj]; unfold sqDist; ring
        rw [he]
        exact hnear.trans hU2
      have hf : sqDist (frame g) (boundaryPoint E.arc)≤9*radiusMajorant^2 := by
        rw [show E.arc=D.cyclicTurn E.start 3 by rfl,hframe]
        have hg : g=D.prepared.center (D.earLabel E.start 0) := by
          norm_num [g,hj,DiskCovering.N14.Lower.Classification.ActualBoundaryData.earLabel,D.cyclicIndex_zero]
        rw [hg]
        nlinarith only [hfar,hU2]
      apply DiskCovering.N14.Lower.Classification.EarScalar.near_far_phase_reversed (β := E.arc/2) ⟨hmin,hhalf⟩ hs
      · simpa only [sub_self] using hn
      · simpa only [show E.arc/2+E.arc/2=E.arc by ring] using hf
    · have hnear := cell_distance_le D.prepared.cover
        (D.cycle.switch_cells (D.cyclicIndex E.start 2)).1
      rw [D.cycle.switch_eq_next_start,← D.cyclicIndex_next E.start 2] at hnear
      have hfar := square_rod (E.owner_three_rods 2 0 (by omega))
      have hn : sqDist (frame g) (boundaryPoint E.arc)≤radiusMajorant^2 := by
        rw [show E.arc=D.cyclicTurn E.start 3 by rfl,hframe]
        have he : sqDist g (boundaryPoint (D.cycle.turns (D.cyclicIndex E.start 3).castSucc))=
            sqDist (boundaryPoint (D.cycle.turns (D.cyclicIndex E.start 3).castSucc))
              (D.prepared.center (D.cycle.owner (D.cyclicIndex E.start 2))) := by
          dsimp [g]; rw [hj]; unfold sqDist; ring
        rw [he]
        exact hnear.trans hU2
      have hf : sqDist (frame g) (boundaryPoint 0)≤9*radiusMajorant^2 := by
        rw [← D.cyclicTurn_zero E.start,hframe]
        have hg : g=D.prepared.center (D.earLabel E.start 2) := by
          norm_num [g,hj,DiskCovering.N14.Lower.Classification.ActualBoundaryData.earLabel]
        rw [hg]
        nlinarith only [hfar,hU2]
      apply DiskCovering.N14.Lower.Classification.EarScalar.near_far_phase (β := E.arc/2) ⟨hmin,hhalf⟩ hs
      · simpa only [show E.arc/2+E.arc/2=E.arc by ring] using hn
      · simpa only [sub_self] using hf
  rw [hlen] at hresult
  exact hresult

theorem far_edge_capacity (E : GuardedEdge D) (hρ : ρ<radiusMajorant)
    (hfar : 3/4<length E.owner) : (Piece.edge E).capacity<3/10 := by
  have hden : 0<length E.owner-radiusMajorant := by linarith [radiusMajorant_lt_one_third]
  have hw := radiusMajorant_pos.trans (witness_outside hρ E)
  have hlow : length E.owner-radiusMajorant≤length E.witness := by
    linarith [witness_owner_distance E]
  have hr : radiusMajorant/length E.witness≤
      radiusMajorant/(length E.owner-radiusMajorant) := by
    apply (div_le_div_iff₀ hw hden).2
    exact mul_le_mul_of_nonneg_left hlow radiusMajorant_pos.le
  exact (div_le_div_of_nonneg_right (Real.arcsin_le_arcsin hr) Real.pi_pos.le).trans_lt
    (DiskCovering.N14.Lower.Classification.CapacityScalar.far_guard_capacity hfar)

theorem triangle_capacity_order (K : DiskCovering.N14.Lower.Classification.SmallCore.TriangleCore D) (hρ : ρ<radiusMajorant)
    (order : Fin 3≃Fin 3) :
    1≤(Piece.edge (K.edge (order 0))).capacity+
      (Piece.edge (K.edge (order 1))).capacity+(Piece.edge (K.edge (order 2))).capacity := by
  have hb := edge_budget hρ K.edge K.radial
  have he := Equiv.sum_comp order (fun i => (Piece.edge (K.edge i)).capacity)
  rw [← he] at hb
  simpa [Fin.sum_univ_succ,add_assoc] using hb

/-- The complete disjoint-ear exclusion.  Only original guard identities
are supplied; both hmin lens domains and the third guard's responsibility
lower bound are generated from the full eleven-owner circle. -/
theorem disjoint_ears_impossible (K : DiskCovering.N14.Lower.Classification.SmallCore.TriangleCore D)
    (E F : EarData D) (hρ : ρ<radiusMajorant) (hB : D.boundaryCount=11)
    (hdis : Disjoint E.owners F.owners) (order : Fin 3≃Fin 3)
    (hE : (K.edge (order 0)).guard=E.start ∨
      (K.edge (order 0)).guard=D.cyclicIndex E.start 2)
    (hF : (K.edge (order 1)).guard=F.start ∨
      (K.edge (order 1)).guard=D.cyclicIndex F.start 2)
    (hthird : (K.edge (order 2)).guard∉E.owners∪F.owners) : False := by
  have hcardE : E.owners.card=3 := block_card hB E.start 3 (by omega)
  have hcardF : F.owners.card=3 := block_card hB F.start 3 (by omega)
  have hcardEF : (E.owners∪F.owners).card=6 := by
    rw [Finset.card_union_of_disjoint hdis,hcardE,hcardF]
  have hmassE : mass D E.owners=E.arc := block_mass hB E.start 3 (by omega)
  have hmassF : mass D F.owners=F.arc := block_mass hB F.start 3 (by omega)
  have hsum := omitted_budget hρ (E.owners∪F.owners) 5 (by omega)
  rw [mass_union hdis,hmassE,hmassF] at hsum
  have he := (E.arc_bounds hρ hB).2.2
  have hf := (F.arc_bounds hρ hB).2.2
  have hemin : (DiskCovering.N14.Lower.Classification.EarInput.hmin : ℝ)≤E.arc := by
    norm_num [DiskCovering.N14.Lower.Classification.EarInput.hmin,responsibilityCapRat,fourRodCapRat] at ⊢
    norm_num [responsibilityCap,responsibilityCapRat,fourRodCap,fourRodCapRat] at hsum hf
    linarith
  have hfmin : (DiskCovering.N14.Lower.Classification.EarInput.hmin : ℝ)≤F.arc := by
    norm_num [DiskCovering.N14.Lower.Classification.EarInput.hmin,responsibilityCapRat,fourRodCapRat] at ⊢
    norm_num [responsibilityCap,responsibilityCapRat,fourRodCap,fourRodCapRat] at hsum he
    linarith
  have hcap0 := far_edge_capacity (K.edge (order 0)) hρ (E.endpoint_norm hρ hB _ hE hemin)
  have hcap1 := far_edge_capacity (K.edge (order 1)) hρ (F.endpoint_norm hρ hB _ hF hfmin)
  have hdis3 : Disjoint (E.owners∪F.owners) {(K.edge (order 2)).guard} := by
    simpa only [Finset.disjoint_singleton_right] using hthird
  have hc3 : ((E.owners∪F.owners)∪{(K.edge (order 2)).guard}).card+4=D.boundaryCount := by
    rw [Finset.card_union_of_disjoint hdis3,hcardEF,Finset.card_singleton,hB]
  have hthirdbudget := omitted_budget hρ ((E.owners∪F.owners)∪{(K.edge (order 2)).guard}) 4 hc3
  rw [mass_union hdis3,mass_union hdis,hmassE,hmassF] at hthirdbudget
  simp only [mass,Finset.sum_singleton] at hthirdbudget
  have hcap2 := (edge_capacity_le_F hρ (K.edge (order 2))).trans_lt
    (DiskCovering.N14.Lower.Classification.CapacityScalar.F_affine (D.responsibility_physical_domain hρ (K.edge (order 2)).guard))
  have hbudget := triangle_capacity_order K hρ order
  norm_num [responsibilityCap,responsibilityCapRat,fourRodCap,fourRodCapRat] at he hf hthirdbudget
  linarith

theorem five_block_union (E F : EarData D) (hstart : F.start=D.cyclicIndex E.start 2) :
    block D E.start 5=E.owners∪F.owners := by
  ext j
  simp only [Finset.mem_union,EarData.owners,mem_block]
  constructor
  · rintro ⟨i,hi⟩
    by_cases hsmall : i.val<3
    · exact Or.inl ⟨⟨i.val,hsmall⟩,hi⟩
    · refine Or.inr ⟨⟨i.val-2,by have := i.isLt; omega⟩,?_⟩
      rw [hstart,cyclic_add]
      simpa only [show 2+(i.val-2)=i.val by omega] using hi
  · rintro (⟨i,hi⟩|⟨i,hi⟩)
    · exact ⟨⟨i.val,by have := i.isLt; omega⟩,hi⟩
    · refine ⟨⟨2+i.val,by have := i.isLt; omega⟩,?_⟩
      simpa only [hstart,cyclic_add] using hi

/-- The shared endpoint is one actual boundary center.  It has all six
original endpoint paths of the five-owner union, including the seam. -/
theorem shared_owner_three_rods (E F : EarData D)
    (hstart : F.start=D.cyclicIndex E.start 2) :
    ∀ i≤5, length (vsub (D.prepared.center (D.earLabel E.start 2))
      (boundaryPoint (D.cycle.turns (D.cyclicIndex E.start i).castSucc)))≤3*ρ := by
  intro i hi
  by_cases hsmall : i≤3
  · exact E.owner_three_rods 2 i hsmall
  · have hf := F.owner_three_rods 0 (i-2) (by omega)
    have howner : D.earLabel F.start 0=D.earLabel E.start 2 := by
      norm_num [DiskCovering.N14.Lower.Classification.ActualBoundaryData.earLabel,D.cyclicIndex_zero,hstart]
    rw [howner,hstart,cyclic_add,show 2+(i-2)=i by omega] at hf
    exact hf

theorem shared_owner_span (E F : EarData D) (hρ : ρ<radiusMajorant)
    (hB : D.boundaryCount=11) (hstart : F.start=D.cyclicIndex E.start 2) :
    D.cyclicTurn E.start 5<(DiskCovering.N14.Lower.Classification.EarInput.commonCap : ℝ) := by
  let g := D.prepared.center (D.earLabel E.start 2)
  let frame := (D.cyclicMap E.start).frame D.liftedTurn
  have hclose := shared_owner_three_rods E F hstart
  have hspan := D.three_rod_block hρ E.start 5 (by omega) g hclose
  have hturn := D.cyclicTurn_bounds hρ E.start 5 (by omega)
  have hhalf : D.cyclicTurn E.start 5≤1/2 := by
    have h := hspan.2
    norm_num [threeRodFootprintCap,threeRodFootprintCapRat] at h
    linarith
  have hnorm : 1-radiusMajorant≤length (frame g) := by
    have h := owner_norm_basic D (D.cyclicIndex E.start 2)
    have he : length (frame g)=length g := by
      dsimp [length,frame]; rw [(D.cyclicMap E.start).frame_norm]
    rw [he]
    change 1-ρ≤length g at h
    linarith
  have hu := pow_le_pow_left₀ D.prepared.cover.1 hρ.le 2
  have hrod (i : ℕ) (hi : i≤5) :
      sqDist (frame g) (boundaryPoint (D.cyclicTurn E.start i))≤9*radiusMajorant^2 := by
    rw [← D.cyclic_anchor E.start i,(D.cyclicMap E.start).frame_sqDist]
    have h := square_rod (hclose i hi)
    nlinarith only [h,hu]
  apply DiskCovering.N14.Lower.Classification.EarScalar.boundary_center_span ⟨hturn.1,hhalf⟩ hnorm
  · simpa only [D.cyclicTurn_zero] using hrod 0 (by omega)
  · exact hrod 5 le_rfl

/-- Two ears may not share a core guard. The five-owner union is counted
once, and the other two guards keep their distinct original arcs. -/
theorem shared_guard_ears_impossible (K : DiskCovering.N14.Lower.Classification.SmallCore.TriangleCore D)
    (E F : EarData D) (hρ : ρ<radiusMajorant) (hB : D.boundaryCount=11)
    (hstart : F.start=D.cyclicIndex E.start 2) (order : Fin 3≃Fin 3)
    (_hguard : (K.edge (order 0)).guard=D.cyclicIndex E.start 2)
    (hother1 : (K.edge (order 1)).guard∉block D E.start 5)
    (hother2 : (K.edge (order 2)).guard∉block D E.start 5) : False := by
  let S := block D E.start 5
  let T : Finset (Fin D.boundaryCount) := {(K.edge (order 1)).guard,(K.edge (order 2)).guard}
  have hne : (K.edge (order 1)).guard≠(K.edge (order 2)).guard := by
    intro h
    have he := order.injective (guards_injective K hρ h)
    exact (show (1 : Fin 3)≠2 by decide) he
  have hcardT : T.card=2 := by simp [T,hne]
  have hdis : Disjoint S T := by
    apply Finset.disjoint_left.mpr
    intro j hj ht
    simp only [T,Finset.mem_insert,Finset.mem_singleton] at ht
    rcases ht with rfl|rfl
    · exact hother1 hj
    · exact hother2 hj
  have hcard : (S∪T).card+4=D.boundaryCount := by
    rw [Finset.card_union_of_disjoint hdis,show S.card=5 from block_card hB E.start 5 (by omega),hcardT,hB]
  have hresp := omitted_budget hρ (S∪T) 4 hcard
  rw [mass_union hdis,show mass D S=D.cyclicTurn E.start 5 from block_mass hB E.start 5 (by omega)] at hresp
  have hmT : mass D T=D.responsibility (K.edge (order 1)).guard+
      D.responsibility (K.edge (order 2)).guard := by simp [mass,T,hne]
  rw [hmT] at hresp
  have hspan := shared_owner_span E F hρ hB hstart
  have hcap0 := (edge_capacity_le_F hρ (K.edge (order 0))).trans_lt
    (DiskCovering.N14.Lower.Classification.CapacityScalar.F_lt_nine_twentieths (D.responsibility_physical_domain hρ (K.edge (order 0)).guard))
  have hcap1 := (edge_capacity_le_F hρ (K.edge (order 1))).trans_lt
    (DiskCovering.N14.Lower.Classification.CapacityScalar.F_affine (D.responsibility_physical_domain hρ (K.edge (order 1)).guard))
  have hcap2 := (edge_capacity_le_F hρ (K.edge (order 2))).trans_lt
    (DiskCovering.N14.Lower.Classification.CapacityScalar.F_affine (D.responsibility_physical_domain hρ (K.edge (order 2)).guard))
  have hbudget := triangle_capacity_order K hρ order
  norm_num [DiskCovering.N14.Lower.Classification.EarInput.commonCap,responsibilityCap,responsibilityCapRat] at hspan hresp
  linarith

/-- This purely discrete spacing property is supplied by the actual
three-block 344 normalization. It contains no geometry or scalar bound. -/
def SeparatedGuards (K : DiskCovering.N14.Lower.Classification.SmallCore.TriangleCore D) : Prop :=
  ∀ start : Fin D.boundaryCount, ∀ i j : Fin 3,
    (K.edge i).guard∈block D start 3 → (K.edge j).guard∈block D start 3 → i=j

theorem order_of_two (i j : Fin 3) (hne : i≠j) :
    ∃ order : Fin 3≃Fin 3, order 0=i ∧ order 1=j := by
  let e : Fin 3≃Fin 3 := Equiv.swap 0 i
  have he0 : e 0=i := by simp [e]
  have hzero : e.symm j≠0 := by
    intro h
    have hh := e.apply_symm_apply j
    rw [h,he0] at hh
    exact hne hh
  refine ⟨(Equiv.swap 1 (e.symm j)).trans e,?_,?_⟩
  · change e ((Equiv.swap 1 (e.symm j)) 0)=i
    have hs : (Equiv.swap (1 : Fin 3) (e.symm j)) 0=0 := by
      simp [Equiv.swap_apply_def,Ne.symm hzero]
    rw [hs,he0]
  · change e ((Equiv.swap 1 (e.symm j)) 1)=j
    simp

theorem ears_overlap (K : DiskCovering.N14.Lower.Classification.SmallCore.TriangleCore D) (E F : EarData D)
    (hρ : ρ<radiusMajorant) (hB : D.boundaryCount=11) (hsep : SeparatedGuards K) :
    (E.owners∩F.owners).Nonempty := by
  by_contra hn
  have hdis : Disjoint E.owners F.owners := by
    apply Finset.disjoint_left.mpr
    intro j hj hk
    exact hn ⟨j,Finset.mem_inter.mpr ⟨hj,hk⟩⟩
  obtain ⟨i,hi⟩ := ear_has_guard K E hρ hB
  obtain ⟨j,hj⟩ := ear_has_guard K F hρ hB
  have hij : i≠j := by
    intro he; subst j
    exact Finset.disjoint_left.mp hdis hi hj
  obtain ⟨order,ho0,ho1⟩ := order_of_two i j hij
  have hthird : (K.edge (order 2)).guard∉E.owners∪F.owners := by
    intro hm
    rcases Finset.mem_union.mp hm with hm|hm
    · have he := hsep E.start (order 2) i hm hi
      rw [← ho0] at he
      exact (show (2 : Fin 3)≠0 by decide) (order.injective he)
    · have he := hsep F.start (order 2) j hm hj
      rw [← ho1] at he
      exact (show (2 : Fin 3)≠1 by decide) (order.injective he)
  exact disjoint_ears_impossible K E F hρ hB hdis order
    (by simpa only [ho0] using E.guard_endpoint K hρ hB i hi)
    (by simpa only [ho1] using F.guard_endpoint K hρ hB j hj) hthird

theorem ears_no_shared_guard (K : DiskCovering.N14.Lower.Classification.SmallCore.TriangleCore D) (E F : EarData D)
    (hρ : ρ<radiusMajorant) (hB : D.boundaryCount=11) (hsep : SeparatedGuards K)
    (hstart : E.start≠F.start) (i : Fin 3) :
    ¬((K.edge i).guard∈E.owners ∧ (K.edge i).guard∈F.owners) := by
  rintro ⟨hiE,hiF⟩
  have he := E.guard_endpoint K hρ hB i hiE
  have hf := F.guard_endpoint K hρ hB i hiF
  have exclude (E F : EarData D)
      (hiE : (K.edge i).guard∈E.owners) (hiF : (K.edge i).guard∈F.owners)
      (hs : F.start=D.cyclicIndex E.start 2)
      (hg : (K.edge i).guard=D.cyclicIndex E.start 2) : False := by
    let order : Fin 3≃Fin 3 := Equiv.swap 0 i
    have hzero : order 0=i := by simp [order]
    have hout (k : Fin 3) (hk : k≠0) :
        (K.edge (order k)).guard∉block D E.start 5 := by
      rw [five_block_union E F hs]
      intro hm
      have heq : order k=i := by
        rcases Finset.mem_union.mp hm with h|h
        · exact hsep E.start (order k) i h hiE
        · exact hsep F.start (order k) i h hiF
      rw [← hzero] at heq
      exact hk (order.injective heq)
    exact shared_guard_ears_impossible K E F hρ hB hs order
      (by simpa only [hzero] using hg) (hout 1 (by decide)) (hout 2 (by decide))
  rcases he with he|he <;> rcases hf with hf|hf
  · exact hstart (he.symm.trans hf)
  · exact exclude F E hiF hiE (he.symm.trans hf) hf
  · exact exclude E F hiE hiF (hf.symm.trans he) he
  · have hs := E.start.isLt
    have ht := F.start.isLt
    have hv := congrArg Fin.val (he.symm.trans hf)
    simp only [DiskCovering.N14.Lower.Classification.ActualBoundaryData.cyclicIndex] at hv
    simp only [hB] at hs ht hv
    exact hstart (Fin.ext (by omega))

/-- Interfaces directly on the actual original ear tips, for transport
to the nine semantic ear keys. Their faces are constructed by EarIsolation. -/
theorem actual_ear_has_guard (K : DiskCovering.N14.Lower.Classification.SmallCore.TriangleCore D)
    (hρ : ρ<radiusMajorant) (hB : D.boundaryCount=11)
    (mid : Fin D.boundaryCount) (hm : D.IsEar mid) :
    ∃ i : Fin 3, (K.edge i).guard∈({D.previous mid,mid,D.cycle.next mid} : Finset _) := by
  have h := ear_has_guard K (EarData.ofEar hρ hB mid hm) hρ hB
  simpa only [EarData.ofEar_owners] using h

theorem actual_ears_overlap (K : DiskCovering.N14.Lower.Classification.SmallCore.TriangleCore D)
    (hρ : ρ<radiusMajorant) (hB : D.boundaryCount=11) (hsep : SeparatedGuards K)
    (v w : Fin D.boundaryCount) (hv : D.IsEar v) (hw : D.IsEar w) :
    (({D.previous v,v,D.cycle.next v} : Finset _)∩
      {D.previous w,w,D.cycle.next w}).Nonempty := by
  have h := ears_overlap K (EarData.ofEar hρ hB v hv) (EarData.ofEar hρ hB w hw) hρ hB hsep
  simpa only [EarData.ofEar_owners] using h

theorem actual_ears_no_shared_guard (K : DiskCovering.N14.Lower.Classification.SmallCore.TriangleCore D)
    (hρ : ρ<radiusMajorant) (hB : D.boundaryCount=11) (hsep : SeparatedGuards K)
    (v w : Fin D.boundaryCount) (hv : D.IsEar v) (hw : D.IsEar w) (hvw : v≠w)
    (i : Fin 3) :
    ¬((K.edge i).guard∈({D.previous v,v,D.cycle.next v} : Finset _) ∧
      (K.edge i).guard∈({D.previous w,w,D.cycle.next w} : Finset _)) := by
  have hstart : (EarData.ofEar hρ hB v hv).start≠(EarData.ofEar hρ hB w hw).start := by
    intro he
    change D.previous v=D.previous w at he
    have h := congrArg D.cycle.next he
    rw [D.next_previous,D.next_previous] at h
    exact hvw h
  have h := ears_no_shared_guard K (EarData.ofEar hρ hB v hv)
    (EarData.ofEar hρ hB w hw) hρ hB hsep hstart i
  simpa only [EarData.ofEar_owners] using h

end
end DiskCovering.N14.Lower.Classification.EarCapacity
