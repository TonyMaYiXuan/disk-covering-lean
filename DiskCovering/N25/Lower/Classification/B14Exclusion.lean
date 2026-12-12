module

public import DiskCovering.N25.Lower.B14.Routes.Complete
public import DiskCovering.N25.Lower.B14.Annulus.Catalog
public import DiskCovering.N25.Lower.Classification.B14FacePrice
public import DiskCovering.N25.Lower.Classification.B14FullDiagram
public import DiskCovering.N25.Lower.Classification.B14SatelliteActual
public import DiskCovering.N25.Lower.B14.OwnerChord
public import DiskCovering.N25.Lower.Classification.B14Satellite
public import DiskCovering.N25.Lower.Classification.B14LowShell
public import DiskCovering.N25.Lower.Classification.BoundaryArcBounds
public import DiskCovering.Geometry.Radial.BoundaryFaceCount
public import DiskCovering.Geometry.Rod.ActualVoronoiRods
public import DiskCovering.Energy.Analytic.CircleAnchorArea

@[expose] public section

namespace DiskCovering.N25.Lower.Classification.B14Exclusion
open Root (radius_lt_quarter radius_lt_upper)
open DiskCovering.Geometry.Basic (cross length length_nonneg length_sq sqNorm vsub)

open scoped BigOperators
open DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi

/-- Three points in the same disk satisfy the sharp equilateral area bound.
The two squares in the identity measure the defect from an equilateral shape. -/
theorem triple_area_le {r : ℝ} (w a b c : Point)
    (ha : sqDist w a ≤ r^2) (hb : sqDist w b ≤ r^2) (hc : sqDist w c ≤ r^2) :
    cross a b + cross b c + cross c a ≤ 3 * Real.sqrt 3 / 2 * r^2 := by
  let s := Real.sqrt 3
  have hs : s^2 = 3 := Real.sq_sqrt (by norm_num)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  let x := b.1-a.1
  let y := b.2-a.2
  let u := c.1-a.1
  let v := c.2-a.2
  have hid :
      3 * (sqDist w a + sqDist w b + sqDist w c) -
        2*s*(cross a b + cross b c + cross c a) =
      (a.1+b.1+c.1-3*w.1)^2 + (a.2+b.2+c.2-3*w.2)^2 +
        ((2*x-u-s*v)^2 + (2*y-v+s*u)^2)/2 := by
    dsimp only [sqDist,cross,x,y,u,v]
    ring_nf; simp only [hs]; ring
  have hp : 2*s*(cross a b + cross b c + cross c a) ≤ 9*r^2 := by
    linarith only [hid,ha,hb,hc,sq_nonneg (a.1+b.1+c.1-3*w.1),
      sq_nonneg (a.2+b.2+c.2-3*w.2),sq_nonneg (2*x-u-s*v),sq_nonneg (2*y-v+s*u)]
  have hmul := mul_le_mul_of_nonneg_left hp hs0
  have hh : 2 * s^2 * (cross a b + cross b c + cross c a) ≤ 9*s*r^2 := by
    calc
      _ = s * (2*s*(cross a b + cross b c + cross c a)) := by ring
      _ ≤ s * (9*r^2) := hmul
      _ = _ := by ring
  rw [hs] at hh
  change cross a b + cross b c + cross c a ≤ 3*s/2*r^2
  linarith only [hh]

open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation DiskCovering.Geometry.FiniteComplex.FiniteBoundaryIntegral DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler

/-- Every edge in this sum is oriented by the actual original triangle. -/
theorem directed_face_area_upper {ρ : ℝ} (C : Prepared25 ρ) (f : VoronoiFace C.center) :
    (∑ e ∈ directedEdges (positiveTriangle f), cross (C.center e.1) (C.center e.2)) ≤
      3 * Real.sqrt 3 / 2 * ρ^2 := by
  classical
  let t := positiveTriangle f
  have ht := positiveTriangle_valid C.normalizedCover f
  have hab : (t.a,t.b) ≠ (t.b,t.c) := fun h => ht.1.1 (congrArg Prod.fst h)
  have hac : (t.a,t.b) ≠ (t.c,t.a) := fun h => ht.2.2.1 (congrArg Prod.fst h).symm
  have hbc : (t.b,t.c) ≠ (t.c,t.a) := fun h => ht.2.1.1 (congrArg Prod.fst h)
  have member (i : Fin C.m) (hi : i ∈ t.vertices) : i ∈ f.val := by
    simpa only [t,positiveTriangle_vertices] using hi
  have hp := triple_area_le f.witness (C.center t.a) (C.center t.b) (C.center t.c)
    ((DiskCovering.Geometry.Rod.UnitDiskVoronoi.VoronoiFace.witness_rod f) C.cover C.general_position.no_three (member _ (by simp [DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices])))
    ((DiskCovering.Geometry.Rod.UnitDiskVoronoi.VoronoiFace.witness_rod f) C.cover C.general_position.no_three (member _ (by simp [DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices])))
    ((DiskCovering.Geometry.Rod.UnitDiskVoronoi.VoronoiFace.witness_rod f) C.cover C.general_position.no_three (member _ (by simp [DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices])))
  change (∑ e ∈ directedEdges t, cross (C.center e.1) (C.center e.2)) ≤ _
  simpa only [directedEdges,Finset.sum_insert,Finset.mem_insert,Finset.mem_singleton,
    hab,hac,hbc,or_self,not_false_eq_true,Finset.sum_singleton,Prod.fst,Prod.snd,
    add_assoc] using hp

/-- The area of an arbitrary selected patch is bounded on its *computed* free
edges, using only the original faces and cancellation at each internal edge. -/
theorem patch_area_upper {ρ : ℝ} (C : Prepared25 ρ) (F : Finset (VoronoiFace C.center)) :
    (∑ e ∈ boundaryEdges F (fun f => directedEdges (positiveTriangle f)),
      cross (C.center e.1) (C.center e.2)) ≤
        (F.card : ℝ) * (3 * Real.sqrt 3 / 2 * ρ^2) := by
  classical
  let value := fun e : Fin C.m × Fin C.m => cross (C.center e.1) (C.center e.2)
  have hc := sum_faces_eq_boundary F (fun f => directedEdges (positiveTriangle f)) value
    (fun f _ g _ e hf hg => directed_edge_unique C.normalizedCover f g e hf hg)
    (by intro e _; dsimp [value,cross]; ring)
  rw [← hc]
  calc
    _ ≤ ∑ _f ∈ F, (3 * Real.sqrt 3 / 2 * ρ^2) :=
      Finset.sum_le_sum (fun f _ => directed_face_area_upper C f)
    _ = _ := by simp

/-- The full original oriented area uses the actual circle-owner order.
Its available faces change with the number of essential centers. -/
theorem owner_area_upper {ρ : ℝ} (C : Prepared25 ρ) :
    DiskCovering.Energy.Analytic.CircleAnchorArea.area C.boundary.next (fun i => C.center (C.boundary.owner i)) ≤
      ((voronoiFaces C.center).card : ℝ) * (3 * Real.sqrt 3 / 4 * ρ^2) := by
  classical
  have hr : ρ < 1/2 := C.radius_lt.trans (lt_trans radius_lt_quarter (by norm_num))
  have hu := patch_area_upper C Finset.univ
  rw [DiskCovering.Geometry.Radial.BoundaryFaceOrientation.full_boundary_eq_outer C.boundary C.normalizedCover hr,
    DiskCovering.Geometry.Radial.BoundaryFaceOrientation.outerEdges,Finset.sum_image] at hu
  · have hcard : (Finset.univ : Finset (VoronoiFace C.center)).card =
        (voronoiFaces C.center).card := by simp [VoronoiFace]
    rw [hcard] at hu
    dsimp only [DiskCovering.Energy.Analytic.CircleAnchorArea.area]
    linarith only [hu]
  · intro i _ j _ hij
    exact C.boundary.owner_injective (congrArg Prod.fst hij)

theorem b14_face_count {ρ : ℝ} (C : Prepared25 ρ) (hB : C.boundary.count = 14) :
    (voronoiFaces C.center).card + 16 = 2*C.m := by
  have hr : ρ < 1/2 := C.radius_lt.trans (lt_trans radius_lt_quarter (by norm_num))
  have h := DiskCovering.Geometry.Radial.BoundaryFaceOrientation.face_count C.boundary C.normalizedCover hr
  omega

/-- A bound on the ordered switches, keeping the seam of the original circle. -/
theorem switch_energy_lower {ρ : ℝ} (C : Prepared25 ρ) (hB : C.boundary.count = 14) :
    let z := C.boundary.switch
    (359/100 : ℝ) < ∑ i, (cross (z i) (z (C.boundary.next i))/2 +
      sqDist (z i) (z (C.boundary.next i))/5) := by
  classical
  let z := C.boundary.switch
  let g := fun i : Fin C.boundary.count =>
    2*Real.pi*(C.boundary.turns i.succ-C.boundary.turns i.castSucc)
  let term := fun i : Fin C.boundary.count =>
    Real.sin (g i)/2 + 4/5*(Real.sin (g i/2))^2
  have hg (i : Fin C.boundary.count) : 0 ≤ g i ∧ g i ≤ 121/250 := by
    have hp := C.boundary.arc_span_pos i
    have hu := C.gap_lt_cap i
    have hmul := mul_le_mul_of_nonneg_left hu.le (show 0 ≤ 2*Real.pi by positivity)
    dsimp [g]
    constructor
    · exact mul_nonneg (by positivity) hp.le
    · norm_num [DiskCovering.N25.Lower.Candidate.gapCap] at hmul
      linarith [Real.pi_lt_d20]
  have htotal : ∑ i, g i = 2*Real.pi := by
    dsimp [g]
    rw [← Finset.mul_sum,C.boundary.turn_gap_sum,mul_one]
  have harc := DiskCovering.N25.Lower.Classification.B14Budget.ring_energy_lower_sharp hB g hg htotal
  change (359/100 : ℝ) < ∑ i, term i at harc
  have hstep (i : Fin C.boundary.count) :
      cross (z i) (z (C.boundary.next i))/2 + sqDist (z i) (z (C.boundary.next i))/5 =
      term (C.boundary.next i) := by
    dsimp only [z]
    rw [C.boundary.switch_eq_next_start i]
    let j := C.boundary.next i
    let a := C.boundary.turns j.castSucc
    let b := C.boundary.turns j.succ
    change cross (boundaryPoint a) (boundaryPoint b)/2 +
      sqDist (boundaryPoint a) (boundaryPoint b)/5 =
        Real.sin (2*Real.pi*(b-a))/2 + 4/5*(Real.sin (2*Real.pi*(b-a)/2))^2
    rw [boundaryPoint_chord_sq,show Real.pi*(a-b) = -(2*Real.pi*(b-a)/2) by ring,
      Real.sin_neg,show 2*Real.pi*(b-a) = 2*Real.pi*b-2*Real.pi*a by ring,Real.sin_sub]
    simp only [boundaryPoint,cross]
    ring
  have hperm : (∑ i, term (C.boundary.next i)) = ∑ i, term i :=
    Equiv.sum_comp (Equiv.ofBijective C.boundary.next ⟨C.boundary.next_injective,
      Finite.surjective_of_injective C.boundary.next_injective⟩) term
  change (359/100 : ℝ) < ∑ i, (cross (z i) (z (C.boundary.next i))/2 +
    sqDist (z i) (z (C.boundary.next i))/5)
  simp_rw [hstep]
  rw [hperm]
  exact harc

/-- The actual original face budget excludes a covering by 24 or fewer sites. -/
theorem essential_count {ρ : ℝ} (C : Prepared25 ρ) (hB : C.boundary.count = 14) :
    C.m = 25 := by
  classical
  by_contra hcount
  have hm := C.within_budget
  have hfaces : (voronoiFaces C.center).card ≤ 32 := by
    have h := b14_face_count C hB
    omega
  let o := fun i : Fin C.boundary.count => C.center (C.boundary.owner i)
  let z := C.boundary.switch
  have harc := switch_energy_lower C hB
  change (359/100 : ℝ) < ∑ i, (cross (z i) (z (C.boundary.next i))/2 +
    sqDist (z i) (z (C.boundary.next i))/5) at harc
  have hbudget := DiskCovering.N25.Lower.Classification.B14Budget.signed_budget_of_count hB C.boundary.next (fun _ => rfl) z o
  have hrods : (∑ i, (sqDist (z i) (o i) + sqDist (z i) (o (C.boundary.next i)))) ≤
      28*ρ^2 := by
    calc
      _ ≤ ∑ _i : Fin C.boundary.count, (2*ρ^2) := by
        apply Finset.sum_le_sum
        intro i _
        have ht := (DiskCovering.Geometry.Rod.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.switch_rods C.boundary) C.cover i
        change sqDist (C.boundary.switch i) (C.center (C.boundary.owner i)) +
          sqDist (C.boundary.switch i) (C.center (C.boundary.owner (C.boundary.next i))) ≤ _
        linarith only [ht.1,ht.2]
      _ = _ := by simp [hB]; ring
  have hunit : ∑ i, sqNorm (z i) = 14 := by simp [z,C.boundary.switch_unit,hB]
  rw [hunit] at hbudget
  have hr0 := C.cover.1
  have hr : ρ ≤ 239147/1000000 := C.radius_lt.le.trans
    (radius_lt_upper.le.trans (by norm_num))
  have hr2 : ρ^2 ≤ (239147/1000000 : ℝ)^2 := by
    simpa only [pow_two] using mul_self_le_mul_self hr0 hr
  have hs : Real.sqrt 3 ≤ 17321/10000 := by
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]
  have harea : DiskCovering.Energy.Analytic.CircleAnchorArea.area C.boundary.next o ≤
      32*(3*(17321/10000)/4*(239147/1000000)^2) := by
    calc
      _ ≤ ((voronoiFaces C.center).card : ℝ) * (3*Real.sqrt 3/4*ρ^2) := owner_area_upper C
      _ ≤ (32 : ℝ)*(3*(17321/10000)/4*(239147/1000000)^2) := by
        have hf : ((voronoiFaces C.center).card : ℝ) ≤ 32 := by exact_mod_cast hfaces
        gcongr
  norm_num [DiskCovering.N25.Lower.Classification.B14Budget.rodPrice,DiskCovering.N25.Lower.Classification.B14Budget.areaPrice,DiskCovering.N25.Lower.Classification.B14Budget.unitPrice] at hbudget
  linarith only [harc,hbudget,hrods,harea,hr2]

/-- An original owner may not be adjacent through the Voronoi graph to the
owner two forward. One certified matrix covers all fourteen translations. -/
theorem no_skipped_owner_edge {ρ : ℝ} (C : Prepared25 ρ) (hB : C.boundary.count=14)
    (i : Fin C.boundary.count) :
    ¬ (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink.siteGraph C.center).Adj (C.boundary.owner i)
      (C.boundary.owner (C.boundary.next (C.boundary.next i))) := by
  intro edge
  let q := B14.OwnerChord.Block000.checkedBlock.get 0
  have hq : DiskCovering.N25.Lower.Classification.B14Budget.chordCheck q = true := B14.OwnerChord.Block000.row_checked 0
  have hr : ρ ≤ 239147/1000000 := C.radius_lt.le.trans
    (radius_lt_upper.le.trans (by norm_num))
  have hr2 : ρ^2 ≤ (DiskCovering.N25.Lower.Classification.B14Budget.radiusSq : ℝ) := by
    calc
      _ ≤ (239147/1000000 : ℝ)^2 := by
        simpa only [pow_two] using mul_self_le_mul_self C.cover.1 hr
      _ = _ := by norm_num [DiskCovering.N25.Lower.Classification.B14Budget.radiusSq]
  have hcount := b14_face_count C hB
  have hf : ((voronoiFaces C.center).card : ℝ) ≤ 34 := by
    exact_mod_cast (show (voronoiFaces C.center).card ≤ 34 by have := C.within_budget; omega)
  have hface : 3*Real.sqrt 3/4*ρ^2 ≤ (DiskCovering.N25.Lower.Classification.B14Budget.faceCap : ℝ) := by
    have hroot : Real.sqrt 3 ≤ 17321/10000 := by
      nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)]
    calc
      _ ≤ (3*(17321/10000)/4 : ℝ)*(DiskCovering.N25.Lower.Classification.B14Budget.radiusSq : ℝ) := by gcongr
      _ = _ := by norm_num [DiskCovering.N25.Lower.Classification.B14Budget.faceCap]
  refine DiskCovering.N25.Lower.Classification.B14Budget.chord_excludes_at hB C.boundary.next (fun _ => rfl) q hq
    C.boundary.switch (fun j => C.center (C.boundary.owner j))
    C.boundary.switch_unit ?_ ?_ (switch_energy_lower C hB) i ?_
  · intro j
    have h := (DiskCovering.Geometry.Rod.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.switch_rods C.boundary) C.cover j
    exact ⟨h.1.trans hr2,h.2.trans hr2⟩
  · exact (owner_area_upper C).trans (mul_le_mul hf hface (by positivity) (by norm_num))
  · have he := DiskCovering.Geometry.Radial.BoundaryPathSpan.edge_length C.cover edge
    have hs := mul_self_le_mul_self (length_nonneg _) he
    let p := C.center (C.boundary.owner i)
    let q := C.center (C.boundary.owner (C.boundary.next (C.boundary.next i)))
    have hnorm : length (vsub p q) ^ 2 = sqDist p q := length_sq (vsub p q)
    change length (vsub p q) * length (vsub p q) ≤ 2 * ρ * (2 * ρ) at hs
    change sqDist p q ≤ _
    nlinarith only [hs,hnorm,hr2]

private theorem two_span_cases {n : ℕ} (hn : n=14) (step : Fin n → Fin n)
    (hv : ∀ i, (step i).val=(i.val+1)%n) (i j : Fin n) (hne : i≠j)
    (hs : DiskCovering.Geometry.Radial.BoundaryPathSpan.cyclicSpan i j ≤ 2) :
    j=step i ∨ i=step j ∨ j=step (step i) ∨ i=step (step j) := by
  subst n
  have hne' : i.val ≠ j.val := fun e => hne (Fin.ext e)
  have h2 (k : Fin 14) : (step (step k)).val=(k.val+2)%14 := by
    rw [hv,hv]
    omega
  have hi := i.isLt
  have hj := j.isLt
  dsimp only [DiskCovering.Geometry.Radial.BoundaryPathSpan.cyclicSpan] at hs
  have hcases : j.val=(i.val+1)%14 ∨ i.val=(j.val+1)%14 ∨
      j.val=(i.val+2)%14 ∨ i.val=(j.val+2)%14 := by omega
  rcases hcases with h|h|h|h
  · exact Or.inl (Fin.ext (h.trans (hv i).symm))
  · exact Or.inr (Or.inl (Fin.ext (h.trans (hv j).symm)))
  · exact Or.inr (Or.inr (Or.inl (Fin.ext (h.trans (h2 i).symm))))
  · exact Or.inr (Or.inr (Or.inr (Fin.ext (h.trans (h2 j).symm))))

/-- Every original edge between owners is one of the two outer neighbors. -/
theorem owner_edge_consecutive {ρ : ℝ} (C : Prepared25 ρ) (hB : C.boundary.count=14)
    {i j : Fin C.boundary.count}
    (edge : (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink.siteGraph C.center).Adj (C.boundary.owner i) (C.boundary.owner j)) :
    j = C.boundary.next i ∨ i = C.boundary.next j := by
  let p : (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink.siteGraph C.center).Walk
      (C.boundary.owner i) (C.boundary.owner j) := .cons edge .nil
  have h := DiskCovering.N25.Lower.Classification.BoundaryArcBounds.short_owner_span C 1 10
    (by norm_num [DiskCovering.N25.Lower.Classification.AngularCaps.cap,DiskCovering.N25.Lower.Candidate.gapCap]) (by omega) (by omega) p (by simp [p])
  have hs : DiskCovering.Geometry.Radial.BoundaryPathSpan.cyclicSpan i j ≤ 2 := by omega
  have hne : i≠j := fun eq => edge.ne (congrArg C.boundary.owner eq)
  rcases two_span_cases hB C.boundary.next (fun _ => rfl) i j hne hs with a|a|a|a
  · exact Or.inl a
  · exact Or.inr a
  · exact False.elim (no_skipped_owner_edge C hB i (a ▸ edge))
  · exact False.elim (no_skipped_owner_edge C hB j (a ▸ edge.symm))

/-- The concave area minimum is attained at thirteen full gaps and the
remaining gap. The cyclic seam is the seam of the original coverage. -/
theorem anchor_area_lower {ρ : ℝ} (C : Prepared25 ρ) :
    (3020959951 / 1000000000 : ℝ) <
      DiskCovering.Energy.Analytic.CircleAnchorArea.area C.boundary.next
        (fun i => boundaryPoint (C.boundary.turns i.castSucc)) := by
  let a : ℝ := 2 * Real.pi * (DiskCovering.N25.Lower.Candidate.gapCap : ℝ)
  let g := fun i : Fin C.boundary.count =>
    2 * Real.pi * (C.boundary.turns i.succ - C.boundary.turns i.castSucc)
  have ha : 0 ≤ a := by dsimp [a, DiskCovering.N25.Lower.Candidate.gapCap]; positivity
  have hh : a ≤ Real.pi := by
    dsimp [a, DiskCovering.N25.Lower.Candidate.gapCap]
    norm_num; linarith [Real.pi_pos]
  have hg (i : Fin C.boundary.count) : 0 ≤ g i ∧ g i ≤ a := by
    constructor
    · apply mul_nonneg (by positivity)
      exact sub_nonneg.mpr (C.boundary.turns_strict.monotone (by
        change i.val ≤ i.val + 1
        omega))
    · exact mul_le_mul_of_nonneg_left (C.gap_lt_cap i).le (by positivity)
  have hs : ∑ i, g i = 2 * Real.pi := by
    dsimp [g]
    rw [← Finset.mul_sum, C.boundary.turn_gap_sum, mul_one]
  have hl : (13 : ℝ) * a ≤ 2 * Real.pi := by
    dsimp [a, DiskCovering.N25.Lower.Candidate.gapCap]
    norm_num; linarith [Real.pi_pos]
  have hu : 2 * Real.pi ≤ (14 : ℝ) * a := by
    dsimp [a, DiskCovering.N25.Lower.Candidate.gapCap]
    norm_num; linarith [Real.pi_pos]
  have hsum := DiskCovering.Energy.Analytic.CircleAnchorArea.sineArea_lower_two_pi_concave g 13
    ha hh hg hs hl (by simpa using hu)
  have hcapcheck : Exact.Interval.RationalTrig.checkSinTurn DiskCovering.N25.Lower.Candidate.gapCap
      (4644144988 / 10^10) (4644144989 / 10^10) = true := by decide +kernel
  have hremcheck : Exact.Interval.RationalTrig.checkSinTurn (1 - 13 * DiskCovering.N25.Lower.Candidate.gapCap)
      (45314177 / 10^10) (45314178 / 10^10) = true := by decide +kernel
  have hcap := (Exact.Interval.RationalTrig.sinTurnBounds_sound _ _ _ hcapcheck).1
  have hrem := (Exact.Interval.RationalTrig.sinTurnBounds_sound _ _ _ hremcheck).1
  have harg : 2 * Real.pi * ((1 - 13 * DiskCovering.N25.Lower.Candidate.gapCap : ℚ) : ℝ) =
      2 * Real.pi - 13 * a := by
    dsimp [a]
    push_cast
    ring
  rw [harg] at hrem
  change ((4644144988 / 10^10 : ℚ) : ℝ) ≤ Real.sin a at hcap
  have hfloor : (3020959951 / 1000000000 : ℝ) <
      ((13 : ℝ) * Real.sin a + Real.sin (2 * Real.pi - 13 * a)) / 2 := by
    norm_num at hcap hrem ⊢
    linarith
  have heq : DiskCovering.Energy.Analytic.CircleAnchorArea.area C.boundary.next
      (fun i => boundaryPoint (C.boundary.turns i.castSucc)) =
      (1/2) * ∑ i, Real.sin (g i) := by
    apply congrArg ((1/2 : ℝ) * ·)
    apply Finset.sum_congr rfl
    intro i _
    change cross (boundaryPoint (C.boundary.turns i.castSucc))
      (boundaryPoint (C.boundary.turns (C.boundary.next i).castSucc)) = Real.sin (g i)
    rw [← C.boundary.switch_eq_next_start i]
    change cross (boundaryPoint (C.boundary.turns i.castSucc))
      (boundaryPoint (C.boundary.turns i.succ)) = _
    rw [show g i = 2 * Real.pi * C.boundary.turns i.succ -
        2 * Real.pi * C.boundary.turns i.castSucc by dsimp [g]; ring, Real.sin_sub]
    simp only [boundaryPoint, cross]
    ring
  rw [heq]
  exact hfloor.trans_le hsum

/-- The unique possible outside site supplies its complete original four-
or five-face star. In both cuts the complementary true face budget contradicts
the same positive fourteen-switch energy. -/
theorem full_central {ρ : ℝ} (C : Prepared25 ρ) (hB : C.boundary.count=14) :
    C.centralBlock=DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.interiorSites C.center := by
  let P := DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.interiorSites C.center\C.centralBlock
  have hm := essential_count C hB
  have hs := DiskCovering.N25.Lower.Classification.B14LowShell.at_least_nine C hB
  have alt := C.b14_count_alternatives_of_nine hB hs
  dsimp at alt
  apply C.central_eq_interior_of_outside_card_zero
  by_contra hnon
  have hP : P.card=1 := by dsimp only [P]; omega
  have hmemb := Finset.card_eq_one.mp hP
  obtain ⟨y,hy⟩ := hmemb
  have hyP : y∈P := by rw [hy]; simp
  have hc : DiskCovering.N25.Lower.Classification.B14FaceBudget.NoChord C := fun _ _ e => owner_edge_consecutive C hB e
  obtain ⟨S⟩ := DiskCovering.N25.Lower.Classification.B14Satellite.run_exists C hB hP hyP hc
  have hcount : (voronoiFaces C.center).card=34 := by have := b14_face_count C hB; omega
  have hr2 := DiskCovering.N25.Lower.Classification.B14SatelliteActual.radius_budget C
  have hcap : 3*Real.sqrt 3/4*ρ^2≤(DiskCovering.N25.Lower.Classification.B14Budget.faceCap:ℝ) := by
    have hroot : Real.sqrt 3≤17321/10000 := by nlinarith [Real.sq_sqrt (show (0:ℝ)≤3 by norm_num)]
    calc
      _ ≤ (3*(17321/10000)/4:ℝ)*(DiskCovering.N25.Lower.Classification.B14Budget.radiusSq:ℝ) := by gcongr
      _ = _ := by norm_num [DiskCovering.N25.Lower.Classification.B14Budget.faceCap]
  apply DiskCovering.N25.Lower.Classification.B14SatelliteActual.exclude (S:=S) hB (Finset.mem_sdiff.mp hyP).1 hc hcount _ (switch_energy_lower C hB)
  intro f
  have fh := directed_face_area_upper C f
  dsimp only [DiskCovering.N25.Lower.Classification.B14FaceBudget.faceArea]
  linarith only [fh,hcap]

theorem full_counts {ρ : ℝ} (C : Prepared25 ρ) (hB : C.boundary.count=14) :
    (C.centralShell.card=9 ∧ (DiskCovering.Geometry.CentralPatch.CentralBarrier.deepSites C.center).card=2) ∨
    (C.centralShell.card=10 ∧ (DiskCovering.Geometry.CentralPatch.CentralBarrier.deepSites C.center).card=1) := by
  have hm := essential_count C hB
  have hs := DiskCovering.N25.Lower.Classification.B14LowShell.at_least_nine C hB
  have hc := full_central C hB
  have hp : (DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.interiorSites C.center\C.centralBlock).card=0 := by rw [hc]; simp
  have h := C.b14_count_alternatives_of_nine hB hs
  dsimp at h
  omega

/-- Assign the signed, original-site word and central edge graph to the
numeric row of its finite source class. -/
private theorem chart_exists {ρ : ℝ} (C : Prepared25 ρ) {k d : Nat} [NeZero k]
    (sizes : k=9 ∧ d=2 ∨ k=10 ∧ d=1) (A : DiskCovering.N25.Lower.Classification.B14FullDiagram.Actual C k d) :
    ∃ (s : DiskCovering.N25.Lower.Classification.B14AnnularForm.Shape) (m : DiskCovering.N25.Lower.Classification.B14Route.Map),s∈B14.Annulus.shapes ∧ DiskCovering.N25.Lower.Classification.B14Route.Fits A.g A.graph m s := by
  rcases sizes with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact B14.Routes.coverNine A
  · exact B14.Routes.coverTen A

theorem diagram_exists {ρ : ℝ} (C : Prepared25 ρ) (hB : C.boundary.count=14) :
    Nonempty (DiskCovering.N25.Lower.Classification.B14FullDiagram.Actual C 9 2) ∨ Nonempty (DiskCovering.N25.Lower.Classification.B14FullDiagram.Actual C 10 1) := by
  let D := C.centralBoundary
  let : NeZero D.size := ⟨by have := D.size_ge_three; omega⟩
  have hc : DiskCovering.N25.Lower.Classification.B14FaceBudget.NoChord C := fun _ _ e=>owner_edge_consecutive C hB e
  obtain ⟨L,hL⟩ := DiskCovering.N25.Lower.Classification.B14AnnularWord.physical C D hB (full_central C hB) hc
  rcases full_counts C hB with h | h
  · exact Or.inl ⟨DiskCovering.N25.Lower.Classification.B14FullDiagram.build C D (k:=9) (d:=2) ⟨h.1,h.2⟩ hB L hL⟩
  · exact Or.inr ⟨DiskCovering.N25.Lower.Classification.B14FullDiagram.build C D (k:=10) (d:=1) ⟨h.1,h.2⟩ hB L hL⟩

theorem impossible {ρ : ℝ} (C : Prepared25 ρ) (hB : C.boundary.count = 14) : False := by
  have hm := essential_count C hB
  have sourceFor {k d : Nat} [NeZero k] (sizes : k=9 ∧ d=2 ∨ k=10 ∧ d=1)
      (A : DiskCovering.N25.Lower.Classification.B14FullDiagram.Actual C k d) :
      ∃ s,s∈B14.Annulus.shapes ∧ Nonempty (DiskCovering.N25.Lower.Classification.B14ShapeTransport.Original C s) := by
    obtain ⟨s,m,hs,fit⟩ := chart_exists C sizes A
    exact ⟨s,hs,⟨DiskCovering.N25.Lower.Classification.B14Route.realize A (by omega) m s fit⟩⟩
  obtain ⟨s,hs,⟨original⟩⟩ := (diagram_exists C hB).elim
    (fun ⟨A⟩ => sourceFor (Or.inl ⟨rfl,rfl⟩) A) (fun ⟨A⟩ => sourceFor (Or.inr ⟨rfl,rfl⟩) A)
  have count : (voronoiFaces C.center).card=34 := by
    have := b14_face_count C hB
    omega
  obtain ⟨r,listed,shape⟩ := B14.Annulus.shape_exists hs
  let source := DiskCovering.N25.Lower.Classification.B14ShapeTransport.chart original r shape
  apply DiskCovering.N25.Lower.Classification.B14AnnularActual.impossible source (B14.Annulus.listed_checked listed)
    (by simpa [VoronoiFace] using count) _ (switch_energy_lower C hB)
    (by simpa only [DiskCovering.N25.Lower.Classification.B14AnnularForm.floorArea, Rat.cast_div, Rat.cast_ofNat] using anchor_area_lower C)
  intro f
  have hf := directed_face_area_upper C f
  have hp := DiskCovering.N25.Lower.Classification.B14AnnularForm.areaCap C
  dsimp only [DiskCovering.N25.Lower.Classification.B14FaceBudget.faceArea]
  linarith only [hf,hp]

end DiskCovering.N25.Lower.Classification.B14Exclusion
