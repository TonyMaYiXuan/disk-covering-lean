module

public import DiskCovering.Geometry.Basic.AffineTriangle
public import DiskCovering.Geometry.Circle.EmptyTriangle
public import DiskCovering.Geometry.UnitDiskVoronoi.Graph
public import DiskCovering.Geometry.Radial.RadialFaceExtension

@[expose] public section

/-!
# A local, algebraic replacement screen for a real empty-circle edge

If the segment from an actual site z to a point p in its nearest cell crosses
an actual edge ab, then p lies in the switching triangle a,b,w of that edge's
strict empty witness. Consequently one of the ORIGINAL endpoint disks covers
p. No winding number, polygon deformation or unspecified Jordan theorem is
used. The argument works for a closed crossing, including an edge endpoint;
the endpoint alternatives are eliminated by strict nearest inequalities.
-/
namespace DiskCovering.Geometry.Circle.EmptyEdgeScreen
open DiskCovering.Geometry.Rod (orient)
open DiskCovering.Geometry.Basic (InTriangle blend cross dot sqDist_pos switching_triangle_covered vsub)
open DiskCovering.Geometry.UnitDiskVoronoi (VoronoiCell cell_distance_le)
open Basic.AffineTriangle DiskCovering.Geometry.Circle.EmptyTriangle
open scoped BigOperators
noncomputable section

/-- Strictness is for all other actual site labels, not a symbolic face. -/
structure StrictPairWitness {n : ℕ} (c : Fin n → Point) (i j : Fin n) (r : ℝ)
    extends PairWitness c i j r where
  inside : inUnitDisk point
  strict : ∀ k, k ≠ i → k ≠ j → sqDist point (c i) < sqDist point (c k)

/-- A point with exactly two nearest labels is a strict empty witness. -/
def strictWitnessAt {n : ℕ} {c : Fin n → Point} {i j : Fin n}
    {r : ℝ} (hc : covers n c r) {p : Point}
    (hi : VoronoiCell c i p) (hj : VoronoiCell c j p)
    (honly : ∀ k, VoronoiCell c k p → k=i ∨ k=j) :
    StrictPairWitness c i j r where
  point := p
  equal := le_antisymm (hi.2 j) (hj.2 i)
  nearest := hi.2
  bound := cell_distance_le hc hi
  inside := hi.1
  strict := by
    intro k hki hkj
    by_contra hh
    have he : sqDist p (c k)=sqDist p (c i) :=
      le_antisymm (le_of_not_gt hh) (hi.2 k)
    have hk : VoronoiCell c k p := ⟨hi.1, by intro l; rw [he]; exact hi.2 l⟩
    rcases honly k hk with h | h
    · exact hki h
    · exact hkj h

/-- Every actual dual edge has a short STRICT empty witness. At a triple
endpoint use an interior point of the same shared Voronoi edge; at a double
point the original witness already works. Radial normalization is used only
for the former extension, never to invent a new adjacency. -/
theorem strictPair_of_adjacent {n : ℕ} {c : Fin n → Point} {r : ℝ}
    (h : Radial.RadialNormalization.NormalizedCover c r) {i j : Fin n}
    (hadj : DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAdjacent c i j) :
    Nonempty (StrictPairWitness c i j r) := by
  classical
  obtain ⟨hij,p,hi,hj⟩ := hadj
  by_cases hex : ∃ k, k≠i ∧ k≠j ∧ VoronoiCell c k p
  · obtain ⟨k,hki,hkj,hk⟩ := hex
    obtain ⟨q,hqp,hiq,hjq⟩ :=
      Radial.UnitDiskVoronoi.RadialFaceExtension.triple_pair_has_second_shared_point
        h hij hkj.symm hki.symm hi hj hk
    obtain ⟨him,hjm,honly⟩ :=
      DiskCovering.Geometry.UnitDiskVoronoi.pair_shared_edge_strict_interior_has_exactly_two_owners
        c h.no_three_collinear hij hqp.symm hi hj hiq hjq
        (a := (1/2 : ℝ)) (by norm_num) (by norm_num)
    exact ⟨strictWitnessAt h.covering him hjm honly⟩
  · refine ⟨strictWitnessAt h.covering hi hj ?_⟩
    intro k hk
    by_cases hki : k=i
    · exact Or.inl hki
    by_cases hkj : k=j
    · exact Or.inr hkj
    exact (hex ⟨k,hki,hkj,hk⟩).elim

private theorem wedge_coefficients {A E B D C u v s : ℝ}
    (hA : 0 < A) (hE : 0 < E) (hB : 0 < B) (hD : 0 < D) (hC : 0 < C)
    (hdet : 0 < B*D-A*E) (hs : 0 ≤ s)
    (hfirst : 0 ≤ -A*u+B*v-C*s) (hsecond : 0 ≤ D*u-E*v-C*s) :
    0 ≤ u ∧ 0 ≤ v := by
  have hp1 := mul_nonneg hE.le hfirst
  have hp2 := mul_nonneg hB.le hsecond
  have hpen1 := mul_nonneg (mul_nonneg (add_pos hE hB).le hC.le) hs
  have hsum1 : E*(-A*u+B*v-C*s)+B*(D*u-E*v-C*s) =
      (B*D-A*E)*u-(E+B)*C*s := by ring
  have hu : 0 ≤ (B*D-A*E)*u := by linarith only [hp1,hp2,hpen1,hsum1]
  have hp3 := mul_nonneg hD.le hfirst
  have hp4 := mul_nonneg hA.le hsecond
  have hpen2 := mul_nonneg (mul_nonneg (add_pos hD hA).le hC.le) hs
  have hsum2 : D*(-A*u+B*v-C*s)+A*(D*u-E*v-C*s) =
      (B*D-A*E)*v-(D+A)*C*s := by ring
  have hv : 0 ≤ (B*D-A*E)*v := by linarith only [hp3,hp4,hpen2,hsum2]
  constructor
  · by_contra hh
    have hn := mul_neg_of_pos_of_neg hdet (lt_of_not_ge hh)
    linarith
  · by_contra hh
    have hn := mul_neg_of_pos_of_neg hdet (lt_of_not_ge hh)
    linarith

private theorem collinear_bisector {a b w : Point}
    (hL : 0 < sqDist a b) (heq : sqDist w a=sqDist w b)
    (hc : orient a b w=0) : w=blend (1/2) a b := by
  let m := blend (1/2) a b
  have hd : dot (vsub b a) (vsub w m)=0 := by
    dsimp [dot,vsub,m,blend,sqDist] at *
    nlinarith only [heq]
  have hx : cross (vsub b a) (vsub w m)=0 := by
    have hh : cross (vsub b a) (vsub w m)=orient a b w := by
      dsimp [cross,orient,vsub,m,blend]; ring
    rw [hh,hc]
  have hid : sqDist a b*sqDist w m =
      (dot (vsub b a) (vsub w m))^2+(cross (vsub b a) (vsub w m))^2 := by
    dsimp [sqDist,dot,cross,vsub]; ring
  rw [hd,hx] at hid
  have hz : sqDist w m=0 := by nlinarith only [hid,hL]
  have hn1 := sq_nonneg (w.1-m.1)
  have hn2 := sq_nonneg (w.2-m.2)
  have he1 : w.1=m.1 := by dsimp [sqDist] at hz; nlinarith
  have he2 : w.2=m.2 := by dsimp [sqDist] at hz; nlinarith
  exact Prod.ext he1 he2

/-- A nearest-cell segment crossing a strict empty pair is trapped in the
actual switching triangle. Only comparisons to these SAME two endpoints
are needed; all other nearest inequalities may be retained by the caller. -/
theorem trapped_in_switching_triangle {a b w z p : Point} {t l : ℝ}
    (heq : sqDist w a=sqDist w b) (hempty : sqDist w a<sqDist w z)
    (hpa : sqDist p z≤sqDist p a) (hpb : sqDist p z≤sqDist p b)
    (ht : 0<t) (ht1 : t<1) (hl : 0≤l) (hl1 : l≤1)
    (hcross : blend t z p=blend l a b) : InTriangle a b w p := by
  let q := blend t z p
  let L := sqDist a b
  let A := sqDist a z
  let E := sqDist b z
  let B := L-E
  let D := L-A
  let C := sqDist w z-sqDist w a
  have hC : 0<C := sub_pos.mpr hempty
  have hza : z≠a := by intro he; subst z; exact (lt_irrefl _ hempty)
  have hzb : z≠b := by intro he; subst z; exact (not_lt_of_ge heq.ge) hempty
  have hA : 0<A := sqDist_pos hza.symm
  have hE : 0<E := sqDist_pos hzb.symm
  have hga : 0≤gap a z p := sub_nonneg.mpr hpa
  have hgb : 0≤gap b z p := sub_nonneg.mpr hpb
  have hqa : 0<gap a z q := by
    rw [show q=blend t z p from rfl,gap_blend]
    have hh : gap a z z=A := by dsimp [gap,A,sqDist]; ring
    rw [hh]
    exact add_pos_of_pos_of_nonneg (mul_pos ht hA)
      (mul_nonneg (sub_pos.mpr ht1).le hga)
  have hqb : 0<gap b z q := by
    rw [show q=blend t z p from rfl,gap_blend]
    have hh : gap b z z=E := by dsimp [gap,E,sqDist]; ring
    rw [hh]
    exact add_pos_of_pos_of_nonneg (mul_pos ht hE)
      (mul_nonneg (sub_pos.mpr ht1).le hgb)
  have qa : gap a z q= -l*A+(1-l)*B := by
    rw [show q=blend l a b from hcross,gap_blend]
    dsimp [gap,A,B,E,L,sqDist]; ring
  have qb : gap b z q= l*D-(1-l)*E := by
    rw [show q=blend l a b from hcross,gap_blend]
    dsimp [gap,D,A,E,L,sqDist]; ring
  have hB : 0<B := by
    by_contra hh
    have hn1 := mul_nonneg hl hA.le
    have hn2 := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hl1) (le_of_not_gt hh)
    linarith only [qa,hqa,hn1,hn2]
  have hD : 0<D := by
    by_contra hh
    have hn1 := mul_nonpos_of_nonneg_of_nonpos hl (le_of_not_gt hh)
    have hn2 := mul_nonneg (sub_nonneg.mpr hl1) hE.le
    linarith only [qb,hqb,hn1,hn2]
  have hdet : 0<B*D-A*E := by
    have hp1 := mul_pos hD hqa
    have hp2 := mul_pos hA hqb
    have hid : D*gap a z q+A*gap b z q=(1-l)*(B*D-A*E) := by
      rw [qa,qb]; ring
    by_contra hh
    have hn := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hl1) (le_of_not_gt hh)
    linarith only [hid,hp1,hp2,hn]
  have hL : 0<L := by dsimp [B] at hB; linarith
  by_cases harea : orient a b w=0
  · have hmid := collinear_bisector hL heq harea
    have hid : B*D-A*E= -2*L*C := by
      dsimp [A,B,D,E,L,C]
      rw [hmid]
      dsimp [sqDist,blend]
      ring
    have hp := mul_pos hL hC
    nlinarith only [hid,hdet,hp]
  · have ga (x : Point) : gap a z x =
        -A*coordinates a b w x 0+B*coordinates a b w x 1-C*coordinates a b w x 2 := by
      rw [gap_coordinates harea]
      simp only [Fin.sum_univ_succ,Matrix.cons_val_zero,Matrix.cons_val_succ,
        Fin.sum_univ_zero,add_zero]
      dsimp [gap,A,B,E,L,C,sqDist]
      ring
    have gb (x : Point) : gap b z x =
        D*coordinates a b w x 0-E*coordinates a b w x 1-C*coordinates a b w x 2 := by
      have hh := gap_coordinates harea x b z
      simp only [Fin.sum_univ_succ,Matrix.cons_val_zero,Matrix.cons_val_succ,
        Fin.sum_univ_zero,add_zero] at hh
      have hterm : gap b z w= -C := by
        dsimp [gap,C]
        rw [← heq]
        ring
      rw [hterm] at hh
      rw [hh]
      dsimp [gap,D,A,E,L,sqDist]
      ring
    have inside (x : Point) (hx0 : 0≤gap a z x) (hx1 : 0≤gap b z x)
        (hx2 : 0≤coordinates a b w x 2) : InTriangle a b w x := by
      have hnon := wedge_coefficients hA hE hB hD hC hdet hx2
        (by simpa only [ga x] using hx0) (by simpa only [gb x] using hx1)
      apply of_nonneg harea
      intro i; fin_cases i
      · exact hnon.1
      · exact hnon.2
      · exact hx2
    have hz2 : coordinates a b w z 2<0 := by
      by_contra hh
      have hzT := inside z (by simp [gap,sqDist]; positivity)
        (by simp [gap,sqDist]; positivity) (le_of_not_gt hh)
      have hzD := disk_of_triangle hzT (le_refl (sqDist w a)) heq.ge
        (show sqDist w w≤sqDist w a by simp [sqDist]; positivity)
      exact (not_le_of_gt hempty) hzD
    have hq2 : coordinates a b w q 2=0 := by
      rw [show q=blend l a b from hcross,base_coordinates harea]
      rfl
    have hline : 0=t*coordinates a b w z 2+(1-t)*coordinates a b w p 2 := by
      rw [show q=blend t z p from rfl,blend_coordinates] at hq2
      exact hq2.symm
    have hp2 : 0<coordinates a b w p 2 := by
      by_contra hh
      have hn1 := mul_neg_of_pos_of_neg ht hz2
      have hn2 := mul_nonpos_of_nonneg_of_nonpos (sub_pos.mpr ht1).le (le_of_not_gt hh)
      linarith only [hline,hn1,hn2]
    exact inside p hga hgb hp2.le

/-- The local replacement screen. No shape or orientation assumption is
made about the rest of a surrounding polygon. -/
theorem crossing_covered {a b w z p : Point} {r t l : ℝ}
    (heq : sqDist w a=sqDist w b) (hempty : sqDist w a<sqDist w z)
    (hbound : sqDist w a≤r^2)
    (hpa : sqDist p z≤sqDist p a) (hpb : sqDist p z≤sqDist p b)
    (ht : 0<t) (ht1 : t<1) (hl : 0≤l) (hl1 : l≤1)
    (hcross : blend t z p=blend l a b) :
    sqDist p a≤r^2 ∨ sqDist p b≤r^2 := by
  exact switching_triangle_covered hbound (heq.symm.trans_le hbound)
    (trapped_in_switching_triangle heq hempty hpa hpb ht ht1 hl hl1 hcross)

/-- The complete triangle responsibility screen, including exterior
Voronoi responsibility. The original endpoints and witnesses are unchanged. -/
theorem triangle_screen {n : ℕ} {v : Fin n → Point} {i j k z : Fin n} {r : ℝ}
    (ha : 0<orient (v i) (v j) (v k))
    (hzab : 0<orient (v i) (v j) (v z))
    (hzbc : 0<orient (v j) (v k) (v z))
    (hzca : 0<orient (v k) (v i) (v z))
    (Wab : StrictPairWitness v i j r) (Wbc : StrictPairWitness v j k r)
    (Wca : StrictPairWitness v k i r)
    {p : Point} (hnear : ∀ l, sqDist p (v z)≤sqDist p (v l))
    (hp : ¬ InTriangle (v i) (v j) (v k) p) :
    sqDist p (v i)≤r^2 ∨ sqDist p (v j)≤r^2 ∨ sqDist p (v k)≤r^2 := by
  have hzi : z≠i := by intro he; subst z; simp at hzab
  have hzj : z≠j := by intro he; subst z; simp at hzab
  have hzk : z≠k := by intro he; subst z; simp at hzbc
  obtain ⟨t,ht,ht1,hcross⟩ := Basic.AffineTriangle.exit ha hzab hzbc hzca hp
  rcases hcross with ⟨l,hl,hl1,he⟩ | ⟨l,hl,hl1,he⟩ | ⟨l,hl,hl1,he⟩
  · rcases crossing_covered Wab.equal (Wab.strict z hzi hzj) Wab.bound
      (hnear i) (hnear j) ht ht1 hl hl1 he with hi | hj
    · exact Or.inl hi
    · exact Or.inr (Or.inl hj)
  · rcases crossing_covered Wbc.equal (Wbc.strict z hzj hzk) Wbc.bound
      (hnear j) (hnear k) ht ht1 hl hl1 he with hj | hk
    · exact Or.inr (Or.inl hj)
    · exact Or.inr (Or.inr hk)
  · rcases crossing_covered Wca.equal (Wca.strict z hzk hzi) Wca.bound
      (hnear k) (hnear i) ht ht1 hl hl1 he with hk | hi
    · exact Or.inr (Or.inr hk)
    · exact Or.inl hi




end
end DiskCovering.Geometry.Circle.EmptyEdgeScreen
