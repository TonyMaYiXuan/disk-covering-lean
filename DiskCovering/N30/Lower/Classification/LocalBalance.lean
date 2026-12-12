module

public import DiskCovering.N30.Lower.Classification.MinimumWeights

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.LocalBalance
open DiskCovering.Geometry.Basic (cross dot sqNorm sqNorm_scale vsmul vsub)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N30.Lower.Classification.MinimumWeights DiskCovering.N30.Lower.Classification.FaceStressModel DiskCovering.N30.Lower.Classification.FaceResolvedCoverStress
open scoped BigOperators Classical
noncomputable section

variable {n : ℕ} {R : ℝ} {D : RadialStrictVoronoiCover n R}
abbrev Vertex (f : D.Face) := {j : Fin D.m // j∈f.val}

def faceWeight (w : Leg D → ℝ) (f : D.Face) (j : Vertex f) := w (.inl ⟨f,j⟩)
def part (b : Bool) (p : Point) : ℝ := if b then p.2 else p.1

def faceMove (s : State D) (f : D.Face) (b : Bool) : Param s
  | some (.inl (.inr g,c)) => if g=f ∧ c=b then 1/2 else 0
  | _ => 0

def siteMove (s : State D) (j : Fin D.m) (b : Bool) : Param s
  | some (.inl (.inl i,c)) => if i=j ∧ c=b then -(1/2) else 0
  | _ => 0

def switchMove (s : State D) (p : Point) : Param s
  | some (.inr a) => if a.val=p then 1/2 else 0
  | _ => 0

def radialMove (s : State D) : Param s
  | none => 1
  | some _ => 0

def radialProjection (s : State D) (j : Fin D.B × Bool) : ℝ :=
  dot (s.q j.1) (vsub (s.q j.1) (s.c (site (.inr j))))

/-- These three equations use one weight function on the original incidence
labels. A switch equation sums all labels at its physical point. -/
structure Balanced (s : State D) (w : Leg D → ℝ) : Prop where
  nonnegative : ∀ l, 0≤w l
  inactive : ∀ l, s.row l ≠ 0 → w l = 0
  mass : ∑ l,w l = s.Q/2
  face : ∀ (f : D.Face) (b : Bool),
    ∑ i : Vertex f, faceWeight w f i * part b (vsub (s.w f) (s.c i.val)) = 0
  station : ∀ (i : Fin D.m) (b : Bool),
    ∑ l, (if site l=i then w l * part b (vsub (tip s l) (s.c i)) else 0) = 0
  switch : ∀ p : Point,
    ∑ j : Fin D.B × Bool, (if s.q j.1=p then
      w (.inr j)*cross p (vsub p (s.c (site (.inr j)))) else 0) = 0
  radial : ∑ j : Fin D.B × Bool, w (.inr j) * (2 * radialProjection s j / s.Q) = 1

private theorem local_of_virtual (s : State D) (w : Leg D → ℝ)
    (hp : ∀ l,0≤w l) (hn : ∀ l, s.row l≠0 → w l=0) (hm : ∑ l,w l=s.Q/2)
    (h : ∀ u : Param s, ∑ l, w l*rodVelocity s u l = u none) : Balanced s w := by
  classical
  refine ⟨hp,hn,hm,?_,?_,?_,?_⟩
  · intro f b
    let u := faceMove s f b
    have hh := h u
    have zero (i : Fin D.B × Bool) : w (.inr i)*rodVelocity s u (.inr i) = 0 := by
      obtain ⟨j,k⟩ := i
      cases k <;> simp [u,rodVelocity,tip,tipVelocity,site,siteVelocity,faceMove,dot,vsub]
    have one (g : D.Face) : (∑ j : Vertex g, w (.inl ⟨g,j⟩)*rodVelocity s u (.inl ⟨g,j⟩)) =
        if g=f then ∑ j : Vertex f, faceWeight w f j*part b (vsub (s.w f) (s.c j.val)) else 0 := by
      by_cases he : g=f
      · subst g
        rw [ite_eq_left rfl]
        apply Finset.sum_congr rfl
        intro j _
        cases b <;> simp [u,rodVelocity,faceMove,tipVelocity,tip,site,siteVelocity,faceVelocity,
          faceWeight,part,dot,vsub, -mul_eq_mul_left_iff] <;> ring
      · rw [ite_eq_right he]
        apply Finset.sum_eq_zero
        intro j _
        simp [u,rodVelocity,tipVelocity,faceMove,tip,site,siteVelocity,faceVelocity,he,dot,vsub]
    rw [Fintype.sum_sum_type,Fintype.sum_sigma] at hh
    simp only [zero,one,Finset.sum_const_zero,add_zero] at hh
    simpa [u,faceMove] using hh
  · intro i b
    let u := siteMove s i b
    have hh := h u
    have eqn (l : Leg D) : w l*rodVelocity s u l =
        if site l=i then w l*part b (vsub (tip s l) (s.c i)) else 0 := by
      rcases l with ⟨f,j⟩ | ⟨a,t⟩
      · by_cases hji : j.val=i <;> cases b <;>
          simp [u,rodVelocity,tipVelocity,tip,site,siteVelocity,faceVelocity,siteMove,hji,dot,vsub,part, -mul_eq_mul_left_iff] <;> ring
      · cases t
        · by_cases hji : D.boundary.owner a=i <;> cases b <;>
            simp [u,rodVelocity,tipVelocity,tip,site,siteVelocity,siteMove,hji,dot,vsub,part, -mul_eq_mul_left_iff] <;> ring
        · by_cases hji : D.boundary.owner (D.boundary.next a)=i <;> cases b <;>
            simp [u,rodVelocity,tipVelocity,tip,site,siteVelocity,siteMove,hji,dot,vsub,part, -mul_eq_mul_left_iff] <;> ring
    simpa only [eqn, show u none = 0 from rfl] using hh
  · intro p
    let u := switchMove s p
    have hh := h u
    have zero (a : Σ f : D.Face, Vertex f) : w (.inl a)*rodVelocity s u (.inl a) = 0 := by
      obtain ⟨f,j⟩ := a
      simp [u,rodVelocity,tipVelocity,tip,site,siteVelocity,faceVelocity,switchMove,vsub,dot]
    have one (j : Fin D.B × Bool) : w (.inr j)*rodVelocity s u (.inr j) =
        if s.q j.1=p then w (.inr j)*cross p (vsub p (s.c (site (.inr j)))) else 0 := by
      obtain ⟨a,t⟩ := j
      by_cases eqn : s.q a=p <;> cases t <;>
        simp [u,switchMove,rodVelocity,tipVelocity,tip,site,anchor,siteVelocity,eqn,cross,dot,vsub, -mul_eq_mul_left_iff] <;> ring
    rw [Fintype.sum_sum_type] at hh
    simpa only [zero, one, Finset.sum_const_zero, zero_add, show u none = 0 from rfl] using hh

  · let u := radialMove s
    have hh := h u
    have zero (a : Σ f : D.Face, Vertex f) : w (.inl a)*rodVelocity s u (.inl a) = 0 := by
      obtain ⟨f,j⟩ := a
      simp [u,rodVelocity,tipVelocity,tip,site,siteVelocity,faceVelocity,radialMove,vsub,dot]
    have one (j : Fin D.B × Bool) : w (.inr j)*rodVelocity s u (.inr j) =
        w (.inr j) * (2 * radialProjection s j / s.Q) := by
      obtain ⟨a,t⟩ := j
      cases t <;> simp [u,radialMove,rodVelocity,tipVelocity,tip,site,siteVelocity,
        radialProjection,dot,vsub,div_eq_mul_inv, -mul_eq_mul_left_iff] <;> ring
    rw [Fintype.sum_sum_type] at hh
    simpa only [zero, one, Finset.sum_const_zero, zero_add, show u none = 1 from rfl] using hh

theorem minimum_balanced {ρ : ℝ} (M : StrictModel ρ) :
    ∃ w : Leg (DiskCovering.N30.Lower.Classification.MinimumStress.original M).val → ℝ, Balanced (DiskCovering.N30.Lower.Classification.MinimumStress.scaled M) w := by
  obtain ⟨w,hp,hn,hm,h⟩ := force_balance M
  exact ⟨w,local_of_virtual _ w hp hn hm h⟩

variable {s : State D} {w : Leg D → ℝ}

theorem Balanced.unit_face (H : Balanced s w) (f : D.Face) (i : Vertex f)
    (hi : 0<faceWeight w f i) : sqDist (s.w f) (s.c i.val)=1 := by
  have he : s.row (.inl ⟨f,i⟩)=0 := by
    by_contra h
    exact hi.ne' (H.inactive _ h)
  exact sub_eq_zero.mp he

theorem Balanced.positive_switch (H : Balanced s w) : ∃ j : Fin D.B × Bool, 0<w (.inr j) := by
  by_contra! hz
  have hzero (j : Fin D.B × Bool) : w (.inr j)=0 := le_antisymm (hz j) (H.nonnegative _)
  have h := H.radial
  simp [hzero] at h

/-- A positive leg of an independently movable face requires a second positive
leg on that very face. -/
theorem Balanced.second_leg (H : Balanced s w) (f : D.Face) (i : Vertex f) (hi : 0<faceWeight w f i) :
    ∃ j : Vertex f, j≠i ∧ 0<faceWeight w f j := by
  classical
  by_contra! alone
  have hzero (j : Vertex f) (hne : j≠i) : faceWeight w f j=0 :=
    le_antisymm (alone j hne) (H.nonnegative _)
  have coord (b : Bool) : part b (vsub (s.w f) (s.c i.val))=0 := by
    have hsum := H.face f b
    rw [Finset.sum_eq_single i] at hsum
    · exact (mul_eq_zero.mp hsum).resolve_left hi.ne'
    · intro j _ hj
      rw [hzero j hj,zero_mul]
    · simp
  have hx : (s.w f).1-(s.c i.val).1=0 := coord false
  have hy : (s.w f).2-(s.c i.val).2=0 := coord true
  have he := H.unit_face f i hi
  simp [sqDist,hx,hy] at he

/-- The two active incidence labels have equal price. Their common face point
is the midpoint in both original Cartesian coordinates. -/
theorem Balanced.two_positive (H : Balanced s w) (f : D.Face) (i j : Vertex f)
    (hne : i≠j) (hi : 0<faceWeight w f i) (hj : 0<faceWeight w f j)
    (rest : ∀ k : Vertex f, k≠i → k≠j → faceWeight w f k=0) :
    faceWeight w f i=faceWeight w f j ∧ 2*(s.w f).1=(s.c i.val).1+(s.c j.val).1 ∧
      2*(s.w f).2=(s.c i.val).2+(s.c j.val).2 := by
  classical
  have coords (b : Bool) :
      faceWeight w f i * part b (vsub (s.w f) (s.c i.val)) +
      faceWeight w f j * part b (vsub (s.w f) (s.c j.val)) = 0 := by
    let F := fun k : Vertex f => faceWeight w f k*part b (vsub (s.w f) (s.c k.val))
    have hcut : ∑ k ∈ ({i,j} : Finset (Vertex f)), F k = ∑ k, F k := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro k _ hk
      have ne := not_or.mp (show ¬(k=i ∨ k=j) by simpa using hk)
      simp [F,rest k ne.1 ne.2]
    have hs : ∑ k, F k = 0 := H.face f b
    simpa [F,hne] using hcut.trans hs
  exact two_leg_midpoint hi hj (H.unit_face f i hi) (H.unit_face f j hj) (coords false) (coords true)

/-- At the same closed minimum the strict radial wall holds for every center.
Thus a face located at a switch supports no weight, even when several switch
labels have collapsed there. -/
theorem no_load_at_switch {ρ : ℝ} (M : StrictModel ρ) {w : Leg (DiskCovering.N30.Lower.Classification.MinimumStress.original M).val → ℝ}
    (H : Balanced (DiskCovering.N30.Lower.Classification.MinimumStress.scaled M) w) (f : (DiskCovering.N30.Lower.Classification.MinimumStress.original M).val.Face)
    (j : Fin (DiskCovering.N30.Lower.Classification.MinimumStress.original M).val.B)
    (he : (DiskCovering.N30.Lower.Classification.MinimumStress.scaled M).w f = (DiskCovering.N30.Lower.Classification.MinimumStress.scaled M).q j) :
    ∀ i : Vertex f, faceWeight w f i = 0 := by
  let s := DiskCovering.N30.Lower.Classification.MinimumStress.scaled M
  have hQ : 0 < s.Q := zero_lt_one.trans (DiskCovering.N30.Lower.Classification.MinimumStress.admissible M).1
  have hunit : sqNorm (s.q j)=s.Q^2 := (DiskCovering.N30.Lower.Classification.MinimumStress.admissible M).2.1 j
  have hwall (i : Fin (DiskCovering.N30.Lower.Classification.MinimumStress.original M).val.m) : sqNorm (s.c i)<s.Q^2 := by
    change sqNorm (vsmul (DiskCovering.N30.Lower.Classification.MinimumStress.Q M) _) < (DiskCovering.N30.Lower.Classification.MinimumStress.Q M)^2
    rw [sqNorm_scale]
    have positive : 0 < DiskCovering.N30.Lower.Classification.MinimumStress.Q M := hQ
    simpa only [mul_one] using mul_lt_mul_of_pos_left
      (DiskCovering.N30.Lower.Classification.LimitDiagram.minimum_wall M (Fin.cast (DiskCovering.N30.Lower.Classification.MinimumStress.original M).property i)).2
      (sq_pos_of_pos positive)
  have inward (i : Vertex f) : 0<dot (s.q j) (vsub (s.q j) (s.c i.val)) := by
    have hw := hwall i.val
    dsimp [dot,sqNorm,vsub] at hw hunit ⊢
    nlinarith only [hw,hunit,sq_nonneg ((s.q j).1-(s.c i.val).1),sq_nonneg ((s.q j).2-(s.c i.val).2)]
  apply no_face_load_at_anchor (s.q j) (fun i : Vertex f => s.c i.val) (faceWeight w f)
    (fun i => H.nonnegative _) inward
  · have hx := H.face f false
    simpa [part,vsub,he] using hx
  · have hy := H.face f true
    simpa [part,vsub,he] using hy

/-- The same original physical stress furnishes local face alternatives, a
positive switch leg, and the exclusion of any loaded face at any switch. -/
structure Resolved {ρ : ℝ} (M : StrictModel ρ) (w : Leg (DiskCovering.N30.Lower.Classification.MinimumStress.original M).val → ℝ) : Prop
    extends Balanced (DiskCovering.N30.Lower.Classification.MinimumStress.scaled M) w where
  some_switch : ∃ j : Fin (DiskCovering.N30.Lower.Classification.MinimumStress.original M).val.B × Bool, 0<w (.inr j)
  another : ∀ f (i : Vertex f), 0<faceWeight w f i →
    ∃ j : Vertex f, j≠i ∧ 0<faceWeight w f j
  midpoint : ∀ f (i j : Vertex f), i≠j → 0<faceWeight w f i → 0<faceWeight w f j →
    (∀ k : Vertex f, k≠i → k≠j → faceWeight w f k=0) →
    let s := DiskCovering.N30.Lower.Classification.MinimumStress.scaled M
    faceWeight w f i=faceWeight w f j ∧ 2*(s.w f).1=(s.c i.val).1+(s.c j.val).1 ∧
      2*(s.w f).2=(s.c i.val).2+(s.c j.val).2
  unloaded : ∀ f j, (DiskCovering.N30.Lower.Classification.MinimumStress.scaled M).w f=(DiskCovering.N30.Lower.Classification.MinimumStress.scaled M).q j →
    ∀ i : Vertex f, faceWeight w f i=0

theorem minimum_resolved {ρ : ℝ} (M : StrictModel ρ) :
    ∃ w : Leg (DiskCovering.N30.Lower.Classification.MinimumStress.original M).val → ℝ, Resolved M w := by
  obtain ⟨w,H⟩ := minimum_balanced M
  exact ⟨w,⟨H,H.positive_switch,H.second_leg,H.two_positive,no_load_at_switch M H⟩⟩

end
end DiskCovering.N30.Lower.Classification.LocalBalance
