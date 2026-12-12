module

public import DiskCovering.N30.Lower.B15.PositiveCells.CommonEnd
public import DiskCovering.N30.Lower.Classification.LocalBalance

@[expose] public section

namespace DiskCovering.N30.Lower.B15.PositiveCells
open DiskCovering.Geometry.Basic (cross dot vsub)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N30.Lower.Classification Classification.FaceStressModel Classification.MinimumWeights Classification.LocalBalance
open scoped BigOperators Classical
noncomputable section

private theorem sign_bracket {ι : Type*} [Fintype ι] (w h : ι → ℝ)
    (hw : ∀ i, 0≤w i) (he : ∑ i,w i*h i=0) (hn : ∃ i,0<w i) :
    (∃ i,0<w i ∧ h i≤0) ∧ (∃ i,0<w i ∧ 0≤h i) := by
  have left (f : ι → ℝ) (ht : ∑ i,w i*f i=0) : ∃ i,0<w i ∧ f i≤0 := by
    by_contra! h
    obtain ⟨j,hj⟩ := hn
    have hs := Finset.sum_pos' (s:=Finset.univ) (f:=fun i => w i*f i)
      (fun i _ => by
        rcases (hw i).eq_or_lt with hz|hp
        · simp [←hz]
        · exact mul_nonneg hp.le (h i hp).le)
      ⟨j,Finset.mem_univ _,mul_pos hj (h j hj)⟩
    linarith
  obtain ⟨j,hj,hj'⟩ := left (fun i => -h i) (by simp [Finset.sum_neg_distrib,he])
  exact ⟨left h he,⟨j,hj,by linarith⟩⟩

variable {n : ℕ} {R : ℝ} {D : RadialStrictVoronoiCover n R}
variable {s : State D} {w : Leg D → ℝ}

/-- Activity is tested with the original face/switch label of the leg.
A single multiplier proves its exact unit length at the extremal positions. -/
theorem unit_of_positive (H : Balanced s w) (l : Leg D) (hw : 0<w l) :
    sqDist (tip s l) (s.c (site l)) = 1 := by
  have hr : s.row l=0 := by by_contra h; linarith [H.inactive l h]
  rcases l with ⟨f,i⟩ | ⟨j,b⟩
  · exact sub_eq_zero.mp hr
  · cases b <;> exact sub_eq_zero.mp hr

/-- No open half-plane through a loaded physical site contains all incident
positive rods. Zero rows and positive collinear pairs are both allowed. -/
theorem site_bracket (H : Balanced s w) (v : Fin D.m) (normal : Point)
    (hl : ∃ e, site e=v ∧ 0<w e) :
    (∃ e, site e=v ∧ 0<w e ∧ dot normal (vsub (tip s e) (s.c v))≤0) ∧
    (∃ e, site e=v ∧ 0<w e ∧ 0≤dot normal (vsub (tip s e) (s.c v))) := by
  let W (e : Leg D) := if site e=v then w e else 0
  let ray (e : Leg D) := vsub (tip s e) (s.c v)
  have nz : ∃ e,0<W e := by obtain ⟨e,he,hp⟩ := hl; exact ⟨e,by simpa [W,he] using hp⟩
  have hw (e : Leg D) : 0≤W e := by by_cases h : site e=v <;> simp [W,h,H.nonnegative]
  have coord (b : Bool) : ∑ e,W e*part b (ray e)=0 := by
    convert H.station v b using 1
    apply Finset.sum_congr rfl
    intro e _
    by_cases h : site e=v <;> simp [W,ray,h]
  have normal_sum : ∑ e,W e*dot normal (ray e)=0 := by
    have hid (e : Leg D) : W e*dot normal (ray e) =
        normal.1*(W e*part false (ray e))+normal.2*(W e*part true (ray e)) := by
      dsimp [dot,part]; ring
    rw [Finset.sum_congr rfl (fun e _ => hid e),Finset.sum_add_distrib,
      ← Finset.mul_sum,← Finset.mul_sum,coord,coord]
    ring
  obtain ⟨⟨a,ha,ha'⟩,⟨b,hb,hb'⟩⟩ := sign_bracket W (fun e => dot normal (ray e)) hw normal_sum nz
  have decode (e : Leg D) (h : 0<W e) : site e=v ∧ 0<w e := by
    by_cases hv : site e=v
    · exact ⟨hv,by simpa [W,hv] using h⟩
    · simp [W,hv] at h
  exact ⟨⟨a,(decode a ha).1,(decode a ha).2,ha'⟩,⟨b,(decode b hb).1,(decode b hb).2,hb'⟩⟩

/-- At a physical switch, even if several limiting labels coincide there, the
loaded inward rods bracket its radial line on the two sides of the tangent. -/
theorem switch_bracket (H : Balanced s w) (q : Point)
    (hl : ∃ j : Fin D.B × Bool, s.q j.1=q ∧ 0<w (.inr j)) :
    (∃ j : Fin D.B × Bool, s.q j.1=q ∧ 0<w (.inr j) ∧
      cross q (vsub q (s.c (site (.inr j)))) ≤ 0) ∧
    (∃ j : Fin D.B × Bool, s.q j.1=q ∧ 0<w (.inr j) ∧
      0 ≤ cross q (vsub q (s.c (site (.inr j))))) := by
  let W (j : Fin D.B × Bool) := if s.q j.1=q then w (.inr j) else 0
  let h (j : Fin D.B × Bool) := cross q (vsub q (s.c (site (.inr j))))
  have hz : ∃ j,0<W j := by obtain ⟨j,hj,hp⟩ := hl; exact ⟨j,by simpa [W,hj] using hp⟩
  have hn (j : Fin D.B × Bool) : 0≤W j := by by_cases hj : s.q j.1=q <;> simp [W,hj,H.nonnegative]
  have he : ∑ j,W j*h j=0 := by
    convert H.switch q using 1
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : s.q j.1=q <;> simp [W,h,hj]
  obtain ⟨⟨a,ha,ha'⟩,⟨b,hb,hb'⟩⟩ := sign_bracket W h hn he hz
  have decode (j : Fin D.B × Bool) (hp : 0<W j) : s.q j.1=q ∧ 0<w (.inr j) := by
    by_cases hj : s.q j.1=q
    · exact ⟨hj,by simpa [W,hj] using hp⟩
    · simp [W,hj] at hp
  exact ⟨⟨a,(decode a ha).1,(decode a ha).2,ha'⟩,⟨b,(decode b hb).1,(decode b hb).2,hb'⟩⟩

theorem face_bracket (H : Balanced s w) (f : D.Face) (normal : Point)
    (hl : ∃ v : Vertex f, 0<faceWeight w f v) :
    (∃ v : Vertex f, 0<faceWeight w f v ∧ dot normal (vsub (s.w f) (s.c v.val))≤0) ∧
    (∃ v : Vertex f, 0<faceWeight w f v ∧ 0≤dot normal (vsub (s.w f) (s.c v.val))) := by
  let ray (v : Vertex f) := vsub (s.w f) (s.c v.val)
  apply sign_bracket (faceWeight w f) (fun v => dot normal (ray v)) (fun v => H.nonnegative _) _ hl
  have coord (b : Bool) : (∑ v : Vertex f, faceWeight w f v*part b (ray v))=0 := H.face f b
  have hterm (v : Vertex f) :
      faceWeight w f v*dot normal (ray v) =
        normal.1*(faceWeight w f v*part false (ray v)) +
        normal.2*(faceWeight w f v*part true (ray v)) := by dsimp [dot,part]; ring
  rw [Finset.sum_congr rfl (fun v _ => hterm v), Finset.sum_add_distrib,
    ← Finset.mul_sum,← Finset.mul_sum,coord,coord]
  ring

end
end DiskCovering.N30.Lower.B15.PositiveCells
