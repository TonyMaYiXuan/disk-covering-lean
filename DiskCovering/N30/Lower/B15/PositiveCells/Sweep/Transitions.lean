module

public import DiskCovering.N30.Lower.B15.PositiveCells.Sweep.Slabs

@[expose] public section

namespace DiskCovering.N30.Lower.B15.PositiveCells.Sweep
open DiskCovering.N30.Lower.B15.PositiveCells.Sweep.Drawing
open scoped Classical
noncomputable section

variable {ι : Type*} (D : Drawing ι)

/-- At a free geometric vertex positive balance rules out a separating
open half-plane. At a left-circle vertex, the tangent is instead a lower
bound for all the rod points at this height and for the two edge slopes. -/
structure Free (k : ℕ) : Prop where
  down : ∃ e,D.hi e=k
  up : ∃ e,D.lo e=k
  balanced : ∀ b : ℝ, (∀ e,D.hi e=k → b<D.slope e) → (∀ e,D.lo e=k → D.slope e<b) → False

structure Left (k : ℕ) : Prop where
  exterior : ∀ e,D.lo e<k → k<D.hi e → D.x k≤D.atHeight e (D.y k)
  tangent : ∀ e f,D.hi e=k → D.lo f=k → D.slope e≤D.slope f

theorem lower_slope {k : ℕ} {e f : ι} (ve : Visible D k e) (he : D.hi e=k+1) (hf : D.hi f=k+1) :
    D.slope e≤D.slope f := by
  have hspan : D.spans k f := ⟨by have h:=D.ordered f;omega,by omega⟩
  have h:=ve.lower f hspan
  have d:=D.difference e (D.y k) (D.y (k+1))
  have d':=D.difference f (D.y k) (D.y (k+1))
  rw [←he,D.at_hi,he] at d
  rw [←hf,D.at_hi,hf] at d'
  have pos:=sub_pos.mpr (D.heights (Nat.lt_succ_self k))
  apply (mul_le_mul_iff_right₀ pos).mp
  linarith only [h,d,d']

theorem upper_slope {k : ℕ} {e f : ι} (ve : Visible D k e) (he : D.lo e=k) (hf : D.lo f=k) :
    D.slope f≤D.slope e := by
  have hspan : D.spans k f := ⟨by omega,by have h:=D.ordered f;omega⟩
  have h:=ve.upper f hspan
  have d:=D.difference e (D.y k) (D.y (k+1))
  have d':=D.difference f (D.y k) (D.y (k+1))
  rw [← he,D.at_lo,he] at d
  rw [← hf,D.at_lo,hf] at d'
  have pos:=sub_pos.mpr (D.heights (Nat.lt_succ_self k))
  apply (mul_le_mul_iff_right₀ pos).mp
  linarith only [h,d,d']

/-- Two visible edges chosen in consecutive open height slabs either agree
or meet at the unique physical vertex at their common height. At an actual
change the horizontal displacement per unit height can only increase. -/
theorem visible_adjacent (H : Embedded D) (k : ℕ) (atVertex : Free D (k+1) ∨ Left D (k+1))
    {e f : ι} (a : Visible D k e) (b : Visible D (k+1) f) :
    e=f ∨ (D.hi e=k+1 ∧ D.lo f=k+1 ∧ D.slope e≤D.slope f) := by
  by_cases same : e=f
  · exact Or.inl same
  right
  obtain ⟨elo,ehi⟩:=a.active
  obtain ⟨flo,fhi⟩:=b.active
  have d1 (z : ι) (hz : D.hi z=k+1) : D.spans k z := ⟨by have h:=D.ordered z;omega,by omega⟩
  have d2 (z : ι) (hz : D.lo z=k+1) : D.spans (k+1) z := ⟨hz.le,by have h:=D.ordered z;omega⟩
  have node (g : ι) (hg : D.lo g<k+1) (hg' : k+1<D.hi g) : D.atHeight g (D.y (k+1))≠D.x (k+1) :=
    H.no_vertex g _ hg hg'
  have stop : D.hi e=k+1 := by
    by_contra hne
    have he : k+1<D.hi e := by omega
    have h1:=b.lower e ⟨by omega,he⟩
    by_cases starts : D.lo f=k+1
    · rw [←starts,D.at_lo,starts] at h1
      have h2 : D.x (k+1)≤D.atHeight e (D.y (k+1)) := by
        rcases atVertex with F|L
        · obtain ⟨g,hg⟩:=F.down
          have sub:=a.upper g (d1 g hg)
          rwa [←hg,D.at_hi,hg] at sub
        · exact L.exterior _ (by omega) he
      exact node e (by omega) he (le_antisymm h1 h2)
    · have h2:=a.upper f ⟨by omega,by omega⟩
      exact H.disjoint e f same (D.y (k+1)) (D.heights (by omega)) (D.heights he)
        (D.heights (by omega)) (D.heights fhi) (le_antisymm h1 h2)
  have start : D.lo f=k+1 := by
    by_contra hne
    have hf : D.lo f<k+1 := by omega
    have h1:=a.upper f ⟨by omega,by omega⟩
    rw [←stop,D.at_hi,stop] at h1
    have h2 : D.x (k+1)≤D.atHeight f (D.y (k+1)) := by
      rcases atVertex with F|L
      · obtain ⟨g,hg⟩:=F.up
        have sub:=b.lower g (d2 g hg)
        rwa [←hg,D.at_lo,hg] at sub
      · exact L.exterior f hf fhi
    exact node f hf fhi (le_antisymm h1 h2)
  refine ⟨stop,start,?_⟩
  rcases atVertex with F|L
  · by_contra! hg
    apply F.balanced ((D.slope e+D.slope f)/2)
    · intro z hz
      linarith only [lower_slope D a stop hz,hg]
    · intro z hz
      linarith only [upper_slope D b start hz,hg]
  · exact L.tangent e f stop start

end
end DiskCovering.N30.Lower.B15.PositiveCells.Sweep
