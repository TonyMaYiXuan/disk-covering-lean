module

public import DiskCovering.N30.Lower.B15.PositiveCells.Sweep.RealSlabs

@[expose] public section

namespace DiskCovering.N30.Lower.B15.PositiveCells.Sweep
open DiskCovering.Geometry.Basic (cross dot sqNorm vsub)
open DiskCovering.N30.Lower.Classification Classification.FaceStressModel Classification.MinimumWeights
open Classification.MinimumStress Classification.LocalBalance
open DiskCovering.N30.Lower.B15.PositiveCells.Sweep.Drawing
open scoped Classical
noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ)
    {w : Leg (original M).val → ℝ} (H : Balanced (scaled M) w)

private theorem along_view (n η x y : Point) :
    dot η (vsub (view n y) (view n x)) =
      dot (η.1*n.1-η.2*n.2,η.1*n.2+η.2*n.1) (vsub y x) := by dsimp [dot,view,cross,vsub];ring

include H in
theorem free_physical {n : Point} {cap : ℝ} (h : GeneralAxis (realEdges (scaled M) w) n cap)
    (k : ℕ) (hk : k<count (realEdges (scaled M) w) n)
    (free : ∀ i,(scaled M).q i=world (realEdges (scaled M) w) n k → radialWeight (scaled M) w i≤0) :
    Free (ranked h) k := by
  let E:=realEdges (scaled M) w
  let D:=ranked h
  let x:=world E n k
  have pk : D.point k=view n x := by change chart E n cap k=_; dsimp only [E]; rw [chart,ite_eq_left hk]
  apply free_of_bracket
  intro η
  obtain ⟨e,neigh⟩:=physical_rays M H x (world_mem _ _ _ hk) free
    (η.1*n.1-η.2*n.2,η.1*n.2+η.2*n.1)
  have loe := ranked_lo h e
  have hie := ranked_hi h e
  have choose (a b : Point) (he : down E n e=a ∧ up E n e=b)
      (nei : (a=x ∧ 0≤dot η (vsub (view n b) (view n x))) ∨
        (b=x ∧ 0≤dot η (vsub (view n a) (view n x)))) :
      (D.lo e=k ∧ 0≤dot η (vsub (D.point (D.hi e)) (D.point k))) ∨
      (D.hi e=k ∧ 0≤dot η (vsub (D.point (D.lo e)) (D.point k))) := by
    rw [he.1] at loe
    rw [he.2] at hie
    rcases nei with ⟨atx,ge⟩|⟨atx,ge⟩
    · rw [atx,←pk] at loe
      exact Or.inl ⟨D.heights.injective (congrArg Prod.snd loe),by rwa [hie,pk]⟩
    · rw [atx,←pk] at hie
      exact Or.inr ⟨D.heights.injective (congrArg Prod.snd hie),by rwa [loe,pk]⟩
  refine ⟨e,?_⟩
  rcases physical_order E n e with ord|ord
  · apply choose _ _ ord
    simpa only [along_view] using neigh
  · apply choose _ _ ord
    simpa only [along_view] using neigh.symm

include H in
theorem vertex_split {n : Point} {cap : ℝ} (h : GeneralAxis (realEdges (scaled M) w) n cap)
    (i j : Fin (original M).val.B) (hs : FrameData (scaled M) w i j n)
    (hi : 0<radialWeight (scaled M) w i) (hj : 0<radialWeight (scaled M) w j)
    (k : ℕ) (lo : rank (realEdges (scaled M) w) n ((scaled M).q i)<k)
    (up : k<rank (realEdges (scaled M) w) n ((scaled M).q j)) : Free (ranked h) k ∨ Left (ranked h) k := by
  classical
  let s:=scaled M
  let E:=realEdges s w
  let D:=ranked h
  let x:=world E n k
  have hk : k<count E n:=up.trans (rank_lt E n (pin_mem M H j hj))
  have pk : D.point k=view n x := by change chart E n cap k=_; dsimp only [E]; rw [chart,ite_eq_left hk]
  have ha := D.heights lo
  have hb := D.heights up
  change (D.point _).2 < (D.point k).2 at ha
  change (D.point k).2 < (D.point _).2 at hb
  rw [ranked_at h (pin_mem M H i hi),pk] at ha
  rw [ranked_at h (pin_mem M H j hj),pk] at hb
  by_cases pin : ∃ v : Fin (original M).val.B,s.q v=x ∧ 0<radialWeight s w v
  · obtain ⟨v,eqn,load⟩:=pin
    have vi : v≠i := by rintro rfl;rw [eqn] at ha;exact lt_irrefl _ ha
    have vj : v≠j := by rintro rfl;rw [eqn] at hb;exact lt_irrefl _ hb
    have left:=hs.side v load vi vj
    rw [eqn] at left
    have neg : (view n x).1<0 := left.resolve_right (by rintro (lt|lt) <;> linarith)
    right
    refine left_of_circle D k (sqNorm n*s.Q^2) ?_ ?_ (chart_bounds M h)
    · rw [pk,←eqn,view_norm,(admissible M).2.1 v]
    · change (D.point k).1<0
      rwa [pk]
  · left
    apply free_physical M H h k hk
    intro v eqn
    by_contra! positive
    exact pin ⟨v,eqn,positive⟩

end
end DiskCovering.N30.Lower.B15.PositiveCells.Sweep
