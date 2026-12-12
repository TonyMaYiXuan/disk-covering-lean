module

public import DiskCovering.N30.Lower.B15.PositiveCells.VirtualWork

@[expose] public section

namespace DiskCovering.N30.Lower.B15.PositiveCells
open DiskCovering.Geometry.Basic (cross dot sqDist_pos sqNorm sqNorm_nonneg vadd vsub)
open DiskCovering.N30.Lower.Classification Classification.FaceStressModel Classification.MinimumWeights
open Classification.MinimumStress Classification.LocalBalance
open scoped Classical
noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ) (hB : M.diagram.B=15)

include hB in
private theorem two_le : 2≤(original M).val.B := by
  have hh : (original M).val=M.diagram := M.trace_initial
  rw [hh,hB]
  decide

/-- The two limiting switches of the same actual owner cannot turn back or
become antipodes. They remain at most two rod lengths apart, with Q>1. -/
theorem positive_turn_of_ne (i : Fin (original M).val.B)
    (different : (scaled M).q i≠(scaled M).q ((original M).val.boundary.next i)) :
    0<cross ((scaled M).q i) ((scaled M).q ((original M).val.boundary.next i)) := by
  let D:=(original M).val
  let s:=scaled M
  let j:=D.boundary.next i
  let p:=s.q i
  let q:=s.q j
  let c:=s.c (D.boundary.owner j)
  have hp : sqNorm p=s.Q^2 := (admissible M).2.1 i
  have hq : sqNorm q=s.Q^2 := (admissible M).2.1 j
  have hne : p≠q := different
  have hd:=sqDist_pos hne
  have hpc : sqDist p c≤1 := sub_nonpos.mp (rods M (.inr (i,true)))
  have hqc : sqDist q c≤1 := sub_nonpos.mp (rods M (.inr (j,false)))
  have hc : sqDist p q≤4 := by
    dsimp [sqDist] at hpc hqc ⊢
    nlinarith only [hpc,hqc,sq_nonneg (p.1+q.1-2*c.1),sq_nonneg (p.2+q.2-2*c.2)]
  have id : sqDist p q*sqNorm (vadd p q) = (sqNorm p-sqNorm q)^2+4*cross p q^2 := by
    dsimp [sqDist,vadd,sqNorm,cross]; ring
  apply lt_of_le_of_ne ((admissible M).2.2.1 i)
  intro hz
  change 0=cross p q at hz
  rw [←hz,hp,hq] at id
  have hprod : sqDist p q*sqNorm (vadd p q)=0 := by linarith only [id]
  have hsum := (mul_eq_zero.mp hprod).resolve_left hd.ne'
  have hlen : sqDist p q + sqNorm (vadd p q) = 2*(sqNorm p+sqNorm q) := by
    dsimp [sqDist,sqNorm,vadd]; ring
  rw [hsum,hp,hq] at hlen
  have hQ : 1<s.Q := (admissible M).1
  nlinarith only [hlen,hc,mul_pos (sub_pos.mpr hQ) (by linarith : 0<s.Q+1)]

include hB in
theorem positive_turn (i : Fin (original M).val.B) :
    0<cross ((scaled M).q i) ((scaled M).q ((original M).val.boundary.next i)) :=
  positive_turn_of_ne M i ((positive_switch_injective M hB).ne
    ((original M).val.boundary.next_ne_self (two_le M hB) i).symm)

private theorem end_side {p z c : Point} {Q : ℝ} (hQ : 1<Q) (hp : sqNorm p=Q^2)
    (hq : sqNorm z=Q^2) (hz : p≠z) (hu : sqDist p c=1) (hd : sqDist z c≤1) :
    0 < cross p c * cross p z := by
  have dd:=sqDist_pos hz.symm
  have id : sqNorm p*(sqDist z c-sqDist p c) =
      dot p c*sqDist z p+(sqNorm z-sqNorm p)*(sqNorm p-dot p c)-2*cross p c*cross p z := by
    dsimp [sqNorm,sqDist,dot,cross]; ring
  have dotpos : 0<dot p c := by
    have he : 2*dot p c = sqNorm p+sqNorm c-sqDist p c := by dsimp [dot,sqNorm,sqDist]; ring
    rw [hp,hu] at he
    nlinarith only [he,sqNorm_nonneg c,mul_pos (sub_pos.mpr hQ) (by linarith : 0<Q+1)]
  rw [hp,hq,hu] at id
  have non := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg Q) (sub_nonpos.mpr hd)
  linarith only [id,non,mul_pos dotpos dd]

/-- For a positive switch both of its actual Voronoi legs are unit rods.
The preceding owner's centre lies strictly on the previous side of the
radial line, and the succeeding owner's centre strictly on the next side. -/
theorem end_sides_of_unique {w : Leg (original M).val → ℝ} (H : Balanced (scaled M) w)
    (i : Fin (original M).val.B) (hload : 0<radialWeight (scaled M) w i)
    (two : 2≤(original M).val.B) (unique : ∀ j,(scaled M).q j=(scaled M).q i → j=i) :
    let s:=scaled M
    let a:=s.c (site (.inr (i,false)))
    let b:=s.c (site (.inr (i,true)))
    sqDist (s.q i) a=1 ∧ sqDist (s.q i) b=1 ∧
      cross (s.q i) a<0 ∧ 0<cross (s.q i) b ∧
      0<w (.inr (i,false)) ∧ 0<w (.inr (i,true)) := by
  let D:=(original M).val
  let s:=scaled M
  let p:=s.q i
  let a:=s.c (site (.inr (i,false)))
  let b:=s.c (site (.inr (i,true)))
  have he : sqDist p a=sqDist p b :=
    le_antisymm (tip_nearest M (.inr (i,false)) (site (.inr (i,true))))
      (tip_nearest M (.inr (i,true)) (site (.inr (i,false))))
  have hw := (radial_reaction_of_unique M H i unique).2.2.mp hload
  have ha : sqDist p a=1 := by
    rcases hw with hl|hr
    · exact unit_of_positive H _ hl
    · exact he.trans (unit_of_positive H _ hr)
  have hb : sqDist p b=1 := he.symm.trans ha
  let prev:=(finRotate D.B).symm i
  let next:=D.boundary.next i
  have prev_eq : D.boundary.next prev=i := by rw [DiskCovering.N30.Lower.Geometry.RadialBoundaryGeometry.next_eq_finRotate D.boundary]; exact Equiv.apply_symm_apply _ _
  have p_ne : prev≠i := by
    intro h
    exact (D.boundary.next_ne_self two prev) (prev_eq.trans h.symm)
  have n_ne : i≠next := (D.boundary.next_ne_self two i).symm
  have prev_separate : s.q prev≠p := fun eq=>p_ne (unique prev eq)
  have next_separate : p≠s.q next := fun eq=>n_ne (unique next eq.symm).symm
  have hlo : 0<cross (s.q prev) p := by
    have hp := positive_turn_of_ne M prev (by simpa only [s, p, D, prev_eq] using prev_separate)
    simpa only [s, p, D, prev_eq] using hp
  have hhi : 0<cross p (s.q next) := positive_turn_of_ne M i next_separate
  have cap_p : sqDist (s.q prev) a≤1 := by
    have h : sqDist (s.q prev) (s.c (D.boundary.owner (D.boundary.next prev)))≤1 :=
      sub_nonpos.mp (rods M (.inr (prev,true)))
    rwa [prev_eq] at h
  have cap_n : sqDist (s.q next) b≤1 := sub_nonpos.mp (rods M (.inr (next,false)))
  have l := end_side (admissible M).1 ((admissible M).2.1 i) ((admissible M).2.1 prev)
    prev_separate.symm ha cap_p
  have r := end_side (admissible M).1 ((admissible M).2.1 i) ((admissible M).2.1 next)
    next_separate hb cap_n
  have hr : 0<cross p b := (mul_pos_iff_of_pos_right hhi).mp r
  have hlo' : cross p (s.q prev)<0 := by
    dsimp [cross] at hlo ⊢
    linarith
  have hl : cross p a<0 := by
    rcases mul_pos_iff.mp l with h|h
    · linarith only [h.2,hlo']
    · exact h.1
  have tan := two_switch_forces_of_unique M H i unique
  have cr (x : Point) : cross p (vsub p x) = -cross p x := by dsimp [cross,vsub]; ring
  change w (.inr (i,false))*cross p (vsub p a) + w (.inr (i,true))*cross p (vsub p b)=0 at tan
  rw [cr,cr] at tan
  refine ⟨ha,hb,hl,hr,?_,?_⟩
  · rcases hw with hp|hp
    · exact hp
    · apply lt_of_le_of_ne (H.nonnegative _)
      intro hz
      rw [←hz,zero_mul,zero_add] at tan
      exact (mul_ne_zero hp.ne' (neg_ne_zero.mpr hr.ne')) tan
  · rcases hw with hp|hp
    · apply lt_of_le_of_ne (H.nonnegative _)
      intro hz
      rw [←hz,zero_mul,add_zero] at tan
      exact (mul_ne_zero hp.ne' (neg_ne_zero.mpr hl.ne)) tan
    · exact hp

include hB in
theorem positive_end_sides {w : Leg (original M).val → ℝ} (H : Balanced (scaled M) w)
    (i : Fin (original M).val.B) (hload : 0<radialWeight (scaled M) w i) :
    let s:=scaled M
    let a:=s.c (site (.inr (i,false)))
    let b:=s.c (site (.inr (i,true)))
    sqDist (s.q i) a=1 ∧ sqDist (s.q i) b=1 ∧
      cross (s.q i) a<0 ∧ 0<cross (s.q i) b ∧
      0<w (.inr (i,false)) ∧ 0<w (.inr (i,true)) :=
  end_sides_of_unique M H i hload (two_le M hB) (fun _ h => positive_switch_injective M hB h)

end
end DiskCovering.N30.Lower.B15.PositiveCells
