module

public import DiskCovering.N25.Lower.B16.Wheel.SourcePaths
public import DiskCovering.N25.Lower.B15.K9.Exterior.OriginalStars

@[expose] public section

/-! A rotated or reflected face list uses the original Voronoi centers and
one true disk witness per triple. The normalization is the same for all stars
and all boundary switches. -/

namespace DiskCovering.N25.B16.Wheel.Energy

open Classification Classification.B16CandidateSource B15.NineExterior
open DiskCovering.Energy.BoundaryResponse

variable {ρ : ℝ} (C : Prepared25 ρ) (hB : C.boundary.count=16)

private theorem lifted_base (t : Nat → ℝ) (period : t 16=t 0+1)
    (gaps : ∀ i : Fin 16,0≤t (i.val+1)-t i.val ∧ t (i.val+1)-t i.val≤(Products.cap:ℝ)) :
    Paths.Contains Paths.base (fun i => (Paths.scale:ℝ)*t i.val) := by
  have hi (i j : Fin 17) (le : i.val≤j.val) : t j.val-t i.val≤((j.val-i.val:Nat):ℝ)*Products.cap :=
    BoundaryPathSpan.sequence_difference_bound (n:=16) (fun n => t n.val) _ (fun n => (gaps n).2) i j le
  have lo (i j : Fin 17) (le : i.val≤j.val) : t i.val≤t j.val := by
    have ne := BoundaryPathSpan.sequence_difference_bound (n:=16) (fun n => -t n.val) 0
      (fun n => by change -t (n.val+1)- -t n.val≤0; linarith only [(gaps n).1]) i j le
    simpa only [mul_zero,neg_sub_neg,sub_nonpos] using ne
  intro a b
  have ha := a.isLt
  have hb := b.isLt
  have positive : (0:ℝ)≤Paths.scale := by norm_num [Paths.scale,WindowReplay.scale]
  have bound (z : Nat) : (((z:Int)*Paths.ticks 0:Int):ℝ)=(Paths.scale:ℝ)*(z:ℝ)*(Products.cap:ℝ) := by
    norm_num [Paths.scale,Paths.ticks,WindowReplay.scale,WindowReplay.ticks,Products.cap,B15.DoubleFan.PhaseGram.cap]
    ring
  let A : Fin 17 := a.castSucc
  let B : Fin 17 := b.castSucc
  have endpoint (i j : Fin 17) (l : i.val≤j.val) := mul_le_mul_of_nonneg_left (hi i j l) positive
  have ordered (i j : Fin 17) (l : i.val≤j.val) := mul_le_mul_of_nonneg_left (lo i j l) positive
  change (Paths.scale:ℝ)*t b.val-(Paths.scale:ℝ)*t a.val≤_
  rw [Paths.base,FiniteTable.materialize_get]
  by_cases ab : a.val≤b.val
  · by_cases ba : b.val≤a.val
    · have eqn : a=b := Fin.ext (by omega)
      subst b
      simp [Paths.seam,WindowReplay.width]
    · have h := endpoint A B ab
      have hh := ordered (0:Fin 17) A (by simp)
      have hn := ordered B (16:Fin 17) (by dsimp only [B,Fin.val_castSucc]; omega)
      change (Paths.scale:ℝ)*t 0≤(Paths.scale:ℝ)*t a.val at hh
      change (Paths.scale:ℝ)*t b.val≤(Paths.scale:ℝ)*t 16 at hn
      change (Paths.scale:ℝ)*(t b.val-t a.val)≤(Paths.scale:ℝ)*(((b.val-a.val:Nat):ℝ)*Products.cap) at h
      rw [period] at hn
      simp only [WindowReplay.width,Paths.seam,ite_eq_left ab,ite_eq_right ba,sub_zero]
      rcases le_total (((b.val-a.val:Nat):Int)*Paths.ticks 0) Paths.scale with u|u
      · rw [min_eq_left u,bound]; nlinarith only [h]
      · rw [min_eq_right u]; nlinarith only [hh,hn]
  · have ba : b.val≤a.val := by omega
    have h₁ := endpoint (0:Fin 17) B (by simp)
    have h₂ := endpoint A (16:Fin 17) (by dsimp only [A,Fin.val_castSucc]; omega)
    have h₃ := ordered B A ba
    change (Paths.scale:ℝ)*(t b.val-t 0)≤(Paths.scale:ℝ)*(((b.val-0:Nat):ℝ)*Products.cap) at h₁
    change (Paths.scale:ℝ)*(t 16-t a.val)≤(Paths.scale:ℝ)*(((16-a.val:Nat):ℝ)*Products.cap) at h₂
    change (Paths.scale:ℝ)*t b.val≤(Paths.scale:ℝ)*t a.val at h₃
    rw [period] at h₂
    have eqn : 16-(a.val-b.val)=b.val+(16-a.val) := by omega
    simp only [WindowReplay.width,Paths.seam,ite_eq_right ab,ite_eq_left ba]
    rcases le_total (((16-(a.val-b.val):Nat):Int)*Paths.ticks 0-Paths.scale) 0 with u|u
    · rw [min_eq_left u,Int.cast_sub,bound,eqn,Nat.cast_add]
      simp only [Nat.sub_zero] at h₁
      nlinarith only [h₁,h₂]
    · rw [min_eq_right u,Int.cast_zero]; linarith only [h₃]

noncomputable def chart (m : BoundaryPhase.CyclicMap 16) (v : Point) : Point :=
  m.frame C.boundary.normalizedTurn (C.boundary.normalizedPoint v)

private theorem chart_dist (m : BoundaryPhase.CyclicMap 16) (a b : Point) :
    sqDist (chart C m a) (chart C m b)=sqDist a b := by
  rw [chart,chart,m.frame_sqDist,C.boundary.normalizedPoint_sqDist]

private theorem chart_switch (m : BoundaryPhase.CyclicMap 16) (i : Fin 16) :
    chart C m (C.boundary.switch (index16 C hB ⟨m.index i.val,m.index_lt _⟩))=
      circlePoint (m.turn C.boundary.normalizedTurn i.val) := by
  rw [chart,C.boundary.normalizedPoint_switch]
  exact m.frame_point C.boundary.normalizedTurn i.val

def FaceOccurs (H : Header) (m : BoundaryPhase.CyclicMap 16) (p : Fin 9 ≃ Fin 9) : Prop :=
  ∀ f : Fin H.faces.size, Common C ((members H.faces[f]).image (actualSites C hB m p))

theorem of_faces (H : Header) (m : BoundaryPhase.CyclicMap 16) (p : Fin 9 ≃ Fin 9)
    (faces : FaceOccurs C hB H m p) : Nonempty (Placement H ρ) := by
  classical
  let t := C.boundary.normalizedTurn
  let x := m.turn t
  have hp : t 16=t 0+1 := by
    change C.boundary.normalizedTurn 16=C.boundary.normalizedTurn 0+1
    rw [C.boundary.normalizedTurn_outside (le_of_eq hB),C.boundary.normalizedTurn_zero,zero_add]
  have step (j : Fin 16) :
      t (j.val+1)-t j.val=C.boundary.normalizedGap (index16 C hB j) := by
    change _ = (if j.val+1<C.boundary.count then t (j.val+1) else 1)-t j.val
    by_cases hj : j.val+1<C.boundary.count
    · rw [ite_eq_left hj]
    · rw [ite_eq_right hj]; rw [show t (j.val+1)=1 from C.boundary.normalizedTurn_outside (Nat.le_of_not_gt hj)]
  have bound (i : Fin 16) : 0≤x (i.val+1)-x i.val ∧ x (i.val+1)-x i.val≤(Products.cap:ℝ) := by
    rw [show x (i.val+1)-x i.val=t (m.gapIndex i+1)-t (m.gapIndex i) from m.turn_step t hp i]
    let j : Fin 16 := ⟨m.gapIndex i,m.gapIndex_lt i⟩
    rw [show t (m.gapIndex i+1)-t (m.gapIndex i)=C.boundary.normalizedGap (index16 C hB j) from step j]
    refine ⟨(C.boundary.normalizedGap_pos _).le,?_⟩
    rw [C.boundary.normalizedGap_eq]
    exact (C.gap_lt_cap _).le
  let label := actualSites C hB m p
  refine ⟨⟨fun i => x i.val,fun v => chart C m (C.center (label v)),
    fun f => chart C m (Classical.choose (faces f)),?_,lifted_base x (m.turn_period t) bound,?_,?_⟩⟩
  · intro i
    by_cases last : i=15
    · subst i
      have close := m.turn_period t
      have b := bound 15
      change 0≤x 0-x 15+1 ∧ x 0-x 15+1≤(Products.cap:ℝ)
      change x 16=x 0+1 at close
      change 0≤x 16-x 15 ∧ x 16-x 15≤(Products.cap:ℝ) at b
      constructor <;> linarith only [close,b.1,b.2]
    · have less : i.val+1<16 := by
        by_contra! hn
        exact last (Fin.ext (by have := i.isLt; omega))
      have next : (i+1:Fin 16).val=i.val+1 := by
        change (i.val+1)%16=i.val+1
        exact Nat.mod_eq_of_lt less
      simpa only [Products.trueGap,next,ite_eq_right last,add_zero] using bound i
  · intro i
    let a := index16 C hB ⟨m.index i.val,m.index_lt _⟩
    have rods := C.boundary.switch_rods C.cover a
    have each (v : Fin 25) (allowed : RawIncidence (.anchor i) (.center v)) :
        sqDist (circlePoint (x i.val)) (chart C m (C.center (label v)))≤ρ^2 := by
      rw [←chart_switch C hB m i,chart_dist]
      rcases actualSwitchOwner C hB m p i v allowed with l|r
      · change sqDist _ (C.center (actualSites C hB m p v))≤ρ^2
        rw [l]; exact rods.1
      · change sqDist _ (C.center (actualSites C hB m p v))≤ρ^2
        rw [r]; exact rods.2
    exact ⟨each _ (Or.inl (Nat.mod_eq_of_lt i.isLt)),each _ (Or.inr rfl)⟩
  · intro j v hv
    rw [chart_dist]
    exact cell_distance_le C.cover (Classical.choose_spec (faces j) _
      (Finset.mem_image.mpr ⟨v,hv,rfl⟩))

end DiskCovering.N25.B16.Wheel.Energy
