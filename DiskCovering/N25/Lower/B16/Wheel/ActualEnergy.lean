module

public import DiskCovering.N25.Lower.B16.Wheel.SourcePaths
public import DiskCovering.N25.Lower.B15.K9.Exterior.OriginalStars

@[expose] public section

/-! A rotated or reflected face list uses the original Voronoi centers and
one true disk witness per triple. The normalization is the same for all stars
and all boundary switches. -/

namespace DiskCovering.N25.Lower.B16.Wheel.Energy
open DiskCovering.Geometry.UnitDiskVoronoi (cell_distance_le)

open DiskCovering.N25.Lower.Classification Classification.B16CandidateSource B15.K9.Exterior.NineExterior
open DiskCovering.Energy.Graph.BoundaryResponse

variable {ρ : ℝ} (C : Prepared25 ρ) (hB : C.boundary.count=16)

private theorem lifted_base (t : Nat → ℝ) (period : t 16=t 0+1)
    (gaps : ∀ i : Fin 16,0≤t (i.val+1)-t i.val ∧ t (i.val+1)-t i.val≤(DiskCovering.N25.Lower.B16.Wheel.Products.cap:ℝ)) :
    DiskCovering.N25.Lower.B16.Wheel.Paths.Contains DiskCovering.N25.Lower.B16.Wheel.Paths.base (fun i => (DiskCovering.N25.Lower.B16.Wheel.Paths.scale:ℝ)*t i.val) := by
  have hi (i j : Fin 17) (le : i.val≤j.val) : t j.val-t i.val≤((j.val-i.val:Nat):ℝ)*DiskCovering.N25.Lower.B16.Wheel.Products.cap :=
    DiskCovering.Geometry.Radial.BoundaryPathSpan.sequence_difference_bound (n:=16) (fun n => t n.val) _ (fun n => (gaps n).2) i j le
  have lo (i j : Fin 17) (le : i.val≤j.val) : t i.val≤t j.val := by
    have ne := DiskCovering.Geometry.Radial.BoundaryPathSpan.sequence_difference_bound (n:=16) (fun n => -t n.val) 0
      (fun n => by change -t (n.val+1)- -t n.val≤0; linarith only [(gaps n).1]) i j le
    simpa only [mul_zero,neg_sub_neg,sub_nonpos] using ne
  intro a b
  have ha := a.isLt
  have hb := b.isLt
  have positive : (0:ℝ)≤DiskCovering.N25.Lower.B16.Wheel.Paths.scale := by norm_num [DiskCovering.N25.Lower.B16.Wheel.Paths.scale,B15.K9.Exterior.NineExterior.WindowReplay.scale]
  have bound (z : Nat) : (((z:Int)*DiskCovering.N25.Lower.B16.Wheel.Paths.ticks 0:Int):ℝ)=(DiskCovering.N25.Lower.B16.Wheel.Paths.scale:ℝ)*(z:ℝ)*(DiskCovering.N25.Lower.B16.Wheel.Products.cap:ℝ) := by
    norm_num [DiskCovering.N25.Lower.B16.Wheel.Paths.scale,DiskCovering.N25.Lower.B16.Wheel.Paths.ticks,B15.K9.Exterior.NineExterior.WindowReplay.scale,B15.K9.Exterior.NineExterior.WindowReplay.ticks,DiskCovering.N25.Lower.B16.Wheel.Products.cap,B15.DoubleFan.PhaseGram.cap]
    ring
  let A : Fin 17 := a.castSucc
  let B : Fin 17 := b.castSucc
  have endpoint (i j : Fin 17) (l : i.val≤j.val) := mul_le_mul_of_nonneg_left (hi i j l) positive
  have ordered (i j : Fin 17) (l : i.val≤j.val) := mul_le_mul_of_nonneg_left (lo i j l) positive
  change (DiskCovering.N25.Lower.B16.Wheel.Paths.scale:ℝ)*t b.val-(DiskCovering.N25.Lower.B16.Wheel.Paths.scale:ℝ)*t a.val≤_
  rw [DiskCovering.N25.Lower.B16.Wheel.Paths.base,Exact.Certificate.FiniteTable.materialize_get]
  by_cases ab : a.val≤b.val
  · by_cases ba : b.val≤a.val
    · have eqn : a=b := Fin.ext (by omega)
      subst b
      simp [DiskCovering.N25.Lower.B16.Wheel.Paths.seam,B15.K9.Exterior.NineExterior.WindowReplay.width]
    · have h := endpoint A B ab
      have hh := ordered (0:Fin 17) A (by simp)
      have hn := ordered B (16:Fin 17) (by dsimp only [B,Fin.val_castSucc]; omega)
      change (DiskCovering.N25.Lower.B16.Wheel.Paths.scale:ℝ)*t 0≤(DiskCovering.N25.Lower.B16.Wheel.Paths.scale:ℝ)*t a.val at hh
      change (DiskCovering.N25.Lower.B16.Wheel.Paths.scale:ℝ)*t b.val≤(DiskCovering.N25.Lower.B16.Wheel.Paths.scale:ℝ)*t 16 at hn
      change (DiskCovering.N25.Lower.B16.Wheel.Paths.scale:ℝ)*(t b.val-t a.val)≤(DiskCovering.N25.Lower.B16.Wheel.Paths.scale:ℝ)*(((b.val-a.val:Nat):ℝ)*DiskCovering.N25.Lower.B16.Wheel.Products.cap) at h
      rw [period] at hn
      simp only [B15.K9.Exterior.NineExterior.WindowReplay.width,DiskCovering.N25.Lower.B16.Wheel.Paths.seam,ite_eq_left ab,ite_eq_right ba,sub_zero]
      rcases le_total (((b.val-a.val:Nat):Int)*DiskCovering.N25.Lower.B16.Wheel.Paths.ticks 0) DiskCovering.N25.Lower.B16.Wheel.Paths.scale with u|u
      · rw [min_eq_left u,bound]; nlinarith only [h]
      · rw [min_eq_right u]; nlinarith only [hh,hn]
  · have ba : b.val≤a.val := by omega
    have h₁ := endpoint (0:Fin 17) B (by simp)
    have h₂ := endpoint A (16:Fin 17) (by dsimp only [A,Fin.val_castSucc]; omega)
    have h₃ := ordered B A ba
    change (DiskCovering.N25.Lower.B16.Wheel.Paths.scale:ℝ)*(t b.val-t 0)≤(DiskCovering.N25.Lower.B16.Wheel.Paths.scale:ℝ)*(((b.val-0:Nat):ℝ)*DiskCovering.N25.Lower.B16.Wheel.Products.cap) at h₁
    change (DiskCovering.N25.Lower.B16.Wheel.Paths.scale:ℝ)*(t 16-t a.val)≤(DiskCovering.N25.Lower.B16.Wheel.Paths.scale:ℝ)*(((16-a.val:Nat):ℝ)*DiskCovering.N25.Lower.B16.Wheel.Products.cap) at h₂
    change (DiskCovering.N25.Lower.B16.Wheel.Paths.scale:ℝ)*t b.val≤(DiskCovering.N25.Lower.B16.Wheel.Paths.scale:ℝ)*t a.val at h₃
    rw [period] at h₂
    have eqn : 16-(a.val-b.val)=b.val+(16-a.val) := by omega
    simp only [B15.K9.Exterior.NineExterior.WindowReplay.width,DiskCovering.N25.Lower.B16.Wheel.Paths.seam,ite_eq_right ab,ite_eq_left ba]
    rcases le_total (((16-(a.val-b.val):Nat):Int)*DiskCovering.N25.Lower.B16.Wheel.Paths.ticks 0-DiskCovering.N25.Lower.B16.Wheel.Paths.scale) 0 with u|u
    · rw [min_eq_left u,Int.cast_sub,bound,eqn,Nat.cast_add]
      simp only [Nat.sub_zero] at h₁
      nlinarith only [h₁,h₂]
    · rw [min_eq_right u,Int.cast_zero]; linarith only [h₃]

noncomputable def chart (m : DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap 16) (v : Point) : Point :=
  m.frame (DiskCovering.Geometry.Basic.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.normalizedTurn C.boundary) ((DiskCovering.Geometry.Basic.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.normalizedPoint C.boundary) v)

private theorem chart_dist (m : DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap 16) (a b : Point) :
    sqDist (chart C m a) (chart C m b)=sqDist a b := by
  rw [chart,chart,m.frame_sqDist,(DiskCovering.Geometry.Basic.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.normalizedPoint_sqDist C.boundary)]

private theorem chart_switch (m : DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap 16) (i : Fin 16) :
    chart C m (C.boundary.switch (index16 C hB ⟨m.index i.val,m.index_lt _⟩))=
      circlePoint (m.turn (DiskCovering.Geometry.Basic.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.normalizedTurn C.boundary) i.val) := by
  rw [chart,(DiskCovering.Geometry.Basic.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.normalizedPoint_switch C.boundary)]
  exact m.frame_point (DiskCovering.Geometry.Basic.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.normalizedTurn C.boundary) i.val

def FaceOccurs (H : Header) (m : DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap 16) (p : Fin 9 ≃ Fin 9) : Prop :=
  ∀ f : Fin H.faces.size, Common C ((members H.faces[f]).image (actualSites C hB m p))

theorem of_faces (H : Header) (m : DiskCovering.Geometry.Rod.BoundaryPhase.CyclicMap 16) (p : Fin 9 ≃ Fin 9)
    (faces : FaceOccurs C hB H m p) : Nonempty (Placement H ρ) := by
  classical
  let t := (DiskCovering.Geometry.Basic.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.normalizedTurn C.boundary)
  let x := m.turn t
  have hp : t 16=t 0+1 := by
    change (DiskCovering.Geometry.Basic.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.normalizedTurn C.boundary) 16=(DiskCovering.Geometry.Basic.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.normalizedTurn C.boundary) 0+1
    rw [(DiskCovering.Geometry.Basic.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.normalizedTurn_outside C.boundary) (le_of_eq hB),(DiskCovering.Geometry.Basic.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.normalizedTurn_zero C.boundary),zero_add]
  have step (j : Fin 16) :
      t (j.val+1)-t j.val=(DiskCovering.Geometry.Basic.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.normalizedGap C.boundary) (index16 C hB j) := by
    change _ = (if j.val+1<C.boundary.count then t (j.val+1) else 1)-t j.val
    by_cases hj : j.val+1<C.boundary.count
    · rw [ite_eq_left hj]
    · rw [ite_eq_right hj]; rw [show t (j.val+1)=1 from (DiskCovering.Geometry.Basic.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.normalizedTurn_outside C.boundary) (Nat.le_of_not_gt hj)]
  have bound (i : Fin 16) : 0≤x (i.val+1)-x i.val ∧ x (i.val+1)-x i.val≤(DiskCovering.N25.Lower.B16.Wheel.Products.cap:ℝ) := by
    rw [show x (i.val+1)-x i.val=t (m.gapIndex i+1)-t (m.gapIndex i) from m.turn_step t hp i]
    let j : Fin 16 := ⟨m.gapIndex i,m.gapIndex_lt i⟩
    rw [show t (m.gapIndex i+1)-t (m.gapIndex i)=(DiskCovering.Geometry.Basic.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.normalizedGap C.boundary) (index16 C hB j) from step j]
    refine ⟨((DiskCovering.Geometry.Basic.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.normalizedGap_pos C.boundary) _).le,?_⟩
    rw [(DiskCovering.Geometry.Basic.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.normalizedGap_eq C.boundary)]
    exact (C.gap_lt_cap _).le
  let label := actualSites C hB m p
  refine ⟨⟨fun i => x i.val,fun v => chart C m (C.center (label v)),
    fun f => chart C m (Classical.choose (faces f)),?_,lifted_base x (m.turn_period t) bound,?_,?_⟩⟩
  · intro i
    by_cases last : i=15
    · subst i
      have close := m.turn_period t
      have b := bound 15
      change 0≤x 0-x 15+1 ∧ x 0-x 15+1≤(DiskCovering.N25.Lower.B16.Wheel.Products.cap:ℝ)
      change x 16=x 0+1 at close
      change 0≤x 16-x 15 ∧ x 16-x 15≤(DiskCovering.N25.Lower.B16.Wheel.Products.cap:ℝ) at b
      constructor <;> linarith only [close,b.1,b.2]
    · have less : i.val+1<16 := by
        by_contra! hn
        exact last (Fin.ext (by have := i.isLt; omega))
      have next : (i+1:Fin 16).val=i.val+1 := by
        change (i.val+1)%16=i.val+1
        exact Nat.mod_eq_of_lt less
      simpa only [DiskCovering.N25.Lower.B16.Wheel.Products.trueGap,next,ite_eq_right last,add_zero] using bound i
  · intro i
    let a := index16 C hB ⟨m.index i.val,m.index_lt _⟩
    have rods := (DiskCovering.Geometry.Rod.UnitDiskVoronoi.RadialBoundaryCycle.BoundaryCycle.switch_rods C.boundary) C.cover a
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

end DiskCovering.N25.Lower.B16.Wheel.Energy
