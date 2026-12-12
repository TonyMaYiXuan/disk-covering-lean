module

public import DiskCovering.N29.Lower.B18.MixedGroups

@[expose] public section

namespace DiskCovering.N29.Lower.B18.Classification.Eighteen.Mixed
open DiskCovering.N29.Lower.Classification (CappedMinimum CountWindow PhysicalDiagram Rim cover_radius_pos positiveOwners)
open DiskCovering.N29.Lower.Classification.Eighteen (shell_lower)
open Geometry.Basic (length vsmul)
open Geometry.Radial (sqDist_swap)
open DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord K9.Classification.Eighteen.Chord DiskCovering.N29.Lower.B18.Classification.Eighteen.Ports DiskCovering.N29.Lower.B18.Classification.Eighteen.PortRow
open scoped BigOperators Classical
noncomputable section

def radiusLeg (b : Bool) (v : ℝ) := if b then (DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q:ℝ)-v else 1+(DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q:ℝ)-v

/-- All grouped centers and price slots use these same outside face witnesses.
The double groups use the original owner at two original incidences and
have a single terminal. -/
def GroupCircle {n : ℕ} (d : Fin n→Point) (r : ℝ) (v o : Fin 9→Fin n) : Prop :=
  let B := duplicates o
  let site := fun i => d (o (start B i))
  ∃ w : Fin 9→Point,
    let c := grouped B (d ∘ o) w
    (∀ i,inUnitDisk (w i) ∧ sqDist (d (v i)) (w i)≤r^2 ∧ sqDist (d (v (finRotate 9 i))) (w i)≤r^2 ∧
      sqDist (d (o i)) (w i)≤r^2) ∧
    (∀ i,0<length (c i)) ∧
    (∑ i,gap c i)=2*Real.pi ∧
    (∀ i,|gap c i|≤half (mode B i) (radial (site i))+
      half (mode B (finRotate (Size B) i)) (radial (site (finRotate (Size B) i)))) ∧
    (∀ i,|gap c i|≤(maxHalf (mode B i):ℝ)+maxHalf (mode B (finRotate (Size B) i))) ∧
    (∀ i,sqDist (vsmul (DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q:ℝ) (c i)) (anchor (c i))≤(radiusLeg (mode B i) (radial (site i)))^2) ∧
    (Real.pi-((18-Size B:ℕ):ℝ)*(DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.arcCap:ℝ)≤∑ i,DiskCovering.N29.Lower.Classification.TenInnerRadial.beta DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q (radial (site i))) ∧
    ∀ i,mode B i=true → c i=site i ∧
      sqDist (w (start B i)) (c i)≤r^2 ∧ sqDist (w (finish B i)) (c i)≤r^2

theorem original {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
    (D : PhysicalDiagram d mark r) (L : CappedMinimum 29 n r d) (W : CountWindow d r)
    (hu : r≤(Root.cap:ℝ)) (hb : (positiveOwners d).card=18)
    {Q : Finset (Fin n)} {v o : Fin 9→Fin n} {a : Lifts 9}
    (P : NineLabels (DiskCovering.N29.Lower.Classification.Eighteen.shell Q (positiveOwners d) D.labels.1) (positiveOwners d) D.labels.1 v o)
    (G : NineGeometry d v a) : GroupCircle d r v o := by
  let B := duplicates o
  have groups := actual_groups D L W hu P G
  obtain ⟨w,wind,port⟩ := original_ports D L W hu P G
  let y := d ∘ o
  let s := d ∘ v
  let z := endpoints B y w
  have hr := cover_radius_pos L.covering
  have qr : (DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q:ℝ)*r≤1 := ((lt_div_iff₀ hr).mp (scaled_target hr hu)).le
  have small : r<2/9 := hu.trans_lt (by norm_num [Root.cap])
  have near (i) : r<length (s i) := by
    have h := shell_lower D L.covering W (P.2.1 ▸ Finset.mem_image_of_mem v (Finset.mem_univ i))
    dsimp [s]; linarith only [h,small]
  have far (i) : 2*r<length (y i) := by
    have h := DiskCovering.N29.Lower.Classification.NineDisk.far hr.le (o i) (W.positive_touch (P.2.2.1 i))
    dsimp [y]; linarith only [h,small]
  have active (i) : o i∈positiveOwners d := P.2.2.1 i
  have R (i) := owner_range L hu _ (active i)
  have Y (i) : sqDist (y i) (w i)≤r^2 := (port i).2.2.2.1
  have S (i) : sqDist (s i) (w i)≤r^2 ∧ sqDist (s (finRotate 9 i)) (w i)≤r^2 :=
    ⟨(port i).2.1,(port i).2.2.1⟩
  obtain ⟨sum,hz,_,bound⟩ := follow B s y w hr qr near far wind Y S (fun i => (R i).1)
  obtain ⟨degree,lim⟩ := closed d o w groups.1 hz sum bound
  obtain ⟨_,_,_,m,_⟩ := numbering B groups.1
  let c := grouped B y w
  have pos (i) : 0<length (c i) := hz (start B i)
  have leaves (i) : sqDist (vsmul (DiskCovering.N29.Lower.B18.Classification.Eighteen.Chord.q:ℝ) (c i)) (anchor (c i))≤
      (radiusLeg (mode B i) (radial (y (start B i))))^2 := by
    cases b : mode B i
    · have k := (port (start B i)).2.2.2.2.2.2.2.1
      simpa only [c,y,Function.comp_apply,grouped,endpoints,(m i).1,b,Bool.false_eq_true,ite_false,radiusLeg] using k
    · have eqn : c i=y (start B i) := by simp [c,grouped,endpoints,(m i).1,b]
      rw [anchor_leg (pos i),eqn]
      simp [radiusLeg]
  refine ⟨w,fun i => ⟨(port i).1,(S i).1,(S i).2,Y i⟩,pos,degree,lim,?_,leaves,
    demand L hu hb o groups active,?_⟩
  · intro i
    exact (lim i).trans (add_le_add (window (R _).1 _) (window (R _).1 _))
  · intro i yes
    have h : start B i∈B := of_decide_eq_true yes
    have eq : o (start B i)=o (finRotate 9 (start B i)) := (Finset.mem_filter.mp h).2
    have b : mode B i = true := yes
    have choose : c i=y (start B i) := by simp [c,grouped,endpoints,(m i).1,b]
    change c i=y (start B i) ∧ _
    refine ⟨choose,?_,?_⟩
    · change sqDist (w (start B i)) (c i) ≤ r^2
      rw [choose,sqDist_swap]
      exact Y _
    · change sqDist (w (finish B i)) (c i) ≤ r^2
      rw [choose,finish,ite_eq_left h,sqDist_swap]
      change sqDist (d (o (start B i))) _≤_
      rw [eq]
      exact Y _

end
end DiskCovering.N29.Lower.B18.Classification.Eighteen.Mixed
