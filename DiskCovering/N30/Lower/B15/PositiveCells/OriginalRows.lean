module

public import DiskCovering.N30.Lower.B15.PositiveCells.CommonAnchors
public import DiskCovering.N30.Lower.B15.PositiveCells.LooseRows
public import DiskCovering.N30.Lower.Classification.FaceArea
meta import DiskCovering.N30.Lower.B15.PositiveCells.CommonAnchors
meta import DiskCovering.N30.Lower.B15.PositiveCells.LooseRows
meta import DiskCovering.N30.Lower.Classification.FaceArea

@[expose] public section

namespace DiskCovering.N30.Lower.B15.PositiveCells.OriginalRows
open DiskCovering.Geometry.Basic (cross sqNorm)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N30.Lower.Classification Classification.FaceStressModel Classification.MinimumWeights
open Classification.MinimumStress Classification.LocalBalance
open B18.Terminal B16.Individual.Hermitian DiskCovering.N30.Lower.B15.Annulus
open scoped BigOperators
noncomputable section

inductive Name {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R) where
  | pin (i : Fin D.B)
  | site (i : Fin D.m)
  | face (f : D.Face)

variable {ρ : ℝ} (M : StrictModel ρ)
abbrev N := Name (original M).val

def position : N M→Point
  | .pin i=>originalPin M i
  | .site j=>originalCenter M j
  | .face f=>originalWitness M f

def reflect (rev : Bool) (p : Point) : Point := (p.1,if rev then -p.2 else p.2)

theorem dist_reflect (b : Bool) (p q : Point) : sqDist (reflect b p) (reflect b q)=sqDist p q := by
  cases b <;> dsimp [reflect,sqDist]; ring

abbrev Z (rev : Bool) (I : Site→N M) (j : Site) := reflect rev (position M (I j))

structure Pins (I : Site→N M) (rev : Bool) where
  number : Fin 15≃Fin (original M).val.B
  names : ∀ i,I (DiskCovering.N30.Lower.B15.Annulus.anchor i)=.pin (number i)
  order : ∀ i,if rev then (original M).val.boundary.next (number (DiskCovering.N30.Lower.B15.Annulus.next i))=number i
    else number (DiskCovering.N30.Lower.B15.Annulus.next i)=(original M).val.boundary.next (number i)

theorem unit {I : Site→N M} {rev : Bool} (p : Pins M I rev) (j : ℕ) (hj : j<15) :
    sqNorm (Z M rev I (DiskCovering.N30.Lower.B15.Annulus.site j))=1 := by
  let i : Fin 15:=⟨j,hj⟩
  change sqNorm (reflect rev (position M (I (DiskCovering.N30.Lower.B15.Annulus.anchor i))))=1
  rw [p.names]
  cases rev <;> simpa [reflect,position,sqNorm] using pin_unit M (p.number i)

theorem floor (hB : M.diagram.B=15) {I : Site→N M} {rev : Bool} (p : Pins M I rev) :
    (floorArea:ℝ)≤area anchorCycle (Z M rev I) := by
  rw [area_eq]
  let q:=originalPin M
  let v (i : Fin (original M).val.B):=cross (q i) (q ((original M).val.boundary.next i))
  have h0 : (floorArea:ℝ)≤(1/2)*∑ i,v i:=common_anchor_floor M hB
  let k:=p.number
  have atPin (i : Fin 15) : Z M rev I (DiskCovering.N30.Lower.B15.Annulus.anchor i)=reflect rev (q (k i)) := by
    change reflect rev (position M (I (DiskCovering.N30.Lower.B15.Annulus.anchor i)))=_
    rw [p.names]; rfl
  change _≤(1/2)*∑ i,cross (Z M rev I (DiskCovering.N30.Lower.B15.Annulus.anchor i)) (Z M rev I (DiskCovering.N30.Lower.B15.Annulus.anchor (DiskCovering.N30.Lower.B15.Annulus.next i)))
  simp_rw [atPin]
  cases rev with
  | false =>
    have he (i : Fin 15) : k (DiskCovering.N30.Lower.B15.Annulus.next i)=(original M).val.boundary.next (k i):=p.order i
    have w (i : Fin 15) : cross (reflect false (q (k i))) (reflect false (q (k (DiskCovering.N30.Lower.B15.Annulus.next i))))=v (k i) := by
      rw [he]
      rfl
    simp_rw [w]
    rw [Equiv.sum_comp k v]
    exact h0
  | true =>
    have he (i : Fin 15) : (original M).val.boundary.next (k (DiskCovering.N30.Lower.B15.Annulus.next i))=k i:=p.order i
    have w (i : Fin 15) :
        cross (reflect true (q (k i))) (reflect true (q (k (DiskCovering.N30.Lower.B15.Annulus.next i))))=v (k (DiskCovering.N30.Lower.B15.Annulus.next i)) := by
      dsimp only [v]
      rw [he]
      dsimp [reflect,cross];ring
    simp_rw [w]
    have ns : ∀ i : Fin 15, DiskCovering.N30.Lower.B15.Annulus.next i=finRotate 15 i:=by native_decide
    simp_rw [ns]
    rw [Equiv.sum_comp (finRotate 15) (fun j => v (k j)),Equiv.sum_comp k v]
    exact h0

/-- Every constructor identifies a finite row by its original incidences.
Only the reflected SOO row needs the limiting two-leg saturation. -/
inductive RodAt (I : Site→N M) : Energy.Graph.IntegerGram.Vector 73→Prop where
  | owner (i : Fin (original M).val.B) (b : Bool) (x y : Site)
      (hx : I x=.pin i) (hy : I y=.site (Classification.MinimumWeights.site (.inr (i,b)))) : RodAt I (diff x y)
  | leg (f : (original M).val.Face) (v : Vertex f) (x y : Site)
      (hx : I x=.face f) (hy : I y=.site v.val) : RodAt I (diff x y)
  | cap (i : Fin (original M).val.B) (f : (original M).val.Face)
      (v : Fin (original M).val.m) (q s a b : Site)
      (hq : I q=.pin i) (hs : I s=.site v)
      (ends : (I a=.site ((original M).val.boundary.owner i) ∧
                 I b=.site ((original M).val.boundary.owner ((original M).val.boundary.next i))) ∨
               (I b=.site ((original M).val.boundary.owner i) ∧
                 I a=.site ((original M).val.boundary.owner ((original M).val.boundary.next i))))
      (mem₁ : (original M).val.boundary.owner i∈f.val)
      (mem₂ : (original M).val.boundary.owner ((original M).val.boundary.next i)∈f.val)
      (mem₃ : v∈f.val) (ne₁ : v≠(original M).val.boundary.owner i)
      (ne₂ : v≠(original M).val.boundary.owner ((original M).val.boundary.next i)) :
      RodAt I [(q,1),(s,1),(a,-1),(b,-1)]

theorem rod_cost (hB : M.diagram.B=15) {w : Leg (original M).val→ℝ} (H : Balanced (scaled M) w)
    (rev : Bool) (I : Site→N M) (e : Incidence 73) (h : RodAt M I e.nodes) :
    e.cost (Z M rev I)≤(DiskCovering.N30.Lower.B15.Annulus.radiusCap:ℝ)^2 := by
  have hu : optimalRadius M.count< (DiskCovering.N30.Lower.B15.Annulus.radiusCap:ℝ) := radius_bound M
  have le : (optimalRadius M.count)^2≤(DiskCovering.N30.Lower.B15.Annulus.radiusCap:ℝ)^2 :=
    (sq_le_sq' (by linarith [M.above_fifth]) hu.le)
  apply le_trans _ le
  let z:=Z M rev I
  have two (x y : Site) (he : e.nodes=diff x y) : e.cost z=sqDist (z x) (z y) := by
    dsimp only [B16.Individual.Hermitian.Incidence.cost];rw [he];simp [diff,Energy.Graph.IntegerGram.linear,sqDist]; ring
  generalize he : e.nodes=L at h
  cases h with
  | owner i b x y hx hy =>
    rw [two x y he]
    change sqDist (reflect rev (position M (I x))) (reflect rev (position M (I y)))≤_
    rw [dist_reflect,hx,hy]
    exact (common_pin_rod M hB H i b).le
  | leg f v x y hx hy =>
    rw [two x y he]
    change sqDist (reflect rev (position M (I x))) (reflect rev (position M (I y)))≤_
    rw [dist_reflect,hx,hy]
    exact physical_face_rod M f v
  | cap i f v q s a b hq hs ends m₁ m₂ m₃ n₁ n₂ =>
    have eqn : e.cost z=sqDist (originalCenter M v)
        ((originalCenter M ((original M).val.boundary.owner ((original M).val.boundary.next i))).1+
         (originalCenter M ((original M).val.boundary.owner i)).1-(originalPin M i).1,
         (originalCenter M ((original M).val.boundary.owner ((original M).val.boundary.next i))).2+
         (originalCenter M ((original M).val.boundary.owner i)).2-(originalPin M i).2) := by
      dsimp only [B16.Individual.Hermitian.Incidence.cost]
      rw [he]
      rcases ends with ⟨ha,hb⟩|⟨hb,ha⟩ <;> cases rev <;> simp [Energy.Graph.IntegerGram.linear,z,hq,hs,ha,hb,position,reflect,sqDist] <;> ring
    rw [eqn]
    exact common_four_cap M hB H i f v m₁ m₂ m₃ n₁ n₂

end
end DiskCovering.N30.Lower.B15.PositiveCells.OriginalRows
