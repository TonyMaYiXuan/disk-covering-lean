module

public import DiskCovering.N22.Upper.Coverage
public import DiskCovering.Energy.Graph.GraphEnergy

@[expose] public section

/-!
The actual joint network for the complete N22 candidate topology.

There are 22 unrestricted centers, 28 common face witnesses, and 14 boundary
anchors.  The 112 rods use the face and anchor-owner tables of Configuration;
in particular the second face is ordered (A_j,M_j,A_(j+1)), so its middle
weight is b.  All weights use the very same cosHalf as the exact construction.

No circular ordering, symmetry, harmonicity, positive semidefiniteness, or
optimality is included in DistanceInterface.  It records actual distances.
The sharp lower bound requires additional arguments beyond energy_le.
-/

namespace DiskCovering.N22.Lower.Candidate.Joint
open Root (anchorOwners anchors cosHalf cosHalf_pos cosHalf_sq_gt cosineHi cosine_bounds denominator denominator_pos faces radius_pos radius_sq_mul_denominator)
open Energy.Graph (weightedEnergy)
open Geometry.Basic (sqNorm)
open scoped BigOperators
noncomputable section

abbrev Vertex := Sum (Fin 22) (Sum (Fin 28) (Fin 14))
abbrev Rod := Sum (Fin 28 × Fin 3) (Fin 14 × Fin 2)

theorem vertex_card : Fintype.card Vertex = 64 := by norm_num [Vertex]
theorem rod_card : Fintype.card Rod = 112 := by norm_num [Rod]

def centerVertex (i : Fin 22) : Vertex := Sum.inl i
def witnessVertex (f : Fin 28) : Vertex := Sum.inr (Sum.inl f)
def anchorVertex (e : Fin 14) : Vertex := Sum.inr (Sum.inr e)

def owner (e : Fin 14) (k : Fin 2) : Fin 22 :=
  if k=0 then (anchorOwners e).1 else (anchorOwners e).2

def endpoints : Rod → Vertex × Vertex
  | Sum.inl (f,k) => (witnessVertex f,centerVertex (faces f k))
  | Sum.inr (e,k) => (anchorVertex e,centerVertex (owner e k))

def x : ℝ := cosHalf^2
def a : ℝ := 1/(4*x)
def b : ℝ := 1-2*a
def t₀ : ℝ := (4*x-3)*(12*x-2)
def t₁ : ℝ := -16*x^2+20*x-2
def t₂ : ℝ := 4*x*(4*x-3)
def wM : ℝ := 2-1/(2*x)

def faceKind (f : Fin 28) : Fin 4 := ⟨f.val%4,Nat.mod_lt _ (by norm_num)⟩
def faceScale (f : Fin 28) : ℝ := (![t₀,t₁,t₂,t₂] : Fin 4 → ℝ) (faceKind f)
def barycentricWeight (f : Fin 28) (k : Fin 3) : ℝ :=
  (![![b,a,a], ![a,b,a], ![b,a,a], ![b,a,a]] : Fin 4 → Fin 3 → ℝ)
    (faceKind f) k

def anchorWeight (e : Fin 14) (k : Fin 2) : ℝ :=
  if e.val%2=0 then (![1,wM] : Fin 2 → ℝ) k else (![wM,1] : Fin 2 → ℝ) k

def weight : Rod → ℝ
  | Sum.inl (f,k) => faceScale f*barycentricWeight f k
  | Sum.inr (e,k) => anchorWeight e k

def totalWeight : ℝ := 14*b*denominator

theorem x_lower : (3:ℝ)/4 < x := cosHalf_sq_gt

theorem x_upper : x < (5:ℝ)/6 := by
  have hc := cosine_bounds.2
  have hq : (cosineHi:ℝ)^2 < (5:ℝ)/6 := by norm_num [cosineHi]
  have hpos := cosHalf_pos
  have hh : 0 ≤ (cosineHi:ℝ) := hpos.le.trans hc
  have hmul := mul_nonneg (sub_nonneg.mpr hc) (add_nonneg hh hpos.le)
  dsimp [x]
  nlinarith

theorem x_pos : 0 < x := lt_trans (by norm_num) x_lower

theorem a_pos : 0 < a := by
  exact one_div_pos.mpr (mul_pos (by norm_num) x_pos)

theorem b_pos : 0 < b := by
  have hx := x_lower
  have he : (4*x)*b=4*x-2 := by
    dsimp [a,b]
    field_simp [x_pos.ne']
  have hp : 0 < 4*x := mul_pos (by norm_num) x_pos
  apply (mul_pos_iff_of_pos_left hp).mp
  rw [he]
  linarith

theorem t₀_pos : 0 < t₀ := by
  have hx := x_lower
  unfold t₀
  exact mul_pos (by linarith) (by linarith)

theorem t₁_pos : 0 < t₁ := by
  have hx := x_lower
  have hu := x_upper
  have hp := mul_pos (by linarith : 0 < x) (by linarith : 0 < 1-x)
  dsimp [t₁]
  nlinarith

theorem t₂_pos : 0 < t₂ := by
  have hx := x_lower
  unfold t₂
  exact mul_pos (mul_pos (by norm_num) x_pos) (by linarith)

theorem wM_pos : 0 < wM := by
  have hx := x_lower
  have he : (2*x)*wM=4*x-1 := by
    dsimp [wM]
    field_simp [x_pos.ne']
    ring
  have hp : 0 < 2*x := mul_pos (by norm_num) x_pos
  apply (mul_pos_iff_of_pos_left hp).mp
  rw [he]
  linarith

theorem faceScale_pos (f : Fin 28) : 0 < faceScale f := by
  unfold faceScale
  generalize faceKind f = q
  fin_cases q <;> norm_num <;> first | exact t₀_pos | exact t₁_pos | exact t₂_pos

theorem barycentricWeight_pos (f : Fin 28) (k : Fin 3) :
    0 < barycentricWeight f k := by
  unfold barycentricWeight
  generalize faceKind f = q
  fin_cases q <;> fin_cases k <;> norm_num <;> first | exact b_pos | exact a_pos

theorem weight_pos (e : Rod) : 0 < weight e := by
  rcases e with ⟨f,k⟩ | ⟨e,k⟩
  · exact mul_pos (faceScale_pos f) (barycentricWeight_pos f k)
  · dsimp [weight,anchorWeight]
    split_ifs <;> fin_cases k <;> simp <;> exact wM_pos

theorem barycentricWeight_sum (f : Fin 28) : ∑ k, barycentricWeight f k=1 := by
  unfold barycentricWeight
  generalize faceKind f = q
  fin_cases q <;> simp [Fin.sum_univ_succ,b] <;> ring

theorem weight_sum : ∑ e : Rod, weight e = totalWeight := by
  have hface : (∑ f : Fin 28, faceScale f)=7*(t₀+t₁+2*t₂) := by
    norm_num [faceScale,faceKind,Fin.sum_univ_succ]
    ring
  have hanchor (e : Fin 14) : ∑ k : Fin 2, anchorWeight e k=1+wM := by
    unfold anchorWeight
    split_ifs <;> simp [Fin.sum_univ_succ]
    ring
  calc
    (∑ e : Rod, weight e) = (∑ f : Fin 28, faceScale f)+14*(1+wM) := by
      simp only [Fintype.sum_sum_type,Fintype.sum_prod_type,weight]
      simp_rw [← Finset.mul_sum,barycentricWeight_sum,mul_one,hanchor]
      norm_num
      ring
    _ = 14*b*denominator := by
      rw [hface]
      dsimp [t₀,t₁,t₂,wM,b,a,x,denominator]
      field_simp [cosHalf_pos.ne']
      ring
    _ = totalWeight := rfl

theorem totalWeight_pos : 0 < totalWeight := by
  dsimp [totalWeight]
  exact mul_pos (mul_pos (by norm_num) b_pos) denominator_pos

theorem totalWeight_radius : totalWeight*radius^2=14*b := by
  dsimp [totalWeight]
  calc
    14*b*denominator*radius^2=14*b*(radius^2*denominator) := by ring
    _ = 14*b := by rw [radius_sq_mul_denominator]; ring

/-- These are the actual three symbolic stress balances. -/
theorem stress_identity_A : t₀+(3-4*x)*t₁-(4*x-2)*t₂=0 := by
  dsimp [t₀,t₁,t₂]
  ring

theorem stress_identity_B : a*t₂+3-4*x=0 := by
  dsimp [a,t₂]
  field_simp [x_pos.ne']
  ring

theorem stress_identity_M : t₁+t₂-4*x*wM=0 := by
  dsimp [t₁,t₂,wM]
  field_simp [x_pos.ne']
  ring

structure DistanceInterface (r : ℝ) where
  center : Fin 22 → Point
  witness : Fin 28 → Point
  anchor : Fin 14 → Point
  face_distance : ∀ f k, sqDist (witness f) (center (faces f k)) ≤ r^2
  anchor_distance : ∀ e k, sqDist (anchor e) (center (owner e k)) ≤ r^2
  anchor_unit : ∀ e, sqNorm (anchor e)=1

def DistanceInterface.realization {r : ℝ} (D : DistanceInterface r) : Vertex → Point
  | Sum.inl i => D.center i
  | Sum.inr (Sum.inl f) => D.witness f
  | Sum.inr (Sum.inr e) => D.anchor e

theorem DistanceInterface.rod_distance {r : ℝ} (D : DistanceInterface r) (e : Rod) :
    sqDist (D.realization (endpoints e).1) (D.realization (endpoints e).2) ≤ r^2 := by
  rcases e with ⟨f,k⟩ | ⟨e,k⟩
  · exact D.face_distance f k
  · exact D.anchor_distance e k

def energy (z : Vertex → Point) : ℝ := weightedEnergy endpoints weight z

theorem DistanceInterface.energy_le {r : ℝ} (D : DistanceInterface r) :
    energy D.realization ≤ totalWeight*r^2 := by
  calc
    _ ≤ ∑ e : Rod, weight e*r^2 := Finset.sum_le_sum
      (fun e _ => mul_le_mul_of_nonneg_left (D.rod_distance e) (weight_pos e).le)
    _ = totalWeight*r^2 := by rw [← Finset.sum_mul,weight_sum]

def candidate : DistanceInterface radius where
  center := centers
  witness := Upper.faceWitness
  anchor := anchors
  face_distance f k := (Upper.faceWitness_exact f k).le
  anchor_distance e k := by
    fin_cases k
    · simpa [owner] using (Upper.anchors_touch e).1.le
    · simpa [owner] using (Upper.anchors_touch e).2.le
  anchor_unit := Upper.anchors_unit

theorem candidate_rod_exact (e : Rod) :
    sqDist (candidate.realization (endpoints e).1)
      (candidate.realization (endpoints e).2)=radius^2 := by
  rcases e with ⟨f,k⟩ | ⟨e,k⟩
  · exact Upper.faceWitness_exact f k
  · fin_cases k
    · simpa [candidate,DistanceInterface.realization,endpoints,owner,anchorVertex,
        centerVertex] using (Upper.anchors_touch e).1
    · simpa [candidate,DistanceInterface.realization,endpoints,owner,anchorVertex,
        centerVertex] using (Upper.anchors_touch e).2

theorem candidate_energy : energy candidate.realization=14*b := by
  calc
    _ = ∑ e : Rod, weight e*radius^2 := by
      unfold energy weightedEnergy
      apply Finset.sum_congr rfl
      intro e _
      rw [candidate_rod_exact]
    _ = totalWeight*radius^2 := by rw [← Finset.sum_mul,weight_sum]
    _ = 14*b := totalWeight_radius

/-- The last scalar step for the candidate topology.  The premise is explicitly
the sharp energy inequality still to be obtained from the boundary Schur and
angle certificate; it is not stored in DistanceInterface. -/
theorem radius_le_of_energy_lower {r : ℝ} (hr : 0 ≤ r) (D : DistanceInterface r)
    (henergy : 14*b ≤ energy D.realization) : radius ≤ r := by
  have hu := D.energy_le
  rw [← totalWeight_radius] at henergy
  have hsq : radius^2 ≤ r^2 :=
    (mul_le_mul_iff_right₀ totalWeight_pos).mp (henergy.trans hu)
  nlinarith [radius_pos]

end
end DiskCovering.N22.Lower.Candidate.Joint
