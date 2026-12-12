module

public import DiskCovering.N20.Lower.Classification.NormalForms.OriginLens

@[expose] public section

/-! Exact algebra behind common-origin difference propagation and four-point
transport.  All four lifted endpoints refer to one actual phase vector; no
independent interval choices are substituted for that vector. -/

namespace DiskCovering.N20.Lower.Classification.NormalForms.OriginLens
open Residual.Forest

def Realizes (B : ℕ) (M : RawMatrix) (theta : ℕ → ℝ) : Prop :=
  ∀ i, i < B → ∀ j, j < B →
    (D : ℝ)*(theta j-theta i) ≤ (matrixGet M i j : ℝ)

def EdgeSound (B : ℕ) (theta : ℕ → ℝ) (edge : ℕ × ℕ × ℤ) : Prop :=
  edge.1 < B ∧ edge.2.1 < B ∧
    (D : ℝ)*(theta edge.2.1-theta edge.1) ≤ (edge.2.2 : ℝ)

def MatrixShape (B : ℕ) (M : RawMatrix) : Prop :=
  M.size = B ∧ ∀ i : Fin B, (M.getD i.val #[]).size = B

theorem closedEdge_shape (B : ℕ) (M : RawMatrix) (i j : ℕ) (w : ℤ)
    (hshape : MatrixShape B M) {out : RawMatrix}
    (hout : closedEdge B M i j w = some out) : MatrixShape B out := by
  unfold closedEdge at hout
  split_ifs at hout with hold hnegative
  · cases hout
    exact hshape
  · cases hout
    constructor
    · simp
    · intro a
      simp [Array.getD,a.isLt]

theorem addEdges_shape (B : ℕ) (M : RawMatrix) (edges : List (ℕ × ℕ × ℤ))
    (hshape : MatrixShape B M) {out : RawMatrix}
    (hout : addEdges B M edges = some out) : MatrixShape B out := by
  induction edges generalizing M with
  | nil =>
    have he : M = out := by simpa [addEdges] using hout
    subst out
    exact hshape
  | cons edge rest ih =>
    cases hstep : closedEdge B M edge.1 edge.2.1 edge.2.2 with
    | none => simp [addEdges,hstep] at hout
    | some next =>
      exact ih next (closedEdge_shape B M edge.1 edge.2.1 edge.2.2 hshape hstep)
        (by simpa [addEdges,hstep] using hout)

theorem matrixGet_ofFn (B : ℕ) (f : Fin B → Fin B → ℤ) (i j : ℕ)
    (hi : i < B) (hj : j < B) :
    matrixGet (Array.ofFn (fun a : Fin B => Array.ofFn (f a))) i j =
      f ⟨i,hi⟩ ⟨j,hj⟩ := by
  simp [matrixGet,Array.getD,hi,hj]

/-- A genuinely satisfied new edge cannot create a negative closed walk;
every min-plus update remains an upper bound for the same real differences. -/
theorem closedEdge_sound (B : ℕ) (M : RawMatrix) (i j : ℕ) (w : ℤ)
    (theta : ℕ → ℝ) (hM : Realizes B M theta)
    (hi : i < B) (hj : j < B)
    (hedge : (D : ℝ)*(theta j-theta i) ≤ (w : ℝ)) :
    ∃ out, closedEdge B M i j w = some out ∧ Realizes B out theta := by
  by_cases hold : matrixGet M i j ≤ w
  · exact ⟨M,by simp [closedEdge,hold],hM⟩
  · have hnonneg : ¬ w+matrixGet M j i < 0 := by
      intro hneg
      have hnegR : (w : ℝ)+(matrixGet M j i : ℝ) < 0 := by exact_mod_cast hneg
      have hback := hM j hj i hi
      linarith
    let out := Array.ofFn (fun a : Fin B => Array.ofFn (fun b : Fin B =>
      min (matrixGet M a.val b.val)
        (matrixGet M a.val i+w+matrixGet M j b.val)))
    refine ⟨out,by simp [closedEdge,hold,hnonneg,out],?_⟩
    intro a ha b hb
    have hout : matrixGet out a b =
        min (matrixGet M a b) (matrixGet M a i+w+matrixGet M j b) := by
      exact matrixGet_ofFn B _ a b ha hb
    rw [hout]
    by_cases hcmp : matrixGet M a b ≤ matrixGet M a i+w+matrixGet M j b
    · rw [min_eq_left hcmp]
      exact hM a ha b hb
    · rw [min_eq_right (le_of_not_ge hcmp)]
      have hleft := hM a ha i hi
      have hright := hM j hj b hb
      push_cast
      linarith

theorem closedEdge_rejects (B : ℕ) (M : RawMatrix) (i j : ℕ) (w : ℤ)
    (theta : ℕ → ℝ) (hM : Realizes B M theta)
    (hi : i < B) (hj : j < B)
    (hedge : (D : ℝ)*(theta j-theta i) ≤ (w : ℝ))
    (hreject : closedEdge B M i j w = none) : False := by
  obtain ⟨out,hout,_⟩ := closedEdge_sound B M i j w theta hM hi hj hedge
  rw [hreject] at hout
  contradiction

theorem addEdges_sound (B : ℕ) (M : RawMatrix) (edges : List (ℕ × ℕ × ℤ))
    (theta : ℕ → ℝ) (hM : Realizes B M theta)
    (he : ∀ edge ∈ edges, EdgeSound B theta edge) :
    ∃ out, addEdges B M edges = some out ∧ Realizes B out theta := by
  induction edges generalizing M with
  | nil => exact ⟨M,rfl,hM⟩
  | cons edge edges ih =>
    obtain ⟨hi,hj,hw⟩ := he edge (by simp)
    obtain ⟨next,hn,hnext⟩ := closedEdge_sound B M edge.1 edge.2.1 edge.2.2 theta hM hi hj hw
    obtain ⟨out,ho,hout⟩ := ih next hnext (fun e he' => he e (by simp [he']))
    refine ⟨out,?_,hout⟩
    simpa [addEdges,hn] using ho

def liftedAngle (B : ℕ) (theta : ℕ → ℝ) (a : ℕ) : ℝ :=
  theta (a%B)+((a/B : ℕ) : ℝ)

theorem liftedLower_sound (B : ℕ) (hB : 0 < B) (M : RawMatrix)
    (theta : ℕ → ℝ) (hM : Realizes B M theta) (a b : ℕ) :
    (liftedLower B M a b : ℝ) ≤
      (D : ℝ)*(liftedAngle B theta b-liftedAngle B theta a) := by
  have h := hM (b%B) (Nat.mod_lt _ hB) (a%B) (Nat.mod_lt _ hB)
  simp only [liftedLower,liftedAngle,Int.cast_add,Int.cast_neg,Int.cast_sub,
    Int.cast_mul,Int.cast_natCast]
  linarith

/-- Four-point weak duality.  The signed cross-lower-bound `lba` is retained;
discarding it or treating the four differences independently would be wrong. -/
theorem transportValue_weak_duality
    (laa lab lba lbb qi qj x pi pj : ℤ) (a b c d : ℝ)
    (_hqi : 0 ≤ qi) (_hqj : 0 ≤ qj)
    (hx0 : max 0 (qi-qj) ≤ x) (hx1 : x ≤ qi)
    (haa : (laa : ℝ) ≤ (D : ℝ)*(b-a))
    (hab : (lab : ℝ) ≤ (D : ℝ)*(d-a))
    (hba : (lba : ℝ) ≤ (D : ℝ)*(b-c))
    (hbb : (lbb : ℝ) ≤ (D : ℝ)*(d-c))
    (hupper : (qi : ℝ)*(b-a)+(qj : ℝ)*(d-c)+2*(D : ℝ)*(d-a) ≤ (pi : ℝ)+(pj : ℝ)) :
    transportValue laa lab lba lbb qi qj x ≤ (pi+pj)*D := by
  have hx : (0 : ℝ) ≤ (x : ℝ) := by
    exact_mod_cast ((le_max_left 0 (qi-qj)).trans hx0)
  have hxb : (0 : ℝ) ≤ (qi : ℝ)+2*(D : ℝ)-(x : ℝ) := by
    have hh : (x : ℝ) ≤ (qi : ℝ) := by exact_mod_cast hx1
    have hD : (0 : ℝ) ≤ (D : ℝ) := by norm_num [D]
    linarith only [hh,hD]
  have hxc : (0 : ℝ) ≤ (qi : ℝ)-(x : ℝ) := by exact_mod_cast (sub_nonneg.mpr hx1)
  have hxd : (0 : ℝ) ≤ (qj : ℝ)-(qi : ℝ)+(x : ℝ) := by
    have hh : (qi : ℝ)-(qj : ℝ) ≤ (x : ℝ) := by
      exact_mod_cast ((le_max_right 0 (qi-qj)).trans hx0)
    linarith
  have h1 := mul_le_mul_of_nonneg_left haa hx
  have h2 := mul_le_mul_of_nonneg_left hab hxb
  have h3 := mul_le_mul_of_nonneg_left hba hxc
  have h4 := mul_le_mul_of_nonneg_left hbb hxd
  have hu := mul_le_mul_of_nonneg_left hupper (show (0 : ℝ) ≤ (D : ℝ) by norm_num [D])
  have hid :
      (x : ℝ)*((D : ℝ)*(b-a))+
        ((qi : ℝ)+2*(D : ℝ)-(x : ℝ))*((D : ℝ)*(d-a))+
        ((qi : ℝ)-(x : ℝ))*((D : ℝ)*(b-c))+
        ((qj : ℝ)-(qi : ℝ)+(x : ℝ))*((D : ℝ)*(d-c)) =
      (D : ℝ)*((qi : ℝ)*(b-a)+(qj : ℝ)*(d-c)+2*(D : ℝ)*(d-a)) := by ring
  have hR : (transportValue laa lab lba lbb qi qj x : ℝ) ≤ ((pi+pj)*D : ℤ) := by
    dsimp [transportValue]
    push_cast
    nlinarith only [h1,h2,h3,h4,hu,hid]
  exact_mod_cast hR

theorem transport_endpoints_sound
    (laa lab lba lbb qi qj pi pj : ℤ) (a b c d : ℝ)
    (hqi : 0 ≤ qi) (hqj : 0 ≤ qj)
    (haa : (laa : ℝ) ≤ (D : ℝ)*(b-a))
    (hab : (lab : ℝ) ≤ (D : ℝ)*(d-a))
    (hba : (lba : ℝ) ≤ (D : ℝ)*(b-c))
    (hbb : (lbb : ℝ) ≤ (D : ℝ)*(d-c))
    (hupper : (qi : ℝ)*(b-a)+(qj : ℝ)*(d-c)+2*(D : ℝ)*(d-a) ≤ (pi : ℝ)+(pj : ℝ)) :
    max (transportValue laa lab lba lbb qi qj (max 0 (qi-qj)))
      (transportValue laa lab lba lbb qi qj qi) ≤ (pi+pj)*D := by
  have hlow : max 0 (qi-qj) ≤ qi := max_le hqi (by omega)
  exact max_le
    (transportValue_weak_duality laa lab lba lbb qi qj (max 0 (qi-qj)) pi pj
      a b c d hqi hqj le_rfl hlow haa hab hba hbb hupper)
    (transportValue_weak_duality laa lab lba lbb qi qj qi pi pj
      a b c d hqi hqj hlow le_rfl haa hab hba hbb hupper)

end DiskCovering.N20.Lower.Classification.NormalForms.OriginLens
