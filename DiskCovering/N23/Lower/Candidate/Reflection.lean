module

public import DiskCovering.N23.Lower.Candidate.RootContactKernel

@[expose] public section

open DiskCovering.N23.Internal (radius centers)

/-! Reflection of the actual physical contact matrix.  Only the fixed
23-face/15-anchor incidence is checked finitely; all barycentric and boundary
weights transform by geometric identities, not by rounded coefficients. -/

namespace DiskCovering.N23.Candidate.Reflection
open scoped BigOperators Matrix
open ContactMechanics
noncomputable section

def facePermutation : Fin 23 → Fin 23 :=
  ![14,15,12,3,9,21,19,17,18,4,16,13,2,11,0,1,10,7,8,6,20,5,22]

def boundaryPermutation : Fin 15 → Fin 15 :=
  ![13,12,11,10,9,8,7,6,5,4,3,2,1,0,14]

def cornerPermutation : Fin 23 → Fin 3 → Fin 3 :=
  ![![1,0,2],![1,0,2],![0,2,1],![0,2,1],![0,2,1],![1,0,2],
    ![1,0,2],![1,0,2],![1,0,2],![0,2,1],![0,2,1],![2,1,0],
    ![0,2,1],![2,1,0],![1,0,2],![1,0,2],![0,2,1],![1,0,2],
    ![1,0,2],![1,0,2],![1,0,2],![1,0,2],![1,0,2]]

def endPermutation : Fin 2 → Fin 2 := ![1,0]

def columnPermutation : Fin 38 → Fin 38 :=
  ![14,15,12,3,9,21,19,17,18,4,16,13,2,11,0,1,10,7,8,6,20,5,22,
    36,35,34,33,32,31,30,29,28,27,26,25,24,23,37]

def rowPermutation : Fin 46 → Fin 46 :=
  ![2,3,0,1,4,7,8,5,6,13,14,11,12,9,10,17,18,15,16,27,28,25,26,
    33,34,21,22,19,20,31,32,29,30,23,24,37,38,35,36,41,42,39,40,43,44,45]

def rowSign : Fin 46 → ℝ :=
  ![1,-1,1,-1,1,1,-1,1,-1,1,-1,1,-1,1,-1,1,-1,1,-1,1,-1,1,-1,
    1,-1,1,-1,1,-1,1,-1,1,-1,1,-1,1,-1,1,-1,1,-1,1,-1,1,-1,1]

def D : Matrix (Fin 46) (Fin 46) ℝ := fun i j =>
  if rowPermutation i = j then rowSign i else 0
def P : Matrix (Fin 38) (Fin 38) ℝ := fun i j =>
  if i = columnPermutation j then 1 else 0

theorem center_involution (i : Fin 23) : reflectedCenter (reflectedCenter i) = i := by
  fin_cases i <;> decide +kernel

theorem center_injective : Function.Injective reflectedCenter :=
  Function.LeftInverse.injective center_involution

theorem row_involution (i : Fin 46) : rowPermutation (rowPermutation i) = i := by
  fin_cases i <;> decide +kernel

theorem column_involution (i : Fin 38) : columnPermutation (columnPermutation i) = i := by
  fin_cases i <;> decide +kernel

theorem rowSign_permutation (i : Fin 46) : rowSign (rowPermutation i) = rowSign i := by
  fin_cases i <;> norm_num [rowSign,rowPermutation]

theorem rowSign_square (i : Fin 46) : rowSign i*rowSign i = 1 := by
  fin_cases i <;> norm_num [rowSign]

theorem center_reflection (i : Fin 23) : centers (reflectedCenter i) = mirror (centers i) :=
  Upper.centersAt_reflection Root.exactRoot i

theorem face_reflection (f : Fin 23) :
    faceWitness (facePermutation f) = mirror (faceWitness f) := by
  change faceWitnessAt Root.exactRoot (facePermutation f) = mirror (faceWitnessAt Root.exactRoot f)
  rw [← Upper.raw_face_binding,← Upper.raw_face_binding]
  fin_cases f <;> norm_num [facePermutation,Upper.RawChart.face,mirror,
    Upper.RawChart.C,Upper.RawChart.M0,Upper.RawChart.P22,Upper.RawChart.M3,
    Upper.RawChart.Q23,Upper.RawChart.re,vadd,vsub]

theorem boundary_reflection (b : Fin 15) :
    boundary (boundaryPermutation b) = mirror (boundary b) := by
  change boundaryAt Root.exactRoot (boundaryPermutation b) = mirror (boundaryAt Root.exactRoot b)
  rw [← Upper.raw_boundary_binding,← Upper.raw_boundary_binding]
  fin_cases b <;> simp [boundaryPermutation,Upper.RawChart.boundary,mirror]

theorem faceOwner_reflection (f : Fin 23) (j : Fin 3) :
    faceOwner (facePermutation f) j = reflectedCenter (faceOwner f (cornerPermutation f j)) := by
  fin_cases f <;> fin_cases j <;> decide +kernel

theorem boundaryOwner_reflection (b : Fin 15) (j : Fin 2) :
    boundaryOwner (boundaryPermutation b) j = reflectedCenter (boundaryOwner b (endPermutation j)) := by
  fin_cases b <;> fin_cases j <;> decide +kernel

theorem corner_sum (f : Fin 23) (F : Fin 3 → ℝ) :
    (∑ j, F (cornerPermutation f j)) = ∑ j, F j := by
  fin_cases f <;> simp [cornerPermutation,Fin.sum_univ_succ] <;> ring

theorem end_sum (F : Fin 2 → ℝ) : (∑ j, F (endPermutation j)) = ∑ j, F j := by
  simp [endPermutation,Fin.sum_univ_succ]
  ring

private theorem mirror_sub (a b : Point) :
    vsub (mirror a) (mirror b) = mirror (vsub a b) := by
  apply Prod.ext
  · rfl
  · dsimp [vsub,mirror]
    ring

private theorem mirror_cross (a b : Point) : cross (mirror a) (mirror b) = -cross a b := by
  dsimp [cross,mirror]
  ring

theorem barycentric_reflection (a b c q : Point) (i : Fin 3) :
    barycentric (mirror a) (mirror b) (mirror c) (mirror q) i = barycentric a b c q i := by
  simp only [barycentric,mirror_sub,mirror_cross,neg_div,div_neg,neg_neg]

theorem barycentric_swap_first (a b c q : Point)
    (hD : cross (vsub b a) (vsub c a) ≠ 0) (i : Fin 3) :
    barycentric b a c q i = barycentric a b c q (![1,0,2] i) := by
  have hd : cross (vsub a b) (vsub c b) = -cross (vsub b a) (vsub c a) := by
    dsimp [cross,vsub]; ring
  have hb : cross (vsub q b) (vsub c b) = cross (vsub q a) (vsub c a)+
      cross (vsub b a) (vsub q a)-cross (vsub b a) (vsub c a) := by
    dsimp [cross,vsub]; ring
  have hc : cross (vsub a b) (vsub q b) = -cross (vsub b a) (vsub q a) := by
    dsimp [cross,vsub]; ring
  fin_cases i <;> simp [barycentric,hd,hb,hc] <;> field_simp [hD] <;> ring

theorem barycentric_swap_last (a b c q : Point)
    (hD : cross (vsub b a) (vsub c a) ≠ 0) (i : Fin 3) :
    barycentric a c b q i = barycentric a b c q (![0,2,1] i) := by
  have hd : cross (vsub c a) (vsub b a) = -cross (vsub b a) (vsub c a) := by
    dsimp [cross,vsub]; ring
  have hb : cross (vsub q a) (vsub b a) = -cross (vsub b a) (vsub q a) := by
    dsimp [cross,vsub]; ring
  have hc : cross (vsub c a) (vsub q a) = -cross (vsub q a) (vsub c a) := by
    dsimp [cross,vsub]; ring
  fin_cases i <;> simp [barycentric,hd,hb,hc]
  field_simp [hD]
  ring

theorem barycentric_swap_ends (a b c q : Point)
    (hD : cross (vsub b a) (vsub c a) ≠ 0) (i : Fin 3) :
    barycentric c b a q i = barycentric a b c q (![2,1,0] i) := by
  have hd : cross (vsub b c) (vsub a c) = -cross (vsub b a) (vsub c a) := by
    dsimp [cross,vsub]; ring
  have hb : cross (vsub q c) (vsub a c) = -cross (vsub q a) (vsub c a) := by
    dsimp [cross,vsub]; ring
  have hc : cross (vsub b c) (vsub q c) = cross (vsub q a) (vsub c a)+
      cross (vsub b a) (vsub q a)-cross (vsub b a) (vsub c a) := by
    dsimp [cross,vsub]; ring
  fin_cases i <;> simp [barycentric,hd,hb,hc] <;> field_simp [hD] <;> ring

theorem facePrices_reflection (f : Fin 23) (j : Fin 3) :
    facePrices centers faceWitness (facePermutation f) j =
      facePrices centers faceWitness f (cornerPermutation f j) := by
  have hd := ContactBounds.face_nonzero Root.exactRoot Root.exactRoot_isRoot.1 f
  unfold facePrices
  rw [faceOwner_reflection,faceOwner_reflection,faceOwner_reflection,
    center_reflection,center_reflection,center_reflection,face_reflection,barycentric_reflection]
  have hperm : ∀ f : Fin 23,
      cornerPermutation f = ![1,0,2] ∨ cornerPermutation f = ![0,2,1] ∨
        cornerPermutation f = ![2,1,0] := by decide +kernel
  rcases hperm f with hp | hp | hp <;> rw [hp]
  · exact barycentric_swap_first _ _ _ _ hd j
  · exact barycentric_swap_last _ _ _ _ hd j
  · exact barycentric_swap_ends _ _ _ _ hd j

theorem boundaryWeight_reflection (a b q : Point)
    (hD : dot (vsub a b) (Stationarity.tangent q) ≠ 0) :
    boundaryWeight (mirror b) (mirror a) (mirror q) = 1-boundaryWeight a b q := by
  have hd : dot (vsub (mirror b) (mirror a)) (Stationarity.tangent (mirror q)) =
      dot (vsub a b) (Stationarity.tangent q) := by
    dsimp [dot,vsub,mirror,Stationarity.tangent]; ring
  have hn : dot (mirror a) (Stationarity.tangent (mirror q)) =
      -dot a (Stationarity.tangent q) := by
    dsimp [dot,mirror,Stationarity.tangent]; ring
  unfold boundaryWeight
  rw [hd,hn]
  field_simp [hD]
  dsimp [dot,vsub]
  ring

theorem outerPrices_reflection (b : Fin 15) (j : Fin 2) :
    outerPrices centers boundary (boundaryPermutation b) j =
      outerPrices centers boundary b (endPermutation j) := by
  have hd := ContactBounds.outer_nonzero Root.exactRoot Root.exactRoot_isRoot.1 b
  unfold outerPrices
  rw [boundaryOwner_reflection,boundaryOwner_reflection,center_reflection,
    center_reflection,boundary_reflection]
  rw [show endPermutation 0 = 1 by decide +kernel, show endPermutation 1 = 0 by decide +kernel]
  change dot (vsub (centers (boundaryOwner b 0)) (centers (boundaryOwner b 1)))
    (Stationarity.tangent (boundary b)) ≠ 0 at hd
  rw [boundaryWeight_reflection _ _ _ hd]
  fin_cases j <;> simp [endPermutation]

theorem faceGradient_reflection (f : Fin 23) (i : Fin 23) :
    faceGradient centers faceWitness (facePermutation f) (reflectedCenter i) =
      mirror (faceGradient centers faceWitness f i) := by
  have he (a b : Fin 23) : reflectedCenter a = reflectedCenter b ↔ a = b :=
    center_injective.eq_iff
  apply Prod.ext
  · dsimp [faceGradient,mirror]
    simp_rw [faceOwner_reflection,facePrices_reflection,center_reflection,face_reflection,he]
    simp only [mirror]
    exact corner_sum f (fun j => if faceOwner f j = i then
        2*facePrices centers faceWitness f j*(centers i).1-
          2*facePrices centers faceWitness f j*(faceWitness f).1 else 0)
  · dsimp [faceGradient,mirror]
    simp_rw [faceOwner_reflection,facePrices_reflection,center_reflection,face_reflection,he]
    simp only [mirror]
    calc
      _ = -(∑ j : Fin 3, if faceOwner f (cornerPermutation f j) = i then
          2*facePrices centers faceWitness f (cornerPermutation f j)*(centers i).2-
          2*facePrices centers faceWitness f (cornerPermutation f j)*(faceWitness f).2 else 0) := by
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro j _
        split_ifs <;> ring
      _ = _ := congrArg Neg.neg (corner_sum f (fun j => if faceOwner f j = i then
        2*facePrices centers faceWitness f j*(centers i).2-
          2*facePrices centers faceWitness f j*(faceWitness f).2 else 0))

theorem outerGradient_reflection (b : Fin 15) (i : Fin 23) :
    outerGradient centers boundary (boundaryPermutation b) (reflectedCenter i) =
      mirror (outerGradient centers boundary b i) := by
  have he (a b : Fin 23) : reflectedCenter a = reflectedCenter b ↔ a = b :=
    center_injective.eq_iff
  apply Prod.ext
  · dsimp [outerGradient,mirror]
    simp_rw [boundaryOwner_reflection,outerPrices_reflection,center_reflection,boundary_reflection,he]
    simp only [mirror]
    exact end_sum (fun j => if boundaryOwner b j = i then
        2*outerPrices centers boundary b j*(centers i).1-
          2*outerPrices centers boundary b j*(boundary b).1 else 0)
  · dsimp [outerGradient,mirror]
    simp_rw [boundaryOwner_reflection,outerPrices_reflection,center_reflection,boundary_reflection,he]
    simp only [mirror]
    calc
      _ = -(∑ j : Fin 2, if boundaryOwner b (endPermutation j) = i then
          2*outerPrices centers boundary b (endPermutation j)*(centers i).2-
          2*outerPrices centers boundary b (endPermutation j)*(boundary b).2 else 0) := by
        rw [← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro j _
        split_ifs <;> ring
      _ = _ := congrArg Neg.neg (end_sum (fun j => if boundaryOwner b j = i then
        2*outerPrices centers boundary b j*(centers i).2-
          2*outerPrices centers boundary b j*(boundary b).2 else 0))

theorem gradient_reflection (k : Fin 38) (i : Fin 23) :
    gradient centers faceWitness boundary (columnPermutation k) (reflectedCenter i) =
      mirror (gradient centers faceWitness boundary k i) := by
  fin_cases k
  · exact faceGradient_reflection 0 i
  · exact faceGradient_reflection 1 i
  · exact faceGradient_reflection 2 i
  · exact faceGradient_reflection 3 i
  · exact faceGradient_reflection 4 i
  · exact faceGradient_reflection 5 i
  · exact faceGradient_reflection 6 i
  · exact faceGradient_reflection 7 i
  · exact faceGradient_reflection 8 i
  · exact faceGradient_reflection 9 i
  · exact faceGradient_reflection 10 i
  · exact faceGradient_reflection 11 i
  · exact faceGradient_reflection 12 i
  · exact faceGradient_reflection 13 i
  · exact faceGradient_reflection 14 i
  · exact faceGradient_reflection 15 i
  · exact faceGradient_reflection 16 i
  · exact faceGradient_reflection 17 i
  · exact faceGradient_reflection 18 i
  · exact faceGradient_reflection 19 i
  · exact faceGradient_reflection 20 i
  · exact faceGradient_reflection 21 i
  · exact faceGradient_reflection 22 i
  · exact outerGradient_reflection 0 i
  · exact outerGradient_reflection 1 i
  · exact outerGradient_reflection 2 i
  · exact outerGradient_reflection 3 i
  · exact outerGradient_reflection 4 i
  · exact outerGradient_reflection 5 i
  · exact outerGradient_reflection 6 i
  · exact outerGradient_reflection 7 i
  · exact outerGradient_reflection 8 i
  · exact outerGradient_reflection 9 i
  · exact outerGradient_reflection 10 i
  · exact outerGradient_reflection 11 i
  · exact outerGradient_reflection 12 i
  · exact outerGradient_reflection 13 i
  · exact outerGradient_reflection 14 i

 theorem augmented_reflection (i : Fin 46) (k : Fin 38) :
    augmented centers faceWitness boundary (rowPermutation i) (columnPermutation k) =
      rowSign i*augmented centers faceWitness boundary i k := by
  fin_cases i
  · simpa [augmented,rowPermutation,rowSign,Constraints.flatten,Constraints.sourceCoordinate,mirror,reflectedCenter] using
      congrArg Prod.fst (gradient_reflection k 0)
  · simpa [augmented,rowPermutation,rowSign,Constraints.flatten,Constraints.sourceCoordinate,mirror,reflectedCenter] using
      congrArg Prod.snd (gradient_reflection k 0)
  · simpa [augmented,rowPermutation,rowSign,Constraints.flatten,Constraints.sourceCoordinate,mirror,reflectedCenter] using
      congrArg Prod.fst (gradient_reflection k 1)
  · simpa [augmented,rowPermutation,rowSign,Constraints.flatten,Constraints.sourceCoordinate,mirror,reflectedCenter] using
      congrArg Prod.snd (gradient_reflection k 1)
  · simpa [augmented,rowPermutation,rowSign,Constraints.flatten,Constraints.sourceCoordinate,mirror,reflectedCenter] using
      congrArg Prod.fst (gradient_reflection k 2)
  · simpa [augmented,rowPermutation,rowSign,Constraints.flatten,Constraints.sourceCoordinate,mirror,reflectedCenter] using
      congrArg Prod.fst (gradient_reflection k 3)
  · simpa [augmented,rowPermutation,rowSign,Constraints.flatten,Constraints.sourceCoordinate,mirror,reflectedCenter] using
      congrArg Prod.snd (gradient_reflection k 3)
  · simpa [augmented,rowPermutation,rowSign,Constraints.flatten,Constraints.sourceCoordinate,mirror,reflectedCenter] using
      congrArg Prod.fst (gradient_reflection k 4)
  · simpa [augmented,rowPermutation,rowSign,Constraints.flatten,Constraints.sourceCoordinate,mirror,reflectedCenter] using
      congrArg Prod.snd (gradient_reflection k 4)
  · simpa [augmented,rowPermutation,rowSign,Constraints.flatten,Constraints.sourceCoordinate,mirror,reflectedCenter] using
      congrArg Prod.fst (gradient_reflection k 5)
  · simpa [augmented,rowPermutation,rowSign,Constraints.flatten,Constraints.sourceCoordinate,mirror,reflectedCenter] using
      congrArg Prod.snd (gradient_reflection k 5)
  · simpa [augmented,rowPermutation,rowSign,Constraints.flatten,Constraints.sourceCoordinate,mirror,reflectedCenter] using
      congrArg Prod.fst (gradient_reflection k 6)
  · simpa [augmented,rowPermutation,rowSign,Constraints.flatten,Constraints.sourceCoordinate,mirror,reflectedCenter] using
      congrArg Prod.snd (gradient_reflection k 6)
  · simpa [augmented,rowPermutation,rowSign,Constraints.flatten,Constraints.sourceCoordinate,mirror,reflectedCenter] using
      congrArg Prod.fst (gradient_reflection k 7)
  · simpa [augmented,rowPermutation,rowSign,Constraints.flatten,Constraints.sourceCoordinate,mirror,reflectedCenter] using
      congrArg Prod.snd (gradient_reflection k 7)
  · simpa [augmented,rowPermutation,rowSign,Constraints.flatten,Constraints.sourceCoordinate,mirror,reflectedCenter] using
      congrArg Prod.fst (gradient_reflection k 8)
  · simpa [augmented,rowPermutation,rowSign,Constraints.flatten,Constraints.sourceCoordinate,mirror,reflectedCenter] using
      congrArg Prod.snd (gradient_reflection k 8)
  · simpa [augmented,rowPermutation,rowSign,Constraints.flatten,Constraints.sourceCoordinate,mirror,reflectedCenter] using
      congrArg Prod.fst (gradient_reflection k 9)
  · simpa [augmented,rowPermutation,rowSign,Constraints.flatten,Constraints.sourceCoordinate,mirror,reflectedCenter] using
      congrArg Prod.snd (gradient_reflection k 9)
  · simpa [augmented,rowPermutation,rowSign,Constraints.flatten,Constraints.sourceCoordinate,mirror,reflectedCenter] using
      congrArg Prod.fst (gradient_reflection k 10)
  · simpa [augmented,rowPermutation,rowSign,Constraints.flatten,Constraints.sourceCoordinate,mirror,reflectedCenter] using
      congrArg Prod.snd (gradient_reflection k 10)
  · simpa [augmented,rowPermutation,rowSign,Constraints.flatten,Constraints.sourceCoordinate,mirror,reflectedCenter] using
      congrArg Prod.fst (gradient_reflection k 11)
  · simpa [augmented,rowPermutation,rowSign,Constraints.flatten,Constraints.sourceCoordinate,mirror,reflectedCenter] using
      congrArg Prod.snd (gradient_reflection k 11)
  · simpa [augmented,rowPermutation,rowSign,Constraints.flatten,Constraints.sourceCoordinate,mirror,reflectedCenter] using
      congrArg Prod.fst (gradient_reflection k 12)
  · simpa [augmented,rowPermutation,rowSign,Constraints.flatten,Constraints.sourceCoordinate,mirror,reflectedCenter] using
      congrArg Prod.snd (gradient_reflection k 12)
  · simpa [augmented,rowPermutation,rowSign,Constraints.flatten,Constraints.sourceCoordinate,mirror,reflectedCenter] using
      congrArg Prod.fst (gradient_reflection k 13)
  · simpa [augmented,rowPermutation,rowSign,Constraints.flatten,Constraints.sourceCoordinate,mirror,reflectedCenter] using
      congrArg Prod.snd (gradient_reflection k 13)
  · simpa [augmented,rowPermutation,rowSign,Constraints.flatten,Constraints.sourceCoordinate,mirror,reflectedCenter] using
      congrArg Prod.fst (gradient_reflection k 14)
  · simpa [augmented,rowPermutation,rowSign,Constraints.flatten,Constraints.sourceCoordinate,mirror,reflectedCenter] using
      congrArg Prod.snd (gradient_reflection k 14)
  · simpa [augmented,rowPermutation,rowSign,Constraints.flatten,Constraints.sourceCoordinate,mirror,reflectedCenter] using
      congrArg Prod.fst (gradient_reflection k 15)
  · simpa [augmented,rowPermutation,rowSign,Constraints.flatten,Constraints.sourceCoordinate,mirror,reflectedCenter] using
      congrArg Prod.snd (gradient_reflection k 15)
  · simpa [augmented,rowPermutation,rowSign,Constraints.flatten,Constraints.sourceCoordinate,mirror,reflectedCenter] using
      congrArg Prod.fst (gradient_reflection k 16)
  · simpa [augmented,rowPermutation,rowSign,Constraints.flatten,Constraints.sourceCoordinate,mirror,reflectedCenter] using
      congrArg Prod.snd (gradient_reflection k 16)
  · simpa [augmented,rowPermutation,rowSign,Constraints.flatten,Constraints.sourceCoordinate,mirror,reflectedCenter] using
      congrArg Prod.fst (gradient_reflection k 17)
  · simpa [augmented,rowPermutation,rowSign,Constraints.flatten,Constraints.sourceCoordinate,mirror,reflectedCenter] using
      congrArg Prod.snd (gradient_reflection k 17)
  · simpa [augmented,rowPermutation,rowSign,Constraints.flatten,Constraints.sourceCoordinate,mirror,reflectedCenter] using
      congrArg Prod.fst (gradient_reflection k 18)
  · simpa [augmented,rowPermutation,rowSign,Constraints.flatten,Constraints.sourceCoordinate,mirror,reflectedCenter] using
      congrArg Prod.snd (gradient_reflection k 18)
  · simpa [augmented,rowPermutation,rowSign,Constraints.flatten,Constraints.sourceCoordinate,mirror,reflectedCenter] using
      congrArg Prod.fst (gradient_reflection k 19)
  · simpa [augmented,rowPermutation,rowSign,Constraints.flatten,Constraints.sourceCoordinate,mirror,reflectedCenter] using
      congrArg Prod.snd (gradient_reflection k 19)
  · simpa [augmented,rowPermutation,rowSign,Constraints.flatten,Constraints.sourceCoordinate,mirror,reflectedCenter] using
      congrArg Prod.fst (gradient_reflection k 20)
  · simpa [augmented,rowPermutation,rowSign,Constraints.flatten,Constraints.sourceCoordinate,mirror,reflectedCenter] using
      congrArg Prod.snd (gradient_reflection k 20)
  · simpa [augmented,rowPermutation,rowSign,Constraints.flatten,Constraints.sourceCoordinate,mirror,reflectedCenter] using
      congrArg Prod.fst (gradient_reflection k 21)
  · simpa [augmented,rowPermutation,rowSign,Constraints.flatten,Constraints.sourceCoordinate,mirror,reflectedCenter] using
      congrArg Prod.snd (gradient_reflection k 21)
  · simpa [augmented,rowPermutation,rowSign,Constraints.flatten,Constraints.sourceCoordinate,mirror,reflectedCenter] using
      congrArg Prod.fst (gradient_reflection k 22)
  · simpa [augmented,rowPermutation,rowSign,Constraints.flatten,Constraints.sourceCoordinate,mirror,reflectedCenter] using
      congrArg Prod.snd (gradient_reflection k 22)
  · simp [augmented,rowPermutation,rowSign]

 theorem row_action_mul {n : ℕ} (A : Matrix (Fin 46) (Fin n) ℝ) (i : Fin 46) (k : Fin n) :
    (D*A) i k = rowSign i*A (rowPermutation i) k := by
  classical
  simp [Matrix.mul_apply,D,ite_mul]

 theorem column_action_mul (A : Matrix (Fin 46) (Fin 38) ℝ) (i : Fin 46) (k : Fin 38) :
    (A*P) i k = A i (columnPermutation k) := by
  classical
  simp [Matrix.mul_apply,P,mul_ite]

 theorem matrix_equivariance :
    D*(show Matrix (Fin 46) (Fin 38) ℝ from augmented centers faceWitness boundary) =
      (show Matrix (Fin 46) (Fin 38) ℝ from augmented centers faceWitness boundary)*P := by
  ext i k
  rw [row_action_mul,column_action_mul]
  have h := augmented_reflection (rowPermutation i) k
  simpa only [row_involution,rowSign_permutation] using h.symm

 theorem D_square : D*D = 1 := by
  ext i j
  rw [row_action_mul]
  simp [D,mul_ite,row_involution,rowSign_permutation,rowSign_square,Matrix.one_apply]

 theorem normalization_fixed : rowPermutation 45 = 45 ∧ rowSign 45 = 1 := by
  norm_num [rowPermutation,rowSign]

end
end DiskCovering.N23.Candidate.Reflection
