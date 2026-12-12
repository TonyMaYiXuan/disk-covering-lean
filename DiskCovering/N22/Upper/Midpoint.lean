module

public import DiskCovering.N22.Configuration
public import DiskCovering.Geometry.Rod.MeshCertificate

@[expose] public section

namespace DiskCovering.N22.Upper
open Geometry.Basic (InTriangle blend common_witness_covers disk_contains_barycentric)
noncomputable section

open DiskCovering.N22.Root.Construction

def LocalCovered (c s r : ℝ) (p : Point) : Prop :=
  ∃ i : Fin 6, sqDist p (localCenters c s r i) ≤ r^2

/-- The actual four-way midpoint subdivision, proved for arbitrary triangles. -/
theorem midpoint_subdivision {a b c p : Point} (hp : InTriangle a b c p) :
    InTriangle a (blend (1/2) a b) (blend (1/2) a c) p ∨
    InTriangle (blend (1/2) a b) (blend (1/2) b c) (blend (1/2) a c) p ∨
    InTriangle (blend (1/2) a b) b (blend (1/2) b c) p ∨
    InTriangle (blend (1/2) a c) (blend (1/2) b c) c p := by
  obtain ⟨w,hw,hs,hx,hy⟩ := hp
  have h0 := hw 0
  have h1 := hw 1
  have h2 := hw 2
  simp [Fin.sum_univ_succ] at hs hx hy
  by_cases h : 1/2 ≤ w 0
  · left
    refine ⟨![2*w 0-1,2*w 1,2*w 2], ?_, ?_, ?_, ?_⟩
    · intro i; fin_cases i <;> simp <;> linarith
    · simp [Fin.sum_univ_succ]; linarith
    · simp [Fin.sum_univ_succ,blend]
      linear_combination hx+a.1*hs
    · simp [Fin.sum_univ_succ,blend]
      linear_combination hy+a.2*hs
  · by_cases h' : 1/2 ≤ w 1
    · right; right; left
      refine ⟨![2*w 0,2*w 1-1,2*w 2], ?_, ?_, ?_, ?_⟩
      · intro i; fin_cases i <;> simp <;> linarith
      · simp [Fin.sum_univ_succ]; linarith
      · simp [Fin.sum_univ_succ,blend]
        linear_combination hx+b.1*hs
      · simp [Fin.sum_univ_succ,blend]
        linear_combination hy+b.2*hs
    · by_cases h'' : 1/2 ≤ w 2
      · right; right; right
        refine ⟨![2*w 0,2*w 1,2*w 2-1], ?_, ?_, ?_, ?_⟩
        · intro i; fin_cases i <;> simp <;> linarith
        · simp [Fin.sum_univ_succ]; linarith
        · simp [Fin.sum_univ_succ,blend]
          linear_combination hx+c.1*hs
        · simp [Fin.sum_univ_succ,blend]
          linear_combination hy+c.2*hs
      · right; left
        refine ⟨![1-2*w 2,1-2*w 0,1-2*w 1], ?_, ?_, ?_, ?_⟩
        · intro i; fin_cases i <;> simp <;> linarith
        · simp [Fin.sum_univ_succ]; linarith
        · simp [Fin.sum_univ_succ,blend]
          linear_combination hx-(a.1+b.1+c.1)*hs
        · simp [Fin.sum_univ_succ,blend]
          linear_combination hy-(a.2+b.2+c.2)*hs

theorem triangle_in_disk {a b c p q : Point} {r : ℝ}
    (ha : sqDist a q ≤ r^2) (hb : sqDist b q ≤ r^2) (hc : sqDist c q ≤ r^2)
    (hp : InTriangle a b c p) : sqDist p q ≤ r^2 := by
  obtain ⟨w,hw,hs,hx,hy⟩ := hp
  apply disk_contains_barycentric w ![a,b,c] p q r hw hs hx hy
  intro i
  fin_cases i <;> assumption

/-- These are all twelve equalities from the four-row circumcenter table.
No approximate root evaluation is involved. -/
theorem localFace_witness {c s : ℝ} (hunit : c^2+s^2=1) (r : ℝ)
    (f : Fin 4) (k : Fin 3) :
    sqDist (witness c s r f) (localCenters c s r (localFace f k))=r^2 := by
  have hs : s^2=1-c^2 := by linarith
  have h5 : (5 : Fin 6) = Fin.succ (4 : Fin 5) := rfl
  fin_cases f <;> fin_cases k <;>
    norm_num [localCenters,localFace,witness,a0,a1,b0,b1,mid,sqDist,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
      Matrix.vecHead, Matrix.vecTail, h5] <;>
    ring_nf <;> simp only [hs] <;> ring

theorem localFace_covered {c s : ℝ} (hunit : c^2+s^2=1) (r : ℝ)
    (f : Fin 4) {p : Point}
    (hp : InTriangle (localCenters c s r (localFace f 0))
      (localCenters c s r (localFace f 1))
      (localCenters c s r (localFace f 2)) p) : LocalCovered c s r p := by
  obtain ⟨w,hw,hs,hx,hy⟩ := hp
  have he (k : Fin 3) :
      (![localCenters c s r (localFace f 0),
         localCenters c s r (localFace f 1),
         localCenters c s r (localFace f 2)] k) =
        localCenters c s r (localFace f k) := by fin_cases k <;> rfl
  simp only [he] at hx hy
  obtain ⟨k,_,hk⟩ := common_witness_covers Finset.univ w
    (fun k : Fin 3 => localCenters c s r (localFace f k))
    (witness c s r f) p r (fun k _ => hw k) hs hx hy
    (fun k _ => (localFace_witness hunit r f k).le)
  exact ⟨localFace f k,hk⟩

theorem big_triangle_covered {c s : ℝ} (hunit : c^2+s^2=1) (r : ℝ)
    {p : Point} (hp : InTriangle (0,0) (b0 c r) (b1 c s r) p) :
    LocalCovered c s r p := by
  have ha : blend (1/2) (0,0) (b0 c r)=a0 c r := by
    apply Prod.ext <;> dsimp [blend,b0,a0] <;> ring
  have hb : blend (1/2) (0,0) (b1 c s r)=a1 c s r := by
    apply Prod.ext <;> dsimp [blend,b1,a1] <;> ring
  have hm : blend (1/2) (b0 c r) (b1 c s r)=mid c s r := by
    apply Prod.ext <;> dsimp [blend,b0,b1,mid] <;> ring
  obtain h | h | h | h := midpoint_subdivision hp
  · apply localFace_covered hunit r 0
    rw [ha,hb] at h
    exact h
  · apply localFace_covered hunit r 1
    rw [ha,hb,hm] at h
    exact h
  · apply localFace_covered hunit r 2
    rw [ha,hm] at h
    exact h
  · apply localFace_covered hunit r 3
    rw [hb,hm] at h
    exact h

theorem half_triangle_covered {c s : ℝ} (hunit : c^2+s^2=1) (r : ℝ)
    {p : Point} (hp : InTriangle (0,0) (b0 c r) (mid c s r) p) :
    LocalCovered c s r p := by
  apply big_triangle_covered hunit r
  obtain ⟨w,hw,hs,hx,hy⟩ := hp
  have h0 := hw 0
  have h1 := hw 1
  have h2 := hw 2
  refine ⟨![w 0,w 1+w 2/2,w 2/2], ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> simp <;> positivity
  · simp [Fin.sum_univ_succ] at hs ⊢
    linarith
  · simp [Fin.sum_univ_succ,b0,b1,mid] at hx ⊢
    nlinarith only [hx]
  · simp [Fin.sum_univ_succ,b0,b1,mid] at hy ⊢
    nlinarith only [hy]

end
end DiskCovering.N22.Upper
