module

public import DiskCovering.N26.Lower.Candidate.Contacts

@[expose] public section

namespace DiskCovering.N26.Lower.Candidate
open DiskCovering.N26.Root (centersAt anchorsAt)
open Geometry.Basic (circumcenter cross dot sqNorm sqNorm_pos vsub)
open Geometry.Rod (orient)
open Exact.Interval
noncomputable section

private theorem pair_signs : ∀ j,
    let a := 26+(anchorOfPair j).val
    let b := (ownersOfPair j 0).val
    let c := (ownersOfPair j 1).val
    (Upper.pos 42 a b = true ∧ Upper.pos 42 c a = true) ∨
    (Upper.pos 42 b a = true ∧ Upper.pos 42 a c = true) := by decide +kernel

private theorem cross_from_origin {x : Root.Variables} (hx : x ∈ Root.box)
    {j : Anchor} {i : Center} :
    (Upper.pos 42 (26+j.val) i.val = true → 0 < cross (anchorsAt x j) (centersAt x i)) ∧
    (Upper.pos 42 i.val (26+j.val) = true → cross (anchorsAt x j) (centersAt x i) < 0) := by
  constructor <;> intro h <;> have hh := Upper.pos_sound hx h <;>
    simp only [Upper.vertex_origin, Upper.vertex_anchor, Upper.vertex_center, orient,
      vsub, sub_zero] at hh <;> dsimp only [cross] at hh ⊢ <;> linarith

private theorem physical_pair_signs (x : Root.Variables) (hx : x ∈ Root.box) (j : Fin 16) :
    let a := cross (anchorsAt x (anchorOfPair j)) (centersAt x (ownersOfPair j 0))
    let b := cross (anchorsAt x (anchorOfPair j)) (centersAt x (ownersOfPair j 1))
    (0 < a ∧ b < 0) ∨ (a < 0 ∧ 0 < b) := by
  have h0 := cross_from_origin (j := anchorOfPair j) (i := ownersOfPair j 0) hx
  have h1 := cross_from_origin (j := anchorOfPair j) (i := ownersOfPair j 1) hx
  rcases pair_signs j with ⟨h₀,h₁⟩ | ⟨h₀,h₁⟩
  · exact Or.inl ⟨h0.1 h₀,h1.2 h₁⟩
  · exact Or.inr ⟨h0.2 h₀,h1.1 h₁⟩

theorem pair_transverse_actual (x : Root.Variables) (hx : x ∈ Root.box) (j : Fin 16) :
    PairTransverse x j := by
  rcases physical_pair_signs x hx j with ⟨a,b⟩ | ⟨a,b⟩ <;>
    unfold PairTransverse <;> linarith

theorem pair_shares_positive (x : Root.Variables) (hx : x ∈ Root.box)
    (j : Fin 16) (k : Fin 2) : 0 < pairShares x j k := by
  let a := cross (anchorsAt x (anchorOfPair j)) (centersAt x (ownersOfPair j 0))
  let b := cross (anchorsAt x (anchorOfPair j)) (centersAt x (ownersOfPair j 1))
  have hd : a-b ≠ 0 := pair_transverse_actual x hx j
  have hsecond : 1 - -b/(a-b) = a/(a-b) := by field_simp [hd]; ring
  have h := physical_pair_signs x hx j
  change (0 < a ∧ b < 0) ∨ (a < 0 ∧ 0 < b) at h
  fin_cases k
  · change 0 < -b/(a-b)
    rcases h with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · exact div_pos (by linarith) (by linarith)
    · exact div_pos_of_neg_of_neg (by linarith) (by linarith)
  · change 0 < 1 - -b/(a-b)
    rw [hsecond]
    rcases h with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · exact div_pos ha (by linarith)
    · exact div_pos_of_neg_of_neg ha (by linarith)

def cornerDot (a b c : Nat) : Bounds :=
  let A := Upper.vertexBounds a
  let B := Upper.vertexBounds b
  let C := Upper.vertexBounds c
  addBounds (mulBounds (subBounds B.1 A.1) (subBounds C.1 A.1))
    (mulBounds (subBounds B.2 A.2) (subBounds C.2 A.2))

private theorem corners_checked : ∀ j,
    let a := (ownersOfTriple j 0).val
    let b := (ownersOfTriple j 1).val
    let c := (ownersOfTriple j 2).val
    0 < (cornerDot a b c).lo ∧ 0 < (cornerDot b a c).lo ∧ 0 < (cornerDot c a b).lo :=
  by decide +kernel

private theorem corner_sound (x : Root.Variables) (hx : x ∈ Root.box) (a b c : Center)
    (h : 0 < (cornerDot a.val b.val c.val).lo) :
    0 < dot (vsub (centersAt x b) (centersAt x a)) (vsub (centersAt x c) (centersAt x a)) := by
  have ha := (Upper.enclose x hx).2 a.val
  have hb := (Upper.enclose x hx).2 b.val
  have hc := (Upper.enclose x hx).2 c.val
  simp only [Upper.vertex_center] at ha hb hc
  have hh := addBounds_contains
    (mulBounds_contains (subBounds_contains hb.1 ha.1) (subBounds_contains hc.1 ha.1))
    (mulBounds_contains (subBounds_contains hb.2 ha.2) (subBounds_contains hc.2 ha.2))
  exact lt_of_lt_of_le (show (0:ℝ) < ((cornerDot a.val b.val c.val).lo:ℝ) by exact_mod_cast h) hh.1

/-- Signs of all three barycentric weights of the circumcenter follow from
    the three acute original angles; the squared signed area is the denominator. -/
private theorem acute_shares (a b c : Point) (h : cross (vsub b a) (vsub c a) ≠ 0)
    (hA : 0 < dot (vsub b a) (vsub c a))
    (hB : 0 < dot (vsub a b) (vsub c b))
    (hC : 0 < dot (vsub a c) (vsub b c)) :
    let u := vsub b a
    let v := vsub c a
    let q := vsub (circumcenter a b c) a
    let b₁ := cross q v / cross u v
    let b₂ := cross u q / cross u v
    0 < 1-b₁-b₂ ∧ 0 < b₁ ∧ 0 < b₂ := by
  let D := cross (vsub b a) (vsub c a)
  let b₁ := cross (vsub (circumcenter a b c) a) (vsub c a) / D
  let b₂ := cross (vsub b a) (vsub (circumcenter a b c) a) / D
  have hden : 0 < 2*D^2 := mul_pos (by norm_num) (sq_pos_of_ne_zero h)
  have form :
      (2*D^2)*(1-b₁-b₂) = sqDist b c * dot (vsub b a) (vsub c a) ∧
      (2*D^2)*b₁ = sqDist c a * dot (vsub a b) (vsub c b) ∧
      (2*D^2)*b₂ = sqDist b a * dot (vsub a c) (vsub b c) := by
    have second : (2*D^2)*b₁ = sqDist c a * dot (vsub a b) (vsub c b) := by
      dsimp [D,b₁,circumcenter,cross,vsub,sqNorm,dot,sqDist] at h ⊢
      field_simp [h]
      ring
    have third : (2*D^2)*b₂ = sqDist b a * dot (vsub a c) (vsub b c) := by
      dsimp [D,b₂,circumcenter,cross,vsub,sqNorm,dot,sqDist] at h ⊢
      field_simp [h]
      ring
    have total : 2*D^2 = sqDist b c * dot (vsub b a) (vsub c a) +
        sqDist c a * dot (vsub a b) (vsub c b) + sqDist b a * dot (vsub a c) (vsub b c) := by
      dsimp [D,cross,vsub,sqNorm,dot,sqDist]
      ring
    refine ⟨?_,second,third⟩
    calc
      _ = 2*D^2 - (2*D^2)*b₁ - (2*D^2)*b₂ := by ring
      _ = _ := by rw [second,third,total]; ring
  have positive (u v : Point) (huv : u ≠ v) : 0 < sqDist u v := by
    apply sqNorm_pos (vsub u v)
    intro eq
    apply huv
    exact Prod.ext (sub_eq_zero.mp (congrArg Prod.fst eq)) (sub_eq_zero.mp (congrArg Prod.snd eq))
  have ab : b ≠ a := by rintro rfl; simp [vsub,dot] at hA
  have ca : c ≠ a := by rintro rfl; simp [vsub,dot] at hA
  have bc : b ≠ c := by rintro rfl; simp [vsub,dot] at hB
  change 0 < 1-b₁-b₂ ∧ 0 < b₁ ∧ 0 < b₂
  exact ⟨pos_of_mul_pos_right (form.1.symm ▸ mul_pos (positive _ _ bc) hA) hden.le,
    pos_of_mul_pos_right (form.2.1.symm ▸ mul_pos (positive _ _ ca) hB) hden.le,
    pos_of_mul_pos_right (form.2.2.symm ▸ mul_pos (positive _ _ ab) hC) hden.le⟩

theorem triple_shares_positive (x : Root.Variables) (hx : x ∈ Root.box)
    (j : Interior) (k : Fin 3) : 0 < tripleShares x j k := by
  have h := corners_checked j
  have a := acute_shares (tripleCenters x j 0) (tripleCenters x j 1) (tripleCenters x j 2)
    (triple_nondegenerate x hx j) (corner_sound x hx _ _ _ h.1)
    (corner_sound x hx _ _ _ h.2.1) (corner_sound x hx _ _ _ h.2.2)
  fin_cases k
  · exact a.1
  · exact a.2.1
  · exact a.2.2

end
end DiskCovering.N26.Lower.Candidate
