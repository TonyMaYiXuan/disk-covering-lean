module

public import DiskCovering.Geometry.Circle.EmptyQuadrilateral
public import DiskCovering.Geometry.CentralPatch.CompactStarEnclosure

@[expose] public section

/-! Closed quadrilateral regions, their common diagonal kernel, and exact
strict membership away from the four vertices and all side lines. -/
namespace DiskCovering.Geometry.Circle.QuadrilateralRegion
open DiskCovering.Geometry.Rod (orient triangle_of_halfplanes)
open DiskCovering.Geometry.Basic (InTriangle blend cross vsub)
open DiskCovering.Geometry.Circle.EmptyQuadrilateral
noncomputable section
open scoped Classical

private theorem orient_blend (a b p q : Point) (t : ℝ) :
    orient a b (blend t p q)=t*orient a b p+(1-t)*orient a b q := by
  dsimp [orient,cross,vsub,blend]; ring

theorem triangle_blend {a b c p q : Point} {t : ℝ}
    (harea : 0<orient a b c) (hp : InTriangle a b c p)
    (hq : InTriangle a b c q) (ht : 0≤t) (ht1 : t≤1) :
    InTriangle a b c (blend t p q) := by
  have hp' := (Rod.InTriangle.halfplanes (hp := hp)) harea
  have hq' := (Rod.InTriangle.halfplanes (hp := hq)) harea
  have h1 : 0≤1-t := sub_nonneg.mpr ht1
  apply triangle_of_halfplanes harea
  · rw [orient_blend]
    exact add_nonneg (mul_nonneg ht hp'.1) (mul_nonneg h1 hq'.1)
  · rw [orient_blend]
    exact add_nonneg (mul_nonneg ht hp'.2.1) (mul_nonneg h1 hq'.2.1)
  · rw [orient_blend]
    exact add_nonneg (mul_nonneg ht hp'.2.2) (mul_nonneg h1 hq'.2.2)

theorem triangle_edge {a b c : Point} {t : ℝ} (ht : 0≤t) (ht1 : t≤1) :
    InTriangle a b c (blend t a b) := by
  refine ⟨![t,1-t,0],?_,?_,?_,?_⟩
  · intro i; fin_cases i <;> simp <;> linarith
  · simp [Fin.sum_univ_succ]
  · simp [Fin.sum_univ_succ,blend]
  · simp [Fin.sum_univ_succ,blend]

theorem midpoint_both (a b c d : Point) :
    InTriangle a b c (blend (1/2) a c) ∧
      InTriangle a c d (blend (1/2) a c) := by
  constructor
  · refine ⟨![(1/2:ℝ),0,1/2],?_,?_,?_,?_⟩
    · intro i; fin_cases i <;> norm_num
    · norm_num [Fin.sum_univ_succ]
    · simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,Matrix.cons_val_zero,
        Matrix.cons_val_succ,add_zero,blend]
      ring
    · simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,Matrix.cons_val_zero,
        Matrix.cons_val_succ,add_zero,blend]
      ring
  · exact triangle_edge (by norm_num) (by norm_num)

theorem kernel {a b c d : Point} (habc : 0<orient a b c)
    (hacd : 0<orient a c d) :
    ∀p∈region a b c d, ∀t : ℝ, 0≤t → t≤1 →
      blend t p (blend (1/2) a c)∈region a b c d := by
  intro p hp t ht ht1
  rcases hp with hp | hp
  · exact Or.inl (triangle_blend habc hp (midpoint_both a b c d).1 ht ht1)
  · exact Or.inr (triangle_blend hacd hp (midpoint_both a b c d).2 ht ht1)

def edges {α : Type*} [DecidableEq α] (a b c d : α) : Finset (Sym2 α) :=
  {s(a,b),s(b,c),s(c,d),s(d,a)}

@[simp] theorem edges_reverse {α : Type*} [DecidableEq α] (a b c d : α) :
    edges a d c b=edges a b c d := by
  unfold edges
  rw [show s(a,d)=s(d,a) from Sym2.eq_swap,
    show s(d,c)=s(c,d) from Sym2.eq_swap,
    show s(c,b)=s(b,c) from Sym2.eq_swap,
    show s(b,a)=s(a,b) from Sym2.eq_swap]
  ext e
  simp only [Finset.mem_insert,Finset.mem_singleton]
  tauto

@[simp] theorem edges_rotate {α : Type*} [DecidableEq α] (a b c d : α) :
    edges b c d a=edges a b c d := by
  ext e
  simp only [edges,Finset.mem_insert,Finset.mem_singleton]
  tauto


theorem edge_mem_region {a b c d u v : Point} {t : ℝ}
    (he : s(u,v)∈edges a b c d) (ht : 0≤t) (ht1 : t≤1) :
    blend t u v∈region a b c d := by
  have hrev (x y : Point) : blend t y x=blend (1-t) x y := by
    apply Prod.ext <;> dsimp [blend] <;> ring
  have hbca : InTriangle a b c (blend t b c) :=
    Rod.MeshCertificate.triangle_cycle.mpr (triangle_edge ht ht1)
  have hcd : InTriangle a c d (blend t c d) :=
    Rod.MeshCertificate.triangle_cycle.mpr (triangle_edge ht ht1)
  have hda : InTriangle a c d (blend t d a) :=
    Rod.MeshCertificate.triangle_cycle.mp (triangle_edge ht ht1)
  simp only [edges,Finset.mem_insert,Finset.mem_singleton,Sym2.eq_iff] at he
  rcases he with h | h | h | h
  all_goals rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact Or.inl (triangle_edge ht ht1)
  · rw [hrev]; exact Or.inl (triangle_edge (by linarith) (by linarith))
  · exact Or.inl hbca
  · rw [hrev]
    exact Or.inl (Rod.MeshCertificate.triangle_cycle.mpr
      (triangle_edge (by linarith) (by linarith)))
  · exact Or.inr hcd
  · rw [hrev]
    exact Or.inr (Rod.MeshCertificate.triangle_cycle.mpr
      (triangle_edge (by linarith) (by linarith)))
  · exact Or.inr hda
  · rw [hrev]
    exact Or.inr (Rod.MeshCertificate.triangle_cycle.mp
      (triangle_edge (by linarith) (by linarith)))

theorem strict_of_region {a b c d p : Point}
    (habc : 0<orient a b c) (hacd : 0<orient a c d)
    (hp : p∈region a b c d)
    (hab : orient a b p≠0) (hbc : orient b c p≠0)
    (hcd : orient c d p≠0) (hda : orient d a p≠0)
    (hac : orient a c p≠0) : p∈strictRegion a b c d := by
  rcases hp with hp | hp
  · have hh := (Rod.InTriangle.halfplanes (hp := hp)) habc
    have hca : orient c a p≠0 := by
      have he : orient c a p= -orient a c p := by
        dsimp [orient,cross,vsub]; ring
      simpa only [he,neg_ne_zero] using hac
    exact Or.inl ⟨lt_of_le_of_ne hh.1 hab.symm,
      lt_of_le_of_ne hh.2.1 hbc.symm,lt_of_le_of_ne hh.2.2 hca.symm⟩
  · have hh := (Rod.InTriangle.halfplanes (hp := hp)) hacd
    exact Or.inr ⟨lt_of_le_of_ne hh.1 hac.symm,
      lt_of_le_of_ne hh.2.1 hcd.symm,lt_of_le_of_ne hh.2.2 hda.symm⟩

end
end DiskCovering.Geometry.Circle.QuadrilateralRegion
