module

public import DiskCovering.N30.Lower.Classification.B17Profile.Ten.Tips

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.B17Profile.Ten.SeventeenProfile
open Root (radius_lt_upperRadius upperRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)

open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.N30.Lower.B16.StarFaceGeometry DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree B16Profile.SixteenProfile.Shell
open Outer.SeventeenProfile DiskCovering.N30.Lower.Classification.ShortSeparator DiskCovering.N30.Lower.Classification.ShortCaps DiskCovering.N30.Lower.Classification.BoundaryFacePrices
open scoped BigOperators Classical
noncomputable section

variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)

theorem common_three {a j : Fin D.B} {p : Fin D.m} (hb : D.B=17) (hm : D.m=29) (hU : D.rho<upperRadius)
    (hp : p∈Q D) (ea : VoronoiAdjacent D.center p (O D a)) (ej : VoronoiAdjacent D.center p (O D j)) :
    delta D a j≤3 ∨ 14≤delta D a j := by
  by_cases same : a=j
  · subst j; left; dsimp only [delta]; rw [Fin.coe_sub_iff_le.mpr le_rfl,Nat.sub_self]; omega
  rcases shorter_order D a j same (by omega) with ⟨k,h0,hk,_,e⟩|⟨k,h0,hk,_,e⟩
  · let W : Bridge D a (path D a k):=⟨p,hp,ea.symm,by rwa [e]⟩
    have lim:=(actual_span_bounds D (l:=D.B-k) (by omega) (by omega) ⟨by omega,by omega⟩ (by omega) W hU).2.2 hb (by omega)
    left
    have hv:=congrArg Fin.val e
    have va:=a.isLt; have vj:=j.isLt
    simp only [delta,path,DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_iterate_val,Fin.val_sub,hb] at hv va vj ⊢
    omega
  · let W : Bridge D j (path D j k):=⟨p,hp,ej.symm,by rwa [e]⟩
    have lim:=(actual_span_bounds D (l:=D.B-k) (by omega) (by omega) ⟨by omega,by omega⟩ (by omega) W hU).2.2 hb (by omega)
    right
    have hv:=congrArg Fin.val e
    have va:=a.isLt; have vj:=j.isLt
    simp only [delta,path,DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_iterate_val,Fin.val_sub,hb] at hv va vj ⊢
    omega

def close (k : ℕ) (a b : Fin k) : Prop := (b-a).val≤2 ∨ k-2≤(b-a).val

private theorem nearby {x : Fin D.m} (hx : x∈Q D) (hm : D.m=29) (hb : D.B=17) (hU : D.rho<upperRadius)
    {i j : Fin D.B} (mi : i∈ports D x) (mj : j∈ports D x) : close D.B i j:=by
  have edges {t : Fin D.B} (m : t∈ports D x) : VoronoiAdjacent D.center x (O D t) ∧
      VoronoiAdjacent D.center x (O D (N D t)):=by
    have a:=(Finset.mem_filter.mp m).2
    have c:=boundary_labels D t
    have ne (v : Fin D.B) : x≠O D v:=fun e=>out D v (e ▸ hx)
    exact ⟨original_pair D (ne _) a c.1,original_pair D (ne _) a c.2.1⟩
  have a:=common_three D hb hm hU hx (edges mi).1 (edges mj).2
  have b:=common_three D hb hm hU hx (edges mi).2 (edges mj).1
  have c:=common_three D hb hm hU hx (edges mi).1 (edges mj).1
  have li:=i.isLt; have lj:=j.isLt
  simp only [close,delta,N,DiskCovering.N30.Lower.Geometry.RadialBoundaryGeometry.next_eq_finRotate D.boundary,DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val,Fin.val_sub,hb] at a b c li lj ⊢
  omega

private theorem four_not_close {k : ℕ} (hk : k=17) {i j u v : Fin k}
    (ij : i≠j) (iu : i≠u) (iv : i≠v) (ju : j≠u) (jv : j≠v) (uv : u≠v)
    (a : close k i j) (b : close k i u) (c : close k i v)
    (d : close k j u) (e : close k j v) (f : close k u v) : False := by
  subst k
  have table : ∀ l m n : Fin 17, l≠0 → m≠0 → n≠0 → l≠m → l≠n → m≠n →
      close 17 0 l → close 17 0 m → close 17 0 n → close 17 l m → close 17 l n → close 17 m n → False := by
    unfold close; decide +kernel
  have eq (t s : Fin 17) : (t-i)-(s-i)=t-s:=by abel
  apply table (j-i) (u-i) (v-i)
  · exact sub_ne_zero.mpr ij.symm
  · exact sub_ne_zero.mpr iu.symm
  · exact sub_ne_zero.mpr iv.symm
  · intro h; exact ju (sub_eq_zero.mp (by rw [←eq,h,sub_self]))
  · intro h; exact jv (sub_eq_zero.mp (by rw [←eq,h,sub_self]))
  · intro h; exact uv (sub_eq_zero.mp (by rw [←eq,h,sub_self]))
  all_goals simp only [close,sub_zero,eq] at *; assumption

theorem ports_le_three {x : Fin D.m} (hx : x∈Q D) (hm : D.m=29) (hb : D.B=17) (hU : D.rho<upperRadius) :
    (ports D x).card≤3 := by
  by_contra! many
  obtain ⟨T,sub,num⟩:=Finset.exists_subset_card_eq (by omega : 4≤(ports D x).card)
  obtain ⟨i,j,k,l,ij,ik,il,jk,jl,kl,eq⟩:=Finset.card_eq_four.mp num
  have pi : i∈ports D x:=sub (by rw [eq]; simp)
  have pj : j∈ports D x:=sub (by rw [eq]; simp)
  have pk : k∈ports D x:=sub (by rw [eq]; simp)
  have pl : l∈ports D x:=sub (by rw [eq]; simp)
  have pair:=fun {u v : Fin D.B} (a : u∈ports D x) (b : v∈ports D x)=>nearby D hx hm hb hU a b
  exact four_not_close hb ij ik il jk jl kl (pair pi pj) (pair pi pk) (pair pi pl) (pair pj pk) (pair pj pl) (pair pk pl)

variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))

theorem receipts_le_three (hm : M.diagram.m=29) (hb : M.diagram.B=17) (size : P.size=10) (i : Fin P.size) :
    (receipts M P i).card≤3 := by
  let D:=M.diagram
  have hU:=D.rho_lt.trans radius_lt_upperRadius
  have outer : ears D=0:=by
    obtain ⟨T,h⟩:=Outer.SeventeenProfile.classified M hm hb
    have eq:=T.size_eq_shell_card.trans P.size_eq_shell_card.symm
    rcases h with h|h
    · have n:=h.1; omega
    · exact h.2.2.1
  let v:=P.vertex i
  have sub : receipts M P i⊆(ports D v).image (face D):=by
    intro f hf
    obtain ⟨vf,s⟩:=Finset.mem_inter.mp hf
    obtain ⟨j,a|a⟩:=bundle D (mixed_span_seventeen D hb (by dsimp only [D]; omega) hU) s
    · exact Finset.mem_image.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,a.symm ▸ (mem_star _ _).mp vf⟩,a⟩
    · exact False.elim (Finset.notMem_empty _ ((Finset.card_eq_zero.mp outer) ▸ ((pure_iff D _).mp a.pure)))
  exact (Finset.card_le_card sub).trans (Finset.card_image_le.trans
    (ports_le_three D (originalBlock_subset M.root (Finset.mem_inter.mp (P.vertex_mem i)).1) hm hb hU))

end
end DiskCovering.N30.Lower.Classification.B17Profile.Ten.SeventeenProfile
