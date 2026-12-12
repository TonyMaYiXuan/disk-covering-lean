module

public import DiskCovering.N30.Lower.Classification.B16Profile.ShellPrice

@[expose] public section

namespace DiskCovering.N30.Lower.Classification.B16Profile.SixteenProfile.Shell
open Root (upperRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)

open DiskCovering.Geometry.UnitDiskVoronoi B17Profile.SeventeenProfile B17Profile.Outer.SeventeenProfile DiskCovering.N30.Lower.Classification.BoundaryFacePrices
open DiskCovering.N30.Lower.Classification.ShortSeparator DiskCovering.N30.Lower.Classification.ShortCaps
open scoped Classical
noncomputable section
variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)

def ports (x : Fin D.m) := Finset.univ.filter (fun i : Fin D.B=>x∈(face D i).val)

private theorem two_steps {i j : Fin D.B} {x : Fin D.m} (hx : x∈Q D)
    (hn : D.m=29) (hb : D.B=16) (hU : D.rho<upperRadius)
    (ai : VoronoiAdjacent D.center x (O D i)) (aj : VoronoiAdjacent D.center x (O D j)) :
    delta D i j≤2 ∨ 14≤delta D i j := by
  have span:=common_three D hb (by omega) hU hx ai aj
  have no {a b : Fin D.B} (A : VoronoiAdjacent D.center x (O D a))
      (B : VoronoiAdjacent D.center x (O D b)) (eq : path D a 3=b) : False := by
    let P : Bridge D a (path D a 3):=⟨x,hx,A.symm,by rw [eq]; exact B⟩
    exact (ShortCaps.MaxPrice.physical D P hb (by omega) hU).1 hn
  by_contra! bad
  have choices : delta D i j=3 ∨ delta D i j=13:=by omega
  rcases choices with at3|at13
  · exact no ai aj (at3 ▸ path_delta D i j)
  · have e : path D j 3=i:=by
      apply Fin.ext
      have a:=i.isLt
      have b:=j.isLt
      simp only [delta,path,DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_iterate_val,Fin.val_sub,hb] at at13 a b ⊢
      omega
    exact no aj ai e

private theorem consecutive_ports {i j : Fin D.B} {x : Fin D.m} (hx : x∈Q D)
    (hn : D.m=29) (hb : D.B=16) (hU : D.rho<upperRadius) (ai : i∈ports D x) (aj : j∈ports D x) :
    delta D i j≤1 ∨ delta D i j=15 := by
  have edges {t : Fin D.B} (ht : t∈ports D x) : VoronoiAdjacent D.center x (O D t) ∧
      VoronoiAdjacent D.center x (O D (N D t)) := by
    have h:=(Finset.mem_filter.mp ht).2
    have pair:=boundary_labels D t
    have ne (k : Fin D.B) : x≠O D k:=fun e=>out D k (e ▸ hx)
    exact ⟨original_pair D (ne _) h pair.1,original_pair D (ne _) h pair.2.1⟩
  have first:=two_steps D hx hn hb hU (edges ai).1 (edges aj).2
  have last:=two_steps D hx hn hb hU (edges ai).2 (edges aj).1
  have mid:=two_steps D hx hn hb hU (edges ai).1 (edges aj).1
  have a:=i.isLt
  have b:=j.isLt
  simp only [delta,N,DiskCovering.N30.Lower.Geometry.RadialBoundaryGeometry.next_eq_finRotate D.boundary,DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val,Fin.val_sub,hb] at a b first last mid ⊢
  omega

/-- A site can receive at most two original boundary-edge faces in the 29/16
layer. The two starts are consecutive in the original sixteen-owner ring. -/
theorem ports_le_two {x : Fin D.m} (hx : x∈Q D) (hn : D.m=29) (hb : D.B=16) (hU : D.rho<upperRadius) :
    (ports D x).card≤2 := by
  by_contra! many
  obtain ⟨T,sub,ct⟩:=Finset.exists_subset_card_eq (show 3≤(ports D x).card by omega)
  obtain ⟨i,j,k,ij,ik,jk,eq⟩:=Finset.card_eq_three.mp ct
  have pi : i∈ports D x:=sub (by rw [eq]; simp)
  have pj : j∈ports D x:=sub (by rw [eq]; simp)
  have pk : k∈ports D x:=sub (by rw [eq]; simp)
  have a:=consecutive_ports D hx hn hb hU pi pj
  have b:=consecutive_ports D hx hn hb hU pi pk
  have c:=consecutive_ports D hx hn hb hU pj pk
  have split : ∀ (u v w : Fin 16), u≠v → u≠w → v≠w →
      ((v-u).val≤1 ∨ (v-u).val=15) → ((w-u).val≤1 ∨ (w-u).val=15) →
      ((w-v).val≤1 ∨ (w-v).val=15) → False := by decide +kernel
  let I:=Fin.cast hb
  apply split (I i) (I j) (I k)
  · exact fun h=>ij (Fin.ext (congrArg (Fin.val : Fin 16 → ℕ) h))
  · exact fun h=>ik (Fin.ext (congrArg (Fin.val : Fin 16 → ℕ) h))
  · exact fun h=>jk (Fin.ext (congrArg (Fin.val : Fin 16 → ℕ) h))
  all_goals simp only [I,Fin.val_sub,Fin.val_cast,delta,hb] at a b c ⊢
  all_goals assumption

end
end DiskCovering.N30.Lower.Classification.B16Profile.SixteenProfile.Shell
