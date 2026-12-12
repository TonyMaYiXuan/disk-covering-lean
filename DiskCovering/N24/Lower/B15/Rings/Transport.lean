module

public import DiskCovering.N24.Lower.B15.Rings.Dispatch

@[expose] public section

namespace DiskCovering.N24.Lower.B15.Rings
open DiskCovering.N24.Lower.Minimality (comparisonRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (sqNorm)
open B14.CentralWire

def renamed (m : Move) (f : ℕ) :=
  faceCode (m.site (first f)) (m.site (middle f)) (m.site (last f))

def transfers (source target : List ℕ) (m : Move) :=
  target.all fun f=>decide (faceCode (first f) (middle f) (last f)=f) && source.contains (renamed m f)

theorem original_order {V : Type*} [DecidableEq V] (site : Fin 24→V) (a b c : Fin 24) :
    ({site (first (faceCode a b c)),site (middle (faceCode a b c)),site (last (faceCode a b c))}:Finset V)
      ={site a,site b,site c} := by
  have id (x y z : Fin 24) :
      first (DiskCovering.N24.Lower.B14.tripleCode x y z)=x ∧ middle (DiskCovering.N24.Lower.B14.tripleCode x y z)=y ∧ last (DiskCovering.N24.Lower.B14.tripleCode x y z)=z := by
    have hx:=x.isLt
    have hy:=y.isLt
    have hz:=z.isLt
    unfold first middle last label24 DiskCovering.N24.Lower.B14.tripleCode
    exact ⟨Fin.ext (by dsimp;omega),Fin.ext (by dsimp;omega),Fin.ext (by dsimp;omega)⟩
  let t:=sorted a b c
  have key : DiskCovering.N24.Lower.B14.tripleCode t.1 t.2.1 t.2.2=faceCode a b c := sorted_code _ _ _
  rw [←key,(id ..).1,(id ..).2.1,(id ..).2.2]
  exact sorted_set site _ _ _

noncomputable section
variable {R : ℝ} {D : RadialStrictVoronoiCover 24 R} {hb : D.B=15}
variable {source target : List ℕ} (P : Placed D hb source) (m : Move)

theorem transported (ok : transfers source target m=true) :
    ∃ Q : Placed D hb target,Q.site=P.site ∘ m.site := by
  obtain ⟨cut,rev,h⟩ := P.move_owner m
  refine ⟨⟨P.site ∘ m.site,cut,rev,h,?_⟩,rfl⟩
  intro a b c member
  let x:=faceCode a b c
  have z:=List.all_eq_true.mp ok x member
  obtain ⟨_,edge⟩:=Bool.and_eq_true_iff.mp z
  obtain ⟨f,fa,fb,fc⟩:=P.faces (m.site (first x)) (m.site (middle x)) (m.site (last x))
    (List.contains_iff_mem.mp edge)
  let site:=P.site ∘ m.site
  have all : ({site (first x),site (middle x),site (last x)}:Finset (Fin D.m)) ⊆ f.val := by
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with h | h | h
    · exact h.symm ▸ fa
    · exact h.symm ▸ fb
    · exact h.symm ▸ fc
  rw [show ({site (first x),site (middle x),site (last x)}:Finset (Fin D.m))=
    {site a,site b,site c} from original_order site a b c] at all
  change ∃ f : D.Face, site a ∈ f.val ∧ site b ∈ f.val ∧ site c ∈ f.val
  exact ⟨f, all (Finset.mem_insert_self _ _),
    all (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)),
    all (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))⟩

theorem origin_fixed : m.site 23=23 := by simp [Move.site]

theorem matched_residual (j : Fin 2463) (ok : transfers source (Targets.index j).faces m=true)
    (hu : D.rho≤comparisonRadius) (below : D.rho<radius)
    (deep : sqNorm (D.center (P.site 23))≤D.rho^2) :
    ((Targets.index j).kind=2 ∧ (Targets.index j).index<36) ∨
      ((Targets.index j).kind=3 ∧ (Targets.index j).index<54) := by
  obtain ⟨Q,eq⟩:=transported P m ok
  apply Targets.residual j Q hu below
  rw [eq]
  simpa only [Function.comp_apply,origin_fixed] using deep

end
end DiskCovering.N24.Lower.B15.Rings
