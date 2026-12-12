module

public import DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineBand

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineCoreCells
open DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineFan DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineBand DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.EighteenFan.Dominant.Triangle
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
open scoped Classical
noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
variable (hk : P.size=9) (T : Marking M P hk 3 3)
local notation "D" => M.diagram
abbrev S (j : Fin 9) := Classification.TwoFanTours.vertex P hk T.base j

private theorem deep_ne_shell (a : Fin 3) (j : Fin 9) : T.site a≠S M P hk T j:=by
  intro eq
  have deep:=T.site_deep a
  exact (Finset.mem_sdiff.mp deep).2 (eq.symm ▸ (Finset.mem_inter.mp (P.vertex_mem _)).2)

theorem rim (j : Fin 9) : paid M (S M P hk T j) (S M P hk T (finRotate 9 j)) (T.site (paint 3 3 j)):=by
  refine ⟨⟨P.insideFace (Classification.TwoFanTours.index hk T.base j),T.rim j,?_⟩⟩
  change (P.vertex (Classification.TwoFanTours.index hk T.base j),P.vertex (Classification.TwoFanTours.index hk T.base (finRotate 9 j)))∈_
  rw [Classification.TwoFanTours.index_next]
  exact P.inside_edge _

theorem seam (a : Fin 3) :
    paid M (S M P hk T (port 3 3 a)) (T.site (finRotate 3 a)) (T.site a):=by
  let j:=port 3 3 a
  have nj : paint 3 3 j=finRotate 3 a:=by fin_cases a <;> decide
  have sn : a≠finRotate 3 a:=by
    have h : ∀u : Fin 3,u≠finRotate 3 u:=by decide
    exact h a
  obtain ⟨g,gl⟩:=T.junction a
  obtain ⟨F⟩:=rim M P hk T j
  have src : F.face.val={S M P hk T j,S M P hk T (finRotate 9 j),T.site (finRotate 3 a)}:=
    F.labels.trans (by rw [nj])
  have h:=F.oriented
  have tail:=(turn D h (by rw [F.labels];simp)
    (deep_ne_shell M P hk T (paint 3 3 j) j) (deep_ne_shell M P hk T (paint 3 3 j) _)).2
  have tail':=(by rw [nj] : (T.site (paint 3 3 j),S M P hk T j)=(T.site (finRotate 3 a),S M P hk T j)) ▸ tail
  have ne : F.face≠g:=by
    intro eq
    have v : T.site a∈F.face.val:=by rw [eq,gl];simp
    rw [src] at v
    simp only [Finset.mem_insert,Finset.mem_singleton] at v
    rcases v with hv|hv|hv
    · exact deep_ne_shell M P hk T _ _ hv
    · exact deep_ne_shell M P hk T _ _ hv
    · exact T.site_injective.ne sn hv
  refine ⟨⟨g,by rw [gl];ext z;simp [S,or_comm,or_left_comm],?_⟩⟩
  exact opposite D ne tail' (by rw [gl];simp) (by rw [gl];simp [S])

theorem center : paid M (T.site 0) (T.site 1) (T.site 2):=by
  obtain ⟨J⟩:=seam M P hk T 0
  obtain ⟨g,gl⟩:=T.center
  have step : finRotate 3 0=1:=by decide
  have js : J.face.val={S M P hk T (port 3 3 0),T.site 1,T.site 0}:=J.labels.trans (by rw [step])
  have line:=J.oriented
  have line':=(by rw [step] : (S M P hk T (port 3 3 0),T.site (finRotate 3 0))=(S M P hk T (port 3 3 0),T.site 1)) ▸ line
  have rev:=(turn D line' (by rw [js];simp)
    (deep_ne_shell M P hk T 0 _) (T.site_injective.ne (by decide : (0:Fin 3)≠1))).1
  have off : J.face≠g:=by
    intro eq
    have v : S M P hk T (port 3 3 0)∈g.val:=by rw [←eq,js];simp
    rw [gl] at v
    simp only [Finset.mem_insert,Finset.mem_singleton] at v
    rcases v with v|v|v <;> exact deep_ne_shell M P hk T _ _ v.symm
  exact ⟨⟨g,gl,opposite D off rev (by rw [gl];simp) (by rw [gl];simp)⟩⟩

end
end DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineCoreCells
