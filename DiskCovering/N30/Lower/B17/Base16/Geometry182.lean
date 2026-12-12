module

public import DiskCovering.N30.Lower.B17.Base16.Geometry181
public import DiskCovering.N30.Lower.B17.Base16.OriginalText

@[expose] public section
section
namespace DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Inside
open Root (radius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.ShortCaps Classification.ShortSeparator DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double Double.Source
open DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles DiskCovering.Geometry.Rod.FiniteDirectedCycles
open scoped Classical
noncomputable section

variable {n : ℕ} {D : RadialStrictVoronoiCover n radius} {a : Fin D.B} {x : Fin D.m} (R : Ring D a x)

private theorem not_back (s : Fin R.K) : following R (following R s)≠s:=by
  intro eq
  have h:=congrArg Fin.val eq
  change (finRotate R.K (finRotate R.K s)).val=s.val at h
  simp only [finRotate_val] at h
  have k:=R.size
  have t:=s.isLt
  by_cases it : s.val+1<R.K
  · rw [Nat.mod_eq_of_lt it] at h
    by_cases b : s.val+1+1<R.K
    · rw [Nat.mod_eq_of_lt b] at h;omega
    · rw [show s.val+1+1=R.K by omega,Nat.mod_self] at h;omega
  · rw [show s.val+1=R.K by omega,Nat.mod_self,zero_add,Nat.mod_eq_of_lt (by omega)] at h
    omega

theorem only_flank (s : Fin R.K) (f : D.Face) (inc : f∈collarSet R) (left : R.shell s∈f.val)
    (right : R.shell (following R s)∈f.val) : f=tipFace R s:=by
  obtain ⟨q,_,rfl⟩:=Finset.mem_image.mp inc
  rcases q with ⟨i,j⟩|i
  · change R.shell s∈(fanFace R i j).val at left
    change R.shell (following R s)∈(fanFace R i j).val at right
    rw [fan_tags,Finset.mem_insert,Finset.mem_insert,Finset.mem_singleton] at left right
    have same (k : Fin R.K) (h : R.shell k=ownAt D (R.base i) j.val ∨
        R.shell k=ownAt D (R.base i) (j.val+1) ∨ R.shell k=R.shell i) : R.shell k=R.shell i:=
      (h.resolve_left (off_owner R k _)).resolve_left (off_owner R k _)
    exact (distinct_next R s ((same s left).trans (same _ right).symm)).elim
  · change R.shell s∈(tipFace R i).val at left
    change R.shell (following R s)∈(tipFace R i).val at right
    rw [tip_tags,Finset.mem_insert,Finset.mem_insert,Finset.mem_singleton] at left right
    by_cases eq : i=s
    · subst i;rfl
    have si : s=following R i:=R.shell.injective ((left.resolve_left (fun e=>eq (R.shell.injective e).symm)).resolve_right (off_owner R s _))
    have ti : following R s=i:=by
      rcases right with e|e|e
      · exact R.shell.injective e
      · exact (eq ((finRotate R.K).injective (R.shell.injective e)).symm).elim
      · exact (off_owner R _ _ e).elim
    exact (not_back R s (by rw [ti,←si])).elim

theorem inner_edge (s : Fin R.K) : ∃(g : D.Face) (y : Fin D.m),g∉collarSet R ∧
    Mark D false g (R.shell s) (R.shell (following R s)) y:=by
  let f:=tipFace R s
  let u:=R.shell s
  let v:=R.shell (following R s)
  have uf : u∈f.val:=by rw [tip_tags];simp [u]
  have vf : v∈f.val:=by rw [tip_tags];simp [v]
  have uv : u≠v:=distinct_next R s
  obtain ⟨g,ne,ug,vg⟩:=interior_edge_second_face D.normalizedCover (DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.mem_interiorSites.mp (R.interior s)) f uf vf uv
  obtain ⟨y,yg,yu,yv⟩:=face_exists_third_label g u v
  have orientation:=(directed_or_swap_iff _ _ (positiveTriangle_valid D.normalizedCover g) u v).mpr
    ⟨uv,positiveTriangle_vertices g ▸ ug,positiveTriangle_vertices g ▸ vg⟩
  have side : (v,u)∈directedEdges (positiveTriangle f):=(Classical.choose_spec (R.sso s)).2
  have realSide := orientation.resolve_right (fun e=>ne (directed_edge_unique D.normalizedCover g f _ e side))
  exact ⟨g,y,(fun h=>ne (only_flank R s g h ug vg)),⟨realSide,yg,yu,yv⟩⟩

theorem chart_edge (dir : Bool) (i : ℕ) : ∃(g : D.Face) (y : Fin D.m),g∉collarSet R ∧
    Mark D dir g (R.shell (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.index R dir i)) (R.shell (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.index R dir (i+1))) y:=by
  have eq:=DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.iterates R dir i
  cases dir
  · change DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.index R false (i+1)=following R (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.index R false i) at eq
    rw [eq]
    exact inner_edge R _
  · change following R (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.index R true (i+1))=DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.index R true i at eq
    obtain ⟨g,y,away,back⟩:=inner_edge R (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.index R true (i+1))
    rw [eq] at back
    exact ⟨g,y,away,⟨back.side,back.third,back.cb,back.ca⟩⟩

end
end DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Inside
end
