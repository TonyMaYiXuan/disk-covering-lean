module

public import DiskCovering.N30.Lower.B17.Base16.Geometry198
public import DiskCovering.N30.Lower.B17.Base16.OriginalText

@[expose] public section
section
namespace DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Eleven
open Root (radius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.N30.Lower.B16.StarFaceGeometry DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open scoped Classical
noncomputable section

variable {n : ℕ} {D : RadialStrictVoronoiCover n radius} {a : Fin D.B} {x : Fin D.m} (R : Ring D a x)

def exteriorStar (s : Fin R.K) : Finset D.Face :=
  (Finset.univ.image (fanFace R s)) ∪ {tipFace R (previous R s),tipFace R s}

theorem exterior_exact (s : Fin R.K) :
    DiskCovering.N30.Lower.B16.StarFaceGeometry.star D.center (R.shell s)∩collarSet R=exteriorStar R s:=by
  have prev : following R (previous R s)=s:=(finRotate R.K).apply_symm_apply _
  ext f
  constructor
  · intro h
    obtain ⟨hs,hf⟩:=Finset.mem_inter.mp h
    obtain ⟨role,_,rfl⟩:=Finset.mem_image.mp hf
    rcases role with ⟨i,j⟩|i
    · have sh:=(mem_star _ _).mp hs
      change R.shell s∈(fanFace R i j).val at sh
      rw [fan_tags,Finset.mem_insert,Finset.mem_insert,Finset.mem_singleton] at sh
      have eq:=R.shell.injective ((sh.resolve_left (off_owner R s _)).resolve_left (off_owner R s _))
      subst i
      exact Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩))
    · have sh:=(mem_star _ _).mp hs
      change R.shell s∈(tipFace R i).val at sh
      rw [tip_tags,Finset.mem_insert,Finset.mem_insert,Finset.mem_singleton] at sh
      refine Finset.mem_union.mpr (Or.inr ?_)
      rw [Finset.mem_insert,Finset.mem_singleton]
      rcases sh with hi|hi|ho
      · exact Or.inr (congrArg (tipFace R) (R.shell.injective hi).symm)
      · have same : following R i=following R (previous R s):=(R.shell.injective hi).symm.trans prev.symm
        exact Or.inl (congrArg (tipFace R) ((finRotate R.K).injective same))
      · exact (off_owner R s _ ho).elim
  · intro h
    rcases Finset.mem_union.mp h with fan|flank
    · obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp fan
      exact Finset.mem_inter.mpr ⟨(mem_star _ _).mpr (fan_oriented R s j).third,
        Finset.mem_image.mpr ⟨Sum.inl ⟨s,j⟩,Finset.mem_univ _,rfl⟩⟩
    · rw [Finset.mem_insert,Finset.mem_singleton] at flank
      rcases flank with rfl|rfl
      · refine Finset.mem_inter.mpr ⟨(mem_star _ _).mpr ?_,
          Finset.mem_image.mpr ⟨Sum.inr (previous R s),Finset.mem_univ _,rfl⟩⟩
        rw [tip_tags,prev];simp
      · exact Finset.mem_inter.mpr ⟨(mem_star _ _).mpr (by rw [tip_tags];simp),
          Finset.mem_image.mpr ⟨Sum.inr s,Finset.mem_univ _,rfl⟩⟩

theorem exterior_count (hb : D.B=16) (s : Fin R.K) : (exteriorStar R s).card=R.count s+2:=by
  have inj : Function.Injective (fanFace R s):=by
    intro i j eq
    have e : (⟨s,i⟩ : RunPort R)=⟨s,j⟩:=fan_inj R hb eq
    exact Fin.ext (congrArg (fun u : RunPort R=>u.2.val) e)
  have ne : previous R s≠s:=by
    intro h
    have it:=congrArg (following R) h
    rw [show following R (previous R s)=s from (finRotate R.K).apply_symm_apply _] at it
    exact distinct_next R s (congrArg R.shell it)
  have apart : Disjoint (Finset.univ.image (fanFace R s)) {tipFace R (previous R s),tipFace R s}:=by
    rw [Finset.disjoint_left]
    intro f hk ht
    obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hk
    rw [Finset.mem_insert,Finset.mem_singleton] at ht
    exact ht.elim (distinct_kinds R ⟨s,i⟩ _) (distinct_kinds R ⟨s,i⟩ _)
  rw [exteriorStar,Finset.card_union_of_disjoint apart,Finset.card_image_of_injective _ inj,
    Finset.card_univ,Fintype.card_fin,Finset.card_pair (fun e=>ne (tip_inj R e))]

def innerStar (s : Fin R.K) := DiskCovering.N30.Lower.B16.StarFaceGeometry.star D.center (R.shell s)\collarSet R

theorem inner_count (hb : D.B=16) (s : Fin R.K) :
    (innerStar R s).card+R.count s+2=(neighbors D.center (R.shell s)).card:=by
  have h:=Finset.card_sdiff_add_card_inter (DiskCovering.N30.Lower.B16.StarFaceGeometry.star D.center (R.shell s)) (collarSet R)
  rw [exterior_exact,exterior_count R hb,star_card D.normalizedCover (mem_interiorSites.mp (R.interior s))] at h
  change (DiskCovering.N30.Lower.B16.StarFaceGeometry.star D.center (R.shell s)\collarSet R).card+R.count s+2=_
  omega

theorem inner_nonempty (s : Fin R.K) : (innerStar R s).Nonempty:=by
  obtain ⟨f,y,away,e⟩:=DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Inside.inner_edge R s
  exact ⟨f,Finset.mem_sdiff.mpr ⟨(mem_star _ _).mpr (by rw [mark_names e];simp),away⟩⟩

end
end DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Eleven
end
