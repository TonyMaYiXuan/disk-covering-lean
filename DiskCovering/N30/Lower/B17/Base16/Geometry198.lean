module

public import DiskCovering.N30.Lower.B17.Base16.Geometry197
public import DiskCovering.N30.Lower.B17.Base16.OriginalText

@[expose] public section
section
namespace DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Eleven
open Root (radius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.ShortSeparator Classification.ShortCaps Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile
open Classification.MinimumStress Classification.MinimumWeights B15.PositiveCells DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double Double.Source
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree DiskCovering.N30.Lower.B16.StarFaceGeometry
open scoped BigOperators Classical
noncomputable section
variable {n : ℕ} {D : RadialStrictVoronoiCover n radius} {a : Fin D.B} {x : Fin D.m} (R : Ring D a x)
def incidence (f : D.Face) := (f.val∩D.interiorSites).card

theorem fan_count (u : RunPort R) : incidence (fanFace R u.1 u.2)=1:=by
  have set : (fanFace R u.1 u.2).val∩D.interiorSites={R.shell u.1}:=by
    ext i
    simp only [fan_tags,Finset.mem_inter,Finset.mem_insert,Finset.mem_singleton]
    constructor
    · rintro ⟨l|l|l,hi⟩
      · exact (mem_interiorSites.mp (l ▸ hi) (D.boundary.owner_boundary _)).elim
      · exact (mem_interiorSites.mp (l ▸ hi) (D.boundary.owner_boundary _)).elim
      · exact l
    · rintro rfl;exact ⟨Or.inr (Or.inr rfl),R.interior _⟩
  simp only [incidence,set,Finset.card_singleton]
theorem flank_count (s : Fin R.K) : incidence (tipFace R s)=2:=by
  let t:=following R s
  have set : (tipFace R s).val∩D.interiorSites={R.shell s,R.shell t}:=by
    ext i
    simp only [tip_tags,Finset.mem_inter,Finset.mem_insert,Finset.mem_singleton]
    constructor
    · rintro ⟨l|l|l,hi⟩
      · exact Or.inl l
      · exact Or.inr l
      · exact (mem_interiorSites.mp (l ▸ hi) (D.boundary.owner_boundary _)).elim
    · rintro (rfl|rfl)
      · exact ⟨Or.inl rfl,R.interior _⟩
      · exact ⟨Or.inr (Or.inl rfl),R.interior _⟩
  rw [incidence,set,Finset.card_pair (distinct_next R s)]

theorem pure_faces (hn : D.m=30) (hb : D.B=16) : Finset.univ\collarSet R=layer D D.interiorSites 3:=by
  have sub : layer D D.interiorSites 3⊆Finset.univ\collarSet R:=by
    intro f hf
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,?_⟩
    obtain eq : incidence f=3:=(Finset.mem_filter.mp hf).2
    rintro used
    obtain ⟨s,_,rfl⟩:=Finset.mem_image.mp used
    rcases s with u|v
    · have e:=fan_count R u;change incidence (fanFace R u.1 u.2)=3 at eq;omega
    · have e:=flank_count R v;change incidence (tipFace R v)=3 at eq;omega
  have formula:=(diagram_faces D).2
  have size : Fintype.card D.Face=42:=by have eq : Fintype.card D.Face=D.faces.card:=Fintype.card_coe _;omega
  apply (Finset.eq_of_subset_of_card_le sub ?_).symm
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,size,collar_size R hb]
  have all:=R.inner_faces
  omega

theorem inner_vertices {f : D.Face} (hn : D.m=30) (hb : D.B=16) (miss : f∉collarSet R) : f.val⊆D.interiorSites:=by
  have h : f∈layer D D.interiorSites 3:=(pure_faces R hn hb) ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,miss⟩
  have card :=(Finset.mem_filter.mp h).2
  exact Finset.inter_eq_left.mp (Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by rw [f.card,card]))

theorem valence_sum (hn : D.m=30) (hb : D.B=16) :
    (∑i∈D.interiorSites,(neighbors D.center i).card)+R.K=94:=by
  have count (i : Fin D.m) (inside : i∈D.interiorSites) : (neighbors D.center i).card=∑f : D.Face,if i∈f.val then 1 else 0:=by
    rw [←star_card D.normalizedCover (mem_interiorSites.mp inside)]
    have eqStar : DiskCovering.N30.Lower.B16.StarFaceGeometry.star D.center i=Finset.univ.filter (fun f : D.Face=>i∈f.val):=by
      ext f;simp only [mem_star,Finset.mem_filter,Finset.mem_univ,true_and]
    rw [eqStar,Finset.card_eq_sum_ones,Finset.sum_filter]
  have sum : (∑i∈D.interiorSites,(neighbors D.center i).card)=∑f: D.Face,incidence f:=by
    rw [Finset.sum_congr rfl count,Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro f _
    change (∑i∈D.interiorSites,if i∈f.val then 1 else 0)=(f.val∩D.interiorSites).card
    rw [Finset.inter_comm,←Finset.filter_mem_eq_inter,Finset.card_eq_sum_ones,Finset.sum_filter]
  have band : (∑ f∈collarSet R,incidence f)=16+2*R.K:=by
    rw [collarSet,Finset.sum_image (source_inj R hb).injOn]
    change (∑u:FaceRole R,incidence (sourceFace R u))=_
    rw [Fintype.sum_sum_type]
    change (∑u:RunPort R,incidence (fanFace R u.1 u.2))+(∑i : Fin R.K,incidence (tipFace R i))=_
    simp only [fan_count,flank_count,Finset.sum_const,Finset.card_univ,smul_eq_mul,
      Fintype.card_sigma,Fintype.card_fin,RunPort,mul_one,R.mass]
    ring
  have inner : (∑f∈Finset.univ\collarSet R,incidence f)=3*(26-R.K):=by
    rw [pure_faces R hn hb]
    have c:=R.inner_faces
    have h:=Finset.sum_congr (s₁:=layer D D.interiorSites 3) rfl (fun i hi=>(show incidence i=3 from (Finset.mem_filter.mp hi).2))
    rw [h,Finset.sum_const,smul_eq_mul]
    rw [show (layer D D.interiorSites 3).card=26-R.K by omega];omega
  have ledger:=Finset.sum_sdiff (Finset.subset_univ (collarSet R)) (f:=incidence (D:=D))
  have k:=R.size
  omega

theorem low_vertex (hn : D.m=30) (hb : D.B=16) (eleven : R.K=11) :
    ∃u∈D.interiorSites,(neighbors D.center u).card≤5:=by
  have sum:=valence_sum R hn hb
  have all:=owner_partition D
  have count : D.interiorSites.card=14:=by change D.B+D.interiorSites.card=D.m at all;omega
  by_contra! large
  have bound:=Finset.sum_le_sum (s:=D.interiorSites) (fun i hi=>show 6≤(neighbors D.center i).card by have :=large i hi;omega)
  rw [Finset.sum_const,nsmul_eq_mul,count] at bound
  omega

end
end DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Eleven
end
