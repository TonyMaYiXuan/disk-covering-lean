module

public import DiskCovering.N30.Lower.B17.Base16.Geometry200
public import DiskCovering.N30.Lower.B17.Base16.OriginalText

@[expose] public section
section
namespace DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Eleven
open Root (radius)
open DiskCovering.N30.Lower.B16.LongCells (MinimumCell)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.MinimumStress Classification.MinimumWeights Classification.FaceStressModel DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double Double.Source
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree DiskCovering.N30.Lower.B16.StarFaceGeometry
open scoped Classical
noncomputable section

variable {n : ℕ} {D : RadialStrictVoronoiCover n radius} {a : Fin D.B} {x : Fin D.m} (R : Ring D a x)

theorem flank_vertex {s : Fin R.K} {f : D.Face} {y : Fin D.m} (outside : f∈collarSet R) (v : R.shell s∈f.val)
    (yi : y∈D.interiorSites) (yf : y∈f.val) (yv : y≠R.shell s) :
    y=R.shell (previous R s) ∨ y=R.shell (following R s):=by
  have hit : f∈exteriorStar R s:=exterior_exact R s ▸ Finset.mem_inter.mpr ⟨(mem_star _ _).mpr v,outside⟩
  have no (j : Fin D.B) : y≠D.boundary.owner j:=fun e=>mem_interiorSites.mp (e ▸ yi) (D.boundary.owner_boundary j)
  rcases Finset.mem_union.mp hit with fan|flank
  · obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp fan
    rw [fan_tags,Finset.mem_insert,Finset.mem_insert,Finset.mem_singleton] at yf
    exact (yv ((yf.resolve_left (no _)).resolve_left (no _))).elim
  · rw [Finset.mem_insert,Finset.mem_singleton] at flank
    rcases flank with rfl|rfl
    · rw [tip_tags,show following R (previous R s)=s from (finRotate R.K).apply_symm_apply _,
        Finset.mem_insert,Finset.mem_insert,Finset.mem_singleton] at yf
      exact Or.inl (yf.resolve_right (fun h=>(h.elim yv (no _))))
    · rw [tip_tags,Finset.mem_insert,Finset.mem_insert,Finset.mem_singleton] at yf
      exact Or.inr ((yf.resolve_left yv).resolve_right (no _))

variable {ρ : ℝ} (M : StrictModel ρ) {w : Leg (Classification.MinimumStress.original M).val→ℝ}
variable {C : MinimumCell M w} {h : C.band=.six} {P f g} {F : Double.PairedTen.Six M C h P f g} {rev : Bool}
variable (R : Ring ((Classification.MinimumStress.original M).val) ((((Classification.MinimumStress.original M).val).boundary.next) C.first) P.middle)
local notation "v" => fun j : ℕ=>R.shell (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.index R rev j)

theorem adjacent_positions (j : ℕ) :
    ({R.shell (previous R (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.index R rev (j+1))),R.shell (following R (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.index R rev (j+1)))} : Finset (Fin (((Classification.MinimumStress.original M).val).m)))=
      {v j,v (j+2)}:=by
  dsimp only
  have p:=DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.iterates R rev j
  have q:=DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.iterates R rev (j+1)
  cases rev
  · change DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.index R false (j+1)=following R (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.index R false j) at p
    change DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.index R false (j+2)=following R (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.index R false (j+1)) at q
    have prev:=congrArg (previous R) p
    rw [show previous R (following R (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.index R false j))=_ from (finRotate R.K).symm_apply_apply _] at prev
    rw [prev,q]
  · change following R (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.index R true (j+1))=DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.index R true j at p
    change following R (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.index R true (j+2))=DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.index R true (j+1) at q
    have prev:=congrArg (previous R) q.symm
    rw [show previous R (following R (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.index R true (j+2)))=_ from (finRotate R.K).symm_apply_apply _] at prev
    rw [prev,p]
    exact Finset.pair_comm _ _

theorem opposite_mark {i y z : Fin (((Classification.MinimumStress.original M).val).m)} {f e : (((Classification.MinimumStress.original M).val).Face)} (ne : e≠f) (p : Mark (Classification.MinimumStress.original M).val rev f i y z)
    (iv : i∈e.val) (yv : y∈e.val) (iy : i≠y) :
    (if rev then (i,y) else (y,i))∈directedEdges (positiveTriangle e):=by
  have dirs:=(directed_or_swap_iff _ _ (positiveTriangle_valid (((Classification.MinimumStress.original M).val).normalizedCover) e) i y).mpr
    ⟨iy,positiveTriangle_vertices e ▸ iv,positiveTriangle_vertices e ▸ yv⟩
  cases rev
  · exact dirs.resolve_left (fun a=>ne (directed_edge_unique (((Classification.MinimumStress.original M).val).normalizedCover) e f _ a p.side))
  · exact dirs.resolve_right (fun a=>ne (directed_edge_unique (((Classification.MinimumStress.original M).val).normalizedCover) e f _ a p.side))

theorem three_faces {j : ℕ} {l r : (((Classification.MinimumStress.original M).val).Face)} {y z : Fin (((Classification.MinimumStress.original M).val).m)} (hn : (((Classification.MinimumStress.original M).val).m)=30) (hb : (((Classification.MinimumStress.original M).val).B)=16)
    (pl : Mark (Classification.MinimumStress.original M).val rev l (v j) (v (j+1)) y) (pr : Mark (Classification.MinimumStress.original M).val rev r (v (j+1)) (v (j+2)) z)
    (lin : l∉collarSet R) (rin : r∉collarSet R) (lr : l≠r) (yz : y≠z) :
    let s:=DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.index R rev (j+1)
    3≤(innerStar R s).card ∧ ((innerStar R s).card≤3 →
      ∃e : (((Classification.MinimumStress.original M).val).Face),Mark (Classification.MinimumStress.original M).val rev e y (v (j+1)) z ∧ innerStar R s={l,e,r} ∧ e≠l ∧ e≠r):=by
  let s:=DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.index R rev (j+1)
  let S:=innerStar R s
  have yl : y≠R.shell (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.index R rev (j+2)):=by
    intro eq
    have q:=(mark_directions M pl).1
    rw [eq] at q
    exact lr (directed_edge_unique (((Classification.MinimumStress.original M).val).normalizedCover) l r _ q pr.side)
  have zr : z≠R.shell (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.index R rev j):=by
    intro eq
    have q:=(mark_directions M pr).2
    rw [eq] at q
    exact lr (directed_edge_unique (((Classification.MinimumStress.original M).val).normalizedCover) l r _ pl.side q)
  have midL : R.shell s∈l.val:=by rw [mark_names pl];simp [s]
  have midR : R.shell s∈r.val:=by rw [mark_names pr];simp [s]
  have lh : l∈S:=Finset.mem_sdiff.mpr ⟨(mem_star _ _).mpr midL,lin⟩
  have rh : r∈S:=Finset.mem_sdiff.mpr ⟨(mem_star _ _).mpr midR,rin⟩
  have vis {f : (((Classification.MinimumStress.original M).val).Face)} {t : Fin (((Classification.MinimumStress.original M).val).m)} (mid : R.shell s∈f.val) (tip : t∈f.val) (inside : t∈(((Classification.MinimumStress.original M).val).interiorSites))
      (ne : t≠R.shell s) (a : t≠v j) (b : t≠v (j+2)) : f∈S:=by
    refine Finset.mem_sdiff.mpr ⟨(mem_star _ _).mpr mid,fun out=>?_⟩
    have fork:=flank_vertex R out mid inside tip ne
    have seen : t∈({R.shell (previous R s),R.shell (following R s)} : Finset _):=by simpa using fork
    rw [show ({R.shell (previous R s),R.shell (following R s)} : Finset _)=_ from adjacent_positions M R j,
      Finset.mem_insert,Finset.mem_singleton] at seen
    exact seen.elim a b
  obtain ⟨e,el,ce,ye⟩:=interior_edge_second_face (((Classification.MinimumStress.original M).val).normalizedCover) (mem_interiorSites.mp (R.interior s))
    l midL pl.third pl.cb.symm
  obtain ⟨d,dr,cd,zd⟩:=interior_edge_second_face (((Classification.MinimumStress.original M).val).normalizedCover) (mem_interiorSites.mp (R.interior s))
    r midR pr.third pr.ca.symm
  have es:=vis ce ye (inner_vertices R hn hb lin pl.third) pl.cb pl.ca yl
  have ds:=vis cd zd (inner_vertices R hn hb rin pr.third) pr.ca zr pr.cb
  have er : e≠r:=by
    intro eq
    have hr : y∈r.val:=eq ▸ ye
    rw [mark_names pr,Finset.mem_insert,Finset.mem_insert,Finset.mem_singleton] at hr
    exact hr.elim pl.cb (fun q=>q.elim yl yz)
  have dl : d≠l:=by
    intro eq
    have hl : z∈l.val:=eq ▸ zd
    rw [mark_names pl,Finset.mem_insert,Finset.mem_insert,Finset.mem_singleton] at hl
    exact hl.elim zr (fun q=>q.elim pr.ca yz.symm)
  have sub : {l,e,r}⊆S:=by
    simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]
    exact ⟨lh,es,rh⟩
  have sz : ({l,e,r}:Finset _).card=3:=by
    rw [Finset.card_insert_of_notMem (by simp [el.symm,lr]),Finset.card_pair er]
  have bound:=Finset.card_le_card sub
  change 3≤S.card ∧ (S.card≤3 → _)
  refine ⟨by omega,fun top=>?_⟩
  have all := (Finset.eq_of_subset_of_card_le sub (by omega)).symm
  have pos:=ds
  rw [all,Finset.mem_insert,Finset.mem_insert,Finset.mem_singleton] at pos
  have de : d=e:=(pos.resolve_left dl).resolve_right dr
  have order:=opposite_mark M el (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Windows.rotate_mark M pl) ce ye pl.cb.symm
  exact ⟨e,⟨order,de ▸ zd,yz.symm,pr.ca⟩,all,el,er⟩

end
end DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Eleven
end
