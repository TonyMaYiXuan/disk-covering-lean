module

public import DiskCovering.N30.Lower.B16.K10.FourData
meta import DiskCovering.N30.Lower.B16.K10.FourData
public import DiskCovering.N30.Lower.B16.K12.AreaPriceFast
meta import DiskCovering.N30.Lower.B16.K12.AreaPriceFast
public import DiskCovering.N30.Lower.B16.K10.IndexData
meta import DiskCovering.N30.Lower.B16.K10.IndexData
public import DiskCovering.N30.Lower.B17.Base16.Geometry215
meta import DiskCovering.N30.Lower.B17.Base16.Geometry215
public import DiskCovering.N30.Lower.B17.Base16.Geometry221
meta import DiskCovering.N30.Lower.B17.Base16.Geometry221
public import DiskCovering.N30.Lower.B17.Base16.Geometry234
meta import DiskCovering.N30.Lower.B17.Base16.Geometry234
public import DiskCovering.N30.Lower.B17.Base16.Geometry238
meta import DiskCovering.N30.Lower.B17.Base16.Geometry238
public import DiskCovering.N30.Lower.B17.Base16.OriginalText
meta import DiskCovering.N30.Lower.B17.Base16.OriginalText

@[expose] public section
section
namespace DiskCovering.N30.Lower.B17.Base16.B16.SixRingFan
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.ShortSeparator Classification.MinimumStress Classification.MinimumWeights Classification.FaceStressModel
open B15.PositiveCells DiskCovering.N30.Lower.B16.Leaf.Price Leaf.Price DiskCovering.N30.Lower.B16.StarFaceGeometry DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open DiskCovering.N30.Lower.B17.Base16.B16.LongCells DiskCovering.N30.Lower.B16.LongCells LongCells.SixPlain LongCells.SixPlain.Strips LongCells.Double LongCells.Double.Source
open LongCells.SixPlain.Strips.Eleven.Supplement DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
open Energy.Graph.IntegerGram DiskCovering.N30.Lower.B16.Individual.Hermitian
open scoped BigOperators
noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ) {w : Leg (Classification.MinimumStress.original M).val → ℝ}
variable {C : MinimumCell M w} {h : C.band=.six} {P f g}
variable {F : LongCells.Double.PairedTen.Six M C h P f g} {rev : Bool}
variable (R : Ring ((Classification.MinimumStress.original M).val) ((((Classification.MinimumStress.original M).val).boundary.next) C.first) P.middle) (K : SixPacket M F false rev) (hb : (((Classification.MinimumStress.original M).val).B)=16)
local notation "V" => LongCells.SixPlain.Strips.Whole.vertex M R (rev:=rev) hb

def earSite (fresh : Fin (((Classification.MinimumStress.original M).val).m)) (n : ℕ) := if n=70 then fresh else V n

structure EarFamily (k : Fin 3) where
  high : Fin (((Classification.MinimumStress.original M).val).m)
  faces : Fin (LongCells.SixPlain.Strips.Eleven.Supplement.Ear.count k) ↪ (((Classification.MinimumStress.original M).val).Face)
  marks : ∀ i, let t := LongCells.SixPlain.Strips.Eleven.Supplement.Ear.tri k i
    let site := earSite M R (rev:=rev) hb high
    Mark (Classification.MinimumStress.original M).val rev (faces i) (site t.1) (site t.2.1) (site t.2.2)
  inside : ∀ i, faces i∈LongCells.SixPlain.Strips.Eleven.innerStar R (LongCells.SixPlain.Strips.Whole.index R rev (LongCells.SixPlain.Strips.Eleven.Supplement.Ear.slot k))

theorem ear_left_pair (G : DoubleFan M R (rev:=rev) hb 3) (T : LongCells.SixPlain.Strips.Inside.Sides M R rev)
    (ear : LongCells.SixPlain.Strips.Inside.ear M R T=true) : Nonempty (EarFamily M R (rev:=rev) hb 0) := by
  have role : G.mid=V 36 := ((left_double M R hb G T).2.trans (LongCells.SixPlain.Strips.Inside.shared M R T ear).1).trans
    (LongCells.SixPlain.Strips.Whole.shell_name M R (rev:=rev) hb 5).symm
  let faces : Fin 2 → (((Classification.MinimumStress.original M).val).Face) := fun i => if i.val=0 then G.left else G.right
  have inj : Function.Injective faces := by
    intro a b eq
    fin_cases a <;> fin_cases b <;> simp_all [faces,G.distinct,G.distinct.symm]
  refine ⟨⟨G.mid,⟨faces,inj⟩,?_,?_⟩⟩
  · intro (i : Fin 2); fin_cases i
    · change Mark (Classification.MinimumStress.original M).val rev G.left (V 42) (V 35) (V 36)
      exact role ▸ G.left_mark
    · change Mark (Classification.MinimumStress.original M).val rev G.right (V 36) (V 35) (V 32)
      exact role ▸ G.right_mark
  · intro (i : Fin 2); fin_cases i
    · exact G.left_mem
    · exact G.right_mem

theorem ear_left_three (G : TripleFan M R (rev:=rev) hb 3) (T : LongCells.SixPlain.Strips.Inside.Sides M R rev)
    (ear : LongCells.SixPlain.Strips.Inside.ear M R T=true) : Nonempty (EarFamily M R (rev:=rev) hb 1) := by
  have role : G.sites 2=V 36 := ((left_triple M R hb G T).2.trans (LongCells.SixPlain.Strips.Inside.shared M R T ear).1).trans
    (LongCells.SixPlain.Strips.Whole.shell_name M R (rev:=rev) hb 5).symm
  refine ⟨⟨G.sites 1,G.faces,?_,G.inside⟩⟩
  intro (i : Fin 3)
  fin_cases i
  · have p := G.marks 0
    change Mark (Classification.MinimumStress.original M).val rev _ (G.sites 0) (V 35) (G.sites 1) at p
    rw [G.start] at p; exact p
  · have p := G.marks 1
    change Mark (Classification.MinimumStress.original M).val rev _ (G.sites 1) (V 35) (G.sites 2) at p
    rw [role] at p; exact p
  · have p := G.marks 2
    change Mark (Classification.MinimumStress.original M).val rev _ (G.sites 2) (V 35) (G.sites 3) at p
    rw [role,G.stop] at p; exact p

theorem ear_right_three (G : TripleFan M R (rev:=rev) hb 5) (T : LongCells.SixPlain.Strips.Inside.Sides M R rev)
    (ear : LongCells.SixPlain.Strips.Inside.ear M R T=true) : Nonempty (EarFamily M R (rev:=rev) hb 2) := by
  have role : G.sites 1=V 35 := ((right_triple M R hb G T).2.trans (LongCells.SixPlain.Strips.Inside.shared M R T ear).2).trans
    (LongCells.SixPlain.Strips.Whole.shell_name M R (rev:=rev) hb 3).symm
  refine ⟨⟨G.sites 2,G.faces,?_,G.inside⟩⟩
  intro (i : Fin 3)
  fin_cases i
  · have p := G.marks 0
    change Mark (Classification.MinimumStress.original M).val rev _ (G.sites 0) (V 36) (G.sites 1) at p
    rw [G.start,role] at p; exact p
  · have p := G.marks 1
    change Mark (Classification.MinimumStress.original M).val rev _ (G.sites 1) (V 36) (G.sites 2) at p
    rw [role] at p; exact p
  · have p := G.marks 2
    change Mark (Classification.MinimumStress.original M).val rev _ (G.sites 2) (V 36) (G.sites 3) at p
    rw [G.stop] at p; exact p

theorem indexed_faces {points : Site→Point} {k : ℕ} (tris : Fin k→Tri) (unique : Function.Injective tris)
    (faces : Fin k↪(((Classification.MinimumStress.original M).val).Face)) (sites : ℕ→Fin (((Classification.MinimumStress.original M).val).m)) (f₀ : (((Classification.MinimumStress.original M).val).Face))
    (marks : ∀ i, let t:=tris i; Mark (Classification.MinimumStress.original M).val rev (faces i) (sites t.1) (sites t.2.1) (sites t.2.2))
    (coords : ∀ i, ∀ v∈corners (tris i), points (node v)=placed M rev (sites v)) :
    ∃ L : RealFaces M points rev (List.ofFn tris), L.selected=Finset.univ.image faces := by
  let real (t : Tri) := if h : ∃ i, tris i=t then faces h.choose else f₀
  have tag (i : Fin k) : real (tris i)=faces i := by
    have yes : ∃ j, tris j=tris i := ⟨i,rfl⟩
    dsimp only [real]; rw [dite_eq_left yes, unique yes.choose_spec]
  let L : RealFaces M points rev (List.ofFn tris) := {
    site := sites
    face := real
    marks := by
      intro t ht
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ht
      rw [tag]; exact marks i
    points := by
      intro t ht; obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ht
      exact coords i
    distinct := by
      rw [List.map_ofFn]
      apply List.nodup_ofFn_ofInjective
      intro i j eq
      change real (tris i)=real (tris j) at eq
      rw [tag,tag] at eq
      exact faces.injective eq }
  refine ⟨L,?_⟩
  ext f
  simp [L,LongCells.SixPlain.Strips.Eleven.Supplement.RealFaces.selected,List.map_ofFn,List.mem_ofFn,Function.comp_def,tag]

end
end DiskCovering.N30.Lower.B17.Base16.B16.SixRingFan
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.ElevenAnnulusFrame
open DiskCovering.Geometry.UnitDiskVoronoi (unitBoundaryCells)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralRootBlock
open DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.N30.Lower.B16.StarFaceGeometry Separator.SmallSide
open DiskCovering.N30.Lower.B17.Base16.B16.ElevenShell (I)
open DiskCovering.N30.Lower.B17.Base16.B16.ElevenCatalogue (Z shell deep)
open DiskCovering.N30.Lower.B17.Base16.B16.ElevenOriginalModels (slot)
open DiskCovering.N30.Lower.B17.Base16.B16.ElevenFourModels
open scoped BigOperators
noncomputable section

variable {ρ:ℝ} (M:StrictModel ρ)
local notation "D" => M.diagram
variable (P:Data M.diagram.center (originalBlock M.root)) (T:DiskCovering.N30.Lower.B17.Base16.B16.OriginalTrace.Trace M P) (hk:P.size=11)
variable {k:DiskCovering.N30.Lower.B17.Base16.B16.ElevenResidual.Model} (S:DiskCovering.N30.Lower.B17.Base16.B16.ElevenOriginalModels.Placement M P hk k)

def ownerIndex (j:I) : Fin P.size :=
  if (S.action/6)%2=1 then (slot S.start S.action (j+1)).cast hk.symm else (slot S.start S.action j).cast hk.symm

structure Reading (table:R→Finset V) extends DiskCovering.N30.Lower.B17.Base16.B16.ElevenFourBill.Frame D table where
  coreNames : ∀j:Z,v (embed j)=S.point j
  outerNames : ∀j:I,v (DiskCovering.N30.Lower.B17.Base16.B16.ElevenFourModels.owner j)=P.support (ownerIndex M P hk S j)
  coreUnique : ∀j:Z,∀a:V,v a=v (embed j) ↔ a=embed j

include T S in
theorem physical (table:R→Finset V)
    (align:(Finset.univ:Finset (Fin 15)).image (fun i=>table (core i))=k.faces.image (Finset.image embed))
    (outer:∀j:I,table (rim j)={owner j,embed (shell j),embed (shell (j+1))}) :
    Nonempty (Reading M P hk S table) := by
  let idx:=fun j:I=>(slot S.start S.action j).cast hk.symm
  let rev:=decide ((S.action/6)%2=1)
  let id:=fun j:I=>if rev then idx (j+1) else idx j
  let O:=fun j:I=>P.outsideFace (id j)
  let ow:=fun j:I=>P.support (id j)
  let sh:=fun j:I=>S.point (shell j)
  let v:=fun j:V=>if h:j.val<14 then S.point ⟨j.val,h⟩ else ow ⟨(j.val-14)%11, Nat.mod_lt _ (by decide)⟩
  have firstV (j:Z) : v (embed j)=S.point j:=dite_eq_left j.isLt
  have lastV (j:I) : v (owner j)=ow j := by
    simp [v,owner,Fin.val_natAdd,Nat.mod_eq_of_lt j.isLt]
  have si (j:I) : sh j=P.vertex (idx j):=S.rim_order j
  have rotate (a:I) : finRotate P.size (a.cast hk.symm)=((a+1).cast hk.symm) := by
    apply Fin.ext
    simp only [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val,Fin.val_cast,Fin.val_add,Fin.val_one,hk]
  have io : Function.Injective idx := by
    intro a b eq
    have same:=(si a).trans ((congrArg P.vertex eq).trans (si b).symm)
    exact Fin.ext (by simpa only [shell,Fin.val_castAdd] using congrArg Fin.val (S.point.injective same))
  have id_inj:Function.Injective id := by
    intro i j eq
    by_cases back:rev=true
    · exact add_right_cancel (io (show idx (i+1)=idx (j+1) by simpa [id,back] using eq))
    · exact io (by simpa [id,back] using eq)
  have id_on := (Fintype.bijective_iff_injective_and_card id).mpr ⟨id_inj,by simp [hk]⟩
  have step (j:I) : if rev then finRotate P.size (id j)=idx j else finRotate P.size (id j)=idx (j+1) := by
    by_cases c : (S.action/6)%2=1
    · simp only [id,rev,decide_eq_true c,↓reduceIte,idx,rotate,ElevenOriginalModels.slot,ite_eq_left c]
      apply congrArg (fun t:I=>t.cast hk.symm)
      abel
    · simp only [id,rev,decide_eq_false c,Bool.false_eq_true,↓reduceIte,idx,rotate,ElevenOriginalModels.slot,ite_eq_right c]
      apply congrArg (fun t:I=>t.cast hk.symm)
      abel
  have extFaces (j:I) : (O j).val={ow j,sh j,sh (j+1)} := by
    rw [show (O j).val=_ from P.outside_vertices (id j),si,si]
    have rel:=step j
    by_cases back:rev=true
    · simp only [back,↓reduceIte] at rel
      rw [rel];simp only [id,back,↓reduceIte,ow];ext x;simp only [Finset.mem_insert,Finset.mem_singleton];tauto
    · simp only [back,Bool.false_eq_true,↓reduceIte] at rel
      rw [rel];simp only [ow,id,back,Bool.false_eq_true,↓reduceIte];ext x;simp only [Finset.mem_insert,Finset.mem_singleton];tauto
  have original : ((Finset.univ:Finset (Fin 15)).image (fun i=>table (core i))).image (Finset.image v)=DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets M.diagram.center (originalBlock M.root) := by
    rw [align,Finset.image_image]
    have eq : (Finset.image v) ∘ (Finset.image embed)=Finset.image S.point := by
      funext f;rw [Function.comp_apply,Finset.image_image];apply Finset.image_congr;intro j _;exact firstV j
    rw [eq,S.originalFaces]
  have has (j:Fin 15) : (table (core j)).image v∈DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets M.diagram.center (originalBlock M.root) :=
    original ▸ Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
  let inner:=fun j:Fin 15=>(⟨(table (core j)).image v,(Finset.mem_filter.mp (has j)).1⟩:M.diagram.Face)
  let F:=fun i:R=>if h:i.val<15 then inner ⟨i.val,h⟩ else O ⟨(i.val-15)%11, Nat.mod_lt _ (by decide)⟩
  have first (j:Fin 15) : F (core j)=inner j:=dite_eq_left j.isLt
  have last (j:I) : F (DiskCovering.N30.Lower.B17.Base16.B16.ElevenFourModels.rim j)=O j := by
    have hlt : ¬(DiskCovering.N30.Lower.B17.Base16.B16.ElevenFourModels.rim j).val<15 := by change ¬(15+j.val<15);omega
    dsimp only [F];rw [dite_eq_right hlt];congr 1;ext
    change ((15+j.val)-15)%11=j.val;simp [Nat.mod_eq_of_lt j.isLt]
  have ids (i:R) : (F i).val=(table i).image v := by
    by_cases h:i.val<15
    · have eq : i=core ⟨i.val,h⟩:=Fin.ext rfl
      rw [eq,first]
    · let j:I:=⟨i.val-15,by have := i.isLt;omega⟩
      have eq:i=DiskCovering.N30.Lower.B17.Base16.B16.ElevenFourModels.rim j:=Fin.ext (by change i.val=15+(i.val-15);omega)
      rw [eq,last,extFaces,outer j]
      simp only [Finset.image_insert,Finset.image_singleton,firstV,lastV,sh]
  have central : Finset.univ.image (fun j:Fin 15=>F (core j))=layer D (Q D) 3 := by
    ext f
    rw [core_iff]
    have inc : f.val∈DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets M.diagram.center (originalBlock M.root) ↔ f.val⊆Q D := by
      simp only [DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets,Finset.mem_filter,f.prop,true_and,T.full]
    rw [←inc,←original,Finset.image_image]
    simp only [Finset.mem_image,Finset.mem_univ,true_and,Function.comp_apply]
    exact ⟨fun ⟨j,e⟩=>⟨j,(ids _).symm.trans (congrArg Subtype.val e)⟩,fun ⟨j,e⟩=>⟨j,Subtype.ext ((ids _).trans e)⟩⟩
  have collar : Finset.univ.image (fun j:I=>F (rim j))=layer D (Q D) 2 := by
    ext f
    simp only [Finset.mem_image,Finset.mem_univ,true_and,layer,Finset.mem_filter]
    change (∃ a, F (DiskCovering.N30.Lower.B17.Base16.B16.ElevenFourModels.rim a) = f) ↔ (f.val ∩ interiorSites M.diagram.center).card = 2
    rw [←T.full,two_iff_rim M P T.full f]
    exact ⟨fun ⟨j,e⟩=>⟨id j,(last j ▸ e).symm⟩,fun ⟨j,e⟩=>by obtain ⟨t,rfl⟩:=id_on.2 j;exact ⟨t,(last t).trans e.symm⟩⟩
  have sz:=T.marked.shape.faces
  have census:=T.marked.shape.partition
  have split:=T.partition
  rw [←DiskCovering.N30.Lower.B16.Individual.RimFlux.count_eq D] at sz
  have szC : (layer D (Q D) 3).card=15 := by
    rw [show layer D (Q D) 3=faces M.diagram.center (originalBlock M.root) by ext f;simp only [core_iff,faces,Finset.mem_filter,Finset.mem_univ,true_and,T.full]]
    omega
  have szR : (layer D (Q D) 2).card=11 := by
    change (Finset.univ.filter (fun f:M.diagram.Face=>(f.val∩interiorSites M.diagram.center).card=2)).card=11
    rw [←T.full,two_count M P T.full,hk]
  have all : Finset.univ.image F=layer D (Q D) 3∪layer D (Q D) 2 := by
    rw [←central,←collar,show (Finset.univ:Finset R)=Finset.univ.image core∪Finset.univ.image rim by decide,
      Finset.image_union,Finset.image_image,Finset.image_image]
    rfl
  have count : (Finset.univ.image F).card=(Finset.univ:Finset R).card := by
    rw [all,Finset.card_union_of_disjoint (by
      apply Finset.disjoint_left.mpr
      intro f hi ho
      have c:=(Finset.mem_filter.mp hi).2
      have r:=(Finset.mem_filter.mp ho).2
      omega),szC,szR]
    decide
  have inj:Function.Injective F:=fun i j e=>Finset.card_image_iff.mp count (Finset.mem_univ i) (Finset.mem_univ j) e
  let leaf:=fun b:Bool=>(if b then 2 else 0:Fin 3)
  have dc (b:Bool) : center b=embed (deep (leaf b)):=by cases b <;> rfl
  have interior (b:Bool) : v (center b)∈deepSites M.diagram.center:=by rw [dc,firstV];exact S.inside _
  have unique (x:Z) (j:V) : v j=v (embed x) ↔ j=embed x := by
    classical
    constructor
    · intro eq
      rw [firstV] at eq
      by_cases z:j.val<14
      · let u:Z:=⟨j.val,z⟩
        have ju:j=embed u:=Fin.ext rfl
        rw [ju,firstV] at eq
        exact ju.trans (congrArg embed (S.point.injective eq))
      · have outside:v j∈unitBoundaryCells M.diagram.center:=by
          dsimp only [v];rw [dite_eq_right z];exact P.support_outer _
        have all:∀a:Z,(∃j:I,a=shell j) ∨ ∃j:Fin 3,a=deep j:=by decide
        rcases all x with ⟨a,rfl⟩|⟨a,rfl⟩
        · have mem:=Finset.mem_filter.mp (site_mem M P hk (slot S.start S.action a))
          exact (mem_interiorSites.mp mem.1 (S.rim_order a ▸ eq ▸ outside)).elim
        · exact (mem_interiorSites.mp (Finset.mem_sdiff.mp (S.inside a)).1 (eq ▸ outside)).elim
    · rintro rfl;rfl
  have only (b:Bool) (j:V) : v j=v (center b) ↔ j=center b:=by rw [dc];exact unique _ _
  have own (j:I) : sector D (Finset.univ\Q D) (F (rim j))=angleAt (v (owner j)) (F (rim j)) := by
    rw [last,lastV,sector_on,extFaces]
    have int (i:I) : sh i∈Q D:=show sh i∈interiorSites M.diagram.center from T.full ▸ (si i).symm ▸ (Finset.mem_inter.mp (P.vertex_mem (idx i))).1
    have out:ow j∉Q D:=fun h=>mem_interiorSites.mp h (P.support_outer _)
    have single : ({ow j,sh j,sh (j+1)}:Finset _)∩(Finset.univ\Q D)={ow j} := by
      ext u
      simp only [Finset.mem_inter,Finset.mem_sdiff,Finset.mem_univ,true_and,Finset.mem_insert,Finset.mem_singleton]
      constructor
      · rintro ⟨e|e|e,h⟩
        · exact e
        · exact (h (e.symm ▸ int j)).elim
        · exact (h (e.symm ▸ int (j+1))).elim
      · rintro rfl;exact ⟨Or.inl rfl,out⟩
    rw [single,Finset.sum_singleton]
  refine ⟨⟨⟨v,F,ids,inj,interior,only,central,collar,own⟩,firstV,?_,unique⟩⟩
  intro j;dsimp only;rw [lastV];by_cases cho:(S.action/6)%2=1 <;> simp [ownerIndex,ow,id,rev,idx,cho]

end
end DiskCovering.N30.Lower.B17.Base16.B16.ElevenAnnulusFrame
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.TenFourModels
open DiskCovering.N30.Lower.B17.Base16.B16.TenBinding (I Z shell deep)
open scoped BigOperators
noncomputable section

abbrev Mdl:=Fin 3889
abbrev V:=Fin 24
abbrev R:=Fin 26
abbrev Edge:=V×V
def data:=DiskCovering.N30.Lower.B16.K10.TenFourData.rows.decode.getD #[]
def lookup:=DiskCovering.N30.Lower.B16.K10.TenFourData.index.decode.getD #[]
def enc (m:Mdl) (i:R):=(data[26*m.val+i.val]?.getD 0).toNat
def corners (m:Mdl) (i:R) : V×V×V := let k:=enc m i;(⟨(k%25)%24, Nat.mod_lt _ (by decide)⟩,⟨((k/25)%25)%24, Nat.mod_lt _ (by decide)⟩,⟨((k/625)%25)%24, Nat.mod_lt _ (by decide)⟩)
def fset (m:Mdl) (i:R) := let t:=corners m i;({t.1,t.2.1,t.2.2}:Finset V)
def embed (j:Z) : V:=Fin.castAdd 10 j
def core (i:Fin 16) : R:=Fin.castAdd 10 i
def rim (i:I) : R:=Fin.natAdd 16 i
def owner (i:I) : V:=Fin.natAdd 14 i
def head (i:Fin 8) : R:=Fin.castAdd 18 i
def tail (i:Fin 18) : R:=Fin.natAdd 8 i
def part (b:Bool) (i:Fin 4) : Fin 8:=if b then Fin.natAdd 4 i else Fin.castAdd 4 i
def center (m:Mdl) (b:Bool) : V:=(corners m (head (part b 0))).1

theorem centered : ∀(m:Mdl)(b:Bool),∃j:Fin 4,center m b=embed (deep j) := by native_decide
def charge (m:Mdl) (i:Fin 18) : DiskCovering.N30.Lower.B16.K12.TwelveAreaPrice.Fee:=
  DiskCovering.N30.Lower.B16.K10.TenFourData.charges[(enc m (tail i))/15625]?.getD ⟨0,0,0,0,0,0⟩
def weight (m:Mdl) (i:Fin 8) : ℚ:=if (enc m (head i))/15625=0 then 1/4 else 0
def edge (a b:V) : Edge:=(min a b,max a b)
def side (m:Mdl) (j:Fin 8):=let t:=corners m (head j);edge t.2.1 t.2.2
def coeff (m:Mdl) (i:Fin 18) (e:Edge) : ℚ :=
  let t:=corners m (tail i);let w:=charge m i
  (if e=edge t.2.2 t.2.1 then w.x else 0)+(if e=edge t.1 t.2.2 then w.y else 0)+(if e=edge t.2.1 t.1 then w.z else 0)

set_option maxRecDepth 100000 in
theorem coefficients : ∀m:Mdl,∀e:Edge,
    (∑i:Fin 18,coeff m i e)=∑j:Fin 8,if e=side m j then weight m j else 0 := by native_decide

def report (m:Mdl) : Prop :=
  (∀b:Bool,∀j:Fin 4,(corners m (head (part b j))).1=center m b) ∧
  (∀b:Bool,∀i:R,center m b∈fset m i ↔ ∃j:Fin 4,i=head (part b j)) ∧
  (∀j:I,(corners m (rim j)).1=owner j ∧ fset m (rim j)={owner j,embed (shell j),embed (shell (j+1))}) ∧
  (∀i:Fin 18,(charge m i).a=(if 16≤(tail i).val then -0.64 else 0) ∧ (charge m i).b=0 ∧ 0≤(charge m i).cap) ∧
  (∑i:Fin 18,(charge m i).cap)+(∑j:Fin 8,(1-4*weight m j))<24.53

instance (m:Mdl) : Decidable (report m):=by unfold report;infer_instance

theorem verified : ∀m:Mdl,report m := by native_decide

set_option maxRecDepth 100000 in
theorem scalar_gate : DiskCovering.N30.Lower.B16.K10.TenFourData.charges.all DiskCovering.N30.Lower.B16.K12.TwelveAreaPriceFast.checkFast=true := by native_decide

private theorem range : ∀m:Mdl,∀i:Fin 18,(enc m (tail i))/15625<DiskCovering.N30.Lower.B16.K10.TenFourData.charges.size := by native_decide

theorem scalar (m:Mdl) (i:Fin 18) : DiskCovering.N30.Lower.B16.K12.TwelveAreaPriceFast.checkFast (charge m i)=true := by
  have h:=range m i
  have all:=Array.all_eq_true.mp scalar_gate _ h
  simpa [charge,h] using all

def product (m:Mdl) (i:Fin 18) (d:Edge→ℝ) : ℝ :=
  let t:=corners m (tail i);let w:=charge m i
  (w.x:ℝ)*d (edge t.2.2 t.2.1)+(w.y:ℝ)*d (edge t.1 t.2.2)+(w.z:ℝ)*d (edge t.2.1 t.1)

theorem cancel (m:Mdl) (d:Edge→ℝ) : (∑i:Fin 18,product m i d)=∑j:Fin 8,(weight m j:ℝ)*d (side m j) := by
  have term (u:Edge) (w:ℚ) : (∑e:Edge,((if e=u then w else 0:ℚ):ℝ)*d e)=(w:ℝ)*d u := by
    calc (∑e:Edge,((if e=u then w else 0:ℚ):ℝ)*d e)
        = ∑e:Edge,if e=u then (w:ℝ)*d e else 0 := Finset.sum_congr rfl fun e _=>by by_cases h : e=u <;> simp [h]
      _ = (w:ℝ)*d u := by rw [Finset.sum_ite_eq'];simp
  have one (i:Fin 18) : (∑e:Edge,(coeff m i e:ℝ)*d e)=product m i d := by
    simp only [coeff,product,Rat.cast_add,add_mul,Finset.sum_add_distrib,term]
  have rel (e:Edge) : (∑i:Fin 18,(coeff m i e:ℝ))=∑j:Fin 8,if e=side m j then (weight m j:ℝ) else 0 := by
    have h:=congrArg (Rat.cast (K:=ℝ)) (coefficients m e)
    rw [Rat.cast_sum,Rat.cast_sum] at h
    refine h.trans (Finset.sum_congr rfl fun j _=>?_)
    by_cases hj : e=side m j <;> simp [hj]
  simp_rw [←one]
  rw [Finset.sum_comm]
  simp_rw [←Finset.sum_mul,rel,Finset.sum_mul,ite_mul,zero_mul]
  rw [Finset.sum_comm]
  simp

def agrees (k:DiskCovering.N30.Lower.B17.Base16.B16.TenCatalogue.Mdl) (m:Mdl) :=
  (Finset.univ:Finset (Fin 16)).image (fun i=>fset m (core i))=(DiskCovering.N30.Lower.B17.Base16.B16.TenBinding.faces k).image (Finset.image embed)

instance (k:DiskCovering.N30.Lower.B17.Base16.B16.TenCatalogue.Mdl) (m:Mdl) : Decidable (agrees k m):=by unfold agrees;infer_instance

set_option maxRecDepth 100000 in
private theorem codes : ∀k:DiskCovering.N30.Lower.B17.Base16.B16.TenCatalogue.Mdl,1<(DiskCovering.N30.Lower.B17.Base16.B16.TenCatalogue.few k).card →
    let n:=(lookup[k.val]?.getD 0).toNat
    if h:n-1<3889 then 0<n ∧ agrees k ⟨n-1,h⟩ else False := by native_decide

theorem «matches» {k:DiskCovering.N30.Lower.B17.Base16.B16.TenCatalogue.Mdl} (two:1<(DiskCovering.N30.Lower.B17.Base16.B16.TenCatalogue.few k).card) : ∃m:Mdl,agrees k m := by
  have h:=codes k two
  dsimp only at h
  by_cases hc : (lookup[k.val]?.getD 0).toNat-1<3889
  · rw [dite_eq_left hc] at h
    exact ⟨_,h.2⟩
  · rw [dite_eq_right hc] at h
    exact h.elim

end
end DiskCovering.N30.Lower.B17.Base16.B16.TenFourModels
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.TenIndex
open DiskCovering.N30.Lower.B17.Base16.B16.TenForm (I J Form colorAt around)
open scoped BigOperators

def keys : Array Int := ((DiskCovering.N30.Lower.B16.K10.TenIndexData.deltas.decode.getD #[]).foldl
  (fun (acc:Int×Array Int) (d:Int)=>let s:=acc.1+d;(s,acc.2.push s)) (0,#[])).2
def readings := DiskCovering.N30.Lower.B16.K10.TenIndexData.frames.decode.getD #[]
def classNo : DiskCovering.N30.Lower.B17.Base16.B16.TenCore.Kind→ℕ
  | .diamond=>0 | .paw=>1 | .path=>2 | .claw=>3

def station (F:Form) (i:I) : ℕ :=
  (∑d∈around F i,2^d.val)+(if i∈F.active then 16*(colorAt F i (F.hops i)).val else 0)
def packed (s:I→ℕ) (root:I) : ℕ := ∑j:I,s (root+j)*2^(6*j.val)
def origin (s:I→ℕ) : I := (List.finRange 10).foldl
  (fun (b:I) (i:I)=>if packed s i<packed s b then i else b) 0

structure Frame where
  model : ℕ
  shift : I
  direction : ℕ
  deepOrder : ℕ

def index (F:Form) : Frame :=
  let row:=List.ofFn (station F)
  let digit:=fun (i:I)=>row.getD i.val 0
  let root:=origin digit
  let quad:=(DiskCovering.N30.Lower.B17.Base16.B16.ElevenShell.bands F.active).filter (fun u=>u.2.val=3)
  let sig:=packed digit root+2^60*(2*classNo F.kind+if F.flip && decide quad.Nonempty then 1 else 0)
  let d:=DiskCovering.N30.Lower.B17.Base16.B16.ElevenPathCatalogue.search keys readings sig 20 0 keys.size
  if d=0 then ⟨9526,0,0,0⟩ else
    let raw:=d-1
    ⟨raw/480,root+⟨raw/48%10, Nat.mod_lt _ (by decide)⟩,raw/24%2,raw%24⟩

def permutation (q:ℕ) (j:J) : J :=
  ((#[0,1,2,3,0,1,3,2,0,2,1,3,0,2,3,1,0,3,1,2,0,3,2,1,1,0,2,3,1,0,3,2,1,2,0,3,1,2,3,0,1,3,0,2,1,3,2,0,2,0,1,3,2,0,3,1,2,1,0,3,2,1,3,0,2,3,0,1,2,3,1,0,3,0,1,2,3,0,2,1,3,1,0,2,3,1,2,0,3,2,0,1,3,2,1,0]:Array J)[4*(q%24)+j.val]?.getD 0)

theorem perm_injective (q:ℕ) : Function.Injective (permutation q) := by
  have all:∀i:Fin 24,Function.Injective (permutation i.val):=by decide +kernel
  let i:Fin 24:=⟨q%24,Nat.mod_lt _ (by decide)⟩
  have eq:permutation q=permutation i.val:=by funext j;simp [permutation,i]
  rw [eq];exact all i

def verifies (F:Form) : Bool :=
  let r:=index F
  if h:r.model<9526 then decide ((DiskCovering.N30.Lower.B17.Base16.B16.TenBinding.faces ⟨r.model,h⟩).image
    (Finset.image (DiskCovering.N30.Lower.B17.Base16.B16.TenBinding.move r.shift r.direction (permutation r.deepOrder)))=DiskCovering.N30.Lower.B17.Base16.B16.TenForm.code F) else false

theorem sound {F:Form} (h:verifies F=true) : ∃(m:DiskCovering.N30.Lower.B17.Base16.B16.TenCatalogue.Mdl)(s:I)(a:ℕ)(p:J→J),
    Function.Injective p ∧ (DiskCovering.N30.Lower.B17.Base16.B16.TenBinding.faces m).image (Finset.image (DiskCovering.N30.Lower.B17.Base16.B16.TenBinding.move s a p))=DiskCovering.N30.Lower.B17.Base16.B16.TenForm.code F := by
  dsimp only [verifies] at h
  by_cases hc : (index F).model<9526
  · rw [dite_eq_left hc] at h
    exact ⟨_,_,_,_,perm_injective _,of_decide_eq_true h⟩
  · rw [dite_eq_right hc] at h
    contradiction

end DiskCovering.N30.Lower.B17.Base16.B16.TenIndex
end
