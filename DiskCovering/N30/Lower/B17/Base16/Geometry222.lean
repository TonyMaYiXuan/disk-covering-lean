module

public import DiskCovering.N30.Lower.B15.PositiveCells.FourCliques
meta import DiskCovering.N30.Lower.B15.PositiveCells.FourCliques
public import DiskCovering.N30.Lower.B17.Base16.Geometry218
meta import DiskCovering.N30.Lower.B17.Base16.Geometry218
public import DiskCovering.N30.Lower.B17.Base16.Geometry221
meta import DiskCovering.N30.Lower.B17.Base16.Geometry221
public import DiskCovering.N30.Lower.B17.Base16.OriginalText
meta import DiskCovering.N30.Lower.B17.Base16.OriginalText
public import DiskCovering.N30.Lower.Classification.B17Profile.ThreeStars
meta import DiskCovering.N30.Lower.Classification.B17Profile.ThreeStars
public import DiskCovering.N30.Lower.Classification.ThreeEdge.BoundaryBudget
meta import DiskCovering.N30.Lower.Classification.ThreeEdge.BoundaryBudget

@[expose] public section
section
namespace DiskCovering.N30.Lower.B17.Base16.B16.ElevenCore
open Root (radius_lt_upperRadius)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary
open DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.N30.Lower.B16.StarFaceGeometry DiskCovering.N30.Lower.B16.Individual DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ)
local notation "D" => M.diagram
local notation "deep" => deepSites M.diagram.center
local notation "inCore" => layer D (interiorSites M.diagram.center) 3

structure Physical (x y z : Fin M.diagram.m) : Prop where
  distinct : x≠y ∧ x≠z ∧ y≠z
  names : deep={x,y,z}
  connected : edgeCount D x y z=2 ∨ edgeCount D x y z=3
  degrees : ∀a∈deep,4≤DiskCovering.N30.Lower.B16.Individual.StarPayments.degree D a ∧ DiskCovering.N30.Lower.B16.Individual.StarPayments.degree D a≤9
  coreCount : ((layer M.diagram (interiorSites M.diagram.center) 3).card)=15
  capCount : (shellTriangles D).card≤6
  census : (shellTriangles D).card+DiskCovering.N30.Lower.B16.Individual.StarPayments.degree D x+DiskCovering.N30.Lower.B16.Individual.StarPayments.degree D y+DiskCovering.N30.Lower.B16.Individual.StarPayments.degree D z+
    (if edgeCount D x y z=3 then 1 else 0)=15+2*edgeCount D x y z
  filled : (∃f:M.diagram.Face,f.val=deep) ↔ edgeCount D x y z=3
  ridges : ∀a∈deep,∀b∈deep,VoronoiAdjacent M.diagram.center a b →
    ((DiskCovering.N30.Lower.B16.StarFaceGeometry.star M.diagram.center a∩DiskCovering.N30.Lower.B16.StarFaceGeometry.star M.diagram.center b).card=2 ∧
      ∀f∈DiskCovering.N30.Lower.B16.StarFaceGeometry.star M.diagram.center a∩DiskCovering.N30.Lower.B16.StarFaceGeometry.star M.diagram.center b,f∈inCore ∧ (f.val=deep ∨ ∃s∈shellSites M.diagram.center,f.val={a,b,s}))

variable (P : Data M.diagram.center (originalBlock M.root)) (T : DiskCovering.N30.Lower.B17.Base16.B16.OriginalTrace.Trace M P)

include T in
/-- The actual eleven-rim fifteen-face core has either a path of three deep
vertices or a filled triangle. Every deep edge has its two true faces. -/
theorem physical (hm : M.diagram.m=30) (hb : M.diagram.B=16) (hk : P.size=11) : ∃x y z,Physical M x y z := by
  have ds : ((deepSites M.diagram.center).card)=3:=by have partition:=T.partition;omega
  obtain ⟨x,y,z,xy,xz,yz,names⟩:=Finset.card_eq_three.mp ds
  have dx : x∈deep:=by rw [names];simp
  have dy : y∈deep:=by rw [names];simp
  have dz : z∈deep:=by rw [names];simp
  let E:=edgeCount D x y z
  have next (v:Fin M.diagram.m) (hv:v∈deep) : ∃u∈deep,VoronoiAdjacent M.diagram.center v u := by
    by_contra! none
    have eq:=DiskCovering.N30.Lower.B17.Base16.B16.TwelveCore.connected M hm hb {v} (Finset.singleton_subset_iff.mpr hv) (Finset.singleton_nonempty v) (by
      intro a h b db ad
      exact (none b db (Finset.mem_singleton.mp h ▸ ad)).elim)
    have size:=congrArg Finset.card eq
    rw [Finset.card_singleton,ds] at size
    omega
  have edges : E=2 ∨ E=3 := by
    have xOut:=next x dx
    have yOut:=next y dy
    have zOut:=next z dz
    rw [names] at xOut yOut zOut
    simp only [Finset.mem_insert,Finset.mem_singleton] at xOut yOut zOut
    dsimp only [E,edgeCount]
    by_cases a:VoronoiAdjacent M.diagram.center x y <;> by_cases b:VoronoiAdjacent M.diagram.center x z <;> by_cases c:VoronoiAdjacent M.diagram.center y z
    all_goals simp only [a,b,c,ite_true,ite_false]
    all_goals try decide
    all_goals exfalso
    all_goals first
      | obtain ⟨u,hu,ad⟩:=xOut;rcases hu with rfl|rfl|rfl <;> first | exact ad.1 rfl | exact a ad | exact b ad
      | obtain ⟨u,hu,ad⟩:=yOut;rcases hu with rfl|rfl|rfl <;> first | exact ad.1 rfl | exact a ad.symm | exact c ad
      | obtain ⟨u,hu,ad⟩:=zOut;rcases hu with rfl|rfl|rfl <;> first | exact ad.1 rfl | exact b ad.symm | exact c ad.symm
  have degrees (v:Fin M.diagram.m) (hv:v∈deep): 4≤DiskCovering.N30.Lower.B16.Individual.StarPayments.degree D v ∧ DiskCovering.N30.Lower.B16.Individual.StarPayments.degree D v≤9 :=
    ⟨interior_degree_at_least_four M.diagram.normalizedCover M.diagram.prepared.private_points v (mem_interiorSites.mp (Finset.mem_sdiff.mp hv).1),
      DiskCovering.N30.Lower.B17.Base16.B16.DeepLinkBudget.degree_le_nine D hm hb (M.diagram.rho_lt.trans radius_lt_upperRadius) hv⟩
  have fifteen : ((layer M.diagram (interiorSites M.diagram.center) 3).card)=15 := by
    have census:=T.marked.shape.partition
    have facesCount:=T.marked.shape.faces
    rw [←DiskCovering.N30.Lower.B16.Individual.RimFlux.count_eq D] at facesCount
    have eq : inCore=faces M.diagram.center (originalBlock M.root) := by ext f;simp only [core_iff,faces,Finset.mem_filter,Finset.mem_univ,true_and,T.full]
    rw [eq];omega
  have census:=triple_census D xy xz yz names
  rw [fifteen] at census
  change (shellTriangles D).card+DiskCovering.N30.Lower.B16.Individual.StarPayments.degree D x+DiskCovering.N30.Lower.B16.Individual.StarPayments.degree D y+DiskCovering.N30.Lower.B16.Individual.StarPayments.degree D z+
    (if E=3 then 1 else 0)=15+2*E at census
  have tri (h:E=3) : VoronoiAdjacent M.diagram.center x y ∧ VoronoiAdjacent M.diagram.center x z ∧ VoronoiAdjacent M.diagram.center y z := by
    dsimp [E,edgeCount] at h
    split_ifs at h <;> first | omega | exact ⟨by assumption,by assumption,by assumption⟩
  have cap : (shellTriangles D).card≤6 := by
    have cx:=(degrees x dx).1;have cy:=(degrees y dy).1;have cz:=(degrees z dz).1
    rcases edges with h|h
    · have no : ¬(DiskCovering.N30.Lower.B16.Individual.StarPayments.degree D x=4 ∧ DiskCovering.N30.Lower.B16.Individual.StarPayments.degree D y=4 ∧ DiskCovering.N30.Lower.B16.Individual.StarPayments.degree D z=4) := by
        rintro ⟨a,b,c⟩
        have bound:=DiskCovering.N30.Lower.B17.Base16.B16.IndependentStars.deep_fours M P T hm hb
        have all : (deepSites M.diagram.center).filter (fun v=>DiskCovering.N30.Lower.B16.Individual.StarPayments.degree D v=4)=deep := by
          apply Finset.Subset.antisymm (Finset.filter_subset _ _)
          intro v hv
          refine Finset.mem_filter.mpr ⟨hv,?_⟩
          rw [names,Finset.mem_insert,Finset.mem_insert,Finset.mem_singleton] at hv
          rcases hv with rfl|rfl|rfl <;> assumption
        rw [all,ds] at bound
        omega
      rw [h] at census
      split_ifs at census <;> omega
    · obtain ⟨ab,ac,bc⟩:=tri h
      have low {a b:Fin M.diagram.m} (da:a∈deep) (db:b∈deep) (edge:VoronoiAdjacent M.diagram.center a b) :
          ¬(DiskCovering.N30.Lower.B16.Individual.StarPayments.degree D a=4 ∧ DiskCovering.N30.Lower.B16.Individual.StarPayments.degree D b=4) := by
        rintro ⟨va,vb⟩
        exact Classification.Quadrilateral.no_adjacent_four M (Finset.mem_sdiff.mp da).1 (Finset.mem_sdiff.mp db).1 va vb edge
      have ab':=low dx dy ab;have ac':=low dx dz ac;have bc':=low dy dz bc
      rw [h] at census
      split_ifs at census <;> omega
  refine ⟨x,y,z,⟨xy,xz,yz⟩,names,edges,degrees,fifteen,cap,census,?_,?_⟩
  · constructor
    · rintro ⟨f,eq⟩
      have ex:=Classification.NineShellEars.face_adjacent D f xy (eq.symm ▸ dx) (eq.symm ▸ dy)
      have ey:=Classification.NineShellEars.face_adjacent D f xz (eq.symm ▸ dx) (eq.symm ▸ dz)
      have ez:=Classification.NineShellEars.face_adjacent D f yz (eq.symm ▸ dy) (eq.symm ▸ dz)
      simp [edgeCount,ex,ey,ez]
    · intro h
      obtain ⟨ab,ac,bc⟩:=tri h
      obtain ⟨f,eq⟩:=DiskCovering.Geometry.UnitDiskVoronoi.VoronoiNoSeparatingTriangle.normalized_three_cycle_is_face M.diagram.normalizedCover M.diagram.prepared.private_points ab bc ac.symm
      exact ⟨f,eq.trans names.symm⟩
  · intro a da b db edge
    have eq : DiskCovering.N30.Lower.B16.StarFaceGeometry.star M.diagram.center a∩DiskCovering.N30.Lower.B16.StarFaceGeometry.star M.diagram.center b=Finset.univ.filter (fun f:M.diagram.Face=>a∈f.val ∧ b∈f.val) := by ext f;simp
    refine ⟨eq.symm ▸ DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink.interior_pair_faces_card M.diagram.normalizedCover (mem_interiorSites.mp (Finset.mem_sdiff.mp da).1) edge,?_⟩
    intro f hf
    obtain ⟨fa,fb⟩:=Finset.mem_inter.mp hf
    have hitA:=(mem_star f a).mp fa;have hitB:=(mem_star f b).mp fb
    have core:=at_deep D da hitA
    refine ⟨core,?_⟩
    by_cases inside:f.val⊆deep
    · exact Or.inl (Finset.eq_of_subset_of_card_le inside (by rw [ds,f.card]))
    · obtain ⟨s,fs,nondeep⟩:=Finset.not_subset.mp inside
      have si:=(core_iff D f).mp core fs
      have sh : s∈shellSites M.diagram.center:=by by_contra ns;exact nondeep (Finset.mem_sdiff.mpr ⟨si,ns⟩)
      exact Or.inr ⟨s,sh,face_vertices_of_three M.diagram.normalizedCover f edge.1
        (fun h=>nondeep (h ▸ da)) (fun h=>nondeep (h ▸ db)) hitA hitB fs⟩

def ports (a b : Fin M.diagram.m) : Finset (Fin M.diagram.m) := by
  classical
  exact (shellSites M.diagram.center).filter fun s =>
    VoronoiAdjacent M.diagram.center a s ∧ VoronoiAdjacent M.diagram.center b s

/-- Every common shell neighbour gives the actual triangle on that ridge,
and the two original opposite faces exhaust the ports. A triangular deep
core has one shell port at each edge, while a deep path has two. -/
theorem port_count {x y z:Fin M.diagram.m} (H : Physical M x y z) {a b:Fin M.diagram.m}
    (da:a∈deep) (db:b∈deep) (edge:VoronoiAdjacent M.diagram.center a b) :
    (ports M a b).card=(if edgeCount D x y z=3 then 1 else 2) ∧
    ∀s∈ports M a b,∃f:M.diagram.Face,f.val={a,b,s} ∧ f∈inCore := by
  classical
  let R:=DiskCovering.N30.Lower.B16.StarFaceGeometry.star M.diagram.center a∩DiskCovering.N30.Lower.B16.StarFaceGeometry.star M.diagram.center b
  let C:=R.filter (fun f:M.diagram.Face=>f.val=deep)
  let U:=R \ C
  let name:=fun s:Fin M.diagram.m=>({a,b,s}:Finset (Fin M.diagram.m))
  have no {u:Fin M.diagram.m} (hu:u∈deep) {s:Fin M.diagram.m} (hs:s∈shellSites M.diagram.center) : u≠s:=fun eq=>(Finset.mem_sdiff.mp hu).2 (eq.symm ▸ hs)
  have real (s:Fin M.diagram.m) (hs:s∈ports M a b) : ∃f:M.diagram.Face,f.val=name s ∧ f∈inCore := by
    obtain ⟨_,as',bs⟩:=Finset.mem_filter.mp hs
    obtain ⟨f,eq⟩:=DiskCovering.Geometry.UnitDiskVoronoi.VoronoiNoSeparatingTriangle.normalized_three_cycle_is_face M.diagram.normalizedCover M.diagram.prepared.private_points edge bs as'.symm
    exact ⟨f,eq,at_deep D da (eq.symm ▸ Finset.mem_insert_self _ _)⟩
  have inj : Set.InjOn name (ports M a b : Set (Fin M.diagram.m)) := by
    intro u hu v _ same
    have h : u∈name v:=same ▸ (by simp [name] : u∈name u)
    have sh:=(Finset.mem_filter.mp hu).1
    rcases (by simpa only [name,Finset.mem_insert,Finset.mem_singleton] using h : u=a ∨ u=b ∨ u=v)
      with u1|u2|uv
    · exact ((no da sh) u1.symm).elim
    · exact ((no db sh) u2.symm).elim
    · exact uv
  have eq : U.image Subtype.val=(ports M a b).image name := by
    ext g
    constructor
    · intro h
      obtain ⟨f,hf,rfl⟩:=Finset.mem_image.mp h
      obtain ⟨inR,notC⟩:=Finset.mem_sdiff.mp hf
      obtain ⟨_,fdeep|⟨s,sh,es⟩⟩:=(H.ridges a da b db edge).2 f inR
      · exact (notC (Finset.mem_filter.mpr ⟨inR,fdeep⟩)).elim
      · have ms : s∈f.val:=by rw [es];simp
        have ia:=(mem_star f _).mp (Finset.mem_inter.mp inR).1
        have ib:=(mem_star f _).mp (Finset.mem_inter.mp inR).2
        exact Finset.mem_image.mpr ⟨s,Finset.mem_filter.mpr ⟨sh,Classification.NineShellEars.face_adjacent D f (no da sh) ia ms,
          Classification.NineShellEars.face_adjacent D f (no db sh) ib ms⟩,es.symm⟩
    · intro h
      obtain ⟨s,hs,rfl⟩:=Finset.mem_image.mp h
      obtain ⟨f,es,_⟩:=real s hs
      have ins : f∈R := by
        apply Finset.mem_inter.mpr
        exact ⟨(mem_star _ _).mpr (by rw [es];simp [name]),(mem_star _ _).mpr (by rw [es];simp [name])⟩
      exact Finset.mem_image.mpr ⟨f,Finset.mem_sdiff.mpr ⟨ins,fun hC=>by
        have fd:=(Finset.mem_filter.mp hC).2
        have fs : s∈f.val:=by rw [es];simp [name]
        exact (Finset.mem_sdiff.mp (fd ▸ fs)).2 (Finset.mem_filter.mp hs).1⟩,es⟩
  have count:=congrArg Finset.card eq
  rw [Finset.card_image_of_injective _ Subtype.val_injective,Finset.card_image_of_injOn inj] at count
  refine ⟨?_,real⟩
  have total:=(H.ridges a da b db edge).1
  have split:=Finset.card_sdiff_add_card_eq_card (show C⊆R from Finset.filter_subset _ _)
  change U.card+C.card=R.card at split
  change R.card=2 at total
  by_cases e:edgeCount D x y z=3
  · obtain ⟨f,id⟩:=H.filled.mpr e
    have setEq : C={f} := by
      ext g
      constructor
      · intro hC
        exact Finset.mem_singleton.mpr (Subtype.ext ((Finset.mem_filter.mp hC).2.trans id.symm))
      · intro hC
        obtain rfl:=Finset.mem_singleton.mp hC
        exact Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨(mem_star _ _).mpr (id.symm ▸ da),
          (mem_star _ _).mpr (id.symm ▸ db)⟩,id⟩
    rw [setEq,Finset.card_singleton] at split
    rw [ite_eq_left e]
    omega
  · have empty : C=∅:=Finset.eq_empty_iff_forall_notMem.mpr (fun f hf=>e (H.filled.mp ⟨f,(Finset.mem_filter.mp hf).2⟩))
    rw [empty,Finset.card_empty] at split
    rw [ite_eq_right e]
    omega

end
end DiskCovering.N30.Lower.B17.Base16.B16.ElevenCore
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Eleven.Supplement
open DiskCovering.N30.Lower.B16.LongCells (MinimumCell)
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.ShortSeparator Classification.MinimumStress Classification.MinimumWeights
open Classification.FaceStressModel
open B15.PositiveCells DiskCovering.N30.Lower.B16.Leaf.Price Leaf.Price DiskCovering.N30.Lower.B16.StarFaceGeometry DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double Double.Source DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open Energy.Graph.IntegerGram DiskCovering.N30.Lower.B16.Individual.Hermitian DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
open scoped BigOperators
noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ) {w : Leg (Classification.MinimumStress.original M).val → ℝ}
variable {C : MinimumCell M w} {h : C.band = .six} {P f g}
variable {F : Double.PairedTen.Six M C h P f g} {rev : Bool}
variable (R : Ring ((Classification.MinimumStress.original M).val) ((((Classification.MinimumStress.original M).val).boundary.next) C.first) P.middle) (K : SixPacket M F false rev) (hb : (((Classification.MinimumStress.original M).val).B) = 16)
local notation "V" => DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.vertex M R (rev:=rev) hb
local notation "W" => DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.digits R rev
local notation "Z" => DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.points M R K hb

/-- Join disjoint sets of actual collar and inner faces after computing their
areas. Internal vertices may coincide with unrelated rim sites. -/
theorem partition_paid (hn : (((Classification.MinimumStress.original M).val).m)=30) (hk : R.K=11) (z : Site → Point)
    (collar : ∀ u : Site, u.val < 70 → z u = Z u) {j d : ℕ} {ts : List Tri} (e : (((Classification.MinimumStress.original M).val).Face))
    (L : RealFaces M z rev ts) (inside : L.selected ⊆ DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Eleven.innerStar R (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.index R rev j))
    (patch : DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.isPatch W (Short.outerFaces W j) = true)
    (count : (Short.outerFaces W j).length + ts.length = d)
    (degree : (neighbors (((Classification.MinimumStress.original M).val).center) (R.shell (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.index R rev j))).card = d) (small : d=4 ∨ d=5) :
    Fits z (optimalRadius M.count) (FaceBill.charge ⟨true,ts,((15-ts.length : ℕ):ℚ)*triCap⟩) ∧
    Fits z (optimalRadius M.count) (FaceBill.charge ⟨false,Short.outerFaces W j ++ ts,Short.starRate d⟩) := by
  let outer := Short.outerFaces W j
  let u := R.shell (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.index R rev j)
  have ub : V (Short.middle j) = u := DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.shell_name M R hb j
  obtain ⟨dup,ok⟩ := Bool.and_eq_true_iff.mp patch
  have band (t : Tri) (ht : t ∈ outer) := Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok t ht)
  obtain ⟨B,names⟩ := Short.record_faces M R K hb hk z collar outer e (by
    intro t ht v hv
    simpa only [DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.digits,List.length_ofFn] using List.all_eq_true.mp (band t ht).2 v hv)
    (by intro t ht; exact DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.signed_face M R K hb (of_decide_eq_true (band t ht).1))
    (of_decide_eq_true dup)
  have inBand (f : (((Classification.MinimumStress.original M).val).Face)) (hf : f ∈ B.selected) : f ∈ collarSet R ∧ f ∈ DiskCovering.N30.Lower.B16.StarFaceGeometry.star (((Classification.MinimumStress.original M).val).center) u := by
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hf)
    obtain ⟨g,hg,p⟩ := DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.registered_face M R K hb (of_decide_eq_true (band t ht).1)
    have m := B.marks t ht
    rw [names] at m
    have eq : B.face t = g := by apply Subtype.ext; rw [mark_names m,mark_names p]
    have occurs := of_decide_eq_true (List.mem_filter.mp ht).2
    refine ⟨eq.symm ▸ hg,(mem_star _ _).mpr ?_⟩
    rw [mark_names m,← ub]
    simp only [corners,List.mem_cons,List.not_mem_nil,or_false] at occurs
    rcases occurs with h | h | h <;> rw [h] <;> simp
  have lc : L.selected.card = ts.length := by
    rw [RealFaces.selected,List.toFinset_card_of_nodup L.distinct,List.length_map]
  have bc : B.selected.card = outer.length := by
    rw [RealFaces.selected,List.toFinset_card_of_nodup B.distinct,List.length_map]
  have only : L.selected ⊆ Finset.univ \ collarSet R := by
    intro f hf
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp (inside hf)).2⟩
  constructor
  · apply complement_paid M R K hb L hk hn collar only
    let E := Finset.univ \ collarSet R
    have total := (diagram_faces (Classification.MinimumStress.original M).val).2
    have all : Fintype.card (((Classification.MinimumStress.original M).val).Face) = 42 := by
      have eq : Fintype.card (((Classification.MinimumStress.original M).val).Face) = (((Classification.MinimumStress.original M).val).faces.card) := Fintype.card_coe _
      omega
    have card : (E \ L.selected).card = 15-ts.length := by
      dsimp only [E]
      rw [Finset.card_sdiff_of_subset only,Finset.card_sdiff_of_subset (Finset.subset_univ _),
        Finset.card_univ,all,collar_size R hb,hk,lc]
    have bound := region_cap M (E \ L.selected)
    rw [card] at bound
    simpa only [Rat.cast_mul,Rat.cast_natCast] using bound
  · have disj : Disjoint B.selected L.selected := Finset.disjoint_left.mpr
      (fun {f} hf hi => (Finset.mem_sdiff.mp (inside hi)).2 (inBand f hf).1)
    have sub : B.selected ∪ L.selected ⊆ DiskCovering.N30.Lower.B16.StarFaceGeometry.star (((Classification.MinimumStress.original M).val).center) u := by
      intro f hf
      rcases Finset.mem_union.mp hf with outer | inner
      · exact (inBand f outer).2
      · exact (Finset.mem_sdiff.mp (inside inner)).1
    have hi := R.interior (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.index R rev j)
    have sg := (star_card (((Classification.MinimumStress.original M).val).normalizedCover) (DiskCovering.Geometry.Rod.TwoLayerBoundaryCount.mem_interiorSites.mp hi)).trans degree
    have full : B.selected ∪ L.selected = DiskCovering.N30.Lower.B16.StarFaceGeometry.star (((Classification.MinimumStress.original M).val).center) u := Finset.eq_of_subset_of_card_le sub
      (by rw [Finset.card_union_of_disjoint disj,bc,lc,sg]; exact count.ge)
    have sum := Finset.sum_union (f:=B15.PositiveCells.OriginalRows.originalArea M) disj
    rw [full] at sum
    simp only [Fits,FaceBill.charge,DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.cost,Bool.false_eq_true,↓reduceIte,Rat.cast_zero,zero_add]
    change valuation z ((outer ++ ts).flatMap triangle) ≤ 8*((optimalRadius M.count)^2*((Short.starRate d : ℚ):ℝ))
    rw [List.flatMap_append]
    dsimp only [valuation]
    rw [value_append]
    change valuation z (outer.flatMap triangle) + valuation z (ts.flatMap triangle) ≤ _
    rw [B.value,L.value]
    rcases small with rfl | rfl
    · have upper := four_limit M u hi degree
      change _ ≤ 8*((optimalRadius M.count)^2*(4:ℝ))
      linarith only [sum,upper]
    · have upper := charged_star M hi degree.le
      rw [sg,ite_eq_right (by dsimp only [u]; omega : (neighbors (((Classification.MinimumStress.original M).val).center) u).card ≠ 4)] at upper
      dsimp only [Short.starRate]
      rw [ite_eq_right (by omega : (5 : ℕ) ≠ 4)]
      change _ ≤ 8*((optimalRadius M.count)^2*(((5*triCap-27/100:ℚ)):ℝ))
      push_cast at upper ⊢
      linarith only [sum,upper]

end
end DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Eleven.Supplement
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Eleven.Supplement.Short
open DiskCovering.N30.Lower.B16.LongCells (Anchors MinimumCell kind)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.ShortSeparator Classification.MinimumStress Classification.MinimumWeights
open Classification.FaceStressModel
open B15.PositiveCells DiskCovering.N30.Lower.B16.Leaf.Price Leaf.Price DiskCovering.N30.Lower.B16.StarFaceGeometry DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double Double.Source DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open Energy.Graph.IntegerGram DiskCovering.N30.Lower.B16.Individual.Hermitian DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
open scoped BigOperators
noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ) {w : Leg (Classification.MinimumStress.original M).val → ℝ}
variable {C : MinimumCell M w} {h : C.band = .six} {P f g}
variable {F : Double.PairedTen.Six M C h P f g} {rev : Bool}
variable (R : Ring ((Classification.MinimumStress.original M).val) ((((Classification.MinimumStress.original M).val).boundary.next) C.first) P.middle) (K : SixPacket M F false rev) (hb : (((Classification.MinimumStress.original M).val).B) = 16)
local notation "V" => DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.vertex M R (rev:=rev) hb
local notation "W" => DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.digits R rev
local notation "Z" => DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.points M R K hb

include K hb in
/-- Excludes every single-inner-face shell chart on its own original rim.
The only new point is the witness of the unique original inner triangle. -/
theorem reject (hn : M.diagram.m = 30) (hB : M.diagram.B = 16) (S : DiskCovering.N30.Lower.B16.LongCells.ReactionSum.Gaps M w)
    (A : Anchors M w) (two : C.inside = 2) (hk : R.K = 11) (fill : DiskCovering.N30.Lower.B17.Base16.B16.LongCells.CapThree.Filling (Classification.MinimumStress.original M).val P 0)
    (loads : ∀ u : RunPort R, u.1 ≠ R.mark → loadedPort M R u)
    {j d : ℕ} (hj : j < 11) (off : j ≠ 4)
    (degree : (neighbors (((Classification.MinimumStress.original M).val).center) (R.shell (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.index R rev j))).card = d)
    (small : d = 4 ∨ d = 5) (one : (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Eleven.innerStar R (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.index R rev j)).card = 1)
    (word : W ∈ DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Inside.finalWords) : False := by
  have count := DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Eleven.inner_count R hb (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.index R rev j)
  rw [one,degree,← DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.slot_eq R rev (by omega : j < R.K)] at count
  have faces : d - (W[j]! + 2) = 1 := by omega
  have kind : Kind.plain ∈ shellKinds W j d := by
    simp only [shellKinds,faces,off,false_or]
    have nz : W[j]! ≠ 0 := by rcases small with rfl | rfl <;> omega
    simpa using nz
  obtain defer | ⟨i,match'⟩ := shell_row word hj small kind
  · cases defer.2.1
  obtain ⟨mw,mj,md,mk⟩ := match'
  have short : IsShort (chartAt i.val) := ⟨mk, by rw [mw,mj,md]; omega⟩
  obtain ⟨raw,bills,patch,size,outerL,outerR,validEar,distinct⟩ := read i short
  rw [mw,mj] at raw
  rw [mw,mj,md] at bills
  rw [mw,mj] at patch distinct
  rw [mw,mj,md] at size
  rw [mw] at outerL outerR
  rw [mj] at validEar
  obtain ⟨e,inside,marked⟩ := unique_inner M R hb hk hj one
  let z (v : Site) := if v.val < 70 then Z v else witness M rev e
  have collar (v : Site) (low : v.val < 70) : z v = Z v := ite_eq_left low
  have tip : z (node 70) = witness M rev e := rfl
  have rods := rods_paid M R K hb hk hj z collar e marked tip (by
    intro b; cases b <;> assumption)
  apply impossible M R K hb hn hB S A two fill loads i z mw collar
  intro b mem
  rcases List.mem_append.mp mem with rod | area
  · obtain ⟨r,seen,rfl⟩ := List.mem_map.mp rod
    rw [raw] at seen
    exact rods r seen
  obtain ⟨q,hit,rfl⟩ := List.mem_map.mp area
  rw [bills] at hit
  have valE (v : ℕ) (seen : v ∈ corners (earFace j)) : DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.memberSite R.K v = true := by
    rw [hk]
    exact List.all_eq_true.mp validEar v seen
  have costs := rim_paid M R K hb (M.trace_initial.symm ▸ hn) hk z collar (j:=j) (d:=d)
    [earFace j] e (by intro t ht; rw [List.mem_singleton] at ht; simp [ht,earFace,corners])
    (by intro t ht; rw [List.mem_singleton] at ht; subst t; exact valE)
    (by intro t ht; rw [List.mem_singleton] at ht; subst t; exact ⟨e,inside,marked⟩)
    patch (by simpa only [List.length_append,List.length_cons,List.length_nil] using size)
    distinct degree small
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl | rfl
  · exact costs.1
  · exact costs.2

end
end DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Eleven.Supplement.Short
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.QuadBudget
open Root (upperRadius upperRadiusQ)
open DiskCovering.Geometry.Basic (cross)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.ThreeEdge Classification.ShortSeparator
open Classification.ShortCaps (steps steps_card path_step edgeTurn edgeCross faceFlux full_flux path_injOn)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation DiskCovering.N30.Lower.B16.StarFaceGeometry DiskCovering.N30.Lower.B16.TwoFiveStars
open DiskCovering.N30.Lower.B17.Base16.B16.QuadSupports (scale slope ordinaryOffset row)
open scoped BigOperators
noncomputable section

variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)

structure Cap where
  i : Fin D.B
  j : Fin 6
  C : Classification.ThreeEdge.Cut D i (path D i (row j).span)
  root : D.Face
  leg : D.Face
  pr : C.p∈root.val
  sr : C.s∈root.val
  flank : (D.boundary.owner i∈leg.val ∧ C.p∈leg.val) ∨
    (C.s∈leg.val ∧ D.boundary.owner (path D i (row j).span)∈leg.val)
  middlePair : 2≤(Classification.ThreeEdge.insideSites D C).card

variable (P Q : Cap D)

def Cap.es (L : Cap D) := steps D L.i (row L.j).span
def Cap.fs (L : Cap D) := Classification.ThreeEdge.capFaces D L.C
def Cap.area (L : Cap D) :=
  let a:=D.center (D.boundary.owner L.i)
  let b:=D.center (D.boundary.owner (path D L.i (row L.j).span))
  cross a b+2*Classification.ThreeEdge.cutArea a (D.center L.C.p) (D.center L.C.s) b

private theorem cap_count (hb : D.B=16) :
    (row P.j).span+5≤(P.fs D).card := by
  have h:= (DiskCovering.N30.Lower.B17.Base16.B16.QuadSupports.params P.j).1
  have hi:=P.j.isLt
  obtain ⟨x,hx,y,hy,ne⟩:=Finset.one_lt_card.mp (show 1<(Classification.ThreeEdge.insideSites D P.C).card from P.middlePair)
  exact Classification.ThreeEdge.two_inside_count D (by omega) (by omega) P.C hx hy ne

private theorem cap_account (hb : D.B=16) (hU : D.rho<upperRadius) :
    (∑ f∈P.fs D,faceFlux D f)=(∑ i∈P.es D,edgeCross D i)-P.area D ∧
    (scale:ℝ)*((slope:ℝ)*(∑ i∈P.es D,edgeTurn D i)+((row P.j).offset:ℝ)) ≤
      P.area D+2*D.rho^2*(tax D.rho P.root+tax D.rho P.leg/2) := by
  have h:= (DiskCovering.N30.Lower.B17.Base16.B16.QuadSupports.params P.j).1
  have hi:=P.j.isLt
  have integral := Classification.ThreeEdge.cap_integral D (by omega : 0<(row P.j).span) (by omega) P.C
    (DiskCovering.N30.Lower.B16.Individual.PhysicalFloor.edgeFlux D) (fun a b=>by dsimp [DiskCovering.N30.Lower.B16.Individual.PhysicalFloor.edgeFlux,cross];ring)
  have J:=Classification.ThreeEdge.no_jump D hU (by omega : (row P.j).span≤9) P.C.toChain
  unfold DiskCovering.Geometry.Basic.PrincipalAngleLift.«prefix» DiskCovering.Geometry.Basic.SignedAngle.turn at J
  rw [←Finset.sum_div] at J
  have lift:=(div_left_inj₀ (by positivity : 2*Real.pi≠0)).mp J
  have turn : (∑ j∈P.es D, edgeTurn D j) = DiskCovering.Geometry.Basic.SignedAngle.value
      (D.center (D.boundary.owner P.i)) (D.center (D.boundary.owner (path D P.i (row P.j).span))) := by
    rw [Cap.es,steps,Finset.sum_image (path_injOn D P.i (by omega))]
    simpa only [point,path_step,edgeTurn,Classification.ShortSeparator.path,Function.iterate_zero,id_eq,
      DiskCovering.N30.Lower.Geometry.RadialBoundaryGeometry.next_eq_finRotate D.boundary,Function.iterate_succ_apply'] using lift
  refine ⟨?_,?_⟩
  · change (∑ f∈P.fs D,faceFlux D f)=(∑ j∈P.es D,edgeCross D j)-_ -_ -_ at integral
    dsimp only [Cap.area,Classification.ThreeEdge.cutArea]
    dsimp only [DiskCovering.N30.Lower.B16.Individual.PhysicalFloor.edgeFlux] at integral
    ring_nf at integral ⊢
    linarith only [integral]
  · rw [turn]
    exact DiskCovering.N30.Lower.B17.Base16.B16.QuadSupports.physical D hU P.j P.C.toChain P.root P.leg P.pr P.sr P.flank

/-- Physical face bookkeeping for two cuts. The selected SO flanks may be the
same actual face, since they are charged only half each. -/
structure Separate : Prop where
  regions : Disjoint (P.fs D) (Q.fs D)
  roots : P.root≠Q.root
  retained : ∀ f∈({P.root,Q.root,P.leg,Q.leg}:Finset D.Face), f∉P.fs D∪Q.fs D
  flanks : ∀ f∈({P.leg,Q.leg}:Finset D.Face), f∉({P.root,Q.root}:Finset D.Face)

private theorem taxes (H : Separate D P Q) :
    tax D.rho P.root + tax D.rho Q.root + tax D.rho P.leg/2 + tax D.rho Q.leg/2≤
       ∑ f∈Finset.univ \ (P.fs D∪Q.fs D),tax D.rho f := by
  let F:=Finset.univ \ (P.fs D∪Q.fs D)
  let roots : Finset D.Face := {P.root,Q.root}
  let g : D.Face → ℝ := tax D.rho
  have pos (f : D.Face) : 0≤g f := tax_nonneg D.normalizedCover (Classification.OwnerAreaBudget.positive_radius D) f
  have retained (f : D.Face) (h : f∈({P.root,Q.root,P.leg,Q.leg}:Finset _)) : f∈F :=
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,H.retained f h⟩
  have sub : roots⊆F := by
    intro f hf
    apply retained
    rcases Finset.mem_insert.mp hf with e|e
    · simp [e]
    · simp [Finset.mem_singleton.mp e]
  have leg (f : D.Face) (h : f∈({P.leg,Q.leg}:Finset _)) : g f≤∑ t∈F \ roots,g t := by
    have retainedFace : f∈F := retained f (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    exact Finset.single_le_sum (fun u _ => pos u) (Finset.mem_sdiff.mpr ⟨retainedFace,H.flanks f h⟩)
  have partition:=Finset.sum_sdiff sub (f:=g)
  have totalRoots : (∑ f∈roots,g f)=g P.root+g Q.root := by simp [roots,H.roots]
  rw [totalRoots] at partition
  have a:=leg P.leg (by simp)
  have b:=leg Q.leg (by simp)
  change g P.root+g Q.root+g P.leg/2+g Q.leg/2≤∑ f∈F,g f
  linarith only [a,b,partition]

/-- Two separated two-site cuts cannot occur on a sixteen-owner,
thirty-center original cover, with arbitrary residual faces and angles. -/
theorem impossible (hm : D.m=30) (hb : D.B=16) (hU : D.rho<upperRadius) (H : Separate D P Q) : False := by
  let E:=Finset.univ \ (P.es D∪Q.es D)
  let F:=Finset.univ \ (P.fs D∪Q.fs D)
  have countP := (DiskCovering.N30.Lower.B17.Base16.B16.QuadSupports.params P.j).1
  have countQ := (DiskCovering.N30.Lower.B17.Base16.B16.QuadSupports.params Q.j).1
  have limP := P.j.isLt
  have limQ := Q.j.isLt
  have dis : Disjoint (P.es D) (Q.es D) := by
    apply Finset.disjoint_left.mpr
    intro i hi hj
    exact Finset.disjoint_left.mp H.regions
      ((Classification.ThreeEdge.boundary_face_side D P.C (by omega) i).mpr hi)
      ((Classification.ThreeEdge.boundary_face_side D Q.C (by omega) i).mpr hj)
  have esize : E.card=16-(row P.j).span-(row Q.j).span := by
    have count := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (P.es D∪Q.es D))
    rw [Finset.card_union_of_disjoint dis,Cap.es,Cap.es,steps_card D _ (by omega),steps_card D _ (by omega),
      Finset.card_univ,Fintype.card_fin] at count
    have count' : E.card+((row P.j).span+(row Q.j).span)=16 := by
      change E.card + _ = D.B at count
      exact count.trans hb
    omega
  have fsize : F.card≤32-(row P.j).span-(row Q.j).span := by
    have count := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (P.fs D∪Q.fs D))
    rw [Finset.card_union_of_disjoint H.regions,Finset.card_univ,Fintype.card_coe] at count
    change F.card+_=D.faces.card at count
    have fP:=cap_count D P hb
    have fQ:=cap_count D Q hb
    have all:=(diagram_faces D).2
    omega
  have partition {α : Type} [Fintype α] [DecidableEq α] (h : α→ℝ) {A B : Finset α} (d : Disjoint A B) :
      (∑ a∈Finset.univ \ (A∪B),h a)+(∑ a∈A,h a)+(∑ a∈B,h a)=∑ a,h a := by
    rw [add_assoc,←Finset.sum_union d,Finset.sum_sdiff (Finset.subset_univ _)]
  have winding := DiskCovering.Geometry.Radial.BoundaryCenterWinding.boundary_centers_turn_one D.boundary D.normalizedCover D.rho_half
  change (∑ t,edgeTurn D t/(2*Real.pi))=1 at winding
  rw [←Finset.sum_div] at winding
  have total : (∑ t,edgeTurn D t)=2*Real.pi := by
    simpa only [one_mul] using (div_eq_iff (by positivity : 2*Real.pi≠0)).mp winding
  have turns:=partition (edgeTurn D) dis
  rw [total] at turns
  change (∑ t∈E,edgeTurn D t)+_+_=2*Real.pi at turns
  obtain ⟨intP,payP⟩:=cap_account D P hb hU
  obtain ⟨intQ,payQ⟩:=cap_account D Q hb hU
  have areaSum:=partition (faceFlux D) H.regions
  rw [intP,intQ,full_flux] at areaSum
  have ringSum:=partition (edgeCross D) dis
  have integral : (∑ t∈E,edgeCross D t)+P.area D+Q.area D=∑ f∈F,faceFlux D f := by
    change (∑ f∈F,faceFlux D f)+_+_=_ at areaSum
    change (∑ t∈E,edgeCross D t)+_+_=_ at ringSum
    linarith only [areaSum,ringSum]
  have rest:=Finset.sum_le_sum (s:=E) (fun t _=>DiskCovering.N30.Lower.B17.Base16.B16.QuadSupports.ordinary D hU t)
  change (∑ t∈E,(scale:ℝ)*((slope:ℝ)*edgeTurn D t+(ordinaryOffset:ℝ)))≤∑ t∈E,edgeCross D t at rest
  rw [←Finset.mul_sum,Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,nsmul_eq_mul,esize] at rest
  have whole (f : D.Face) : faceFlux D f+(2*D.rho^2)*tax D.rho f=(2*D.rho^2)*maximumArea := by
    rw [show faceFlux D f=(2*D.rho^2)*DiskCovering.N30.Lower.B16.StarFaceGeometry.area f D.rho from Classification.OwnerAreaBudget.face_flux_eq D f]
    dsimp [tax];ring
  have totalCost := Finset.sum_congr (s₁:=F) (s₂:=F) rfl (fun f _=>whole f)
  rw [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_const,nsmul_eq_mul] at totalCost
  have charge:=taxes D P Q H
  have taken:=mul_le_mul_of_nonneg_left charge (show 0≤2*D.rho^2 by positivity)
  change _≤(2*D.rho^2)*(∑f∈F,tax D.rho f) at taken
  have hs : 2*D.rho^2≤(scale:ℝ) := by
    have hU' : D.rho < (upperRadiusQ : ℝ) := by
      dsimp [upperRadius] at hU
      exact hU
    dsimp [scale];push_cast
    linarith only [pow_le_pow_left₀ D.radius_nonneg hU'.le 2]
  let mx:=((32-(row P.j).span-(row Q.j).span:ℕ):ℝ)
  have count : (F.card:ℝ)≤mx := by dsimp only [mx]; exact_mod_cast fsize
  have maxCost : (F.card:ℝ)*((2*D.rho^2)*maximumArea)≤mx*((scale:ℝ)*(DiskCovering.N30.Lower.B16.Individual.triangleCap:ℝ)) :=
    mul_le_mul count (mul_le_mul hs DiskCovering.N30.Lower.B16.Individual.StarPayments.triangle_upper (by unfold maximumArea;positivity)
      (Rat.cast_nonneg.mpr (show (0:ℚ)≤scale by norm_num [scale,upperRadiusQ]))) (by unfold maximumArea;positivity) (by dsimp [mx];positivity)
  have gap:=mul_lt_mul_of_pos_left (DiskCovering.N30.Lower.B17.Base16.B16.QuadSupports.pair_gap P.j Q.j) (Rat.cast_pos.mpr (show (0:ℚ)<scale by norm_num [scale,upperRadiusQ]))
  have payTurns := congrArg (fun v:ℝ=>(scale:ℝ)*(slope:ℝ)*v) turns
  dsimp [mx] at maxCost
  linarith only [gap,payTurns,payP,payQ,rest,integral,totalCost,taken,maxCost,
    (Rat.cast_pos (K:=ℝ)).mpr (show (0:ℚ)<scale by norm_num [scale,upperRadiusQ])]

end
end DiskCovering.N30.Lower.B17.Base16.B16.QuadBudget
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.TenCore
open Root (radius_lt_upperRadius)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open B15.PositiveCells.FourCensus (graph graph_at graphAt)
open DiskCovering.Geometry.CentralPatch.CentralPatchEuler (faceSets)
open scoped BigOperators

inductive Kind where
  | diamond | paw | path | claw
  deriving DecidableEq, Repr
instance : Fintype Kind where
  elems:={.diamond,.paw,.path,.claw}
  complete k:=by cases k <;> simp

def mask : Kind→Fin 6→Bool
  | .diamond => ![true,true,true,true,false,true]
  | .paw => ![true,true,false,true,false,true]
  | .path => ![true,false,false,true,false,true]
  | .claw => ![true,true,true,false,false,false]

def simplices (g:Fin 6→Bool) (n:ℕ) : Finset (Finset (Fin 4)) := Finset.univ.filter fun f=>
  f.card=n ∧ ∀i∈f,∀j∈f,i≠j → graphAt g i j=true

set_option maxRecDepth 20000 in
theorem possibilities : ∀g:Fin 6→Bool,(simplices g 3).card+4=(simplices g 2).card+1 →
    ∃(t:Kind)(r:Fin 4→Fin 4),Function.Bijective r ∧ ∀i j,graphAt g (r i) (r j)=graphAt (mask t) i j := by
  native_decide

noncomputable section
variable {ρ:ℝ} (M:StrictModel ρ)
local notation "D" => M.diagram
local notation "Q" => deepSites M.diagram.center
variable (v:Fin 4 ↪ Fin M.diagram.m) (names:Finset.univ.image v=(deepSites M.diagram.center))

include names in
private theorem inverse (f:Finset (Fin M.diagram.m)) (inQ:f⊆Q) :
    ∃u:Finset (Fin 4),u.image v=f := by
  let u:=Finset.univ.filter (fun i=>v i∈f)
  refine ⟨u,?_⟩
  ext x
  constructor
  · rintro h
    obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp h
    exact (Finset.mem_filter.mp hi).2
  · intro h
    obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp (names.symm ▸ inQ h)
    exact Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,rfl⟩

private theorem edges {u:Finset (Fin 4)} (hn:u.card=2) :
    u.image v∈voronoiEdges M.diagram.center ↔ ∀i∈u,∀j∈u,i≠j → graphAt (graph D v) i j=true := by
  obtain ⟨a,b,ab,rfl⟩:=Finset.card_eq_two.mp hn
  rw [Finset.image_insert,Finset.image_singleton,pair_mem_voronoiEdges_iff]
  change VoronoiAdjacent M.diagram.center (v a) (v b) ↔ _
  constructor
  · intro adj i hi j hj neq
    apply (graph_at D v _ _).mpr
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi hj
    rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;> first | exact (neq rfl).elim | exact adj | exact adj.symm
  · intro h
    exact (graph_at D v _ _).mp (h a (by simp) b (by simp) ab)

theorem faces {u:Finset (Fin 4)} (hn:u.card=3) :
    u.image v∈voronoiFaces M.diagram.center ↔ ∀i∈u,∀j∈u,i≠j → graphAt (graph D v) i j=true := by
  constructor
  · intro h i hi j hj neq
    apply (graph_at D v _ _).mpr
    exact Classification.NineShellEars.face_adjacent D (⟨_,h⟩:M.diagram.Face) (v.injective.ne neq)
      (Finset.mem_image_of_mem _ hi) (Finset.mem_image_of_mem _ hj)
  · intro h
    obtain ⟨a,b,c,ab,ac,bc,rfl⟩:=Finset.card_eq_three.mp hn
    have yes (i j:Fin 4) (hi:i∈({a,b,c}:Finset _)) (hj:j∈({a,b,c}:Finset _)) (ij:i≠j) :=
      (graph_at D v i j).mp (h i hi j hj ij)
    simp only [Finset.image_insert,Finset.image_singleton]
    exact DiskCovering.Geometry.UnitDiskVoronoi.VoronoiNoSeparatingTriangle.normalized_three_cycle_mem_faces M.diagram.normalizedCover M.diagram.prepared.private_points
      (yes a b (by simp) (by simp) ab) (yes b c (by simp) (by simp) bc) (yes c a (by simp) (by simp) ac.symm)

include names in
private theorem transport (n:ℕ) (S:Finset (Finset (Fin M.diagram.m))) (size:∀f∈S,f.card=n)
    (test:∀u:Finset (Fin 4),u.card=n → (u.image v∈S ↔ ∀i∈u,∀j∈u,i≠j → graphAt (graph D v) i j=true)) :
    (simplices (graph D v) n).image (Finset.image v)=S.filter (fun f=>f⊆Q) := by
  ext f
  constructor
  · rintro h
    obtain ⟨u,hu,rfl⟩:=Finset.mem_image.mp h
    obtain ⟨hsize,hpairs⟩:=(Finset.mem_filter.mp hu).2
    refine Finset.mem_filter.mpr ⟨(test u hsize).mpr hpairs,?_⟩
    rw [←names];exact Finset.image_mono (f := v) (Finset.subset_univ u)
  · intro h
    obtain ⟨s,sub⟩:=Finset.mem_filter.mp h
    obtain ⟨u,rfl⟩:=inverse M v names f sub
    have card:=size _ s
    rw [Finset.card_image_of_injective _ v.injective] at card
    exact Finset.mem_image.mpr ⟨u,Finset.mem_filter.mpr ⟨Finset.mem_univ _,card,(test u card).mp s⟩,rfl⟩

structure Physical (t:Kind) (v:Fin 4 ↪ Fin M.diagram.m) : Prop where
  labels : Finset.univ.image v=Q
  adjacent : ∀i j,VoronoiAdjacent M.diagram.center (v i) (v j) ↔ graphAt (mask t) i j=true
  central : (faceSets M.diagram.center Q)=(simplices (mask t) 3).image (Finset.image v)
  ridges : DiskCovering.Geometry.CentralPatch.CentralPatchEuler.edges M.diagram.center Q=(simplices (mask t) 2).image (Finset.image v)
  degree : ∀i,4≤(neighbors M.diagram.center (v i)).card ∧ (neighbors M.diagram.center (v i)).card≤9

variable (P:Data M.diagram.center (originalBlock M.root)) (T:DiskCovering.N30.Lower.B17.Base16.B16.OriginalTrace.Trace M P)

include T in
/-- The actual induced four-deep complex is one of four named graphs. The
renaming preserves every original deep edge and every original DDD triangle. -/
theorem physical (hm:M.diagram.m=30) (hb:M.diagram.B=16) (hk:P.size=10) :
    ∃(t:Kind)(v:Fin 4 ↪ Fin M.diagram.m),Physical M t v := by
  have four:((deepSites M.diagram.center).card)=4:=by have h:=T.partition;omega
  let v:Fin 4 ↪ Fin M.diagram.m:=(((deepSites M.diagram.center).orderEmbOfFin) four).toEmbedding
  have uses (i:Fin 4) : v i∈Q:=((deepSites M.diagram.center).orderEmbOfFin_mem) four i
  have image:Finset.univ.image v=Q:=Finset.eq_of_subset_of_card_le (by
    intro x hx;obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hx;exact uses i)
    (by rw [Finset.card_image_of_injective _ v.injective,Finset.card_univ,Fintype.card_fin,four])
  have lists (e:Fin 4 ↪ Fin M.diagram.m) (labels:Finset.univ.image e=Q) :
      (simplices (graph D e) 2).image (Finset.image e)=DiskCovering.Geometry.CentralPatch.CentralPatchEuler.edges M.diagram.center Q ∧
      (simplices (graph D e) 3).image (Finset.image e)=faceSets M.diagram.center Q := by
    constructor
    · exact transport M e labels 2 _ (fun f hf=>(mem_voronoiEdges_iff _ _).mp hf |>.1)
        (fun _ size=>edges M e size)
    · exact transport M e labels 3 _ (fun f hf=>M.diagram.face_card (⟨f,hf⟩:M.diagram.Face)) (fun _ size=>faces M e size)
  obtain ⟨es,fs⟩:=lists v image
  have euler:=DiskCovering.N30.Lower.B17.Base16.B16.DeepEuler.balance M hm hb ⟨v 0,uses 0⟩
  rw [←es,←fs,Finset.card_image_of_injective _ (Finset.image_injective v.injective),
    Finset.card_image_of_injective _ (Finset.image_injective v.injective),four] at euler
  obtain ⟨t,perm,bij,shape⟩:=possibilities (graph D v) euler
  let e:=Equiv.ofBijective perm bij
  let z:=e.toEmbedding.trans v
  have cover:Finset.univ.image z=Q:=Finset.eq_of_subset_of_card_le (by
    intro x hx;obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp hx;exact uses (e i))
    (by rw [Finset.card_image_of_injective _ z.injective,Finset.card_univ,Fintype.card_fin,four])
  have same (i j:Fin 4) : graphAt (graph D z) i j=graphAt (mask t) i j := by
    apply Bool.eq_iff_iff.mpr
    calc
      graphAt (graph D z) i j=true ↔ VoronoiAdjacent M.diagram.center (z i) (z j):=graph_at D z i j
      _ ↔ graphAt (graph D v) (perm i) (perm j)=true:=(graph_at D v _ _).symm
      _ ↔ graphAt (mask t) i j=true:=by rw [shape]
  have sets (n:ℕ) : simplices (graph D z) n=simplices (mask t) n := by simp only [simplices,same]
  obtain ⟨ge,gf⟩:=lists z cover
  rw [sets] at ge gf
  refine ⟨t,z,cover,fun i j=>(graph_at D z i j).symm.trans (by rw [same]),gf.symm,ge.symm,?_⟩
  intro i
  exact ⟨interior_degree_at_least_four M.diagram.normalizedCover M.diagram.prepared.private_points _ (mem_interiorSites.mp
    (Finset.mem_sdiff.mp (uses (e i))).1),DiskCovering.N30.Lower.B17.Base16.B16.DeepLinkBudget.degree_le_nine D hm hb (M.diagram.rho_lt.trans radius_lt_upperRadius) (uses (e i))⟩

end
end DiskCovering.N30.Lower.B17.Base16.B16.TenCore
end
