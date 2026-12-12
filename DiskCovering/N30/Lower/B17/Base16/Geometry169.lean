module

public import DiskCovering.N30.Lower.B16.Individual.RimFlux
public import DiskCovering.N30.Lower.B17.Base16.Geometry168
public import DiskCovering.N30.Lower.B17.Base16.OriginalText

@[expose] public section
section
namespace DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole
open DiskCovering.N30.Lower.B16.LongCells (MinimumCell)
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.ShortSeparator Classification.MinimumStress Classification.MinimumWeights Classification.FaceStressModel
open B15.PositiveCells Leaf.Price DiskCovering.N30.Lower.B16.Leaf.Price DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double Double.Source DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles DiskCovering.Geometry.Rod.FiniteDirectedCycles
open DiskCovering.N30.Lower.B16.Individual.Hermitian Energy.Graph.IntegerGram
open scoped Classical BigOperators Fin.NatCast Fin.CommRing
noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) {w : Leg (Classification.MinimumStress.original M).val→ℝ}
variable {C : MinimumCell M w} {h : C.band=.six} {P f g} {F : Double.PairedTen.Six M C h P f g} {rev : Bool}
variable (R : Ring ((Classification.MinimumStress.original M).val) ((((Classification.MinimumStress.original M).val).boundary.next) C.first) P.middle) (K : SixPacket M F false rev) (hb : (((Classification.MinimumStress.original M).val).B)=16)
def interiorPoints (v : Site) := if v.val<40 then data M K v else if v.val<52 then
    originalCenter M (R.shell (index R rev (v.val-40))) else originalWitness M (witnessFace R rev (v.val-52))
def points := circleChart M hb (SixRing.Bank.origin16 M (C:=C) (rev:=rev) hb) rev (interiorPoints M R K)
local notation "Z" => points M R K hb
local notation "word₀" => digits R rev

theorem first_forty (v : Site) (small : v.val<40) : Z v=z M K hb v:=by simp only [points,z,circleChart,interiorPoints,ite_eq_left small]

theorem pins (j : ℕ) : Z (pin j)=SixRing.Bank.outerPin M C hb rev (j:Fin 16):=by
  rw [first_forty M R K hb,(pin_coord M K hb)]
  have r : j%16<16:=Nat.mod_lt _ (by decide)
  change (j%16)%96<40;rw [Nat.mod_eq_of_lt (by omega)];omega

theorem owners (j : ℕ) : Z (own j)=placed M rev (SixRing.Bank.outerSite M C hb rev (j:Fin 16)):=by
  rw [first_forty M R K hb,(owner_coord M K hb)]
  have r : j%16<16:=Nat.mod_lt _ (by decide)
  change (16+j%16)%96<40;rw [Nat.mod_eq_of_lt (by omega)];omega

theorem shells (j : ℕ) (room : j<R.K) : Z (node (shellNode j))=placed M rev (R.shell (index R rev j)):=by
  let d:=SixRing.Bank.origin16 M (C:=C) (rev:=rev) hb
  let A:=sixChunk M K
  let B:Chunk M:=⟨[],[]⟩
  have slots:=first_slots M hb d rev A B (by change 32+8≤96;decide)
  have next : index R rev 5=(if rev then previous R R.mark else following R R.mark):=by
    have p:=iterates R rev 4
    rw [mark_index] at p
    cases rev
    · exact p
    · apply (finRotate R.K).injective
      exact p.trans ((finRotate R.K).apply_symm_apply R.mark).symm
  have prev : index R rev 3=(if rev then following R R.mark else previous R R.mark):=by
    have p:=iterates R rev 3
    change (if rev then following R (index R rev 4)=index R rev 3 else index R rev 4=following R (index R rev 3)) at p
    rw [mark_index] at p
    cases rev
    · apply (finRotate R.K).injective
      exact p.symm.trans ((finRotate R.K).apply_symm_apply R.mark).symm
    · exact p.symm
  have roots:=link_roots M R K
  by_cases center : j=4
  · subst j
    rw [show shellNode 4=32 from rfl,first_forty M R K hb _ (by decide),mark_index,R.at_mark]
    exact slots 0 _ rfl
  by_cases l : j=3
  · subst j
    rw [show shellNode 3=35 from rfl,first_forty M R K hb _ (by decide),prev,←roots.leftSite]
    exact slots 3 _ rfl
  by_cases u : j=5
  · subst j
    rw [show shellNode 5=36 from rfl,first_forty M R K hb _ (by decide),next,←roots.rightSite]
    exact slots 4 _ rfl
  have size:=R.size
  have val : (node (40+j)).val=40+j:=Nat.mod_eq_of_lt (by omega)
  simp only [shellNode,ite_eq_right center,ite_eq_right l,ite_eq_right u,points,circleChart,interiorPoints,val]
  rw [dite_eq_right (by omega),dite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left (by omega),show 40+j-40=j by omega]
  rfl

theorem witnesses (j : ℕ) (room : j<R.K) : Z (node (52+j))=witness M rev (witnessFace R rev j):=by
  have size:=R.size
  have val : (node (52+j)).val=52+j:=Nat.mod_eq_of_lt (by omega)
  simp only [points,circleChart,interiorPoints,val]
  rw [dite_eq_right (by omega),dite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),show 52+j-52=j by omega]
  rfl

theorem run_rod (loads : ∀u : RunPort R,u.1≠R.mark → loadedPort M R u) {v : Vec} (mem : v∈runRods word₀) :
    valuation Z (formRod v)≤8*(optimalRadius M.count)^2:=by
  obtain ⟨i,hi,found⟩:=List.mem_flatMap.mp mem
  have lt : i<R.K:=by simpa [digits] using List.mem_range.mp hi
  rcases List.mem_append.mp found with port|side'
  · obtain ⟨j,hj,rfl⟩:=List.mem_map.mp port
    have limited:=List.mem_range.mp hj
    have off : i≠4:=by intro h;simp [h] at limited
    rw [ite_eq_right off] at limited
    let p:=startAt word₀ i+j
    have raw:=cap_rod M C R hb rev loads i j lt off limited
    have det : valuation Z (formRod (reflected word₀ i j))=8*sqDist (Z (node (shellNode i)))
        (SixRing.Bank.other (Z (own p)) (Z (own (p+1))) (Z (pin (p+1)))):=by
      rw [reflected,formRod];dsimp only [valuation];rw [incidence_value]
      simp only [p,DiskCovering.N30.Lower.B16.Individual.Hermitian.Incidence.cost,linear,sqDist,SixRing.Bank.other,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.cast_one,Int.cast_neg];ring
    rw [det,shells M R K hb i lt,owners,owners,pins,show ((p+1:ℕ):Fin 16)=(p:Fin 16)+1 by push_cast;rfl]
    exact mul_le_mul_of_nonneg_left raw (by norm_num)
  · by_cases fixed : i=3 ∨ i=4
    · simp [fixed] at side'
    rw [ite_eq_right fixed] at side'
    have size : (digits R rev).length=R.K:=by dsimp only [digits];rw [List.length_ofFn]
    have lim : (i+1)%R.K<R.K:=Nat.mod_lt _ (by omega)
    have right : Z (node (shellNode ((i+1)%(digits R rev).length)))=placed M rev (R.shell (index R rev (i+1))):=by
      rw [size,shells M R K hb _ lim,cycleIndex]
    have marked:=sso_mark R rev hb lt
    have center:=owners M R K hb (finishAt word₀ i)
    change Z (node (16+finishAt word₀ i%16))=_ at center
    rw [Nat.mod_eq_of_lt (show finishAt word₀ i<16 from Nat.mod_lt _ (by decide))] at center
    have source : CapBill M (z:=Z) (52+i) (sso word₀ i) (witnessFace R rev i):=
      cap_bill M marked (shells M R K hb i lt) center right (witnesses M R K hb i lt)
    obtain ⟨u,hit,rfl⟩:=List.mem_map.mp side'
    rw [distVec,distance];exact mul_le_mul_of_nonneg_left (source.rods u hit) (by norm_num)

end
end DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Whole
open Root (radius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Basic (cross)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.B17Profile.Outer.SeventeenProfile Classification.MinimumStress B15.PositiveCells
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
open DiskCovering.Geometry.FiniteComplex.FiniteBoundaryIntegral DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns DiskCovering.N30.Lower.B17.Base16.B16.OneEarTriple DiskCovering.N30.Lower.B17.Base16.B16.LongCells DiskCovering.N30.Lower.B16.LongCells LongCells.Double LongCells.Double.Source Leaf.Price DiskCovering.N30.Lower.B16.Leaf.Price
open Energy.Graph.IntegerGram
open scoped Classical BigOperators
noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ)
variable (P : Data M.diagram.center (originalBlock M.root)) (T : DiskCovering.N30.Lower.B17.Base16.B16.OriginalTrace.Trace M P)

private theorem moveFlux {n : ℕ} {H J : RadialStrictVoronoiCover n radius} (eq : H=J)
    (f : H.Face) (pt : Fin J.m→Point) :
    (∑e∈directedEdges (positiveTriangle f),cross (pt (eq ▸ e.1)) (pt (eq ▸ e.2)))=
    ∑e∈directedEdges (positiveTriangle (eq ▸ f : J.Face)),cross (pt e.1) (pt e.2) := by subst J;rfl

def shellFlux := ∑ i : Fin P.size,cross (originalCenter M (originalSite M (P.vertex i)))
    (originalCenter M (originalSite M (P.vertex (finRotate P.size i))))

include T in
theorem budget (hm : M.diagram.m=30) (hb : M.diagram.B=16) :
    0≤shellFlux M P ∧ shellFlux M P≤2*(26-(P.size:ℝ))*(triCap:ℝ)*(optimalRadius M.count)^2 := by
  let Q:=originalBlock M.root
  let F:=DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.faces M.diagram.center Q
  let flux (e : Fin M.diagram.m×Fin M.diagram.m):=cross (originalCenter M (originalSite M e.1)) (originalCenter M (originalSite M e.2))
  let area (f : M.diagram.Face):=B15.PositiveCells.OriginalRows.originalArea M (originalFace M f)
  have matchFace (f : M.diagram.Face) : (∑ e∈directedEdges (positiveTriangle f),flux e)=2*area f :=
    (moveFlux M.trace_initial.symm f (originalCenter M)).trans (B15.PositiveCells.OriginalRows.face_flux M (originalFace M f))
  have h:=sum_faces_eq_boundary F (fun f=>directedEdges (positiveTriangle f)) flux
    (fun f _ g _ e hf hg=>directed_edge_unique M.diagram.normalizedCover f g e hf hg)
    (fun e _=>by dsimp [flux,cross];ring)
  change _=∑e∈DiskCovering.Geometry.CentralPatch.CentralPatchBoundary.rim M.diagram.center Q,flux e at h
  rw [P.rim_complete,Finset.sum_image] at h
  swap
  · intro i _ j _ eq;exact P.vertex.injective (congrArg Prod.fst eq)
  have exactArea : shellFlux M P=2*∑ f∈F,area f := by
    rw [Finset.mul_sum]
    exact h.symm.trans (Finset.sum_congr rfl (fun f _=>matchFace f))
  have n := owner_partition M.diagram
  have cardinal : Q.card=14:=by change (originalBlock M.root).card=14;rw [T.full];omega
  have deep:=Classification.PhysicalRim.deep_in_block M.diagram M.root (by change M.diagram.m<M.diagram.B+Q.card+4;omega)
  have count:=DiskCovering.Geometry.CentralPatch.CentralPatchEuler.face_count M.diagram.normalizedCover M.root M.deep deep (by change 3≤Q.card;omega) P
  have countF:=DiskCovering.N30.Lower.B16.Individual.RimFlux.count_eq M.diagram Q
  change F.card=(DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets M.diagram.center Q).card at countF
  have bound : (F.card:ℝ)≤26-(P.size:ℝ) := by
    have q14 : (originalBlock M.root).card=14 := cardinal
    have b : F.card+P.size≤26:=by dsimp only [Q] at countF count;omega
    exact le_sub_iff_add_le.mpr (by exact_mod_cast b)
  have cap (f : M.diagram.Face) : area f≤(triCap:ℝ)*(optimalRadius M.count)^2 :=
    (B15.PositiveCells.OriginalRows.face_upper_precise M (originalFace M f)).trans
      (mul_le_mul_of_nonneg_right (by norm_num [B15.Annulus.tri,triCap]) (sq_nonneg _))
  have total:=Finset.sum_le_sum (s:=F) (fun f _=>cap f)
  rw [Finset.sum_const,nsmul_eq_mul] at total
  have pos : 0≤(triCap:ℝ)*(optimalRadius M.count)^2:=mul_nonneg (by norm_num [triCap]) (sq_nonneg _)
  have nn:=Finset.sum_nonneg (s:=F) (fun f _=>LongCells.SixPlain.nonneg M (originalFace M f))
  rw [exactArea]
  exact ⟨mul_nonneg (by norm_num) nn,by nlinarith only [total,mul_le_mul_of_nonneg_right bound pos]⟩

theorem sameValue (f g : QForm) (eq : Energy.Graph.IntegerGram.table f=Energy.Graph.IntegerGram.table g) (z : Site→Point) :
    valuation z f=valuation z g := by
  have coeff (i j : Fin 192) : coefficient f i j=coefficient g i j := by rw [←table_read,←table_read,eq]
  change Energy.Graph.IntegerGram.value f _=Energy.Graph.IntegerGram.value g _
  rw [←value_eq_quad,←value_eq_quad]
  simp only [coeff]

end
end DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Whole
end
