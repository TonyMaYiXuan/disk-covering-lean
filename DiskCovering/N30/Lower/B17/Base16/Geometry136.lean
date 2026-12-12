module

public import DiskCovering.Exact.Certificate.FastFin
meta import DiskCovering.Exact.Certificate.FastFin
public import DiskCovering.N30.Lower.B17.Base16.Geometry135
meta import DiskCovering.N30.Lower.B17.Base16.Geometry135
public import DiskCovering.N30.Lower.B17.Base16.OriginalText
meta import DiskCovering.N30.Lower.B17.Base16.OriginalText

@[expose] public section
section
namespace DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Eight.Strip
open Root (radius)
open DiskCovering.N30.Lower.B16.LongCells (MinimumCell)
open DiskCovering.N30.Lower.B16.LongCells.Eight (left right)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.Circle (mirror)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.MinimumStress Classification.MinimumWeights Classification.FaceStressModel
open B15.PositiveCells DiskCovering.N30.Lower.B16.Leaf.Price Leaf.Price DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double Energy.Graph.IntegerGram DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
open Classification.ShortSeparator (path)
noncomputable section

def mirrorTags (k : ℕ) (p : Shape) := chosenMode k p=7 → k=5 ∧ (0,1,6)∈packet k p ∧ (4,5,8)∈packet k p
instance (k : ℕ) (p : Shape) : Decidable (mirrorTags k p):=by unfold mirrorTags;infer_instance

private theorem end_tags {k : ℕ} (size : k=4 ∨ k=5) (p : Shape) (hp : p∈shapes k) : mirrorTags k p:=by
  have all : (shapes 4).all (fun q=>decide (mirrorTags 4 q))=true ∧ (shapes 5).all (fun q=>decide (mirrorTags 5 q))=true:=by native_decide
  exact of_decide_eq_true (List.all_eq_true.mp (size.elim (fun e=>e.symm ▸ all.1) (fun e=>e.symm ▸ all.2)) p hp)

private theorem boundary_face {n : ℕ} (D : RadialStrictVoronoiCover n radius) {a : Fin D.B} {k : ℕ}
    (G : Classification.ThreeEdge.Cut D a (path D a k)) (hk : k≤D.B) {j : ℕ} (hj : j<k) {f : D.Face}
    (p : owner D a j∈f.val) (q : owner D a (j+1)∈f.val) : f∈Classification.ThreeEdge.capFaces D G:=by
  let t:=path D a j
  have mt : t∈Classification.ShortCaps.steps D a k:=Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr hj,rfl⟩
  obtain ⟨g,mem,e⟩:=Finset.mem_biUnion.mp (Finset.mem_filter.mp (Classification.ThreeEdge.arc_on_cap D hk G mt)).1
  obtain ⟨_,_,og,on,_⟩:=directed_edge_owners D.normalizedCover g e
  have same:=Classification.ShortCaps.common_outer_impossible D t p (by simpa only [owner,Classification.ShortCaps.path_step] using q) og on
  exact same.symm ▸ mem

variable {ρ : ℝ} (M : StrictModel ρ) {w : Leg (original M).val→ℝ} (C : MinimumCell M w)
variable (eight : C.band=.eight) (K : DiskCovering.N30.Lower.B17.Base16.B16.LongCells.EightSites.Original M C eight) (hb : (original M).val.B=16)
variable (y : Fin (original M).val.m) {p : Shape} (F : Faces (original M).val (rawCut M C eight K) y p)

private theorem opposite (T : Sides M C eight K) (j : Fin 3) (f : (original M).val.Face)
    (cap : f∈Classification.ThreeEdge.capFaces (original M).val (rawCut M C eight K))
    (a : K.site j.castSucc∈f.val) (b : K.site j.succ∈f.val) :
    (K.site j.succ,K.site j.castSucc)∈directedEdges (positiveTriangle f):=by
  let D:=(original M).val
  have ne:=(K.site_injective.ne (show j.castSucc≠j.succ from fun e=>by have q:=congrArg Fin.val e;simp only [Fin.val_castSucc,Fin.val_succ] at q;omega))
  exact ((directed_or_swap_iff _ _ (positiveTriangle_valid D.normalizedCover f) _ _).mpr
    ⟨ne,positiveTriangle_vertices f ▸ a,positiveTriangle_vertices f ▸ b⟩).resolve_left (fun e=>
      T.outside j ((directed_edge_unique D.normalizedCover f (K.face j) _ e (K.kernel j).edge) ▸ cap))

def mirrorNode (j : Fin 3) : ℕ:=![17,40,20] j

theorem mirror_fees (T : Sides M C eight K) (size : C.inside+1=4 ∨ C.inside+1=5)
    (hp : p∈shapes (C.inside+1)) (mode : chosenMode (C.inside+1) p=7)
    (only : (Classification.ThreeEdge.insideSites (original M).val (rawCut M C eight K)).card=1)
    (inner : y∈Classification.ThreeEdge.insideSites (original M).val (rawCut M C eight K)) :
    ∀ b∈reflectedRods C.inside,Fits (coords M C eight K hb y F) (optimalRadius M.count) b:=by
  let D:=(original M).val
  let G:=rawCut M C eight K
  let z:=coords M C eight K hb y F
  let name:=label D G y
  let o:=owner D (D.boundary.next C.first)
  obtain ⟨five,first,last⟩:=end_tags size p hp mode
  have four : C.inside=4:=by omega
  have width : C.inside=3 ∨ C.inside=4:=Or.inr four
  have named : ∀ i : Vertex,i∈live (C.inside+1) → z (node (port i))=originalCenter M (name i):=
    fun _ h=>mask_coord M C eight K hb y F h width
  let l:=F.original ⟨(0,1,6),first⟩
  let r:=F.original ⟨(4,5,8),last⟩
  have lf : l.val={o 0,o 1,G.p}:=F.marks ⟨(0,1,6),first⟩
  have rf : r.val={o 4,o 5,G.s}:=F.marks ⟨(4,5,8),last⟩
  have capL:=boundary_face D G (by change D.B=16 at hb;omega) (j:=0) (by omega)
    (f:=l) (by rw [lf];exact Finset.mem_insert_self _ _)
    (by rw [lf];exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  have capR:=boundary_face D G (by change D.B=16 at hb;omega) (j:=4) (by omega)
    (f:=r) (by rw [rf];exact Finset.mem_insert_self _ _)
    (by rw [rf];exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  have left : K.site 0=o 0:=K.first
  have right : K.site 3=o 5:=by
    change K.site 3=D.boundary.owner (path D (D.boundary.next C.first) 5)
    rw [←five,cap_length M];exact K.last
  have inj:=injective D G y hb inner
  have original (j : Fin 3) : ∃ (f : D.Face) (c : Fin D.m),
      (K.site j.succ,K.site j.castSucc)∈directedEdges (positiveTriangle f) ∧
      c∈f.val ∧ c≠K.site j.castSucc ∧ c≠K.site j.succ ∧ z (node (mirrorNode j))=originalCenter M c:=by
    fin_cases j
    · refine ⟨l,o 1,opposite M C eight K T 0 l capL (by change K.site 0∈l.val;rw [left,lf];simp)
        (by change G.p∈l.val;rw [lf];simp),by rw [lf];simp,?_,?_,?_⟩
      · change o 1≠K.site 0;rw [left]
        exact inj.ne (by decide : (1:Vertex)≠0)
      · exact inj.ne (by decide : (1:Vertex)≠6)
      · exact named 1 (by simp [live,five])
    · have hit:=T.read 1
      have eq:=Finset.card_le_one.mp only.le (T.other 1) T.interior y inner
      exact ⟨T.cap 1,y,hit.1,eq ▸ hit.2.1,eq ▸ hit.2.2.1,eq ▸ hit.2.2.2,rfl⟩
    · refine ⟨r,o 4,opposite M C eight K T 2 r capR (by change G.s∈r.val;rw [rf];simp)
        (by change K.site 3∈r.val;rw [right,rf];simp),by rw [rf];simp,?_,?_,?_⟩
      · exact inj.ne (by decide : (4:Vertex)≠8)
      · change o 4≠K.site 3;rw [right]
        exact inj.ne (by decide : (4:Vertex)≠5)
      · exact named 4 (by simp [live,five])
  have mk (j : Fin 3) : Fits z (optimalRadius M.count)
      (chargeRod (Double.Layout.mirror ⟨34+j.val,DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Eight.TwoSite.rootTri 4 j,mirrorNode j⟩)):=by
    obtain ⟨f,c,back,cf,ca,cb,node⟩:=original j
    have world:=world_kernel M (K.kernel j)
    have dist:=world.opposite f c back cf ca cb
    rw [world.center] at dist
    have u (t : Fin 4) : z (DiskCovering.N30.Lower.B16.Leaf.Price.node (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Eight.TwoSite.centerName 4 t))=originalCenter M (K.site t):=by
      rw [show z (DiskCovering.N30.Lower.B16.Leaf.Price.node (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Eight.TwoSite.centerName 4 t))=_ from near M C eight K hb y F _
        (by fin_cases t <;> decide)]
      exact DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Eight.TwoSite.center M C eight K hb 4 four le_rfl t
    have wi : z (DiskCovering.N30.Lower.B16.Leaf.Price.node (34+j.val))=originalWitness M (K.face j):=by
      rw [show z (DiskCovering.N30.Lower.B16.Leaf.Price.node (34+j.val))=_ from near M C eight K hb y F _ (by fin_cases j <;> decide)]
      exact DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Eight.TwoSite.witness M C eight K hb j
    simp only [Fits,chargeRod,DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.cost,Bool.false_eq_true,↓reduceIte,Rat.cast_zero,Rat.cast_one]
    change valuation z (formRod (Double.Layout.mirror _))≤8*(0+(optimalRadius M.count)^2*1)
    rw [Double.LocalLedger.image_mirror]
    change 8*sqDist (z _) ((z _).1+(z _).1-(z _).1,(z _).2+(z _).2-(z _).2)≤_
    rw [node];dsimp only [DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Eight.TwoSite.rootTri];rw [u,u,wi]
    linarith only [dist]
  intro b mem
  rw [four] at mem
  have eq : reflectedRods 4=List.ofFn (fun j : Fin 3=>
    chargeRod (Double.Layout.mirror ⟨34+j.val,DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Eight.TwoSite.rootTri 4 j,mirrorNode j⟩)):=rfl
  rw [eq] at mem
  obtain ⟨j,rfl⟩:=List.mem_ofFn.mp mem
  exact mk j

end
end DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Eight.Strip
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixRing.Bank
open DiskCovering.N30.Lower.B16.LongCells (MinimumCell)
open DiskCovering.Geometry.Basic (length)
open DiskCovering.Geometry.Rod (orient)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.ShortSeparator Classification.MinimumStress Classification.MinimumWeights
open Classification.FaceStressModel B15.PositiveCells DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double Double.Source DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.N30.Lower.B16.Leaf.Price Leaf.Price Energy.Graph.IntegerGram
open scoped BigOperators
noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) {w : Leg (original M).val→ℝ}
variable {C : MinimumCell M w} {c : C.band=.six} {P f g} {F : Double.PairedTen.Six M C c P f g}
variable {rev : Bool} (K : SixPacket M F true rev)
variable (W : Ring ((original M).val) ((((original M).val).boundary.next) C.first) P.middle (if rev then 1 else 2)) {i : Fin 73}
variable (U : Window W rev (key i)) (hb : (((original M).val).B)=16) (H : RingFaces M C hb rev W (key i) U)
local notation "Z" => z M K W U hb

theorem corner_eq {t : Tri} (ht : t∈selected (key i)) {v : ℕ} (hv : v∈corners t) :
    Z (node v)=placed M rev (site M W U hb v):=by
  rcases known_site i ht hv with ⟨low,high⟩|⟨k,lt,eq⟩
  · let j:=v-16
    have lt : j<16:=by dsimp [j];omega
    have ord : v=soff j:=by dsimp only [soff,j];rw [Nat.mod_eq_of_lt lt];omega
    rw [ord,site_owner]
    exact owner_coord M K W U hb j
  · rw [eq,site_shell M W U hb lt];exact shell_coord M K W U hb k lt

include H in
theorem face_area {t : Tri} (member : t∈selected (key i)) :
    ∃f : (((original M).val).Face),f.val=(mask (key i) t).image (siteName W rev hb U) ∧
      valuation Z (triangle t)=8*B15.PositiveCells.OriginalRows.originalArea M f:=by
  obtain ⟨f,mark⟩:=triangles M K W U hb H member
  refine ⟨f,face_equation M W U hb mark,?_⟩
  rw [show valuation Z (triangle t)=4*orient (Z (node t.1)) (Z (node t.2.1)) (Z (node t.2.2)) from triangle_value Z _ _ _,
    corner_eq M K W U hb member (by simp [corners] : t.1∈corners t),
    corner_eq M K W U hb member (by simp [corners] : t.2.1∈corners t),
    corner_eq M K W U hb member (by simp [corners] : t.2.2∈corners t)]
  linarith only [source_area M mark]

include H in
theorem priced_complement (hn : M.diagram.m=30) (ts : List Tri) (sub : ts.Sublist (selected (key i))) :
    DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.Fits Z (optimalRadius M.count) (cut ts):=by
  let r:=optimalRadius M.count
  have mapped : (ts.map (mask (key i))).Nodup:=(masks_distinct i).sublist (sub.map _)
  have supply (j : Fin ts.length) :=face_area M K W U hb H (sub.subset (ts.get_mem j))
  choose actual tags amount using supply
  have injective : Function.Injective actual:=by
    intro j k eq
    have lab:=congrArg Subtype.val eq
    rw [tags j,tags k] at lab
    have same:=physical_masks W rev hb U _ _ (sub.subset (ts.get_mem j)) (sub.subset (ts.get_mem k)) lab
    let j' : Fin (ts.map (mask (key i))).length:=j.cast (List.length_map _).symm
    let k' : Fin (ts.map (mask (key i))).length:=k.cast (List.length_map _).symm
    have read : (ts.map (mask (key i))).get j'=(ts.map (mask (key i))).get k':=by
      simpa [j',k',List.get_eq_getElem] using same
    exact Fin.ext (by simpa [j',k'] using congrArg Fin.val (mapped.injective_get read))
  let faces:=Finset.univ.image actual
  have card : faces.card=ts.length:=by
    dsimp only [faces]; rw [Finset.card_image_of_injective _ injective, Finset.card_univ, Fintype.card_fin]
  have sum : (ts.map (fun q=>valuation Z (triangle q))).sum=8*∑f∈faces,B15.PositiveCells.OriginalRows.originalArea M f:=by
    rw [←List.ofFn_getElem_eq_map ts (fun q=>valuation Z (triangle q)),List.sum_ofFn]
    change (∑j : Fin ts.length,valuation Z (triangle (ts.get j)))=_
    simp_rw [amount]
    dsimp only [faces]; rw [Finset.sum_image injective.injOn, Finset.mul_sum]
  have cutPrice:=residual_price M hb (origin16 M (C:=C) (rev:=rev) hb) rev (background M K W U) faces
  have n : (((original M).val).m)=30:=M.trace_initial.symm ▸ hn
  have total:=(diagram_faces ((original M).val)).2
  have number : Fintype.card (((original M).val).Face)=42:=by
    have size : Fintype.card (((original M).val).Face)=(((original M).val).faces.card):=Fintype.card_coe _
    omega
  have room : ts.length≤42:=by
    have bound:=Finset.card_le_card (Finset.subset_univ faces)
    simpa only [card,Finset.card_univ,number] using bound
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ faces),Finset.card_univ,number,card,Nat.cast_sub room] at cutPrice
  simp only [DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.Fits,cut,DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.cost,Bool.false_eq_true,↓reduceIte,Rat.cast_zero]
  change valuation Z (cycle own++DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.neg (ts.flatMap triangle))≤8*(0+r^2*(((42-(ts.length:ℚ))*triCap:ℚ):ℝ))
  dsimp only [valuation];rw [value_append,DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.neg,value_scale]
  change valuation Z (cycle own)+(-1:ℤ)*valuation Z (ts.flatMap triangle)≤8*(0+r^2*(((42-(ts.length:ℚ))*triCap:ℚ):ℝ))
  rw [sum_value,sum]
  simp only [Int.cast_neg,Int.cast_one,Rat.cast_mul,Rat.cast_sub,Rat.cast_natCast,Rat.cast_ofNat]
  change valuation Z (cycle own)-8*∑f∈faces,B15.PositiveCells.OriginalRows.originalArea M f≤_ at cutPrice
  dsimp only [r]
  simp only [Nat.cast_ofNat] at cutPrice
  linarith only [cutPrice]

def ActualArea (w : Leg (original M).val→ℝ) : Prop:=∀ (C : MinimumCell M w) (six : C.band=.six),C.inside=2 →
  ∃ B f g, ∃ (F : Double.PairedTen.Six M C six B f g),DiskCovering.N30.Lower.B17.Base16.B16.LongCells.CapThree.Filling (original M).val B 0 ∨
    ∃ (rev : Bool) (W : Ring (original M).val ((((original M).val).boundary.next) C.first) B.middle (if rev then 1 else 2))
      (K : SixPacket M F true rev) (i : Fin 73) (U : Window W rev (key i)) (hb : (((original M).val).B)=16),
      Fits (runWord W rev) (key i) ∧ Impossible i ∧
      (∀ts : List Tri,ts.Sublist (selected (key i)) → DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double.Fits (z M K W U hb) (optimalRadius M.count) (cut ts))

theorem actual_area (hn : M.diagram.m=30) (hB : M.diagram.B=16) (hN : M.count≤30) :
    ∃w,DiskCovering.N30.Lower.B16.LongCells.ReactionSum.Gaps M w ∧ ActualArea M w:=by
  obtain ⟨w,S,Cs⟩:=placed_cap M hn hB hN
  refine ⟨w,S,?_⟩
  intro C six two
  obtain ⟨B,f,g,F,model⟩:=Cs C six two
  refine ⟨B,f,g,F,?_⟩
  rcases model with bare|⟨rev,W,K,i,U,card,fit,blocked,faces,_⟩
  · exact Or.inl bare
  · exact Or.inr ⟨rev,W,K,i,U,card,fit,blocked,priced_complement M K W U card faces hn⟩

end
end DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixRing.Bank
end
