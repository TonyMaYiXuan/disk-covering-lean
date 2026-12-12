module

public import DiskCovering.N26.Lower.B15.Core.Original
public import DiskCovering.N26.Lower.Minimality.FanTransport
meta import DiskCovering.N26.Lower.B15.Core.Original
meta import DiskCovering.N26.Lower.Minimality.FanTransport

@[expose] public section

namespace DiskCovering.N26.Lower.Minimality.CoreOrientation
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open Classification.ActualCentral DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchEuler DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.N26.Lower.Minimality.LocalStars DiskCovering.N26.Lower.Minimality.PhysicalFans
open DiskCovering.N26.Lower.Residual
open scoped Classical

structure Order where
  id : B15.Core.Residual.B15Core.Face
  a : B15.Core.Residual.B15Core.Label
  b : B15.Core.Residual.B15Core.Label
  c : B15.Core.Residual.B15Core.Label
  deriving DecidableEq

def choices (f : B15.Core.Residual.B15Core.Face) : List Order :=
  match (List.finRange 11).filter (fun v => decide (v∈B15.Core.Residual.B15Core.triple f)) with
  | [a,b,c] => [⟨f,a,b,c⟩,⟨f,a,c,b⟩]
  | _ => []

def Order.sites (t : Order) : Finset B15.Core.Residual.B15Core.Label := {t.a,t.b,t.c}
def Order.darts (t : Order) := [(t.a,t.b),(t.b,t.c),(t.c,t.a)]
def Order.row (t : Order) : Residual.FanTopology.Face := ⟨15+t.a.val,15+t.b.val,15+t.c.val⟩

set_option maxRecDepth 10000 in
private theorem options : ∀ f : B15.Core.Residual.B15Core.Face, (choices f).all (fun t => decide
    (t.id=f ∧ t.sites=B15.Core.Residual.B15Core.triple f ∧ t.a≠t.b ∧ t.a≠t.c ∧ t.b≠t.c))=true := by
  native_decide

def rim (k : Nat) (e : B15.Core.Residual.B15Core.Label × B15.Core.Residual.B15Core.Label) : Bool :=
  decide (e.1.val<k ∧ e.2.val=(e.1.val+1)%k)

def wave (k : Nat) (candidates known : List Order) : List Order :=
  candidates.filter fun t => t.darts.any fun e => rim k e ||
    known.any (fun u => decide (u.id≠t.id ∧ (e.2,e.1)∈u.darts))

def waves (k : Nat) (candidates : List Order) : Nat → List Order
  | 0 => []
  | j+1 => wave k candidates (waves k candidates j)

def candidates (s : Finset B15.Core.Residual.B15Core.Face) :=
  ((List.finRange 165).filter (fun f => decide (f∈s))).flatMap choices

def positive (k : Nat) (s : Finset B15.Core.Residual.B15Core.Face) : Residual.FanTopology.Faces :=
  (waves k (candidates s) 11).map Order.row

noncomputable section
variable {R : ℝ} (D : RadialStrictVoronoiCover 26 R) (A : Frame D.center D.rho D.boundary) (hb : D.B=15)

private def Actual (t : Order) : Prop :=
  ∃ f : D.Face, f.val=(B15.Core.Residual.B15Core.triple t.id).image (B15.Core.Residual.B15Core.label D A hb) ∧
    ∀ e∈t.darts, (B15.Core.Residual.B15Core.label D A hb e.1,B15.Core.Residual.B15Core.label D A hb e.2)∈directedEdges (positiveTriangle f)

private theorem label_shell (small : A.rim.size≤11) (v : B15.Core.Residual.B15Core.Label) (h : v.val<A.rim.size) :
    B15.Core.Residual.B15Core.label D A hb v=A.rim.vertex ⟨v.val,h⟩ := by
  have same : v=B15.Core.Residual.B15Core.rimLabel D A ⟨v.val,h⟩ := Fin.ext (Nat.mod_eq_of_lt v.isLt).symm
  exact (congrArg (B15.Core.Residual.B15Core.label D A hb) same).trans (B15.Core.Residual.B15Core.at_rim D A hb small _)

private theorem rim_forces (small : A.rim.size≤11) (f : D.Face) (inside : f.val⊆originalBlock A.root)
    (e : B15.Core.Residual.B15Core.Label × B15.Core.Residual.B15Core.Label) (start : rim A.rim.size e=true) :
    (B15.Core.Residual.B15Core.label D A hb e.2,B15.Core.Residual.B15Core.label D A hb e.1)∉directedEdges (positiveTriangle f) := by
  obtain ⟨ha,hb'⟩ := of_decide_eq_true start
  let i : Fin A.rim.size := ⟨e.1.val,ha⟩
  have ev : e.2.val=(finRotate A.rim.size i).val := hb'.trans (DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val i).symm
  have endLt : e.2.val<A.rim.size := ev.symm ▸ (finRotate A.rim.size i).isLt
  have same : (⟨e.2.val,endLt⟩ : Fin A.rim.size)=finRotate A.rim.size i := Fin.ext ev
  intro reflected
  rw [label_shell D A hb small _ endLt,same,label_shell D A hb small _ ha] at reflected
  have eq := directed_edge_unique D.normalizedCover f (A.rim.outsideFace i) _ reflected (A.rim.outside_edge i)
  have member : A.rim.support i∈f.val := by rw [eq,A.rim.outside_vertices]; simp
  exact (mem_interiorSites.mp (originalBlock_subset A.root (inside member))) (A.rim.support_outer i)

set_option maxRecDepth 4096 in
private theorem one_wave (q : (originalBlock A.root).card=11) (small : A.rim.size≤11)
    {known : List Order} (sound : ∀ u∈known,Actual D A hb u)
    {t : Order} (hit : t∈wave A.rim.size (candidates (B15.Core.Residual.B15Core.original D A hb)) known) :
    Actual D A hb t := by
  obtain ⟨generated,piv⟩ := List.mem_filter.mp hit
  obtain ⟨idx,inside,chosen⟩ := List.mem_flatMap.mp generated
  obtain ⟨eq,sh,ab,ac,bc⟩ := of_decide_eq_true (List.all_eq_true.mp (options idx) t chosen)
  have recorded : idx∈B15.Core.Residual.B15Core.original D A hb := of_decide_eq_true (List.mem_filter.mp inside).2
  have phys := (Finset.mem_filter.mp ((Finset.mem_filter.mp recorded).2)).1
  have sub := (Finset.mem_filter.mp ((Finset.mem_filter.mp recorded).2)).2
  let L := B15.Core.Residual.B15Core.label D A hb
  let f : D.Face := ⟨(B15.Core.Residual.B15Core.triple idx).image L,phys⟩
  have verts : f.val={L t.a,L t.b,L t.c} := by
    change (B15.Core.Residual.B15Core.triple idx).image L=_
    rw [←sh]
    simp [Order.sites]
  have inj := B15.Core.Residual.B15Core.injective_labels D A hb q
  obtain ⟨e,mem,origin⟩ := List.any_eq_true.mp piv
  have me : e.1≠e.2 ∧ L e.1∈f.val ∧ L e.2∈f.val := by
    simp only [Order.darts,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl <;> simp_all [ne_comm]
  have old : (L e.2,L e.1)∉directedEdges (positiveTriangle f) := by
    rcases Bool.or_eq_true_iff.mp origin with fromRim|fromFace
    · exact rim_forces D A hb small f sub e fromRim
    · obtain ⟨u,hu,valid⟩ := List.any_eq_true.mp fromFace
      obtain ⟨diff,reversed⟩ := of_decide_eq_true valid
      obtain ⟨g,vertices,good⟩ := sound u hu
      intro same
      have fg := directed_edge_unique D.normalizedCover g f _ (good _ reversed) same
      have img : (B15.Core.Residual.B15Core.triple u.id).image L=(B15.Core.Residual.B15Core.triple idx).image L :=
        vertices.symm.trans (congrArg Subtype.val fg)
      exact diff ((B15.Core.Residual.B15Core.finiteShape.2.2.2.1 ((Finset.image_injective inj) img)).trans eq.symm)
  have directed := (directed_or_swap_iff (siteGraph D.center) (positiveTriangle f)
      (positiveTriangle_valid D.normalizedCover f) (L e.1) (L e.2)).mpr
    ⟨fun h => me.1 (inj h),by rw [positiveTriangle_vertices]; exact me.2.1,by rw [positiveTriangle_vertices]; exact me.2.2⟩
  have head := directed.resolve_right old
  refine ⟨f,by rw [eq],?_⟩
  have atVert (x : B15.Core.Residual.B15Core.Label) (hx : x∈t.sites) : L x∈(positiveTriangle f).vertices := by
    rw [positiveTriangle_vertices]
    change L x∈(B15.Core.Residual.B15Core.triple idx).image L
    exact Finset.mem_image_of_mem L (sh ▸ hx)
  have ne {a b : B15.Core.Residual.B15Core.Label} (neq : a≠b) : L a≠L b := fun he => neq (inj he)
  have follow {a b c : B15.Core.Residual.B15Core.Label} (cIn : c∈t.sites) (ca : c≠a) (cb : c≠b)
      (first : (L a,L b)∈directedEdges (positiveTriangle f)) :=
    DiskCovering.Geometry.UnitDiskVoronoi.VoronoiOrientedStarPath.following_edges (positiveTriangle_valid D.normalizedCover f) first (atVert c cIn) (ne ca) (ne cb)
  simp only [Order.darts,List.mem_cons,List.not_mem_nil,or_false] at mem ⊢
  rcases mem with rfl|rfl|rfl
  · obtain ⟨next,last⟩ := follow (by simp [Order.sites] : t.c∈t.sites) ac.symm bc.symm head
    rintro _ (rfl|rfl|rfl) <;> assumption
  · obtain ⟨next,last⟩ := follow (by simp [Order.sites] : t.a∈t.sites) ab ac head
    rintro _ (rfl|rfl|rfl) <;> assumption
  · obtain ⟨next,last⟩ := follow (by simp [Order.sites] : t.b∈t.sites) bc ab.symm head
    rintro _ (rfl|rfl|rfl) <;> assumption

/-- Every directed face reached from the original positively oriented rim
by crossing shared edges is a true oriented face of the same diagram. -/
theorem positive_sound (hm : D.m=26) (full : originalBlock A.root=interiorSites D.center)
    (small : A.rim.size≤11) {row : Residual.FanTopology.Face}
    (mem : row∈positive A.rim.size (B15.Core.Residual.B15Core.original D A hb)) : trueRow D (DiskCovering.N26.Lower.Minimality.CoreCode.site D A hb) row := by
  let c := candidates (B15.Core.Residual.B15Core.original D A hb)
  have all (n : Nat) : ∀ t∈waves A.rim.size c n, Actual D A hb t := by
    induction n with
    | zero => simp [waves]
    | succ n ih => exact fun t ht => one_wave D A hb (B15.Core.Residual.B15Core.original_card D A hb hm full) small ih ht
  obtain ⟨t,stored,rfl⟩ := List.mem_map.mp mem
  obtain ⟨f,vertices,good⟩ := all 11 t stored
  have candidate : t∈c := (List.mem_filter.mp stored).1
  obtain ⟨id,_,chosen⟩ := List.mem_flatMap.mp candidate
  obtain ⟨eq,sh,_,_,_⟩ := of_decide_eq_true (List.all_eq_true.mp (options id) t chosen)
  refine ⟨f,?_,good (t.a,t.b) (List.mem_cons_self ..)⟩
  rw [vertices,eq,←sh]
  simp [Order.sites,Order.row,B15.Core.Residual.B15Core.label]

end
end DiskCovering.N26.Lower.Minimality.CoreOrientation
