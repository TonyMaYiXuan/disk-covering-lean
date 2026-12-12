module

public import DiskCovering.N30.Lower.B17.Base16.Geometry221
meta import DiskCovering.N30.Lower.B17.Base16.Geometry221
public import DiskCovering.N30.Lower.B17.Base16.Geometry228
meta import DiskCovering.N30.Lower.B17.Base16.Geometry228
public import DiskCovering.N30.Lower.B17.Base16.Geometry232
meta import DiskCovering.N30.Lower.B17.Base16.Geometry232
public import DiskCovering.N30.Lower.B17.Base16.OriginalText
meta import DiskCovering.N30.Lower.B17.Base16.OriginalText
public import DiskCovering.N30.Lower.Classification.Quadrilateral.FourStars
meta import DiskCovering.N30.Lower.Classification.Quadrilateral.FourStars

@[expose] public section
section
namespace DiskCovering.N30.Lower.B17.Base16.B16.ElevenPathFrame
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary
open DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.N30.Lower.B16.StarFaceGeometry DiskCovering.N30.Lower.B16.Individual Separator.SmallSide DiskCovering.N30.Lower.B17.Base16.B16.ElevenBands DiskCovering.N30.Lower.B17.Base16.B16.ElevenShell DiskCovering.N30.Lower.B17.Base16.B16.ElevenColors DiskCovering.N30.Lower.B17.Base16.B16.ElevenTriangle
open DiskCovering.N30.Lower.B17.Base16.B16.ElevenCatalogue (Z shell)
noncomputable section

def phase (s p q r i:I) : Fin 3 :=
  if (i-s).val<p.val then 0 else if q.val≤(i-s).val ∧ (i-s).val<q.val+r.val then 2 else 1

def shapeOK (p q r:I) : Prop := 0<p.val ∧ p.val≤q.val ∧ 0<r.val ∧ q.val+r.val≤11
instance (p q r:I) : Decidable (shapeOK p q r):=by unfold shapeOK;infer_instance

def serial (X C:Finset I) : Prop :=
  ∃s∈starts X,∃t∈starts C,
    let p:I:=⟨X.card%11, Nat.mod_lt _ (by decide)⟩
    let q:=t-s
    let r:I:=⟨C.card%11, Nat.mod_lt _ (by decide)⟩
    shapeOK p q r ∧ boundary X={s,s+p} ∧ boundary C={s+q,s+q+r} ∧
    ∀i:I,(i∈X ↔ phase s p q r i=0) ∧ (i∈C ↔ phase s p q r i=2)

instance (X C:Finset I) : Decidable (serial X C):=by unfold serial;infer_instance

set_option maxRecDepth 100000 in
theorem split (X C:Finset I) (lx:arc X) (lc:arc C) (dis:Disjoint X C) : serial X C := by
  let blocks:=(Finset.univ:Finset I).powerset.filter arc
  have check : blocks.checkAll (fun U=>blocks.checkAll (fun V=>decide (Disjoint U V → serial U V)))=true := by native_decide
  have inc {U:Finset I} (h:arc U) : U∈blocks:=Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),h⟩
  exact of_decide_eq_true ((Finset.checkAll_eq_true _ _).mp ((Finset.checkAll_eq_true _ _).mp check X (inc lx)) C (inc lc)) dis

variable {ρ:ℝ} (M:StrictModel ρ)
local notation "D" => M.diagram
local notation "Q" => originalBlock M.root
local notation "deep" => deepSites M.diagram.center
variable (P:Data M.diagram.center (originalBlock M.root)) (T:DiskCovering.N30.Lower.B17.Base16.B16.OriginalTrace.Trace M P) (hk:P.size=11) (C:Chart M P hk)
variable (hm:M.diagram.m=30) (hb:M.diagram.B=16)
local notation "rim" => site M P hk
local notation "w" => paint M P T hk C hm hb

structure Frame where
  start : I
  left : I
  cut : I
  right : I
  ident : Fin 3 ↪ Fin M.diagram.m
  shape : DiskCovering.N30.Lower.B17.Base16.B16.ElevenPath.Shape M (ident 0) (ident 1) (ident 2)
  widths : shapeOK left cut right
  colors : ∀i:I,w i=ident (phase start left cut right i)
  leftPorts : DiskCovering.N30.Lower.B17.Base16.B16.ElevenCore.ports M (ident 0) (ident 1)={rim start,rim (start+left)}
  rightPorts : DiskCovering.N30.Lower.B17.Base16.B16.ElevenCore.ports M (ident 2) (ident 1)={rim (start+cut),rim (start+cut+right)}

theorem frame {x y z:Fin M.diagram.m} (H:DiskCovering.N30.Lower.B17.Base16.B16.ElevenCore.Physical M x y z) (path:edgeCount D x y z=2) :
    Nonempty (Frame M P T hk C hm hb) := by
  obtain ⟨a,b,c,S⟩:=DiskCovering.N30.Lower.B17.Base16.B16.ElevenPath.shape M H path
  obtain ⟨lx,ex⟩:=DiskCovering.N30.Lower.B17.Base16.B16.ElevenPath.leaf M P T hk C hm hb H S path
  obtain ⟨lc,ec⟩:=DiskCovering.N30.Lower.B17.Base16.B16.ElevenPath.leaf M P T hk C hm hb H (ElevenPath.Shape.flip M S) path
  let X:=run M P T hk C hm hb a
  let V:=run M P T hk C hm hb c
  have mem (d:Fin M.diagram.m) (i:I) : i∈run M P T hk C hm hb d ↔ w i=d:=by simp [run]
  have dis:Disjoint X V:=Finset.disjoint_left.mpr (fun i b d=>S.distinct.2.1 (((mem _ _).mp b).symm.trans ((mem _ _).mp d)))
  obtain ⟨s,_,t,_,sizes,bd1,bd2,codes⟩:=split X V lx lc dis
  let p:I:=⟨X.card%11, Nat.mod_lt _ (by decide)⟩
  let q:=t-s
  let r:I:=⟨V.card%11, Nat.mod_lt _ (by decide)⟩
  let order:Fin 3→Fin M.diagram.m:=![a,b,c]
  have inj : Function.Injective order := by
    intro i j eq
    obtain ⟨ab,ac,bc⟩:=S.distinct
    fin_cases i <;> fin_cases j <;> simp_all [order]
  refine ⟨⟨s,p,q,r,⟨order,inj⟩,S,sizes,?_,?_,?_⟩⟩
  · intro i
    have sel : w i=a ∨ w i=b ∨ w i=c:=by simpa only [S.names,Finset.mem_insert,Finset.mem_singleton] using colored M P T hk C hm hb i
    have both:=codes i
    change (i∈X ↔ phase s p q r i=0) ∧ (i∈V ↔ phase s p q r i=2) at both
    change w i=order (phase s p q r i)
    rcases (show ∀j:Fin 3,j=0 ∨ j=1 ∨ j=2 by decide) (phase s p q r i) with e|e|e
    · rw [e];exact (mem _ _).mp (both.1.mpr e)
    · rw [e]
      rcases sel with ax|bx|cx
      · have e0:=both.1.mp ((mem _ _).mpr ax);rw [e] at e0;contradiction
      · exact bx
      · have e2:=both.2.mp ((mem _ _).mpr cx);rw [e] at e2;contradiction
    · rw [e];exact (mem _ _).mp (both.2.mpr e)
  · change boundary X={s,s+p} at bd1
    change DiskCovering.N30.Lower.B17.Base16.B16.ElevenCore.ports M a b={rim s,rim (s+p)}
    rw [←ex,bd1,Finset.image_insert,Finset.image_singleton]
  · change boundary V={s+q,s+q+r} at bd2
    change DiskCovering.N30.Lower.B17.Base16.B16.ElevenCore.ports M c b={rim (s+q),rim (s+q+r)}
    rw [←ec,bd2,Finset.image_insert,Finset.image_singleton]

variable (F:Frame M P T hk C hm hb)

theorem active_ends :
    F.start∈active M P hk ∧ F.start+F.left∈active M P hk ∧ F.start+F.cut∈active M P hk ∧
      F.start+F.cut+F.right∈active M P hk := by
  classical
  have used {d e:Fin M.diagram.m} {i:I} (inside:d∈deep) (port:rim i∈DiskCovering.N30.Lower.B17.Base16.B16.ElevenCore.ports M d e) : i∈active M P hk :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,d,inside,(Finset.mem_filter.mp port).2.1⟩
  have d0 : F.ident 0∈deep:=by rw [F.shape.names];simp
  have d2 : F.ident 2∈deep:=by rw [F.shape.names];simp
  exact ⟨used d0 (by rw [F.leftPorts]; simp),used d0 (by rw [F.leftPorts]; simp),
    used d2 (by rw [F.rightPorts]; simp),used d2 (by rw [F.rightPorts]; simp)⟩

end
end DiskCovering.N30.Lower.B17.Base16.B16.ElevenPathFrame
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.ElevenPlaced
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary
open DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.N30.Lower.B16.StarFaceGeometry DiskCovering.N30.Lower.B16.Individual Separator.SmallSide DiskCovering.N30.Lower.B17.Base16.B16.ElevenBands DiskCovering.N30.Lower.B17.Base16.B16.ElevenShell DiskCovering.N30.Lower.B17.Base16.B16.ElevenColors
open DiskCovering.N30.Lower.B17.Base16.B16.ElevenCatalogue (Z between central raw)
noncomputable section

variable {ρ:ℝ} (M:StrictModel ρ)
local notation "D" => M.diagram
local notation "Q" => originalBlock M.root
local notation "deep" => deepSites M.diagram.center
variable (P:Data M.diagram.center (originalBlock M.root)) (T:DiskCovering.N30.Lower.B17.Base16.B16.OriginalTrace.Trace M P) (hk:P.size=11) (C:Chart M P hk)
local notation "rim" => site M P hk
local notation "A" => active M P hk

def vertex (order:Fin 3 ↪ Fin M.diagram.m) (j:Z) : Fin M.diagram.m :=
  if h:j.val<11 then rim ⟨j.val,h⟩ else order ⟨j.val-11, by omega⟩

variable (order:Fin 3 ↪ Fin M.diagram.m) (deep_mem:∀j:Fin 3,order j∈(deepSites M.diagram.center))
local notation "v" => vertex M P hk order

theorem shell_vertex (i:I) : v (DiskCovering.N30.Lower.B17.Base16.B16.ElevenCatalogue.shell i)=rim i:=dite_eq_left i.isLt
theorem deep_vertex (i:Fin 3) : v (DiskCovering.N30.Lower.B17.Base16.B16.ElevenCatalogue.deep i)=order i:=by fin_cases i <;> rfl

include deep_mem in
theorem injective : Function.Injective v := by
  have tags : ∀j:Z,(∃s:I,j=DiskCovering.N30.Lower.B17.Base16.B16.ElevenCatalogue.shell s) ∨ ∃t:Fin 3,j=DiskCovering.N30.Lower.B17.Base16.B16.ElevenCatalogue.deep t:=by decide
  have apart (s:I) (j:Fin 3) : rim s≠order j:=fun eq=>
    (Finset.mem_sdiff.mp (deep_mem j)).2 (eq ▸ site_mem M P hk s)
  intro i j eq
  rcases tags i with ⟨s,rfl⟩|⟨t,rfl⟩ <;> rcases tags j with ⟨u,rfl⟩|⟨a,rfl⟩
  · rw [shell_vertex,shell_vertex] at eq
    exact congrArg DiskCovering.N30.Lower.B17.Base16.B16.ElevenCatalogue.shell (Fin.ext (by simpa only [Fin.val_cast] using congrArg Fin.val (P.vertex.injective eq)))
  · rw [shell_vertex,deep_vertex] at eq
    exact (apart s a eq).elim
  · rw [deep_vertex,shell_vertex] at eq
    exact (apart u t eq.symm).elim
  · rw [deep_vertex,deep_vertex] at eq
    exact congrArg DiskCovering.N30.Lower.B17.Base16.B16.ElevenCatalogue.deep (order.injective eq)

variable {x y z:Fin M.diagram.m} (H:DiskCovering.N30.Lower.B17.Base16.B16.ElevenCore.Physical M x y z)

include H in
theorem inside {a b:Fin M.diagram.m} (da:a∈deep) (db:b∈deep) (ne:a≠b)
    (f:M.diagram.Face) (af:a∈f.val) (bf:b∈f.val) : f∈DiskCovering.N30.Lower.B17.Base16.B16.ElevenFaces.inside M x y z := by
  simp only [H.names,Finset.mem_insert,Finset.mem_singleton] at da db
  simp only [DiskCovering.N30.Lower.B17.Base16.B16.ElevenFaces.inside,DiskCovering.N30.Lower.B17.Base16.B16.ElevenFaces.edgeFaces,Finset.mem_union,Finset.mem_inter,mem_star]
  rcases da with rfl|rfl|rfl <;> rcases db with rfl|rfl|rfl <;> tauto

include H in
/-- Transport every original DSS and SSS face with the same rim and deep
labels used for the four central faces. -/
theorem assemble (hm:M.diagram.m=30) (hb:M.diagram.B=16) (tag:I→Fin 3)
    (coloring:∀i:I,paint M P T hk C hm hb i=order (tag i)) (core:Finset (Finset Z))
    (center:core.image (Finset.image v)=(DiskCovering.N30.Lower.B17.Base16.B16.ElevenFaces.inside M x y z).image Subtype.val) :
    ∃b:Bool,(((bands A).biUnion (fun u=>ears u b)).image (Finset.image DiskCovering.N30.Lower.B17.Base16.B16.ElevenCatalogue.shell)∪
      (bands A).image (fun u=>({DiskCovering.N30.Lower.B17.Base16.B16.ElevenCatalogue.shell u.1,DiskCovering.N30.Lower.B17.Base16.B16.ElevenCatalogue.shell (u.1+u.2),DiskCovering.N30.Lower.B17.Base16.B16.ElevenCatalogue.deep (tag u.1)}:Finset Z))∪core).image
      (Finset.image v)=DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets M.diagram.center Q := by
  let B:=bands A
  obtain ⟨f,table⟩:=DiskCovering.N30.Lower.B17.Base16.B16.ElevenShell.table M P T hk C hm hb H
  let bit:=decide (∃u∈B,u.2.val=3 ∧ f u=true)
  have uniq:=(DiskCovering.N30.Lower.B17.Base16.B16.ElevenShell.census M P T hk C hm hb).2.2.2
  have per (u:Band) (hu:u∈B) : ears u (f u)=ears u bit := by
    by_cases big : u.2=3
    · have eq : bit=f u := by
        cases on:f u
        · apply decide_eq_false
          rintro ⟨s,hs,num,pos⟩
          have same:=Finset.card_le_one.mp uniq u (Finset.mem_filter.mpr ⟨hu,congrArg Fin.val big⟩)
            s (Finset.mem_filter.mpr ⟨hs,num⟩)
          rw [←same,on] at pos
          contradiction
        · exact decide_eq_true ⟨u,hu,congrArg Fin.val big,on⟩
      rw [eq]
    · simp only [ears,ite_eq_right big]
  have uni:=Finset.biUnion_congr rfl per
  let E:=B.biUnion (fun u=>ears u bit)
  have ear : (E.image (Finset.image DiskCovering.N30.Lower.B17.Base16.B16.ElevenCatalogue.shell)).image (Finset.image v)=shapeSet M P hk f := by
    rw [shapeSet,uni,Finset.image_image]
    apply Finset.image_congr
    intro u _
    simp only [Function.comp_apply,Finset.image_image]
    apply Finset.image_congr
    intro j _;exact shell_vertex M P hk order j
  have labels : (B.image (fun u=>({DiskCovering.N30.Lower.B17.Base16.B16.ElevenCatalogue.shell u.1,DiskCovering.N30.Lower.B17.Base16.B16.ElevenCatalogue.shell (u.1+u.2),DiskCovering.N30.Lower.B17.Base16.B16.ElevenCatalogue.deep (tag u.1)}:Finset Z))).image
      (Finset.image v)=B.image (marked M P hk C) := by
    rw [Finset.image_image]
    apply Finset.image_congr
    intro u hu
    dsimp only [B] at hu
    obtain ⟨g,_,rfl⟩:=Finset.mem_image.mp ((DiskCovering.N30.Lower.B17.Base16.B16.ElevenShell.all_bands M P hk C).symm ▸ hu)
    simp only [Function.comp_apply,Finset.image_insert,Finset.image_singleton,shell_vertex,
      deep_vertex,marked,color_at]
    rw [← coloring,show (band M P hk C g).1=(C.row g).start from rfl,at_start]
  have phys : (faces M.diagram.center Q).image Subtype.val=DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets M.diagram.center Q := by
    ext t
    constructor
    · rintro h
      obtain ⟨g,u,rfl⟩:=Finset.mem_image.mp h
      exact Finset.mem_filter.mpr ⟨g.property,(Finset.mem_filter.mp u).2⟩
    · rintro h
      obtain ⟨face,core⟩:=Finset.mem_filter.mp h
      exact Finset.mem_image.mpr ⟨⟨t,face⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,core⟩,rfl⟩
  refine ⟨bit,?_⟩
  rw [Finset.image_union,Finset.image_union,ear,labels,center,←table,phys]

include T in
theorem star_degree {α:Type*} [DecidableEq α] (placement:α→Fin M.diagram.m) (inj:Function.Injective placement) (Y:Finset (Finset α))
    (actual:Y.image (Finset.image placement)=DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets M.diagram.center Q) (d:α) (di:placement d∈deep) :
    (Y.filter (fun f=>d∈f)).card=DiskCovering.N30.Lower.B16.Individual.StarPayments.degree D (placement d) := by
  have equality : (Y.filter (fun f=>d∈f)).image (Finset.image placement)=(DiskCovering.N30.Lower.B16.StarFaceGeometry.star M.diagram.center (placement d)).image Subtype.val := by
    ext f
    constructor
    · intro h
      obtain ⟨g,ig,rfl⟩:=Finset.mem_image.mp h
      obtain ⟨known,inc⟩:=Finset.mem_filter.mp ig
      have real : g.image placement∈DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets M.diagram.center Q := actual ▸ Finset.mem_image_of_mem _ known
      let u:M.diagram.Face:=⟨g.image placement,(Finset.mem_filter.mp real).1⟩
      exact Finset.mem_image.mpr ⟨u,(mem_star u _).mpr (Finset.mem_image_of_mem _ inc),rfl⟩
    · intro h
      obtain ⟨g,ig,rfl⟩:=Finset.mem_image.mp h
      have inc:=(mem_star g _).mp ig
      have internal : g.val⊆Q:=T.full.symm ▸ (core_iff D g).mp (at_deep D di inc)
      have real : g.val∈Y.image (Finset.image placement):=actual.symm ▸ Finset.mem_filter.mpr ⟨g.property,internal⟩
      obtain ⟨f,valid,eq⟩:=Finset.mem_image.mp real
      rw [←eq] at inc
      obtain ⟨u,mem,atj⟩:=Finset.mem_image.mp inc
      exact Finset.mem_image.mpr ⟨f,Finset.mem_filter.mpr ⟨valid,inj atj ▸ mem⟩,eq⟩
  have card:=congrArg Finset.card equality
  rw [Finset.card_image_of_injective _ (Finset.image_injective inj),Finset.card_image_of_injective _ Subtype.val_injective] at card
  exact card.trans (star_card M.diagram.normalizedCover (mem_interiorSites.mp (Finset.mem_sdiff.mp di).1))

include T deep_mem in
/-- The full number of true incident faces agrees with the labelled degree. -/
theorem tally (Y:Finset (Finset Z)) (actual:Y.image (Finset.image v)=DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets M.diagram.center Q) (j:Fin 3) :
    (Y.filter (fun f=>DiskCovering.N30.Lower.B17.Base16.B16.ElevenCatalogue.deep j∈f)).card=DiskCovering.N30.Lower.B16.Individual.StarPayments.degree D (order j) := by
  have named:=deep_vertex M P hk order j
  have d:=star_degree M P T v (injective M P hk order deep_mem) Y actual (DiskCovering.N30.Lower.B17.Base16.B16.ElevenCatalogue.deep j) (named.symm ▸ deep_mem j)
  rw [named] at d
  exact d

end
end DiskCovering.N30.Lower.B17.Base16.B16.ElevenPlaced
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.ElevenTriangleFrame
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary
open DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.N30.Lower.B16.StarFaceGeometry DiskCovering.N30.Lower.B16.Individual Separator.SmallSide DiskCovering.N30.Lower.B17.Base16.B16.ElevenBands DiskCovering.N30.Lower.B17.Base16.B16.ElevenShell DiskCovering.N30.Lower.B17.Base16.B16.ElevenColors DiskCovering.N30.Lower.B17.Base16.B16.ElevenTriangle
open DiskCovering.N30.Lower.B17.Base16.B16.ElevenCatalogue (between)
noncomputable section

def serial (A B V:Finset I) : Prop :=
  ∃s∈starts A,∃b:Bool,
    let P:I:=⟨A.card%11, Nat.mod_lt _ (by decide)⟩
    let Q:I:=⟨(A.card+(if b then V else B).card)%11, Nat.mod_lt _ (by decide)⟩
    0<P.val ∧ P.val<Q.val ∧ ∀i:I,
      (i∈A ↔ between s P Q i=0) ∧ (i∈(if b then V else B) ↔ between s P Q i=1) ∧
      (i∈(if b then B else V) ↔ between s P Q i=2)

instance (A B V:Finset I) : Decidable (serial A B V):=by unfold serial;infer_instance

def intervals := (Finset.univ:Finset I).powerset.filter arc

set_option maxRecDepth 100000 in
theorem split3 (A B V:Finset I) (ax:arc A) (by':arc B) (cz:arc V) (dis:Disjoint A B)
    (fill:V=Finset.univ \ (A∪B)) : serial A B V := by
  have check : intervals.checkAll (fun X=>intervals.checkAll (fun Y=>
      decide (Disjoint X Y → arc (Finset.univ \ (X∪Y)) → serial X Y (Finset.univ \ (X∪Y)))))=true := by native_decide
  have member {Z:Finset I} (h:arc Z) : Z∈intervals:=Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _),h⟩
  rw [fill] at cz ⊢
  exact of_decide_eq_true ((Finset.checkAll_eq_true _ _).mp ((Finset.checkAll_eq_true _ _).mp check A (member ax)) B (member by')) dis cz

theorem breaks : ∀s p q:I,0<p.val → p.val<q.val →
    between s p q s=0 ∧ between s p q (s-1)=2 ∧ between s p q (s+p)=1 ∧ between s p q (s+p-1)=0 ∧
    between s p q (s+q)=2 ∧ between s p q (s+q-1)=1 := by native_decide

variable {ρ:ℝ} (M:StrictModel ρ)
local notation "D" => M.diagram
local notation "Q" => originalBlock M.root
local notation "deep" => deepSites M.diagram.center
variable (P:Data M.diagram.center (originalBlock M.root)) (T:DiskCovering.N30.Lower.B17.Base16.B16.OriginalTrace.Trace M P) (hk:P.size=11) (C:Chart M P hk)
variable (hm:M.diagram.m=30) (hb:M.diagram.B=16)
local notation "w" => paint M P T hk C hm hb

structure Frame where
  start : I
  cut : I
  stop : I
  order : Fin 3 ↪ Fin M.diagram.m
  size : 0<cut.val ∧ cut.val<stop.val
  deepSet : Finset.univ.image order=deep
  colors : ∀i:I,w i=order (between start cut stop i)

theorem frame {x y z:Fin M.diagram.m} (H:DiskCovering.N30.Lower.B17.Base16.B16.ElevenCore.Physical M x y z) (tri:edgeCount D x y z=3) :
    Nonempty (Frame M P T hk C hm hb) := by
  let A:=run M P T hk C hm hb x
  let B:=run M P T hk C hm hb y
  let V:=run M P T hk C hm hb z
  have inc (d:Fin M.diagram.m) (i:I) : i∈run M P T hk C hm hb d ↔ w i=d:=by simp [run]
  have dx : x∈deep:=by rw [H.names];simp
  have dy : y∈deep:=by rw [H.names];simp
  have dz : z∈deep:=by rw [H.names];simp
  have arcs:=(DiskCovering.N30.Lower.B17.Base16.B16.ElevenTriangle.colors M P T hk C hm hb H tri).2.2
  have dis : Disjoint A B:=Finset.disjoint_left.mpr (fun i a b=>H.distinct.1 (((inc _ _).mp a).symm.trans ((inc _ _).mp b)))
  have fill : V=Finset.univ \ (A∪B) := by
    ext i
    simp only [Finset.mem_sdiff,Finset.mem_univ,true_and,Finset.mem_union,A,B,V,inc]
    have declared : w i=x ∨ w i=y ∨ w i=z:=by
      simpa only [H.names,Finset.mem_insert,Finset.mem_singleton] using colored M P T hk C hm hb i
    constructor
    · intro eq bad
      rcases bad with tx|ty
      · exact H.distinct.2.1 (tx.symm.trans eq)
      · exact H.distinct.2.2 (ty.symm.trans eq)
    · intro none
      rcases declared with e|e|e
      · exact (none (Or.inl e)).elim
      · exact (none (Or.inr e)).elim
      · exact e
  obtain ⟨s,_,b,lo,lt,classes⟩:=split3 A B V (arcs x dx) (arcs y dy) (arcs z dz) dis fill
  let p:I:=⟨A.card%11, Nat.mod_lt _ (by decide)⟩
  let q:I:=⟨(A.card+(if b then V else B).card)%11, Nat.mod_lt _ (by decide)⟩
  let a:Fin 3→Fin M.diagram.m:=![x,if b then z else y,if b then y else z]
  have inj : Function.Injective a := by
    intro i j e
    obtain ⟨xy,xz,yz⟩:=H.distinct
    cases b <;> fin_cases i <;> fin_cases j <;> simp_all [a]
  have image : Finset.univ.image a=deep := by
    rw [H.names]
    have eq : (Finset.univ:Finset (Fin 3))={0,1,2}:=by decide
    rw [eq]
    cases b
    · simp [a]
    · simp [a,Finset.pair_comm]
  refine ⟨⟨s,p,q,⟨a,inj⟩,⟨lo,lt⟩,image,?_⟩⟩
  intro i
  have parts:=classes i
  change _=a (between s p q i)
  change (i∈A ↔ between s p q i=0) ∧ (i∈(if b then V else B) ↔ between s p q i=1) ∧
    (i∈(if b then B else V) ↔ between s p q i=2) at parts
  rcases (show ∀j:Fin 3,j=0 ∨ j=1 ∨ j=2 by decide) (between s p q i) with t|t|t
  · rw [t];exact (inc _ _).mp (parts.1.mpr t)
  · have h:=parts.2.1.mpr t
    rw [t]
    cases b <;> exact (inc _ _).mp h
  · have h:=parts.2.2.mpr t
    rw [t]
    cases b <;> exact (inc _ _).mp h

variable (F:Frame M P T hk C hm hb)

def vertex (j:DiskCovering.N30.Lower.B17.Base16.B16.ElevenCatalogue.Z) : Fin M.diagram.m :=
  if h:j.val<11 then site M P hk ⟨j.val,h⟩ else F.order ⟨j.val-11, by omega⟩

theorem shell_vertex (i:I) : vertex M P T hk C hm hb F (DiskCovering.N30.Lower.B17.Base16.B16.ElevenCatalogue.shell i)=site M P hk i :=
  dite_eq_left i.isLt

theorem deep_vertex (j:Fin 3) : vertex M P T hk C hm hb F (DiskCovering.N30.Lower.B17.Base16.B16.ElevenCatalogue.deep j)=F.order j := by
  fin_cases j <;> rfl

theorem deep_mem (j:Fin 3) : F.order j∈deep := F.deepSet ▸ Finset.mem_image_of_mem _ (Finset.mem_univ j)

theorem active_cuts :
    F.start∈active M P hk ∧ F.start+F.cut∈active M P hk ∧ F.start+F.stop∈active M P hk := by
  obtain ⟨u,v,a,b,c,d⟩:=breaks F.start F.cut F.stop F.size.1 F.size.2
  have real (i:I) {j k:Fin 3} (ne:j≠k) (f:between F.start F.cut F.stop i=j)
      (g:between F.start F.cut F.stop (i-1)=k) : i∈active M P hk := by
    have diff : w i≠w (i-1):=by
      rw [F.colors,F.colors,f,g]
      exact F.order.injective.ne ne
    exact (transition M P T hk C hm hb i diff).1
  exact ⟨real _ (by decide : (0:Fin 3)≠2) u v,real _ (by decide : (1:Fin 3)≠0) a b,
    real _ (by decide : (2:Fin 3)≠1) c d⟩

end
end DiskCovering.N30.Lower.B17.Base16.B16.ElevenTriangleFrame
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.SixRingFan
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.ShortSeparator Classification.MinimumStress Classification.MinimumWeights
open Classification.FaceStressModel
open B15.PositiveCells DiskCovering.N30.Lower.B16.Leaf.Price Leaf.Price DiskCovering.N30.Lower.B16.StarFaceGeometry DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open DiskCovering.N30.Lower.B16.LongCells DiskCovering.N30.Lower.B17.Base16.B16.LongCells LongCells.SixPlain LongCells.SixPlain.Strips LongCells.Double LongCells.Double.Source
open LongCells.SixPlain.Strips.Eleven.Supplement DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
open Energy.Graph.IntegerGram DiskCovering.N30.Lower.B16.Individual.Hermitian
open scoped BigOperators
noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ) {w : Leg (Classification.MinimumStress.original M).val → ℝ}
variable {C : MinimumCell M w} {h : C.band=.six} {P f g}
variable {F : LongCells.Double.PairedTen.Six M C h P f g} {rev : Bool}
variable (R : Ring ((Classification.MinimumStress.original M).val) ((((Classification.MinimumStress.original M).val).boundary.next) C.first) P.middle) (K : SixPacket M F false rev) (hb : (((Classification.MinimumStress.original M).val).B)=16)

include K in
theorem reject_left_pair (hn : M.diagram.m=30) (hB : M.diagram.B=16) (S : DiskCovering.N30.Lower.B16.LongCells.ReactionSum.Gaps M w)
    (A : Anchors M w) (two : C.inside=2) (hk : R.K=11) (fill : LongCells.CapThree.Filling (Classification.MinimumStress.original M).val P 0)
    (loads : ∀ u : RunPort R, u.1≠R.mark → loadedPort M R u) (T : LongCells.SixPlain.Strips.Inside.Sides M R rev)
    (different : T.left≠T.right) (G : DoubleFan M R (rev:=rev) hb 3)
    (degree : (neighbors (((Classification.MinimumStress.original M).val).center) (R.shell (LongCells.SixPlain.Strips.Whole.index R rev 3))).card=5)
    (width : (LongCells.SixPlain.Strips.Whole.digits R rev)[3]! = 1) (i : Fin 125) (found : Matches (chartAt i.val) (LongCells.SixPlain.Strips.Whole.digits R rev) 3 5 .adjacentNonEar) : False := by
  let W := LongCells.SixPlain.Strips.Whole.digits R rev
  obtain ⟨mw,mj,_,mk⟩ := found
  obtain ⟨raw,bills,patch,len,realL,realR⟩ := LongCells.SixPlain.Strips.Eleven.Supplement.LeftPair.read i mk mj (by rw [mw]; exact width)
  rw [mw] at raw bills patch len realL realR
  let z (u : Site) := if u.val=73 then placed M rev T.z else if u.val=74 then witness M rev T.right
    else G.points M R K hb u
  have collar (u : Site) (hu : u.val<70) : z u=LongCells.SixPlain.Strips.Whole.points M R K hb u := by
    simp only [z,ite_eq_right (by omega : u.val≠73),ite_eq_right (by omega : u.val≠74),G.first M R K hb u hu]
  have shell (k : ℕ) (hi : k<R.K) : z (node (LongCells.SixPlain.Strips.Eleven.Supplement.Short.middle k))=placed M rev (LongCells.SixPlain.Strips.Whole.vertex M R (rev:=rev) hb (LongCells.SixPlain.Strips.Eleven.Supplement.Short.middle k)) := by
    have size := R.size
    have low : LongCells.SixPlain.Strips.Eleven.Supplement.Short.middle k<70 := by dsimp [LongCells.SixPlain.Strips.Eleven.Supplement.Short.middle,LongCells.SixPlain.Strips.Whole.shellNode]; split_ifs <;> omega
    rw [collar _ (by change LongCells.SixPlain.Strips.Eleven.Supplement.Short.middle k%96<70; rw [Nat.mod_eq_of_lt (by omega)]; exact low),
      LongCells.SixPlain.Strips.Eleven.Supplement.Short.middle,LongCells.SixPlain.Strips.Whole.shell_name,LongCells.SixPlain.Strips.Whole.shells M R K hb k hi]
  have mid : z (node 70)=placed M rev G.mid := rfl
  have other : z (node 73)=placed M rev T.z := rfl
  have hs : G.mid=T.y := (left_double M R hb G T).2
  have mirrors := core_mirrors M R K hb T z collar 70 73 (mid.trans (congrArg (placed M rev) hs)) other
  have l := shell 3 (by omega)
  have c := shell 4 (by omega)
  have r := shell 5 (by omega)
  have capL := cap_bill M G.left_mark (shell 2 (by omega)) l mid (show z (node 71)=witness M rev G.left from rfl)
  have capR := cap_bill M G.right_mark mid l c (show z (node 72)=witness M rev G.right from rfl)
  have rm : Mark (Classification.MinimumStress.original M).val rev T.right (LongCells.SixPlain.Strips.Whole.vertex M R (rev:=rev) hb 32) (LongCells.SixPlain.Strips.Whole.vertex M R (rev:=rev) hb 36) T.z := by
    simpa only [show 32=LongCells.SixPlain.Strips.Whole.shellNode 4 from rfl,show 36=LongCells.SixPlain.Strips.Whole.shellNode 5 from rfl,LongCells.SixPlain.Strips.Whole.shell_name] using T.rightMark
  have capO := cap_bill M rm c r other (show z (node 74)=witness M rev T.right from rfl)
  obtain ⟨L,eq⟩ := G.relabel M R hb hk (by decide) 70 (by decide) z mid shell
  have included : L.selected ⊆ LongCells.SixPlain.Strips.Eleven.innerStar R (LongCells.SixPlain.Strips.Whole.index R rev 3) := by
    rw [eq]
    intro f mem
    rcases Finset.mem_insert.mp mem with left | right
    · exact left ▸ G.left_mem
    · exact (Finset.mem_singleton.mp right) ▸ G.right_mem
  have hm : (((Classification.MinimumStress.original M).val).m)=30 := M.trace_initial.symm ▸ hn
  have pr := (partition_paid M R K hb hm hk z collar G.left L included patch
    (by change (LongCells.SixPlain.Strips.Eleven.Supplement.Short.outerFaces W 3).length+2=5; rw [show (LongCells.SixPlain.Strips.Eleven.Supplement.Short.outerFaces W 3).length = 3 from len]) degree (Or.inr rfl)).2
  apply impossible M R K hb hn hB S A two fill loads i z mw collar
  intro b mem
  rcases List.mem_append.mp mem with rod | amt
  · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp rod
    rw [raw] at hq
    rcases List.mem_append.mp hq with old | extra
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at old
      rcases old with rfl | rfl
      · exact LongCells.SixPlain.Strips.Eleven.Supplement.Short.old_rod M R K hb z collar false realL
      · exact LongCells.SixPlain.Strips.Eleven.Supplement.Short.old_rod M R K hb z collar true realR
    rcases List.mem_append.mp extra with left | more
    · exact cap_edges M capL left
    rcases List.mem_append.mp more with right | rr
    · exact cap_edges M capR right
    rcases List.mem_append.mp rr with other | mm
    · exact cap_edges M capO other
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mm
    rcases mm with rfl | rfl
    · exact mirrors.1
    · exact mirrors.2
  · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp amt
    rw [bills] at hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl | rfl
    · let E := Finset.univ \ collarSet R
      let cut := insert T.right L.selected
      have away : T.right∉L.selected := by
        intro hit
        have seen := (mem_star _ _).mp (Finset.mem_sdiff.mp (included hit)).1
        have not := (far_from_flank M R hb T different).1
        rw [show 35=LongCells.SixPlain.Strips.Whole.shellNode 3 from rfl,LongCells.SixPlain.Strips.Whole.shell_name] at not
        exact not seen
      have safe : cut ⊆ E := by
        intro f hf
        rcases Finset.mem_insert.mp hf with direct | inL
        · exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,direct ▸ T.right_inner⟩
        · exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,(Finset.mem_sdiff.mp (included inL)).2⟩
      refine complement_of_value M R K hb hk z collar hm _ cut ?_ safe (12*triCap) ?_
      · have io := (triangle_value z 32 36 73).trans capO.area
        rw [List.flatMap_append]
        dsimp only [valuation] at io ⊢
        rw [value_append,show value (List.flatMap triangle (LongCells.SixPlain.Strips.Eleven.Supplement.Four.innerFaces 3)) (Energy.Graph.Physical.coords z) =
          8*∑ f∈L.selected,B15.PositiveCells.OriginalRows.originalArea M f from L.value]
        simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,LongCells.SixPlain.Strips.Eleven.Supplement.LeftPair.other,io,cut,
          Finset.sum_insert away]
        ring
      · have total := (diagram_faces (Classification.MinimumStress.original M).val).2
        have all : Fintype.card (((Classification.MinimumStress.original M).val).Face)=42 := by
          have e : Fintype.card (((Classification.MinimumStress.original M).val).Face) = (((Classification.MinimumStress.original M).val).faces.card) := Fintype.card_coe _
          omega
        have n : (E\cut).card=12 := by
          dsimp only [E, cut]
          rw [Finset.card_sdiff_of_subset safe,Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,
            all,collar_size R hb,hk,Finset.card_insert_of_notMem away,eq,Finset.card_pair G.distinct]
        have cap := region_cap M (E\cut)
        rw [n] at cap
        dsimp only [E, cut] at cap
        simpa only [Rat.cast_mul,Rat.cast_ofNat,Nat.cast_ofNat] using cap
    · exact pr

/-- The original two-face chart at slot three rules out the second word.
Only the four Euler matrices for word 2515753 remain for a non-ear core. -/
theorem only_euler_word (hn : M.diagram.m=30) (hb : M.diagram.B=16) (S : DiskCovering.N30.Lower.B16.LongCells.ReactionSum.Gaps M w)
    (A : Anchors M w) (two : C.inside=2) (H : FullReadings M C h) (hk : H.rim.K=11)
    (word : LongCells.SixPlain.Strips.Whole.digits H.rim rev ∈ LongCells.SixPlain.Strips.Inside.finalWords) (T : LongCells.SixPlain.Strips.Inside.Sides M H.rim rev) (nonEar : T.left≠T.right) :
    LongCells.SixPlain.Strips.Whole.digits H.rim rev=LongCells.SixPlain.Strips.Eleven.Supplement.Separate.exceptional₀ := by
  rcases nonEar_words M hn hb S A two H hk word T nonEar with win | ⟨second,_,_⟩
  · exact win
  let s := LongCells.SixPlain.Strips.Whole.index H.rim rev 3
  have b : (((Classification.MinimumStress.original M).val).B)=16 := M.trace_initial.symm ▸ hb
  have degree := ((adjacent_census M hn hb S A two H hk word T).2 nonEar).2.2.1
  have width : (LongCells.SixPlain.Strips.Whole.digits H.rim rev)[3]! = 1 := by rw [second]; decide
  have digit := LongCells.SixPlain.Strips.Whole.slot_eq H.rim rev (by omega : 3<H.rim.K)
  have count := LongCells.SixPlain.Strips.Eleven.inner_count H.rim b s
  obtain ⟨t⟩ := original M hn hb _ _ H.rim s
  rw [← face_count H.rim s t] at count
  change (neighbors (((Classification.MinimumStress.original M).val).center) (H.rim.shell s)).card=5 at degree
  change (LongCells.SixPlain.Strips.Whole.digits H.rim rev)[3]! = H.rim.count s at digit
  have size : t.length=3 := by omega
  obtain ⟨G,_⟩ := doubleFan M H.rim b hk (j:=3) (by decide) s rfl t size
  obtain ⟨K,_⟩ := H.roots rev
  obtain ⟨i,row⟩ := LongCells.SixPlain.Strips.Eleven.Supplement.LeftPair.exceptional_one
  exact (reject_left_pair M H.rim K b hn hb S A two hk H.filling H.legs T nonEar G degree width i
    (second ▸ row)).elim

end
end DiskCovering.N30.Lower.B17.Base16.B16.SixRingFan
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.QuadFourRetained
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.ThreeEdge Classification.ShortSeparator Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open Classification.ShortCaps (steps path_injOn)
open Classification.BoundaryFacePrices Classification.EighteenFan.OuterPairs
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open Separator.SmallSide B15.PositiveCells.ShellFan DiskCovering.N30.Lower.B16.StarFaceGeometry DiskCovering.N30.Lower.B17.Base16.B16.QuadFourBudget
open scoped BigOperators
noncomputable section

variable {ρ:ℝ} (M:StrictModel ρ)
local notation "D" => M.diagram
variable (P:Data M.diagram.center (originalBlock M.root)) (T:DiskCovering.N30.Lower.B17.Base16.B16.OriginalTrace.Trace M P) {m:ℕ} [NeZero m] (hk:P.size=m) (i:Fin m)
variable (L:DiskCovering.N30.Lower.B17.Base16.B16.MaximalQuad.Cap M P T hk i)
local notation "v" => vertex M P hk i

include T in
theorem size (hm:M.diagram.m=30) (hb:M.diagram.B=16) : (residual D L.C).card≤21 := by
  let a:=L.a
  let k:=L.k
  let l:=M.diagram.B-k
  have h0:=L.widths.1
  have hi:=L.widths.2
  have ht:k+l=M.diagram.B:=by dsimp only [l,k];omega
  have short:k<M.diagram.B:=by dsimp only [k];omega
  have inj:=Classification.ThreeEdge.no_ears_injective D (DiskCovering.N30.Lower.B17.Base16.B16.TightMothers.zero_ears M hm hb)
  let ix:=fun j : Fin l=>path D a (k+j.val)
  let F:=fun j : Fin l=>face D (ix j)
  let A:=Finset.univ.image F
  let V:=outsideFaces D L.C
  have off (j : Fin l) : ix j∉steps D a k:=by
    intro mem; obtain ⟨u,hu,eq⟩:=Finset.mem_image.mp mem
    have v0:=Finset.mem_range.mp hu
    have j0:=j.isLt
    have same:=path_injOn D a (k:=M.diagram.B) le_rfl (Finset.mem_range.mpr (by omega : u<M.diagram.B))
      (Finset.mem_range.mpr (by omega : k+j.val<M.diagram.B)) eq
    omega
  have injection : Function.Injective F:=by
    intro i j eq
    have iv:=i.isLt
    have jv:=j.isLt
    have same:=path_injOn D a (k:=M.diagram.B) le_rfl (Finset.mem_range.mpr (by omega : k+i.val<M.diagram.B))
      (Finset.mem_range.mpr (by omega : k+j.val<M.diagram.B)) (inj eq)
    exact Fin.ext (by omega)
  have sub : A⊆V:=by
    intro f hf; obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp hf
    exact outside_edge_face D L.C short.le (off j)

  have sz:DiskCovering.N30.Lower.B17.Base16.B16.MotherChords.Sizes m:=by have z:=T.sizes;unfold DiskCovering.N30.Lower.B17.Base16.B16.MotherChords.Sizes;omega
  have m_ge : 10 ≤ m := by rcases sz with hn|hn|hn <;> omega
  have ne:v 1≠v 2:=(vertex_inj M P hk i).ne (Fin.ne_of_val_ne (by
    show 1 % m ≠ 2 % m
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    decide))
  have large:=two_inside_count D h0 short L.C (L.inside.symm ▸ (show v 1∈({v 1,v 2}:Finset _) by simp))
    (L.inside.symm ▸ (show v 2∈({v 1,v 2}:Finset _) by simp)) ne
  have total:=Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (capFaces D L.C))
  rw [Finset.card_univ,Fintype.card_coe] at total
  have num:=(diagram_faces D).2
  have asize : A.card=l := by
    dsimp only [A];rw [Finset.card_image_of_injective _ injection,Finset.card_univ,Fintype.card_fin]
  change (V\A).card≤21
  have part:=Finset.card_sdiff_add_card_eq_card sub
  change V.card+(capFaces D L.C).card=M.diagram.faces.card at total
  dsimp only [k] at ht
  omega

include T in
theorem retains (hm:M.diagram.m=30) (hb:M.diagram.B=16) {f:M.diagram.Face} (outside:f∉capFaces D L.C)
    (many:2≤(f.val∩Q D).card) : f∈residual D L.C := by
  have zero:=DiskCovering.N30.Lower.B17.Base16.B16.TightMothers.zero_ears M hm hb
  have sites:=Classification.B17Profile.SeventeenProfile.TipPrice.singles_of_no_ear_span D (mixed_span M P T.full (by omega)) zero
  have one (u:Fin M.diagram.B) : ((face D u).val∩Q D).card=1 := by
    have hf : face D u ∈ layer D (Q D) 1 := sites ▸ Finset.mem_image_of_mem _ (Finset.mem_univ u)
    exact (Finset.mem_filter.mp hf).2
  have place {f:M.diagram.Face} (out:f∉capFaces D L.C) (many:2≤(f.val∩Q D).card) : f∈residual D L.C := by
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,out⟩,?_⟩
    rintro hit
    obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp hit
    have limit:=one (path D L.a (L.k+j.val))
    omega
  exact place outside many

include T in
theorem original (hm:M.diagram.m=30) (hb:M.diagram.B=16) {z:Fin M.diagram.m} (dz:z∈deepSites M.diagram.center) :
    DiskCovering.N30.Lower.B16.StarFaceGeometry.star M.diagram.center z⊆residual D L.C ∧
    L.leftFlank∈residual D L.C ∧ L.rightFlank∈residual D L.C ∧
    L.leftFlank∉DiskCovering.N30.Lower.B16.StarFaceGeometry.star M.diagram.center z ∧ L.rightFlank∉DiskCovering.N30.Lower.B16.StarFaceGeometry.star M.diagram.center z := by
  have place {f:M.diagram.Face} (out:f∉capFaces D L.C) (many:2≤(f.val∩Q D).card) : f∈residual D L.C :=
    retains M P T hk i L hm hb out many
  have shell (j:Fin m) : v j∈shellSites M.diagram.center:=site_mem M P hk (i+j)
  have shut (j:Fin m) : z≠v j:=fun eq=>(Finset.mem_sdiff.mp dz).2 (eq.symm ▸ shell j)
  have member (j:Fin m) : v j∈Q D:=by classical exact (Finset.mem_filter.mp (shell j)).1
  have sz:DiskCovering.N30.Lower.B17.Base16.B16.MotherChords.Sizes m:=by have n:=T.sizes;unfold DiskCovering.N30.Lower.B17.Base16.B16.MotherChords.Sizes;omega
  have m_ge : 10 ≤ m := by rcases sz with hn|hn|hn <;> omega
  have left:v (-1)≠v 0:=(vertex_inj M P hk i).ne (fun e => by
    have h1 : (1 : Fin m) = 0 := neg_eq_zero.mp e
    have h2 := congrArg Fin.val h1
    rw [Fin.val_zero, show (1 : Fin m).val = 1 % m from rfl, Nat.mod_eq_of_lt (by omega)] at h2
    omega)
  have right:v 3≠v 4:=(vertex_inj M P hk i).ne (Fin.ne_of_val_ne (by
    show 3 % m ≠ 4 % m
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    decide))
  have two {j k:Fin m} {f:M.diagram.Face} (pair:v j≠v k) (inc:v j∈f.val ∧ v k∈f.val) : 2≤(f.val∩Q D).card := by
    have incl : ({v j,v k}:Finset _)⊆f.val∩Q D:=Finset.insert_subset_iff.mpr
      ⟨Finset.mem_inter.mpr ⟨inc.1,member j⟩,Finset.singleton_subset_iff.mpr (Finset.mem_inter.mpr ⟨inc.2,member k⟩)⟩
    simpa only [Finset.card_pair pair] using Finset.card_le_card incl
  have lp:=L.leftNames
  have rp:=L.rightNames
  rw [L.first] at lp
  rw [L.last] at rp
  have lo : M.diagram.boundary.owner L.a∈L.leftFlank.val:=by rw [L.leftNames];simp
  have ro : M.diagram.boundary.owner (path D L.a L.k)∈L.rightFlank.val:=by rw [L.rightNames];simp
  refine ⟨?_,place L.outsideLeft (two left (by rw [lp];simp)),place L.outsideRight (two right (by rw [rp];simp)),?_,?_⟩
  · intro f hf
    have inc:=(mem_star f z).mp hf
    have h : (f.val∩Q D).card = 3 := (Finset.mem_filter.mp (at_deep D dz inc)).2
    apply place _ (by omega)
    intro bad
    have zp : z≠L.C.p:=by rw [L.first];exact shut _
    have zs : z≠L.C.s:=by rw [L.last];exact shut _
    have inside:z∈insideSites D L.C:=Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp dz).1,zp,zs,f,bad,inc⟩
    rw [L.inside,Finset.mem_insert,Finset.mem_singleton] at inside
    exact inside.elim (shut 1) (shut 2)
  · intro p
    exact out D _ ((core_iff D _).mp (at_deep D dz ((mem_star _ _).mp p)) lo)
  · intro p
    exact out D _ ((core_iff D _).mp (at_deep D dz ((mem_star _ _).mp p)) ro)

end
end DiskCovering.N30.Lower.B17.Base16.B16.QuadFourRetained
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.TenWalk
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.N30.Lower.B17.Base16.B16.ElevenShell Separator.SmallSide
open DiskCovering.N30.Lower.B17.Base16.B16.TenLocal (sites)
open scoped BigOperators
abbrev I := Fin 10
abbrev J := Fin 4
abbrev Band := DiskCovering.N30.Lower.B17.Base16.B16.ElevenShell.BandAt 10

theorem rim : ∀(u:Band)(i:I),1≤u.2.val → u.2.val≤3 →
    (u.1=i → owns u i=true) ∧ (u.1+u.2=i → owns u (i-1)=true) ∧
    (owns u i=true → u.1≠i → owns u (i-1)=true) := by decide +kernel

noncomputable section
variable {ρ:ℝ} (M:StrictModel ρ)
local notation "D" => M.diagram
variable (P:Data M.diagram.center (originalBlock M.root)) (T:DiskCovering.N30.Lower.B17.Base16.B16.OriginalTrace.Trace M P) (hk:P.size=10)
variable {t:DiskCovering.N30.Lower.B17.Base16.B16.TenCore.Kind} {v:J ↪ Fin M.diagram.m} {C:DiskCovering.N30.Lower.B17.Base16.B16.ElevenBands.Chart M P hk} {flip:Band→Bool}
variable (H:DiskCovering.N30.Lower.B17.Base16.B16.TenTable.Table M P hk t v C flip)

def owner (A:Finset I) (i:I) : Band :=
  if h:∃u∈bands A,owns u i=true then Classical.choose h else (0,1)
def hue (C:DiskCovering.N30.Lower.B17.Base16.B16.ElevenBands.Chart M P hk) (v:J ↪ Fin M.diagram.m) (i:I) : J :=
  if h:∃j:J,color M P hk C (owner (DiskCovering.N30.Lower.B17.Base16.B16.ElevenBands.active M P hk) i)=v j then Classical.choose h else 0

include T H in
private theorem cover (hm:M.diagram.m=30) (hb:M.diagram.B=16) (i:I) : ((bands (DiskCovering.N30.Lower.B17.Base16.B16.ElevenBands.active M P hk)).filter (fun u=>owns u i)).card=1 := by
  have starts:=congrArg Finset.card C.starts
  rw [Finset.card_image_of_injective _ C.distinct,Finset.card_univ,Fintype.card_coe] at starts
  have n:=H.rimFaces
  exact (shell_census M P T hk C hm hb (by omega)).2.1 i

include T H in
private theorem reads (hm:M.diagram.m=30) (hb:M.diagram.B=16) (i:I) {u:Band} (hu:u∈bands (DiskCovering.N30.Lower.B17.Base16.B16.ElevenBands.active M P hk)) (yes:owns u i=true) :
    owner (DiskCovering.N30.Lower.B17.Base16.B16.ElevenBands.active M P hk) i=u := by
  have ex:∃s∈bands (DiskCovering.N30.Lower.B17.Base16.B16.ElevenBands.active M P hk),owns s i=true:=⟨u,hu,yes⟩
  rw [owner,dite_eq_left ex]
  refine Finset.card_le_one.mp (cover M P T hk H hm hb i).le _ ?_ _ (Finset.mem_filter.mpr ⟨hu,yes⟩)
  exact Finset.mem_filter.mpr (Classical.choose_spec ex)

private theorem named {u:Band} {i:I} {j:J} (own:owner (DiskCovering.N30.Lower.B17.Base16.B16.ElevenBands.active M P hk) i=u) (col:color M P hk C u=v j) : hue M P hk C v i=j := by
  have hit:color M P hk C (owner (DiskCovering.N30.Lower.B17.Base16.B16.ElevenBands.active M P hk) i)=v j:=own.symm ▸ col
  have hasColor:∃q:J,color M P hk C (owner (DiskCovering.N30.Lower.B17.Base16.B16.ElevenBands.active M P hk) i)=v q:=⟨j,hit⟩
  rw [hue,dite_eq_left hasColor]
  exact v.injective ((Classical.choose_spec hasColor).symm.trans hit)

include T H in
theorem band_hue (hm:M.diagram.m=30) (hb:M.diagram.B=16) {u:Band} (hu:u∈bands (DiskCovering.N30.Lower.B17.Base16.B16.ElevenBands.active M P hk)) :
    v (hue M P hk C v u.1)=color M P hk C u := by
  obtain ⟨f,_,e⟩:=Finset.mem_image.mp ((all_bands M P hk C).symm ▸ hu)
  have d:=(C.row f).isDeep
  obtain ⟨j,_,deep⟩:=Finset.mem_image.mp (H.geometry.labels.symm ▸ d)
  have col:color M P hk C u=v j:=by rw [←e,color_at];exact deep.symm
  have width:=of_decide_eq_true (Finset.mem_filter.mp hu).2
  have owns0:owns u u.1=true:=by
    change decide (((u.1-u.1).val)<u.2.val)=true
    rw [sub_self]
    exact decide_eq_true (show 0<u.2.val from width.1)
  rw [named M P hk (reads M P T hk H hm hb _ hu owns0) col,col]

private theorem width {u:Band} (hu:u∈bands (DiskCovering.N30.Lower.B17.Base16.B16.ElevenBands.active M P hk)) : 1≤u.2.val ∧ u.2.val≤3 ∧ u.1∈DiskCovering.N30.Lower.B17.Base16.B16.ElevenBands.active M P hk := by
  have q:=of_decide_eq_true (Finset.mem_filter.mp hu).2
  exact ⟨q.1,q.2.1,q.2.2.1⟩

include T H in
private theorem cold (hm:M.diagram.m=30) (hb:M.diagram.B=16) (i:I) (cold:i∉DiskCovering.N30.Lower.B17.Base16.B16.ElevenBands.active M P hk) :
    hue M P hk C v (i-1)=hue M P hk C v i ∧ sites M P hk v i=∅ := by
  classical
  obtain ⟨u,hu⟩:=Finset.card_pos.mp (show 0<((bands (DiskCovering.N30.Lower.B17.Base16.B16.ElevenBands.active M P hk)).filter (fun w=>owns w i)).card by rw [cover M P T hk H hm hb];decide)
  obtain ⟨member,hit⟩:=Finset.mem_filter.mp hu
  have w:=width M P hk member
  have before:=(rim u i w.1 w.2.1).2.2 hit (fun e=>cold (e ▸ w.2.2))
  have lo:=reads M P T hk H hm hb _ member before
  have hi:=reads M P T hk H hm hb _ member hit
  refine ⟨by simp only [hue,lo,hi],Finset.eq_empty_iff_forall_notMem.mpr ?_⟩
  intro j jR
  have dj:v j∈deepSites M.diagram.center:=H.geometry.labels ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _)
  exact cold (Finset.mem_filter.mpr ⟨Finset.mem_univ _,v j,dj,(Finset.mem_filter.mp jR).2.symm⟩)

structure Reading (t:DiskCovering.N30.Lower.B17.Base16.B16.TenCore.Kind) (v:J ↪ Fin M.diagram.m) where
  color : I→J
  hops : I→J
  vertex : I→J→J
  first : ∀i,vertex i 0=color (i-1)
  last : ∀i,vertex i (hops i)=color i
  active : ∀i∈DiskCovering.N30.Lower.B17.Base16.B16.ElevenBands.active M P hk,DiskCovering.N30.Lower.B17.Base16.B16.TenLocal.Path t (sites M P hk v i) (color (i-1)) (color i) (hops i) (vertex i)
  cold : ∀i∉DiskCovering.N30.Lower.B17.Base16.B16.ElevenBands.active M P hk,hops i=0 ∧ sites M P hk v i=∅
  steps : ∀i,(DiskCovering.N30.Lower.B17.Base16.B16.TenContour.steps M P hk t v i).card=(hops i).val
  total : (∑i:I,(hops i).val)=DiskCovering.N30.Lower.B17.Base16.B16.TenContour.length t

include T H in
/-- All ten shell fans concatenate in the original cyclic order. Their
endpoints agree with the colors on their common original rim interval. -/
theorem physical (hm:M.diagram.m=30) (hb:M.diagram.B=16) :
    ∃W:Reading M P hk t v,W.color=hue M P hk C v := by
  let c:=hue M P hk C v
  let props (i:I) (k:J) (p:J→J) :=
    p 0=c (i-1) ∧ p k=c i ∧ (i∈DiskCovering.N30.Lower.B17.Base16.B16.ElevenBands.active M P hk → DiskCovering.N30.Lower.B17.Base16.B16.TenLocal.Path t (sites M P hk v i) (c (i-1)) (c i) k p) ∧
    (i∉DiskCovering.N30.Lower.B17.Base16.B16.ElevenBands.active M P hk → k=0 ∧ sites M P hk v i=∅) ∧ (DiskCovering.N30.Lower.B17.Base16.B16.TenContour.steps M P hk t v i).card=k.val
  have build (i:I) : ∃(k:J)(p:J→J),props i k p := by
    by_cases on:i∈DiskCovering.N30.Lower.B17.Base16.B16.ElevenBands.active M P hk
    · obtain ⟨l,r,a,b,k,p,lh,rh,prev,next,la,rb,ok⟩:=DiskCovering.N30.Lower.B17.Base16.B16.TenLocal.route M P hk H i on
      have ul:=width M P hk lh
      have ur:=width M P hk rh
      have left:c (i-1)=a:=named M P hk (reads M P T hk H hm hb _ lh ((rim l i ul.1 ul.2.1).2.1 prev)) la
      have right:c i=b:=named M P hk (reads M P T hk H hm hb _ rh ((rim r i ur.1 ur.2.1).1 next)) rb
      refine ⟨k,p,ok.1.trans left.symm,ok.2.1.trans right.symm,fun _=>by rwa [left,right],fun e=>(e on).elim,ok.2.2.2.2.2⟩
    · obtain ⟨eq,empty⟩:=cold M P T hk H hm hb i on
      refine ⟨0,fun _=>c i,eq.symm,rfl,fun h=>(on h).elim,fun _=>⟨rfl,empty⟩,?_⟩
      simp [DiskCovering.N30.Lower.B17.Base16.B16.TenContour.steps,empty]
  choose k p rules using build
  have totals: (∑i:I,(k i).val)=DiskCovering.N30.Lower.B17.Base16.B16.TenContour.length t:=by
    rw [←DiskCovering.N30.Lower.B17.Base16.B16.TenContour.budget M P T hk H]
    exact Finset.sum_congr rfl (fun i _=>(rules i).2.2.2.2.symm)
  exact ⟨⟨c,k,p,fun i=>(rules i).1,fun i=>(rules i).2.1,fun i=>(rules i).2.2.1,
    fun i=>(rules i).2.2.2.1,fun i=>(rules i).2.2.2.2,totals⟩,rfl⟩

end
end DiskCovering.N30.Lower.B17.Base16.B16.TenWalk
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.TwelveFourBill
open Root (upperRadius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open DiskCovering.N30.Lower.B17.Base16.B16.TwelveFourModels DiskCovering.N30.Lower.B17.Base16.B16.TwelveGapOrder DiskCovering.N30.Lower.B16.StarFaceGeometry DiskCovering.N30.Lower.B18.TwoEars.Fan DiskCovering.N30.Lower.B18.K9.Shell.Ears.TwoEars.Fan
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.N30.Lower.B16.TwoFiveStars
open scoped BigOperators
noncomputable section

variable {n : ℕ} {r : ℝ} (D : RadialStrictVoronoiCover n r) (m : Mdl)

structure Frame (table : R→Finset V) where
  v : V→Fin D.m
  F : R→D.Face
  tags : ∀i,(F i).val=(table i).image v
  injective : Function.Injective F
  deep : v 12∈deepSites D.center
  unique : ∀j,v j=v 12 ↔ j=12
  otherDeep : v 13∈deepSites D.center
  otherUnique : ∀j,v j=v 13 ↔ j=13
  central : Finset.univ.image (fun j:Fin 14=>F (embed j))=layer D (Q D) 3
  collar : Finset.univ.image (fun j:I=>F (rim j))=layer D (Q D) 2
  owner : ∀j:I,sector D (Finset.univ\Q D) (F (rim j))=angleAt (v (rim j)) (F (rim j))

variable (T : Frame D (fset m))

theorem labels (i : R) :
    (T.F i).val={T.v (corners m i).1,T.v (corners m i).2.1,T.v (corners m i).2.2} := by
  simp only [T.tags,fset,Finset.image_insert,Finset.image_singleton]

theorem neq {α : Type*} [DecidableEq α] {a b c : α} (card : ({a,b,c}:Finset α).card=3) :
    a≠b ∧ a≠c ∧ b≠c := by
  constructor
  · rintro h;subst b
    have l:=(Finset.card_le_two : ({a,c}:Finset α).card≤2)
    simp at card;omega
  constructor
  · rintro h;subst c
    have l:=(Finset.card_le_two : ({a,b}:Finset α).card≤2)
    have e : ({a,b,a}:Finset α)={a,b} := by ext t;simp [or_comm]
    rw [e] at card;omega
  · rintro h;subst c
    have l:=(Finset.card_le_two : ({a,b}:Finset α).card≤2)
    simp at card;omega

private theorem distinct (i : R) :
    let t:=corners m i
    T.v t.1≠T.v t.2.1 ∧ T.v t.1≠T.v t.2.2 ∧ T.v t.2.1≠T.v t.2.2 :=
  neq ((labels D m T i) ▸ (T.F i).card)

def distance (u : Edge) := DiskCovering.N30.Lower.B18.TwoEars.Fan.Zero.sideSq D (T.v u.1) (T.v u.2)
private theorem edge_sq (a b : V) : distance D m T (edge a b)=DiskCovering.N30.Lower.B18.TwoEars.Fan.Zero.sideSq D (T.v a) (T.v b) := by
  by_cases h : a≤b
  · simp [distance,edge,min_eq_left h,max_eq_right h]
  · have b' : b≤a := le_of_not_ge h
    simpa [distance,edge,min_eq_right b',max_eq_left b'] using DiskCovering.N30.Lower.B17.Base16.B16.TwelveFourStar.comm D (T.v b) (T.v a)

private theorem star_set : Finset.univ.image (fun i:Fin 4=>T.F (head i))=DiskCovering.N30.Lower.B16.StarFaceGeometry.star D.center (T.v 12) := by
  ext f
  constructor
  · rintro h
    obtain ⟨i,_,rfl⟩:=Finset.mem_image.mp h
    rw [mem_star,labels,(verified m).1 i];simp
  · intro hf
    have mem:=(mem_star _ _).mp hf
    have on:=at_deep D T.deep mem
    rw [←T.central] at on
    obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp on
    by_cases small : j.val<4
    · exact Finset.mem_image_of_mem (fun i:Fin 4=>T.F (head i)) (Finset.mem_univ (⟨j.val,small⟩:Fin 4))
    · let k : Fin 22:=⟨j.val-4,by omega⟩
      have e : embed j=tail k:=Fin.ext (by change j.val=4+(j.val-4);omega)
      rw [e,T.tags] at mem
      obtain ⟨v,hv,eq⟩:=Finset.mem_image.mp mem
      exact ((verified m).2.1 k (((T.unique v).mp eq) ▸ hv)).elim

private theorem four :
    (∑j:Fin 4,area (T.F (head j)) upperRadius)≤(1/4:ℝ)*∑j:Fin 4,distance D m T (side m j) := by
  have inj : Function.Injective (fun j:Fin 4=>T.F (head j)) := T.injective.comp (fun i j e=>Fin.ext (by simpa only [head,Fin.val_castAdd] using congrArg Fin.val e))
  have interior:=mem_interiorSites.mp (Finset.mem_sdiff.mp T.deep).1
  have degree : (DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.neighbors D.center (T.v 12)).card=4 := by
    rw [←star_card D.normalizedCover interior,←star_set D m T,Finset.card_image_of_injective _ inj]
    simp
  have e:=DiskCovering.N30.Lower.B17.Base16.B16.TwelveFourStar.physical D interior degree
  rw [←star_set D m T,Finset.sum_image inj.injOn,Finset.sum_image inj.injOn] at e
  have support (j : Fin 4) : DiskCovering.N30.Lower.B17.Base16.B16.TwelveFourStar.rod D (T.v 12) (T.F (head j))=distance D m T (side m j) := by
    have n:=distinct D m T (head j)
    have ids:=labels D m T (head j)
    dsimp only at n
    rw [(verified m).1 j] at ids n
    rw [side,edge_sq]
    exact DiskCovering.N30.Lower.B17.Base16.B16.TwelveFourStar.named D ids n.1 n.2.1 n.2.2
  simpa only [support] using e

private theorem individual (hU : D.rho<upperRadius) (i : Fin 22) :
    area (T.F (tail i)) upperRadius + ((charge m i).a:ℝ)*angleAt (T.v (corners m (tail i)).1) (T.F (tail i))+
      product m i (distance D m T)≤((charge m i).cap:ℝ) := by
  let t:=corners m (tail i)
  let f:=T.F (tail i)
  have ids:=labels D m T (tail i)
  have n:=distinct D m T (tail i)
  have prices:=(verified m).2.2.2.2.1 i
  have sign : (charge m i).a≤0 := by rw [prices.1];split <;> norm_num
  have paid:=DiskCovering.N30.Lower.B16.K12.TwelveAreaPrice.physical D hU (charge m i) sign (by rw [prices.2.1]) prices.2.2
    (DiskCovering.N30.Lower.B17.Base16.B16.TwelveFourModels.scalar m i) f (x:=T.v t.1) (y:=T.v t.2.1) (z:=T.v t.2.2)
    (by rw [show f.val=_ from ids];simp [t]) (by rw [show f.val=_ from ids];simp [t])
    (by rw [show f.val=_ from ids];simp [t]) n.1 n.2.1 n.2.2
  rw [prices.2.1] at paid
  simp only [product,edge_sq]
  dsimp only [t,f] at paid
  norm_num only [Rat.cast_zero,zero_mul,add_zero] at paid
  linarith only [paid]

private theorem splitRows (cost : R→ℝ) :
    (∑i:Fin 4,cost (head i))+(∑i:Fin 22,cost (tail i))=
    (∑i:Fin 14,cost (embed i))+(∑i:I,cost (rim i)) := by
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero,
    head,tail,embed,rim,Fin.castAdd,Fin.castLE,Fin.val_zero,Fin.val_succ,zero_add,Nat.reduceAdd]
  ring

private theorem owner_sum : (∑i:Fin 22,((charge m i).a:ℝ)*angleAt (T.v (corners m (tail i)).1) (T.F (tail i)))=
    -0.664*∑f∈layer D (Q D) 2,sector D (Finset.univ\Q D) f := by
  have point (i : Fin 22) : ((charge m i).a:ℝ)*angleAt (T.v (corners m (tail i)).1) (T.F (tail i))=
      if h : 14≤(tail i).val then -0.664*sector D (Finset.univ\Q D) (T.F (tail i)) else 0 := by
    rw [((verified m).2.2.2.2.1 i).1]
    by_cases h : 14≤(tail i).val
    · let j:I:=⟨(tail i).val-14,by have := (tail i).isLt;omega⟩
      have e : tail i=rim j:=Fin.ext (by change (tail i).val=14+((tail i).val-14);omega)
      rw [ite_eq_left h,dite_eq_left h,e,((verified m).2.2.2.1 j).1,T.owner]
      norm_num
    · simp [h]
  have ri : Function.Injective (fun j:I=>T.F (rim j)) := T.injective.comp (fun i j e=>Fin.ext (by have v:=congrArg Fin.val e;change 14+i.val=14+j.val at v;omega))
  rw [Finset.sum_congr rfl (fun i _=>point i),←T.collar,Finset.sum_image ri.injOn]
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
  norm_num [tail,rim,Fin.val_zero,Fin.val_succ]; ring

include T in
theorem ceiling (hU : D.rho<upperRadius) : (∑f∈layer D (Q D) 3,area f upperRadius)+
    ∑f∈layer D (Q D) 2,(area f upperRadius-0.664*sector D (Finset.univ\Q D) f)<24.31 := by
  have sum:=Finset.sum_le_sum (s:=Finset.univ) (fun i _=>individual D m T hU i)
  simp only [Finset.sum_add_distrib,cancel,owner_sum D m T] at sum
  have capQ:=(verified m).2.2.2.2.2
  have capR : (∑i:Fin 22,((charge m i).cap:ℝ))<24.31 := by have h:=(Rat.cast_lt (K:=ℝ)).mpr capQ;push_cast at h;exact h
  have totals:=splitRows (fun i=>area (T.F i) upperRadius)
  have ci : Function.Injective (fun j:Fin 14=>T.F (embed j)) := T.injective.comp (fun _ _ e=>Fin.ext (by simpa only [embed,Fin.val_castAdd] using congrArg Fin.val e))
  have oi : Function.Injective (fun j:I=>T.F (rim j)) := T.injective.comp (fun i j e=>Fin.ext (by
    have v:=congrArg Fin.val e;change 14+i.val=14+j.val at v;omega))
  rw [←T.central,←T.collar,Finset.sum_image ci.injOn,Finset.sum_sub_distrib,Finset.sum_image oi.injOn,
    ←Finset.mul_sum,Finset.sum_image oi.injOn]
  rw [←T.collar,Finset.sum_image oi.injOn] at sum
  linarith only [sum,capR,four D m T,totals]

end
end DiskCovering.N30.Lower.B17.Base16.B16.TwelveFourBill
end
