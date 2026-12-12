module

public import DiskCovering.N30.Lower.B17.Base16.Geometry012
meta import DiskCovering.N30.Lower.B17.Base16.Geometry012
public import DiskCovering.N30.Lower.B17.Base16.Geometry013
meta import DiskCovering.N30.Lower.B17.Base16.Geometry013
public import DiskCovering.N30.Lower.B17.Base16.Geometry175
meta import DiskCovering.N30.Lower.B17.Base16.Geometry175
public import DiskCovering.N30.Lower.B17.Base16.OriginalText
meta import DiskCovering.N30.Lower.B17.Base16.OriginalText

@[expose] public section
section
namespace DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Windows
open DiskCovering.N30.Lower.B16.LongCells (MinimumCell)
open DiskCovering.Geometry.Basic (length)
open DiskCovering.Geometry.Circle (mirror)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.ShortSeparator Classification.MinimumStress Classification.MinimumWeights Classification.FaceStressModel
open B15.PositiveCells Leaf.Price DiskCovering.N30.Lower.B16.Leaf.Price DiskCovering.N30.Lower.B16.Individual.Hermitian Energy.Graph.IntegerGram DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double Double.Source
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ) {w : Leg (Classification.MinimumStress.original M).val→ℝ}
variable {C : MinimumCell M w} {h : C.band=.six} {P f g} {F : Double.PairedTen.Six M C h P f g} {rev : Bool}
local notation "r₀" => optimalRadius M.count

theorem rotate_mark {e : (((Classification.MinimumStress.original M).val).Face)} {a b c : Fin (((Classification.MinimumStress.original M).val).m)} (p : Mark (Classification.MinimumStress.original M).val rev e a b c) : Mark (Classification.MinimumStress.original M).val rev e b c a:=by
  have ab : a≠b:=by
    have edge:=p.side
    cases rev
    · obtain ⟨_,_,_,_,ne,_⟩:=directed_edge_owners (((Classification.MinimumStress.original M).val).normalizedCover) e edge;exact ne
    · obtain ⟨_,_,_,_,ne,_⟩:=directed_edge_owners (((Classification.MinimumStress.original M).val).normalizedCover) e edge;exact ne.symm
  exact ⟨(mark_directions M p).1,by rw [named M p];simp,ab,p.ca.symm⟩

variable (R : Ring ((Classification.MinimumStress.original M).val) ((((Classification.MinimumStress.original M).val).boundary.next) C.first) P.middle) (K : SixPacket M F false rev) (hb : (((Classification.MinimumStress.original M).val).B)=16)
local notation "Z" => DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.points M R K hb
local notation "verts" => DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.vertex M R (rev:=rev) hb
local notation "word₀" => DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.digits R rev
variable (s : Window)
local notation "placed₀" => Z ∘ address R.K s

include K in
theorem back_mark (a b y : ℕ) (ok : (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.triangles word₀).any (fun t=>decide (third a b t=some y))=true) :
    ∃e : (((Classification.MinimumStress.original M).val).Face),Mark (Classification.MinimumStress.original M).val rev e (verts a) (verts b) (verts y):=by
  obtain ⟨t,seen,eq⟩:=List.any_eq_true.mp ok
  obtain ⟨e,p⟩:=DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.signed_face M R K hb seen
  rcases rotation (of_decide_eq_true eq) with rfl|rfl|rfl
  · exact ⟨e,p⟩
  · exact ⟨e,rotate_mark M p⟩
  · exact ⟨e,rotate_mark M (rotate_mark M p)⟩

theorem real_mirror (z : Site→Point) (first : ∀u : Site,u.val<40 → z u=Z u)
    (b : Bool) (y j : ℕ) (pointY : z (node y)=placed M rev (verts j))
    (which : (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.triangles word₀).any (fun t=>decide (third (if b then 36 else 16) (if b then 19 else 35) t=some j))=true) :
    valuation z (formRod (mirror b y))≤8*r₀^2:=by
  obtain ⟨e,mark⟩:=back_mark M R K hb (if b then 36 else 16) (if b then 19 else 35) j which
  have p16 : verts 16=sixSite (Classification.MinimumStress.original M).val P rev 0:=DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.first_owner M R (rev:=rev) hb 0
  have p19 : verts 19=sixSite (Classification.MinimumStress.original M).val P rev 3:=DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.first_owner M R (rev:=rev) hb 3
  obtain ⟨_,p35,p36⟩:=DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.names_at_roots M R K hb
  have tag (v : ℕ) (low : v<40) (known : DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.memberSite R.K v=true) : z (node v)=placed M rev (verts v):=by
    rw [first (node v) (by change v%96<40;rw [Nat.mod_eq_of_lt (by omega)];exact low)]
    exact (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.source_site M R K hb known).2
  have small (i : Fin 2) : DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.memberSite R.K (if i=0 then 35 else 36)=true:=by
    apply Bool.or_eq_true_iff.mpr;right
    apply List.any_eq_true.mpr
    have size:=R.size
    fin_cases i
    · exact ⟨3,List.mem_range.mpr (by omega),by decide⟩
    · exact ⟨5,List.mem_range.mpr (by omega),by decide⟩
  have comm (a b c : Point) : SixRing.Bank.other b a c=SixRing.Bank.other a b c:=by
    dsimp [SixRing.Bank.other];apply Prod.ext <;> ring
  have exact_rod : valuation z (formRod (mirror b y))=8*sqDist (z (node y))
      (SixRing.Bank.other (z (node (if b then 36 else 16))) (z (node (if b then 19 else 35)))
        (z (node (if b then 34 else 33)))):=by
    rw [mirror,formRod];dsimp only [valuation];rw [incidence_value]
    simp only [DiskCovering.N30.Lower.B16.Individual.Hermitian.Incidence.cost,linear,SixRing.Bank.other,sqDist,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Int.cast_one,Int.cast_neg];ring
  rw [exact_rod,pointY]
  cases b
  · have side:= (mark_directions M K.left.mark).2
    change Mark (Classification.MinimumStress.original M).val rev e (verts 16) (verts 35) _ at mark
    rw [p16,p35] at mark
    have price:=mirror_edges M K.left side mark
    change 8*sqDist _ (SixRing.Bank.other (z (node 16)) (z (node 35)) (z (node 33)))≤_
    rw [tag 16 (by decide) (Bool.or_eq_true_iff.mpr (Or.inl (by decide))),
      tag 35 (by decide) (small 0),p16,p35,show z (node 33)=witness M rev K.left.face from (first _ (by decide)).trans rfl,comm]
    exact mul_le_mul_of_nonneg_left price (by norm_num)
  · have side:= (mark_directions M K.right.mark).1
    change Mark (Classification.MinimumStress.original M).val rev e (verts 36) (verts 19) _ at mark
    rw [p36,p19] at mark
    have price:=mirror_edges M K.right side mark
    change 8*sqDist _ (SixRing.Bank.other (z (node 36)) (z (node 19)) (z (node 34)))≤_
    rw [tag 36 (by decide) (small 1),tag 19 (by decide) (Bool.or_eq_true_iff.mpr (Or.inl (by decide))),
      p36,p19,show z (node 34)=witness M rev K.right.face from (first _ (by decide)).trans rfl,comm]
    exact mul_le_mul_of_nonneg_left price (by norm_num)

theorem root_rod (b : Bool) (y : ℕ) (found : across s b=some y) (seen : back s b word₀=true) :
    valuation placed₀ (formRod (mirror b y))≤8*r₀^2:=by
  rw [back,found] at seen
  obtain ⟨ok,which⟩:=Bool.and_eq_true_iff.mp seen
  rw [show (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.digits R rev).length=R.K from by dsimp only [DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.digits];rw [List.length_ofFn]] at ok which
  let j:=nam R.K s y
  have pointY : placed₀ (node y)=placed M rev (verts j):=(node_named R.K s Z y).trans
    (DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole.source_site M R K hb (v:=j) ok).2
  exact real_mirror M R K hb placed₀ (fun u hu=>keep R.K s Z hu) b y j pointY which

end
end DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Windows
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Four
open DiskCovering.Geometry.Circle (mirror)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.B17Profile.Outer.SeventeenProfile Classification.EighteenFan.OuterPairs
open Classification.ShortSeparator Classification.MinimumStress Classification.FaceStressModel Classification.BoundaryFacePrices
open B15.PositiveCells DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.Rod.TwoLayerBoundaryCount B15.PositiveCells.ShellFan
open DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns DiskCovering.N30.Lower.B17.Base16.B16.OneEarTriple DiskCovering.N30.Lower.B17.Base16.B16.LongCells DiskCovering.N30.Lower.B16.LongCells LongCells.Double LongCells.Double.Source Leaf.Price DiskCovering.N30.Lower.B16.Leaf.Price DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Whole
open Energy.Graph.IntegerGram
noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ)
variable (P : Data M.diagram.center (originalBlock M.root)) (T : DiskCovering.N30.Lower.B17.Base16.B16.OriginalTrace.Trace M P)
variable (Z : DiskCovering.N30.Lower.B17.Base16.B16.OneEarSource.Source M P T.full)
local notation "f" => atom M P T.full Z.root Z.seam
local notation "d" => width M P T.full Z.root-1
local instance : NeZero P.size:=⟨by have:=P.size_ge_three;omega⟩

private theorem payNeighbor (rev : Bool) (rods : DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Walk.UnitRootRods M (originalFace M f)) (g : M.diagram.Face)
    {a b v : Fin M.diagram.m} (diff : f≠g) (fa : a∈((atom M P T.full Z.root Z.seam).val)) (fb : b∈((atom M P T.full Z.root Z.seam).val)) (verts : g.val={v,a,b}) :
    DiskCovering.N30.Lower.B17.Base16.B16.OneEar.TightTriple.Mirror M (placed M rev (originalSite M v)) (placed M rev (originalSite M a))
      (placed M rev (originalSite M b)) (witness M rev (originalFace M f)) := by
  have card:=g.card
  rw [verts] at card
  have two (i j : Fin M.diagram.m) : ({i,j}:Finset (Fin M.diagram.m)).card≤2:=by
    calc _≤({j}:Finset (Fin M.diagram.m)).card+1:=Finset.card_insert_le _ _
         _=2:=by simp
  have va : v≠a:=by
    intro e;subst e
    have eq : ({v,v,b}:Finset (Fin M.diagram.m))={v,b}:=by ext;simp
    rw [eq] at card;have:=two v b;omega
  have ab : a≠b:=by
    intro e;subst e
    have eq : ({v,a,a}:Finset (Fin M.diagram.m))={v,a}:=by ext;simp
    rw [eq] at card;have:=two v a;omega
  have vb : v≠b:=by
    intro e;subst e
    have eq : ({v,a,v}:Finset (Fin M.diagram.m))={v,a}:=by ext;simp;tauto
    rw [eq] at card;have:=two v a;omega
  apply opposite M rods diff ab va vb fa fb <;> rw [verts] <;> simp

theorem longRods (hb : M.diagram.B=16) (hg : (((original M).val).B)=16) (few : ears M.diagram≤1) {branch : Bool} (gauge : DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Walk.Reading M P T Z branch)
    (rods : DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Walk.UnitRootRods M (originalFace M f)) :
    ∀ v∈conjugates d,valuation (originalChart M P T Z hg gauge.reflected) (formRod v)≤8*(optimalRadius M.count)^2 := by
  let rev:=gauge.reflected
  let z:=originalChart M P T Z hg rev
  let owner:=fun k=>O M.diagram (ownerAt M P T Z hb rev k)
  let home:=P.vertex Z.root
  let u:=originalSite M
  have rootType : ((atom M P T.full Z.root Z.seam).val)={owner 0,owner 2,home}:=rootLabels M P T Z hb few rev
  have cell : z (node 32)=witness M rev (originalFace M f):=rfl
  have c0 : z (own 0)=placed M rev (u (owner 0)):=ownName M P T Z hb hg rev 0
  have c2 : z (own 2)=placed M rev (u (owner 2)):=ownName M P T Z hb hg rev 2
  have c3 : z (own 3)=placed M rev (u (owner 3)):=ownName M P T Z hb hg rev 3
  have root0 : DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Walk.receiver M P T.full Z rev 0=Z.root:=by cases rev <;> simp [DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Walk.receiver]
  have rootK : DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Walk.receiver M P T.full Z rev P.size=Z.root:=by cases rev <;> simp [DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Walk.receiver]
  have c : z (node 33)=placed M rev (u home):=by
    have t:=shellAt M P T Z hg rev (0:Fin P.size)
    simpa only [Fin.val_zero,shell,ite_true,vertex,root0] using t
  let L : Fin P.size:=⟨P.size-1,by have:=P.size_ge_three;omega⟩
  let R : Fin P.size:=⟨1,by have:=P.size_ge_three;omega⟩
  have sz:=T.sizes
  have last : L.val+1=P.size:=by change (P.size-1)+1=P.size;omega
  have head : R.val=1:=rfl
  have somewhere : L.val≠0 ∧ L.val≠1:=by change P.size-1≠0 ∧ P.size-1≠1;omega
  have lf : z (node 35)=placed M rev (u (name M P T Z rev L.val)):=by
    simpa only [shell,ite_eq_right somewhere.1,ite_eq_right somewhere.2,ite_eq_left last,vertex,name] using shellAt M P T Z hg rev L
  have rt : z (node 36)=placed M rev (u (name M P T Z rev 1)):=by
    simpa only [head,shell,one_ne_zero,ite_false,ite_true,vertex,name] using shellAt M P T Z hg rev R
  have different (i : Fin P.size) : f≠P.outsideFace i:=by
    intro eq
    have one:=(Finset.mem_filter.mp (atom_incidence M P T.full Z.root Z.seam).2.1).2
    have two : ((P.outsideFace i).val∩Q M.diagram).card=2:=by
      change ((P.outsideFace i).val∩interiorSites M.diagram.center).card=2
      rw [←T.full,Classification.B17Profile.SeventeenProfile.two_iff_rim M P T.full];exact ⟨i,rfl⟩
    rw [eq] at one;omega
  have lift (a other : Fin M.diagram.m) (t j : ℕ) (p : z (node t)=placed M rev (u a))
      (q : z (node j)=placed M rev (u other))
      (H : DiskCovering.N30.Lower.B17.Base16.B16.OneEar.TightTriple.Mirror M (placed M rev (u other)) (placed M rev (u a)) (placed M rev (u home))
        (witness M rev (originalFace M f))) :
      valuation z (formRod (LongCells.Double.Layout.mirror ⟨32,(t,33,16),j⟩))≤8*(optimalRadius M.count)^2:=by
    rw [LongCells.Double.LocalLedger.image_mirror]
    change 8*sqDist (z (node j)) ((z (node t)).1+(z (node 33)).1-(z (node 32)).1,
      (z (node t)).2+(z (node 33)).2-(z (node 32)).2)≤_
    rw [p,q,c,cell];exact mul_le_mul_of_nonneg_left H (by norm_num)
  intro v mem
  simp only [conjugates,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · have addr : (0:Fin 16)=DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Walk.signedOwner M P T.full Z hb rev (DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Walk.receiver M P T.full Z rev (L.val+1)):=by
      rw [last,rootK,DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Walk.rootOwner M P T.full Z hb few rev gauge.leftEmpty]
    have names:=rimLabels M P T Z hb rev L 0 addr
    change _={name M P T Z rev L.val,owner 0,name M P T Z rev (L.val+1)} at names
    have homeAt : name M P T Z rev (L.val+1)=home:=by rw [name,last,rootK]
    rw [homeAt] at names
    exact lift (owner 0) _ 16 35 c0 lf (payNeighbor M P T Z rev rods _ (different _)
      (rootType ▸ Finset.mem_insert_self _ _) (by rw [rootType];simp) names)
  · by_cases extra : d=1
    · obtain ⟨j,off,labels⟩:=extraLabels M P T Z hb few gauge extra
      have diff : f≠atom M P T.full Z.root j:=by
        intro eq
        have id:= (runs M P T.full few).actual.1 (show entry M P T.full ⟨Z.root,Z.seam⟩=entry M P T.full ⟨Z.root,j⟩ from Subtype.ext eq)
        exact off (Fin.ext (congrArg (fun p : Port M P T.full=>p.2.val) id.symm))
      rw [ite_eq_left extra]
      apply lift (owner 2) _ 18 19 c2 c3
      apply payNeighbor M P T Z rev rods _ diff (by rw [rootType];simp) (by rw [rootType];simp)
      rw [labels];ext;simp [home,owner,rev];tauto
    · have flank:=Z.flanks
      have ht:=Z.seam.isLt
      have zero : d=0:=by rcases flank with ⟨_,_⟩|⟨_,_⟩|⟨_,_⟩ <;> omega
      have addr:=DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Walk.sourceOwner M P T.full Z hb few rev gauge.leftEmpty 0 (Nat.zero_le _)
      simp only [List.take_zero,List.sum_nil,add_zero,zero] at addr
      have labels:=rimLabels M P T Z hb rev (0:Fin P.size) 2 addr.symm
      have homeAt : name M P T Z rev 0=home:=by rw [name,root0]
      simp only [Fin.val_zero,Nat.zero_add,homeAt] at labels
      rw [ite_eq_right extra]
      apply lift (owner 2) _ 18 36 c2 rt
      apply payNeighbor M P T Z rev rods _ (different _) (by rw [rootType];simp) (by rw [rootType];simp)
      rw [labels];ext;simp [home,owner];tauto

end
end DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Four
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Strip
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.MinimumStress Classification.FaceStressModel Classification.MinimumWeights B15.PositiveCells
open DiskCovering.N30.Lower.B17.Base16.B16.OneEarTriple DiskCovering.N30.Lower.B17.Base16.B16.LongCells DiskCovering.N30.Lower.B16.LongCells LongCells.Double LongCells.Double.Source Leaf.Price DiskCovering.N30.Lower.B16.Leaf.Price DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Whole
open DiskCovering.N30.Lower.B16.Individual.Hermitian DiskCovering.N30.Lower.B18.Terminal Energy.Graph.IntegerGram
open scoped BigOperators
noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ)

theorem interiorRange (k : ℕ) (size : k≤12) (right : ℕ) (i : Site) (bound : 32 ≤ i.val) :
    32≤(rename k right i).val := by
  by_cases small : i.val<39
  · simpa only [rename,ite_eq_left small] using bound
  let q:=(i.val-39)/2
  let back:=right≤q
  let t:=if back then q-right else q
  let sh:=if back then k-(2+t) else 2+t
  let edge:=if back then sh else sh-1
  have high:=i.isLt
  have iJ : sh≤30:=by dsimp [sh,t,back,q];split <;> omega
  have ej : edge≤30:=by dsimp [edge];split <;> omega
  have shB : 32≤shell k sh ∧ shell k sh<96:=by
    by_cases zero : sh=0
    · simp [shell,zero]
    by_cases one : sh=1
    · simp [shell,one]
    by_cases last : sh+1=k <;> simp [shell,zero,one,last];omega
  have er : 32≤39+(k-3)+(edge-1) ∧ 39+(k-3)+(edge-1)<96:=by omega
  change 32≤(if i.val<39 then i else if (i.val-39)%2=0 then node (shell k sh) else node (39+(k-3)+(edge-1))).val
  rw [ite_eq_right small]
  split
  · change 32≤(shell k sh)%96
    simpa only [Nat.mod_eq_of_lt shB.2] using shB.1
  · change 32≤(39+(k-3)+(edge-1))%96
    simpa only [Nat.mod_eq_of_lt er.2] using er.1

theorem chartRename (hg : (((original M).val).B)=16) (a : Fin 16) (rev : Bool) (y : Site→Point) (k right : ℕ) (size : k≤12) :
    circleChart M hg a rev y ∘ rename k right=circleChart M hg a rev (y ∘ rename k right) := by
  funext v
  by_cases b : v.val<32
  · have fixed : rename k right v=v:=by simp [rename,show v.val<39 by omega]
    by_cases anchor : v.val<16
    · simp only [Function.comp_apply,fixed,circleChart,dite_eq_left anchor]
    · simp only [Function.comp_apply,fixed,circleChart,dite_eq_right anchor,dite_eq_left b]
  · have hi:=interiorRange k size right v (by omega)
    simp only [Function.comp_apply,circleChart,dite_eq_right (show ¬(rename k right v).val<16 by omega),
      dite_eq_right (show ¬(rename k right v).val<32 by omega),dite_eq_right (show ¬v.val<16 by omega),dite_eq_right b]

private theorem triangleAmount (z : Site→Point) (f : Tri) : valuation z (triangle f)=4*LongCells.Double.LocalLedger.turn z f :=
  triangle_value z _ _ _

private theorem discarded {z : Site→Point} {x : Terms} (paid : Payment M z x) (left : List Tri)
    (mem : ∀ f∈left,f∈x.faces) :
    let area:=(left.map (fun f=>valuation z (triangle f))).sum
    0≤area ∧ area≤(left.length:ℝ)*8*(triCap:ℝ)*(optimalRadius M.count)^2 := by
  induction left with
  | nil=>simp
  | cons f fs ih =>
    have m:=mem f (List.mem_cons_self)
    have lower:=paid.turns f m
    obtain ⟨g,same⟩:=paid.original f m
    have cap : B15.PositiveCells.OriginalRows.originalArea M g≤(triCap:ℝ)*(optimalRadius M.count)^2:= (B15.PositiveCells.OriginalRows.face_upper_precise M g).trans
      (mul_le_mul_of_nonneg_right (by norm_num [triCap,B15.Annulus.tri]) (sq_nonneg _))
    obtain ⟨l,u⟩:=ih (fun e he=>mem e (List.mem_cons_of_mem _ he))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
    rw [triangleAmount]
    constructor
    · linarith only [lower,l]
    · nlinarith only [u,cap,same]

theorem subBudget (u : Site→Site) {z : Site→Point} {x y : Terms} (k : ℕ) (complete : Payment M z x)
    (ground : ∀ j : ℕ,u (own j)=own j)
    (rem : 0≤valuation z (cycle own++neg (x.faces.flatMap triangle)) ∧
      valuation z (cycle own++neg (x.faces.flatMap triangle))≤8*(26-(k:ℝ))*(triCap:ℝ)*(optimalRadius M.count)^2)
    (length : x.faces.length=16+k)
    (part : x.faces.Perm ((y.faces.map (rtri u))++x.faces.diff (y.faces.map (rtri u)))) :
    let v:=valuation (z ∘ u) (cycle own++neg (y.faces.flatMap triangle))
    0≤v ∧ v≤8*(42-(y.faces.length:ℝ))*(triCap:ℝ)*(optimalRadius M.count)^2 := by
  let unused:=x.faces.diff (y.faces.map (rtri u))
  let val:=fun f=>valuation z (triangle f)
  let selected:=fun f=>valuation (z ∘ u) (triangle f)
  have same (f : Tri) : val (rtri u f)=selected f:=by
    simp only [val,selected,triangleAmount,rtriTurn]
  have total : (x.faces.map val).sum=(y.faces.map selected).sum+(unused.map val).sum:=by
    simpa only [List.map_append,List.sum_append,List.map_map,Function.comp_def,same,unused] using (part.map val).sum_eq
  have count:=part.length_eq
  change x.faces.length=((y.faces.map (rtri u))++unused).length at count
  simp only [List.length_append,List.length_map,length] at count
  have remCount : (k:ℝ)+16=(y.faces.length:ℝ)+(unused.length:ℝ):=by exact_mod_cast (by omega : k+16=y.faces.length+unused.length)
  obtain ⟨nn,cap⟩:=discarded M complete unused (fun f h=>part.mem_iff.mpr (List.mem_append_right _ h))
  have boundary : valuation (z∘u) (cycle own)=valuation z (cycle own):=by
    rw [cycle,sum_value,sum_value]
    simp only [side_value,Function.comp_apply,ground]
  simp only [value_append,neg,value_scale,sum_value,Int.cast_neg,Int.cast_one,neg_one_mul,boundary] at rem ⊢
  change 0≤valuation z (cycle own)+ -(x.faces.map val).sum ∧ _ at rem
  change 0≤valuation z (cycle own)+ -(y.faces.map selected).sum ∧ _
  rw [total] at rem
  constructor
  · linarith only [rem.1,nn]
  · have countCost:=congrArg (fun t : ℝ=>t*8*(triCap:ℝ)*(optimalRadius M.count)^2) remCount
    nlinarith only [rem.2,cap,countCost]

end
end DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Strip
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Whole
open DiskCovering.N30.Lower.B16.OneEar (Shape)
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.MinimumStress B15.PositiveCells Leaf.Price DiskCovering.N30.Lower.B16.Leaf.Price LongCells.Double
open DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary Classification.MinimumWeights Classification.FaceStressModel
open Classification.ShortSeparator Classification.B17Profile.Outer.SeventeenProfile B15.PositiveCells.ShellFan DiskCovering.N30.Lower.B17.Base16.B16.LongCells DiskCovering.N30.Lower.B16.LongCells
open scoped Fin.NatCast Fin.CommRing

def prices := DiskCovering.Exact.Certificate.IndexedBlocks.ofCheckedLists Row.check [⟨Block000.rows,Block000.checked⟩]

def links (s : Shape) : Bool :=
  if s.family=3 then
    if h : s.ordinal<prices.val.size then
      let row:=prices.val.get ⟨s.ordinal,h⟩
      decide (row.flank=s.flank ∧ row.digits=s.prefix ∧ row.digits.length+1=s.minShell)
    else false
  else true

set_option maxRecDepth 100000 in
private theorem linked : (List.ofFn (fun i : Fin DiskCovering.N30.Lower.B17.Base16.B16.OneEar.table.val.size=>links (DiskCovering.N30.Lower.B17.Base16.B16.OneEar.table.val.get i))).all id=true := by native_decide

theorem row_for {k d : ℕ} {w : List ℕ} (chosen : Installation true k d w) (whole : chosen.shape.family=3) :
    ∃ i : Fin prices.val.size,let r:=prices.val.get i
      r.flank=chosen.shape.flank ∧ r.digits=chosen.shape.prefix ∧ r.digits.length+1=chosen.shape.minShell := by
  have yes:=List.all_eq_true.mp linked _ (List.mem_ofFn.mpr ⟨chosen.index,rfl⟩)
  change links (DiskCovering.N30.Lower.B17.Base16.B16.OneEar.table.val.get chosen.index)=true at yes
  rw [chosen.registered] at yes
  simp only [links,ite_eq_left whole] at yes
  split at yes
  · exact ⟨⟨_,by assumption⟩,of_decide_eq_true yes⟩
  · contradiction

noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ)
variable (P : Data M.diagram.center (originalBlock M.root)) (T : DiskCovering.N30.Lower.B17.Base16.B16.OriginalTrace.Trace M P)
variable (Z : DiskCovering.N30.Lower.B17.Base16.B16.OneEarSource.Source M P T.full)

def obstruction (gauge : DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Walk.Reading M P T Z true) : Prop :=
  let v:=DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Walk.readWord gauge.reflected (DiskCovering.N30.Lower.B17.Base16.B16.OneEarWords.tailWord M P T.full Z)
  gauge.choice.shape.family=3 →
    ∀ (hb : (original M).val.B=16) (a : Fin 16) (y : Site→Point),
      ¬(∀ q∈charges gauge.choice.shape.flank v,Fits (circleChart M hb a gauge.reflected y) (optimalRadius M.count) q)

private theorem wholeWord (gauge : DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Walk.Reading M P T Z true) (whole : gauge.choice.shape.family=3)
    (i : Fin prices.val.size) (word : (prices.val.get i).digits=gauge.choice.shape.prefix)
    (size : (prices.val.get i).digits.length+1=gauge.choice.shape.minShell) :
    DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Walk.readWord gauge.reflected (DiskCovering.N30.Lower.B17.Base16.B16.OneEarWords.tailWord M P T.full Z)=(prices.val.get i).digits ∧
      (prices.val.get i).digits.length+1=P.size := by
  let row:=prices.val.get i
  let v:=DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Walk.readWord gauge.reflected (DiskCovering.N30.Lower.B17.Base16.B16.OneEarWords.tailWord M P T.full Z)
  have length : v.length=P.size-1 := by
    have len:=(DiskCovering.N30.Lower.B17.Base16.B16.OneEarWords.totals M P T.full Z).1
    cases h : gauge.reflected <;> simpa only [v,DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Walk.readWord,h,Bool.false_eq_true,ite_false,ite_true,List.length_reverse] using len
  have n:=gauge.complete (by simp [whole])
  have same : gauge.choice.shape.prefix.length=v.length := by
    have exactSize : gauge.choice.shape.prefix.length+1=gauge.choice.shape.minShell :=
      (congrArg (fun u : List ℕ=>u.length+1) word).symm.trans size
    omega
  have hit : v=row.digits := by
    have eq:=gauge.prefix
    change v.take gauge.choice.shape.prefix.length=gauge.choice.shape.prefix at eq
    rw [same,List.take_length] at eq
    exact eq.trans word.symm
  exact ⟨hit,size.trans n.symm⟩

private theorem receipt (gauge : DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Walk.Reading M P T Z true) : obstruction M P T Z gauge := by
  intro whole hb a y paid
  obtain ⟨i,flank,word,size⟩:=row_for gauge.choice whole
  let row:=prices.val.get i
  obtain ⟨hit,_⟩:=wholeWord M P T Z gauge whole i word size
  have proof:=(Bool.and_eq_true_iff.mp (prices.property i)).1
  change DiskCovering.N30.Lower.B17.Base16.B16.OneEar.TriplePrice.rowCheck (charges row.flank row.digits) row.weights=true at proof
  apply DiskCovering.N30.Lower.B17.Base16.B16.OneEar.TriplePrice.rows_impossible _ _ proof (circleChart M hb a gauge.reflected y) (optimalRadius M.count)
    (by linarith only [M.above_fifth]) (radius_bound M).le _ (chart_floor M hb a gauge.reflected y)
  simpa only [row,flank,←hit] using paid

/-- A fully tight one-ear competitor cannot realize any of the 125
complete canonical walks, in either original reading direction. -/
theorem full_impossible {w : Leg (original M).val→ℝ} (hm : M.diagram.m=30) (hb : M.diagram.B=16)
    (few : ears M.diagram≤1) (S : DiskCovering.N30.Lower.B16.LongCells.ReactionSum.Gaps M w) (A : Anchors M w) (fixed : originalRuns M w=∅)
    (gauge : DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Walk.Reading M P T Z true) : gauge.choice.shape.family≠3 := by
  intro whole
  obtain ⟨i,flank,word,size⟩:=row_for gauge.choice whole
  let row:=prices.val.get i
  obtain ⟨hit,dim⟩:=wholeWord M P T Z gauge whole i word size
  have fields:=of_decide_eq_true gauge.choice.mounted
  have d : width M P T.full Z.root-1=row.flank:=fields.2.1.trans flank.symm
  let hg : (original M).val.B=16:=M.trace_initial.symm ▸ hb
  have rods:=DiskCovering.N30.Lower.B17.Base16.B16.OneEar.FourChart.tight_ordinary M hg S A fixed
  have original:=DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Walk.pay M P T.full Z hm hg few rods
  have paid:=sourcePayment M P T Z hb hg S A fixed few original gauge
  rw [d,hit] at paid
  have checked:=Bool.and_eq_true_iff.mp (prices.property i)
  have fit:=physical M P T Z hm hb hg A fixed gauge.reflected row dim (of_decide_eq_true checked.2) paid
  exact DiskCovering.N30.Lower.B17.Base16.B16.OneEar.TriplePrice.rows_impossible _ _ checked.1
    (originalChart M P T Z hg gauge.reflected) (optimalRadius M.count) (by linarith only [M.above_fifth])
    (radius_bound M).le fit (chart_floor M hg _ _ _)

/-- The table reads one physical shell, original SSO witness, and owner
phase per column. A Schur exit is indexed by its actual canonical word. -/
structure Exit (gauge : DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Walk.Reading M P T Z true) : Prop where
  price : obstruction M P T Z gauge
  tight : ∀ {w : Leg (original M).val→ℝ},M.diagram.m=30 → M.diagram.B=16 →
    DiskCovering.N30.Lower.B16.LongCells.ReactionSum.Gaps M w → Anchors M w → originalRuns M w=∅ → gauge.choice.shape.family≠3
  shells : ∀ (hb : (original M).val.B=16) (j : Fin P.size),
    originalChart M P T Z hb gauge.reflected (node (shell P.size j.val))=
      LongCells.Double.Source.placed M gauge.reflected (vertex M P T Z gauge.reflected j.val)
  witnesses : ∀ (hb : (original M).val.B=16) (j : Fin P.size),
    originalChart M P T Z hb gauge.reflected (node (witnessSlot P.size j.val))=
      LongCells.Double.Source.witness M gauge.reflected (rimFace M P T Z gauge.reflected j.val)
  outer : ∀ (hb : M.diagram.B=16) (hg : (original M).val.B=16) (t : Fin M.diagram.B) (j : ℕ),
    (j:Fin 16)=axis M P T Z hb gauge.reflected t →
    originalChart M P T Z hg gauge.reflected (own j)=DiskCovering.N30.Lower.B17.Base16.B16.OneEar.TightTriple.ownerPoint M gauge.reflected t
  pins : ∀ (hb : M.diagram.B=16) (hg : (original M).val.B=16) (t : Fin M.diagram.B) (j : ℕ),
    (j:Fin 16)=(if gauge.reflected then axis M P T Z hb gauge.reflected t else axis M P T Z hb gauge.reflected t+1) →
    originalChart M P T Z hg gauge.reflected (pin j)=DiskCovering.N30.Lower.B17.Base16.B16.OneEar.TightTriple.pinPoint M gauge.reflected t
  owners : ∀ (hb : M.diagram.B=16) (j : ℕ),j≤P.size-1 →
    let v:=DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Walk.readWord gauge.reflected (DiskCovering.N30.Lower.B17.Base16.B16.OneEarWords.tailWord M P T.full Z)
    DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Walk.signedOwner M P T.full Z hb gauge.reflected (DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Walk.receiver M P T.full Z gauge.reflected (j+1))=
      ((2+(B15.PositiveCells.ShellFan.width M P T.full Z.root-1)+(v.take j).sum:ℕ):Fin 16)

theorem original (few : Classification.B17Profile.Outer.SeventeenProfile.ears M.diagram≤1) (gauge : DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Walk.Reading M P T Z true) :
    Exit M P T Z gauge :=
  ⟨receipt M P T Z gauge,fun hm hb S A fixed=>full_impossible M P T Z hm hb few S A fixed gauge,fun hb=>shellAt M P T Z hb gauge.reflected,
    fun hb=>faceAt M P T Z hb gauge.reflected,
    fun hb hg=>ownerNamed M P T Z hb hg gauge.reflected,fun hb hg=>pinNamed M P T Z hb hg gauge.reflected,
    fun hb=>DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Walk.sourceOwner M P T.full Z hb few gauge.reflected gauge.leftEmpty⟩

end
end DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Whole
end
