module

public import DiskCovering.N30.Lower.B17.Base16.Geometry216
meta import DiskCovering.N30.Lower.B17.Base16.Geometry216
public import DiskCovering.N30.Lower.B17.Base16.Geometry219
meta import DiskCovering.N30.Lower.B17.Base16.Geometry219
public import DiskCovering.N30.Lower.B17.Base16.Geometry222
meta import DiskCovering.N30.Lower.B17.Base16.Geometry222
public import DiskCovering.N30.Lower.B17.Base16.Geometry225
meta import DiskCovering.N30.Lower.B17.Base16.Geometry225
public import DiskCovering.N30.Lower.B17.Base16.OriginalText
meta import DiskCovering.N30.Lower.B17.Base16.OriginalText
public import DiskCovering.N30.Lower.Classification.Quadrilateral.FourStars
meta import DiskCovering.N30.Lower.Classification.Quadrilateral.FourStars

@[expose] public section
section
namespace DiskCovering.N30.Lower.B17.Base16.B16.SixRingFan
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.ShortSeparator Classification.MinimumStress Classification.MinimumWeights
open Classification.FaceStressModel
open B15.PositiveCells DiskCovering.N30.Lower.B16.Leaf.Price Leaf.Price DiskCovering.N30.Lower.B16.StarFaceGeometry DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open DiskCovering.N30.Lower.B17.Base16.B16.LongCells DiskCovering.N30.Lower.B16.LongCells LongCells.SixPlain LongCells.SixPlain.Strips LongCells.Double LongCells.Double.Source
open LongCells.SixPlain.Strips.Eleven.Supplement
open Energy.Graph.IntegerGram DiskCovering.N30.Lower.B16.Individual.Hermitian DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ) {w : Leg (Classification.MinimumStress.original M).val → ℝ}
variable {C : MinimumCell M w} {h : C.band = .six} {P f g}
variable {F : LongCells.Double.PairedTen.Six M C h P f g} {rev : Bool}
variable (R : Ring ((Classification.MinimumStress.original M).val) ((((Classification.MinimumStress.original M).val).boundary.next) C.first) P.middle) (K : SixPacket M F false rev) (hb : (((Classification.MinimumStress.original M).val).B) = 16)
local notation "V" => LongCells.SixPlain.Strips.Whole.vertex M R (rev:=rev) hb
local notation "W" => LongCells.SixPlain.Strips.Whole.digits R rev
local notation "Z" => LongCells.SixPlain.Strips.Whole.points M R K hb

structure DoubleFan (j : ℕ) where
  mid : Fin (((Classification.MinimumStress.original M).val).m)
  left : (((Classification.MinimumStress.original M).val).Face)
  right : (((Classification.MinimumStress.original M).val).Face)
  left_mark : Mark (Classification.MinimumStress.original M).val rev left (V (LongCells.SixPlain.Strips.Eleven.Supplement.Short.middle (LongCells.SixPlain.Strips.Eleven.Supplement.Short.before j))) (V (LongCells.SixPlain.Strips.Eleven.Supplement.Short.middle j)) mid
  right_mark : Mark (Classification.MinimumStress.original M).val rev right mid (V (LongCells.SixPlain.Strips.Eleven.Supplement.Short.middle j)) (V (LongCells.SixPlain.Strips.Eleven.Supplement.Short.middle (LongCells.SixPlain.Strips.Eleven.Supplement.Short.after j)))
  left_mem : left ∈ LongCells.SixPlain.Strips.Eleven.innerStar R (LongCells.SixPlain.Strips.Whole.index R rev j)
  right_mem : right ∈ LongCells.SixPlain.Strips.Eleven.innerStar R (LongCells.SixPlain.Strips.Whole.index R rev j)
  distinct : left ≠ right

theorem doubleFan {j : ℕ} (hk : R.K = 11) (hj : j < 11)
    (s : Fin R.K) (atS : LongCells.SixPlain.Strips.Whole.index R rev j = s) (t : Fan R s) (size : t.length = 3) :
    ∃ G : DoubleFan M R (rev:=rev) hb j, G.mid = readSite t rev ⟨1,by omega⟩ := by
  let i₀ : Fin (t.length-1) := ⟨0,by omega⟩
  let i₁ : Fin (t.length-1) := ⟨1,by omega⟩
  have ⟨start,finish⟩ := read_endpoints t rev hj hk atS
  have endAt : (⟨2,by omega⟩ : Fin t.length) = ⟨t.length-1,by omega⟩ := Fin.ext (by simp [size])
  have left := read_marks M R s t rev i₀
  have right := read_marks M R s t rev i₁
  change Mark (Classification.MinimumStress.original M).val rev _ (readSite t rev ⟨0,_⟩) (R.shell s) (readSite t rev ⟨1,_⟩) at left
  change Mark (Classification.MinimumStress.original M).val rev _ (readSite t rev ⟨1,_⟩) (R.shell s) (readSite t rev ⟨2,_⟩) at right
  rw [start] at left
  rw [endAt,finish] at right
  refine ⟨⟨readSite t rev ⟨1,by omega⟩,readFace t rev i₀,readFace t rev i₁,?_,?_,?_,?_,?_⟩,rfl⟩
  · simpa only [LongCells.SixPlain.Strips.Eleven.Supplement.Short.middle,LongCells.SixPlain.Strips.Whole.shell_name,atS] using left
  · simpa only [LongCells.SixPlain.Strips.Eleven.Supplement.Short.middle,LongCells.SixPlain.Strips.Whole.shell_name,atS] using right
  · rw [atS]; exact readFace_inner t rev i₀
  · rw [atS]; exact readFace_inner t rev i₁
  · intro eq
    have idx := congrArg Fin.val (readFace_injective t rev eq)
    change 0 = 1 at idx
    omega

variable {j : ℕ} (G : DoubleFan M R (rev:=rev) hb j)

def DoubleFan.points (v : Site) : Point :=
  if v.val < 70 then Z v else if v.val = 70 then placed M rev G.mid
  else if v.val = 71 then witness M rev G.left else witness M rev G.right

theorem DoubleFan.first (v : Site) (small : v.val < 70) : G.points M R K hb v = Z v := ite_eq_left small

theorem DoubleFan.shell (k : ℕ) (lim : k < R.K) :
    G.points M R K hb (node (LongCells.SixPlain.Strips.Eleven.Supplement.Short.middle k)) = placed M rev (V (LongCells.SixPlain.Strips.Eleven.Supplement.Short.middle k)) := by
  have size := R.size
  have low : LongCells.SixPlain.Strips.Eleven.Supplement.Short.middle k < 70 := by dsimp [LongCells.SixPlain.Strips.Eleven.Supplement.Short.middle,LongCells.SixPlain.Strips.Whole.shellNode]; split_ifs <;> omega
  rw [G.first M R K hb _ (by change LongCells.SixPlain.Strips.Eleven.Supplement.Short.middle k % 96 < 70; rw [Nat.mod_eq_of_lt (by omega)]; exact low),
    LongCells.SixPlain.Strips.Eleven.Supplement.Short.middle,LongCells.SixPlain.Strips.Whole.shell_name,LongCells.SixPlain.Strips.Whole.shells M R K hb k lim]

theorem DoubleFan.relabel (hk : R.K=11) (hj : j<11) (y : ℕ) (high : 70≤y) (points : Site→Point)
    (mid : points (node y)=placed M rev G.mid)
    (shell : ∀ k, k<R.K → points (node (LongCells.SixPlain.Strips.Eleven.Supplement.Short.middle k))=placed M rev (V (LongCells.SixPlain.Strips.Eleven.Supplement.Short.middle k))) :
    ∃ L : RealFaces M points rev (LongCells.SixPlain.Strips.Eleven.Supplement.Four.pairAt j y), L.selected = {G.left,G.right} := by
  let verts (n : ℕ) := if n=y then G.mid else V n
  let faces (t : Tri) := if t=LongCells.SixPlain.Strips.Eleven.Supplement.Four.leftAt j y then G.left else G.right
  let p := LongCells.SixPlain.Strips.Eleven.Supplement.Short.before j
  let q := LongCells.SixPlain.Strips.Eleven.Supplement.Short.after j
  have pl : p < 11 := Nat.mod_lt _ (by decide)
  have qr : q < 11 := Nat.mod_lt _ (by decide)
  have low (k : ℕ) (lim : k<11) : LongCells.SixPlain.Strips.Eleven.Supplement.Short.middle k ≠ y := by
    dsimp [LongCells.SixPlain.Strips.Eleven.Supplement.Short.middle,LongCells.SixPlain.Strips.Whole.shellNode]; split_ifs <;> omega
  have dl : LongCells.SixPlain.Strips.Eleven.Supplement.Four.rightAt j y ≠ LongCells.SixPlain.Strips.Eleven.Supplement.Four.leftAt j y := by
    intro eq
    have v := congrArg Prod.fst eq
    exact low p pl v.symm
  have lf : faces (LongCells.SixPlain.Strips.Eleven.Supplement.Four.leftAt j y) = G.left := ite_eq_left rfl
  have rf : faces (LongCells.SixPlain.Strips.Eleven.Supplement.Four.rightAt j y) = G.right := ite_eq_right dl
  have names (k : ℕ) (lim : k < 11) : verts (LongCells.SixPlain.Strips.Eleven.Supplement.Short.middle k) = V (LongCells.SixPlain.Strips.Eleven.Supplement.Short.middle k) := ite_eq_right (low k lim)
  have center : verts y = G.mid := ite_eq_left rfl
  have coord (k : ℕ) (lim : k < 11) : points (node (LongCells.SixPlain.Strips.Eleven.Supplement.Short.middle k)) = placed M rev (verts (LongCells.SixPlain.Strips.Eleven.Supplement.Short.middle k)) := by
    rw [names k lim]
    exact shell k (by omega)
  have tag : points (node y) = placed M rev (verts y) := by rw [center]; exact mid
  have ls : Mark (Classification.MinimumStress.original M).val rev (faces (LongCells.SixPlain.Strips.Eleven.Supplement.Four.leftAt j y)) (verts (LongCells.SixPlain.Strips.Eleven.Supplement.Short.middle p)) (verts (LongCells.SixPlain.Strips.Eleven.Supplement.Short.middle j)) (verts y) := by
    rw [lf,names p pl,names j hj,center]; exact G.left_mark
  have rs : Mark (Classification.MinimumStress.original M).val rev (faces (LongCells.SixPlain.Strips.Eleven.Supplement.Four.rightAt j y)) (verts y) (verts (LongCells.SixPlain.Strips.Eleven.Supplement.Short.middle j)) (verts (LongCells.SixPlain.Strips.Eleven.Supplement.Short.middle q)) := by
    rw [rf,names q qr,names j hj,center]; exact G.right_mark
  let L : RealFaces M points rev (LongCells.SixPlain.Strips.Eleven.Supplement.Four.pairAt j y) := {
    site := verts
    face := faces
    marks := by
      intro t ht
      simp only [LongCells.SixPlain.Strips.Eleven.Supplement.Four.pairAt,List.mem_cons,List.not_mem_nil,or_false] at ht
      rcases ht with rfl | rfl
      · exact ls
      · exact rs
    points := by
      intro t ht v mem
      simp only [LongCells.SixPlain.Strips.Eleven.Supplement.Four.pairAt,List.mem_cons,List.not_mem_nil,or_false] at ht
      rcases ht with rfl | rfl
      · simp only [LongCells.SixPlain.Strips.Eleven.Supplement.Four.leftAt,corners,List.mem_cons,List.not_mem_nil,or_false] at mem
        rcases mem with rfl | rfl | rfl
        · exact coord p pl
        · exact coord j hj
        · exact tag
      · simp only [LongCells.SixPlain.Strips.Eleven.Supplement.Four.rightAt,corners,List.mem_cons,List.not_mem_nil,or_false] at mem
        rcases mem with rfl | rfl | rfl
        · exact tag
        · exact coord j hj
        · exact coord q qr
    distinct := by simp [LongCells.SixPlain.Strips.Eleven.Supplement.Four.pairAt,lf,rf,G.distinct] }
  refine ⟨L,?_⟩
  change ([faces (LongCells.SixPlain.Strips.Eleven.Supplement.Four.leftAt j y),faces (LongCells.SixPlain.Strips.Eleven.Supplement.Four.rightAt j y)] : List (((Classification.MinimumStress.original M).val).Face)).toFinset = _
  simp only [lf,rf,List.toFinset_cons,List.toFinset_nil,Finset.insert_empty]

theorem DoubleFan.actual (hk : R.K=11) (hj : j<11) :
    ∃ L : RealFaces M (G.points M R K hb) rev (LongCells.SixPlain.Strips.Eleven.Supplement.Four.innerFaces j), L.selected ⊆ LongCells.SixPlain.Strips.Eleven.innerStar R (LongCells.SixPlain.Strips.Whole.index R rev j) := by
  obtain ⟨L,eq⟩ := G.relabel M R hb hk hj 70 (by decide) (G.points M R K hb) rfl (G.shell M R K hb)
  refine ⟨L,?_⟩
  rw [eq]
  intro f mem
  rcases Finset.mem_insert.mp mem with left | right
  · exact left ▸ G.left_mem
  · exact (Finset.mem_singleton.mp right) ▸ G.right_mem

end
end DiskCovering.N30.Lower.B17.Base16.B16.SixRingFan
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.ElevenBands
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.TwoFanJunctions DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.Geometry.CentralPatch.CentralPatchIncidence DiskCovering.N30.Lower.B17.Base16.Separator DiskCovering.N30.Lower.B17.Separator Separator.SmallSide

private theorem end_order_aux {n : ℕ} [NeZero n] (_hn : 4 ≤ n) (u k v l : Fin n)
    (hk1 : 1 ≤ k.val) (hk3 : k.val ≤ 3) (hl1 : 1 ≤ l.val) (hl3 : l.val ≤ 3)
    (eq : u + k = v + l) : u = v ∨ v - u ∈ middle k ∨ u - v ∈ middle l := by
  have hu := u.isLt; have hv := v.isLt
  have hsum : (u.val + k.val) % n = (v.val + l.val) % n := congrArg Fin.val eq
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, middle, Fin.ext_iff, Fin.val_sub]
  have mod_sub (a b : ℕ) (ha : a < n) (hb : b < n) :
      (n - b + a) % n = if b ≤ a then a - b else n + a - b := by
    split_ifs with h
    · rw [show n - b + a = (a - b) + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · rw [show n - b + a = n + a - b by omega]; exact Nat.mod_eq_of_lt (by omega)
  have mod_add (a b : ℕ) (ha : a < n) (hb : b ≤ 3) :
      (a + b) % n = if a + b < n then a + b else a + b - n := by
    split_ifs with h
    · exact Nat.mod_eq_of_lt h
    · trans ((a + b - n) + n) % n
      · congr 1; omega
      · rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  rw [mod_sub v.val u.val hv hu, mod_sub u.val v.val hu hv]
  rw [mod_add u.val k.val hu hk3, mod_add v.val l.val hv hl3] at hsum
  split_ifs at hsum ⊢ <;> omega

private theorem end_order_10 : ∀ (u k v l : Fin 10),1≤k.val → k.val≤3 → 1≤l.val → l.val≤3 →
    u+k=v+l → u=v ∨ v-u∈middle k ∨ u-v∈middle l :=
  fun u k v l => end_order_aux (by decide) u k v l

private theorem end_order_11 : ∀ (u k v l : Fin 11),1≤k.val → k.val≤3 → 1≤l.val → l.val≤3 →
    u+k=v+l → u=v ∨ v-u∈middle k ∨ u-v∈middle l :=
  fun u k v l => end_order_aux (by decide) u k v l

private theorem end_order_12 : ∀ (u k v l : Fin 12),1≤k.val → k.val≤3 → 1≤l.val → l.val≤3 →
    u+k=v+l → u=v ∨ v-u∈middle k ∨ u-v∈middle l :=
  fun u k v l => end_order_aux (by decide) u k v l

open scoped Classical BigOperators
noncomputable section

def lo {n:ℕ} (i:Fin (n-1)) : Fin n:=⟨i.val,by have:=i.isLt;omega⟩
def hi {n:ℕ} (i:Fin (n-1)) : Fin n:=⟨i.val+1,by have:=i.isLt;omega⟩

private theorem switches {n:ℕ} (enough:2≤n) (test:Fin n→Prop) [DecidablePred test]
    (first:¬test ⟨0,by omega⟩) (last:¬test ⟨n-1,by omega⟩) (some:∃j,test j) :
    ∃j k:Fin (n-1),j≠k ∧ ¬test (lo j) ∧ test (hi j) ∧ test (lo k) ∧ ¬test (hi k) := by
  let A:=Finset.univ.filter test
  obtain ⟨v,hv⟩:=some
  have hit : A.Nonempty:=⟨v,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv⟩⟩
  let x:=A.min' hit
  let y:=A.max' hit
  have mx : x∈A:=Finset.min'_mem _ _
  have my : y∈A:=Finset.max'_mem _ _
  have tx:=(Finset.mem_filter.mp mx).2
  have ty:=(Finset.mem_filter.mp my).2
  have positive : 0<x.val:=by
    by_contra! bad
    exact first ((show x=⟨0,by omega⟩ from Fin.ext (by dsimp;omega)) ▸ tx)
  have room : y.val<n-1:=by
    by_contra! bad
    exact last ((show y=⟨n-1,by omega⟩ from Fin.ext (by dsimp;have:=y.isLt;omega)) ▸ ty)
  let j:Fin (n-1):=⟨x.val-1,by have:=x.isLt;omega⟩
  let k:Fin (n-1):=⟨y.val,room⟩
  have le : x.val≤y.val:=Finset.min'_le A y my
  have jx : hi j=x := Fin.ext (by dsimp only [hi,j];omega)
  have ky : lo k=y:=Fin.ext rfl
  refine ⟨j,k,fun e=>?_ ,fun h=>?_,jx.symm ▸ tx,ky.symm ▸ ty,fun h=>?_⟩
  · have same:=congrArg Fin.val e
    change x.val-1=y.val at same
    omega
  · have q : x.val≤(lo j).val:=Finset.min'_le A _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
    change x.val≤x.val-1 at q
    omega
  · have q : (hi k).val≤y.val:=Finset.le_max' A _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
    change y.val+1≤y.val at q
    omega

variable {ρ : ℝ} (M : StrictModel ρ)
local notation "D" => M.diagram
local notation "Q" => originalBlock M.root
variable (P : Data M.diagram.center (originalBlock M.root)) (T : DiskCovering.N30.Lower.B17.Base16.B16.OriginalTrace.Trace M P) {n:ℕ} [instN : NeZero n] (hk : P.size=n)

include T hk in
omit [NeZero n] in
private theorem sizes : DiskCovering.N30.Lower.B17.Base16.B16.MotherChords.Sizes n := by
  have h:=T.sizes
  unfold DiskCovering.N30.Lower.B17.Base16.B16.MotherChords.Sizes
  omega

def mixed := (faces M.diagram.center Q).filter (fun f=>(f.val∩deepSites M.diagram.center).card=1)
def active : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun i : Fin n =>
    ∃ d ∈ deepSites M.diagram.center, VoronoiAdjacent M.diagram.center d (site M P hk i))

/-- The oriented SS edge of a DSS triangle goes to the next active shell
vertex. Its intermediate original vertices are precisely the cap interiors. -/
structure Reading (f : M.diagram.Face) where
  start : Fin n
  gap : Fin n
  width : 1≤gap.val ∧ gap.val≤3
  deep : Fin M.diagram.m
  isDeep : deep∈deepSites M.diagram.center
  labels : f.val={vertex M P hk start 0,vertex M P hk start gap,deep}
  from_active : start∈active M P hk
  to_active : start+gap∈active M P hk
  between : ∀ j∈middle gap,start+j∉active M P hk

omit [NeZero n] in
private theorem vertex_of_shell {x : Fin M.diagram.m} (inside : x∈Q) (shell : x∈shellSites M.diagram.center) :
    ∃ a : Fin n,site M P hk a=x := by
  obtain ⟨a,_,e⟩:=Finset.mem_image.mp (P.vertex_image.symm ▸ Finset.mem_inter.mpr ⟨inside,shell⟩)
  exact ⟨a.cast hk,(congrArg P.vertex (show (a.cast hk).cast hk.symm=a from Fin.ext rfl)).trans e⟩

omit [NeZero n] in
private theorem shell_active {a : Fin n} {d : Fin M.diagram.m} (deep : d∈deepSites M.diagram.center)
    (edge : VoronoiAdjacent M.diagram.center d (site M P hk a)) : a∈active M P hk := by
  classical
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,d,deep,edge⟩

include T in
theorem reading (hm : M.diagram.m=30) (hb : M.diagram.B=16) (f : M.diagram.Face) (hf : f∈mixed M) :
    Nonempty (Reading M P hk f) := by
  classical
  obtain ⟨core,one⟩:=Finset.mem_filter.mp hf
  have inside : f.val⊆Q := (Finset.mem_filter.mp core).2
  obtain ⟨d,single⟩:=Finset.card_eq_one.mp one
  have inf : d∈f.val∩deepSites M.diagram.center:=single.symm ▸ Finset.mem_singleton_self d
  obtain ⟨df,de⟩:=Finset.mem_inter.mp inf
  have notShell:=(Finset.mem_sdiff.mp de).2
  have sole {z:Fin M.diagram.m} (zf:z∈f.val) (zd:z∈deepSites M.diagram.center) : z=d :=
    Finset.mem_singleton.mp (single ▸ Finset.mem_inter.mpr ⟨zf,zd⟩)
  have other (x : Fin M.diagram.m) (hx : x∈f.val.erase d) : ∃ i : Fin n,site M P hk i=x := by
    obtain ⟨xd,xf⟩:=Finset.mem_erase.mp hx
    apply vertex_of_shell M P hk (inside xf)
    by_contra ns
    exact xd (sole xf (Finset.mem_sdiff.mpr ⟨T.full ▸ inside xf,ns⟩))
  have remain : (f.val.erase d).card=2 := by rw [Finset.card_erase_of_mem df,f.card]
  obtain ⟨x,y,xy,eq⟩:=Finset.card_eq_two.mp remain
  have xm : x∈f.val.erase d := by rw [eq];simp
  have ym : y∈f.val.erase d := by rw [eq];simp
  obtain ⟨a,ax⟩:=other x xm
  obtain ⟨b,by'⟩:=other y ym
  have table : f.val={x,y,d} := f.eq_three_members xy (Finset.mem_erase.mp xm).1 (Finset.mem_erase.mp ym).1
    (Finset.mem_erase.mp xm).2 (Finset.mem_erase.mp ym).2 df
  have edge := Classification.NineShellEars.face_adjacent D f xy (Finset.mem_erase.mp xm).2 (Finset.mem_erase.mp ym).2
  have adj : VoronoiAdjacent M.diagram.center (site M P hk a) (site M P hk b) := by rwa [ax,by']
  have C : DiskCovering.N30.Lower.B17.Base16.B16.MotherChords.Measured M P := DiskCovering.N30.Lower.B17.Base16.B16.MotherChords.measured M P T hm hb
  have sz:=sizes M P T hk
  have loN:10≤n:=by rcases sz with rfl|rfl|rfl <;> omega
  have close := DiskCovering.N30.Lower.B17.Base16.B16.TwelveCaps.close M P hk sz C adj
  have build {u v : Fin n} (e : VoronoiAdjacent M.diagram.center (site M P hk u) (site M P hk v))
      (short : (v-u).val≤3) (shape : f.val={site M P hk u,site M P hk v,d}) :
      Nonempty (Reading M P hk f) := by
    let k:=v-u
    have ends : u+k=v := by dsimp only [k];abel
    have lo : 1≤k.val := by
      by_contra! zero
      have h : k=0 := Fin.ext (by rw [Fin.val_zero]; omega)
      rw [h,add_zero] at ends
      exact e.1 (congrArg (site M P hk) ends)
    have lab : f.val={vertex M P hk u 0,vertex M P hk u k,d} := by simpa only [vertex,add_zero,ends] using shape
    have connects (j : Fin n) (zf : site M P hk j∈f.val) :
        VoronoiAdjacent M.diagram.center d (site M P hk j) :=
      Classification.NineShellEars.face_adjacent D f (fun same=>notShell (same.symm ▸ site_mem M P hk j)) df zf
    refine ⟨⟨u,k,⟨lo,short⟩,d,de,lab,shell_active M P hk de (connects u (by rw [shape];simp)),
      ends.symm ▸ shell_active M P hk de (connects v (by rw [shape];simp)),?_⟩⟩
    intro j hj
    have mid:=(Finset.mem_filter.mp hj).2
    have atLeast : 2≤k.val := by omega
    have actual : VoronoiAdjacent M.diagram.center (vertex M P hk u 0) (vertex M P hk u k) := by
      simpa only [vertex,add_zero,ends] using e
    obtain ⟨⟨_,H⟩,_⟩:=C hk u k atLeast (by change 2*(v-u).val≤n;omega) actual
    intro hit
    obtain ⟨v,dv,spoke⟩:=(Finset.mem_filter.mp hit).2
    exact H.no_spoke j hj v dv spoke.symm
  rcases close with h|h
  · exact build adj.symm h (by rw [ax,by',table,Finset.insert_comm y x])
  · exact build adj h (by rwa [ax,by'])

private theorem shell_dx {f : M.diagram.Face} (R : Reading M P hk f) : R.deep∉shellSites M.diagram.center :=
  (Finset.mem_sdiff.mp R.isDeep).2

theorem real {f : M.diagram.Face} (R : Reading M P hk f) :
    VoronoiAdjacent M.diagram.center (vertex M P hk R.start 0) (vertex M P hk R.start R.gap) := by
  apply Classification.NineShellEars.face_adjacent D f ((vertex_inj M P hk R.start).ne ?_)
    (by rw [R.labels];simp) (by rw [R.labels];simp)
  intro eq
  have invalid : (0:Fin n).val=R.gap.val := congrArg Fin.val eq
  have positive:=R.width.1
  change 0=R.gap.val at invalid
  omega

include T in
theorem starts_injective (hm : M.diagram.m=30) (hb : M.diagram.B=16) {f g : M.diagram.Face}
    (hf : f∈mixed M) (hg : g∈mixed M) (R : Reading M P hk f) (V : Reading M P hk g)
    (eq : R.start=V.start) : f=g := by
  classical
  have sz:=sizes M P T hk
  have loN:10≤n:=by rcases sz with rfl|rfl|rfl <;> omega
  have widths : R.gap=V.gap := by
    apply Fin.ext
    by_contra ne
    rcases lt_or_gt_of_ne ne with lt|gt
    · exact V.between R.gap (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by have := R.width.1;omega,lt⟩)
        (eq ▸ R.to_active)
    · exact R.between V.gap (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by have := V.width.1;omega,gt⟩)
        (eq.symm ▸ V.to_active)
  let v:=vertex M P hk R.start
  let k:=R.gap
  let e:=edgeOfAdjacent (real M P hk R)
  have F : f.val={v 0,v k,R.deep} := R.labels
  have G : g.val={v 0,v k,V.deep} := by simpa only [←eq,←widths] using V.labels
  have tf : touch f e := by change ({v 0,v k}:Finset _)⊆f.val;rw [F];simp
  have tg : touch g e := by change ({v 0,v k}:Finset _)⊆g.val;rw [G];simp
  have width : 1≤k.val ∧ k.val≤3 := R.width
  by_cases gap1 : k=1
  · let t:=R.start.cast hk.symm
    have start : v 0=P.vertex t := by simp only [v,vertex,add_zero,site,t]
    have last : v k=P.vertex (finRotate P.size t) := by
      rw [gap1]
      apply congrArg P.vertex
      apply Fin.ext
      rcases sz with rfl|rfl|rfl <;> simp only [t,DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val,Fin.val_cast,Fin.val_add,Fin.val_one,hk]
    have uniq:= pair_card_one_of_rim M.diagram.normalizedCover (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.cycle_edge_mem P t)
    apply Finset.card_le_one.mp uniq.le
    · apply mem_pairFaces.mpr
      refine ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hf).1).2,?_,?_⟩
      · rw [←start,F];simp
      · rw [←last,F];simp
    · apply mem_pairFaces.mpr
      refine ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hg).1).2,?_,?_⟩
      · rw [←start,G];simp
      · rw [←last,G];simp
  · have lower : 2≤k.val := by
      by_contra! lo
      exact gap1 (Fin.ext (by rcases sz with rfl|rfl|rfl <;> change k.val=1 <;> omega))
    obtain ⟨_,shape⟩:=DiskCovering.N30.Lower.B17.Base16.B16.MotherChords.measured M P T hm hb hk R.start k lower (by omega) (real M P hk R)
    have ear : ∃ h : M.diagram.Face,touch h e ∧ h∈shellTriangles D := by
      have make {a b : Fin n} (q : DiskCovering.N30.Lower.B17.Base16.B16.MotherChords.Face M P hk R.start 0 a b) (which : a=k ∨ b=k) :
          ∃ h : M.diagram.Face,touch h e ∧ h∈shellTriangles D := by
        let t : M.diagram.Face:=⟨{v 0,v a,v b},q⟩
        refine ⟨t,?_,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩⟩
        · change ({v 0,v k}:Finset _)⊆{v 0,v a,v b}
          rcases which with h|h <;> rw [←h] <;> simp
        · change ({v 0,v a,v b}:Finset _)⊆shellSites M.diagram.center
          exact Finset.insert_subset_iff.mpr ⟨site_mem M P hk _,Finset.insert_subset_iff.mpr
            ⟨site_mem M P hk _,Finset.singleton_subset_iff.mpr (site_mem M P hk _)⟩⟩
      rcases shape with ⟨two,q⟩|⟨three,pair⟩
      · exact make q (Or.inr (Fin.ext (by rw [show (2 : Fin n).val = 2 % n from rfl, Nat.mod_eq_of_lt (by omega)]; exact two.symm)))
      · rcases pair with ⟨_,q⟩|⟨q,_⟩ <;> exact make q (Or.inr (Fin.ext (by rw [show (3 : Fin n).val = 3 % n from rfl, Nat.mod_eq_of_lt (by omega)]; exact three.symm)))
    obtain ⟨h,th,SSS⟩:=ear
    by_contra ne
    have hit : h∈Finset.univ.filter (fun h : M.diagram.Face=>touch h e) := Finset.mem_filter.mpr ⟨Finset.mem_univ _,th⟩
    rw [two_touch D ne tf tg,Finset.mem_insert,Finset.mem_singleton] at hit
    have notShell {f : M.diagram.Face} (R : Reading M P hk f) : f∉shellTriangles D := fun full=>
      shell_dx M P hk R ((Finset.mem_filter.mp full).2 (by rw [R.labels];simp))
    exact hit.elim (fun e=>notShell R (e ▸ SSS)) (fun e=>notShell V (e ▸ SSS))

include T in
omit instN in
private theorem adjacent_mixed (a:Fin n) (on:a∈active M P hk) :
    ∃f∈mixed M,∃g∈mixed M,f≠g ∧ site M P hk a∈f.val ∧ site M P hk a∈g.val := by
  classical
  let i:=a.cast hk.symm
  let F:=DiskCovering.N30.Lower.B17.Base16.B16.CentralFan.physical M P T i
  let test:=fun j:Fin F.length=>F.vertex j∈deepSites M.diagram.center
  have shell (j:Fin P.size) : P.vertex j∉deepSites M.diagram.center:=fun h=>(Finset.mem_sdiff.mp h).2 (Finset.mem_inter.mp (P.vertex_mem _)).2
  obtain ⟨u,du,edge⟩:=(Finset.mem_filter.mp on).2
  obtain ⟨g,core,ug,ag⟩:=DiskCovering.N30.Lower.B17.Base16.B16.IndependentStars.common M T.full (T.full.symm ▸ (Finset.mem_sdiff.mp du).1)
    (Finset.mem_inter.mp (P.vertex_mem i)).1 edge
  let f:M.diagram.Face:=⟨g,(Finset.mem_filter.mp core).1⟩
  obtain ⟨r,h⟩:=F.face_complete f (Finset.mem_filter.mp core).2 ag
  have labels : (F.face r).val={P.vertex i,F.vertex (lo r),F.vertex (hi r)}:=F.face_vertices r
  have whereU : u=P.vertex i ∨ u=F.vertex (lo r) ∨ u=F.vertex (hi r) := by
    change u∈f.val at ug
    rw [←h,labels,Finset.mem_insert,Finset.mem_insert,Finset.mem_singleton] at ug
    exact ug
  have some : ∃j,test j:=by
    rcases whereU with eq|eq|eq
    · exact (shell i (eq ▸ du)).elim
    · exact ⟨_,eq ▸ du⟩
    · exact ⟨_,eq ▸ du⟩
  have first : ¬test ⟨0,by have:=F.length_ge_two;omega⟩:=by
    dsimp only [test];rw [F.first_eq];exact shell _
  have last : ¬test ⟨F.length-1,by have:=F.length_ge_two;omega⟩:=by
    dsimp only [test];rw [F.last_eq];exact shell _
  obtain ⟨j,k,ne,before,enter,exit',after⟩:=switches F.length_ge_two test first last some
  have selected (t:Fin (F.length-1)) (d e:Fin M.diagram.m) (td:d∈deepSites M.diagram.center) (te:e∉deepSites M.diagram.center)
      (face:(F.face t).val={P.vertex i,e,d}) : F.face t∈mixed M ∧ P.vertex i∈(F.face t).val := by
    have meet : (F.face t).val∩deepSites M.diagram.center={d} := by
      ext v
      rw [face,Finset.mem_inter,Finset.mem_insert,Finset.mem_insert,Finset.mem_singleton]
      constructor
      · rintro ⟨eq,inside⟩
        rcases eq with rfl|rfl|rfl
        · exact (shell i inside).elim
        · exact (te inside).elim
        · rfl
      · rintro rfl
        exact ⟨Or.inr (Or.inr rfl),td⟩
    exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,F.face_allowed t⟩,
      meet.symm ▸ Finset.card_singleton d⟩,face.symm ▸ Finset.mem_insert_self _ _⟩
  have fj:=selected j _ _ enter before (F.face_vertices j)
  have fk:=selected k _ _ exit' after ((F.face_vertices k).trans (by dsimp only [lo,hi]; rw [Finset.pair_comm]))
  exact ⟨_,fj.1,_,fk.1,F.face.injective.ne ne,fj.2,fk.2⟩

omit [NeZero n] in
theorem end_order (sz:DiskCovering.N30.Lower.B17.Base16.B16.MotherChords.Sizes n) : ∀ (u k v l : Fin n),1≤k.val → k.val≤3 → 1≤l.val → l.val≤3 →
    u+k=v+l → u=v ∨ v-u∈middle k ∨ u-v∈middle l := by
  rcases sz with rfl|rfl|rfl
  · exact end_order_10
  · exact end_order_11
  · exact end_order_12

structure Chart where
  row : (f:↑(mixed M))→Reading M P hk f.val
  distinct : Function.Injective (fun f=>(row f).start)
  starts : Finset.univ.image (fun f=>(row f).start)=active M P hk

include T in
/-- The first and last deep neighbour in the true interior fan supply two
different DSS triangles at every active shell. Thus the one-deep faces
are in bijection with consecutive active shell arcs. -/
theorem chart (hm:M.diagram.m=30) (hb:M.diagram.B=16) : Nonempty (Chart M P hk) := by
  let R:=fun f:↑(mixed M)=>Classical.choice (reading M P T hk hm hb f.val f.prop)
  have starts : Function.Injective (fun f=>(R f).start):=fun f g same=>Subtype.ext
    (starts_injective M P T hk hm hb f.prop g.prop (R f) (R g) same)
  have ends {f g:↑(mixed M)} (same:(R f).start+(R f).gap=(R g).start+(R g).gap) : f=g := by
    rcases end_order (sizes M P T hk) _ _ _ _ (R f).width.1 (R f).width.2 (R g).width.1 (R g).width.2 same with eq|mid|mid
    · exact starts eq
    · have cold:=(R f).between _ mid;rw [show (R f).start+((R g).start-(R f).start)=(R g).start by abel] at cold
      exact (cold (R g).from_active).elim
    · have cold:=(R g).between _ mid;rw [show (R g).start+((R f).start-(R g).start)=(R f).start by abel] at cold
      exact (cold (R f).from_active).elim
  refine ⟨⟨R,starts,Finset.Subset.antisymm ?_ ?_⟩⟩
  · intro a h
    obtain ⟨f,_,rfl⟩:=Finset.mem_image.mp h
    exact (R f).from_active
  · intro a on
    obtain ⟨f,hf,g,hg,ne,fi,gi⟩:=adjacent_mixed M P T hk a on
    have sides (f:↑(mixed M)) (inc:site M P hk a∈f.val.val) : a=(R f).start ∨ a=(R f).start+(R f).gap := by
      rw [(R f).labels] at inc
      simp only [vertex,add_zero,Finset.mem_insert,Finset.mem_singleton] at inc
      have inject : Function.Injective (site M P hk):=fun i j e=>Fin.ext (by simpa only [Fin.val_cast] using congrArg Fin.val (P.vertex.injective e))
      rcases inc with eq|eq|eq
      · exact Or.inl (inject eq)
      · exact Or.inr (inject eq)
      · exact ((Finset.mem_sdiff.mp (R f).isDeep).2 (eq ▸ site_mem M P hk a)).elim
    rcases sides ⟨f,hf⟩ fi with eq|last
    · exact Finset.mem_image.mpr ⟨⟨f,hf⟩,Finset.mem_univ _,eq.symm⟩
    rcases sides ⟨g,hg⟩ gi with eq|last'
    · exact Finset.mem_image.mpr ⟨⟨g,hg⟩,Finset.mem_univ _,eq.symm⟩
    · exact (ne (congrArg Subtype.val (ends (last.symm.trans last')))).elim

end
end DiskCovering.N30.Lower.B17.Base16.B16.ElevenBands
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.QuadTwoReceivers
open DiskCovering.Geometry.Basic (length)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.ShortSeparator Classification.ThreeEdge DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi
open DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.Rod.TwoLayerBoundaryCount DiskCovering.N30.Lower.B16.Individual Separator.SmallSide
open B15.PositiveCells.ShellFan DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling
open scoped Classical
noncomputable section

variable {ρ:ℝ} (M:StrictModel ρ)
local notation "D" => M.diagram
local notation "Q" => originalBlock M.root
variable (P:Data M.diagram.center (originalBlock M.root)) (T:DiskCovering.N30.Lower.B17.Base16.B16.OriginalTrace.Trace M P) {m:ℕ} [NeZero m] (hk:P.size=m) (i:Fin m)
variable (C:DiskCovering.N30.Lower.B17.Base16.B16.MaximalQuad.Cap M P T hk i)
local notation "v" => vertex M P hk i

include T in
private theorem step (j:Fin m) : VoronoiAdjacent M.diagram.center (v j) (v (j+1)) := by
  let h:=(i+j).cast hk.symm
  have sz:DiskCovering.N30.Lower.B17.Base16.B16.MotherChords.Sizes m:=by have n:=T.sizes;unfold DiskCovering.N30.Lower.B17.Base16.B16.MotherChords.Sizes;omega
  have eq : finRotate P.size h=((i+(j+1)).cast hk.symm) := by
    apply Fin.ext
    dsimp only [h]
    rw [←add_assoc]
    rcases sz with rfl|rfl|rfl <;> simp only [DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val,Fin.val_cast,Fin.val_add,Fin.val_one,hk]
  have e:=Classification.NineShellEars.face_adjacent D (P.outsideFace h) (P.consecutive_ne M.diagram.normalizedCover h)
    (by rw [P.outside_vertices];simp) (by rw [P.outside_vertices];simp)
  rw [eq] at e
  exact e

include T C in
private theorem diagonals : ¬(VoronoiAdjacent M.diagram.center (v 1) (v 3) ∧ VoronoiAdjacent M.diagram.center (v 0) (v 2)) := by
  rintro ⟨d13,d02⟩
  let t:=C.C
  have sz:DiskCovering.N30.Lower.B17.Base16.B16.MotherChords.Sizes m:=by have n:=T.sizes;unfold DiskCovering.N30.Lower.B17.Base16.B16.MotherChords.Sizes;omega
  have e01 : VoronoiAdjacent M.diagram.center (v 0) (v 1):=by simpa only [zero_add] using step M P T hk i 0
  have e23 : VoronoiAdjacent M.diagram.center (v 2) (v 3):=by
    simpa only [show (2:Fin m)+1=3 from Fin.ext (by rw [Fin.val_add]; show (2 % m + 1 % m) % m = 3 % m; rcases sz with rfl|rfl|rfl <;> omega)] using step M P T hk i 2
  have e30:VoronoiAdjacent M.diagram.center (v 3) (v 0):=by simpa only [t,C.first,C.last] using t.middle.symm
  obtain ⟨f0,n0⟩:=DiskCovering.Geometry.UnitDiskVoronoi.VoronoiNoSeparatingTriangle.normalized_three_cycle_is_face M.diagram.normalizedCover M.diagram.prepared.private_points e01 d13 e30
  obtain ⟨f1,n1⟩:=DiskCovering.Geometry.UnitDiskVoronoi.VoronoiNoSeparatingTriangle.normalized_three_cycle_is_face M.diagram.normalizedCover M.diagram.prepared.private_points d02 e23 e30
  have eq : edgeOfAdjacent t.middle=edgeOfAdjacent t.middle.symm:=Subtype.ext (Finset.pair_comm _ _)
  have one : capChain D t (edgeOfAdjacent t.middle)=1 := by
    rw [eq,interior_chain D t _ (Finset.insert_subset_iff.mpr ⟨t.s_inside,Finset.singleton_subset_iff.mpr t.p_inside⟩)]
    exact ite_eq_left rfl
  obtain ⟨g,p,s,out⟩:=DiskCovering.N30.Lower.B17.Base16.B16.QuadRegions.outside D t t.middle t.p_inside one
  have s0:=inside_star D t (C.inside.symm ▸ (show v 1∈({v 1,v 2}:Finset _) by simp)) f0 (n0.symm ▸ by simp)
  have s1:=inside_star D t (C.inside.symm ▸ (show v 2∈({v 1,v 2}:Finset _) by simp)) f1 (n1.symm ▸ by simp)
  have ne : f0≠f1 := by
    intro e
    have test:=n0.symm ▸ (show v 1∈({v 0,v 1,v 3}:Finset _) by simp)
    rw [e,n1,Finset.mem_insert,Finset.mem_insert,Finset.mem_singleton] at test
    rcases test with a|b|c
    · exact (vertex_inj M P hk i).ne (Fin.ne_of_val_ne (by show 1 % m ≠ 0 % m; rcases sz with rfl|rfl|rfl <;> omega)) a
    · exact (vertex_inj M P hk i).ne (Fin.ne_of_val_ne (by show 1 % m ≠ 2 % m; rcases sz with rfl|rfl|rfl <;> omega)) b
    · exact (vertex_inj M P hk i).ne (Fin.ne_of_val_ne (by show 1 % m ≠ 3 % m; rcases sz with rfl|rfl|rfl <;> omega)) c
  let E:=Finset.univ.filter (fun f:M.diagram.Face=>t.p∈f.val ∧ t.s∈f.val)
  have small : E.card=2:=DiskCovering.Geometry.UnitDiskVoronoi.VoronoiInteriorLink.interior_pair_faces_card M.diagram.normalizedCover (mem_interiorSites.mp t.p_inside) t.middle
  have sub : ({f0,f1,g}:Finset _)⊆E := by
    simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff,E,Finset.mem_filter,Finset.mem_univ,true_and]
    exact ⟨⟨C.first.symm ▸ n0.symm ▸ by simp,C.last.symm ▸ n0.symm ▸ by simp⟩,
      ⟨C.first.symm ▸ n1.symm ▸ by simp,C.last.symm ▸ n1.symm ▸ by simp⟩,p,s⟩
  have x:f0≠g:=fun e=>out (e ▸ s0)
  have y:f1≠g:=fun e=>out (e ▸ s1)
  have size:=Finset.card_le_card sub
  have separate : f0∉({f1,g}:Finset _):=by simp [ne,x]
  rw [Finset.card_insert_of_notMem separate,Finset.card_pair y,small] at size
  omega

include T in
private theorem local_size (j:Fin m) (inside:v j∈insideSites D C.C) (W:Finset (Fin M.diagram.m))
    (bound:∀u∈({v 0,v 1,v 2,v 3}:Finset _),VoronoiAdjacent M.diagram.center (v j) u → u∈W) :
    (DiskCovering.N30.Lower.B17.Base16.B16.CentralFan.physical M P T ((i+j).cast hk.symm)).length≤W.card := by
  let G:=DiskCovering.N30.Lower.B17.Base16.B16.CentralFan.physical M P T ((i+j).cast hk.symm)
  have sub : Finset.univ.image G.vertex⊆W := by
    intro u input
    obtain ⟨t,_,rfl⟩:=Finset.mem_image.mp input
    let l:=min t.val (G.length-2)
    have width:=G.length_ge_two
    have tl:=t.isLt
    let e:Fin (G.length-1):=⟨l,by dsimp only [l];omega⟩
    let f:=G.face e
    have t0 : G.vertex t∈f.val := by
      rw [show f.val=_ from G.face_vertices e]
      have cut : t.val=e.val ∨ t.val=e.val+1:=by dsimp only [e,l];omega
      rcases cut with a|b
      · exact Finset.mem_insert_of_mem (Finset.mem_insert.mpr (Or.inl (congrArg G.vertex (Fin.ext a))))
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (congrArg G.vertex (Fin.ext b))))
    have j0 : v j∈f.val:=by
      change P.vertex ((i+j).cast hk.symm)∈f.val
      rw [show f.val=_ from G.face_vertices e];simp
    have uin : G.vertex t ∈ M.diagram.interiorSites := by change G.vertex t ∈ interiorSites M.diagram.center; rw [←T.full]; exact G.face_allowed e t0
    have member : G.vertex t∈({v 0,v 1,v 2,v 3}:Finset _) := by
      by_cases a:G.vertex t=C.C.p
      · rw [a,C.first];simp
      by_cases b:G.vertex t=C.C.s
      · rw [b,C.last];simp
      have core:G.vertex t∈insideSites D C.C:=Finset.mem_filter.mpr ⟨uin,a,b,f,inside_star D C.C inside f j0,t0⟩
      rw [C.inside,Finset.mem_insert,Finset.mem_singleton] at core
      rcases core with z|z <;> rw [z] <;> simp
    exact bound _ member (Classification.NineShellEars.face_adjacent D f (G.vertex_ne t).symm j0 t0)
  have size:=Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ G.vertex.injective,Finset.card_univ,Fintype.card_fin] at size
  exact size

/-- A single switch in the maximal four-shell interval would force the two
adjacent internal receivers both to have full degree four. -/
theorem two (hm:M.diagram.m=30) (hb:M.diagram.B=16) : 2≤C.k := by
  let q:=fun j:Fin m=>(i+j).cast hk.symm
  let d:=fun j:Fin m=>DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns.steps M P T.full (q j)
  let n:=fun j:Fin m=>(DiskCovering.N30.Lower.B17.Base16.B16.CentralFan.physical M P T (q j)).length
  have x:v 1∈insideSites D C.C:=C.inside.symm ▸ by simp
  have y:v 2∈insideSites D C.C:=C.inside.symm ▸ by simp
  have common (j:Fin m) (subset:v j∈insideSites D C.C) (W:Finset (Fin M.diagram.m)) (h:∀u∈({v 0,v 1,v 2,v 3}:Finset _),VoronoiAdjacent M.diagram.center (v j) u → u∈W) : n j≤W.card:=
    local_size M P T hk i C j subset W h
  have total : n 1+n 2≤5 := by
    have no:=diagonals M P T hk i C
    by_cases a:VoronoiAdjacent M.diagram.center (v 1) (v 3)
    · have b:¬VoronoiAdjacent M.diagram.center (v 2) (v 0):=fun e=>no ⟨a,e.symm⟩
      have one:=common 1 x ({v 0,v 2,v 3}:Finset _) (by
        intro u mem adj;have different:=adj.1;simp only [Finset.mem_insert,Finset.mem_singleton] at mem ⊢;rcases mem with rfl|rfl|rfl|rfl <;> tauto)
      have other:=common 2 y ({v 1,v 3}:Finset _) (by
        intro u mem adj;have different:=adj.1;simp only [Finset.mem_insert,Finset.mem_singleton] at mem ⊢;rcases mem with rfl|rfl|rfl|rfl <;> tauto)
      have small:=Finset.card_insert_le (v 0) ({v 2,v 3}:Finset _)
      have inner:({v 2,v 3}:Finset _).card≤2:=Finset.card_le_two
      have pair:({v 1,v 3}:Finset _).card≤2:=Finset.card_le_two
      omega
    · have one:=common 1 x ({v 0,v 2}:Finset _) (by
        intro u mem adj;have different:=adj.1;simp only [Finset.mem_insert,Finset.mem_singleton] at mem ⊢;rcases mem with rfl|rfl|rfl|rfl <;> tauto)
      have other:=common 2 y ({v 0,v 1,v 3}:Finset _) (by
        intro u mem adj;have different:=adj.1;simp only [Finset.mem_insert,Finset.mem_singleton] at mem ⊢;rcases mem with rfl|rfl|rfl|rfl <;> tauto)
      have small:=Finset.card_insert_le (v 0) ({v 1,v 3}:Finset _)
      have inner:({v 1,v 3}:Finset _).card≤2:=Finset.card_le_two
      have pair:({v 0,v 2}:Finset _).card≤2:=Finset.card_le_two
      omega
  have area:=DiskCovering.N30.Lower.B17.Base16.B16.TightMothers.zero_ears M hm hb
  have first:=DiskCovering.N30.Lower.B17.Base16.B16.CentralFan.measured_count M P T hm.le hb area (q 1)
  have second:=DiskCovering.N30.Lower.B17.Base16.B16.CentralFan.measured_count M P T hm.le hb area (q 2)
  have w1:=(DiskCovering.N30.Lower.B17.Base16.B16.CentralFan.physical M P T (q 1)).length_ge_two
  have w2:=(DiskCovering.N30.Lower.B17.Base16.B16.CentralFan.physical M P T (q 2)).length_ge_two
  change n 1-1+d 1+2=DiskCovering.N30.Lower.B16.Individual.StarPayments.degree D (v 1) at first
  change n 2-1+d 2+2=DiskCovering.N30.Lower.B16.Individual.StarPayments.degree D (v 2) at second
  change 2≤n 1 at w1
  change 2≤n 2 at w2
  have bill : C.k=d 0+d 1+d 2+d 3 := by rw [C.receivers];simp only [DiskCovering.N30.Lower.B17.Base16.B16.ChordSix.chunk,Finset.sum_range_succ,Finset.sum_range_zero,zero_add,d,q]; rfl
  have inQ (j:Fin m) : v j∈M.diagram.interiorSites:=(Finset.mem_filter.mp (site_mem M P hk (i+j))).1
  have min (j:Fin m) : 4≤DiskCovering.N30.Lower.B16.Individual.StarPayments.degree D (v j):=
    DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree.interior_degree_at_least_four M.diagram.normalizedCover M.diagram.prepared.private_points _ (mem_interiorSites.mp (inQ j))
  have sz:DiskCovering.N30.Lower.B17.Base16.B16.MotherChords.Sizes m:=by have h:=T.sizes;unfold DiskCovering.N30.Lower.B17.Base16.B16.MotherChords.Sizes;omega
  have adj : VoronoiAdjacent M.diagram.center (v 1) (v 2):=by
    simpa only [show (1:Fin m)+1=2 from Fin.ext (by rw [Fin.val_add]; show (1 % m + 1 % m) % m = 2 % m; rcases sz with rfl|rfl|rfl <;> omega)] using step M P T hk i 1
  by_contra! one
  have l:=min 1
  have r:=min 2
  exact Classification.Quadrilateral.no_adjacent_four M (inQ 1) (inQ 2) (by change DiskCovering.N30.Lower.B16.Individual.StarPayments.degree D (v 1)=4;omega)
    (by change DiskCovering.N30.Lower.B16.Individual.StarPayments.degree D (v 2)=4;omega) adj

end
end DiskCovering.N30.Lower.B17.Base16.B16.QuadTwoReceivers
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.TwelveIntervals
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.TwoFanJunctions DiskCovering.Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiCycleFilling DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.Geometry.CentralPatch.CentralPatchIncidence DiskCovering.N30.Lower.B17.Base16.Separator DiskCovering.N30.Lower.B17.Separator Separator.SmallSide

private theorem end_order_10 : ∀ (u k v l : Fin 10),1≤k.val → k.val≤3 → 1≤l.val → l.val≤3 →
    u+k=v+l → u=v ∨ v-u∈middle k ∨ u-v∈middle l :=
  fun u k v l => DiskCovering.N30.Lower.B17.Base16.B16.ElevenBands.end_order_aux (by decide) u k v l

private theorem end_order_11 : ∀ (u k v l : Fin 11),1≤k.val → k.val≤3 → 1≤l.val → l.val≤3 →
    u+k=v+l → u=v ∨ v-u∈middle k ∨ u-v∈middle l :=
  fun u k v l => DiskCovering.N30.Lower.B17.Base16.B16.ElevenBands.end_order_aux (by decide) u k v l

private theorem end_order_12 : ∀ (u k v l : Fin 12),1≤k.val → k.val≤3 → 1≤l.val → l.val≤3 →
    u+k=v+l → u=v ∨ v-u∈middle k ∨ u-v∈middle l :=
  fun u k v l => DiskCovering.N30.Lower.B17.Base16.B16.ElevenBands.end_order_aux (by decide) u k v l

open scoped Classical BigOperators
noncomputable section

variable {ρ : ℝ} (M : StrictModel ρ)
local notation "D" => M.diagram
local notation "Q" => originalBlock M.root
variable (P : Data M.diagram.center (originalBlock M.root)) (T : DiskCovering.N30.Lower.B17.Base16.B16.OriginalTrace.Trace M P) (hk : P.size=12)
variable (S : Spine M.diagram (originalBlock M.root))

def mixed := (faces M.diagram.center Q) \ (insert S.leftFace (insert S.rightFace (shellTriangles D)))

def active := Finset.univ.filter (fun i : Fin 12=>site M P hk i∉inactiveShell S)

/-- The oriented SS edge of a DSS triangle goes to the next active shell
vertex. Its intermediate original vertices are precisely the cap interiors. -/
structure Reading (f : M.diagram.Face) where
  start : Fin 12
  gap : Fin 12
  width : 1≤gap.val ∧ gap.val≤3
  deep : Fin M.diagram.m
  deep_eq : deep=S.x ∨ deep=S.y
  labels : f.val={vertex M P hk start 0,vertex M P hk start gap,deep}
  from_active : start∈active M P hk S
  to_active : start+gap∈active M P hk S
  between : ∀ j∈middle gap,start+j∉active M P hk S

private theorem vertex_of_shell {x : Fin M.diagram.m} (inside : x∈Q) (shell : x∈shellSites M.diagram.center) :
    ∃ a : Fin 12,site M P hk a=x := by
  obtain ⟨a,_,e⟩:=Finset.mem_image.mp (P.vertex_image.symm ▸ Finset.mem_inter.mpr ⟨inside,shell⟩)
  exact ⟨a.cast hk,(congrArg P.vertex (show (a.cast hk).cast hk.symm=a from Fin.ext rfl)).trans e⟩

private theorem shell_active {a : Fin 12} {d : Fin M.diagram.m} (deep : d=S.x ∨ d=S.y)
    (edge : VoronoiAdjacent M.diagram.center d (site M P hk a)) : a∈active M P hk S := by
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _,?_⟩
  intro sleeping
  apply (Finset.mem_sdiff.mp sleeping).2
  rcases deep with rfl|rfl
  · exact Finset.mem_union_left _ (mem_neighbors.mpr edge)
  · exact Finset.mem_union_right _ (mem_neighbors.mpr edge)

include T in
theorem reading (hm : M.diagram.m=30) (hb : M.diagram.B=16) (f : M.diagram.Face) (hf : f∈mixed M S) :
    Nonempty (Reading M P hk S f) := by
  obtain ⟨hf,no⟩:=Finset.mem_sdiff.mp hf
  have inside : f.val⊆Q := (Finset.mem_filter.mp hf).2
  have noSSS : ¬f.val⊆shellSites M.diagram.center := fun h=>no (by
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)))
  obtain ⟨d,df,notShell⟩:=Finset.not_subset.mp noSSS
  have dd : d∈deepSites M.diagram.center := Finset.mem_sdiff.mpr ⟨T.full ▸ inside df,notShell⟩
  have de : d=S.x ∨ d=S.y := by simpa only [S.deep,Finset.mem_insert,Finset.mem_singleton] using dd
  have sole {z : Fin M.diagram.m} (zf : z∈f.val) (zd : z∈deepSites M.diagram.center) : z=d := by
    by_contra different
    have ze : z=S.x ∨ z=S.y := by simpa only [S.deep,Finset.mem_insert,Finset.mem_singleton] using zd
    have both : S.x∈f.val ∧ S.y∈f.val := by
      rcases de with x|y <;> rcases ze with x'|y'
      · exact (different (x'.trans x.symm)).elim
      · exact ⟨x ▸ df,y' ▸ zf⟩
      · exact ⟨x' ▸ zf,y ▸ df⟩
      · exact (different (y'.trans y.symm)).elim
    have pair : f∈pairFaces M.diagram.center Finset.univ S.x S.y :=
      mem_pairFaces.mpr ⟨Finset.subset_univ _,both⟩
    rw [faces_of_edge S,Finset.mem_insert,Finset.mem_singleton] at pair
    exact no (pair.elim (fun e=>by simp [e]) (fun e=>by simp [e]))
  have other (x : Fin M.diagram.m) (hx : x∈f.val.erase d) : ∃ i : Fin 12,site M P hk i=x := by
    obtain ⟨xd,xf⟩:=Finset.mem_erase.mp hx
    apply vertex_of_shell M P hk (inside xf)
    by_contra ns
    exact xd (sole xf (Finset.mem_sdiff.mpr ⟨T.full ▸ inside xf,ns⟩))
  have remain : (f.val.erase d).card=2 := by rw [Finset.card_erase_of_mem df,f.card]
  obtain ⟨x,y,xy,eq⟩:=Finset.card_eq_two.mp remain
  have xm : x∈f.val.erase d := by rw [eq];simp
  have ym : y∈f.val.erase d := by rw [eq];simp
  obtain ⟨a,ax⟩:=other x xm
  obtain ⟨b,by'⟩:=other y ym
  have table : f.val={x,y,d} := f.eq_three_members xy (Finset.mem_erase.mp xm).1 (Finset.mem_erase.mp ym).1
    (Finset.mem_erase.mp xm).2 (Finset.mem_erase.mp ym).2 df
  have edge := Classification.NineShellEars.face_adjacent D f xy (Finset.mem_erase.mp xm).2 (Finset.mem_erase.mp ym).2
  have adj : VoronoiAdjacent M.diagram.center (site M P hk a) (site M P hk b) := by rwa [ax,by']
  have C : DiskCovering.N30.Lower.B17.Base16.B16.MotherChords.Measured M P := DiskCovering.N30.Lower.B17.Base16.B16.MotherChords.measured M P T hm hb
  have close := DiskCovering.N30.Lower.B17.Base16.B16.TwelveCaps.close M P hk (Or.inr (Or.inr rfl)) C adj
  have build {u v : Fin 12} (e : VoronoiAdjacent M.diagram.center (site M P hk u) (site M P hk v))
      (short : (v-u).val≤3) (shape : f.val={site M P hk u,site M P hk v,d}) :
      Nonempty (Reading M P hk S f) := by
    let k:=v-u
    have ends : u+k=v := by dsimp only [k];abel
    have lo : 1≤k.val := by
      by_contra! zero
      have h : k=0 := Fin.ext (by rw [Fin.val_zero]; omega)
      rw [h,add_zero] at ends
      exact e.1 (congrArg (site M P hk) ends)
    have lab : f.val={vertex M P hk u 0,vertex M P hk u k,d} := by simpa only [vertex,add_zero,ends] using shape
    have connects (j : Fin 12) (zf : site M P hk j∈f.val) :
        VoronoiAdjacent M.diagram.center d (site M P hk j) :=
      Classification.NineShellEars.face_adjacent D f (fun same=>notShell (same.symm ▸ site_mem M P hk j)) df zf
    refine ⟨⟨u,k,⟨lo,short⟩,d,de,lab,shell_active M P hk S de (connects u (by rw [shape];simp)),
      ends.symm ▸ shell_active M P hk S de (connects v (by rw [shape];simp)),?_⟩⟩
    intro j hj
    have mid:=(Finset.mem_filter.mp hj).2
    have atLeast : 2≤k.val := by omega
    have actual : VoronoiAdjacent M.diagram.center (vertex M P hk u 0) (vertex M P hk u k) := by
      simpa only [vertex,add_zero,ends] using e
    obtain ⟨⟨_,H⟩,_⟩:=C hk u k atLeast (by change 2*(v-u).val≤12;omega) actual
    intro hit
    apply (Finset.mem_filter.mp hit).2
    apply Finset.mem_sdiff.mpr
    refine ⟨P.vertex_mem _,?_⟩
    intro neighbors
    have xdeep : S.x∈deepSites M.diagram.center := by rw [S.deep];simp
    have ydeep : S.y∈deepSites M.diagram.center := by rw [S.deep];simp
    rcases Finset.mem_union.mp neighbors with h|h
    · exact H.no_spoke j hj S.x xdeep (mem_neighbors.mp h).symm
    · exact H.no_spoke j hj S.y ydeep (mem_neighbors.mp h).symm
  rcases close with h|h
  · exact build adj.symm h (by rw [ax,by',table,Finset.insert_comm y x])
  · exact build adj h (by rwa [ax,by'])

private theorem shell_dx {f : M.diagram.Face} (R : Reading M P hk S f) : R.deep∉shellSites M.diagram.center :=
  R.deep_eq.elim (fun e=>e.symm ▸ (deep_not_shell S).1) (fun e=>e.symm ▸ (deep_not_shell S).2)

theorem real {f : M.diagram.Face} (R : Reading M P hk S f) :
    VoronoiAdjacent M.diagram.center (vertex M P hk R.start 0) (vertex M P hk R.start R.gap) := by
  apply Classification.NineShellEars.face_adjacent D f ((vertex_inj M P hk R.start).ne ?_)
    (by rw [R.labels];simp) (by rw [R.labels];simp)
  intro eq
  have invalid : (0:Fin 12).val=R.gap.val := congrArg Fin.val eq
  have positive:=R.width.1
  change 0=R.gap.val at invalid
  omega

include T in
theorem starts_injective (hm : M.diagram.m=30) (hb : M.diagram.B=16) {f g : M.diagram.Face}
    (hf : f∈mixed M S) (hg : g∈mixed M S) (R : Reading M P hk S f) (V : Reading M P hk S g)
    (eq : R.start=V.start) : f=g := by
  classical
  have widths : R.gap=V.gap := by
    apply Fin.ext
    by_contra ne
    rcases lt_or_gt_of_ne ne with lt|gt
    · exact V.between R.gap (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by have := R.width.1;omega,lt⟩)
        (eq ▸ R.to_active)
    · exact R.between V.gap (Finset.mem_filter.mpr ⟨Finset.mem_univ _,by have := V.width.1;omega,gt⟩)
        (eq.symm ▸ V.to_active)
  let v:=vertex M P hk R.start
  let k:=R.gap
  let e:=edgeOfAdjacent (real M P hk S R)
  have F : f.val={v 0,v k,R.deep} := R.labels
  have G : g.val={v 0,v k,V.deep} := by simpa only [←eq,←widths] using V.labels
  have tf : touch f e := by change ({v 0,v k}:Finset _)⊆f.val;rw [F];simp
  have tg : touch g e := by change ({v 0,v k}:Finset _)⊆g.val;rw [G];simp
  have width : 1≤k.val ∧ k.val≤3 := R.width
  by_cases gap1 : k=1
  · let t:=R.start.cast hk.symm
    have start : v 0=P.vertex t := by simp only [v,vertex,add_zero,site,t]
    have last : v k=P.vertex (finRotate P.size t) := by
      rw [gap1]
      apply congrArg P.vertex
      apply Fin.ext
      simp only [t,DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val,Fin.val_cast,Fin.val_add,Fin.val_one,hk]
    have uniq:= pair_card_one_of_rim M.diagram.normalizedCover (DiskCovering.Geometry.UnitDiskVoronoi.VoronoiAnnulusLink.cycle_edge_mem P t)
    apply Finset.card_le_one.mp uniq.le
    · apply mem_pairFaces.mpr
      refine ⟨(Finset.mem_filter.mp (Finset.mem_sdiff.mp hf).1).2,?_,?_⟩
      · rw [←start,F];simp
      · rw [←last,F];simp
    · apply mem_pairFaces.mpr
      refine ⟨(Finset.mem_filter.mp (Finset.mem_sdiff.mp hg).1).2,?_,?_⟩
      · rw [←start,G];simp
      · rw [←last,G];simp
  · have lower : 2≤k.val := by
      by_contra! lo
      exact gap1 (Fin.ext (by change k.val=1;omega))
    obtain ⟨_,shape⟩:=DiskCovering.N30.Lower.B17.Base16.B16.MotherChords.measured M P T hm hb hk R.start k lower (by omega) (real M P hk S R)
    have ear : ∃ h : M.diagram.Face,touch h e ∧ h∈shellTriangles D := by
      have make {a b : Fin 12} (q : DiskCovering.N30.Lower.B17.Base16.B16.MotherChords.Face M P hk R.start 0 a b) (which : a=k ∨ b=k) :
          ∃ h : M.diagram.Face,touch h e ∧ h∈shellTriangles D := by
        let t : M.diagram.Face:=⟨{v 0,v a,v b},q⟩
        refine ⟨t,?_,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩⟩
        · change ({v 0,v k}:Finset _)⊆{v 0,v a,v b}
          rcases which with h|h <;> rw [←h] <;> simp
        · change ({v 0,v a,v b}:Finset _)⊆shellSites M.diagram.center
          exact Finset.insert_subset_iff.mpr ⟨site_mem M P hk _,Finset.insert_subset_iff.mpr
            ⟨site_mem M P hk _,Finset.singleton_subset_iff.mpr (site_mem M P hk _)⟩⟩
      rcases shape with ⟨two,q⟩|⟨three,pair⟩
      · exact make q (Or.inr (Fin.ext (by rw [show (2 : Fin 12).val = 2 from rfl]; exact two.symm)))
      · rcases pair with ⟨_,q⟩|⟨q,_⟩ <;> exact make q (Or.inr (Fin.ext (by rw [show (3 : Fin 12).val = 3 from rfl]; exact three.symm)))
    obtain ⟨h,th,SSS⟩:=ear
    by_contra ne
    have hit : h∈Finset.univ.filter (fun h : M.diagram.Face=>touch h e) := Finset.mem_filter.mpr ⟨Finset.mem_univ _,th⟩
    rw [two_touch D ne tf tg,Finset.mem_insert,Finset.mem_singleton] at hit
    have notShell {f : M.diagram.Face} (R : Reading M P hk S f) : f∉shellTriangles D := fun full=>
      shell_dx M P hk S R ((Finset.mem_filter.mp full).2 (by rw [R.labels];simp))
    exact hit.elim (fun e=>notShell R (e ▸ SSS)) (fun e=>notShell V (e ▸ SSS))

include T in
private theorem counts (H : DiskCovering.N30.Lower.B17.Base16.B16.TwelveCore.Physical M S) :
    (mixed M S).card+(shellTriangles D).card=12 ∧
      (active M P hk S).card+(shellTriangles D).card=12 := by
  let C:=faces M.diagram.center Q
  let E:=insert S.leftFace (insert S.rightFace (shellTriangles D))
  let A:=active M P hk S
  let v:=site M P hk
  have inj : Function.Injective v := fun i j e=>Fin.ext (by simpa only [Fin.val_cast] using congrArg Fin.val (P.vertex.injective e))
  have leftDeep : S.x∈S.leftFace.val := by rw [S.left_labels];simp
  have rightDeep : S.x∈S.rightFace.val := by rw [S.right_labels];simp
  have ns {f : M.diagram.Face} (x : S.x∈f.val) : f∉shellTriangles D := fun h=>(deep_not_shell S).1 ((Finset.mem_filter.mp h).2 x)
  have deep : S.x∈deepSites M.diagram.center := by rw [S.deep];simp
  have deepCore {f : M.diagram.Face} (x : S.x∈f.val) : f∈C :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,T.full.symm ▸ (core_iff D f).mp (at_deep D deep x)⟩
  have inc : E⊆C := by
    apply Finset.insert_subset (deepCore leftDeep)
    apply Finset.insert_subset (deepCore rightDeep)
    intro f h
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,T.full.symm ▸
      (((Finset.mem_filter.mp h).2).trans (fun _ z=>(Finset.mem_filter.mp z).1))⟩
  have amount:=Finset.card_sdiff_add_card_eq_card inc
  have ec : E.card=(shellTriangles D).card+2 := by
    simp only [E,Finset.card_insert_of_notMem (show S.leftFace∉insert S.rightFace (shellTriangles D) by
      simp only [Finset.mem_insert,not_or];exact ⟨S.distinct_faces,ns leftDeep⟩),
      Finset.card_insert_of_notMem (ns rightDeep)]
  have sz:=T.marked.shape.faces
  have total:=T.marked.shape.partition
  rw [←DiskCovering.N30.Lower.B16.Individual.RimFlux.count_eq D] at sz
  have dc : (deepSites M.diagram.center).card=2 := by rw [S.deep]; exact Finset.card_pair S.xy
  have fourteen : C.card=14 := by change C.card+P.size+2=_ at sz; omega
  change (mixed M S).card+E.card=C.card at amount
  have omitSet : (Finset.univ \ A).image v=inactiveShell S := by
    ext x
    constructor
    · rintro hx
      obtain ⟨i,hi,rfl⟩:=Finset.mem_image.mp hx
      by_contra no
      exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,no⟩)
    · intro hx
      obtain ⟨q,sh⟩:=Finset.mem_inter.mp (Finset.mem_sdiff.mp hx).1
      obtain ⟨i,e⟩:=vertex_of_shell M P hk q sh
      exact Finset.mem_image.mpr ⟨i,Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,fun activeI=>
        (Finset.mem_filter.mp activeI).2 (e.symm ▸ hx)⟩,e⟩
  have inactive:=congrArg Finset.card omitSet
  rw [Finset.card_image_of_injective _ inj,H.inactive] at inactive
  have sum:=Finset.card_sdiff_add_card_eq_card (Finset.subset_univ A)
  rw [inactive,Finset.card_univ,Fintype.card_fin] at sum
  change _ ∧ A.card+_=12
  omega

/-- The active shell gaps and the physical DSS faces are in bijection.
The source of every gap, its clockwise width and its true deep vertex
are read simultaneously from the original diagram. -/
structure Chart where
  row : (f : ↑(mixed M S))→Reading M P hk S f.val
  distinct : Function.Injective (fun f=>(row f).start)
  starts : Finset.univ.image (fun f=>(row f).start)=active M P hk S
  count : (mixed M S).card+(shellTriangles D).card=12

include T in
theorem chart (hm : M.diagram.m=30) (hb : M.diagram.B=16) (H : DiskCovering.N30.Lower.B17.Base16.B16.TwelveCore.Physical M S) :
    Nonempty (Chart M P hk S) := by
  let F:=mixed M S
  let row:=(fun f : ↑F=>Classical.choice (reading M P T hk S hm hb f.val f.prop))
  let startOf:=fun f : ↑F=>(row f).start
  have unique : Function.Injective startOf := fun f g e=>Subtype.ext
    (starts_injective M P T hk S hm hb f.prop g.prop (row f) (row g) e)
  have size := counts M P T hk S H
  refine ⟨⟨row,unique,?_,size.1⟩⟩
  apply Finset.eq_of_subset_of_card_le
  · intro i hi
    obtain ⟨f,_,rfl⟩:=Finset.mem_image.mp hi
    exact (row f).from_active
  · rw [Finset.card_image_of_injective _ unique,Finset.card_univ,Fintype.card_coe]
    change _≤(mixed M S).card
    omega

end
end DiskCovering.N30.Lower.B17.Base16.B16.TwelveIntervals
end
