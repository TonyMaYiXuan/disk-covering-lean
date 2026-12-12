module

public import DiskCovering.N30.Lower.B17.Base16.Geometry166
public import DiskCovering.N30.Lower.B17.Base16.OriginalText

@[expose] public section
section
namespace DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole
open Root (radius)
open DiskCovering.N30.Lower.B16.LongCells (MinimumCell)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.ShortSeparator Classification.ShortCaps Classification.MinimumWeights Classification.FaceStressModel B15.PositiveCells
open DiskCovering.N30.Lower.B17.Base16.B16.LongCells.Double Double.Source DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation
open scoped Classical BigOperators Fin.NatCast Fin.CommRing
noncomputable section
variable {n : ℕ} {D : RadialStrictVoronoiCover n radius} {a : Fin D.B} {x : Fin D.m}
variable (R : Ring D a x) (rev : Bool) (hb : D.B=16)
local notation "W" => digits R rev
local notation "oi" => SixRing.Bank.ownerIndex (a:=a) rev hb
local notation "pi₀" => SixRing.Bank.pinIndex (a:=a) rev hb

theorem cast_mod (n : ℕ) : ((n%16:ℕ):Fin 16)=(n:Fin 16):=Fin.ext (by simp)

theorem part (i j : ℕ) (hi : i<R.K) (hj : j<W[i]!) :
    let s:=index R rev i
    let k:=SixRing.Bank.walkIndex rev (R.count s) j
    let l:=path D (R.base s) k
    let t:Fin 16:=((startAt W i+j:ℕ):Fin 16)
    k<R.count s ∧ oi t=(if rev then D.boundary.next l else l) ∧
      oi (t+1)=(if rev then l else D.boundary.next l) ∧ pi₀ (t+1)=l:=by
  let s:=index R rev i
  let g:=R.count s
  have room : j<g:=by simpa only [slot_eq R rev hi] using hj
  have beginAt:=begin_phase R rev hb hi.le
  have adv:=shift R hb (index R rev i)
  have cast_next (k : ℕ) : Fin.cast hb (D.boundary.next (path D (R.base (index R rev i)) k))=
      Fin.cast hb (R.base (index R rev i))+(k:Fin 16)+1:=by
    rw [←path_step,SixRing.Bank.owner_phase,Nat.cast_add,Nat.cast_one,add_assoc]
  let inj : Function.Injective (Fin.cast hb):=(finCongr hb).injective
  cases rev
  · change j<g ∧ _;refine ⟨room,?_,?_,?_⟩
    all_goals apply inj
    all_goals simp only [SixRing.Bank.ownerIndex,SixRing.Bank.pinIndex,Bool.false_eq_true,SixRing.Bank.walkIndex,
      Fin.cast_cast,Fin.cast_eq_self,Nat.cast_add,cast_next,SixRing.Bank.owner_phase,beginAt,signedStart,↓reduceIte]
    all_goals ring
  · let k:=g-1-j
    have eq : k+j+1=g:=by dsimp [k];omega
    have pay : (k:Fin 16)+(j:Fin 16)+1=(g:Fin 16):=by simpa only [Nat.cast_add,Nat.cast_one] using congrArg (fun t:ℕ=>(t:Fin 16)) eq
    change k<g ∧ _
    refine ⟨by omega,?_,?_,?_⟩
    all_goals apply inj
    all_goals simp only [SixRing.Bank.ownerIndex,SixRing.Bank.pinIndex,SixRing.Bank.walkIndex,
      Fin.cast_cast,Fin.cast_eq_self,Nat.cast_add,cast_next,SixRing.Bank.owner_phase,beginAt,signedStart,↓reduceIte,adv]
    all_goals dsimp only [s,g,k] at pay ⊢
    all_goals first | linear_combination pay | linear_combination -pay

theorem end_owner {j : ℕ} (hi : j<R.K) : oi (finishAt W j:Fin 16)=
    (if rev then R.base (index R rev j) else R.base (following R (index R rev j))):=by
  apply (finCongr hb).injective
  change Fin.cast hb (oi (finishAt W j:Fin 16))=Fin.cast hb (if rev then R.base (index R rev j) else R.base (following R (index R rev j)))
  rw [SixRing.Bank.ownerIndex,Fin.cast_cast,Fin.cast_eq_self]
  dsimp only [finishAt]
  rw [cast_mod,Nat.cast_add,slot_eq R rev hi,begin_phase R rev hb hi.le]
  cases rev <;> simp only [signedStart,Bool.false_eq_true,ite_true,ite_false,shift] <;> ring

def witnessFace (j : ℕ) := tipFace R (if rev then index R rev (j+1) else index R rev j)

theorem sso_mark {j : ℕ} (hi : j<R.K) :
    Mark D rev (witnessFace R rev j) (R.shell (index R rev j)) (D.boundary.owner (oi (finishAt W j:Fin 16)))
      (R.shell (index R rev (j+1))):=by
  rw [end_owner R rev hb hi]
  have adj:=iterates R rev j
  cases rev
  · change index R false (j+1)=following R (index R false j) at adj
    rw [adj];exact (flank R (index R false j)).1
  · change following R (index R true (j+1))=index R true j at adj
    let h:=(flank R (index R true (j+1))).2
    change Mark D true (tipFace R (index R true (j+1))) _ _ _
    rw [←adj]
    exact ⟨h.side,h.third,h.cb,h.ca⟩

variable {ρ : ℝ} (M : StrictModel ρ) {w : Leg (Classification.MinimumStress.original M).val→ℝ}
variable (C : MinimumCell M w) {B : Bridge (Classification.MinimumStress.original M).val ((Classification.MinimumStress.original M).val.boundary.next C.first)
  (path (Classification.MinimumStress.original M).val ((Classification.MinimumStress.original M).val.boundary.next C.first) 3)}
variable (L : Ring (Classification.MinimumStress.original M).val ((Classification.MinimumStress.original M).val.boundary.next C.first) B.middle)
variable (b16 : (Classification.MinimumStress.original M).val.B=16) (dir : Bool)
local notation "word₀" => digits L dir
local notation "siteAt₀" => SixRing.Bank.outerSite M C b16 dir
local notation "pinAt₀" => SixRing.Bank.outerPin M C b16 dir

theorem cap_rod (loads : ∀u : RunPort L,u.1≠L.mark → loadedPort M L u) (i j : ℕ) (hi : i<L.K)
    (outside : i≠4) (hj : j<word₀[i]!) :
    let e:Fin 16:=((startAt word₀ i+j:ℕ):Fin 16)
    sqDist (placed M dir (L.shell (index L dir i)))
      (SixRing.Bank.other (placed M dir (siteAt₀ e)) (placed M dir (siteAt₀ (e+1))) (pinAt₀ (e+1)))≤(optimalRadius M.count)^2:=by
  let s:=index L dir i
  let k:=SixRing.Bank.walkIndex dir (L.count s) j
  let p:=path (Classification.MinimumStress.original M).val (L.base s) k
  obtain ⟨room,left,right,hook⟩:=part L dir b16 i j hi hj
  let u : RunPort L:=⟨s,⟨k,room⟩⟩
  have paid:=(loads u (off_mark L dir hi outside)).2.2
  let a:=originalCenter M ((((Classification.MinimumStress.original M).val).boundary.owner) p)
  let b:=originalCenter M ((((Classification.MinimumStress.original M).val).boundary.owner) ((((Classification.MinimumStress.original M).val).boundary.next) p))
  let z:=originalPin M p
  change sqDist (originalCenter M (L.shell s)) (SixRing.Bank.other a b z)≤_ at paid
  dsimp only
  simp only [SixRing.Bank.outerSite,SixRing.Bank.outerPin,placed,left,right,hook]
  have comm (q t y : Point) : SixRing.Bank.other t q y=SixRing.Bank.other q t y:=by
    dsimp [SixRing.Bank.other];apply Prod.ext <;> ring
  cases dir
  · exact paid
  · change sqDist (reflect true (originalCenter M (L.shell s))) (SixRing.Bank.other (reflect true b) (reflect true a) (reflect true z))≤_
    rw [show SixRing.Bank.other (reflect true b) (reflect true a) (reflect true z)=reflect true (SixRing.Bank.other b a z) from
      (reflect_mirror true b a z).symm,reflect_dist,comm a b z]
    exact paid

end
end DiskCovering.N30.Lower.B17.Base16.B16.LongCells.SixPlain.Strips.Whole
end

section
namespace DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Whole
open DiskCovering.Geometry.Rod (orient)
open DiskCovering.N30.Lower.Classification DiskCovering.N30.Lower.B16.Individual.Classification Classification.B17Profile.Outer.SeventeenProfile Classification.EighteenFan.OuterPairs
open Classification.ShortSeparator Classification.ShortCaps Classification.MinimumStress Classification.MinimumWeights
open Classification.FaceStressModel B15.PositiveCells DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open B15.PositiveCells.ShellFan DiskCovering.N30.Lower.B17.Base16.B16.OriginalRuns DiskCovering.N30.Lower.B17.Base16.B16.OneEarTriple DiskCovering.N30.Lower.B17.Base16.B16.LongCells DiskCovering.N30.Lower.B16.LongCells LongCells.Double LongCells.Double.Source Leaf.Price DiskCovering.N30.Lower.B16.Leaf.Price
open scoped Classical Fin.NatCast Fin.CommRing
noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ)
variable (P : Data M.diagram.center (originalBlock M.root)) (T : DiskCovering.N30.Lower.B17.Base16.B16.OriginalTrace.Trace M P)
variable (Z : DiskCovering.N30.Lower.B17.Base16.B16.OneEarSource.Source M P T.full)
local instance : NeZero P.size:=⟨by have:=P.size_ge_three;omega⟩

theorem rootRows {w : Leg ((original M).val)→ℝ} (hg : (((original M).val).B)=16) (S : DiskCovering.N30.Lower.B16.LongCells.ReactionSum.Gaps M w) (A : Anchors M w)
    (empty : originalRuns M w=∅) (few : ears M.diagram≤1) (rev : Bool) :
    DiskCovering.N30.Lower.B17.Base16.B16.OneEar.TightTriple.RootRows M P T.full Z (originalChart M P T Z hg rev) := by
  let x:=originalChart M P T Z hg rev
  let z:=DiskCovering.N30.Lower.B17.Base16.B16.OneEar.TightTriple.chart M P T.full Z hg Z.root rev
  have base:=DiskCovering.N30.Lower.B17.Base16.B16.OneEar.TightTriple.root_paid M P T.full Z hg S A empty few Z.root rev
  have same (v : Site) (h : v.val≤33) : x v=z v := by
    by_cases before : v.val<32
    · simp only [x,z,originalChart,DiskCovering.N30.Lower.B17.Base16.B16.OneEar.TightTriple.chart,circleChart,dite_eq_left before]
    by_cases wit : v.val=32
    · simp [x,z,originalChart,DiskCovering.N30.Lower.B17.Base16.B16.OneEar.TightTriple.chart,circleChart,coordinates,DiskCovering.N30.Lower.B17.Base16.B16.OneEar.TightTriple.interior,wit]
    · have atShell : v.val=33:=by omega
      have zero : DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Walk.receiver M P T.full Z rev 0=Z.root := by
        cases rev <;> simp [DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Walk.receiver,Nat.cast_zero,sub_zero]
      simp [x,z,originalChart,DiskCovering.N30.Lower.B17.Base16.B16.OneEar.TightTriple.chart,circleChart,coordinates,DiskCovering.N30.Lower.B17.Base16.B16.OneEar.TightTriple.interior,vertex,zero,atShell]
  have nm (j : ℕ) (h : j≤33) : x (node j)=z (node j):=same _ (by change j%96≤33;rw [Nat.mod_eq_of_lt (by omega)];exact h)
  have oa (j : ℕ) (h : j≤2) : x (own j)=z (own j):=same _ (by change (16+j%16)%96≤33;omega)
  have pa (j : ℕ) (h : j≤2) : x (pin j)=z (pin j):=same _ (by change (j%16)%96≤33;omega)
  refine ⟨⟨?_,?_⟩,?_,?_,?_⟩
  · change 4*orient (x (node 16)) (x (node 17)) (x (node 18))=_
    rw [nm 16 (by decide),nm 17 (by decide),nm 18 (by decide)];exact base.amounts.cap
  · change 4*orient (x (node 16)) (x (node 18)) (x (node 33))=_
    rw [nm 16 (by decide),nm 18 (by decide),nm 33 (by decide)];exact base.amounts.root
  · intro j hj
    change j∈[16,18,33] at hj
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
    change sqDist (x (node 32)) (x (node j))≤_
    rw [nm 32 (by decide),nm j (by rcases hj with e|e|e <;> omega)]
    apply base.root
    simpa [corners] using hj
  · change DiskCovering.N30.Lower.B17.Base16.B16.OneEar.TightTriple.Mirror M (x (own 2)) (x (own 0)) (x (own 1)) (x (pin 1))
    rw [oa 2 (by decide),oa 0 (by decide),oa 1 (by decide),pa 1 (by decide)];exact base.first
  · change DiskCovering.N30.Lower.B17.Base16.B16.OneEar.TightTriple.Mirror M (x (own 0)) (x (own 1)) (x (own 2)) (x (pin 2))
    rw [oa 0 (by decide),oa 1 (by decide),oa 2 (by decide),pa 2 (by decide)];exact base.second

theorem extraAddress (hb : M.diagram.B=16) (few : ears M.diagram≤1) {branch : Bool} (gauge : DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Walk.Reading M P T Z branch)
    (extra : width M P T.full Z.root-1=1) :
    ∃ j : Fin (width M P T.full Z.root),j≠Z.seam ∧
      let rev:=gauge.reflected
      let t:=left M P T.full Z.root j
      (2:Fin 16)=axis M P T Z hb rev (if rev then N M.diagram t else t) ∧
      (3:Fin 16)=axis M P T Z hb rev (if rev then t else N M.diagram t) ∧
      (3:Fin 16)=(if rev then axis M P T Z hb rev t else axis M P T Z hb rev t+1) := by
  let rev:=gauge.reflected
  have widthTwo : width M P T.full Z.root=2:=by omega
  let j : Fin (width M P T.full Z.root):=⟨if rev then 0 else 1,by cases rev <;> simp [widthTwo]⟩
  have l:=gauge.leftEmpty
  have room:=Z.seam.isLt
  have opposite : j≠Z.seam := by
    intro eq
    have val:=congrArg Fin.val eq
    cases dir : gauge.reflected <;> simp only [j,rev,dir,Bool.false_eq_true,ite_true,ite_false] at val l <;> omega
  let t:=left M P T.full Z.root j
  have origin:=(DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Walk.positions M P T.full Z hb few).anchor
  have seam:=LongCells.SixRing.Bank.owner_phase hb (first M P Z.root) Z.seam.val
  rw [←origin] at seam
  have actual:=serial_at M P T.full few Z.root j.val j.isLt.le
  change t=path M.diagram (first M P Z.root) _ at actual
  rw [DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Walk.local_offset M P T.full Z _ _ j.isLt.le] at actual
  have leftOwner:=LongCells.SixRing.Bank.owner_phase hb (first M P Z.root)
    (j.val+(if Z.root=Z.root ∧ Z.seam.val<j.val then 1 else 0))
  rw [←actual] at leftOwner
  have nextOwner:=LongCells.SixRing.Bank.owner_phase hb t 1
  rw [show path M.diagram t 1=N M.diagram t from path_step M.diagram t 0,Nat.cast_one] at nextOwner
  refine ⟨j,opposite,?_,?_,?_⟩
  all_goals
    cases dir : gauge.reflected
    · have z : Z.seam.val=0:=by simpa only [dir,Bool.false_eq_true,ite_false] using l
      simp only [t,j,rev,dir,Bool.false_eq_true,ite_false,axis,z,zero_lt_one,true_and,ite_true,Nat.cast_zero,add_zero,
        Nat.cast_add,Nat.cast_one] at leftOwner nextOwner seam ⊢
      rw [seam];simp only [nextOwner,leftOwner];ring
    · have z : Z.seam.val=1:=by simp only [dir,ite_true,extra] at l;omega
      simp only [t,j,rev,dir,ite_true,axis,z,not_lt_of_ge (by decide : (0:ℕ)≤1),
        true_and,ite_false,Nat.cast_one,Nat.cast_zero,add_zero] at leftOwner nextOwner seam ⊢
      rw [seam];simp only [nextOwner,leftOwner];ring

theorem rootExtra (hb : M.diagram.B=16) (hg : (((original M).val).B)=16) (few : ears M.diagram≤1) (R : DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Walk.Paid M P T.full Z hg)
    {branch : Bool} (gauge : DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Walk.Reading M P T Z branch) (extra : width M P T.full Z.root-1=1) :
    ∃ j : Fin (width M P T.full Z.root),j≠Z.seam ∧
      SooBill M (originalChart M P T Z hg gauge.reflected) 33 2 (originalFace M (atom M P T.full Z.root j)) := by

  let rev:=gauge.reflected
  obtain ⟨j,opposite,lo,hi,pin⟩:=extraAddress M P T Z hb few gauge extra
  have paid:=R.normal ⟨Z.root,j⟩ (fun same=>opposite (Fin.ext (congrArg (fun p : Port M P T.full=>p.2.val) same)))
  have sh0:=shellAt M P T Z hg rev ⟨0,by have:=P.size_ge_three;omega⟩
  have receiver : originalChart M P T Z hg rev (node 33)=placed M rev (originalSite M (P.vertex Z.root)) := by
    cases dir : gauge.reflected <;> simpa [rev,dir,shell,vertex,DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Walk.receiver,Nat.cast_zero,sub_zero] using sh0
  exact ⟨j,opposite,front M P T Z hb hg rev Z.root j paid 2 33 _ rfl receiver lo hi pin⟩

end
end DiskCovering.N30.Lower.B17.Base16.B16.OneEar.Whole
end
