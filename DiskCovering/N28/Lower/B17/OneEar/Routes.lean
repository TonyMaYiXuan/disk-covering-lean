module

public import DiskCovering.N28.Lower.B17.OneEar.Checks
meta import DiskCovering.N28.Lower.B17.OneEar.Checks

@[expose] public section

namespace DiskCovering.N28.Lower.B17.OneEar.Core.Routes
open Root (upperRadius)
open K10.TenChart K10.TenBodies K10.TenOrientation DiskCovering.N28.Lower.Energy.Area.Network DiskCovering.N28.Lower.B17.OneEar.Core.Evidence DiskCovering.N28.Lower.B17.OneEar.Core.Checks
open Geometry.UnitDiskVoronoi DiskCovering.Energy.SupportCapacity.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.UnitDiskVoronoi.RadialBoundaryCycle Geometry.UnitDiskVoronoi.RadialBoundaryCycle Geometry.Radial.RadialNormalization
open Classification.ActualCentral B16.Classification.ActualCentral Geometry.CentralPatch.CentralRootBlock Geometry.CentralPatch.CentralBarrier Geometry.Rod.TwoLayerBoundaryCount Geometry.UnitDiskVoronoi.InteriorVoronoiDegree
open Classification.AnnularReading
open B16.LowDegree.DeepPayment (outerArea)
open Geometry.UnitDiskVoronoi.VoronoiStarArea (area)
open scoped BigOperators

/-- Zero denotes the two-ear budget. The other values count distinct genuine supporters. -/
def cap (mode : Nat) (moment : Bool):ℚ:=
  if mode=0 then 493/1000 else if moment then DiskCovering.N28.Lower.B17.OneEar.Moment.cutoff mode else 36/25
def location (b : Body) (f : Option Triple) (p : List (Fin 4)):Nat:=
  b.key*1000000+((f.map (fun t=>t.1.val+1)).getD 0)*65536+p.foldl (fun n i=>4*n+i.val) 1-1
def usable (b : Body) (J : Marks) (mode : Nat) (f : Option Triple) (p : List (Fin 4)) (s : Spec):Prop:=
  s.body.faces=b.faces ∧ s.J⊆J ∧ cap mode s.moment≤s.gap ∧ (mode=0 → s.moment=false) ∧
  (s.located=true → f=some s.face ∧ s.path=p)
instance (b J mode f p s):Decidable (usable b J mode f p s):=by unfold usable;infer_instance
def available (b : Body) (J : Marks) (mode : Nat) (f : Option Triple) (p : List (Fin 4)):Bool:=
  (buckets[location b f p]?.getD []).any fun idx=>items[idx]?.any (fun s=>decide (usable b J mode f p s.spec))
def leaf (b : Body) (J : Marks) (mode : Nat) (f : Triple) (p : List (Fin 4)):Nat→Bool
 | 0=>available b J mode (some f) p
 | n+1=>available b J mode (some f) p || (List.finRange 4).all (fun i=>leaf b J mode f (p++[i]) n)
def start (b : Body) (J : Marks) (mode : Nat):Bool:=
  available b J mode none [] || b.faces.all (fun t=>t.2.2 != 10 || leaf b J mode t [] 6)
def qualifies (n : Nat) (J : Marks):Prop:=
  (n=0 ∧ J=∅) ∨ (6≤n ∧ n≤10 ∧ J.card=10-n)
instance (n J):Decidable (qualifies n J):=by unfold qualifies;infer_instance
def decodeSet (m : Nat):Marks:=Finset.univ.filter (fun i=>m.testBit i.val)
def maskOf (J : Marks):Nat:=∑ i∈J,2^i.val
private theorem masks : ∀J : Marks,maskOf J<1024 ∧ decodeSet (maskOf J)=J:=by native_decide
/-- Exactly the original two-ear case and the 386 one-ear equalities on at
most four repeated supports. The set of admissible masks is shared by every body. -/
def states : List (Nat × Marks) :=
  (0,∅) :: (List.range 1024).filterMap fun mask =>
    let J:=decodeSet mask
    if J.card≤4 then some (10-J.card,J) else none

private theorem state_mem {n : Nat} {J : Marks} (h : qualifies n J) : (n,J) ∈ states := by
  rcases h with ⟨rfl,rfl⟩ | ⟨lo,hi,card⟩
  · exact List.mem_cons_self
  · apply List.mem_cons_of_mem
    apply List.mem_filterMap.mpr
    refine ⟨maskOf J,List.mem_range.mpr (masks J).1,?_⟩
    have small : J.card≤4:=by omega
    have mode : 10-J.card=n:=by omega
    simp [(masks J).2,small,mode]

def cover (b : Body):Bool:=states.all (fun state=>start b state.2 state.1)

private theorem source {b J n f p} (ok:available b J n f p=true) :
    ∃ s,TrueRow s ∧ usable b J n f p s.spec:=by
  obtain ⟨i,_,h⟩:=List.any_eq_true.mp ok
  cases get:items[i]? with
  | none=>simp [get] at h
  | some s=>exact ⟨s,genuine get,of_decide_eq_true (by simpa only [get,Option.any_some] using h)⟩

noncomputable section
open scoped Classical
variable {d : Fin 28→Point} {σ : ℝ} {C : BoundaryCycle d} {A : Frame d σ C} (M : Model A) (F : Origin M)
def At (s : Spec):Prop:=s.located=true → s.face=F.triangle ∧ K10.TenGrid.Contains (mesh s.path) F.cell.u F.cell.v
def Chosen (J : Marks) (n : Nat):Prop:=∃i,TrueRow i ∧ usable M.body J n (if i.spec.located then some F.triangle else none) i.spec.path i.spec ∧ At M F i.spec

private theorem chosen {J n f p} (ok : available M.body J n f p=true)
    (atF : ∀ t,f=some t → t=F.triangle ∧ K10.TenGrid.Contains (mesh p) F.cell.u F.cell.v) : Chosen M F J n:=by
  obtain ⟨i,truth,same,joins,gap,mom,pos⟩:=source ok
  refine ⟨i,truth,⟨same,joins,gap,mom,?_⟩,?_⟩
  · intro isLoc
    obtain ⟨eq,rfl⟩:=pos isLoc
    simp [isLoc,(atF _ eq).1]
  · intro isLoc
    obtain ⟨eq,rfl⟩:=pos isLoc
    exact atF _ eq

private theorem descent (J : Marks) (n : Nat) (depth : Nat) (p : List (Fin 4))
    (inside : K10.TenGrid.Contains (mesh p) F.cell.u F.cell.v)
    (ok : leaf M.body J n F.triangle p depth=true):Chosen M F J n:=by
  induction depth generalizing p with
  | zero=>exact chosen M F ok (fun t eq=>⟨(Option.some.inj eq).symm,inside⟩)
  | succ m ih=>
    rcases Bool.or_eq_true_iff.mp ok with found|sub
    · exact chosen M F found (fun t eq=>⟨(Option.some.inj eq).symm,inside⟩)
    · obtain ⟨q,hit⟩:=contains_child M F p inside
      exact ih _ hit (List.all_eq_true.mp sub q (List.mem_finRange _))

theorem locate (J : Marks) (n : Nat) (ok: start M.body J n=true):Chosen M F J n:=by
  rcases Bool.or_eq_true_iff.mp ok with base|list
  · exact chosen M F base (fun _ h=>by cases h)
  · have v:=List.all_eq_true.mp list F.triangle F.member
    have yes:leaf M.body J n F.triangle [] 6=true:=by simpa [F.deep] using v
    exact descent M F J n 6 [] (K10.TenGrid.start F.cell) yes

theorem applicable {n : Nat} {J : Marks} (_bound:n<11) (real:qualifies n J) (listed:cover M.body=true):
    Chosen M F J n:=by
  have h:=List.all_eq_true.mp listed (n,J) (state_mem real)
  exact locate M F J n h

theorem reject_at {J n} (hn : NormalizedCover d upperRadius) (joined:Equal M J) (hit:Chosen M F J n)
    (plain : (20*Geometry.UnitDiskVoronoi.VoronoiStarArea.A-(cap n false:ℝ))*upperRadius^2<outerArea A+∑ i,area (A.rim.outsideFace i))
    (adjust : n≠0 → ∀K⊆J,K.card≤4 →
      DiskCovering.N28.Lower.Energy.Area.Network.area (arcList M.body K) (points M K)+(3/50)*((moments K).map (score (points M K))).sum≤
      ((cap n true-20*floorA+(3/50)*subcap K:ℚ):ℝ)*upperRadius^2) : False:=by
  obtain ⟨i, truth, use, inside⟩ := hit
  obtain ⟨r, gram, verified, _⟩ := truth
  obtain ⟨same, sub, cost, mode, _⟩ := use
  have shape:=of_decide_eq_true (Bool.and_eq_true_iff.mp verified).2
  have eqs:Equal M i.spec.J:=fun j hj=>joined j (sub hj)
  apply reject M i.spec r gram verified F hn same eqs inside
  · intro h
    have base:=ordinary M i.spec.J shape.1 eqs (cap n false) plain
    rw [h] at cost
    exact base.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast sub_le_sub_right cost (20*floorA)) (sq_nonneg _))
  · intro h
    have neq:n≠0:=fun e=>Bool.noConfusion ((mode e).symm.trans h)
    have base:=adjust neq _ sub shape.1
    rw [h] at cost
    apply base.trans (mul_le_mul_of_nonneg_right _ (sq_nonneg _))
    exact (Rat.cast_le (K := ℝ)).2 (by linarith only [cost])
end
end DiskCovering.N28.Lower.B17.OneEar.Core.Routes
