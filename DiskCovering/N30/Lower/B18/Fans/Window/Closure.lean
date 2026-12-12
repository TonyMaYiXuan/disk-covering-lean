module

public import DiskCovering.N30.Lower.B18.Fans.Window.Physical
public import DiskCovering.N30.Lower.B18.Planar.Radial.Site

@[expose] public section
namespace DiskCovering.N30.Lower.B18.Fans.Window.B18Actual.FanClosure
open Root (radius)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.OwnerWindows DiskCovering.N30.Lower.B18.Fans.Window.B18Actual.FanMount DiskCovering.N30.Lower.B18.Fans.Window.B18Actual.FanArc Lenses.B18Actual.LensCells Exact.Root.IntegerDifferenceClosure

abbrev unit : Int := 1000000000
def get (M : Matrix) (a b : Fin 18) := matrixGet unit M a b
def start (fs : List (List Nat)) : Matrix :=
  let coarse:=Lenses.B18Actual.LensWindows.closed fs
  closeFrom 18 unit (matrixOfFn (fun i j : Fin 18=>
    let d:=1000*matrixGet Lenses.B18Actual.LensWindows.scale coarse i j
    if j=i+1 then min d (69966142-(if j < i then unit else 0)) else d))

def first (m : Mount) (r : Row) := if m.back then m.index r.span else m.index 0
def last (m : Mount) (r : Row) := if m.back then m.index 0 else m.index r.span
def turns (m : Mount) (r : Row) := last m r/18-first m r/18
def before (M : Matrix) (m : Mount) (r : Row) : ℚ :=
  (get M (residue (first m r)) (residue (last m r)):ℚ)/1000000000+(turns m r:ℚ)

def localEdge (M : Matrix) (m : Mount) (r : Row) := matrixOfFn (fun i j : Fin 18=>
  if i=residue (first m r) ∧ j=residue (last m r) then
    min (get M i j) (⌈r.lo*1000000000⌉-turns m r*unit) else get M i j)

structure Hint where
  index : Nat
  mount : Mount

def applyOne (G : List (Nat×Nat)) (M : Matrix) (k : Hint) :=
  match book[k.index]? with
  | none=>M
  | some r=>if r.lo<before M k.mount r ∧ before M k.mount r≤r.hi ∧ attached 18 G k.mount r=true then
      closeFrom 18 unit (localEdge M k.mount r) else M

def sequence (fs : List (List Nat)) (hints : List Hint) :=
  hints.foldl (applyOne (K9.Shell.B18Actual.NineSource.wireRows fs)) (start fs)

def out (M : Matrix) := matrixOfFn (fun i j : Fin 18=>⌈(get M i j:ℚ)/1000⌉)
def verify (fs : List (List Nat)) (hints : List Hint) (f : Planar.Radial.B18Actual.RadialSite.Four) :=
  Planar.Radial.B18Actual.RadialSite.checkAt fs (out (sequence fs hints)) f

noncomputable section
variable {n : Nat} {V : RadialStrictVoronoiCover n radius} {hb : V.B=18} {fs : List (List Nat)}

def Valid (x : Fin 18→ℝ) (M : Matrix):=∀i j,(x j-x i)*1000000000≤(get M i j:ℝ)

theorem floyd (x : Fin 18→ℝ) (M : Matrix) (ok : Valid x M) : Valid x (closeFrom 18 unit M) := by
  let theta (j : Nat) := x (Fin.ofNat 18 j)*1000000000
  have atIndex (i : Fin 18) : theta i.val=x i*1000000000:=by
    have h : Fin.ofNat 18 i.val=i:=Fin.ext (Nat.mod_eq_of_lt i.isLt)
    simp only [theta,h]
  have h:=closeFrom_sound (B:=18) unit M theta (fun i j=>by
    rw [atIndex,atIndex];have hi:=ok i j;dsimp only [get] at hi;linarith only [hi])
  intro i j
  specialize h i j
  rw [atIndex,atIndex] at h
  dsimp only [get]
  linarith only [h]

theorem base (F : Lenses.B18Actual.LensWindows.Frame V.rho fs) : Valid F.phase (start fs) := by
  apply floyd
  intro i j
  rw [get,matrixOfFn_get]
  have H:=Lenses.B18Actual.LensWindows.frame_bounds (V:=V) F i j
  have prior : (F.phase j-F.phase i)*1000000000≤
      ((1000*matrixGet Lenses.B18Actual.LensWindows.scale (Lenses.B18Actual.LensWindows.closed fs) i j:Int):ℝ):=by push_cast;linarith only [H]
  by_cases adj : j=i+1
  · rw [ite_eq_left adj,Int.cast_min]
    refine le_min prior ?_
    subst j
    have bound:=F.maximum i
    unfold Four.B18Actual.FourCircle.gaps Four.B18Actual.FourCircle.wrap at bound
    by_cases wrap : i+1 < i <;> simp [wrap,maxTurn,unit] at bound ⊢ <;> linarith only [bound]
  · simpa only [ite_eq_right adj] using prior

private theorem add_edge (x : Fin 18→ℝ) (M : Matrix) (ok : Valid x M)
    (m : Mount) (r : Row) (measured : x (residue (last m r))-x (residue (first m r))+(turns m r:ℝ)≤(r.lo:ℝ)) :
    Valid x (localEdge M m r) := by
  intro i j
  rw [get,localEdge,matrixOfFn_get]
  split
  next pair=>
    rcases pair with ⟨rfl,rfl⟩
    rw [Int.cast_min]
    refine le_min (ok _ _) ?_
    have hi : (r.lo:ℝ)*1000000000≤(⌈r.lo*1000000000⌉:ℝ):=by exact_mod_cast Int.le_ceil (r.lo*1000000000)
    push_cast
    linarith only [measured,hi]
  next=>exact ok i j

/-- Insert a directed upper bound proved on the same signed physical arc,
using the previous closed matrix for its upper endpoint. -/
theorem tighten (F : Lenses.B18Actual.LensWindows.Frame V.rho fs) (N : Network 18 (K9.Shell.B18Actual.NineSource.wireRows fs))
    (angles : ∀i,N.phase i=lifted F.phase i) (M : Matrix) (ok : Valid F.phase M) (m : Mount) (r : Row)
    (bound : before M m r≤r.hi)
    (improve : angle N m r.span-angle N m 0≤(r.hi:ℝ) → angle N m r.span-angle N m 0≤(r.lo:ℝ)) :
    Valid F.phase (closeFrom 18 unit (localEdge M m r)) := by
  have signed : angle N m r.span-angle N m 0=
      F.phase (residue (last m r))-F.phase (residue (first m r))+(turns m r:ℝ):=by
    cases back : m.back <;> simp only [angle,first,last,turns,back,Bool.false_eq_true,ite_true,ite_false,angles,lifted,Int.cast_sub] <;> ring
  have ub : angle N m r.span-angle N m 0≤(r.hi:ℝ):=by
    rw [signed]
    have b : (get M (residue (first m r)) (residue (last m r)):ℝ)/1000000000+
          (turns m r:ℝ)≤(r.hi:ℝ):=by
      simpa only [before,Rat.cast_add,Rat.cast_div,Rat.cast_intCast,Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr bound
    linarith only [b,ok (residue (first m r)) (residue (last m r))]
  have paid:=improve ub
  rw [signed] at paid
  exact floyd F.phase _ (add_edge _ M ok m r paid)

private theorem one (F : Lenses.B18Actual.LensWindows.Frame V.rho fs) (N : Network 18 (K9.Shell.B18Actual.NineSource.wireRows fs))
    (angles : ∀i,N.phase i=lifted F.phase i) (M : Matrix) (ok : Valid F.phase M) (k : Hint) :
    Valid F.phase (applyOne (K9.Shell.B18Actual.NineSource.wireRows fs) M k) := by
  cases found : book[k.index]? with
  | none=>simpa [applyOne,found] using ok
  | some r=>
    dsimp only [applyOne]
    rw [found]
    dsimp only
    by_cases valid : r.lo<before M k.mount r ∧ before M k.mount r≤r.hi ∧ attached 18 (K9.Shell.B18Actual.NineSource.wireRows fs) k.mount r=true
    · rw [ite_eq_left valid]
      obtain ⟨_,bound,fit⟩:=valid
      have member : r∈book:=List.mem_of_getElem? found
      exact tighten F N angles M ok k.mount r bound (DiskCovering.N30.Lower.B18.Fans.Window.B18Actual.FanMount.upper N k.mount r member fit)
    · rw [ite_eq_right valid]
      exact ok

theorem valid (F : Lenses.B18Actual.LensWindows.Frame V.rho fs) (N : Network 18 (K9.Shell.B18Actual.NineSource.wireRows fs))
    (common : ∀i,N.phase i=lifted F.phase i) (cfg : List Hint) : Valid F.phase (sequence fs cfg) := by
  have fol (ks : List Hint) (m : Matrix) (valid : Valid F.phase m) :
      Valid F.phase (ks.foldl (applyOne (K9.Shell.B18Actual.NineSource.wireRows fs)) m):=by
    induction ks generalizing m with
    | nil=>exact valid
    | cons k ks ih=>exact ih _ (one F N common m valid k)
  exact fol cfg _ (base F)

theorem excludes_frame (F : Lenses.B18Actual.LensWindows.Frame V.rho fs) (N : Network 18 (K9.Shell.B18Actual.NineSource.wireRows fs))
    (common : ∀i,N.phase i=lifted F.phase i) (cfg : List Hint) (f : Planar.Radial.B18Actual.RadialSite.Four)
    (paid : verify fs cfg f=true) : False := by
  let m:=sequence fs cfg
  have real : Valid F.phase m:=valid F N common cfg
  apply Planar.Radial.B18Actual.RadialSite.excludes_at F (out m) _ f paid
  intro i j
  rw [out,matrixOfFn_get]
  have hi : (get m i j:ℝ)/1000≤(⌈(get m i j:ℚ)/1000⌉:ℝ):=by exact_mod_cast Int.le_ceil ((get m i j:ℚ)/1000)
  linarith only [hi,real i j]

theorem excluded (T : K9.Shell.B18Actual.NineSource.Table V hb fs) (cfg : List Hint) (f : Planar.Radial.B18Actual.RadialSite.Four)
    (paid : verify fs cfg f=true) : False := by
  obtain ⟨F,N,_,common⟩:=DiskCovering.N30.Lower.B18.Fans.Window.B18Actual.FanMount.network T
  exact excludes_frame F N common cfg f paid

def negative (fs : List (List Nat)) (cfg : List Hint) :=
  let M:=sequence fs cfg
  (List.finRange 18).any fun i=>decide (get M i i<0)

theorem excludes_cycle (F : Lenses.B18Actual.LensWindows.Frame V.rho fs) (N : Network 18 (K9.Shell.B18Actual.NineSource.wireRows fs))
    (common : ∀i,N.phase i=lifted F.phase i) (cfg : List Hint) (bad : negative fs cfg=true) : False := by
  obtain ⟨i,_,h⟩:=List.any_eq_true.mp bad
  have here : (get (sequence fs cfg) i i:ℝ)<0:=by exact_mod_cast (of_decide_eq_true h : get (sequence fs cfg) i i<0)
  have positive:=valid F N common cfg i i
  linarith only [positive,here]

end
end DiskCovering.N30.Lower.B18.Fans.Window.B18Actual.FanClosure
