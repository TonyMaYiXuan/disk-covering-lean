module

public import DiskCovering.N30.Lower.B18.K10.Marked.Offers
public import DiskCovering.N30.Lower.B18.K10.Marked.Family
meta import DiskCovering.N30.Lower.B18.K10.Marked.Offers
meta import DiskCovering.N30.Lower.B18.K10.Marked.Family

@[expose] public section
namespace DiskCovering.N30.Lower.B18.K10.Marked.B18Actual.TenMarkedClosure
open DiskCovering.N30.Lower.B18.K10.B18Actual.TenOuter Stars.B18Actual.TenStarGeometry DiskCovering.N30.Lower.B18.K10.Marked.B18Actual.TenMarkedWords

def double (C : Finset Tile) (p : Profile) := p.tail.any (fun (w,i,k)=>Caps.Double.B18Actual.TenCapDouble.blocked C ⟨w,some (i,k)⟩)
def accepted {C : Finset Tile} (b : Nat) (inc : Fin 10→Nat) (rows : List (DiskCovering.N30.Lower.B18.K10.Marked.B18Actual.TenMarkedOffers.Line C))
    (small wide : Fin 10→Bool) (p : Profile) :=
  decide (Degrees.B18Actual.TenDegreeData.limit 2 b≤(p.score:Int)) || p.zeros.any (fun i=>inc i<3) ||
    DiskCovering.N30.Lower.B18.K10.Marked.B18Actual.TenMarkedOffers.scalar b rows p || (match p.zeros with
      | [s]=>(p.narrow && small s) || (p.broad && wide s) | _=>false) || double C p

def families (b : Nat) (states : List Profile) (c : DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.Code) :=
  let C:=DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center c
  if DiskCovering.N30.Lower.B18.K10.B18Actual.TenRootChoice.canonical C then
    let rows:=((DiskCovering.N30.Lower.B18.K10.Marked.B18Actual.TenMarkedOffers.offers C b).run {}).1
    let inc:=Vector.ofFn (Degrees.B18Actual.TenPrefixDegree.inner C)
    let home:=DiskCovering.N30.Lower.B18.K10.Marked.B18Actual.TenMarkedFamily.table b C false
    let long:=DiskCovering.N30.Lower.B18.K10.Marked.B18Actual.TenMarkedFamily.table b C true
    states.all (accepted b inc.get rows home.get long.get)
  else true
def states := gather 10 18 []
def all (b : Nat) := (DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.choices 2 b).checkAll (families b states)

def allListM (b : Nat) (st : List Profile) :
    List DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.Code →
    DiskCovering.N30.Lower.B18.K10.B18Actual.TenFareCache.Book → Bool
  | [], _ => true
  | c :: cs, book =>
    let C := DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center c
    if DiskCovering.N30.Lower.B18.K10.B18Actual.TenRootChoice.canonical C then
      let res := (DiskCovering.N30.Lower.B18.K10.Marked.B18Actual.TenMarkedOffers.offers C b).run book
      let inc := Vector.ofFn (Degrees.B18Actual.TenPrefixDegree.inner C)
      let home := DiskCovering.N30.Lower.B18.K10.Marked.B18Actual.TenMarkedFamily.table b C false
      let long := DiskCovering.N30.Lower.B18.K10.Marked.B18Actual.TenMarkedFamily.table b C true
      if st.all (accepted b inc.get res.1 home.get long.get) then allListM b st cs res.2 else false
    else allListM b st cs book

private theorem allListM_sound (b : Nat) (st : List Profile) :
    ∀ (cs : List DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.Code)
      (book : DiskCovering.N30.Lower.B18.K10.B18Actual.TenFareCache.Book),
      allListM b st cs book = true →
      ∀ c ∈ cs, DiskCovering.N30.Lower.B18.K10.B18Actual.TenRootChoice.canonical (DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center c) = true →
        ∃ rows : List (DiskCovering.N30.Lower.B18.K10.Marked.B18Actual.TenMarkedOffers.Line (DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center c)),
          st.all (accepted b (Vector.ofFn (Degrees.B18Actual.TenPrefixDegree.inner (DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center c))).get
            rows (DiskCovering.N30.Lower.B18.K10.Marked.B18Actual.TenMarkedFamily.table b (DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center c) false).get
            (DiskCovering.N30.Lower.B18.K10.Marked.B18Actual.TenMarkedFamily.table b (DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center c) true).get) = true
  | [], _, _, _, hc, _ => by simp at hc
  | a :: cs, book, hrun, c, hc, hcan => by
    unfold allListM at hrun
    dsimp only at hrun
    by_cases ha : DiskCovering.N30.Lower.B18.K10.B18Actual.TenRootChoice.canonical (DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center a) = true
    · rw [ite_eq_left ha] at hrun
      by_cases hok : st.all (accepted b
          (Vector.ofFn (Degrees.B18Actual.TenPrefixDegree.inner (DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center a))).get
          ((DiskCovering.N30.Lower.B18.K10.Marked.B18Actual.TenMarkedOffers.offers (DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center a) b).run book).1
          (DiskCovering.N30.Lower.B18.K10.Marked.B18Actual.TenMarkedFamily.table b (DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center a) false).get
          (DiskCovering.N30.Lower.B18.K10.Marked.B18Actual.TenMarkedFamily.table b (DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center a) true).get) = true
      · rw [ite_eq_left hok] at hrun
        rcases List.mem_cons.mp hc with rfl | htail
        · exact ⟨_, hok⟩
        · exact allListM_sound b st cs _ hrun c htail hcan
      · rw [ite_eq_right hok] at hrun
        exact False.elim (Bool.false_ne_true hrun)
    · rw [ite_eq_right ha] at hrun
      rcases List.mem_cons.mp hc with rfl | htail
      · exact False.elim (ha hcan)
      · exact allListM_sound b st cs book hrun c htail hcan

def allFast (b : Nat) : Bool :=
  allListM b states (DiskCovering.N30.Lower.B18.K10.B18Actual.TenFareCache.choiceList 2 b) {}

set_option maxRecDepth 500000 in
theorem completeFast (b : Fin 2) : allFast (3+b.val)=true:=by revert b; native_decide

theorem double_false (C : Finset Tile) (r : Fans.B18Actual.FanChart.Ring) (actual : Caps.Double.B18Actual.TenCapDouble.blocked C r=false) :
    double C (describe r)=false:=by
  rcases r with ⟨p,t⟩
  cases t with
  | none=>simp [double,describe]
  | some tag=>
    obtain ⟨i,j⟩:=tag
    unfold double describe
    dsimp only
    split <;> simp [actual]

noncomputable section
open DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Radial.UnitDiskVoronoi DiskCovering.Geometry.Basic.UnitDiskVoronoi DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.SeventeenProfile Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Marked.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralBarrier DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
variable {ρ : ℝ} (M : StrictModel ρ) (T : DiskCovering.N30.Lower.B18.K10.B18Actual.TenNecessary.Remaining M) (hb : M.diagram.B=18)
local notation "D" => M.diagram
local notation "W" => originalWord M T.P T.ten T.whole
local notation "R" => Planar.B18Actual.MeasuredRing.measured W T.tag
local notation "P" => describe R

include hb in
theorem member (hm : M.diagram.m=30) (one : ears D=1) (s : Fin 10) (zero : ((originalWord M T.P T.ten T.whole).width) s=0)
    (four : ∀i,steps W i≠4) : P∈states:=by
  obtain ⟨len,mass,small⟩:=Planar.B18Actual.MeasuredRing.budget M T.P T.ten T.whole hb hm T.ears_max T.tag
  have limited (d : Nat) (h:d∈((Planar.B18Actual.MeasuredRing.measured (originalWord M T.P T.ten T.whole) T.tag).steps)) : d≤3:=by
    have low:=small d h
    obtain ⟨j,eq⟩:=List.mem_ofFn.mp h
    have cap:=four j
    omega
  have has:0∈((Planar.B18Actual.MeasuredRing.measured (originalWord M T.P T.ten T.whole) T.tag).steps):=by
    apply List.mem_ofFn.mpr
    exact ⟨s,by simp [steps,offset,zero]⟩
  cases tag:T.tag with
  | none=>have no:=T.tag_ear.mp tag;omega
  | some val=>
    obtain ⟨i,j⟩:=val
    have tags:=Scalar.B18Actual.TenScalarDomain.original_tag M T
    rw [tag] at tags
    have has' : 0 ∈ (Planar.B18Actual.MeasuredRing.measured W (some (i,j))).steps := by simpa only [Planar.B18Actual.MeasuredRing.measured] using has
    have mass' : (Planar.B18Actual.MeasuredRing.measured W (some (i,j))).steps.sum = 18 := by simpa only [Planar.B18Actual.MeasuredRing.measured] using mass
    have limited' (d : Nat) (h : d ∈ (Planar.B18Actual.MeasuredRing.measured W (some (i,j))).steps) : d ≤ 3 :=
      limited d (by simpa only [Planar.B18Actual.MeasuredRing.measured] using h)
    have used:=gather_mem [] (Planar.B18Actual.MeasuredRing.measured W (some (i,j))).steps 18 mass' limited' (by simpa using has') i j (by simpa only [List.nil_append] using tags)
    dsimp only [states,Planar.B18Actual.MeasuredRing.measured] at used ⊢
    rw [List.nil_append,List.length_ofFn] at used
    exact used

include hb in
theorem impossible (hm : M.diagram.m=30) (one : ears D=1) (a : T.a=2) (b : T.b=3 ∨ T.b=4)
    (c : DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.Code) (on : c∈DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.choices T.a T.b)
    (src : DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center c=DiskCovering.N30.Lower.B18.Caps.B18Actual.CapBalanced.originalCenter M T.P T.ten T.x T.y)
    (root : DiskCovering.N30.Lower.B18.K10.B18Actual.TenRootChoice.canonical (DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center c)=true)
    (four : ∀i,steps W i≠4) (zero : ∃i,((originalWord M T.P T.ten T.whole).width) i=0)
    (legal : ∀i,((originalWord M T.P T.ten T.whole).width) i=0 → 3≤Degrees.B18Actual.TenPrefixDegree.inner (DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center c) i) : False:=by
  let C:=DiskCovering.N30.Lower.B18.K10.B18Actual.TenCanonical.center c
  have cert:allFast T.b=true:=by
    rcases b with k|k
    · rw [k];exact completeFast 0
    · rw [k];exact completeFast 1
  rw [a] at on
  obtain ⟨rows, atRoot⟩ := allListM_sound T.b states _ {} cert c (DiskCovering.N30.Lower.B18.K10.B18Actual.TenFareCache.mem_choiceList on) root
  obtain ⟨s,h⟩:=zero
  have use:=List.all_eq_true.mp atRoot P (member M T hb hm one s h four)
  have score:¬Degrees.B18Actual.TenDegreeData.limit 2 T.b≤(((describe (Planar.B18Actual.MeasuredRing.measured (originalWord M T.P T.ten T.whole) T.tag)).score):Int):=by
    have valid:=T.score_ok
    rw [a] at valid
    change ¬Degrees.B18Actual.TenDegreeData.limit 2 T.b≤(Degrees.B18Actual.TenDegreeScore.score (Fans.B18Actual.FanChart.word R):Int)
    rw [←T.read]
    exact not_le.mpr valid
  have degree:(((describe (Planar.B18Actual.MeasuredRing.measured (originalWord M T.P T.ten T.whole) T.tag)).zeros.any) (fun i=>Degrees.B18Actual.TenPrefixDegree.inner C i<3))=false:=by
    apply Bool.eq_false_iff.mpr
    intro h
    obtain ⟨i,mem,low⟩:=List.any_eq_true.mp h
    have reach:=DiskCovering.N30.Lower.B18.K10.Marked.B18Actual.TenMarkedOffers.empty_of_mem M T i (List.mem_toFinset.mpr mem)
    exact (not_lt_of_ge (legal i reach)) (of_decide_eq_true low)
  have paid:=DiskCovering.N30.Lower.B18.K10.Marked.B18Actual.TenMarkedOffers.physical M T hb hm one C src rows
  have home:=DiskCovering.N30.Lower.B18.K10.Marked.B18Actual.TenMarkedFamily.physical M T hb hm one C src
  have last:=double_false C R (Caps.Double.B18Actual.TenCapDouble.physical M T hb hm C src)
  dsimp only [C] at degree
  change (_ || _ || DiskCovering.N30.Lower.B18.K10.Marked.B18Actual.TenMarkedOffers.scalar T.b rows P || DiskCovering.N30.Lower.B18.K10.Marked.B18Actual.TenMarkedFamily.marked T.b C P || double C P)=true at use
  simp only [Exact.Certificate.FiniteTable.vector_get_ofFn,score,decide_false,degree,paid,home,last,Bool.false_or] at use
  exact absurd use Bool.false_ne_true

end
end DiskCovering.N30.Lower.B18.K10.Marked.B18Actual.TenMarkedClosure
