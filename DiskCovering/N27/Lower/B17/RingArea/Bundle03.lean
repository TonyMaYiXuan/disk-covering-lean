module

public import DiskCovering.N27.Lower.B17.RingArea.MarkedFan
public import DiskCovering.N27.Lower.B17.RingArea.SectorMount
public import DiskCovering.N27.Lower.Classification.Bundle02
public import DiskCovering.N27.Lower.Classification.Bundle00
public import DiskCovering.N27.Lower.B17.Area.Part00
public import DiskCovering.N27.Lower.B17.Area.Part01
meta import DiskCovering.N27.Lower.B17.RingArea.Bundle01

@[expose] public section

section
namespace DiskCovering.N27.Lower.B17.RingArea.Classification.Area17
open DiskCovering.N27.Root (upperRadius)
open DiskCovering.N27.Lower.Classification (ActualCompetitor)
open DiskCovering.Geometry.Basic (cross length vsub)
open DiskCovering.Geometry.Rod (orient)

open Residual.PhaseClosure DiskCovering.N27.Lower.B17.RingArea.Classification.Area17.MarkedTriangle
open scoped BigOperators

def positiveSectors (w : List Nat) :=
  (List.range w.length).filter (fun j => decide (0<w.getD j 0))

def ownerRim : List Arm :=
  (List.finRange 17).map (fun i => (.owner i,.owner (successor i)))

def oiiEdges (w : List Nat) (j : Nat) : List Arm :=
  let a := Port.shell ((j+1)%w.length)
  let b := Port.shell j
  let c := Port.owner (oi (w.take j).sum)
  [(a,b),(b,c),(c,a)]

def outerEdges (w : List Nat) := (positiveSectors w).flatMap (sectorBoundary w)
def middleEdges (w : List Nat) := (List.range w.length).flatMap (oiiEdges w)

def Account (w : List Nat) : Prop :=
  let all := rim w.length ++ outerEdges w ++ middleEdges w ++ ownerRim.map Prod.swap
  all.Perm (all.map Prod.swap) ∧
  ((positiveSectors w).flatMap (ownerChain w)).Perm ownerRim ∧
  ((positiveSectors w).map (fun j => w.getD j 0)).sum=17

instance (w : List Nat) : Decidable (Account w) := by
  unfold Account
  infer_instance

theorem area_append (a b : List Arm) (z : Port → Point) :
    area (a++b) z=area a z+area b z := by simp [area]

theorem area_swap (g : List Arm) (z : Port → Point) :
    area (g.map Prod.swap) z= -area g z := by
  induction g with
  | nil => simp [area]
  | cons a g ih =>
    change cross (z a.2) (z a.1) + area (g.map Prod.swap) z = -(cross (z a.1) (z a.2)+area g z)
    rw [ih]
    dsimp [cross]
    ring

private theorem distance_flat {α : Type} (g : List α) (f : α → List Arm) (z : Port → Point) :
    distances (g.flatMap f) z = (g.map (fun t => distances (f t) z)).sum := by
  induction g with
  | nil => simp [distances]
  | cons a g ih =>
    simp only [List.flatMap_cons,List.map_cons,List.sum_cons]
    rw [←ih]
    simp only [distances,List.map_append,List.sum_append]

private theorem area_flat {α : Type} (g : List α) (f : α → List Arm) (z : Port → Point) :
    area (g.flatMap f) z = (g.map (fun t => area (f t) z)).sum := by
  induction g with
  | nil => simp [area]
  | cons a g ih =>
    simp only [List.flatMap_cons,List.map_cons,List.sum_cons,←ih,area_append]

theorem account_area {w : List Nat} (hw : Account w) (z : Port → Point) :
    area (middleEdges w) z = area ownerRim z-area (rim w.length) z-area (outerEdges w) z := by
  let g := rim w.length ++ outerEdges w ++ middleEdges w ++ ownerRim.map Prod.swap
  have h : area g z=area (g.map Prod.swap) z :=
    (hw.1.map (fun e : Arm => cross (z e.1) (z e.2))).sum_eq
  rw [area_swap] at h
  simp only [g,area_append,area_swap] at h
  linarith only [h]

private theorem sum_prices {α : Type} (L : List α) (a d : α → ℝ) (n : α → Nat)
    (b c r : ℝ) (h : ∀ j∈L, a j/2-b/4*d j≤(n j : ℝ)*c*r^2) :
    (L.map a).sum/2-b/4*(L.map d).sum ≤ ((L.map n).sum : ℝ)*c*r^2 := by
  induction L with
  | nil => simp
  | cons v t ih =>
    have hv := h v (by simp)
    have ht := ih (fun j hj => h j (by simp [hj]))
    simp only [List.map_cons,List.sum_cons,Nat.cast_add,add_mul]
    linarith only [ht,hv]

theorem marked_outer {R : ℝ} {C : ActualCompetitor R} (P : Residual.PhaseClosure.ActualCanonicalParent.Data C)
    (hc : C.ownerCycle.count=17) (p : Price) (hw : Account P.word) :
    area (outerEdges P.word) (point P hc)/2 -
    coeff p/4*distances ownerRim (point P hc) ≤ 17*intercept p*C.coveringRadius^2 := by
  let z := point P hc
  let w := P.word
  let L := positiveSectors w
  have each (j) (hj : j∈L) :
      area (sectorBoundary w j) z/2 - coeff p/4*distances (ownerChain w j) z ≤
      (w.getD j 0 : ℝ)*intercept p*C.coveringRadius^2 := by
    have hit := List.mem_filter.mp hj
    exact original_fan_marks P hc j (List.mem_range.mp hit.1) (of_decide_eq_true hit.2) p
  have bound := sum_prices L (fun j => area (sectorBoundary w j) z)
    (fun j => distances (ownerChain w j) z) (fun j => w.getD j 0)
    (coeff p) (intercept p) C.coveringRadius each
  have hd : distances (L.flatMap (ownerChain w)) z=distances ownerRim z :=
    (hw.2.1.map (fun e : Arm => sqDist (z e.1) (z e.2))).sum_eq
  rw [←area_flat,←distance_flat,hd,hw.2.2] at bound
  exact bound

theorem marked_middle {R : ℝ} {C : ActualCompetitor R} (P : Residual.PhaseClosure.ActualCanonicalParent.Data C)
    (hc : C.ownerCycle.count=17) (p : Price) (hw : Account P.word) :
    (area ownerRim (point P hc)-area (rim P.word.length) (point P hc)-area (outerEdges P.word) (point P hc))/2 -
      coeff p/4*distances (rim P.word.length) (point P hc) ≤
      P.word.length*intercept p*C.coveringRadius^2 := by
  let w := P.word
  let z := point P hc
  let d (j : Nat) := sqDist (z (.shell j)) (z (.shell ((j+1)%w.length)))
  have o := original P hc
  have each (j) (hj : j∈List.range w.length) :
      area (oiiEdges w j) z/2 - coeff p/4*d j ≤ ((1 : Nat):ℝ)*intercept p*C.coveringRadius^2 := by
    let g : List Arm := [(.witness j,.shell j),(.witness j,.shell ((j+1)%w.length)),
      (.witness j,.owner (oi (w.take j).sum))]
    have hg : g∈groups w := List.mem_append_right _ (List.mem_map.mpr ⟨j,hj,rfl⟩)
    have h := triangle p
      (o.arm g hg (.witness j,.shell ((j+1)%w.length)) (by simp [g]))
      (o.arm g hg (.witness j,.shell j) (by simp [g]))
      (o.arm g hg (.witness j,.owner (oi (w.take j).sum)) (by simp [g]))
      true false false (by decide)
    simp only [weight,ite_true,ite_false,Bool.false_eq_true,zero_mul,one_mul,add_zero] at h
    convert h using 1 <;> simp [oiiEdges,area,d,orient,cross,vsub,sqDist]
    ring
  have bound := sum_prices (List.range w.length) (fun j => area (oiiEdges w j) z) d (fun _ => 1)
    (coeff p) (intercept p) C.coveringRadius each
  rw [←area_flat] at bound
  have hn (k : Nat) : ((List.range k).map (fun _ => (1:Nat))).sum=k := by
    simp only [List.map_const',List.length_range,List.sum_replicate_nat,Nat.mul_one]
  rw [hn] at bound
  rw [←account_area hw]
  simpa only [middleEdges,distances,rim,List.map_map,Function.comp_def,d,z,w] using bound

end DiskCovering.N27.Lower.B17.RingArea.Classification.Area17
end

section
namespace DiskCovering.N27.Lower.B17.RingArea.Classification.Area17.Tangent
open DiskCovering.N27.Lower.Classification (ActualCompetitor)
open DiskCovering.Geometry.Basic (length)
open DiskCovering.Geometry.Rod (orient)

open Energy.Graph.IntegerGram Residual.Area.Hermitian DiskCovering.N27.Lower.B17.RingArea.Classification.Area17.MarkedTriangle Residual.PhaseClosure

inductive Region where
  | core | middle | outer
  deriving DecidableEq, Repr

def part (s : Shape) (b : Region) : List Edge :=
  let shell := cycle s.word.length 34
  let outside := s.sectors.flatMap s.sectorCycle
  match b with
  | .core => shell
  | .middle => cycle 17 17 ++ shell.map Prod.swap ++ outside.map Prod.swap
  | .outer => outside

def perimeter (s : Shape) (b : Region) : List Edge :=
  match b with
  | .outer => cycle 17 17
  | _ => cycle s.word.length 34

def originalPart (w : List Nat) (b : Region) : List Arm :=
  match b with
  | .core => rim w.length
  | .middle => ownerRim ++ (rim w.length).map Prod.swap ++ (outerEdges w).map Prod.swap
  | .outer => outerEdges w

def originalPerimeter (w : List Nat) (b : Region) : List Arm :=
  match b with
  | .outer => ownerRim
  | _ => rim w.length

def alpha : Price → ℚ
  | .low => 27/40
  | .middle => 16/15
  | .high => 108/65

def beta : Price → ℚ
  | .low => 9/8
  | .middle => 1/3
  | .high => -9/20

def limit (w : List Nat) (b : Region) (p : Price) : ℚ :=
  match b with
  | .core => let a : ℚ := 1299038105676658/1000000000000000
             (18-w.length : Nat)*a+w.length*(alpha p-a)
  | .middle => w.length*alpha p
  | .outer => 17*alpha p

structure Line where
  slope : Price
  region : Region
  turn : Nat
  chord : Int
  deriving DecidableEq, Repr

def Line.form (s : Shape) (a : Line) : Form 160 :=
  scale (a.turn : Int) ((part s a.region).flatMap Energy.Graph.Physical.turn) ++
  scale a.chord ((perimeter s a.region).flatMap distForm)

def Line.budget (s : Shape) (a : Line) : ℚ := 4*a.turn*limit s.word a.region a.slope

def Line.Matches (s : Shape) (m : Mount) (a : Line) : Prop :=
  (a.chord : ℚ) = -a.turn*beta a.slope ∧
  ((part s a.region).map m.orient).Perm (originalPart s.word a.region) ∧
  ((perimeter s a.region).map m.orient).Perm (originalPerimeter s.word a.region)

instance (s : Shape) (m : Mount) (a : Line) : Decidable (a.Matches s m) := by
  unfold Line.Matches
  infer_instance

private theorem coeff_eq (p : Price) : ((beta p : ℚ) : ℝ)=coeff p := by
  cases p <;> norm_num [beta,coeff]

private theorem intercept_eq (p : Price) : ((alpha p : ℚ) : ℝ)=intercept p := by
  cases p <;> norm_num [alpha,intercept]

theorem original_budget {R : ℝ} {C : ActualCompetitor R} (P : Residual.PhaseClosure.ActualCanonicalParent.Data C)
    (hc : C.ownerCycle.count=17) (hk : 4≤P.word.length) (hw : Account P.word) (b : Region) (p : Price) :
    area (originalPart P.word b) (point P hc)/2 -
      coeff p/4*distances (originalPerimeter P.word b) (point P hc) ≤
      (limit P.word b p : ℝ)*C.coveringRadius^2 := by
  cases b with
  | core =>
    have h := canonical_core_marks P hc hk p
    simpa [originalPart,originalPerimeter,limit,DiskCovering.N27.Lower.B17.RingArea.Classification.Area17.MarkedDisk.cap,DiskCovering.N27.Lower.B17.RingArea.Classification.Area17.MarkedTriangle.tight,intercept_eq] using h
  | middle =>
    have h := marked_middle P hc p hw
    simp only [originalPart,originalPerimeter,area_append,area_swap,limit,Rat.cast_mul,Rat.cast_natCast,intercept_eq]
    linarith only [h]
  | outer =>
    simpa [originalPart,originalPerimeter,limit,intercept_eq] using marked_outer P hc p hw

theorem distance_pay (m : Mount) (es : List Edge) (gs : List Arm) (h : (es.map m.orient).Perm gs) (z : Port → Point) :
    value (es.flatMap distForm) (Energy.Graph.Physical.coords (m.place z)) = distances gs z := by
  rw [flatten_value]
  have eqv (e : Edge) : sqDist (m.place z e.1) (m.place z e.2)=sqDist (z (m.orient e).1) (z (m.orient e).2) := by
    simp only [DiskCovering.N27.Lower.B17.RingArea.Classification.Area17.Mount.place,mirror_dist]
    cases hr : m.reverse
    · simp [DiskCovering.N27.Lower.B17.RingArea.Classification.Area17.Mount.orient,DiskCovering.N27.Lower.B17.RingArea.Classification.Area17.Mount.atEdge,hr]
    · simp [DiskCovering.N27.Lower.B17.RingArea.Classification.Area17.Mount.orient,DiskCovering.N27.Lower.B17.RingArea.Classification.Area17.Mount.atEdge,hr,sqDist]
      ring
  simpa only [distances,List.map_map,Function.comp_def,distance,eqv] using
    (h.map (fun a : Arm => sqDist (z a.1) (z a.2))).sum_eq

theorem line_pay {R : ℝ} {C : ActualCompetitor R} (P : Residual.PhaseClosure.ActualCanonicalParent.Data C)
    (hc : C.ownerCycle.count=17) (hk : 4≤P.word.length) (hw : Account P.word)
    (s : Shape) (sw : s.word=P.word) (m : Mount) (a : Line) (ha : a.Matches s m) :
    value (a.form s) (Energy.Graph.Physical.coords (m.place (point P hc)))≤(a.budget s : ℝ)*C.coveringRadius^2 := by
  obtain ⟨coef,ta,td⟩ := ha
  have cc : (a.chord : ℝ)= -(a.turn : ℝ)*coeff a.slope := by
    rw [←coeff_eq]; exact_mod_cast coef
  have h := mul_le_mul_of_nonneg_left (original_budget P hc hk hw a.region a.slope)
    (show (0:ℝ)≤4*a.turn by positivity)
  rw [Line.form,value_append,value_scale,turns,mount_area m _ _ _ ta,value_scale,distance_pay m _ _ td,cc]
  simp only [Line.budget,Rat.cast_mul,Rat.cast_ofNat,Rat.cast_natCast,Int.cast_natCast,sw]
  linarith only [h]

theorem total_pay {R : ℝ} {C : ActualCompetitor R} (P : Residual.PhaseClosure.ActualCanonicalParent.Data C)
    (hc : C.ownerCycle.count=17) (hk : 4≤P.word.length) (hw : Account P.word)
    (s : Shape) (sw : s.word=P.word) (m : Mount) (xs : List Line) (hs : ∀a∈xs,a.Matches s m) :
    value (xs.flatMap (Line.form s)) (Energy.Graph.Physical.coords (m.place (point P hc))) ≤
      (((xs.map (Line.budget s)).sum : ℚ) : ℝ)*C.coveringRadius^2 := by
  induction xs with
  | nil => simp [value]
  | cons a t ih =>
    have h := line_pay P hc hk hw s sw m a (hs a (by simp))
    have ht := ih (fun x hx => hs x (by simp [hx]))
    simp only [List.flatMap_cons,value_append,List.map_cons,List.sum_cons,Rat.cast_add,add_mul]
    exact add_le_add h ht

end DiskCovering.N27.Lower.B17.RingArea.Classification.Area17.Tangent
end

section
namespace DiskCovering.N27.Lower.B17.RingArea.Classification.Area17.Star
open DiskCovering.N27.Lower.Classification (ActualCompetitor)
open DiskCovering.Geometry.Basic (length_nonneg length_sq sqNorm)
open DiskCovering.Geometry.Circle (mirror)

open Residual.PhaseClosure DiskCovering.Geometry.Rod.UnitDiskVoronoi DiskCovering.Geometry.UnitDiskVoronoi

def word : List Nat := [1,2,2,2,2,2,2,2,2]
def sidePort (i : Nat) : Port := if i=9 then .deep else .shell i

def arms (key : Nat) : List Arm :=
  (centralIndices key).map (fun i => (.central key,sidePort i))

def shellFlip (i : Nat) := if i=9 then 9 else (11-i)%9

def frame (rev : Bool) (p : Port) : Port :=
  if rev then match p with
    | .anchor i => .anchor (oi (17-i.val))
    | .owner i => .owner (oi (18-i.val))
    | .shell i => .shell (shellFlip i)
    | .witness i => .witness ((10-i)%9)
    | .fan j t => .fan j t
    | .deep => .deep
    | .central k => .central k
  else p

def transformed (r : Bool) (key : Nat) :=
  if r then 100*shellFlip (key/100)+10*shellFlip ((key/10)%10)+shellFlip (key%10)
  else key

def mount (r : Bool) (keys : List Nat) : Mount :=
  let b := (sectorMount word false).ports.map (frame r)
  ⟨r,b ++ #[Port.deep] ++ (keys.map (fun k => Port.central (transformed r k))).toArray⟩

noncomputable section
variable {R : ℝ} {C : ActualCompetitor R} (P : Residual.PhaseClosure.ActualCanonicalParent.Data C)

def RealFace (key : Nat) : Prop :=
  ∃ f : C.Face, ∀ i∈centralIndices key, centralLabel P i ∈f.val

theorem face_price (hc : C.ownerCycle.count=17) (key : Nat) (h : RealFace P key) :
    ∃ d : ℝ, d≤C.coveringRadius^2 ∧ ∀ e∈arms key,
    sqDist (point P hc e.1) (point P hc e.2)=d := by
  obtain ⟨f,hf⟩ := h
  let a := centralLabel P (key/100)
  have ha : a∈f.val := hf _ (by simp [centralIndices])
  let d := sqDist (C.faceWitness f) (C.centers a)
  have witness : ∃ p, Shared (centralPoints P key) C.coveringRadius p := by
    refine ⟨mirror P.A.reverse (C.faceWitness f),d,C.faceWitness_rods f ha,?_⟩
    intro x hx
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    rw [mirror_dist]
    exact C.faceWitness_equal_distance f (hf i hi) ha
  obtain ⟨d',hd',he⟩ := fanCenter_spec _ _ witness
  refine ⟨d',hd',?_⟩
  intro e he'
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp he'
  apply he
  apply List.mem_map.mpr
  refine ⟨i,hi,?_⟩
  by_cases hd : i=9 <;> simp [sidePort,centralLabel,point,hd]

theorem deep_cap (hc : C.ownerCycle.count=17) (hd : C.blockDeep.card=1) :
    sqNorm (point P hc .deep)≤(5*DiskCovering.N27.Root.upperRadius-1)^2 := by
  rw [point,mirror_norm,←length_sq]
  exact pow_le_pow_left₀ (length_nonneg _) (C.oneDeep_eccentricity hd) 2

theorem actual_unique (hc : C.ownerCycle.count=17) (hk : P.D.size=9) (hd : C.blockDeep.card=1)
    (i : Fin 10) : centralLabel P i.val=P.physical (Residual.PhaseClosure.OneDeepCoreCanonicalBinding.label C.ownerCycle.count 9 i) := by
  by_cases h : i.val=9
  · let q : Fin C.blockDeep.card := ⟨0,by omega⟩
    have orig := Residual.PhaseClosure.ActualCanonicalTarget.physical_deep C P.D P.hsize P.A.f P.A.base P.A.reverse q
    change P.physical (Residual.PhaseClosure.CanonicalOII.label (C.ownerCycle.count+P.D.size+q.val))=DiskCovering.N27.Lower.Classification.CentralBlockLabels.deep C q at orig
    have hq : q.val=0 := rfl
    rw [hq,Nat.add_zero,hk,DiskCovering.N27.Lower.Classification.OneDeepPhysicalLabels.unique_numbered_deep C hd] at orig
    rw [centralLabel,ite_eq_left h]
    simpa only [Residual.PhaseClosure.OneDeepCoreCanonicalBinding.label,h] using orig.symm
  · simp only [centralLabel,ite_eq_right h,hc,Residual.PhaseClosure.OneDeepCoreCanonicalBinding.label]

theorem face_of_core (hc : C.ownerCycle.count=17) (hk : P.D.size=9) (hd : C.blockDeep.card=1)
    (i : Fin 2002) (adj : ∀ a b : Fin 10, (Residual.PhaseClosure.OneDeepCoreFramesNineData.original i).adj a b=true ↔
      VoronoiAdjacent C.centers (P.physical (Residual.PhaseClosure.OneDeepCoreCanonicalBinding.label C.ownerCycle.count 9 a))
        (P.physical (Residual.PhaseClosure.OneDeepCoreCanonicalBinding.label C.ownerCycle.count 9 b)))
    (k : Nat) (a b c : Fin 10) (ids : centralIndices k=[a.val,b.val,c.val])
    (ab : (Residual.PhaseClosure.OneDeepCoreFramesNineData.original i).adj a b=true)
    (bc : (Residual.PhaseClosure.OneDeepCoreFramesNineData.original i).adj b c=true)
    (ca : (Residual.PhaseClosure.OneDeepCoreFramesNineData.original i).adj c a=true) : RealFace P k := by
  have physical (x y : Fin 10) (e : (Residual.PhaseClosure.OneDeepCoreFramesNineData.original i).adj x y=true) :
      VoronoiAdjacent C.centers (centralLabel P x.val) (centralLabel P y.val) := by
    simpa only [actual_unique P hc hk hd] using (adj x y).1 e
  obtain ⟨f,faces⟩ := C.clique_has_actual_face (physical _ _ ab) (physical _ _ bc) (physical _ _ ca)
  refine ⟨f,?_⟩
  intro t ht
  rw [ids] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl <;> simp [faces]

end
end DiskCovering.N27.Lower.B17.RingArea.Classification.Area17.Star
end

section
namespace DiskCovering.N27.Lower.B17.RingArea.Classification.Area17.Tangent
open DiskCovering.N27.Lower.Classification (ActualCompetitor)
open DiskCovering.Geometry.Basic (length)

open Residual.PhaseClosure

structure Branch where
  priced : Priced
  pure : Bool
  localFaces : List (Nat×Nat)
  lines : List Line
  deriving DecidableEq, Repr

def Branch.mount (b : Branch) : Mount :=
  let m := sectorMount b.priced.shape.word b.pure
  ⟨false,m.ports++(b.localFaces.map (fun u => Port.fan u.1 u.2)).toArray⟩

def Branch.allFans (b : Branch) := extra b.priced.shape.word b.pure ++ b.localFaces

def unitFan (w : List Nat) (u : Nat×Nat) : Bool :=
  decide (u.1<w.length ∧ w.getD u.1 0=1 ∧ u.2=0)

structure Clause where
  word : List Nat
  demands : List (Nat×Nat)
  deriving DecidableEq, Repr

def Branch.clause (b : Branch) : Clause :=
  ⟨b.priced.shape.word,b.allFans.filter (fun u => !unitFan b.priced.shape.word u)⟩

def bank := Residual.Area.HermitianRows.join [Area.Signed17.Block000.certified,Area.Signed17.Block001.certified,
  Area.Signed17.Block002.certified,Area.Signed17.Block003.certified]

def systems := bank.val.toArray

def accepts (b : Branch) : Bool :=
  let s := b.priced.shape
  match systems[b.priced.key]? with
  | none => false
  | some (k,sys) => decide
      (k=b.priced.key ∧ b.priced.CheapExtra sys (b.lines.flatMap (Line.form s)) ((b.lines.map (Line.budget s)).sum) ∧
       4≤s.word.length ∧ Account s.word ∧ b.mount.Binds s s.word b.allFans ∧
       ∀ a∈b.lines,a.Matches s b.mount)

@[noinline, no_expose] def checkRowsOn (rows : Array (Nat × Residual.Area.Hermitian.System 80))
    (xs : List Branch) : Bool :=
  xs.all fun b =>
    let s := b.priced.shape
    let m := b.mount
    match rows[b.priced.key]? with
    | none => false
    | some (k, sys) =>
      decide (k = b.priced.key ∧
        b.priced.CheapExtra sys (b.lines.flatMap (Line.form s)) ((b.lines.map (Line.budget s)).sum) ∧
        4 ≤ s.word.length ∧ Account s.word) &&
      m.checkBinding s s.word b.allFans [] &&
      b.lines.all (fun a => decide (a.Matches s m))

theorem checkRowsOn_eq (xs : List Branch) : checkRowsOn systems xs = xs.all accepts := by
  unfold checkRowsOn
  apply congrArg (fun test : Branch → Bool => xs.all test)
  funext b
  cases h : systems[b.priced.key]? with
  | none => simp [accepts, h]
  | some pair =>
    rcases pair with ⟨k, sys⟩
    apply Bool.eq_iff_iff.mpr
    simp [accepts, h, DiskCovering.N27.Lower.B17.RingArea.Classification.Area17.Mount.checkBinding_eq_true, List.all_eq_true, and_assoc]

def Blocks (c : Clause) : Prop :=
  ∀ {R : ℝ} {C : ActualCompetitor R} (P : Residual.PhaseClosure.ActualCanonicalParent.Data C), C.ownerCycle.count=17 →
  c.word=P.word → (∀ u∈c.demands,HasSpoke P u.1 u.2) → False

theorem sound (b : Branch) (h : accepts b=true) : Blocks b.clause := by
  let s := b.priced.shape
  cases hsys : systems[b.priced.key]? with
  | none => simp [accepts,hsys] at h
  | some row =>
    rcases row with ⟨key,sys⟩
    obtain ⟨_,algebra,hk,ha,hm,hl⟩ := (of_decide_eq_true (by simpa [accepts,hsys,s] using h) :
      key=b.priced.key ∧ b.priced.CheapExtra sys (b.lines.flatMap (Line.form s)) ((b.lines.map (Line.budget s)).sum) ∧
      4≤s.word.length ∧ Account s.word ∧ b.mount.Binds s s.word b.allFans ∧ ∀ a∈b.lines,a.Matches s b.mount)
    have member : (key,sys)∈bank.val := by simpa [systems] using Array.mem_of_getElem? hsys
    intro R C P hc hw actual
    change s.word=P.word at hw
    have all (u) (hu : u∈b.allFans) : HasSpoke P u.1 u.2 := by
      by_cases unit : unitFan s.word u=true
      · obtain ⟨hj,hd,ht⟩ := (of_decide_eq_true unit : u.1<s.word.length ∧ s.word.getD u.1 0=1 ∧ u.2=0)
        rw [ht]
        exact unit_spoke P hc u.1 (hw ▸ hj) (hw ▸ hd)
      · have hu0 : unitFan s.word u = false := Bool.eq_false_of_not_eq_true unit
        exact actual _ (List.mem_filter.mpr ⟨hu,by
          change (!unitFan s.word u) = true
          simp [hu0]⟩)
    let m := b.mount
    have placed := placed_extended s P.word m b.allFans (by simpa only [hw] using hm) (original P hc)
      (fun u hu => fan_price P hc u (all u hu)) (fun _ _ v => actual_sector_area P hc v)
    exact row_with_extra b.priced sys (bank.property _ member) _ _ algebra _
      C.coveringRadius C.radius_nonneg C.below_upper.le placed
      (total_pay P hc (hw ▸ hk) (hw ▸ ha) s hw m b.lines hl)

abbrev Checked := {cs : List Clause // ∀ c∈cs, Blocks c}

def checked (xs : List Branch) (h : xs.all accepts=true) : Checked := by
  refine ⟨xs.map Branch.clause,?_⟩
  intro c hc
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hc
  exact sound b (List.all_eq_true.mp h b hb)

def join (ls : List Checked) : Checked := by
  refine ⟨ls.flatMap Subtype.val,?_⟩
  intro c hc
  obtain ⟨g,_,h⟩ := List.mem_flatMap.mp hc
  exact g.property c h

end DiskCovering.N27.Lower.B17.RingArea.Classification.Area17.Tangent
end
