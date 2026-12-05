module

public import DiskCovering.N27.Lower.B17.Area17.MarkedAccount
public import DiskCovering.N27.Lower.B17.Area17.SectorMount

@[expose] public section

namespace DiskCovering.N27.Classification.Area17.Tangent

open Area IntegerGram Hermitian MarkedTriangle PhaseClosure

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
  scale (a.turn : Int) ((part s a.region).flatMap Physical.turn) ++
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

theorem original_budget {R : ℝ} {C : ActualCompetitor R} (P : ActualCanonicalParent.Data C)
    (hc : C.ownerCycle.count=17) (hk : 4≤P.word.length) (hw : Account P.word) (b : Region) (p : Price) :
    area (originalPart P.word b) (point P hc)/2 -
      coeff p/4*distances (originalPerimeter P.word b) (point P hc) ≤
      (limit P.word b p : ℝ)*C.coveringRadius^2 := by
  cases b with
  | core =>
    have h := canonical_core_marks P hc hk p
    simpa [originalPart,originalPerimeter,limit,MarkedDisk.cap,MarkedTriangle.tight,intercept_eq] using h
  | middle =>
    have h := marked_middle P hc p hw
    simp only [originalPart,originalPerimeter,area_append,area_swap,limit,Rat.cast_mul,Rat.cast_natCast,intercept_eq]
    linarith only [h]
  | outer =>
    simpa [originalPart,originalPerimeter,limit,intercept_eq] using marked_outer P hc p hw

theorem distance_pay (m : Mount) (es : List Edge) (gs : List Arm) (h : (es.map m.orient).Perm gs) (z : Port → Point) :
    value (es.flatMap distForm) (Physical.coords (m.place z)) = distances gs z := by
  rw [flatten_value]
  have eqv (e : Edge) : sqDist (m.place z e.1) (m.place z e.2)=sqDist (z (m.orient e).1) (z (m.orient e).2) := by
    simp only [Mount.place,mirror_dist]
    cases hr : m.reverse
    · simp [Mount.orient,Mount.atEdge,hr]
    · simp [Mount.orient,Mount.atEdge,hr,sqDist]
      ring
  simpa only [distances,List.map_map,Function.comp_def,distance,eqv] using
    (h.map (fun a : Arm => sqDist (z a.1) (z a.2))).sum_eq

theorem line_pay {R : ℝ} {C : ActualCompetitor R} (P : ActualCanonicalParent.Data C)
    (hc : C.ownerCycle.count=17) (hk : 4≤P.word.length) (hw : Account P.word)
    (s : Shape) (sw : s.word=P.word) (m : Mount) (a : Line) (ha : a.Matches s m) :
    value (a.form s) (Physical.coords (m.place (point P hc)))≤(a.budget s : ℝ)*C.coveringRadius^2 := by
  obtain ⟨coef,ta,td⟩ := ha
  have cc : (a.chord : ℝ)= -(a.turn : ℝ)*coeff a.slope := by
    rw [←coeff_eq]; exact_mod_cast coef
  have h := mul_le_mul_of_nonneg_left (original_budget P hc hk hw a.region a.slope)
    (show (0:ℝ)≤4*a.turn by positivity)
  rw [Line.form,value_append,value_scale,turns,mount_area m _ _ _ ta,value_scale,distance_pay m _ _ td,cc]
  simp only [Line.budget,Rat.cast_mul,Rat.cast_ofNat,Rat.cast_natCast,Int.cast_natCast,sw]
  linarith only [h]

theorem total_pay {R : ℝ} {C : ActualCompetitor R} (P : ActualCanonicalParent.Data C)
    (hc : C.ownerCycle.count=17) (hk : 4≤P.word.length) (hw : Account P.word)
    (s : Shape) (sw : s.word=P.word) (m : Mount) (xs : List Line) (hs : ∀a∈xs,a.Matches s m) :
    value (xs.flatMap (Line.form s)) (Physical.coords (m.place (point P hc))) ≤
      (((xs.map (Line.budget s)).sum : ℚ) : ℝ)*C.coveringRadius^2 := by
  induction xs with
  | nil => simp [value]
  | cons a t ih =>
    have h := line_pay P hc hk hw s sw m a (hs a (by simp))
    have ht := ih (fun x hx => hs x (by simp [hx]))
    simp only [List.flatMap_cons,value_append,List.map_cons,List.sum_cons,Rat.cast_add,add_mul]
    exact add_le_add h ht

end DiskCovering.N27.Classification.Area17.Tangent
