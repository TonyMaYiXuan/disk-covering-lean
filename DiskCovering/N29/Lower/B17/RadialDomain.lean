module

public import DiskCovering.N29.Lower.B17.RadiusBox

@[expose] public section

namespace DiskCovering.N29.Lower.B17.B17Unit22.VariableRadius.RadialBox
open Geometry.Basic (length length_nonneg length_sq length_vsub_triangle vsmul vsub)
open DiskCovering.N29.Lower.Classification Geometry.UnitDiskVoronoi Geometry.Radial.UnitDiskVoronoi DiskCovering.N29.Lower.B17.B17Unit22.SwitchMatrix DiskCovering.N29.Lower.B17.B17Unit22.DeepCircle DiskCovering.N29.Lower.B17.B17Unit22.SecondMetric
noncomputable section
structure Model (G : List (Nat×Nat)) extends Original G where
  wall : ∀ v,length (place toOriginal v)≤Q
theorem actual {n : Nat} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {D : PhysicalDiagram d mark r}
    (T : Unit22Placement D) (L : CappedMinimum 29 n r d) (cap : r≤(Root.cap:ℝ)) (valid : validFaces T.word=true) :
    Nonempty (Model (rods faces T.word)) := by
  obtain ⟨p,g,pg,ed,_,_,inside,_⟩ := realize_original_word_sites D.incidences.recurs L.covering valid T.arcs T.faces_mem
  obtain ⟨u,hu⟩ := DiskCovering.N29.Lower.B17.B17Unit22.ChordWalk.lift_of_gaps pg
  let M : Original (rods faces T.word) := ⟨p,u,hu,fun e em=>(ed e em).trans (by simpa only [Root.cap,upperBound] using cap)⟩
  refine ⟨⟨M,?_⟩⟩
  intro v
  change length (vsmul Q (p v))≤Q
  rw [similarity_length]
  have small : length (p v)≤1 := by nlinarith only [length_sq (p v),inside v,length_nonneg (p v)]
  nlinarith only [mul_nonneg (show 0≤Q by norm_num) (sub_nonneg.mpr small)]

structure Cut where
  key : Nat
  bounds : Band
  deriving Inhabited,DecidableEq

def band (v grade : Nat) : List Cut→Band
  | [] => ⟨floorRadius grade,outerRadius⟩
  | c::cs => let b := band v grade cs
             if c.key=v then ⟨max b.lo c.bounds.lo,min b.hi c.bounds.hi⟩ else b

def Feasible {G : List (Nat×Nat)} (M : Model G) (cuts : List Cut) :=
  ∀ c∈cuts,Inside c.bounds (length (place M.toOriginal c.key))

theorem narrowed {G : List (Nat×Nat)} (M : Model G) (cs : List Cut) (real : Feasible M cs) (v g : Nat)
    (base : (floorRadius g:ℝ)≤length (place M.toOriginal v)) :
    Inside (band v g cs) (length (place M.toOriginal v)) := by
  induction cs with
  | nil =>
    refine ⟨base,?_⟩
    change length (place M.toOriginal v)≤(outerRadius:ℝ)
    rw [show (outerRadius:ℝ)=Q by norm_num [outerRadius,Q]]
    exact M.wall v
  | cons c rest ih =>
    have prev := ih (fun k h=>real k (List.mem_cons_of_mem _ h))
    by_cases atv : c.key=v
    · have b := real c (by simp);rw [atv] at b
      simp only [band,ite_eq_left atv,Inside,Rat.cast_max,Rat.cast_min]
      exact ⟨max_le prev.1 b.1,le_min prev.2 b.2⟩
    · simpa only [band,ite_eq_right atv] using prev

def quoted (book : List Tariff) (a b : Band) (k : Nat) (t : ℚ) := decide ((⟨a,b,k,t⟩ : Tariff)∈book)
theorem price {book : List Tariff} (verified : book.all good=true) {a b : Band} {k : Nat} {t : ℚ}
    (hit : quoted book a b k t=true) : good ⟨a,b,k,t⟩=true :=
  List.all_eq_true.mp verified _ (of_decide_eq_true hit)

def baseBand : Band := ⟨outerRadius,outerRadius⟩
def pin (G : List (Nat×Nat)) (cs : List Cut) (book : List Tariff) (s : Station) : Bool :=
  if s.grade=0 then decide (s.key=s.reference%17 ∧ s.allowance=0) else
    pathTest G (s.reference%17) s.key s.path && decide (s.path.length-1≤s.grade ∧ 0<floorRadius s.grade) &&
    quoted book baseBand (band s.key s.grade cs) (s.path.length-1) s.allowance

theorem station {G : List (Nat×Nat)} (M : Model G) (cs : List Cut) (real : Feasible M cs) (book : List Tariff)
    (paid : book.all good=true) (s : Station) (ok : pin G cs book s=true) :
    Inside (band s.key s.grade cs) (length (place M.toOriginal s.key)) ∧
    ∃ t : ℝ,place M.toOriginal s.key=vsmul (length (place M.toOriginal s.key)) (boundaryPoint t) ∧
      |t-M.phase s.reference|≤(s.allowance:ℝ) := by
  let a := place M.toOriginal (s.reference%17)
  have pos : a=vsmul Q (boundaryPoint (M.phase s.reference)) := by dsimp [a,place];rw [M.winding.point]
  have alen : length a=Q := by rw [pos];exact Geometry.CentralPatch.DiskRayCone.length_positive_ray (by norm_num) _
  by_cases z : s.grade=0
  · simp only [pin,ite_eq_left z] at ok
    obtain ⟨id,fee⟩ := of_decide_eq_true ok
    rw [z,id,fee]
    refine ⟨narrowed M cs real _ 0 ?_,M.phase s.reference,?_,by simp⟩
    · change (floorRadius 0:ℝ)≤length a;rw [alen];norm_num [floorRadius,outerRadius]
    · change a=vsmul (length a) _;rwa [alen]
  · simp only [pin,ite_eq_right z] at ok
    obtain ⟨ds,c⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨path,lim⟩ := Bool.and_eq_true_iff.mp ds
    obtain ⟨nint,positive⟩ := of_decide_eq_true lim
    have distance := short M.toOriginal path
    have lag : ((s.path.length-1:Nat):ℝ)≤(s.grade:ℝ) := by exact_mod_cast nint
    have wide : length (vsub a (place M.toOriginal s.key))≤(s.grade:ℝ) := distance.trans <|
      (mul_le_mul_of_nonneg_left (show (maxLeg:ℝ)≤1 by norm_num [maxLeg,outerRadius,upperBound]) (Nat.cast_nonneg _)).trans
      (by simpa using lag)
    have tr : length a≤length (vsub a (place M.toOriginal s.key))+length (place M.toOriginal s.key) := by
      simpa [vsub] using length_vsub_triangle a (place M.toOriginal s.key) (0,0)
    rw [alen] at tr
    have low : (floorRadius s.grade:ℝ)≤length (place M.toOriginal s.key) := by
      simp only [floorRadius,Rat.cast_sub,Rat.cast_natCast,show (outerRadius:ℝ)=Q by norm_num [outerRadius,Q]]
      linarith only [wide,tr]
    have narrow := narrowed M cs real s.key s.grade low
    obtain ⟨t,_,pt⟩ := Geometry.Radial.DiskRadialShadow.polar_turn ((show 0<(floorRadius s.grade:ℝ) by exact_mod_cast positive).trans_le low)
    have ba : Inside baseBand Q := by norm_num [Inside,baseBand,outerRadius,Q]
    obtain ⟨k,extra⟩ := modulo (price paid c) ba narrow pos pt distance
    refine ⟨narrow,t-k,?_,?_⟩
    · rw [show boundaryPoint (t-(k:ℝ))=boundaryPoint t by
        simpa only [Int.cast_neg,sub_eq_add_neg] using Geometry.Radial.UnitDiskVoronoi.RadialBoundaryAdjacency.boundaryPoint_int_shift t (-k)];exact pt
    · rwa [show t-(k:ℝ)-M.phase s.reference=t-M.phase s.reference-k by ring]
end
end DiskCovering.N29.Lower.B17.B17Unit22.VariableRadius.RadialBox
