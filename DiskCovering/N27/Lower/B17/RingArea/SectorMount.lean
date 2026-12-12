module

public import DiskCovering.N27.Lower.B17.RingArea.ActualSector
meta import DiskCovering.N27.Lower.B17.RingArea.ActualSector
public import DiskCovering.N27.Lower.B17.RingArea.SectorPrices
meta import DiskCovering.N27.Lower.B17.RingArea.SectorPrices

@[expose] public section

namespace DiskCovering.N27.Lower.B17.RingArea.Classification.Area17
open DiskCovering.N27.Lower.Classification (ActualCompetitor)
open DiskCovering.Geometry.Basic (cross length)
open DiskCovering.Geometry.Circle (mirror)

open Residual.PhaseClosure DiskCovering.N27.Lower.Classification.OuterFanGrammar
open scoped BigOperators

def spokes (w : List Nat) (pure : Bool) (j : Nat) :=
  let d := w.getD j 0
  if pure || decide (d=1) then (List.range d).map (fun t => (j,t)) else []

def extra (w : List Nat) (pure : Bool) := (List.range w.length).flatMap (spokes w pure)

def sectorMount (w : List Nat) (pure : Bool) : Mount :=
  let hs := (List.range w.length).flatMap fun j =>
    Port.witness j :: (spokes w pure j).map (fun u => Port.fan u.1 u.2)
  ⟨false, ((List.finRange 17).map Port.anchor ++ (List.finRange 17).map Port.owner ++
    (List.range w.length).map Port.shell ++ hs).toArray⟩

noncomputable section
variable {R : ℝ} {C : ActualCompetitor R} (P : Residual.PhaseClosure.ActualCanonicalParent.Data C)
local instance : NeZero P.D.size := ⟨by have := P.D.size_ge_three; omega⟩
local instance : NeZero C.ownerCycle.count := ⟨ne_of_gt C.ownerCycle.count_pos⟩

private theorem soo_points (hc : C.ownerCycle.count=17) (j t : Nat) :
    (soo P.word j t).map (point P hc)=fanPoints P j t := by
  have pt (v : Nat) : point P hc (sectorPort P.word j v) =
      mirror P.A.reverse (C.centers (P.physical (originalSectorLabel P.word j v))) := by
    by_cases hv : v=0
    · simp [hv,sectorPort,originalSectorLabel,point]
    · simp [hv,sectorPort,originalSectorLabel,point,certificateSum]
  simp only [soo,fanPoints,sooLabels,List.map_map,Function.comp_def,pt]

/-- These hypotheses concern actual common Voronoi centers only at the
three declared original sites. A longer sector may triangulate differently. -/
def HasSpoke (j t : Nat) : Prop := ∃ p, Shared (fanPoints P j t) C.coveringRadius p

private theorem three_catalog :
    (catalog 3).checkAll (fun g => decide (((0,1,2) : Triangle 3)∈g))=true := by native_decide

private theorem three_spoke (hc : C.ownerCycle.count=17) (j n : Nat) (hn : n=3) (g : Faces n)
    (hg : g∈catalog n) (hr : SectorFaces P.word j n g (point P hc) C.coveringRadius) :
    HasSpoke P j 0 := by
  subst n
  have htr := (Finset.checkAll_eq_true _ _).mp three_catalog g hg
  have hmem : ((0,1,2) : Triangle 3)∈g := of_decide_eq_true htr
  obtain ⟨x,hx⟩ := hr _ hmem
  have h0 := hx (0 : Fin 3) (by decide)
  have h1 := hx (1 : Fin 3) (by decide)
  have h2 := hx (2 : Fin 3) (by decide)
  refine ⟨x,_,h0.1,?_⟩
  intro q hq
  rw [←soo_points P hc] at hq
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hq
  change a∈[sectorPort P.word j 0,sectorPort P.word j 1,sectorPort P.word j 2] at ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  rcases ha with rfl|rfl|rfl
  · exact h0.2
  · exact h1.2
  · exact h2.2

theorem unit_spoke (hc : C.ownerCycle.count=17) (j : Nat) (hj : j<P.word.length)
    (hd : P.word.getD j 0=1) : HasSpoke P j 0 := by
  have len : P.word.length = P.D.size := Residual.PhaseClosure.ActualCanonicalTarget.word_length C P.D P.A.f
  let i : Fin P.D.size := ⟨j,len ▸ hj⟩
  have hw : widthAt P i=1 := (width_eq P i).trans hd
  obtain ⟨g,hg,hr⟩ := sector_original P hc i (by omega)
  have cnt : DiskCovering.N27.Lower.Classification.ActualSectorLabels.count C P.D P.L (P.A.sectorIndex i)=3 := by
    change 1+(widthAt P i+1)=3
    omega
  exact three_spoke P hc j _ cnt g hg hr

theorem fan_price (hc : C.ownerCycle.count=17) (u : Nat × Nat) (h : HasSpoke P u.1 u.2) :
    ∃ d : ℝ, d≤C.coveringRadius^2 ∧ ∀ a∈fanGroup P.word u,
      sqDist (point P hc a.1) (point P hc a.2)=d := by
  obtain ⟨d,hd,he⟩ := fanCenter_spec (fanPoints P u.1 u.2) C.coveringRadius h
  refine ⟨d,hd,?_⟩
  intro a ha
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ha
  apply he
  rw [←soo_points P hc]
  exact List.mem_map.mpr ⟨_,hv,rfl⟩

theorem actual_sector_area (hc : C.ownerCycle.count=17) (j : Nat) (hj : j<P.word.length)
    (hd : 0<P.word.getD j 0) :
    area (sectorBoundary P.word j) (point P hc) ≤
      2*(P.word.getD j 0 : ℝ)*(12990381057/10000000000 : ℝ)*C.coveringRadius^2 := by
  have len : P.word.length = P.D.size := Residual.PhaseClosure.ActualCanonicalTarget.word_length C P.D P.A.f
  let i : Fin P.D.size := ⟨j,len ▸ hj⟩
  have eqv : widthAt P i=P.word.getD j 0 := width_eq P i
  have poly := sector_bound P hc i (by omega)
  let n := DiskCovering.N27.Lower.Classification.ActualSectorLabels.count C P.D P.L (P.A.sectorIndex i)
  have en : n=P.word.getD j 0+2 := by change 1+(widthAt P i+1)=_; omega
  let f := fun t : Nat => cross (point P hc (sectorPort P.word j t))
    (point P hc (sectorPort P.word j ((t+1)%n)))
  have sum (z : Nat) : ((List.range z).map f).sum = ∑ t ∈ Finset.range z, f t := by
    induction z with
    | zero => simp
    | succ z ih => simp [List.range_succ,Finset.sum_range_succ,ih]
  have hsum : area (sectorBoundary P.word j) (point P hc) = ∑ t : Fin n, f t.val := by
    simp only [area,sectorBoundary,List.map_map,Function.comp_def,←en]
    rw [Fin.sum_univ_eq_sum_range]
    exact sum n
  rw [hsum]
  simpa only [f,i,n,DiskCovering.Geometry.FiniteComplex.FiniteDirectedCycles.finRotate_val,DiskCovering.N27.Lower.Classification.Area14.faceCap,eqv] using poly

/-- The optional additional assumption is needed only for a sector with
at least two owner edges when the system explicitly prices all SOO ears. -/
def LongSpokes (w : List Nat) (pure : Bool) : Prop :=
  ∀ j<w.length, ∀ t<w.getD j 0, pure=true → 1<w.getD j 0 → HasSpoke P j t

theorem spoke_of_actual_face (j t : Nat) (f : C.Face)
    (h : ∀ q∈sooLabels P j t, q∈f.val) : HasSpoke P j t := by
  let u := P.physical (originalSectorLabel P.word j ((localIndices t).headD 0))
  have atHead : (localIndices t).headD 0∈localIndices t := by
    unfold localIndices
    split <;> simp
  have hu : u∈f.val := h u (List.mem_map.mpr ⟨_,atHead,rfl⟩)
  let d := sqDist (C.faceWitness f) (C.centers u)
  refine ⟨mirror P.A.reverse (C.faceWitness f),d,C.faceWitness_rods f hu,?_⟩
  intro q hq
  have he : fanPoints P j t = (sooLabels P j t).map (fun v => mirror P.A.reverse (C.centers v)) := rfl
  rw [he] at hq
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hq
  rw [mirror_dist]
  exact C.faceWitness_equal_distance f (h v hv) hu

theorem sector_excluded (hc : C.ownerCycle.count=17) (s : Shape) (pure : Bool)
    (hs : s∈SectorPrices.certified.val) (hw : s.word=P.word)
    (hm : (sectorMount s.word pure).Binds s s.word (extra s.word pure))
    (hp : LongSpokes P s.word pure) : False := by
  let m := sectorMount P.word pure
  have hm' : m.Binds s P.word (extra P.word pure) := by simpa only [m,hw] using hm
  have fans (u) (hu : u∈extra P.word pure) : HasSpoke P u.1 u.2 := by
    obtain ⟨j,hj,hen⟩ := List.mem_flatMap.mp hu
    unfold spokes at hen
    dsimp only at hen
    split at hen
    next h =>
      obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hen
      have lo := List.mem_range.mp ht
      have inRange := List.mem_range.mp hj
      by_cases h1 : P.word.getD j 0=1
      · have z : t=0 := by omega
        simpa only [z] using unit_spoke P hc j inRange h1
      · have pp : pure=true := by
          rw [Bool.or_eq_true] at h
          exact h.resolve_right (fun he => h1 (of_decide_eq_true he))
        exact hp j (by simpa only [hw] using inRange) t (by simpa only [hw] using lo)
          pp (by rw [hw]; omega)
    next => simp at hen
  apply SectorPrices.certified.property s hs (m.place (point P hc)) C.coveringRadius
    C.radius_nonneg C.below_upper.le
  exact placed_extended s P.word m _ hm' (original P hc)
    (fun u hu => fan_price P hc u (fans u hu)) (fun _ _ v => actual_sector_area P hc v)

end
end DiskCovering.N27.Lower.B17.RingArea.Classification.Area17
