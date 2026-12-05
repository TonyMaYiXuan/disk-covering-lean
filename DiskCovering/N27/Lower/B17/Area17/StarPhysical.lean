module

public import DiskCovering.N27.Lower.B17.Area17.Tangent
public import DiskCovering.N27.Lower.Classification.OneDeepPhysicalLabels
public import DiskCovering.N27.Lower.Classification.CliqueFaces

@[expose] public section

namespace DiskCovering.N27.Classification.Area17.Star

open PhaseClosure UnitDiskVoronoi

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
variable {R : ℝ} {C : ActualCompetitor R} (P : ActualCanonicalParent.Data C)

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
    sqNorm (point P hc .deep)≤(5*upperRadius-1)^2 := by
  rw [point,mirror_norm,←length_sq]
  exact pow_le_pow_left₀ (length_nonneg _) (C.oneDeep_eccentricity hd) 2

theorem actual_unique (hc : C.ownerCycle.count=17) (hk : P.D.size=9) (hd : C.blockDeep.card=1)
    (i : Fin 10) : centralLabel P i.val=P.physical (OneDeepCoreCanonicalBinding.label C.ownerCycle.count 9 i) := by
  by_cases h : i.val=9
  · let q : Fin C.blockDeep.card := ⟨0,by omega⟩
    have orig := ActualCanonicalTarget.physical_deep C P.D P.hsize P.A.f P.A.base P.A.reverse q
    change P.physical (CanonicalOII.label (C.ownerCycle.count+P.D.size+q.val))=CentralBlockLabels.deep C q at orig
    have hq : q.val=0 := rfl
    rw [hq,Nat.add_zero,hk,OneDeepPhysicalLabels.unique_numbered_deep C hd] at orig
    rw [centralLabel,ite_eq_left h]
    simpa only [OneDeepCoreCanonicalBinding.label,h] using orig.symm
  · simp only [centralLabel,ite_eq_right h,hc,OneDeepCoreCanonicalBinding.label]

theorem face_of_core (hc : C.ownerCycle.count=17) (hk : P.D.size=9) (hd : C.blockDeep.card=1)
    (i : Fin 2002) (adj : ∀ a b : Fin 10, (OneDeepCoreFramesNineData.original i).adj a b=true ↔
      VoronoiAdjacent C.centers (P.physical (OneDeepCoreCanonicalBinding.label C.ownerCycle.count 9 a))
        (P.physical (OneDeepCoreCanonicalBinding.label C.ownerCycle.count 9 b)))
    (k : Nat) (a b c : Fin 10) (ids : centralIndices k=[a.val,b.val,c.val])
    (ab : (OneDeepCoreFramesNineData.original i).adj a b=true)
    (bc : (OneDeepCoreFramesNineData.original i).adj b c=true)
    (ca : (OneDeepCoreFramesNineData.original i).adj c a=true) : RealFace P k := by
  have physical (x y : Fin 10) (e : (OneDeepCoreFramesNineData.original i).adj x y=true) :
      VoronoiAdjacent C.centers (centralLabel P x.val) (centralLabel P y.val) := by
    simpa only [actual_unique P hc hk hd] using (adj x y).1 e
  obtain ⟨f,faces⟩ := C.clique_has_actual_face (physical _ _ ab) (physical _ _ bc) (physical _ _ ca)
  refine ⟨f,?_⟩
  intro t ht
  rw [ids] at ht
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl|rfl|rfl <;> simp [faces]

end
end DiskCovering.N27.Classification.Area17.Star
