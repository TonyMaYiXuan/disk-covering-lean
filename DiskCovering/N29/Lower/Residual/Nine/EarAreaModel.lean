module

public import DiskCovering.N29.Lower.Residual.Nine.EarPure
public import DiskCovering.N29.Lower.Residual.Twelve.AreaConsumer

@[expose] public section

namespace DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area
open DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf (action sound)
open Bridge.Receiver.BridgeLeaf (Slot finish ownerAt)
open Geometry.Basic (cross dot sqNorm)
open Geometry.Radial (sqDist_swap)
open Geometry.Rod (orient)
open DiskCovering.N29.Lower.Classification Classification.OriginalArea DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.Irregular DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows Classification.Receiver.BridgeLeaf.Twelve.Irregular.AreaRows Fin.NatCast
open Geometry.UnitDiskVoronoi (boundaryPoint boundaryPoint_period_one)
open scoped BigOperators Classical
noncomputable section

def earTriple (i : Slot) : Triple := (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.O (i-1),DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.O i,DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.O (i+1))
def keptTriple (w : Slot→ℕ) (i : Slot) : Triple :=
  (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.O i,DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.O (finish i (decide (w (i+1)=0))),DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.V (cursor w (i.val+1):S))
def faces (w : Slot→ℕ) : List Triple :=
  let I:=List.finRange 17
  ((I.filter (fun i => w i==0)).map earTriple)++((I.filter (fun i => w i != 0)).map (keptTriple w))++
    I.flatMap (fun i => (List.range (w i-1)).map (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.ss w i))
def table (w : Slot→ℕ) : Vector Triple 26 :=
  let a:=(faces w).toArray
  Vector.ofFn (fun j => a.getD j.val (0,0,0))

variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim}
variable {A : PhysicalDiagram d mark r} {Q : Finset (Fin n)} {hb : (positiveOwners d).card=17}
variable {P : ShellPatch (positiveOwners d) Q A.labels.1} {hs : P.size=9} {B : Placed A Q hb P hs}

def point (K : Canonical B) (i : Fin n) := DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient K.action.1 (d i)
def phasePoint (K : Canonical B) (i : Slot) := DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient K.action.1 (K.anchor i)

private theorem periodic (v : Slot→ℝ) (i j : Slot) :
    boundaryPoint (DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.Census.arc v i j)=boundaryPoint (v j-v i) := by
  by_cases h : j.val< i.val <;> simp [DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.Census.arc,Bridge.Receiver.BridgeLeaf.Window.wrap,h,boundaryPoint_period_one]

private theorem phase_raw (v : Slot→ℝ) (i j : Slot) :
    (dot (boundaryPoint (v i)) (boundaryPoint (v j)),cross (boundaryPoint (v i)) (boundaryPoint (v j)))=
      boundaryPoint (DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.Census.arc v i j) := by
  rw [periodic]
  ext <;> dsimp [dot,cross,boundaryPoint] <;>
    rw [show 2*Real.pi*(v j-v i)=2*Real.pi*v j-2*Real.pi*v i by ring] <;>
    simp only [Real.cos_sub,Real.sin_sub] <;> ring

theorem anchor_phase (K : Canonical B) (i j : Slot) :
    (dot (phasePoint K i) (phasePoint K j),cross (phasePoint K i) (phasePoint K j))=
      boundaryPoint (DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.Census.arc (turns K) i j) := by
  let a := K.action
  let v := Bridge.Receiver.BridgeLeaf.Window.turn A hb
  rw [show DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.Census.arc (turns K) i j=DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.Census.arc v (DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.Census.first a.1 a.2 i j) (DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.Census.last a.1 a.2 i j)
      from DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.Census.lift_arc _ _ _ _ _,←phase_raw]
  have id (k : Slot) : K.anchor k=boundaryPoint (v (DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.Census.endpoint a.1 a.2 k)) := rfl
  cases h : a.1
  · simp only [phasePoint,DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient,show K.action.1=false from h,h,ite_false,Bool.false_eq_true,
      DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.Census.first,DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.Census.last,id]
  · simp only [phasePoint,DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient,show K.action.1=true from h,h,ite_true,DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.Census.first,DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.Census.last,id]
    ext <;> dsimp [dot,cross,DiskCovering.N29.Lower.Residual.Receiver.mirror,Geometry.Circle.mirror] <;> ring

theorem handover (K : Canonical B) (hc : covers n d r) (i : Slot) :
    sqNorm (phasePoint K i)=1 ∧ sqDist (phasePoint K i) (point K (K.o i))=sqDist (phasePoint K i) (point K (K.o (i+1))) ∧
      sqDist (phasePoint K i) (point K (K.o i))≤r^2 := by
  let a := K.action
  let p := side a i
  let O := fun k : Slot => d (ownerAt A hb k)
  have identities := (by decide : ∀ a : OwnerAction,∀ i : Slot,Bridge.Receiver.BridgeLeaf.Window.next17 (side a i)=DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.Census.endpoint a.1 a.2 i ∧
    (if a.1 then own a (i+1)=side a i ∧ own a i=Bridge.Receiver.BridgeLeaf.Window.next17 (side a i)
     else own a i=side a i ∧ own a (i+1)=Bridge.Receiver.BridgeLeaf.Window.next17 (side a i))) a i
  have h := A.arcs.closed_arcs.switch_incidence hc (finCongr hb.symm p)
  have t : K.anchor i=switchPoint A.turns (finCongr hb.symm p) := by
    rw [A.arcs.closed_arcs.switch_next,Bridge.Receiver.BridgeLeaf.Window.castNext,identities.1];rfl
  rw [←t,Bridge.Receiver.BridgeLeaf.Window.castNext] at h
  change sqNorm (K.anchor i)=1 ∧ sqDist (K.anchor i) (O p)=sqDist (K.anchor i) (O (Bridge.Receiver.BridgeLeaf.Window.next17 p)) ∧
    sqDist (K.anchor i) (O p)≤r^2 at h
  have un (f : Bool) (x : Point) : sqNorm (DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient f x)=sqNorm x := by
    cases f
    · rfl
    · dsimp [DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient,Geometry.Circle.mirror,DiskCovering.N29.Lower.Residual.Receiver.mirror,sqNorm]
      ring
  simp only [phasePoint,point,un,DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.dist_orient]
  change sqNorm (K.anchor i)=1 ∧ sqDist (K.anchor i) (O (own a i))=sqDist (K.anchor i) (O (own a (i+1))) ∧
    sqDist (K.anchor i) (O (own a i))≤r^2
  by_cases b : a.1=true
  · have pairs : own a (i+1)=p ∧ own a i=Bridge.Receiver.BridgeLeaf.Window.next17 p := by simpa only [b,ite_true] using identities.2
    rw [pairs.1,pairs.2]
    exact ⟨h.1,h.2.1.symm,h.2.1 ▸ h.2.2⟩
  · have pairs : own a i=p ∧ own a (i+1)=Bridge.Receiver.BridgeLeaf.Window.next17 p := by simpa only [ite_eq_right b] using identities.2
    rw [pairs.1,pairs.2];exact h

def placement (K : Canonical B) (w : Face→Point) (i : Node) :=
  if h : i.val<17 then phasePoint K ⟨i.val,h⟩ else if h : i.val<43 then
    point K (K.label ⟨i.val-17,by omega⟩) else w ⟨i.val-43,by omega⟩
@[simp] theorem q_at (K : Canonical B) (w : Face→Point) (i : Slot) : placement K w (q i)=phasePoint K i := by
  simp [placement,q,i.isLt]
@[simp] theorem center_at (K : Canonical B) (w : Face→Point) (i : Site) :
    placement K w (center i)=point K (K.label i) := by
  have h : 17+i.val<43 := by omega
  simp [placement,center,h]
@[simp] theorem witness_at (K : Canonical B) (w : Face→Point) (j : Face) : placement K w (witness j)=w j := by
  simp [placement,witness,show ¬43+j.val<17 by omega]

theorem source_placement (K : Canonical B) (t : Vector Triple 26) (valid : (∀ j,DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.vertices (t.get j)∈annulus K.w)) (hc : covers n d r) :
    ∃ w : Face→Point,∀ j k,
      sqDist (placement K w (witness j)) (placement K w (center (atSite (t.get j) k)))≤r^2 ∧
      sqDist (placement K w (witness j)) (placement K w (center (atSite (t.get j) k)))=
        sqDist (placement K w (witness j)) (placement K w (center (atSite (t.get j) 0))) := by
  choose u hu using fun j => DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.Irregular.face_data hc (K.faces (valid j))
  let w := fun j => DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient K.action.1 (u j)
  refine ⟨w,fun j k => ?_⟩
  have mem (k : Fin 3) : K.label (atSite (t.get j) k)∈(DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.vertices (t.get j)).image (K.label) := by
    apply Finset.mem_image_of_mem
    fin_cases k <;> simp [atSite,DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.vertices]
  simp only [center_at,witness_at,w,point,DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.dist_orient,sqDist_swap (u j)]
  exact ⟨(hu j).2.1 _ (mem k),(hu j).2.2 _ (mem k) _ (mem 0)⟩

def hi (w : Slot→ℕ) (i j : Slot) : ℚ := (Exact.Root.IntegerDifferenceClosure.matrixGet (2*DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Screen.den) (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Screen.closed w) i j:ℚ)/DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Screen.den+Bridge.Receiver.BridgeLeaf.Window.wrap i j
def lo (w : Slot→ℕ) (i j : Slot) : ℚ := -(Exact.Root.IntegerDifferenceClosure.matrixGet (2*DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Screen.den) (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Screen.closed w) j i:ℚ)/DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Screen.den+Bridge.Receiver.BridgeLeaf.Window.wrap i j

theorem phase_cap (K : Canonical B) (hc : covers n d r) (hu : r≤(Root.cap:ℝ)) (i j : Slot) (p : Phase)
    (H : p.checked=true ∧ p.lo≤lo K.w i j ∧ hi K.w i j≤p.hi) :
    -(p.c:ℝ)*dot (phasePoint K i) (phasePoint K j)-(p.s:ℝ)*cross (phasePoint K i) (phasePoint K j)≤(p.intercept:ℝ) := by
  have a := DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Screen.distance_bounds K hc hu i j
  have b := DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Screen.distance_bounds K hc hu j i
  have u : (p.lo:ℝ)≤DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.Census.arc (turns K) i j := by
    have l : (p.lo:ℝ)≤(lo K.w i j:ℝ) := by exact_mod_cast H.2.1
    unfold lo at l;push_cast at l
    unfold DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.Census.arc;norm_num [DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Screen.den] at a b l ⊢;linarith only [b,l]
  have v : DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.Census.arc (turns K) i j≤(p.hi:ℝ) := by
    have l : (hi K.w i j:ℝ)≤(p.hi:ℝ) := by exact_mod_cast H.2.2
    unfold hi at l;push_cast at l
    unfold DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.Census.arc;norm_num [DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Screen.den] at a b l ⊢;linarith only [a,l]
  have e:=anchor_phase K i j
  have c:=congrArg Prod.fst e
  have s:=congrArg Prod.snd e
  change dot (phasePoint K i) (phasePoint K j)=Real.cos _ at c
  change cross (phasePoint K i) (phasePoint K j)=Real.sin _ at s
  rw [c,s];exact p.sound H.1 u v

end
end DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area
