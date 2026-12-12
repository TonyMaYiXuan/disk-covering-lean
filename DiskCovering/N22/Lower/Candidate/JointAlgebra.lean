module

public import DiskCovering.N22.Lower.Candidate.JointNetwork
public import DiskCovering.N22.Lower.Candidate.BivariatePolynomial

@[expose] public section

/-!
An integer-polynomial model of the same 64-vertex network.  Multiplication
of every rod weight by 4*cosHalf^2 clears all weight denominators.  Coordinates
below are the physical coordinates divided by radius, not a different graph.

The polynomial certificate is reduced modulo the two proved identities
c^2+s^2=1 and 64*c^6-80*c^4+24*c^2-1=0.  This permits exact force balances,
including the wrap from sector 6 to sector 0, without an interval equality.
-/

namespace DiskCovering.N22.Lower.Candidate.Joint
open Root (anchors angleRotation cosHalf cosHalf_pos halfAngle halfAngle_unit orbit orbit_anchorAfter orbit_succ orbit_zero sinHalf sinHalf_pos)
open Energy.Graph (divergence scalarDivergence weightedForce)
open Geometry.Basic (Rotation vsmul vsub)
open scoped BigOperators
open DiskCovering.N22.Lower.Candidate.BivariatePolynomial

namespace Polynomial

abbrev PPoint := BPoly × BPoly
def C : BPoly := [[0,1]]
def S : BPoly := [[],[1]]
def con (n : ℤ) : BPoly := [[n]]
def add := bPolyAdd
def sub := bPolySub
def mul := bPolyMul
def pow := bPolyPow
def neg := bPolyNeg
def scale (n : ℤ) (p : BPoly) : BPoly := mul (con n) p
def xx : BPoly := pow C 2
def pp0 : BPoly := mul (sub (scale 4 xx) (con 3)) (sub (scale 12 xx) (con 2))
def pp1 : BPoly := sub (add (scale (-16) (pow xx 2)) (scale 20 xx)) (con 2)
def pp2 : BPoly := mul (scale 4 xx) (sub (scale 4 xx) (con 3))
def bb : BPoly := sub (scale 4 xx) (con 2)

def localCenter : Fin 6 → PPoint :=
  ![(con 0,con 0),
    (scale 2 C,con 0),
    (mul (scale 2 C) (sub (scale 2 xx) (con 1)),mul (scale 4 xx) S),
    (scale 4 C,con 0),
    (mul (scale 4 C) (sub (scale 2 xx) (con 1)),mul (scale 8 xx) S),
    (scale 4 (pow C 3),mul (scale 4 xx) S)]

def localWitness : Fin 4 → PPoint :=
  ![(C,S),
    (mul (sub (scale 4 xx) (con 1)) C,mul (sub (scale 4 xx) (con 1)) S),
    (scale 3 C,S),
    (mul (sub (scale 4 xx) (con 1)) C,mul (add (scale 4 xx) (con 1)) S)]

def localAnchor : PPoint :=
  (mul C (add (con 1) (scale 4 xx)),mul S (sub (scale 4 xx) (con 1)))
def localAnchorAfter : PPoint :=
  (mul C (sub (scale 8 xx) (con 3)),mul S (sub (scale 8 xx) (con 1)))

def rotateStep (p : PPoint) : PPoint :=
  let u := sub (scale 2 xx) (con 1)
  let v := scale 2 (mul C S)
  (sub (mul u p.1) (mul v p.2),add (mul v p.1) (mul u p.2))

def rotate : ℕ → PPoint → PPoint
  | 0,p => p
  | j+1,p => rotate j (rotateStep p)

def position : Vertex → PPoint
  | Sum.inl i =>
      if i.val=0 then localCenter 0
      else if i.val<8 then rotate (i.val-1) (localCenter 1)
      else if i.val<15 then rotate (i.val-8) (localCenter 3)
      else rotate (i.val-15) (localCenter 5)
  | Sum.inr (Sum.inl f) => rotate (f.val/4) (localWitness (faceKind f))
  | Sum.inr (Sum.inr e) => rotate (e.val/2)
      (if e.val%2=0 then localAnchor else localAnchorAfter)

def scaledFaceWeight (f : Fin 28) (k : Fin 3) : BPoly :=
  let t := (![pp0,pp1,pp2,pp2] : Fin 4 → BPoly) (faceKind f)
  let l := (![![bb,con 1,con 1],![con 1,bb,con 1],
    ![bb,con 1,con 1],![bb,con 1,con 1]] : Fin 4 → Fin 3 → BPoly) (faceKind f) k
  mul t l

def scaledAnchorWeight (e : Fin 14) (k : Fin 2) : BPoly :=
  let bWeight := scale 4 xx
  let mWeight := sub (scale 8 xx) (con 2)
  if e.val%2=0 then (![bWeight,mWeight] : Fin 2 → BPoly) k
  else (![mWeight,bWeight] : Fin 2 → BPoly) k

def scaledWeight : Rod → BPoly
  | Sum.inl (f,k) => scaledFaceWeight f k
  | Sum.inr (e,k) => scaledAnchorWeight e k

def sum : (n : ℕ) → (Fin n → BPoly) → BPoly
  | 0,_ => []
  | n+1,p => add (p 0) (sum n (fun i => p i.succ))

def sumRods (p : Rod → BPoly) : BPoly :=
  add (sum 28 (fun f => sum 3 (fun k => p (Sum.inl (f,k)))))
    (sum 14 (fun e => sum 2 (fun k => p (Sum.inr (e,k)))))

def edgeForce (e : Rod) : PPoint :=
  (mul (scaledWeight e) (sub (position (endpoints e).1).1 (position (endpoints e).2).1),
   mul (scaledWeight e) (sub (position (endpoints e).1).2 (position (endpoints e).2).2))

def divergence (v : Vertex) : PPoint :=
  (sub (sumRods (fun e => if (endpoints e).1=v then (edgeForce e).1 else con 0))
       (sumRods (fun e => if (endpoints e).2=v then (edgeForce e).1 else con 0)),
   sub (sumRods (fun e => if (endpoints e).1=v then (edgeForce e).2 else con 0))
       (sumRods (fun e => if (endpoints e).2=v then (edgeForce e).2 else con 0)))

def load (v : Vertex) : PPoint :=
  match v with
  | Sum.inr (Sum.inr _) => (mul bb (position v).1,mul bb (position v).2)
  | _ => (con 0,con 0)

def circleRelation : BPoly := [[-1,0,1],[],[1]]
def cosineRelation : BPoly := [[-1,0,24,0,-80,0,64]]

noncomputable def eval (p : BPoly) (c s : ℝ) : ℝ := evalBPoly p s c
noncomputable def evalPoint (p : PPoint) (c s : ℝ) : Point := (eval p.1 c s,eval p.2 c s)

@[simp] theorem eval_C (c s : ℝ) : eval C c s=c := by
  simp [eval,C,evalBPoly,evalRPoly,dataListEval]
@[simp] theorem eval_S (c s : ℝ) : eval S c s=s := by
  simp [eval,S,evalBPoly,evalRPoly,dataListEval]
@[simp] theorem eval_con (n : ℤ) (c s : ℝ) : eval (con n) c s=n := by
  simp [eval,con,evalBPoly,evalRPoly,dataListEval]
@[simp] theorem eval_add (p q : BPoly) (c s : ℝ) :
    eval (add p q) c s=eval p c s+eval q c s := evalBPoly_add p q s c
@[simp] theorem eval_sub (p q : BPoly) (c s : ℝ) :
    eval (sub p q) c s=eval p c s-eval q c s := evalBPoly_sub p q s c
@[simp] theorem eval_mul (p q : BPoly) (c s : ℝ) :
    eval (mul p q) c s=eval p c s*eval q c s := evalBPoly_mul p q s c
@[simp] theorem eval_pow (p : BPoly) (n : ℕ) (c s : ℝ) :
    eval (pow p n) c s=eval p c s^n := evalBPoly_pow p n s c
@[simp] theorem eval_scale (n : ℤ) (p : BPoly) (c s : ℝ) :
    eval (scale n p) c s=n*eval p c s := by simp [scale]

theorem eval_sum (n : ℕ) (p : Fin n → BPoly) (c s : ℝ) :
    eval (sum n p) c s=∑ i,eval (p i) c s := by
  induction n with
  | zero => simp [sum,eval,evalBPoly,dataListEval]
  | succ n ih => simp [sum,Fin.sum_univ_succ,ih]

theorem eval_sumRods (p : Rod → BPoly) (c s : ℝ) :
    eval (sumRods p) c s=∑ e,eval (p e) c s := by
  simp [sumRods,eval_sum,Fintype.sum_sum_type,Fintype.sum_prod_type]

noncomputable def realStep (c s : ℝ) (p : Point) : Point :=
  ((2*c^2-1)*p.1-2*c*s*p.2,2*c*s*p.1+(2*c^2-1)*p.2)
noncomputable def realRotate (c s : ℝ) : ℕ → Point → Point
  | 0,p => p
  | j+1,p => realRotate c s j (realStep c s p)

theorem eval_rotateStep (p : PPoint) (c s : ℝ) :
    evalPoint (rotateStep p) c s=realStep c s (evalPoint p c s) := by
  apply Prod.ext <;> (simp [evalPoint,rotateStep,realStep,xx]; ring_nf; simp)

theorem eval_rotate (j : ℕ) (p : PPoint) (c s : ℝ) :
    evalPoint (rotate j p) c s=realRotate c s j (evalPoint p c s) := by
  induction j generalizing p with
  | zero => rfl
  | succ j ih => simp only [rotate,realRotate,ih,eval_rotateStep]

theorem realRotate_smul (j : ℕ) (c s r : ℝ) (p : Point) :
    realRotate c s j (vsmul r p)=vsmul r (realRotate c s j p) := by
  induction j generalizing p with
  | zero => rfl
  | succ j ih =>
      have hs : realStep c s (vsmul r p)=vsmul r (realStep c s p) := by
        apply Prod.ext <;> dsimp [realStep,vsmul] <;> ring
      simp only [realRotate,hs,ih]

theorem orbit_eq_realRotate (j : ℕ) (p : Point) :
    orbit j p=realRotate cosHalf sinHalf j p := by
  induction j generalizing p with
  | zero => exact orbit_zero p
  | succ j ih =>
      rw [orbit_succ,realRotate,ih]
      congr 1
      have hc := Real.cos_two_mul halfAngle
      have hs := Real.sin_two_mul halfAngle
      apply Prod.ext <;>
        (simp [angleRotation,Geometry.Basic.Rotation.apply,realStep,hc,hs,cosHalf,sinHalf]; ring_nf; simp)

theorem eval_localCenter (k : Fin 6) (c s : ℝ) :
    evalPoint (localCenter k) c s=Root.Construction.localCenters c s 1 k := by
  fin_cases k <;> apply Prod.ext <;>
    norm_num [evalPoint,localCenter,xx,Root.Construction.localCenters,Root.Construction.a0,
      Root.Construction.a1,Root.Construction.b0,Root.Construction.b1,Root.Construction.mid]

theorem eval_localWitness (k : Fin 4) (c s : ℝ) :
    evalPoint (localWitness k) c s=Root.Construction.witness c s 1 k := by
  fin_cases k <;> apply Prod.ext <;>
    norm_num [evalPoint,localWitness,xx,Root.Construction.witness]

theorem localCenter_smul (k : Fin 6) (c s r : ℝ) :
    vsmul r (Root.Construction.localCenters c s 1 k)=Root.Construction.localCenters c s r k := by
  fin_cases k <;> apply Prod.ext <;>
    norm_num [vsmul,Root.Construction.localCenters,Root.Construction.a0,Root.Construction.a1,
      Root.Construction.b0,Root.Construction.b1,Root.Construction.mid] <;> ring

theorem localWitness_smul (k : Fin 4) (c s r : ℝ) :
    vsmul r (Root.Construction.witness c s 1 k)=Root.Construction.witness c s r k := by
  fin_cases k <;> apply Prod.ext <;> norm_num [vsmul,Root.Construction.witness] <;> ring

theorem eval_localAnchor (c s r : ℝ) :
    vsmul r (evalPoint localAnchor c s)=Root.Construction.anchor c s r := by
  apply Prod.ext <;> simp [evalPoint,localAnchor,xx,vsmul,Root.Construction.anchor] <;> ring

theorem eval_localAnchorAfter (c s r : ℝ) :
    vsmul r (evalPoint localAnchorAfter c s)=Root.Construction.anchorAfter c s r := by
  apply Prod.ext <;> simp [evalPoint,localAnchorAfter,xx,vsmul,
    Root.Construction.anchorAfter] <;> ring

/-- Exact binding of all polynomial coordinates to the already proved cover. -/
theorem position_binding (v : Vertex) :
    vsmul radius (evalPoint (position v) cosHalf sinHalf)=candidate.realization v := by
  rcases v with i | (f | e)
  · dsimp [position,candidate,DiskCovering.N22.Lower.Candidate.Joint.DistanceInterface.realization]
    unfold centers Root.centers
    split_ifs
    · simp [evalPoint,vsmul,localCenter]
    all_goals
      rw [eval_rotate,eval_localCenter,← realRotate_smul,localCenter_smul,← orbit_eq_realRotate]
      rfl
  · dsimp [position,candidate,DiskCovering.N22.Lower.Candidate.Joint.DistanceInterface.realization,Upper.faceWitness]
    rw [eval_rotate,eval_localWitness,← realRotate_smul,localWitness_smul,
      ← orbit_eq_realRotate]
    rfl
  · dsimp [position,candidate,DiskCovering.N22.Lower.Candidate.Joint.DistanceInterface.realization]
    unfold anchors
    split_ifs with he
    · rw [eval_rotate,← realRotate_smul,eval_localAnchor,← orbit_eq_realRotate]
    · rw [eval_rotate,← realRotate_smul,eval_localAnchorAfter,← orbit_eq_realRotate]
      exact orbit_anchorAfter (e.val/2)

theorem scaledWeight_binding (e : Rod) :
    eval (scaledWeight e) cosHalf sinHalf=4*x*weight e := by
  rcases e with ⟨f,k⟩ | ⟨e,k⟩
  · dsimp only [scaledWeight, scaledFaceWeight, weight, faceScale, barycentricWeight]
    generalize faceKind f = q
    fin_cases q <;> fin_cases k <;>
      simp [pp0,pp1,pp2,bb,xx,t₀,t₁,t₂,b,a,x] <;>
      field_simp [cosHalf_pos.ne'] <;> ring_nf <;> simp
  · dsimp [scaledWeight,scaledAnchorWeight,weight,anchorWeight]
    split_ifs <;> fin_cases k <;> simp [xx,wM,x] <;>
      field_simp [cosHalf_pos.ne'] <;> ring

private theorem eval_ite (h : Prop) [Decidable h] (p q : BPoly) (c s : ℝ) :
    eval (if h then p else q) c s = if h then eval p c s else eval q c s := by
  split_ifs <;> rfl

/-- Evaluation of polynomial divergence is divergence of the very same rods. -/
theorem divergence_eval (v : Vertex) (c s : ℝ) :
    evalPoint (divergence v) c s = Energy.Graph.divergence
      (fun e => (endpoints e).1) (fun e => (endpoints e).2)
      (weightedForce endpoints (fun e => eval (scaledWeight e) c s)
        (fun u => evalPoint (position u) c s)) v := by
  apply Prod.ext <;>
    simp [evalPoint,divergence,eval_sumRods,edgeForce,Energy.Graph.divergence,
      scalarDivergence,weightedForce,vsmul,vsub,eval_ite]

theorem circleRelation_zero : eval circleRelation cosHalf sinHalf=0 := by
  have h := halfAngle_unit
  norm_num [eval,circleRelation,evalBPoly,evalRPoly,dataListEval]
  nlinarith

theorem cosine_relation : 64*cosHalf^6-80*cosHalf^4+24*cosHalf^2-1=0 := by
  have hc4 : Real.cos (4*halfAngle)=8*cosHalf^4-8*cosHalf^2+1 := by
    rw [show (4:ℝ)*halfAngle=2*(2*halfAngle) by ring,Real.cos_two_mul,
      Real.cos_two_mul]
    dsimp [cosHalf]
    ring
  have hs4 : Real.sin (4*halfAngle)=4*sinHalf*cosHalf*(2*cosHalf^2-1) := by
    rw [show (4:ℝ)*halfAngle=2*(2*halfAngle) by ring,Real.sin_two_mul,
      Real.sin_two_mul,Real.cos_two_mul]
    dsimp [cosHalf,sinHalf]
    ring
  have hz : Real.sin (7*halfAngle)=0 := by
    rw [show (7:ℝ)*halfAngle=Real.pi by unfold halfAngle; ring]
    exact Real.sin_pi
  have hs2 : sinHalf^2=1-cosHalf^2 := by linarith [halfAngle_unit]
  have he : Real.sin (7*halfAngle)=
      sinHalf*(64*cosHalf^6-80*cosHalf^4+24*cosHalf^2-1) := by
    rw [show (7:ℝ)*halfAngle=3*halfAngle+4*halfAngle by ring,
      Real.sin_add,Real.sin_three_mul,Real.cos_three_mul,hc4,hs4]
    change (3*sinHalf-4*sinHalf^3)*(8*cosHalf^4-8*cosHalf^2+1)+
      (4*cosHalf^3-3*cosHalf)*(4*sinHalf*cosHalf*(2*cosHalf^2-1)) = _
    have hs3 : sinHalf^3=sinHalf*(1-cosHalf^2) := by
      calc sinHalf^3=sinHalf*sinHalf^2 := by ring
           _ = _ := by rw [hs2]
    rw [hs3]
    ring
  rw [he] at hz
  exact (mul_eq_zero.mp hz).resolve_left sinHalf_pos.ne'

theorem cosineRelation_zero : eval cosineRelation cosHalf sinHalf=0 := by
  have h := cosine_relation
  norm_num [eval,cosineRelation,evalBPoly,evalRPoly,dataListEval]
  nlinarith

end Polynomial
end DiskCovering.N22.Lower.Candidate.Joint
