module

public import DiskCovering.N30.Lower.B18.TwoEarsFan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle

@[expose] public section

namespace DiskCovering.N30.Lower.B18.TwoEars.Fan
open Root (upperRadius upperRadiusQ)
open DiskCovering.Geometry.Rod (orient)
open DiskCovering.Geometry.Basic (cross length vsub)
open DiskCovering.Geometry.Radial (RadialStrictVoronoiCover)
open DiskCovering.N30.Lower.Classification Classification.ShortCaps Classification.B17Profile.Path.SeventeenProfile Classification.B17Profile.SeventeenProfile Classification.B17Profile.SevenArc.SeventeenProfile Classification.B17Profile.Outer.SeventeenProfile
open B16.StarFaceGeometry DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.UnitDiskVoronoi DiskCovering.Geometry.Rod.TwoLayerBoundaryCount
open DiskCovering.Geometry.FiniteComplex.FiniteBoundaryIntegral DiskCovering.Geometry.FiniteComplex.FiniteSectorPacking DiskCovering.Geometry.Wheel.PolarChordDistance DiskCovering.Geometry.UnitDiskVoronoi.VoronoiFaceOrientation DiskCovering.Geometry.Basic.VectorAngle DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler
open Classification.BoundaryFacePrices (face)
open scoped Classical BigOperators
noncomputable section

def phase (v : Point) : ℝ:=if h : 0<length v then (exists_phase h).choose else 0

theorem represented {v : Point} (h : 0<length v) : v=polarPoint (length v) (phase v):=by
  rw [phase,dite_eq_left h]
  exact (exists_phase h).choose_spec.2

theorem positive_mod {a b : Point} (h : 0<cross a b) :
    ((angle a b:ℝ):Real.Angle)=(phase b:Real.Angle)-(phase a:Real.Angle):=by
  obtain ⟨an,bn⟩:=lengths_pos_of_cross_pos h
  have eq:=(second_endpoint_phase h (represented an)).symm.trans (represented bn)
  have cos : Real.cos (phase a+angle a b)=Real.cos (phase b):=mul_left_cancel₀ bn.ne' (congrArg Prod.fst eq)
  have sin : Real.sin (phase a+angle a b)=Real.sin (phase b):=mul_left_cancel₀ bn.ne' (congrArg Prod.snd eq)
  have turn:=Real.Angle.cos_sin_inj cos sin
  rw [Real.Angle.coe_add] at turn
  apply eq_sub_iff_add_eq.mpr
  simpa only [add_comm] using turn

variable {n : ℕ} {R : ℝ} (D : RadialStrictVoronoiCover n R)
def ray (z v : Fin D.m) : ℝ:=phase (vsub (D.center v) (D.center z))
def toll (z : Fin D.m) (e : Fin D.m×Fin D.m) : ℝ:=
  (if e.2=z then ray D z e.1 else 0)-(if e.1=z then ray D z e.2 else 0)

theorem face_mod (z : Fin D.m) (f : D.Face) :
    ((angleAt z f:ℝ):Real.Angle)=((∑e∈directedEdges (positiveTriangle f),toll D z e:ℝ):Real.Angle):=by
  let t:=positiveTriangle f
  obtain ⟨uab,ubc,uca⟩:=positiveTriangle_valid D.normalizedCover f
  have ab : t.a≠t.b:=uab.ne
  have bc : t.b≠t.c:=ubc.ne
  have ca : t.c≠t.a:=uca.ne
  have ma : t.a∈f.val:=by rw [←positiveTriangle_vertices];simp [t,DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices]
  have mb : t.b∈f.val:=by rw [←positiveTriangle_vertices];simp [t,DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices]
  have mc : t.c∈f.val:=by rw [←positiveTriangle_vertices];simp [t,DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices]
  have ori : 0<orient (D.center t.a) (D.center t.b) (D.center t.c):=positiveTriangle_positive D.normalizedCover f
  have B : 0<orient (D.center t.b) (D.center t.c) (D.center t.a):=by rw [orient_rotate (D.center t.a) (D.center t.b) (D.center t.c)];exact ori
  have C : 0<orient (D.center t.c) (D.center t.a) (D.center t.b):=by rw [orient_rotate (D.center t.b) (D.center t.c) (D.center t.a)];exact B
  change _=((∑e∈directedEdges t,toll D z e:ℝ):Real.Angle)
  rw [directedEdges,Finset.sum_insert (by simp [ab,ca.symm]),Finset.sum_pair (by intro eq;exact bc (congrArg Prod.fst eq))]
  by_cases a : z=t.a
  · subst z
    rw [named_angle ma mb mc ab ca.symm bc]
    simpa [toll,ray,ab.symm,ca,vertexAngle,Real.Angle.coe_sub,sub_eq_add_neg,add_comm,add_left_comm,add_assoc] using
      positive_mod (a:=vsub (D.center t.b) (D.center t.a)) (b:=vsub (D.center t.c) (D.center t.a)) ori
  by_cases b : z=t.b
  · subst z
    rw [named_angle mb mc ma bc ab.symm ca]
    simpa [toll,ray,ab,bc.symm,vertexAngle,Real.Angle.coe_sub,sub_eq_add_neg,add_comm,add_left_comm,add_assoc] using
      positive_mod (a:=vsub (D.center t.c) (D.center t.b)) (b:=vsub (D.center t.a) (D.center t.b)) B
  by_cases c : z=t.c
  · subst z
    rw [named_angle mc ma mb ca bc.symm ab]
    simpa [toll,ray,ca.symm,bc,vertexAngle,Real.Angle.coe_sub,sub_eq_add_neg,add_comm,add_left_comm,add_assoc] using
      positive_mod (a:=vsub (D.center t.a) (D.center t.c)) (b:=vsub (D.center t.b) (D.center t.c)) C
  have miss : z∉f.val:=by simp [←positiveTriangle_vertices,t,DiskCovering.Geometry.FiniteComplex.FiniteLinkEuler.Triangle.vertices,a,b,c]
  simp [toll,angleAt,miss,Ne.symm a,Ne.symm b,Ne.symm c]

theorem full_mod (p z : Fin D.B) (next : N D p=z) :
    ((∑ f : D.Face,angleAt (O D z) f:ℝ):Real.Angle)=
      (ray D (O D z) (O D p):Real.Angle)-(ray D (O D z) (O D (N D z)):Real.Angle):=by
  let a:=ray D (O D z)
  let charge:=toll D (O D z)
  have sum:=sum_faces_eq_boundary (Finset.univ : Finset D.Face) (fun f=>directedEdges (positiveTriangle f)) charge
    (fun f _ g _ e h k=>directed_edge_unique D.normalizedCover f g e h k)
    (fun e _=>by dsimp only [charge,toll,Prod.swap];ring)
  rw [DiskCovering.Geometry.Radial.BoundaryFaceOrientation.full_boundary_eq_outer D.boundary D.normalizedCover D.rho_half,
    DiskCovering.Geometry.Radial.BoundaryFaceOrientation.outerEdges,Finset.sum_image (fun i _ j _ e=>D.boundary.owner_injective (congrArg Prod.fst e))] at sum
  have val (i : Fin D.B) : charge (O D i,O D (N D i))=
      (if i=p then a (O D i) else 0)-(if i=z then a (O D (N D i)) else 0):=by
    dsimp only [charge,toll,a]
    simp only [D.boundary.owner_injective.eq_iff]
    have same : (N D i=z) ↔ i=p:=by rw [←next,D.boundary.next_injective.eq_iff]
    simp only [same]
  simp only [val,Finset.sum_sub_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true] at sum
  change Real.Angle.coeHom (∑ f : D.Face,angleAt (O D z) f)=_
  rw [map_sum]
  calc
    _ = ∑ f : D.Face,Real.Angle.coeHom (∑e∈directedEdges (positiveTriangle f),charge e):=
      Finset.sum_congr rfl (fun f _=>face_mod D _ f)
    _ = _:=by rw [←map_sum,sum];rfl

theorem ear_directions {f : Subscribers D} {i : Fin D.B} (h : Ear D f.val i) :
    (angleAt (O D i) (face D i):Real.Angle)=
      (ray D (O D i) (O D (N D (N D i))):Real.Angle)-(ray D (O D i) (O D (N D i)):Real.Angle) ∧
    (angleAt (O D (N D (N D i))) (face D i):Real.Angle)=
      (ray D (O D (N D (N D i))) (O D (N D i)):Real.Angle)-(ray D (O D (N D (N D i))) (O D i):Real.Angle):=by
  let a:=O D i
  let b:=O D (N D i)
  let c:=O D (N D (N D i))
  let g:=face D i
  obtain ⟨ha,hb,ab⟩:=boundary_labels D i
  obtain ⟨_,hc,bc⟩:=boundary_labels D (N D i)
  rw [h.same] at hc
  have ac:=h.distinct
  have pos : 0<orient (D.center a) (D.center b) (D.center c):=
    DiskCovering.Geometry.Radial.BoundaryFaceOrientation.boundary_face_third_left D.boundary D.normalizedCover D.rho_half i g ha hb hc ac.symm bc.symm
  have rot : 0<orient (D.center c) (D.center a) (D.center b):=by
    rw [orient_rotate (D.center b) (D.center c) (D.center a),orient_rotate (D.center a) (D.center b) (D.center c)]
    exact pos
  rw [named_angle ha hb hc ab ac bc,named_angle hc ha hb ac.symm bc.symm ab]
  exact ⟨positive_mod pos,positive_mod rot⟩

def eta (z a : Fin D.B) : ℝ:=angle (vsub (0,0) (D.center (O D z))) (vsub (D.center (O D a)) (D.center (O D z)))

theorem positive_cut (hU : D.rho<upperRadius) {f : Subscribers D} {i : Fin D.B} (h : Ear D f.val i) :
    0<cross (D.center (O D i)) (D.center (O D (N D (N D i)))):=by
  have gpos (a : Fin D.B) : 0<Classification.OwnerTriangle.g D a:=by
    have pos:=Classification.OwnerEdgeGeometry.owner_gap_positive D a
    rw [show Classification.OwnerTriangle.g D a=DiskCovering.Geometry.Basic.SignedAngle.value (D.center (O D a)) (D.center (O D (N D a))) from rfl]
    rw [show DiskCovering.Geometry.Basic.SignedAngle.value (D.center (O D a)) (D.center (O D (N D a)))=
        angle (D.center (O D a)) (D.center (O D (N D a))) by simp [DiskCovering.Geometry.Basic.SignedAngle.value,pos.le]]
    exact (angle_pos_lt_pi_of_cross_pos pos).1
  have bound:=(Classification.OwnerTriangle.chord D i hU f.val h.endpoints.1 h.endpoints.2).2.2
  exact (mul_pos (by norm_num [Classification.OwnerTriangle.chordRate,Classification.OwnerTriangle.width,upperRadiusQ] : 0<(Classification.OwnerTriangle.chordRate:ℝ))
    (add_pos (gpos i) (gpos (N D i)))).trans_le bound

theorem lower_angle (z : Fin D.m) (f : D.Face) : 0≤angleAt z f:=by
  by_cases h : z∈f.val
  · exact (angle_domain h).1
  · simp [angleAt,h]

theorem sum_angle_cap (z : Fin D.m) : (∑ f : D.Face,angleAt z f)≤2*Real.pi:=by
  have same : (∑ f : D.Face,angleAt z f)=∑ f∈B16.StarFaceGeometry.star D.center z,angleAt z f:=
    (Finset.sum_subset (Finset.subset_univ _) (by intro f _ away;have miss : z∉f.val:=fun h=>away ((mem_star _ _).mpr h);simp [angleAt,miss])).symm
  rw [same,Finset.sum_subtype (B16.StarFaceGeometry.star D.center z) (fun f=>mem_star f z) (angleAt z)]
  calc
    _ = ∑ f : DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarBudget.IncidentFace D.center z,DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarBudget.faceAngle f:=by
      apply Finset.sum_congr rfl
      intro f _
      simp only [angleAt,dite_eq_left f.property]
    _ ≤ _:=DiskCovering.Geometry.UnitDiskVoronoi.VoronoiStarBudget.angle_budget D.normalizedCover z

theorem lift_mod {a b : ℝ} (a0 : 0≤a) (a1 : a≤2*Real.pi) (b0 : 0<b) (b1 : b<2*Real.pi)
    (modulo : (a:Real.Angle)=(b:Real.Angle)) : a=b:=by
  obtain ⟨k,hk⟩:=Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp modulo
  by_cases zero : k=0
  · subst k;simpa using (sub_eq_zero.mp (by simpa using hk) : a=b)
  by_cases pos : 0<k
  · have nz : (1:ℝ)≤(k:ℝ):=by exact_mod_cast (show (1:ℤ)≤k by omega)
    linarith only [hk,a1,b0,mul_le_mul_of_nonneg_left nz (by positivity : 0≤2*Real.pi)]
  · have neg : (k:ℝ)≤ -1:=by exact_mod_cast (show k≤(-1:ℤ) by omega)
    linarith only [hk,a0,b1,mul_le_mul_of_nonneg_left neg (by positivity : 0≤2*Real.pi)]

/-- The sum at the shared original owner includes precisely its incident
remaining faces. The bound is an equality even when the corner is reflex. -/
theorem corner_turn (hU : D.rho<upperRadius) {l r : Fin D.B} {f g : Subscribers D}
    (first : Ear D f.val l) (second : Ear D g.val r) (touch : N D (N D l)=r)
    (different : face D l≠face D r) :
    (∑ t∈(Finset.univ : Finset D.Face)\{face D l,face D r},angleAt (O D r) t)=eta D r l+eta D r (N D (N D r)):=by
  let S:=(Finset.univ : Finset D.Face)\{face D l,face D r}
  let z:=O D r
  let angleF:=angleAt (c:=D.center) z
  let o:=vsub (0,0) (D.center z)
  let a:=vsub (D.center (O D l)) (D.center z)
  let e:=vsub (D.center (O D (N D (N D r)))) (D.center z)
  have ca:=positive_cut D hU first
  rw [touch] at ca
  have ce:=positive_cut D hU second
  have left : 0<cross o a:=by dsimp only [o,a,z,cross,vsub] at *;linarith only [ca]
  have right : 0<cross e o:=by dsimp only [e,o,z,cross,vsub] at *;linarith only [ce]
  have aMod:=positive_mod left
  have eMod:=positive_mod right
  have inMod:=(ear_directions D first).2
  rw [touch] at inMod
  have outMod:=(ear_directions D second).1
  have full:=full_mod D (N D l) r touch
  have split:=Finset.sum_sdiff (Finset.subset_univ ({face D l,face D r}:Finset D.Face)) (f:=angleF)
  rw [Finset.sum_pair different] at split
  have circle : (∑t∈S,angleF t:ℝ)+(angleF (face D l)+angleF (face D r))=∑t,angleF t:=split
  have bound := sum_angle_cap D z
  apply lift_mod (Finset.sum_nonneg (fun t _=>lower_angle D _ t))
    (by linarith only [circle,bound,lower_angle D z (face D l),lower_angle D z (face D r)])
  · change 0<angle o a+angle o e
    rw [angle_symm o e]
    exact add_pos (angle_pos_lt_pi_of_cross_pos left).1 (angle_pos_lt_pi_of_cross_pos right).1
  · change angle o a+angle o e<2*Real.pi
    rw [angle_symm o e]
    linarith only [(angle_pos_lt_pi_of_cross_pos left).2,(angle_pos_lt_pi_of_cross_pos right).2]
  · have pay:=congrArg Real.Angle.coeHom circle
    change (((∑t∈S,angleF t:ℝ):Real.Angle)+((angleF (face D l):Real.Angle)+(angleF (face D r):Real.Angle)))=_ at pay
    change ((∑t∈S,angleF t:ℝ):Real.Angle)=(angle o a+angle o e:ℝ)
    rw [angle_symm o e,Real.Angle.coe_add,aMod,eMod]
    change (angleF (face D l):Real.Angle)=_ at inMod
    change (angleF (face D r):Real.Angle)=_ at outMod
    rw [inMod,outMod] at pay
    change _=((∑ f,angleAt (O D r) f:ℝ):Real.Angle) at pay
    rw [full] at pay
    let cost:Real.Angle:=(ray D z (O D (N D l)):Real.Angle)-(ray D z (O D l):Real.Angle)+
      ((ray D z (O D (N D (N D r)))):Real.Angle)-(ray D z (O D (N D r)):Real.Angle)
    have bill : ((∑ t∈S,angleF t:ℝ):Real.Angle)+cost=
        (ray D z (O D (N D l)):Real.Angle)-(ray D z (O D (N D r)):Real.Angle):=by
      convert pay using 1; dsimp only [cost,z]; abel
    calc
      _ = (((∑ t∈S,angleF t:ℝ):Real.Angle)+cost)-cost:=by abel
      _ = _:=by rw [bill];dsimp only [cost,ray,a,e,z];abel

def Turn {span : MixedSpan D} (A : TwoCuts D span) (z : Fin D.B) : Prop :=
  let s:=∑ f∈(Finset.univ : Finset D.Face)\layer D (Q D) 0,angleAt (O D z) f
  (z=A.j ∧ s=eta D z A.i+eta D z (N D (N D A.j))) ∨
  (z=A.i ∧ s=eta D z A.j+eta D z (N D (N D A.i)))

theorem actual_turn (hU : D.rho<upperRadius) {span : MixedSpan D} (A : TwoCuts D span)
    (z : Fin D.B) (touch : Touch D A z) : Turn D A z:=by
  rcases touch with ⟨h,rfl⟩|⟨h,rfl⟩
  · refine Or.inl ⟨rfl,?_⟩
    rw [A.original]
    exact corner_turn D hU A.first A.second h A.distinct
  · refine Or.inr ⟨rfl,?_⟩
    rw [A.original,Finset.pair_comm]
    exact corner_turn D hU A.second A.first h A.distinct.symm

end
end DiskCovering.N30.Lower.B18.TwoEars.Fan
