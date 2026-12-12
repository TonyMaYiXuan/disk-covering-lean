module

public import DiskCovering.N21.Lower.Classification.B14WheelCyclicTransport
meta import DiskCovering.N21.Lower.Classification.B14WheelCyclicTransport

@[expose] public section

/-!
Every retained B14 source face is bound to a real central face,
supporting face, or one of the three real faces of a two-unused-owner
fan. Owners omitted by a source remain separate original arc labels.
-/

namespace DiskCovering.N21.Lower.Classification.B14WheelFaces

open DiskCovering.N21.Lower.Residual Residual.B14WheelData
open scoped BigOperators

def gap (j : Fin 12) (i : Fin 6) : ℕ := (source j).word.getD i.val 0

def start (j : Fin 12) (i : Fin 6) : Fin 14 :=
  ⟨(∑ h : Fin 6,if h.val < i.val then 1 + gap j h else 0)%14,by omega⟩

def guard (j : Fin 12) (i : Fin 6) : Fin 14 :=
  start j i + ⟨(1+gap j i)%14,by omega⟩

def innerSite (i : Fin 6) : Fin 21 := ⟨1+i.val,by omega⟩
def ownerSite (i : Fin 14) : Fin 21 := ⟨7+i.val,by omega⟩

def centralSite (i : Fin 6) (h : Fin 3) : Fin 21 :=
  if h.val=0 then 0 else if h.val=1 then innerSite i else innerSite (i+1)

def supportSite (j : Fin 12) (i : Fin 6) (h : Fin 3) : Fin 21 :=
  if h.val=0 then ownerSite (guard j i)
  else if h.val=1 then innerSite i else innerSite (i+1)

def fanSite (j : Fin 12) (i : Fin 6) (t h : Fin 3) : Fin 21 :=
  if h.val=0 then innerSite i
  else if h.val=1 then ownerSite (start j i+⟨t.val,by omega⟩)
  else ownerSite (start j i+⟨t.val+1,by omega⟩)

/-- Geometric incidence of one source face in the same actual wheel. -/
inductive FaceRole where
  | central (i : Fin 6)
  | support (i : Fin 6)
  | fan (i : Fin 6) (t : Fin 3)
deriving DecidableEq

def role (j : Fin 12) (q : Fin (source j).faces.size) : FaceRole :=
  if hq : q.val<12 then
    if q.val%2=0 then .central ⟨q.val/2,by omega⟩
    else .support ⟨q.val/2,by omega⟩
  else
    .fan ⟨((((source j).faces.getD q.val #[]).getD 0 0)-1)%6,by omega⟩
      ⟨(q.val-12)%3,by omega⟩

def roleSite (j : Fin 12) : FaceRole → Fin 3 → Fin 21
  | .central i => centralSite i
  | .support i => supportSite j i
  | .fan i t => fanSite j i t

def Legal (j : Fin 12) : FaceRole → Prop
  | .central _ => True
  | .support _ => True
  | .fan i _ => gap j i=2

instance (j : Fin 12) (r : FaceRole) : Decidable (Legal j r) := by
  cases r <;> dsimp [Legal] <;> infer_instance

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- This is an equality of the original literal face labels, including
the original source owner lookup and every retained three-face fan. -/
theorem source_roles : ∀ (j : Fin 12) (q : Fin (source j).faces.size),
    Legal j (role j q) ∧ ∀ h : Fin 3,
      DiskCovering.N21.Lower.Classification.B14WheelTransport.faceSite j q h=roleSite j (role j q) h := by
  native_decide

noncomputable section
variable {R : ℝ} (D : StrictVoronoiCover R) (hB : D.B=14)
    (j : Fin 12) (frame : Fin 14) (reversed : Bool)

/-- All fields are identities of physical sites or actual Voronoi faces.
There is no rod, angular, capacity, or energy field. The three fan faces
are required only where the literal source retains two unused owners. -/
structure PhysicalFaces where
  inner : Fin 7 → Fin D.m
  central : Fin 6 → D.Face
  support : Fin 6 → D.Face
  fan : Fin 6 → Fin 3 → D.Face
  central_mem : ∀ i h,
    DiskCovering.N21.Lower.Classification.CyclicOwnerFaceNetwork.site D hB frame reversed inner (centralSite i h)∈
      (central i).val
  support_mem : ∀ i h,
    DiskCovering.N21.Lower.Classification.CyclicOwnerFaceNetwork.site D hB frame reversed inner (supportSite j i h)∈
      (support i).val
  fan_mem : ∀ i,gap j i=2 → ∀ t h,
    DiskCovering.N21.Lower.Classification.CyclicOwnerFaceNetwork.site D hB frame reversed inner (fanSite j i t h)∈
      (fan i t).val

namespace PhysicalFaces

variable {D hB j frame reversed} (F : PhysicalFaces D hB j frame reversed)

def actualFace : FaceRole → D.Face
  | .central i => F.central i
  | .support i => F.support i
  | .fan i t => F.fan i t

theorem actualFace_mem (r : FaceRole) (hr : Legal j r) (h : Fin 3) :
    DiskCovering.N21.Lower.Classification.CyclicOwnerFaceNetwork.site D hB frame reversed F.inner (roleSite j r h)∈
      (F.actualFace r).val := by
  cases r with
  | central i => exact F.central_mem i h
  | support i => exact F.support_mem i h
  | fan i t => exact F.fan_mem i hr t h

def incidences :
    DiskCovering.N21.Lower.Classification.CyclicOwnerFaceNetwork.Incidences D hB (DiskCovering.N21.Lower.Classification.B14WheelTransport.layout j) frame reversed where
  inner := F.inner
  faces := fun q => F.actualFace (role j q)
  face_mem := by
    intro q h
    change DiskCovering.N21.Lower.Classification.CyclicOwnerFaceNetwork.site D hB frame reversed F.inner
      (DiskCovering.N21.Lower.Classification.B14WheelTransport.faceSite j q h)∈(F.actualFace (role j q)).val
    rw [(source_roles j q).2 h]
    exact F.actualFace_mem (role j q) (source_roles j q).1 h

include F in
theorem impossible (hR : R≤(upperRadius : ℝ)) : False :=
  B14CyclicTransport.Wheel.impossible j F.incidences hR

end PhysicalFaces

/-- Ordinary physical six-wheel faces construct every retained literal
B14 source face.  Deep, ring and all fourteen owners are interpreted in
one common frame; the three fan faces share the same actual ring center. -/
theorem of_physical_faces (ring : Fin 6→Fin D.m) (deep : Fin D.m)
    (hcentral : ∀ i,∃ f : D.Face,f.val={deep,ring i,ring (i+1)})
    (hsupport : ∀ i,∃ f : D.Face,f.val=
      {DiskCovering.N21.Lower.Classification.CyclicBoundary.owner D hB frame reversed (guard j i),ring i,ring (i+1)})
    (hfan : ∀ i,gap j i=2→∀ t : Fin 3,∃ f : D.Face,f.val=
      {ring i,DiskCovering.N21.Lower.Classification.CyclicBoundary.owner D hB frame reversed (start j i+⟨t.val,by omega⟩),
        DiskCovering.N21.Lower.Classification.CyclicBoundary.owner D hB frame reversed (start j i+⟨t.val,by omega⟩+1)}) :
    Nonempty (PhysicalFaces D hB j frame reversed) := by
  classical
  let inner : Fin 7→Fin D.m := fun i=>
    if hi : i.val=0 then deep else ring ⟨i.val-1,by omega⟩
  let central : Fin 6→D.Face := fun i=>Classical.choose (hcentral i)
  let support : Fin 6→D.Face := fun i=>Classical.choose (hsupport i)
  let fan : Fin 6→Fin 3→D.Face := fun i t=>
    if hi : gap j i=2 then Classical.choose (hfan i hi t) else central 0
  have hdeep : DiskCovering.N21.Lower.Classification.CyclicOwnerFaceNetwork.site D hB frame reversed inner 0=deep := rfl
  have hring (i : Fin 6) :
      DiskCovering.N21.Lower.Classification.CyclicOwnerFaceNetwork.site D hB frame reversed inner (innerSite i)=ring i := by
    fin_cases i <;> rfl
  have howner (i : Fin 14) :
      DiskCovering.N21.Lower.Classification.CyclicOwnerFaceNetwork.site D hB frame reversed inner (ownerSite i)=
        DiskCovering.N21.Lower.Classification.CyclicBoundary.owner D hB frame reversed i := by
    fin_cases i <;> rfl
  have hnext (t : Fin 3) : (⟨t.val+1,by omega⟩ : Fin 14)=⟨t.val,by omega⟩+1 := by
    fin_cases t <;> rfl
  refine ⟨{
    inner:=inner
    central:=central
    support:=support
    fan:=fan
    central_mem:=?_
    support_mem:=?_
    fan_mem:=?_ }⟩
  · intro i h
    rw [show (central i).val={deep,ring i,ring (i+1)} from
      Classical.choose_spec (hcentral i)]
    fin_cases h <;> simp [centralSite,hdeep,hring]
  · intro i h
    rw [show (support i).val=
      {DiskCovering.N21.Lower.Classification.CyclicBoundary.owner D hB frame reversed (guard j i),ring i,ring (i+1)} from
        Classical.choose_spec (hsupport i)]
    fin_cases h <;> simp [supportSite,hring,howner]
  · intro i hi t h
    have hf : (fan i t).val=
        {ring i,DiskCovering.N21.Lower.Classification.CyclicBoundary.owner D hB frame reversed (start j i+⟨t.val,by omega⟩),
          DiskCovering.N21.Lower.Classification.CyclicBoundary.owner D hB frame reversed (start j i+⟨t.val,by omega⟩+1)} := by
      simpa only [fan,dite_eq_left hi] using Classical.choose_spec (hfan i hi t)
    rw [hf]
    fin_cases h <;> simp [fanSite,hring,howner,hnext,add_assoc]

/-- Direct actual-face entry point for the twelve B14 wheel sources. -/
theorem physical_faces_impossible (hR : R≤(upperRadius : ℝ))
    (ring : Fin 6→Fin D.m) (deep : Fin D.m)
    (hcentral : ∀ i,∃ f : D.Face,f.val={deep,ring i,ring (i+1)})
    (hsupport : ∀ i,∃ f : D.Face,f.val=
      {DiskCovering.N21.Lower.Classification.CyclicBoundary.owner D hB frame reversed (guard j i),ring i,ring (i+1)})
    (hfan : ∀ i,gap j i=2→∀ t : Fin 3,∃ f : D.Face,f.val=
      {ring i,DiskCovering.N21.Lower.Classification.CyclicBoundary.owner D hB frame reversed (start j i+⟨t.val,by omega⟩),
        DiskCovering.N21.Lower.Classification.CyclicBoundary.owner D hB frame reversed (start j i+⟨t.val,by omega⟩+1)}) : False := by
  obtain ⟨F⟩ := of_physical_faces D hB j frame reversed ring deep hcentral hsupport hfan
  exact F.impossible hR

end
end DiskCovering.N21.Lower.Classification.B14WheelFaces

