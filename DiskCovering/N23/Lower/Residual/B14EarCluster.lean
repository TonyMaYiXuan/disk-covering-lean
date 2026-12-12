module

public import DiskCovering.N23.Lower.Residual.B14ActualEar
public import DiskCovering.N23.Lower.Geometry.BoundaryClusterBudget
meta import DiskCovering.N23.Lower.Residual.B14ActualEar
meta import DiskCovering.N23.Lower.Geometry.BoundaryClusterBudget

@[expose] public section

/-! The nine remaining one-cap words are excluded by a genuine seven-owner
radial cluster. No rejected short-arc DBM row is accepted. The two adjacent
fans share their original OII face witness, and the original ear tip is
joined through its original cap edge. Reflection transports all labels. -/
namespace DiskCovering.N23.Lower.Residual.B14EarCluster
open DiskCovering.Geometry.Basic (length length_vsub_swap length_vsub_triangle vsub)

open DiskCovering.N23.Lower.Classification DiskCovering.N23.Lower.Geometry.Classification.StrictVoronoiCover Classification.StrictVoronoiCover DiskCovering.Geometry.UnitDiskVoronoi
open DiskCovering.N23.Lower.Residual.B14EarCatalogue
open scoped BigOperators Classical
noncomputable section

def Shape (f : Fan) (off : ℕ) (rev : Bool) : Prop :=
  f 0=2 ∧ f (if rev then 1 else 6)=3 ∧ off=(if rev then 1 else 0)

instance (f : Fan) (off : ℕ) (rev : Bool) : Decidable (Shape f off rev) := by
  unfold Shape
  infer_instance

/-- Only the already bounded fan-word encoding is inspected. This is a
shape consequence for the nine given records, not a new graph catalogue. -/
private theorem shape_check : ∀ b : Fin 2,∀ a : Fin 5→Fin 3,∀ off : Fin 2,
    ∀ rev : Bool,Admissible (complete b a) off.val →
    (word (complete b a) rev,reflectedOffset (complete b a) off.val rev)∈unclosedWords →
    Shape (complete b a) off.val rev := by native_decide

theorem shape_of_remaining (f : Fan) (off : ℕ) (hf : Admissible f off)
    (rev : Bool) (hbad : (word f rev,reflectedOffset f off rev)∈unclosedWords) :
    Shape f off rev := by
  obtain ⟨b,a,he⟩:=complete_of_admissible f off hf
  have ho : off<2 := by have hh:=hf.2.2;omega
  have h:=shape_check b a ⟨off,ho⟩ rev
  rw [he] at h
  exact h hf hbad

def cluster (rev : Bool) : Finset (Fin 14) :=
  if rev then {0,1,2,3,4,5,13} else {0,1,2,3,11,12,13}

theorem cluster_card (rev : Bool) : (cluster rev).card=7 := by
  cases rev <;> decide

def bridgeRole (rev : Bool) : Role := .rim (if rev then 0 else 6)

def contactLabel (rev : Bool) (j : Fin 14) : ℕ :=
  if j=1 then (if rev then 2 else 0)
  else if rev then (if j=0 ∨ j=13 then 14 else 15)
  else (if j=2 ∨ j=3 then 14 else 20)

def carrierRole (rev : Bool) (j : Fin 14) : Role :=
  if j=1 then .cap
  else if rev then
    if j=0 ∨ j=13 then .fan 0 0
    else .fan 1 (if j=4 then 1 else if j=5 then 2 else 0)
  else if j=2 then .fan 0 0
  else if j=3 then .fan 0 1
  else .fan 6 (if j=13 then 1 else if j=0 then 2 else 0)

private theorem prefix_last (f : Fan) : «prefix» f 6+f 6=∑ i,f i := by
  simp [«prefix»,Fin.sum_univ_succ]
  omega

namespace Data
variable {D : StrictVoronoiCover} (P : DiskCovering.N23.Lower.Residual.B14ActualEar.Data D)

theorem cluster_incidence (rev : Bool) (hshape : Shape P.fan P.offset rev)
    (j : Fin 14) (hj : j∈cluster rev) :
    (carrierRole rev j).Valid P.fan ∧
    contactLabel rev j∈vertices ((bridgeRole rev).face P.fan P.offset) ∧
    contactLabel rev j∈vertices ((carrierRole rev j).face P.fan P.offset) ∧
    j.val∈vertices ((carrierRole rev j).face P.fan P.offset) := by
  obtain ⟨h0,hs,hoff⟩:=hshape
  cases rev with
  | false =>
    change P.fan 6=3 at hs
    change P.offset=0 at hoff
    have hp6 : «prefix» P.fan 6=10 := by
      have h:=prefix_last P.fan
      rw [P.fan_sum,hs] at h
      omega
    fin_cases j <;>
      norm_num [cluster] at hj <;>
      norm_num [bridgeRole,carrierRole,contactLabel,B14EarCatalogue.Role.Valid,B14EarCatalogue.Role.face,
        vertices,outerIndex,prefix_zero,h0,hs,hoff,hp6]
  | true =>
    change P.fan 1=3 at hs
    change P.offset=1 at hoff
    have hp1 : «prefix» P.fan 1=2 := by
      have h:=prefix_step P.fan 0
      change «prefix» P.fan 1 = «prefix» P.fan 0 + P.fan 0 at h
      simpa only [prefix_zero,h0,zero_add] using h
    fin_cases j <;>
      norm_num [cluster] at hj <;>
      norm_num [bridgeRole,carrierRole,contactLabel,B14EarCatalogue.Role.Valid,B14EarCatalogue.Role.face,
        vertices,outerIndex,prefix_zero,h0,hs,hoff,hp1]

theorem role_mem (r : Role) (hr : r.Valid P.fan) {v : ℕ}
    (hv : v∈vertices (r.face P.fan P.offset)) : P.label v∈(P.roleFace r hr).val := by
  rw [P.role_vertices]
  exact Finset.mem_image.mpr ⟨v,hv,rfl⟩

def bridgeFace (rev : Bool) : D.Face:=P.roleFace (bridgeRole rev) trivial

theorem bridge_owner (rev : Bool) (hshape : Shape P.fan P.offset rev) :
    P.ear.original (if rev then 2 else 0)∈(bridgeFace P rev).val := by
  have h:=(cluster_incidence P rev hshape 1 (by cases rev <;> simp [cluster])).2.1
  have hm:=role_mem P (bridgeRole rev) trivial h
  cases rev with
  | false =>
    change P.label (0 : Fin 14).val∈(bridgeFace P false).val at hm
    rw [P.label_outer] at hm
    exact hm
  | true =>
    change P.label (2 : Fin 14).val∈(bridgeFace P true).val at hm
    rw [P.label_outer] at hm
    exact hm

theorem cluster_near (rev : Bool) (hshape : Shape P.fan P.offset rev)
    (j : Fin 14) (hj : j∈cluster rev) :
    length (vsub (D.center (P.ear.original j)) (D.witness (bridgeFace P rev)))≤3*D.rho := by
  obtain ⟨hv,hf,hg,ho⟩:=cluster_incidence P rev hshape j hj
  let g:=P.roleFace (carrierRole rev j) hv
  have hwm:=D.witness_rod_length (bridgeFace P rev) (role_mem P (bridgeRole rev) trivial hf)
  have hmo:=D.face_edge_length g (role_mem P (carrierRole rev j) hv ho)
    (role_mem P (carrierRole rev j) hv hg)
  rw [P.label_outer j] at hmo
  have ht:=length_vsub_triangle (D.center (P.ear.original j))
    (D.center (P.label (contactLabel rev j))) (D.witness (bridgeFace P rev))
  rw [length_vsub_swap (D.center (P.label (contactLabel rev j)))
    (D.witness (bridgeFace P rev))] at ht
  linarith

/-- Every premise of the continuous cluster exclusion is supplied by
the original seven owners and the original shared OII witness. -/
theorem excludes_shape (rev : Bool) (hshape : Shape P.fan P.offset rev) : False := by
  let K:=(cluster rev).image P.ear.index
  have hK : K.card=7 := by
    dsimp only [K]
    rw [Finset.card_image_of_injective _ P.ear.index_injective,cluster_card]
  have hw:=(DiskCovering.N23.Lower.Geometry.Classification.StrictVoronoiCover.boundary_face_witness_radial D) (bridgeFace P rev)
    (P.ear.index (if rev then 2 else 0)) (bridge_owner P rev hshape)
  apply (DiskCovering.N23.Lower.Geometry.Classification.StrictVoronoiCover.b14_no_radial_seven_cluster D) P.ear.boundary K hK
    (D.witness (bridgeFace P rev)) hw
  intro o ho
  obtain ⟨j,hj,rfl⟩:=Finset.mem_image.mp ho
  exact cluster_near P rev hshape j hj

include P in
theorem excludes : False := by
  obtain ⟨rev,hbad⟩:=P.remaining_word
  exact excludes_shape P rev (shape_of_remaining P.fan P.offset P.fan_admissible rev hbad)

end Data
end
end DiskCovering.N23.Lower.Residual.B14EarCluster
