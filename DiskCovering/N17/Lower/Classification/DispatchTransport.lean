module

public import DiskCovering.N17.Lower.Classification.NetworkTransport
meta import DiskCovering.N17.Lower.Classification.NetworkTransport
public import DiskCovering.N17.Lower.Candidate.LiftedExclusion
meta import DiskCovering.N17.Lower.Candidate.LiftedExclusion
public import DiskCovering.N17.Lower.Classification.DirectChecks
meta import DiskCovering.N17.Lower.Classification.DirectChecks
public import DiskCovering.N17.Lower.Residual.RoleNecessary
meta import DiskCovering.N17.Lower.Residual.RoleNecessary

@[expose] public section

/-! The 37 original B12 shared-role certificates are used on their own
original nodes.  This module supplies the continuous soundness of an
explicit subgraph injection.  No witness is replaced by a newly optimized
point and no omitted node is silently identified with another node.
-/

namespace DiskCovering.N17.Lower.Classification.DispatchTransport
open Geometry.Basic (length sqNorm vsub)

open DiskCovering.N17.Lower.Classification.DirectCertificate DiskCovering.N17.Lower.Classification.NetworkTransport
open Geometry.UnitDiskVoronoi
open scoped BigOperators

def sourceCertificateIndex (i : Fin 37) : Fin 62 := ⟨23+i.val,by omega⟩
def roleGraph (i : Fin 37) : Residual.Roles.Graph := (Residual.Roles.Actual.bundle (sourceCertificateIndex i)).graph

def roleFaces (i : Fin 37) : List Face :=
  (roleGraph i).faces.toList.map (fun a => (a[0]!,a[1]!,a[2]!))

def roleBindingCheck (i : Fin 37) : Bool := decide (
  (roleGraph i).b = 12 ∧
  (roleGraph i).n = 29 + (roleFaces i).length ∧
  (roleGraph i).originNodes = [] ∧
  ∀ e ∈ (roleGraph i).edges, sortedEdge e.1 e.2 ∈ rods (roleFaces i))

theorem role_binding_checked : ∀ i : Fin 37,roleBindingCheck i = true := by
  native_decide

noncomputable section

private theorem physical_of_lifted (g : Residual.Roles.Graph) (faces : List Face)
    (hb : g.b = 12) (hn : g.n = 29 + faces.length)
    (horigin : g.originNodes = [])
    (hedges : ∀ e ∈ g.edges,sortedEdge e.1 e.2 ∈ rods faces)
    {ρ : ℝ} (hρ : ρ ≤ (Residual.Roles.U : ℝ))
    (X : LiftedRealization faces ρ)
    (hnorm : ∀ i < 29 + faces.length,sqNorm (X.node i) ≤ 1) :
    Nonempty (Residual.Roles.PhysicalRealization g) := by
  rcases g with ⟨name,n,b,fs,edges,origins⟩
  dsimp only [Residual.Roles.Graph.b,Residual.Roles.Graph.n,Residual.Roles.Graph.originNodes,Residual.Roles.Graph.edges] at hb hn horigin hedges
  subst b
  subst origins
  subst n
  let a := Geometry.Radial.BoundaryPhase.gap 12 X.turn
  let q : ℕ → Point := fun i => rotatePoint (-X.turn 0) (X.node i)
  refine ⟨{
    node := q
    gap := a
    gap_nonneg := ?_
    gap_upper := ?_
    gap_sum := ?_
    anchor := ?_
    rod := ?_
    norm := ?_
    origin := ?_ }⟩
  · intro i
    have hi : i.val < 12 := i.isLt
    exact sub_nonneg.mpr (X.ordered i.val (i.val+1) (by omega) (by omega))
  · intro i
    have hi : i.val < 12 := i.isLt
    have h := X.arc_upper i.val hi
    norm_num [a,Geometry.Radial.BoundaryPhase.gap,Residual.Roles.A,arcTurnCap] at ⊢ h
    exact h
  · exact Geometry.Radial.BoundaryPhase.sum_gap_of_period X.period
  · intro i hi
    change rotatePoint (-X.turn 0) (X.node i) = _
    rw [X.anchor i hi]
    exact Geometry.Radial.BoundaryPhase.rotate_to_prefix 12 X.turn i hi.le
  · intro e he
    have hr := X.rod _ (hedges e he)
    rw [sorted_rod_length] at hr
    change length (vsub (rotatePoint (-X.turn 0) (X.node e.1))
      (rotatePoint (-X.turn 0) (X.node e.2))) ≤ _
    rw [length_vsub_rotatePoint]
    exact hr.trans hρ
  · intro i hi
    change i < 29 + faces.length at hi
    change sqNorm (rotatePoint (-X.turn 0) (X.node i)) ≤ 1
    rw [sqNorm_rotatePoint]
    exact hnorm i hi
  · simp

theorem role_exclusion (i : Fin 37) {ρ : ℝ} (hρ : ρ ≤ structuralUpper)
    (X : LiftedRealization (roleFaces i) ρ)
    (hnorm : ∀ j < 29 + (roleFaces i).length,sqNorm (X.node j) ≤ 1) : False := by
  have hb := of_decide_eq_true (role_binding_checked i)
  change (roleGraph i).b=12 ∧ (roleGraph i).n=29+(roleFaces i).length ∧
    (roleGraph i).originNodes=[] ∧
    (∀ e∈(roleGraph i).edges,sortedEdge e.1 e.2∈rods (roleFaces i)) at hb
  obtain ⟨Y⟩ := physical_of_lifted (roleGraph i) (roleFaces i) hb.1 hb.2.1 hb.2.2.1
    hb.2.2.2 (by norm_num [Residual.Roles.U,structuralUpper] at ⊢ hρ; exact hρ) X hnorm
  exact Residual.Roles.Actual.exclusion (sourceCertificateIndex i) Y

end

structure Entry where
  parameter : Parameter
  role : Option (Fin 37)
  map : DiskCovering.N17.Lower.Classification.NetworkTransport.Map

def lookup (entries : List Entry) (p : Parameter) : Option Entry :=
  entries.find? (fun e => e.parameter == p)

/-- This additional gate binds the checked dispatch to the original
residual role graphs and reverses the original candidate isomorphism. -/
def extraCheck (entries : List Entry) (row : Row) : Bool :=
  match row.route with
  | .negative _ | .scalar _ _ _ _ => true
  | .gram name _ =>
      match lookup entries row.parameter with
      | none => false
      | some e =>
          match e.role with
          | none => false
          | some i => decide ((roleGraph i).sourceId = name) &&
              e.map.check (roleFaces i) (fullFaces row.parameter)
  | .candidate _ =>
      match lookup entries row.parameter with
      | none => false
      | some e => e.role.isNone && e.map.check candidateFaces (fullFaces row.parameter)

theorem checked_gram_excludes (entries : List Entry) (p : Parameter)
    (name : String) (embedding : Embedding)
    (hc : extraCheck entries ⟨p,.gram name embedding⟩ = true)
    {ρ : ℝ} (hρ : ρ ≤ structuralUpper)
    (X : LiftedRealization (fullFaces p) ρ)
    (hnorm : ∀ j < 49,sqNorm (X.node j) ≤ 1) : False := by
  cases he : lookup entries p with
  | none => simp [extraCheck,he] at hc
  | some e =>
      cases hi : e.role with
      | none => simp [extraCheck,he,hi] at hc
      | some i =>
          have hm : e.map.check (roleFaces i) (fullFaces p) = true := by
            have hh : decide ((roleGraph i).sourceId=name) = true ∧
                e.map.check (roleFaces i) (fullFaces p) = true := by
              simpa only [extraCheck,he,hi,Bool.and_eq_true] using hc
            exact hh.2
          exact role_exclusion i hρ (e.map.transport hm X)
            (e.map.transport_norm hm X hnorm)

theorem checked_candidate_excludes (entries : List Entry) (p : Parameter)
    (embedding : Embedding)
    (hc : extraCheck entries ⟨p,.candidate embedding⟩ = true)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ < radius)
    (X : LiftedRealization (fullFaces p) ρ)
    (hnorm : ∀ j < 49,sqNorm (X.node j) ≤ 1) : False := by
  cases he : lookup entries p with
  | none => simp [extraCheck,he] at hc
  | some e =>
      have hm : e.map.check candidateFaces (fullFaces p) = true := by
        have h : e.role.isNone = true ∧ e.map.check candidateFaces (fullFaces p)=true := by
          simpa only [extraCheck,he,Bool.and_eq_true] using hc
        exact h.2
      apply DiskCovering.N17.Lower.Candidate.lifted_candidate_exclusion hρ0 hρ (e.map.transport hm X)
      have hn := e.map.transport_norm hm X hnorm
      have hlen : candidateFaces.length=20 := by native_decide
      simpa only [hlen,show 29+20=49 from rfl] using hn

end DiskCovering.N17.Lower.Classification.DispatchTransport
