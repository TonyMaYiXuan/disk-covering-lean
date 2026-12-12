module

public import DiskCovering.N29.Lower.Residual.Twelve.PatchShape
public import DiskCovering.N29.Lower.Residual.Twelve.AreaPlainAll

@[expose] public section

namespace DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Patches
open DiskCovering.N29.Lower.Residual.Receiver (deep edges)
open DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.Irregular (FaceRods)
open Geometry.Basic (length)
open Geometry.Radial (sqDist_swap)
open Geometry.Rod (orient)
open DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Form DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Price DiskCovering.N29.Lower.Classification Classification.OriginalArea
open scoped BigOperators Classical
noncomputable section

variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {mark : Fin n→Rim} {A : PhysicalDiagram d mark r}
variable {Q : Finset (Fin n)} {hb : (positiveOwners d).card=17}
variable {P : ShellPatch (positiveOwners d) Q A.labels.1} {hs : P.size=9} {Y : Worded A Q hb P hs}

def sites (K : CanonicalAnnulus Y) (x : Point) : Vertex→Point
  | none => x
  | some s => realSite K (K.s s)

def Input (K : CanonicalAnnulus Y) (p : Key) (x : Point) (w : Fin (extraFaces p).length→Point) :=
  (∀ e∈extraEdges p,sqDist (sites K x e.1) (sites K x e.2)≤(2*r)^2) ∧
  ∀ j,∀ k : Fin 3,sqDist (w j) (sites K x (corner ((extraFaces p).get j) k))≤r^2 ∧
    sqDist (w j) (sites K x (corner ((extraFaces p).get j) k))=sqDist (w j) (sites K x (corner ((extraFaces p).get j) 0))

private theorem triangle (K : CanonicalAnnulus Y) (x : Fin n) (t : Trip)
    (L : Vertex→Fin n) (coords : ∀ v,realSite K (L v)=sites K (realSite K x) v)
    (face : ∃ w,FaceRods d r {L t.1,L t.2.1,L t.2.2} w) :
    ∃ w,∀ k : Fin 3,sqDist w (sites K (realSite K x) (corner t k))≤r^2 ∧
      sqDist w (sites K (realSite K x) (corner t k))=sqDist w (sites K (realSite K x) (corner t 0)) := by
  obtain ⟨w,_,rad,eq⟩ := face
  have mem (z : Fin 3) : L (corner t z)∈({L t.1,L t.2.1,L t.2.2}:Finset (Fin n)) := by fin_cases z <;> simp [corner]
  refine ⟨DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient K.action.1 w,fun k => ?_⟩
  rw [←coords,←coords]
  simp only [realSite,DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.dist_orient,sqDist_swap w]
  exact ⟨rad _ (mem k),eq _ (mem k) _ (mem 0)⟩

def label (K : CanonicalAnnulus Y) (x : Fin n) (v : Vertex) := v.elim x K.s
def labelled (K : CanonicalAnnulus Y) (x : Fin n) (t : Trip) : Finset (Fin n) :=
  {label K x t.1,label K x t.2.1,label K x t.2.2}
def Retained (K : CanonicalAnnulus Y) (p : Key) (x : Fin n) :=
  (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.isFan p=true → x∉Finset.univ.image P.vertices) ∧
  ∀ j : Fin (extraFaces p).length,labelled K x ((extraFaces p).get j)∈onBlock A.labels.1 Q

theorem retained_placement (K : CanonicalAnnulus Y) (p : Key) (ok : shape p=true) (paid : DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.PaidPatch K p) :
    ∃ x : Fin n,∃ w,Input K p (realSite K x) w ∧ Retained K p x := by
  have flag := of_decide_eq_true ok
  by_cases kind : DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.isFan p=true
  · obtain ⟨x,deepSite,edges,faces⟩ := (by simpa only [DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.PaidPatch,kind,ite_true] using paid)
    let L : Vertex→Fin n := fun v => v.elim x K.s
    have coords (v : Vertex) : realSite K (L v)=sites K (realSite K x) v := by cases v <;> rfl
    have points (j : Fin (extraFaces p).length) := (extraFaces p).get_mem j
    have point (j : Fin (extraFaces p).length) : ∃ w,∀ k : Fin 3,
        sqDist w (sites K (realSite K x) (corner ((extraFaces p).get j) k))≤r^2 ∧
        sqDist w (sites K (realSite K x) (corner ((extraFaces p).get j) k))=
          sqDist w (sites K (realSite K x) (corner ((extraFaces p).get j) 0)) := by
      apply triangle K x _ L coords
      have m := points j
      simp only [extraFaces,kind,ite_true,List.mem_map] at m
      obtain ⟨s,req,eq⟩ := m
      change (deep,sh s,sh (s+1))=(extraFaces p).get j at eq
      have spec := List.mem_filter.mp req
      have start := of_decide_eq_true (List.mem_filter.mp spec.1).2
      rw [←eq]
      obtain ⟨w,_,rds⟩ := faces s start (of_decide_eq_true spec.2)
      exact ⟨w,rds⟩
    choose w hw using point
    have sub (j : Fin (extraFaces p).length) : labelled K x ((extraFaces p).get j)∈onBlock A.labels.1 Q := by
      have m := points j
      simp only [extraFaces,kind,ite_true,List.mem_map] at m
      obtain ⟨s,req,eq⟩ := m
      change (deep,sh s,sh (s+1))=(extraFaces p).get j at eq
      have spec := List.mem_filter.mp req
      obtain ⟨_,hf,_⟩ := faces s (of_decide_eq_true (List.mem_filter.mp spec.1).2) (of_decide_eq_true spec.2)
      rw [←eq];exact hf
    refine ⟨x,w,⟨fun e he => ?_,hw⟩,fun _ => (Finset.mem_sdiff.mp deepSite).2,sub⟩
    simp only [extraEdges,kind,ite_true,List.mem_map] at he
    obtain ⟨j,hj,rfl⟩ := he
    simpa only [sites,sh,deep,realSite,DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.dist_orient] using edges j (of_decide_eq_true (List.mem_filter.mp hj).2)
  · have kf : DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.isFan p=false := by cases h : DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.isFan p <;> simp_all
    obtain ⟨⟨w,inCore,_,rad,eq⟩,edges⟩ := (by simpa only [DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.PaidPatch,kf,Bool.false_eq_true,ite_false] using paid)
    let a := start p
    let x := realSite K (K.o 0)
    have mk : DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.mask p={a,a+1,a+2} := flag.2.2 kf
    have mem (v : S) (h : v=a ∨ v=a+1 ∨ v=a+2) : v∈DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.mask p := by rw [mk];simpa using h
    have sub (j : Fin (extraFaces p).length) : labelled K (K.o 0) ((extraFaces p).get j)∈onBlock A.labels.1 Q := by
      have m := (extraFaces p).get_mem j
      simp only [extraFaces,kf,Bool.false_eq_true,ite_false,List.mem_singleton] at m
      change (extraFaces p).get j=(sh (start p),sh (start p+1),sh (start p+2)) at m
      rw [m];simpa only [mk,Finset.image_insert,Finset.image_singleton,labelled,label,sh,Option.elim_some,a] using inCore
    refine ⟨K.o 0,fun _ => DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient K.action.1 w,⟨fun e he => ?_,fun j k => ?_⟩,fun h => (kind h).elim,sub⟩
    · simp only [extraEdges,kf,Bool.false_eq_true,ite_false,List.mem_cons,List.not_mem_nil,or_false] at he
      rcases he with rfl|rfl|rfl <;>
        simp only [sh,sites,realSite,DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.dist_orient] <;> apply edges <;> rw [mk] <;> simp [a]
    · have m := (extraFaces p).get_mem j
      simp only [extraFaces,kf,Bool.false_eq_true,ite_false,List.mem_singleton] at m
      change (extraFaces p).get j=(sh (start p),sh (start p+1),sh (start p+2)) at m
      rw [m]
      have z (v : S) (h : v=a ∨ v=a+1 ∨ v=a+2) := Finset.mem_image_of_mem K.s (mem v h)
      have payment (s : S) (hit : s=a ∨ s=a+1 ∨ s=a+2) :
          sqDist (DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient K.action.1 w) (realSite K (K.s s))≤r^2 ∧
          sqDist (DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient K.action.1 w) (realSite K (K.s s))=
            sqDist (DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient K.action.1 w) (realSite K (K.s a)) := by
        simp only [realSite,DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.dist_orient,sqDist_swap w]
        exact ⟨rad _ (z s hit),eq _ (z s hit) _ (z a (Or.inl rfl))⟩
      fin_cases k
      · exact payment a (Or.inl rfl)
      · exact payment (a+1) (Or.inr (Or.inl rfl))
      · exact payment (a+2) (Or.inr (Or.inr rfl))

theorem placed (K : CanonicalAnnulus Y) (p : Key) (ok : shape p=true) (paid : DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.PaidPatch K p) :
    ∃ x w,Input K p x w := by
  obtain ⟨x,w,geo,_⟩ := retained_placement K p ok paid
  exact ⟨realSite K x,w,geo⟩

end
end DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Patches
