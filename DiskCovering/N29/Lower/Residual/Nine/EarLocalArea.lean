module

public import DiskCovering.N29.Lower.Residual.Nine.EarLocalShapes
public import DiskCovering.N29.Lower.Residual.Nine.EarAreaSubset
meta import DiskCovering.N29.Lower.Residual.Nine.EarLocalShapes
meta import DiskCovering.N29.Lower.Residual.Nine.EarAreaSubset

@[expose] public section

namespace DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.LocalPatch
open DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf (action)
open Bridge.Receiver.BridgeLeaf (Slot rim17)
open Geometry.Basic (cross length vsub)
open Geometry.Rod (orient)
open DiskCovering.N29.Lower.Classification Classification.OriginalArea DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.Irregular DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows Classification.Receiver.BridgeLeaf.Twelve.Irregular.AreaRows DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Patches
open DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.Complex
open scoped BigOperators Classical
noncomputable section

def border (w : Slot→ℕ) := (∀ s : S,∃ j : Face,∃ i : Slot,(DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.table w).get j=(DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.V (s+1),DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.V s,DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.O i)) ∧
  ∀ j : Face,∃ i : Slot,DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.O i∈motif (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.table w) j
instance (w) : Decidable (border w) := by unfold border;infer_instance

variable {n : ℕ} {d : Fin n→Point} {r : ℝ} {m : Fin n→Rim} {D : PhysicalDiagram d m r}
variable {Q : Finset (Fin n)} {P : ShellPatch (positiveOwners d) Q D.labels.1} {hb : (positiveOwners d).card=17}
variable {hs : P.size=9} {B : Placed D Q hb P hs}

theorem shell_inj (K : Canonical B) : Function.Injective K.s := by
  intro i j e
  rw [←K.atShell,←K.atShell] at e
  exact (by decide : Function.Injective DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.V) (label_inj K e)

private theorem member (K : Canonical B) (s : S) : K.s s∈Finset.univ.image P.vertices := by
  rw [DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Canonical.s,B.shell];exact Finset.mem_image_of_mem _ (Finset.mem_univ _)

theorem core_direction (K : Canonical B) (T : Orientation D.labels) (full : Q=Finset.univ \ positiveOwners d)
    (ok : accounting K.w) (rimmed : border K.w) (s : S) {g : Finset (Fin n)} (core : g∈onBlock D.labels.1 Q)
    (first : K.s s∈g) (next : K.s (s+1)∈g) : Directed T g K.action.1 (K.s s) (K.s (s+1)) := by
  obtain ⟨j,i,row⟩:=rimmed.1 s
  have src:=oriented K T (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.table K.w) ok.1 j 0
  have src' : Directed T (f K (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.table K.w) j) K.action.1 (K.s (s+1)) (K.s s) := by
    simpa [site,vtx,atSite,row,DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Canonical.atShell] using src
  apply neighbor_dir T src' (Finset.mem_filter.mp core).1 _ ((shell_inj K).ne ((by decide : ∀ s:S,s+1≠s) s)) next first
  intro e
  have own : K.o i∈f K (DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.table K.w) j := by
    rw [←K.atOwner]
    apply Finset.mem_image_of_mem
    simp [motif,row,DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.vertices]
  have inn:= (Finset.mem_filter.mp core).2 (e ▸ own)
  have restricted : K.o i∈Finset.univ \ positiveOwners d :=
    (congrArg (fun S : Finset (Fin n) => K.o i∈S) full).mp inn
  have inside := (Finset.mem_sdiff.mp restricted).2
  exact inside ((rim17 D hb).2.1 ▸ Finset.mem_image_of_mem _ (Finset.mem_univ (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.own K.action i)))

theorem triangle_area (K : Canonical B) (T : Orientation D.labels) (full : Q=Finset.univ \ positiveOwners d)
    (ok : accounting K.w) (rimmed : border K.w) (p : Data K) (j : Fin (extraFaces p.key).length) :
    let t:=(extraFaces p.key).get j;let L:=baseLabel K p.center
    raw T d (triangle K p.center t)=orient (point K (L t.1)) (point K (L t.2.1)) (point K (L t.2.2))/2 := by
  have area {a b c : Fin n} (ab : a≠b) (ac : a≠c) (bc : b≠c) (H : Directed T {a,b,c} K.action.1 a b) :
      raw T d {a,b,c}=orient (point K a) (point K b) (point K c)/2 := by
    rw [raw_dir T ab ac bc H]
    cases b : K.action.1
    · simp [point,DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient,b]
    · simp only [point,DiskCovering.N29.Lower.Residual.Receiver.BridgeLeaf.Twelve.EnergyRow.orient,b,ite_true]
      dsimp [DiskCovering.N29.Lower.Residual.Receiver.mirror,Geometry.Circle.mirror,orient,cross,vsub]
      ring
  have mem:=p.faces j
  have row:=(extraFaces p.key).get_mem j
  by_cases flag : DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.isFan p.key=true
  · simp only [extraFaces,flag,ite_true,List.mem_map] at row
    obtain ⟨s,_,eq⟩:=row
    change (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Patches.deep,DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Patches.sh s,DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Patches.sh (s+1))=(extraFaces p.key).get j at eq
    dsimp only
    rw [←eq] at mem ⊢
    change ({p.center,K.s s,K.s (s+1)}:Finset (Fin n))∈onBlock D.labels.1 Q at mem
    have H:=core_direction K T full ok rimmed s mem (by simp) (by simp)
    have order : ({p.center,K.s s,K.s (s+1)}:Finset (Fin n))={K.s s,K.s (s+1),p.center} := by ext i;simp;tauto
    rw [order] at H
    have outside (j:S) : K.s j≠p.center := fun e=>p.away flag (e ▸ member K j)
    have pay:=area ((shell_inj K).ne ((by decide : ∀ s:S,s≠s+1) s)) (outside _) (outside _) H
    rw [←order] at pay
    change raw T d {p.center,K.s s,K.s (s+1)}=_
    rw [pay];dsimp [baseLabel,DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Patches.deep,DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Patches.sh,orient,cross,vsub];ring
  · simp only [extraFaces,ite_eq_right flag,List.mem_singleton] at row
    let s:=DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Patches.start p.key
    change (extraFaces p.key).get j=(DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Patches.sh s,DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Patches.sh (s+1),DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.AreaRows.Patches.sh (s+2)) at row
    dsimp only
    rw [row] at mem ⊢
    change ({K.s s,K.s (s+1),K.s (s+2)}:Finset (Fin n))∈onBlock D.labels.1 Q at mem
    have H:=core_direction K T full ok rimmed s mem (by simp) (by simp)
    have ne:=(by decide : ∀ i:S,i≠i+1 ∧ i≠i+2 ∧ i+1≠i+2) s
    exact area ((shell_inj K).ne ne.1) ((shell_inj K).ne ne.2.1) ((shell_inj K).ne ne.2.2) H

private def rawSet (t : Trip) : Finset Vertex := {t.1,t.2.1,t.2.2}
private theorem distinct : ∀ k : Key,Function.Injective (fun j : Fin (extraFaces k).length=>rawSet ((extraFaces k).get j)) := by native_decide

theorem face_inj (K : Canonical B) (p : Data K) : Function.Injective (fun j:Fin (extraFaces p.key).length=>
    triangle K p.center ((extraFaces p.key).get j)) := by
  by_cases fan : DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.Census17.isFan p.key=true
  · have away (j:S) : K.s j≠p.center := fun e=>p.away fan (e ▸ member K j)
    have inj : Function.Injective (baseLabel K p.center) := by
      intro a b e
      cases a with
      | none => cases b with
                | none => rfl
                | some k => exact (away k e.symm).elim
      | some j => cases b with
                  | none => exact (away j e).elim
                  | some k => exact congrArg some (shell_inj K e)
    intro i j e;apply distinct p.key;apply Finset.image_injective inj
    simpa only [rawSet,Finset.image_insert,Finset.image_singleton,triangle] using e
  · have len : (extraFaces p.key).length=1 := by simp [extraFaces,fan]
    intro i j _;apply Fin.ext;omega

theorem allowance (K : Canonical B) (T : Orientation D.labels) (full : Q=Finset.univ \ positiveOwners d)
    (hn : n=29) (hc : covers n d r) (ok : accounting K.w) (rimmed : border K.w) (p : Data K) :
    shell K-(∑ j:Fin (extraFaces p.key).length,let t:=(extraFaces p.key).get j;let L:=baseLabel K p.center
      orient (point K (L t.1)) (point K (L t.2.1)) (point K (L t.2.2))/2)≤
    ((13:ℝ)-(extraFaces p.key).length)*(faceCap:ℝ)*r^2 := by
  let t:=DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.table K.w;let R:=Finset.univ.image (f K t);let G:=D.labels.1\R
  let tri:=fun j:Fin (extraFaces p.key).length=>triangle K p.center ((extraFaces p.key).get j)
  let F:=Finset.univ.image tri
  have inj : Function.Injective (f K t):=(Finset.image_injective (label_inj K)).comp ok.1.2.1
  have subR : R⊆D.labels.1 := by
    intro g hg;obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp hg;exact K.faces (ok.1.1 j)
  have set : F⊆G := by
    intro g hg;obtain ⟨j,_,rfl⟩:=Finset.mem_image.mp hg
    have core:=Finset.mem_filter.mp (p.faces j)
    refine Finset.mem_sdiff.mpr ⟨core.1,?_⟩
    intro h;obtain ⟨k,_,eq⟩:=Finset.mem_image.mp h
    obtain ⟨i,own⟩:=rimmed.2 k
    have mem : K.o i∈f K t k := by rw [←K.atOwner];exact Finset.mem_image_of_mem _ own
    have mem' : K.o i∈tri j := by rw [←eq];exact mem
    have hq : K.o i∈Finset.univ \ positiveOwners d :=
      (congrArg (fun S : Finset (Fin n) => K.o i∈S) full).mp (core.2 mem')
    have no := (Finset.mem_sdiff.mp hq).2
    exact no ((rim17 D hb).2.1 ▸ Finset.mem_image_of_mem _ (Finset.mem_univ (DiskCovering.N29.Lower.Residual.Twelve.Receiver.BridgeLeaf.Irregular.own K.action i)))
  have r26 : R.card=26 := by simp [R,Finset.card_image_of_injective _ inj]
  have n39 : D.labels.1.card=39 := by have h:=D.incidences.face_count;omega
  have n13 : G.card=13 := by rw [Finset.card_sdiff_of_subset subR,n39,r26]
  have nF : F.card=(extraFaces p.key).length := by
    change (Finset.univ.image tri).card=_
    rw [Finset.card_image_of_injective _ (face_inj K p)]
    exact Fintype.card_fin _
  have whole:=Finset.sum_sdiff (f:=raw T d) subR
  have rsum : (∑ g∈R,raw T d g)=∑ j:Face,raw T d (f K t j) := Finset.sum_image inj.injOn
  change (∑ g∈G,raw T d g)+(∑ g∈R,raw T d g)=_ at whole
  rw [rsum,←rim_stokes K T] at whole
  have csum : ∑ g∈G,raw T d g=shell K := by linarith only [whole,shell_stokes K T ok]
  have fsum : (∑ g∈F,raw T d g)=∑ j:Fin (extraFaces p.key).length,raw T d (tri j) := Finset.sum_image (face_inj K p).injOn
  have total:=Finset.sum_sdiff (f:=raw T d) set
  have cost:=Finset.sum_le_sum (s:=G\F) (fun g hg=>raw_cap T hc (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hg).1).1)
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_sdiff_of_subset set,n13,nF] at cost
  have bound : (extraFaces p.key).length≤13 := by have q:=Finset.card_le_card set;omega
  rw [Nat.cast_sub bound] at cost
  rw [fsum,csum] at total
  simp only [tri,triangle_area K T full ok rimmed p] at total
  push_cast at cost; nlinarith only [total,cost]

end
end DiskCovering.N29.Lower.Residual.Nine.Receiver.BridgeLeaf.Twelve.EarRing.Area.LocalPatch
