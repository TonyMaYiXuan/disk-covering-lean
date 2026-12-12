module

public import DiskCovering.N30.Lower.B17.Rings.RingArea
public import DiskCovering.N30.Lower.B17.Whole.Ten.TenHighSearch
meta import DiskCovering.N30.Lower.B17.Whole.Ten.TenHighSearch
meta import DiskCovering.N30.Lower.B17.Rings.RingArea

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Whole.Ten.TenHighPrice
open DiskCovering.Geometry.Basic (length)
open Rings.RingRows Rings.RingMesh DiskCovering.N30.Lower.B17.Whole.Ten.TenGraph DiskCovering.N30.Lower.B17.Whole.Ten.TenHighSearch
open scoped BigOperators Fin.NatCast

def source (m : Fin 5) : Finset (Finset (Fin 13)) :=
  ((DiskCovering.N30.Lower.B17.HighDegree.models10.getD m.val []).map (fun face=>(face.map (fun i : ℕ=>(i:Fin 13))).toFinset)).toFinset

def baseDegree (m : Fin 5) (i : Fin 13) : ℕ :=
  (Finset.univ.filter (fun j : Fin 13=>i≠j ∧ (source m).checkAny (fun s=>decide (i∈s ∧ j∈s))=true)).card

def motion (p : Mount) : Motion 10 := ⟨(p.val/12%10:ℕ),decide ((p.val/6)%2≠0)⟩

structure Address where
  model : Fin 5
  digits : Nat
  ear : Option (Fin 10×Fin 3)
  deriving Inhabited, DecidableEq

def Address.code (a : Address) : Code 10 := ⟨fun i=>((a.digits/4^i.val%4:ℕ):Fin 4),a.ear⟩
def encode (w : Code 10) := ∑ i : Fin 10,advance w i*4^i.val
def address (m : Fin 5) (w : Code 10) : Address := ⟨m,encode w,w.ear⟩

def selected (a : Address) (i : Fin 41) : Row 10 :=
  (allRows a.code (source a.model)).getD i.val (.rim 0)

def packet (a : Address) (unit : Nat) (weights : Array Nat) (unitGrid : Nat) (anchors : Array Int) : Rings.RingArea.Packet :=
  ⟨fun i=>(selected a i).corners a.code,unit,weights,unitGrid,anchors⟩

def accepted (a : Address) (p : Rings.RingArea.Packet) : Bool :=
  decide ((allRows a.code (source a.model)).length=41 ∧
    ∀i : Fin 41,(selected a i).good a.code (source a.model)=true ∧
      ∀j : Fin 3,p.cells i j=(selected a i).corners a.code j) && Rings.RingArea.accept p

theorem cell_transports : ∀p : Mount,
    (source (model p)).image (Finset.image (fun i : Fin 13=>site p i.val))=rows p ∧
    (∀j : Fin 10,site p (shellLabel j).val=Sum.inl ((motion p).site j)) ∧
    (∀i : Fin 13,(mountGraph p).inner (site p i.val)=baseDegree (model p) i) ∧
    Function.Injective (fun i : Fin 13=>site p i.val) := by native_decide

open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.Outer.SeventeenProfile DiskCovering.Geometry.CentralPatch.CentralPatchBoundary DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralBarrier
noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
variable (hk : P.size=10) (three : (deepSites M.diagram.center).card=3) (hm : M.diagram.m=30)
variable (hb : M.diagram.B=17) (whole : originalBlock M.root=Q M.diagram) (p : Mount)
local notation "D" => M.diagram

def naming (i : Fin 13) := label M P hk three (site p i.val)

include hm hb whole in
theorem installed_core (h : mountGraph p=raw M P hk three) :
    (source (model p)).image (Finset.image (naming M P hk three p))=DiskCovering.Geometry.CentralPatch.CentralPatchEuler.faceSets M.diagram.center (Q D) := by
  have merged:(source (model p)).image (Finset.image (naming M P hk three p))=
      (rows p).image (Finset.image (label M P hk three)) := by
    rw [←(cell_transports p).1,Finset.image_image]
    apply Finset.image_congr
    intro t _
    simp only [Function.comp_apply,Finset.image_image]
    rfl
  rw [merged,←mounted_faces p,h,physical_triangles M P hk three hm hb whole]

theorem shell_name (j : Fin 10) : naming M P hk three p (shellLabel j)=P.vertex (receiver hk (motion p) j) := by
  rw [naming,(cell_transports p).2.1 j];rfl

include hm whole in
theorem paid (a : Address) (q : Rings.RingArea.Packet) (ok : accepted a q=true)
    (shape : mountGraph p=raw M P hk three) (same : a.model=model p)
    (w : Code 10) (dw : a.code=w) (net : Mesh M P hk hb (motion p) w) : False := by
  obtain ⟨info,bill⟩:=Bool.and_eq_true_iff.mp ok
  have okRows:=of_decide_eq_true info
  apply Rings.RingArea.physical M P hk hb (motion p) (naming M P hk three p) (source a.model)
    (same.symm ▸ installed_core M P hk three hm hb whole p shape) (shell_name M P hk three p)
    w net q bill (selected a)
  · intro i;rw [←dw];exact (okRows.2 i).1
  · intro i j;rw [←dw];exact (okRows.2 i).2 j

end
end DiskCovering.N30.Lower.B17.Whole.Ten.TenHighPrice
