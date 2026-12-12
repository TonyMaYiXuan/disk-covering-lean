module

public import DiskCovering.N30.Lower.B17.MarkedEars.MarkedGram
public import DiskCovering.N30.Lower.B17.Unmarked.Eleven.ZeroElevenBase

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Unmarked.ZeroTerminalRod
open Root (upperRadiusQ)
open MarkedEars.MarkedLayout Rings.RingRows Rings.RingMesh DiskCovering.N30.Lower.B17.Unmarked.ZeroMarket DiskCovering.N30.Lower.B17.Unmarked.ZeroTaxAtlas DiskCovering.N30.Lower.B17.Unmarked.ZeroTaxPhysical
open DiskCovering.N30.Lower.Classification B16.Individual.Classification Classification.B17Profile.Outer.SeventeenProfile DiskCovering.Geometry.CentralPatch.CentralRootBlock DiskCovering.Geometry.CentralPatch.CentralPatchBoundary
open scoped Fin.NatCast

def target : ℚ := BareCollar.ChordFloor.lower
def turn (s : Motion 11) (flip : Bool) (u : Fin 13) : Fin 13 :=
  if u.val<11 then ((s.site (u.val:Fin 11)).val:Fin 13)
  else if flip then (23-u.val:Nat) else u

def pulled (s : Motion 11) (flip : Bool) (t : Triangle) : Cell :=
  (triangleSet t).image (fun u=>(turn s flip u).val)

def copyWord (w : Code 11) (s : Motion 11) : Code 11 :=
  ⟨fun i=>w.step (s.site i),none⟩

def accepts (w : Code 11) (fs : List Triangle) (weights : Array Nat) (diag : MarkedEars.MarkedGram.ZRow) :=
  MarkedEars.MarkedRod.check (state w fs 1024 weights MarkedEars.MarkedGram.grid diag) target

def cap (weights : Array Nat) : Int :=
  let bill:=upperRadiusQ^2 * (weights.toList.sum:ℚ)/1024
  let rest:=(target-1/20000-1/10^10-bill)*(MarkedEars.MarkedGram.grid:ℚ)
  rest.num/(rest.den:Int)

def shifted (weights : Array Nat) (d : MarkedEars.MarkedGram.ZRow) : MarkedEars.MarkedGram.ZRow:=
  let a:=(cap weights-d.toList.sum)/17
  d.map (·+a)

def phases (w : Code 11) (fs : List Triangle) (weights : Array Nat) (seed : MarkedEars.MarkedGram.ZMatrix)
    (depth : Nat) : MarkedEars.MarkedGram.ZRow:=Id.run do
  let P:=MarkedEars.MarkedGram.response (rods w fs) weights
  let Q:=MarkedEars.MarkedGram.short P
  let mut v:=seed
  for _ in [0:depth] do v:=MarkedEars.MarkedGram.sweep Q v 8
  return shifted weights (MarkedEars.MarkedGram.phases P v 8)

def cellsOf (m : Fin 664) : List Triangle :=
  (Eleven.ZeroElevenBase.core m).map fun (a,b,c)=>((a:Fin 13),(b:Fin 13),(c:Fin 13))

theorem turn_shell (s : Motion 11) (flip : Bool) (j : Fin 11) :
    turn s flip (shellLabel j)=shellLabel (s.site j):=by
  have h:j.val<13:=by omega
  simp [turn,shellLabel,Fin.val_natCast,Nat.mod_eq_of_lt h,j.isLt]

noncomputable section
variable {ρ : ℝ} (M : StrictModel ρ) (P : Data M.diagram.center (originalBlock M.root))
variable (hk : P.size=11) (hb : M.diagram.B=17) (hm : M.diagram.m=30)
variable (whole : originalBlock M.root=Q M.diagram)

include hm hb in
theorem actual {m : Fin 664} {p : Motion 11} {w : Code 11} {inside : Fin 13→Fin M.diagram.m}
    (N : Network M P hk p (eleven m) inside) (S : Synchronized M P hk p whole w)
    (no : ears M.diagram=0) (s : Motion 11) (flip : Bool) (fs : List Triangle)
    (h : ∀t∈fs,pulled s flip t∈eleven m) (ws : Array Nat) (d : MarkedEars.MarkedGram.ZRow)
    (ok : accepts (copyWord w s) fs ws d=true) : False:=by
  let axis:=DiskCovering.N30.Lower.B17.Unmarked.ZeroPlacement.after p s
  let w':=copyWord w s
  let nu:=inside ∘ turn s flip
  let ts:=(fs.map triangleSet).toFinset
  have label (j : Fin 11) : nu (shellLabel j)=P.vertex (receiver hk axis j):=by
    dsimp only [nu,Function.comp_apply,axis]
    rw [turn_shell,shellLabel,N.shallow,receiver,receiver,DiskCovering.N30.Lower.B17.Unmarked.ZeroPlacement.after_site]
  have original (t : Finset (Fin 13)) (tm:t∈ts) : ∃f:M.diagram.Face,f.val=t.image nu:=by
    obtain ⟨b,mem,rfl⟩:=List.mem_map.mp (List.mem_toFinset.mp tm)
    obtain ⟨f,_,hit⟩:=N.original _ (h b mem)
    refine ⟨f,hit.trans ?_⟩
    rw [pulled,Finset.image_image]
    exact Finset.image_congr (fun j _=>congrArg inside (Fin.ext (Nat.mod_eq_of_lt (turn s flip j).isLt)))
  obtain ⟨v,H⟩:=Rings.RingMesh.physical M P hk axis whole hm hb (by omega)
  have step : v.step=w'.step:=by
    funext j;apply Fin.ext
    change advance v j=advance w (s.site j)
    rw [H.steps,S.steps]
    dsimp only [axis,receiver];rw [DiskCovering.N30.Lower.B17.Unmarked.ZeroPlacement.after_site]
  have flag:=H.flag
  have ve:v.ear=none:=by cases a:v.ear <;> simp_all
  have same:v=w':=by cases v;cases w;simp_all [w',copyWord]
  have real:Mesh M P hk hb axis w':=same ▸ Rings.RingMesh.mesh M P hk hb axis whole H (by omega)
  obtain ⟨z,A,pins⟩:=MarkedEars.MarkedRod.measured_by M P hk hb axis nu ts original label w' real
    (state w' fs 1024 ws MarkedEars.MarkedGram.grid d) (atRow w' fs)
    (always_good w' fs (fun t tm=>List.mem_toFinset.mpr (List.mem_map.mpr ⟨t,tm,rfl⟩))) (fun _ _=>rfl)
  apply MarkedEars.MarkedRod.sound ok z A
  simp_rw [pins]
  simpa [target,no] using Rings.RingTariff.physical M P hk hb axis hm

end
end DiskCovering.N30.Lower.B17.Unmarked.ZeroTerminalRod
