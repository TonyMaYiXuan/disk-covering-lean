module

public import DiskCovering.N30.Lower.B17.Unmarked.Model.ZeroArcPrices
public import DiskCovering.N30.Lower.B17.Unmarked.ZeroBarePhysical
public import DiskCovering.N30.Lower.B17.Unmarked.Model.ZeroBareShape
public import DiskCovering.N30.Lower.B17.Unmarked.Ten.ZeroTenStarCredits

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Unmarked.ZeroTailRows
open DiskCovering.Geometry.Basic (length)
open Model.ZeroBareRows DiskCovering.N30.Lower.B17.Unmarked.ZeroBarePhysical DiskCovering.N30.Lower.B17.Unmarked.ZeroCapRows Leaves.K9.LeafNineTariff Leaves.K9.LeafNineMount
open Classification.UnifiedKernels Classification.UnifiedKernels.HermitianBudget Energy.Schur.Exact.HermitianSchur Model.ZeroArcPrices

def leftCost (p : Role) (j : Nat):=mass (p.rods.getD (2*j) 0)+mass (p.rods.getD (2*j+1) 0)
def reflCost (p : Role) (j : Nat):=mass (p.blocks.getD (2+j) 0)
def bill (charges : List Nat) (j : Nat):ℚ:=((charges.getD j 0):ℚ)/10^10

def permitted (p : Role) (charges : List Nat) (j : Nat):Bool:=
  let w:=leftCost p j;let x:=reflCost p j;let z:=bill charges j
  decide (w+x+max 0 (x/U-w)≤z) || Model.ZeroBareShape.sufficient w x z

def switchRow (k : Nat) (ws : List Nat) (p : Role) (charges : List Nat) (j : Nat) : Row 88:=
  ⟨(mixedRow k ws p j).atoms,1,0,bill charges j,false⟩

def allRows (k : Nat) (v : List Nat) (F : List Triangle) (b j : ℚ)
    (p : Role) (d : Anchor) (charges : List Nat) (arcs : List Model.ZeroArcPrices.Price): List (Row 88):=
  (((source k v F).edges.drop 34).zip (p.rods.drop 34)).map (fun (e,a)=>rodRow (node e.1) (node e.2) (mass a) 1) ++
  (List.range 17).map (switchRow k v p charges) ++
  ([(DiskCovering.N30.Lower.B17.Unmarked.ZeroCapRows.ownerPolygon,41*maximum-max (1/3) j),
     (DiskCovering.N30.Lower.B17.Unmarked.ZeroCapRows.shellPolygon k,((24-k:Nat):ℚ)*maximum-b)].zip p.blocks).map
       (fun (s,a)=>⟨s.1,mass a,0,s.2,false⟩) ++
  d.zipIdx.map (fun (x,i)=>pinRow (node i) ((x:ℚ)/2^44)) ++ arcs.map Model.ZeroArcPrices.Price.row

inductive Target where | pure | charged | corrected
  deriving Inhabited

def comparison : Target→ℚ×Terms 88
  | .pure=>(DiskCovering.N30.Lower.B17.FourDeep.anchorFloor,Leaves.K9.LeafNineTariff.objective)
  | .charged=>(BareCollar.ChordFloor.lower,DiskCovering.N30.Lower.B17.Unmarked.ZeroCapRows.objective)
  | .corrected=>(BareCollar.ChordFloor.lower,Model.ZeroCircleCredit.corrected)

structure Quote where
  role : Role
  diag : Anchor
  charges : List Nat
  coreStars : Finset (Fin 13)
  ownerStars : Finset (Fin 13)
  arcs : List Model.ZeroArcPrices.Price
  target : Target

def fee (m : Fin 1976) (v : List Nat) (p : Quote):ℚ×ℚ:=
  let tax:=Ten.ZeroTenMulti.fee m
  let w:=DiskCovering.N30.Lower.B17.Unmarked.ZeroMarket.digitCode v
  (max tax.1 (Ten.ZeroTenStarCredits.amount m w p.coreStars),max tax.2 (Ten.ZeroTenStarCredits.amount m w p.ownerStars))

def sourceFaces (m : Fin 1976) := DiskCovering.N30.Lower.B17.Unmarked.ZeroTaxAtlas.triangles 13 (DiskCovering.N30.Lower.B17.Unmarked.ZeroTaxAtlas.ten m)

def checked (m : Fin 1976) (v : List Nat) (B : Table) (p : Quote):Bool:=
  let w:=p.role;let t:=fee m v p;let objective:=comparison p.target
  decide (w.rods.length=157 ∧ w.blocks.length=19 ∧ p.diag.length=17 ∧ p.charges.length=17 ∧
      Ten.ZeroTenStarCredits.separate m p.coreStars ∧ (∀i∈p.coreStars,10 ≤ i.val) ∧
      Ten.ZeroTenStarCredits.separate m p.ownerStars) &&
  (List.range 17).all (permitted w p.charges) &&
  p.arcs.all (Model.ZeroArcPrices.Price.check B) &&
  Classification.UnifiedKernels.HermitianBudget.check U objective.1 (allRows 10 v (sourceFaces m) t.1 t.2 w p.diag p.charges p.arcs) objective.2

noncomputable section

theorem switch_paid (z : Fin 88→Point) (k : Nat) (v : List Nat) (j : Nat) (p : Role) (charges : List Nat)
    {r : ℝ} (rp : 0<r) (small : r≤(U:ℝ)) (D : SwitchData z k v r j)
    (check : permitted p charges j=true) : Realizes U z (switchRow k v p charges j):=by
  let b:=bill charges j;let w:=leftCost p j;let x:=reflCost p j
  let L:=leg z j;let F:=refl z k v j
  have x0:(0:ℝ)≤x:=by dsimp [x,reflCost,mass];positivity
  have u0:(0:ℝ)<U:=by norm_num [U]
  have l0:0≤L:=by dsimp [L,leg,sqDist];positivity
  have rs:L≤r^2:=by
    obtain ⟨d,t,s,y,_,le,_,_,_,_,eq,_⟩:=D.geometry
    change leg z j≤r^2
    rw [eq];exact le
  have total : (w:ℝ)*L+(x:ℝ)*F≤(b:ℝ)*(U:ℝ)^2:=by
    rcases Bool.or_eq_true_iff.mp check with q|q
    · have price:(w:ℝ)+x+max 0 ((x:ℝ)/U-w)≤b:=by exact_mod_cast (of_decide_eq_true q)
      have support:=Leaves.K9.LeafNineSoft.radius_transfer rp small l0 rs D.slack
        (show 1≤(1/(U:ℝ))*(U:ℝ) by rw [one_div,inv_mul_cancel₀ u0.ne'])
      have sf:=mul_le_mul_of_nonneg_left support x0
      have lim:=mul_le_mul_of_nonneg_right price (sq_nonneg (U:ℝ))
      by_cases h:0≤(w:ℝ)-x/U
      · have one:=mul_le_mul_of_nonneg_left D.upper h
        rw [max_eq_left (by linarith only [h] : (x:ℝ)/U-w≤0)] at lim
        change _*L≤_ at one
        change (x:ℝ)*(F+1/(U:ℝ)*L)≤_ at sf
        simp only [div_eq_mul_inv,one_mul] at sf one
        nlinarith only [sf,one,lim]
      · have one:=mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge h) l0
        rw [max_eq_right (by linarith only [lt_of_not_ge h] : 0≤(x:ℝ)/U-w)] at lim
        change (x:ℝ)*(F+1/(U:ℝ)*L)≤_ at sf
        simp only [div_eq_mul_inv,one_mul] at sf one lim
        nlinarith only [sf,lim,one]
    · exact Model.ZeroBareShape.sound rp small D.geometry q
  have value : eval z (mixedRow k v p j).atoms=(w:ℝ)*L+(x:ℝ)*F:=by
    let t:=(ownerRows k (u k v)).getD j (0,0,0)
    have eq:=D.equal
    dsimp only [leg] at eq
    simp only [mixedRow,eval_append,eval_scale,Leaves.K9.LeafNineSoft.value,eval,Energy.Schur.Exact.HermitianSchur.Atom.eval,←eq]
    dsimp only [w,x,leftCost,reflCost,L,leg,F,DiskCovering.N30.Lower.B17.Unmarked.ZeroBarePhysical.refl]
    push_cast
    ring
  constructor
  · change eval z (mixedRow k v p j).atoms≤((0+bill charges j*U^2:ℚ):ℝ)
    rw [value];push_cast;simpa only [zero_add] using total
  · intro h;cases h

end
end DiskCovering.N30.Lower.B17.Unmarked.ZeroTailRows
