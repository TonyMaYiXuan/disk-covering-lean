module

public import DiskCovering.N30.Lower.B17.Unmarked.Model.ZeroBalancedSource
public import DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineSoftMount

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Unmarked.Model.ZeroBareRows
open DiskCovering.Geometry.Basic (length sqNorm)
open Rings.RingMesh Leaves.K9.LeafNineTariff DiskCovering.N30.Lower.B17.Unmarked.ZeroLocal Energy.Schur.Exact.HermitianSchur Classification.UnifiedKernels.HermitianBudget

structure Role where
  rods : List Nat
  blocks : List Nat
  deriving Inhabited

abbrev Anchor := List Int
def u (_k : Nat) (w : List Nat) : DiskCovering.N30.Lower.B17.Unmarked.ZeroCapRows.Rate:=⟨w,[],0,0,[],[],[]⟩
def central (t : Triangle):Triangle:=(34+t.1,34+t.2.1,34+t.2.2)
def source (k : Nat) (w : List Nat) (fs : List Triangle) : Source:=
  ⟨47,DiskCovering.N30.Lower.B17.Unmarked.ZeroCapRows.rimRows k (u k w)++DiskCovering.N30.Lower.B17.Unmarked.ZeroCapRows.ownerRows k (u k w)++fs.map central,[],false,0⟩
def mass (q : Nat) : ℚ:=(q:ℚ)/1024
def shortfall (a b x : ℚ):=max 0 (23/5*x-a-b)

def mixedRow (k : ℕ) (w : List ℕ) (r : Role) (j : Nat) : Row 88:=
  let t:=(DiskCovering.N30.Lower.B17.Unmarked.ZeroCapRows.ownerRows k (u k w)).getD j (0,0,0)
  let x:=mass (r.blocks.getD (j+2) 0)
  let a:=mass (r.rods.getD (2*j) 0)
  let b:=mass (r.rods.getD (2*j+1) 0)
  let A:=DiskCovering.N30.Lower.B17.Unmarked.ZeroCapRows.own j;let B:=DiskCovering.N30.Lower.B17.Unmarked.ZeroCapRows.own (j+1)
  let F:=Leaves.K9.LeafNinePatterns.softBlock j t.1 A B
  let α:Terms 88:=[(a-(23/10)*x,.rod (node j) (node A)),(b-(23/10)*x,.rod (node j) (node B))]
  ⟨scale x F.1++α,1,0,a+b+x+shortfall a b x,false⟩

def allRows (k : Nat) (w : List Nat) (fs : List Triangle) (b j : ℚ) (p : Role) (d : Anchor) : List (Row 88):=
  let edges:=(source k w fs).edges.drop 34
  let extra:=[(DiskCovering.N30.Lower.B17.Unmarked.ZeroCapRows.ownerPolygon,41*maximum-max (1/3) j),
    (DiskCovering.N30.Lower.B17.Unmarked.ZeroCapRows.shellPolygon k,((24-k:Nat):ℚ)*maximum-b)]
  (edges.zip (p.rods.drop 34)).map (fun (e,a)=>rodRow (node e.1) (node e.2) (mass a) 1) ++
  (List.range 17).map (mixedRow k w p) ++
  (extra.zip p.blocks).map (fun (s,x)=>⟨s.1,mass x,0,s.2,false⟩) ++
  d.zipIdx.map (fun (x,i)=>pinRow (node i) ((x:ℚ)/2^44))

def accept (k : ℕ) (w : List ℕ) (fs : List Triangle) (b j : ℚ) (r : Role) (d : Anchor):=
  decide (r.rods.length=157 ∧ r.blocks.length=19 ∧ d.length=17) &&
    Classification.UnifiedKernels.HermitianBudget.check U BareCollar.ChordFloor.lower (allRows k w fs b j r d) DiskCovering.N30.Lower.B17.Unmarked.ZeroCapRows.objective

theorem soft_bound {z : Fin 88→Point} (k : Nat) (ws : List Nat) (r : Role) (j : Nat)
    (paid : let t:=(DiskCovering.N30.Lower.B17.Unmarked.ZeroCapRows.ownerRows k (u k ws)).getD j (0,0,0)
      eval z (Leaves.K9.LeafNinePatterns.softBlock j t.1 (DiskCovering.N30.Lower.B17.Unmarked.ZeroCapRows.own j) (DiskCovering.N30.Lower.B17.Unmarked.ZeroCapRows.own (j+1))).1≤(28/5:ℝ)*(U:ℝ)^2)
    (same : sqDist (z (node j)) (z (node (DiskCovering.N30.Lower.B17.Unmarked.ZeroCapRows.own j)))=sqDist (z (node j)) (z (node (DiskCovering.N30.Lower.B17.Unmarked.ZeroCapRows.own (j+1)))))
    (leg : sqDist (z (node j)) (z (node (DiskCovering.N30.Lower.B17.Unmarked.ZeroCapRows.own j)))≤(U:ℝ)^2) :
    Realizes U z (mixedRow k ws r j):=by
  let t:=(DiskCovering.N30.Lower.B17.Unmarked.ZeroCapRows.ownerRows k (u k ws)).getD j (0,0,0)
  let a:=mass (r.rods.getD (2*j) 0);let b:=mass (r.rods.getD (2*j+1) 0);let x:=mass (r.blocks.getD (j+2) 0)
  let L:=sqDist (z (node j)) (z (node (DiskCovering.N30.Lower.B17.Unmarked.ZeroCapRows.own j)))
  let f:=Leaves.K9.LeafNinePatterns.softBlock j t.1 (DiskCovering.N30.Lower.B17.Unmarked.ZeroCapRows.own j) (DiskCovering.N30.Lower.B17.Unmarked.ZeroCapRows.own (j+1))
  have xp:0≤(x:ℝ):=by dsimp [x,mass];positivity
  have l0:0≤L:=by dsimp [L,sqDist];positivity
  have h:=mul_le_mul_of_nonneg_left paid xp
  have v : eval z (mixedRow k ws r j).atoms=(x:ℝ)*eval z f.1+((a:ℝ)+b-23/5*x)*L:=by
    simp only [mixedRow,eval_append,eval_scale,eval,Energy.Schur.Exact.HermitianSchur.Atom.eval,←same]
    push_cast
    dsimp only [a,b,x,L,t,f]
    ring
  constructor
  · rw [v]
    change (x:ℝ)*eval z f.1+((a:ℝ)+b-23/5*x)*L≤(((0:ℚ)+(a+b+x+shortfall a b x)*U^2:ℚ):ℝ)
    dsimp only [shortfall]
    push_cast
    by_cases small:0≤(a:ℝ)+b-23/5*x
    · rw [max_eq_left (by linarith only [small] : 23/5*(x:ℝ)-a-b≤0)]
      have ok:=mul_le_mul_of_nonneg_left leg small
      change _*L≤_ at ok
      nlinarith only [h,ok]
    · rw [max_eq_right (by linarith only [lt_of_not_ge small] : 0≤23/5*(x:ℝ)-a-b)]
      have ok:=mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge small) l0
      nlinarith only [h,ok]
  · intro e;cases e

theorem sound (k : ℕ) (w : List ℕ) (fs : List Triangle) (b j : ℚ) (p : Role) (d : Anchor)
    (accepted : accept k w fs b j p d=true) (z : Fin 88→Point)
    (rods : ∀e∈(source k w fs).edges,sqDist (z (node e.1)) (z (node e.2))≤(U:ℝ)^2)
    (units : ∀i : ℕ,i<17→sqNorm (z (node i))=1)
    (outer : eval z DiskCovering.N30.Lower.B17.Unmarked.ZeroCapRows.ownerPolygon≤((41*maximum-max (1/3) j:ℚ):ℝ)*(U:ℝ)^2)
    (inner : eval z (DiskCovering.N30.Lower.B17.Unmarked.ZeroCapRows.shellPolygon k)≤((((24-k:Nat):ℚ)*maximum-b:ℚ):ℝ)*(U:ℝ)^2)
    (soft : ∀s : ℕ,s<17→Realizes U z (mixedRow k w p s))
    (floor : (BareCollar.ChordFloor.lower:ℝ)≤eval z DiskCovering.N30.Lower.B17.Unmarked.ZeroCapRows.objective) : False:=by
  obtain ⟨sz,paid⟩:=Bool.and_eq_true_iff.mp accepted
  have eq: d.length=17:=(of_decide_eq_true sz).2.2
  apply Classification.UnifiedKernels.HermitianBudget.sound U _ _ _ paid z _ floor
  intro row mem
  simp only [allRows,List.mem_append,List.mem_map] at mem
  rcases mem with ((⟨⟨e,a⟩,em,rfl⟩|⟨s,sm,rfl⟩)|⟨⟨s,x⟩,area,rfl⟩)|⟨⟨x,i⟩,index,rfl⟩
  · have r:=rods _ (List.mem_of_mem_drop (List.of_mem_zip em).1)
    simpa [Realizes,rodRow,Classification.UnifiedKernels.HermitianBudget.Row.ceiling,eval,Energy.Schur.Exact.HermitianSchur.Atom.eval] using r
  · exact soft _ (List.mem_range.mp sm)
  · have use: s∈[(DiskCovering.N30.Lower.B17.Unmarked.ZeroCapRows.ownerPolygon,41*maximum-max (1/3) j),
        (DiskCovering.N30.Lower.B17.Unmarked.ZeroCapRows.shellPolygon k,((24-k:Nat):ℚ)*maximum-b)]:=(List.of_mem_zip area).1
    simp only [List.mem_cons,List.not_mem_nil,or_false] at use
    rcases use with rfl|rfl <;> simp only [Realizes,Classification.UnifiedKernels.HermitianBudget.Row.ceiling,zero_add,Bool.false_eq_true,false_implies,and_true,
      Rat.cast_mul,Rat.cast_pow] <;> assumption
  · have hi:i<17:=by have a:=(List.mem_zipIdx' index).1;omega
    exact pin_at_unit _ _ _ _ (units _ hi)

end DiskCovering.N30.Lower.B17.Unmarked.Model.ZeroBareRows
