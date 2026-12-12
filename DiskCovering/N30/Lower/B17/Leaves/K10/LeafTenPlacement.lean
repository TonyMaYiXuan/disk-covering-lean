module

public import DiskCovering.N30.Lower.B17.Leaves.K10.LeafTenNames
meta import DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineDispatch
meta import DiskCovering.N30.Lower.B17.Leaves.K9.LeafNinePatterns
public import DiskCovering.N30.Lower.B17.Leaves.K10.LeafTenSources
meta import DiskCovering.N30.Lower.B17.Leaves.K9.LeafNineWords
meta import DiskCovering.N30.Lower.B17.Leaves.K10.LeafTenSources
meta import DiskCovering.N30.Lower.B17.Leaves.K10.LeafTenNames

@[expose] public section
namespace DiskCovering.N30.Lower.B17.Leaves.K10.LeafTenPlacement
open DiskCovering.Geometry.Basic (length)
open K9.LeafNineWords K9.LeafNinePatterns K9.LeafNineTariff K9.LeafNineDispatch K9.LeafNineRingExit K9.LeafNineCoreChart

def localName (k : ℕ) (ps : List Pick) (n : ℕ) : ℕ:=
  if n<35 then n else if n=35 then 44 else if n<portBase (patch k ps) then
    (if k=1 ∨ n=37 then 35 else 43) else 35+(ps.getD (n-portBase (patch k ps)) default).slot

def physical (k : ℕ) (ps : List Pick) (back : Bool) (n : ℕ) : ℕ:=
  let a:=localName k ps n
  if back then DiskCovering.N30.Lower.B17.Leaves.K10.LeafTenMirror.label (role k).sum a else a

def vertices (f : ℕ→ℕ) (t : Triangle) : Finset ℕ:={f t.1,f t.2.1,f t.2.2}
def slots (t : Triangle) : List ℕ:=[t.1,t.2.1,t.2.2]

def bridges (k : ℕ) : Triangle×Triangle:=
  let w:=role k
  ((34,own (w.getD 0 0),35),(35,own ((w.take 2).sum),34))

def exteriorName (k : Fin 4) (back : Bool) (v : ℕ) :=
  if back then DiskCovering.N30.Lower.B17.Leaves.K10.LeafTenMirror.label (role k).sum v else v

def markSlots (ps : List Pick) := ps.map (fun u=>u.slot+1)

def tailChecks (k : Fin 4) (r : Bool) (w : Word) (back : Bool) (ps : List Pick) : Bool :=
  let p:=patch k ps
  let actual:=rawExterior 10 (allocation k r) (leafMask k r) w
  if taxed p then (List.finRange 17).any fun i=>
    let tail:=tails.getD i.val default
    let marks:=markSlots ps
    decide (tail.family=k.val ∧ tail.fans=p.fans ∧ marks∈choose tail.fans.length ((List.range 9).map (1+·)) ∧ DiskCovering.N30.Lower.B17.Leaves.K10.LeafTenSources.fits tail marks=true) &&
      (DiskCovering.N30.Lower.B17.Leaves.K10.LeafTenWords.outside tail marks).all (fun t=>actual.any (fun q=>decide (cyclic (image (exteriorName k back) back t) q)))
  else true

def certified (k : Fin 4) (r : Bool) (w : Word) (back : Bool) (ps : List Pick) : Bool:=
  let p:=patch k ps
  let f:=physical k ps back
  let raw:=rawExterior 10 (allocation k r) (leafMask k r) w
  let extent:=exteriorSource p
  let F:=selected p
  let S:=K9.LeafNinePatterns.star p
  let J:=unionFaces p
  let corners:=bridges k
  let outside:=wing p
  let rays:=[corners.1,corners.2,outside.getD 0 default,outside.getD 1 default]
  let v:=vertices f
  decide (p∈bank ∧ 34≤extent.witnessStart ∧ extent.witnessStart+F.length≤88 ∧
    (F.map v).Nodup ∧ (S.map v).Nodup ∧ (J.map v).Nodup ∧ outside.length=2 ∧
    (v corners.1)≠(v corners.2) ∧ (v (outside.getD 0 default))≠(v (outside.getD 1 default)) ∧
    (v corners.1).erase 44⊆v (outside.getD 0 default) ∧ (v corners.2).erase 44⊆v (outside.getD 1 default) ∧
    44∉v (outside.getD 0 default) ∧ 44∉v (outside.getD 1 default) ∧ 44∈v corners.1 ∧ 44∈v corners.2 ∧
    S.length=2+(allocation k r).getD 1 0-(if leafMask k r=0 then 0 else 1)) &&
  (rays++S++J).all (fun t=>decide (t∈F)) &&
  S.all (fun t=>decide (44∈v t)) &&
  F.all (fun t=>((slots t).all (fun n=>decide (17≤n ∧ n<extent.witnessStart ∧ 17≤f n ∧ f n<45))) &&
    (slots t).any (fun n=>decide (f n<34)) &&
    raw.any (fun u=>decide (cyclic (image f back t) u))) && tailChecks k r w back ps

def checks (k : Fin 4) (r : Bool) (w : Word) : Bool:=
  if w.ears∈masks k w.body then true else
    let normalized:=if r then backwards w else w
    match searchAt 8 k normalized with
    | none=>false
    | some (rev,ps)=>certified k r w (r.xor rev) ps

/-- Arcs and positions are generated from the bounded width composition and its unique
possible cut. The finite computation also checks every installed face and both true wings. -/
def covers (k : Fin 4) (r : Bool) : Bool:=
  (digits 9 (17-(role k).sum)).all (fun b=>(maskChoices 9 k b).all (fun cuts=>checks k r ⟨b,cuts⟩))

set_option maxRecDepth 200000 in
private theorem paid : ∀(k : Fin 4) (r : Bool),covers k r=true:=by native_decide

theorem pick (k : Fin 4) (r : Bool) (w : Word) (legal : w.body∈digits 9 (17-(role k).sum))
    (ears : w.ears∈maskChoices 9 k w.body) : w.ears∈masks k w.body ∨
    ∃(e : Bool) (ps : List Pick),certified k r w e ps=true:=by
  have h:=List.all_eq_true.mp (List.all_eq_true.mp (paid k r) w.body legal) w.ears ears
  change checks k r w=true at h
  by_cases ring:w.ears∈masks k w.body
  · exact Or.inl ring
  · rw [checks,ite_eq_right ring] at h
    cases ans:searchAt 8 k (if r then backwards w else w) with
    | none=>simp [ans] at h
    | some x=>
      obtain ⟨e,ps⟩:=x
      dsimp only at h
      rw [ans] at h
      exact Or.inr ⟨r.xor e,ps,h⟩

end DiskCovering.N30.Lower.B17.Leaves.K10.LeafTenPlacement
