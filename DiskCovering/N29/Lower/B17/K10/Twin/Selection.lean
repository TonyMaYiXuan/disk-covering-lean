module

public import DiskCovering.N29.Lower.B17.K10.Twin.FormBank
public import DiskCovering.N29.Lower.B17.K10.Twin.RatioWindow
public import DiskCovering.Exact.Certificate.FinsetCheck
meta import DiskCovering.Exact.Certificate.FinsetCheck
public import DiskCovering.Exact.Certificate.CompactStream
meta import DiskCovering.Exact.Certificate.CompactStream

@[expose] public section

namespace DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Selection
open Zero.Classification.SeventeenTen.FanLength.ZeroSource (lookup)
open DiskCovering.Exact.Certificate
open Central.Classification.SeventeenCentral B18.Classification.Eighteen DiskCovering.N29.Lower.Classification.Eighteen K11.Classification.SeventeenEleven DiskCovering.N29.Lower.B17.Classification.SeventeenEleven
open scoped BigOperators Fin.NatCast
abbrev H := Fin 10
structure Plan where
  fan : Nat
  left : Nat
  right : Nat
  mask : Nat
  copies : Nat
  groups : Array Nat
  nodes : List (Nat × Nat)
  deriving Inhabited

def available (xs : List DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Form.Row) := xs.toArray
def action (s : Plan) (code : Nat) := (s.nodes.lookup code)
def aligned (s : Plan) (r : DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Form.Row) :=
  decide (r.fan=s.fan ∧ r.left=s.left ∧ r.right=s.right ∧ r.mask=s.mask ∧ r.copies=s.copies ∧ r.groups=s.groups)
def verify (s : Plan) (tab : Array DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Form.Row) : Nat → Nat → DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Ray.Box → Bool
  | fuel,code,z=>
    match action s code with
    | some 0=>DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Ray.bank.any fun ray=>decide (ray.code=code ∧ ray.bounds=z ∧ ray.upper<9/10)
    | some (j+1)=>match tab[j]? with
      | none=>false
      | some r=>aligned s r && decide (r.code=code ∧ DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Ray.boxAt 20 code=z)
    | none=>match fuel with
      | 0=>false
      | n+1=>verify s tab n (2*code) (DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Ray.split z false) && verify s tab n (2*code+1) (DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Ray.split z true)

def shape (s : Plan) (t : Ticket) := decide (s.fan=t.ordinal ∧ s.left=t.left ∧ s.right=t.right)
def fits (s : Plan) (actual : H→Nat) :=
  (List.finRange 10).all fun a=>
    let group:=fun i : H=>s.groups.getD i.val 10
    ((List.finRange 10).all (fun b=>decide (group a=group b → actual a=actual b))) &&
    decide ((((Finset.univ : Finset H).filter (fun b=>actual a=actual b)).image group).card≤s.copies)

def prefixSum (g : H→Nat) (n : Nat) := ∑ k∈Finset.range n,g (k:H)
def flag (W : Finset H) (i : H) : Nat:=if i∈W then 1 else 0
def code (W : Finset H) (j : H) := prefixSum (flag W) (j.val+1)%prefixSum (flag W) 10
def small (w : H→Nat) := decide (∀ a : H,((Finset.univ : Finset H).filter (fun j=>w a=w j)).card≤3)
def planSet (B : List Plan) (t : Ticket) := B.filter (fun b=>shape b t)
def covered (B : List Plan) (t : Ticket) :=
  let rows:=planSet B t
  (Finset.univ : Finset H).powerset.checkAll (fun W=>decide (small (code W)=true → rows.any (fun s=>fits s (code W))=true))

def readPlan : CompactStream.Reader Plan:=fun p=>do
  let (k,p)←CompactStream.readNat p
  let (l,p)←CompactStream.readNat p
  let (r,p)←CompactStream.readNat p
  let (m,p)←CompactStream.readNat p
  let (d,p)←CompactStream.readNat p
  let (g,p)←CompactStream.readList CompactStream.readNat p
  let (a,p)←CompactStream.readList DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Form.readPair p
  return (⟨k,l,r,m,d,g.toArray,a⟩,p)

noncomputable section
theorem terminal (s : Plan) (fuel code tag : Nat) (z : DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Ray.Box) (P : Point)
    (inside : z.contains P) (cost : ∀ ray∈DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Ray.bank,ray.bounds.contains P → ¬ray.upper<9/10)
    (plan : action s code=some tag) (ok : verify s (available DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Form.bank) fuel code z=true) :
    ∃ r∈DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Form.bank,aligned s r=true ∧ (DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Ray.boxAt 20 r.code).contains P:=by
  cases tag with
  | zero=>
    have paid : DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Ray.bank.any (fun ray=>decide (ray.code=code ∧ ray.bounds=z ∧ ray.upper<9/10))=true:=by
      cases fuel <;> simpa [verify,plan] using ok
    obtain ⟨ray,h,pass⟩:=List.any_eq_true.mp paid
    obtain ⟨_,eq,cheap⟩:=of_decide_eq_true pass
    exact (cost ray h (eq.symm ▸ inside) cheap).elim
  | succ j=>
    cases row:(available DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Form.bank)[j]? with
    | none=>cases fuel <;> simp [verify,plan,row] at ok
    | some r=>
      have paid : (aligned s r && decide (r.code=code ∧ DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Ray.boxAt 20 code=z)) = true:=by
        cases fuel <;> simpa [verify,plan,row] using ok
      obtain ⟨params,loc⟩:=Bool.and_eq_true_iff.mp paid
      obtain ⟨id,eq⟩:=of_decide_eq_true loc
      have h : r∈DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Form.bank:=by simpa [available] using Array.mem_of_getElem? row
      exact ⟨r,h,params,by rw [id,eq];exact inside⟩

theorem chosen (s : Plan) (fuel code : Nat) (z : DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Ray.Box) (P : Point)
    (inside : z.contains P)
    (cost : ∀ ray∈DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Ray.bank,ray.bounds.contains P → ¬ray.upper<9/10)
    (ok : verify s (available DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Form.bank) fuel code z=true) :
    ∃ r∈DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Form.bank,aligned s r=true ∧ (DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Ray.boxAt 20 r.code).contains P:=by
  induction fuel generalizing code z with
  | zero=>
    cases plan:action s code with
    | none=>simp [verify,plan] at ok
    | some tag=>exact terminal _ _ _ _ _ _ inside cost plan ok
  | succ n ih=>
    cases plan:action s code with
    | none=>
      have leftRight : verify s (available DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Form.bank) n (2*code) (DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Ray.split z false) &&
          verify s (available DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Form.bank) n (2*code+1) (DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Ray.split z true)=true:=by simpa [verify,plan] using ok
      obtain ⟨left,right⟩:=Bool.and_eq_true_iff.mp leftRight
      rcases split_covers inside with l|r
      · exact ih _ _ l left
      · exact ih _ _ r right
    | some tag=>exact terminal _ _ _ _ _ _ inside cost plan ok

theorem compatible {s : Plan} {a : H→Nat} (ok : fits s a=true) :
    (∀ i j : H,s.groups.getD i.val 10=s.groups.getD j.val 10 → a i=a j) ∧
    ∀ i : H,(((Finset.univ : Finset H).filter (fun j=>a i=a j)).image (fun t=>s.groups.getD t.val 10)).card≤s.copies:=by
  unfold fits at ok
  have rowCheck (i : H) :=Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok i (List.mem_finRange _))
  exact ⟨fun i j=>of_decide_eq_true (List.all_eq_true.mp (rowCheck i).1 j (List.mem_finRange _)),
    fun i=>of_decide_eq_true (rowCheck i).2⟩
end
end DiskCovering.N29.Lower.B17.K10.Twin.Classification.SeventeenTen.FanLength.ZeroSource.Selection
