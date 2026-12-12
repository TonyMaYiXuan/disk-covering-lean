module

public import DiskCovering.N29.Lower.B16.Whole
public import DiskCovering.N29.Lower.B15.Bridge.Templates
public import Lean.Data.Json
meta import DiskCovering.N29.Lower.B16.Whole

@[expose] public section

namespace DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Whole.Rows
open Lean OwnerAnnulus.Sixteen OwnerAnnulus.Sixteen.Wide Leaf.Classification.SixteenLeaf.Trace.RunBook B15.Bridge.Classification.FifteenBridgeCore.Source
def ids : Vector ℕ 4:=#v[2891,3040,3208,3209]
def rowWords : Vector (Vector ℕ 10) 4:=#v[#v[1,3,1,1,2,2,1,2,2,1],#v[1,3,0,2,2,1,2,2,1,2],
  #v[2,2,2,1,2,1,2,2,2,0],#v[2,2,2,1,1,2,2,2,1,1]]
def source : Option Json:=do
  let obj←(Json.parse (r#"{"schema":"n29.b16.ten_shell_six_degree.v1","rows":{"2891":[2,[13,1,13,2,12,12,23,23,5,2,4,4,23,9,26,13,13,1,12,2,12,8,8,1,1,1,1,8,1,8,2,4,4,23,9,26,13,1,13,3,3,4,10,12,15,10,9,8,6,4,5,8,8,5,11,11,10,6,6,2,2,2,3,3,4,4,12,8,13,2,3,2,6,2,6,4,3,4,8,12,13,9,7,7,5,4,4,8,8,5,11,11,10,6,6,2,2,2,3,3,3,4,12,10,15,2,3,2,6,2,6,10,9,8,6,4,5,2,3,3,17,22,2,1,1,1,1,2,22,17,35,25,18,8,8,14,14,8,8,17,25,25,17,8,8,14,14,8,8,18,25,35]],"3040":[2,[1,1,1,167,644,630,304,362,221,1,1,1,334,334,387,1,1,1,644,215,745,2,2,1,1,1,1,1,1,1,1,1,1,329,331,389,181,143,158,92,97,101,276,328,314,1,1,1,1,2,1,1,1,1,380,277,411,1,1,1,2,1,2,6,3,4,242,407,428,272,156,221,1,1,1,126,121,113,325,337,296,6,4,1,1,1,1,1,1,1,419,318,471,1,1,1,2,1,2,80,80,106,274,315,394,310,242,237,1,1,1,1,1,1,2,2,2,1,1,1,357,628,24,1,1,1,1,17,1000,4,3,368,301,3,3,299,443,433,254,4,4,273,266,3,3,278,443,427,315,3,4,301]],"3209":[2,[12,8,8,9,11,8,8,11,15,12,8,16,12,13,6,6,6,7,8,12,8,11,9,8,7,8,5,7,5,8,8,11,15,12,8,16,6,7,6,12,6,13,10,10,18,14,14,22,18,10,10,18,9,14,11,8,15,8,12,16,18,10,10,18,14,9,12,8,8,9,11,8,12,13,6,6,6,7,8,12,8,11,9,8,7,8,5,7,5,8,8,11,15,12,8,16,6,7,6,12,6,13,10,10,18,14,14,22,18,10,10,18,9,14,18,10,10,18,9,14,20,10,11,17,15,10,10,15,17,11,10,20,33,35,35,33,20,10,11,17,15,10,10,15,17,11,10,20,33,35,35,33]],"3208":[3,[9,5,9,12,19,18,1,1,1,17,23,30,1,1,1,5,5,3,1,1,1,22,22,18,1,1,1,1,1,1,8,10,12,16,12,19,1,1,1,7,5,7,12,15,19,13,16,21,1,1,1,1,1,1,15,12,19,16,13,21,10,9,6,10,6,9,10,8,12,12,16,19,1,1,1,1,1,1,1,1,1,22,22,18,7,7,5,1,1,1,5,9,9,19,12,18,1,1,1,1,1,1,1,1,1,17,23,30,1,1,1,5,3,5,22,9,19,22,19,9,29,19,16,18,14,1,1,16,16,14,11,12,26,29,15,15,15,15,29,26,12,11,14,16,16,1,1,14,18,16,19,29]]}}
"#)).toOption
  let kind←(obj.getObjVal? "schema" >>= Json.getStr?).toOption
  guard (kind=="n29.b16.ten_shell_six_degree.v1")
  (obj.getObjVal? "rows").toOption
def get (j:Fin 4) : Option (ℕ×Array ℕ):=do
  let book←source
  let row←(book.getObjVal? (toString (ids.get j)) >>= Json.getArr?).toOption
  guard (row.size==2)
  let k←(row.getD 0 Json.null).getNat?.toOption
  let rates←(row.getD 1 Json.null).getArr?.toOption
  let w←rates.mapM (fun v=>v.getNat?.toOption)
  guard (w.size==152)
  return (k,w)
def enc {k:ℕ} (t:Leaf.Classification.SixteenLeaf.Trace.RunBook.Fee.Triple k) (lift:Fin k→Fin 29):=Outer.Book.sorted (lift t.1).val (lift t.2.1).val (lift t.2.2).val
def fullRows (j:Fin 4) : Vector (Leaf.Classification.SixteenLeaf.Trace.RunBook.Fee.Triple 29) 40:=
  let g:Fin 10→ℕ:=(rowWords.get j).get
  let z:=((templates.get j).toList.map (fun t=>enc t embed13))++
    ((Outer.Book.originalFaces g).toList.map (fun t=>enc t embed26))
  let sorted:=z.mergeSort
  Vector.ofFn (fun t=>Outer.Book.unpack 13 (sorted[t.val]?.getD 0))
def model (j:Fin 4) : Catalog:=
  ⟨(rowWords.get j).get,templates.get j,fullRows j,fun e=>((get j).getD (0,#[])).2.getD e.val 0⟩
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem divided_all : ∀ i,divided (model i):=by native_decide
set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem sources : ∀ (i:Fin 4),((get i).getD (0,#[])).1=(if i=2 then 3 else 2) ∧
    ((get i).getD (0,#[])).2.size=152 ∧ ∀ e:Fin 152,0<(model i).prices e:=by native_decide
end DiskCovering.N29.Lower.B16.Classification.SixteenRingCore.Whole.Rows
