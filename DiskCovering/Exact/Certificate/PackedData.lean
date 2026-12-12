module

public import DiskCovering.Exact.Certificate.CompactData

@[expose] public section

/-!
Pure bounded byte decoding for large integer certificates.  A packed payload
starts with `!`; the remaining URL-base64 bytes encode signed varints through
bounded LZ copies and a canonical byte Huffman code.  Raw bytes, intermediate
bytes, bit length, word count, and complete input consumption are checked.

This decoder makes no mathematical assertion about the resulting integers.
Every consumer must still apply its original semantic certificate checker.
The existing `CompactData.Payload` container and plain representation remain
supported, so representation changes do not alter downstream input identity.
-/

namespace DiskCovering.Exact.Certificate.PackedData

private def base64Digit (c : Char) : Option Nat :=
  if 'A'≤c ∧ c≤'Z' then some (c.toNat-'A'.toNat)
  else if 'a'≤c ∧ c≤'z' then some (c.toNat-'a'.toNat+26)
  else if '0'≤c ∧ c≤'9' then some (c.toNat-'0'.toNat+52)
  else if c='-' then some 62 else if c='_' then some 63 else none

private structure Base64State where
  buffer : Nat := 0
  bits : Nat := 0
  out : Array Nat := #[]

private def base64Step (s : Base64State) (c : Char) : Option Base64State := do
  let digit←base64Digit c
  let buffer:=s.buffer*64+digit
  let bits:=s.bits+6
  if 8≤bits then
    let remaining:=bits-8
    return ⟨buffer%2^remaining,remaining,s.out.push (buffer/2^remaining)⟩
  else return ⟨buffer,bits,s.out⟩

private def base64 (cs : List Char) : Option (Array Nat) := do
  if cs.length%4=1 then none else do
    let s←cs.foldlM base64Step {}
    if s.buffer=0 then some s.out else none

private structure ByteCursor where
  data : Array Nat
  offset : Nat := 0

private def readUIntAux : Nat→Nat→Nat→ByteCursor→Option (Nat×ByteCursor)
  | 0,_,_,_=>none
  | fuel+1,factor,total,c=>do
      let b←c.data[c.offset]?
      if 256≤b then none else do
        let next:={c with offset:=c.offset+1}
        let value:=total+(b%128)*factor
        if b<128 then return (value,next)
        else readUIntAux fuel (factor*128) value next

private def readUInt (c : ByteCursor) : Option (Nat×ByteCursor) :=
  readUIntAux 64 1 0 c

private inductive CodeTree where
  | empty
  | leaf (symbol : Nat)
  | branch (zero one : CodeTree)

private def insertCode (symbol code : Nat) : Nat→CodeTree→Option CodeTree
  | 0,.empty=>some (.leaf symbol)
  | 0,_=>none
  | _+1,.leaf _=>none
  | n+1,.empty=>do
      if code/2^n%2=0 then
        return .branch (←insertCode symbol code n .empty) .empty
      else return .branch .empty (←insertCode symbol code n .empty)
  | n+1,.branch zero one=>do
      if code/2^n%2=0 then
        return .branch (←insertCode symbol code n zero) one
      else return .branch zero (←insertCode symbol code n one)

private def buildTree : List (Nat×Nat)→Nat→Nat→CodeTree→Option CodeTree
  | [],_,_,tree=>some tree
  | (len,symbol)::rest,previous,code,tree=>do
      if previous≤len ∧ 0<len ∧ len≤32 ∧ symbol<256 then
        let code:=code*2^(len-previous)
        if code<2^len then
          let tree←insertCode symbol code len tree
          buildTree rest len (code+1) tree
        else none
      else none

private def canonicalTree (lengths : Array Nat) : Option CodeTree :=
  let symbols:=((List.range 256).filterMap fun symbol =>
    let len:=lengths.getD symbol 0
    if len=0 then none else some (len,symbol)).mergeSort
      (fun a b=>decide (a.1<b.1 ∨ (a.1=b.1 ∧ a.2≤b.2)))
  buildTree symbols 0 0 .empty

private structure BitCursor where
  data : Array Nat
  limit : Nat
  offset : Nat := 0

private def readBit (c : BitCursor) : Option (Nat×BitCursor) := do
  if c.offset<c.limit then
    let b←c.data[c.offset/8]?
    return ((b/2^(7-c.offset%8))%2,{c with offset:=c.offset+1})
  else none

private def readSymbol : Nat→CodeTree→BitCursor→Option (Nat×BitCursor)
  | _,.empty,_=>none
  | _,.leaf symbol,c=>some (symbol,c)
  | 0,.branch _ _,_=>none
  | fuel+1,.branch zero one,c=>do
      let (bit,c)←readBit c
      readSymbol fuel (if bit=0 then zero else one) c

private def huffmanLoop (tree : CodeTree) :
    Nat→BitCursor→Array Nat→Option (Array Nat×BitCursor)
  | 0,c,out=>some (out,c)
  | n+1,c,out=>do
      let (symbol,c)←readSymbol 32 tree c
      if symbol<256 then huffmanLoop tree n c (out.push symbol) else none

private def huffman (count bitLength : Nat) (lengths bytes : Array Nat) :
    Option (Array Nat) := do
  if bytes.size≠(bitLength+7)/8 then none else do
    if bitLength%8≠0 ∧ bytes.getD (bytes.size-1) 0%2^(8-bitLength%8)≠0 then none else do
      let tree←canonicalTree lengths
      let (out,c)←huffmanLoop tree count ⟨bytes,bitLength,0⟩ #[]
      if c.offset=bitLength then some out else none

private def copy (distance : Nat) : Nat→Array Nat→Option (Array Nat)
  | 0,out=>some out
  | n+1,out=>do
      let value←out[out.size-distance]?
      copy distance n (out.push value)

private def lzLoop (limit : Nat) : Nat→ByteCursor→Array Nat→Option (Array Nat)
  | 0,c,out=>if out.size=limit ∧ c.offset=c.data.size then some out else none
  | fuel+1,c,out=>do
      if out.size=limit then
        if c.offset=c.data.size then some out else none
      else do
        let (token,c)←readUInt c
        if token%2=0 then
          let count:=token/2+1
          if count≤limit-out.size ∧ c.offset+count≤c.data.size then
            let literal:=c.data.extract c.offset (c.offset+count)
            lzLoop limit fuel {c with offset:=c.offset+count} (out++literal)
          else none
        else
          let count:=token/2+3
          let (distance,c)←readUInt c
          if 0<distance ∧ distance≤out.size ∧ count≤limit-out.size then
            let out←copy distance count out
            lzLoop limit fuel c out
          else none

private def unzig (n : Nat) : Int :=
  if n%2=0 then (n/2 : Nat) else -((n/2 : Nat) : Int)-1

private def wordsLoop : Nat→ByteCursor→Array Int→Option (Array Int)
  | 0,c,out=>if c.offset=c.data.size then some out else none
  | n+1,c,out=>do
      let (value,c)←readUInt c
      wordsLoop n c (out.push (unzig value))

private def decodePacked (count : Nat) (chars : List Char) : Option (Array Int) := do
  let bytes←base64 chars
  let (rawBytes,c)←readUInt ⟨bytes,0⟩
  let (lzBytes,c)←readUInt c
  let (bitLength,c)←readUInt c
  if c.offset+256≤bytes.size then
    let lengths:=bytes.extract c.offset (c.offset+256)
    let data:=bytes.extract (c.offset+256) bytes.size
    let lz←huffman lzBytes bitLength lengths data
    let raw←lzLoop rawBytes rawBytes ⟨lz,0⟩ #[]
    wordsLoop count ⟨raw,0⟩ #[]
  else none

/-- Pure decoding only.  Packed and plain payloads have exactly the same
declared signed-integer word count, and both require complete consumption. -/
@[no_expose] def decode (p : DiskCovering.Exact.Certificate.CompactData.Payload) : Option (Array Int) :=
  match p.encoded.toList with
  | '!'::chars=>decodePacked p.size chars
  | _=>p.decode

def parse {α : Type} (p : DiskCovering.Exact.Certificate.CompactData.Payload) (read : DiskCovering.Exact.Certificate.CompactData.Reader α) : Option α := do
  let values←decode p
  let (value,c)←read ⟨values,0⟩
  if c.offset=values.size then some value else none

end DiskCovering.Exact.Certificate.PackedData
