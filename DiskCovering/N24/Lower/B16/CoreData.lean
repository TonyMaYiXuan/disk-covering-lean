module

public import DiskCovering.Exact.Certificate.CompactData

@[expose] public section

namespace DiskCovering.N24.B16.CoreData
open CompactData
def patterns : Payload := ⟨84, "7 d p 41 5d 4w 68 7 d 21 48 5k @7,4 3t 2p 4h 48 4w 7 d 3t 5d 1k 4o @e,4 5d 48 34 5s @7,5 4w 68 7 l 41 5d s 4w 68 7 3p 2p 4h s 44 4w @7,4 3w 48 4w 7 3p 5d 3w @16,4 3p 5d 3w 48 4w 68 3n 5d 3q @7,4"⟩
def routes : Payload := ⟨120, "3weleloljb 3welgku05z 3x36dwlnur 3xvfg49wcy 3xwzohyrdn s5fktnb6ep s6wev5wh7k 1fd1lt4oenz 1feifun9ph8 1gu1sl66plv 1gvimmos0fi 1h3ej727tql 1h4vd8kt4ju 1mju1yqvf2t 1mju1z10jkj 1mjxkdfvxu0 1mlaw09gpvo 1mlb40tqct4 cbvm5q30wmk cbvm5rbw9pk m7o691k59ph m956ftlnko7 m9ej6fhoos5 oq077rwg00x oq0aq6bbeb6 166vo426c9bt 166vo426dyyr 16i1vw7fpraa 16ib8mtbqveo 174qsfz50q3g 174qsfz50r3o 175iunst43nn 176zuukumels 17797l6qniq9 18ywwo5qi6nx 18yx06k5dkxs 19m4ip57vewf 19m4m7jmqt5w 19nuvmj5etzf 19nuz4xka89a 1ekvz7hdf3o9 1ekvz7hdvy85 1ekw2pvsrcie 1ekw9qk6dekp 1ekw9qxhtwr8 ay6lonpv02ki ay6lonr3vfoa ay6m2ssxxslt ay6mvmkzcpqu ay6mwm3jaw3x jpjs1yobmzhb jpjsvryx0307 jpl925gd5agr jpl9vyqyidz9 jpliew296ekp jplj8pcuji37 lwfgfq5v9q99 lwfh9jggmtrd 118hr68ywv2uj 118hr68ywwsh3 118sxe1468ktg 118t6qrq29oxg 119fmakvvjjnc 119fmakvvjkn6 119gecspjmx6n 119hvczhl585e 119i4pq3h6c9c 13fn4rltod0me 13gacdmt5q8vc 13gc2qk739nxy 17tzsjqjaa2ib 17tzsjqwlqko2 20egicf8slkox 20egicf8snac9 20egicf9d8ljk 20egicfaizmtx 20egicfam3ymk 20jdz18k1un1a 20jdz18laq052 20je8dz5xvr60 20je8dz76r49e 20t98vunqwqp6 20t98vunqwrom 20ta0y2hf048j 20tbhy99gif7i 20tbrazvcjjbj 21d3lrwzr64u8 21d3lrwzr65ug 21d3lrwzr6xvz 21d3lrwzr8eac 21d3lrwzr8nij 21d98fxi173uv 21d98fxi18tht 21dkenpnaklte 21dko0g96lpxq 21e73k9ezvkna 21e73k9ezvln4 21e7vmh8nyy6l 21e9cmo0ph958 21e9lzemlid96 22q86et9jz2uy 22q86etasufyc 2303yywl13fxf 2305pbtyymv0h 23k36grlnafj1 23k36grlnc56d 23kem1acsp1ms 23l1tnbca29v5 23l3k08q7loya 27dtf50b5n9kx 27dtf50oh3rr2 27y2bugozpg6d 27y2buh2b5ycw 27yr9tf2em3in 27yr9tffq2los 2gq0mlvdfnz7y 2gq0mlvdfo07e 2gq0mlwhe1ize 2gq0mlykuz1nb 2gq0mlyy6fjt2"⟩
attribute [irreducible] patterns routes
end DiskCovering.N24.B16.CoreData
