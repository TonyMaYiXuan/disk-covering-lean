module

public import DiskCovering.Exact.Certificate.CompactData
public import DiskCovering.N19.Lower.Hexagon.GramData.Codec
public import DiskCovering.N19.Lower.Hexagon.GramData.Row
meta import DiskCovering.Exact.Certificate.CompactData
meta import DiskCovering.N19.Lower.Hexagon.GramData.Codec
meta import DiskCovering.N19.Lower.Hexagon.GramData.Row

@[expose] public section

/-! Exact Gram-dual certificates and source geometry for this half-partition block. -/
namespace DiskCovering.N19.Hexagon.GramData.Block000
open HalfInput GramData.Codec

private def payload : CompactData.Payload :=
  ⟨7647, String.intercalate " " [
  "g 5v 5k 5v 0 j 1e 47 2s 47 0 b p 1u 2 1 gjdgxs 1 1 5yc1s 7 1 0 @3,3 2 1ugfdb @c,1 2 66fh7 0 1 7nrht 89oqgw 1 ybet 0 1 1a0wb 3b2ozk 1 10ewl 1njchs 1 \
19imr 22f6m8 b 17psp 7fx28 1 3vw5l ntc74 4 @10,2 1 1 0 @3,6 h 1 gjdgxq @c,7 3 0 1 9 0 1 1b 0 1 gjdgs1 0 1 1o 89oqgv 1 6 0 1 2 @10,6 @x,8 @3,5 12 1 gjdgxp \
@c,7 @u,3 4 0 1 c 0 1 1f 0 1 61vfoi 0 1 ahi14b 0 1 28 @f,5 @l,3 @1l,7 @3,d i 1 gjdgxm @9,5 89oqgt 1 3 @9,2 5 @6,2 3atqll @6,2 1w2tgz 2d1x9y 1 8 @9,2 5 \
@o,3 @6,2 @u,7 @3,4 -2p5bor @55,1 -3vw5h ntc74 0 1 0 0 5g9nl @4v,1 415nv @50,1 -1w23d @5b,1 g i -e9 v68 t 8vp2c5x20w fr15sfba4f 12 -3vvl3h0rgg 590dxh3rdh \
1k -43edr0ns3k @6,1 13 -3fvzivb47c9z42x 7rg3br4zuv0sdde 1l y0gbe0tafcciww 3vq1nvkhxfie6op 23 -31fqujigi67x0rf @6,1 1d -nzaoueh5ng15yucddlv \
5hevcg3z5q6mqbxhcuri 1m -ekjp5c4xnir1k3to88w 2qpfo81zkv3bd5yqofdr 24 -7yxcef9cgijvp997z2n 1tsyg5dbpwq7krz5sa96 1n -501xzndjspikgm3wqzexa9og \
2rjxk3efj8clqsh7olqwd6cwz 1w -z1xm17ym8vmjcpdo55ucd80i 0 25 -12u5c2smqkosssmqkkgsi21of 0 1x -pgx2tquoqvbewmproogxwdxvmm5fxg0ykx \
lmlaeaqviez1btrq0att3e6omaasu99mtd 26 o7kck8k1p9xgdh38w6bssbcrtunk3mdwe8 0 27 -1auddulsi14wrfwdn727e2x6zt7du0vtqr1b8szhjr \
2a8h8jz6vv5urpro81wyyfxb2gi86v6mzn8dp187jh 2t @78,2 5yc1s @15,1 4f48pih5x4w @11,1 1t4f38407fpbcwao @u,1 w3dvtgcagtdfaie72z28 @q,1 \
2iounbvvdhkmxbt8e30sadx4w0 @j,1 5939bsj19afuxil1lgi6oxtmm4n1ejingikg @f,1 4kbde8ag4ead3fn06g6stsesswle920skqnk4236zypkhs \
606j2trp87st3pz9esazadlixbbwnobq0xfdz0885c6ldi9t fmb3hs0xq1p9s3g9fl5vcmj5o7hb30bp4zhb7vaxdbcr9fft5ta8 5v 5k 0 1 -blxw73 @21,1 37m2n9 0 -2vvqlb @q,1 @4,2 \
47 2s 0 1 -cpvnyl @8,1 h3f1w3 0 hlim5 117lb4 6ntus5 @i,1 ycp uv4 ycp 0 0 1 hld 7ps hld 0 88imlf @i,1 -hj3atf @e,1 -6pj4t5 0 -7dr4xqu5l p3stis7qh \
nzugr2a9s 0 1xuwxd8ifq4rwcj 2vssvn8egrczgjk 5tkqs3pjb6ebp1l ef00e860bssxaps l07tr559hhsv7ef bj77ikxlv1fxu68 24rus7pcdquxl7y @7,1 71vurr 44ud8g @9g,4 \
@9q,4 e p @a,4 v 1e 15 2 u0iuw3 @9q,4 6 dy7bj @95,2 @8w,3 4nh9p5 @c,1 6 @6,2 4 xu0kt @9q,2 1b3n3f @l,2 gxiuz 0 1 1r7qct 0 1 9p61p @9w,2 628k7 @4y,1 7 \
6ussh tro8w 4 367p97 @i,2 mupm7 @c,1 @9w,c 5 @8k,3 5 0 1 gjdgvv 0 1 1e 0 @9,4 @7z,b 10 1 89oqgu 1 34um0e 44ud8f 1 nzu5b 2r88tm 1 5 gjdgxo @9w,d 1n5i7 \
8dvob 1 dapm1q @6,2 3 @i,7 16ythx3 @2b,1 -3l3tn @2a,1 kvbv3 @42,1 -qj9b3 @6,1 10ei9 2bq2y 1jlga7 @6,1 fcv1 @56,1 o 9 kvbv3 n2ill5 i -bvpgq76r e8nxbpr4 r \
2s9mdqfoye9 uitgcamocn4 19 2lkixxeou66o548056hm77l1h2p7p9 18qxfnjr9p65ycv5dbohubf1yjr68zk j 49hhctg5gr1xx iugo0fot6cmjk s 93igp2tldq7isgl 936vcvkdqj97di8 \
1a -1gpwsrx8g99xbviym6fy7f6pb5j7k4rqqms3 1n7wt5oftz8ywtu3ak451l9dobla4h0or1ts t 51li0zmmwvpjczz7ynpq7s7r aug3wxcsl2jsxudrw4r18on4 12 \
-46kp854ci77g8a4yvi80 3n5rtud4bw9m4j7dc22z 1b 5271nwajvutu4hicob1an35x9y3d88eanpag79fl1r bg52gy3ych79gq4yuch67sol47wt9n2gj9n5383xf4 1k \
-reb3jkdowyiceho00lc @6,1 13 -1qqe4rd1mbogvwies9scbg8t3nhav46hlvn5s 1bz60x2piplmwn7juu1u3ugez8rc8bli7n29t 1c \
b1agzs8mpehmg9urjjvqujb4662781gep1lebju7sn5z1hggnrmyk0 sxsdbmf0sbdrs9uxogd04b4d6522khuxrk617494i7iwg3e3t1ykcn 1l 1xauri1zxnqffluo8t9k1wsdrntqvpnvzeo0 \
6uqkpao7tddk3bd4eku0js25191qwii13alz 23 -pmsm8ngtbsevn0rwk5h5qukzkk4s5y0sl3b4 @9,1 1d b7kc9bosm0qs2cf7z457eoo1oyfo99w5cenafj1h2v9lpgev1yvyh2usfajt07j \
fhpfcu9g8bq2ogyaoucs7sga2emet4r81rjugoqpisejgvenpf3qo80oxgrl7vt 1m -gxzodyf7imoyyxddu4d4mxd2arum1fy7crto95hc0 26vrkiou5kskdqn6s4b74i8q6snejpsfxeuesdypj1 \
24 -10b3ohzthlrz34p7a4fewyh8ish2smywy1rj8044jk 0 1n smmkuii6l1lzgsxxoizj5j8tuupkli6l6ly1sbugq9iud3ldcyfyeb3ghibg0qzgdo3esalhxrg9ts8sg98is5h8s62o0 \
2yvzycy3qbcreay50pdnxux3zwp5axx7srv4c1qyzwin5x5dsq4wzmvp60bkzaeu9pyrfo939zfa8famh6ss5bmclcx2c5 1w \
-1mmltaf8u6tymck875xwdngd88ylg7v3odlocy8cqf3rmf26eyn080rn02q018qkq5f0b4bqwot0w67v7qs4r2cy88yghs 0 25 \
-blj2lyebev77dbqf1xzqzdinstslsz3zg89b9ronkvl7uybshvhv8z4ak1ire749ty9tzp53nqwcm2coye5imsffgg 0 1x \
-7953mb4bwsgvdb02fvzkt0ju7cdrxmo6m0w89jhiqd5bcpz62szxmedw194nxva4kz24vin4y8mysbkm4wwuzc6qx2jri680dk8aj \
9t8efwnupkx4bdxop58ugj0yixh835j5s0ynynq4prmrgyk567pmnnai48ch3dc5pacn68batauaxcv2u5lrwha7yrs442vbtvybx 26 \
1r9mimi86y7lyua6ckfymx9v1dqvnnjndxdbyjhedrkpdrk3boocblcqyrmiik9eq8yetbz8kj5wicy3q57b1a4zjnrwvcjqie680 \
39qstavy8iz1fsn88dqy5icbib5qp1udxcbjzjwpkl7l5nipq2kjjvri1es5p4g1wfg7q2rrlrm3n4acy1v9atrenl9ddcyfxynfz 27 \
-ln7x3jwpi0vhtn4addoy3gx71quysqba8sm8ojpclss5elt5sw79s1ldjnl257z2qrnym8jwnbyaatwk9lh6odj4fbw2im4fa3ah2iclatc \
11d2o0xkm015xse7mjxes6q6y3xobqvxk2iys4hmx8gtnoysdazodt9fn9n6sa20few90hibczc3zkc7np9mlq1pwcdl9hihrb87f19rwnij 4m3px1 @5n,1 uj3ykv6cpep 5arm34ufq70g @18,1 \
9mb9hgakbt5vkj1zxxq8 @y,1 a685vxbobxnnpju5pbave1jlvbwwq0w84bqps @u,1 b0q3fi3zzuptw85rhesznw3izjy3frzwj9dungxbls @q,1 \
fc69lu5ywaw37pgskiajct454up5qi2rfj6flwci73n8bkbcmwfasht0rb11us5qabag4n54m5nk896kfgkr285a0875kw @j,1 \
mk3ag8n3xindyl2aqpd18555xydnhzchd0bj9k1fp870a8p61p5f19jueffnqxcmgag4e86vt7tgrhoxl5ddgvdioag6wf6bn5p7bz7y8 @f,1 \
2hgfwkpaw6lkpcis4l84f9zgoy2a4dbf288uxlsbkvaeue4rczx6j7xxn0010gnh456iqozoe43n2c6ahwvepck1av79bk1bjs3e1e1rmj1vck5c \
qibm9d68t6ak3iney0grfj4akl3dx4kcuuwhjgp9tbr21qv5r67dy473ug200so7cljrb4njk4ro2awu81bnxpjbmpjn7in8uran282h99cw40jxc9 \
1yyt6irjw6hzpaow6bsu5fp94afj3eni8dxe16udocqr9tctd55apwfent33cegvhqri8gx7l38zuwrocdwfd7kwstu8dsnbvehcu0ft6965mh1exafsx34 @8b,6 -h3f1w3 @2x,1 -wz44x @33,1 \
-49urh1 @6,1 @8b,6 -37m2n9 @8,1 4et45 bwo3k b9me7 @e,1 @8b,a 1k5lnr @g,1 @8b,1 0 @8b,2 -1k8zhrn5ax 21z16coivt 1c1i1sf0jk 0 8706nvhgt5d75eb \
8huf83iikzmqxkw ol0jzmgefg3lg6x 16h844hkkwy5qnwg 8n8hpdnbcv8zf49 6soc6h7m2e3sqv4 8yteys382copkef ws0qnhxv8lgsll8 buzasd @16,3 @8b,8d e9 b4 3 5 1b @8,3 97 \
b4 1 2 2a 1 @qc,3 hwm6sb 0 @88,3 4 121xzl @q9,2 92svs3 @9,4 7 1 0 4 rt5xp @l,2 fo861 0 1 11ztv @88,2 4q6pn 0 1 1gs757 @c,2 ak1bz @9,1 b bidd1 @8h,1 1 \
2k36q7 @9,1 @8b,c b 1 gjdgxr @o0,a @88,4 5ighn9 1 5 @i,2 a @9,3 m1tyl 1 2 7clzj 1 gjdgnw @c,2 q @i,2 n @6,2 b 0 1 7 0 @pi,4 @x,3 2 @f,2 2 @9h,d @3,l d 1 \
@9t,9 @ab,2 1 @ab,2 3 5ighn8 1 v @i,2 1q17h5 0 1 3pc2ca @c,2 11 @r,3 1dm4et 1 1 @at,2 @o,3 1 @o,2 @x,4 0 1 @1c,a @3,d h @u,3 gjdgwv @r,2 3 @19,3 @16,6 \
@13,a y14o87 @5n,1 -bt3 255s -zwcev @7h,1 1d23vd @6,1 28buv5 0 1ne3ml 0 -603b1 @bs,1 k 9 @c,1 10l7n4f i -55705iut 7j14ly1s r 1ywlgb7l9vjz b7eusgfj0gsg j \
147uhil7r 1qpuoteghs s 30frzh0tvbzx 2lco1b92qv0nwg t 2cenkkuary6n96wkhzfzd 1v0ymsu4ww7xr6c42pmu8 12 -2edxxzytkzje96874 3r3f3rphsit5tqagx 1k \
-gurzd10qiso6aoe8 0 13 b0xvun4vrdpk4708ajsbi4arvidd59lvk 1mw1jn0m9dj7wgsltt5anr7uvobg31nr7f 1l 57kmhlrtg4yijex7t38b81ekbxii3w2kg 0 23 \
-k9t6ub1dgfpylgvona7na75altyypl8n4 0 1d -19hqojkegscgcav2zusgsk4kg65c54b9qexjrwf 4x8drddigvc8oqguh27v2ixmqk3sb4w9uqai46t 1m \
-wb9x074cjek222aveuknie6jcmkh2p7n5dfy8 737r0j9dmuq9mnpp5ujynspe0sy932qbb4qn7h 24 xvalfnvgfjq5teev1dhfp44g8xs8r5b5sdips 0 1n \
-2608eh5iiqrbfjwnldaorp2dssxpiw91wcroty8qdb4 18z2abten5nc2kk0mng0gykbep52aqky97ruxap1oyxx 1w -38d9500677dbq0vtgha83cx5vpa807wa74hp2ygmt6fn \
9zsiamj9596okkg517k3roij9l4idwnm1q6vedkdjrjc 25 -3fhfjq0kw8tys9ymiinoxhe2s7l9syy7xal04tvxk1yb 0 1x \
-186p90bagg8qa3m5ifavolp6hneel30uai6hjnqul31w740rwzrarr 14c9ghvar43fjuhk13edwrukonp6sbuwu0wf0pk1dgd5jg2a2taxmp 26 \
1f08qm5vtwj0476osp2a7x28wd7y6ye9qzpujz5lizmsvc9ikxtco0 0 27 -5y4kjyly6wvtklhsb66e9ij1qoikba69eg4n27afg4vz84vr2n1bwj3p0y5fz \
7v2xrucud8kwmkwcfx911zncyepsvqc15zrcq53fvbezfzyvfda3klv1r0vor @1m,1 @1x,1 1l5gumh 9gdnq9d3o0o @18,1 hs9uhlf6u29zhjf28 @14,1 \
4d671qh5fp7qokowlmx253baum9qj18vsw @u,1 12ygr3tcdsapc6ras1c80icixnwc6ysxg8fhgqo @q,1 a6dzcsp6lvrblelt48xaplg6csxyei7dm4auyt0jsx8g @j,1 \
35waml2e1pzc7gnx29xzs2nope92ynlrayhth0jr0mdzilxt87qu800 2mcz9a4a4euyviys5b30cnvsbgwlmks0dzx48pp5afsztbzmh4fd6vacl0ak9 \
5obqo6ttr5ats9pl6wq96ewib6xxtrj0zgmr0r1sxb1mtex1ywr3fghshvvljydj4 ru2zmhoov95mv2cozfzpaaul220i5hv3ly6pbu22kqhdh3dmirog2pa205oyi41lmomp \
1nqpyxaai1iiel3x0c0wfj15ce28q53h6f557fsz56hrsik978uu9jbi7v1to9c9p1hyjk000 e9 b4 0 1 -doo735 @m,1 -1 0 3rg44f 0 -1 @s0,5 -70n93 bwo3k 2kbfjr @e,1 8369af 0 \
8g5ydn 0 5n29 3fgg 9 p @be,4 2cjd 3fgg 5h1a3v @g,1 -abyttx @3h,1 -690giz 0 -6nqp1yblf89 c4o3r42wbbt a4yz8l3lp8g 0 4r1iwrehs1lof5nzj 5klps6wmlq0eh8irk \
e94kqa7hc4t19gzyl rv0kwyj50m20e6lts 797d3vrva22tevji1 @4,1 2wtc3xf2nakudswof @7,1 d0xtx1 @be,3 97 b4 @be,4 1 2 @a,4 1h 2s 2k 1 3 @ah,2 73w52r @4c,1 @b5,3 \
@bn,3 3 lyzmj @w,1 2 paoef @ge,1 @bh,7 1apiyt @o,2 ln1j3 0 1 8h1hz 0 1 3q65t @kg,2 85yj 1uz9k 1 10ahh3 @r,1 7 jus37 @be,2 42ifn ntc74 1 cpu89 @bn,1 @bk,c \
7 1 gjdgxt @bh,a 3 0 @jy,4 9 0 1 k 0 1 29 0 1 gjdgkv 0 1 6o @o,3 vc2sb 1 h @10,2 @c2,4 2d1x9z 1 5 @9,2 4 @13,5 @bk,6 @bn,w @3,9 9 @13k,6 @13h,9 1v 0 1 \
gjdgsq 0 1 18 0 1 f 0 1 8 @39,5 3 @2f,b @23,t j @bk,3 gjdgvz 0 1 f @bw,2 @o1,4 @d5,m as1l6z @i1,1 -1arfnp @6m,1 -d614d @6l,1 2vkg7 tro8w f9pwl @6j,1 \
2mwzn ilsnk -rk7hv @8,1 o 9 @c,1 35fxhno i -21ilf66p 2x1f0ckw r 5hl58zn46lv 1333jzl6v2bk 19 cs13k72zs5sypy57t31rrqsv88cm0n \
1umex5yn3ejr6yyjpmeuohuisdxs84cg j bqz3xkn5hmgg9 3zhwahm29rqnw s 9tklxjaaj4gya5ozx 1he9xri0yvu40ldnk 1a -46ebcfytiy1i5rmavokbmxi17zbf78z9ca3b3 \
2j0jf8y8n0htgwn8pq91d7zivq74zwiif5b0g t 1jwa2rhn2bf282sqyokyx5b 3noyvsksk31v1ny7m88708g 12 -1933zo00mrlpui4lm4g ze2x7c6mmf5scatpgv 1b \
b4mm4kepq94ca5eig8shzm4db1a4vcgm5t4ajy6yqj mg3pm4pncqm5pxejpkdm31m3ev04ln7tfokj3cqf7k 1k -7ziykdl5sfzyaez29k @6,1 13 -9hkgbhn2rcj6cvys18hphw2gjjejkbtmv4 \
1e9zhxq0gj31c8f0ygt9uzbt4tspuynlxgr 1c 6w0g805biux1hvn3s7e6hw85u8r366kfinywvvh3kc2q9ll1klph hgo4e3q3ekjkbmwsvu6l9fmcrdfwypx4juwbb5naeprvdbc9x3fu 1l \
w5oghfonvjz0lzyql7f4w32drkhehhjsw grbtz8o5id0g2t0bhlrabrxplxkmbjvb5l 23 -t7ue7z5778em7zixuabbltizhilc65c35s @9,1 1d \
2yczc3922fpp5jq0lbmtgkrmd2z9iw3anvh9ucde48yr9vfdac71k3tlkor5kqf a4n1udfodtteqesfg5nr3sl0x2r11c4n9zglkajdp34104oo1k35mat2qj52568 1m \
-102wwfhg07p41yldgn5jowszrk6fnt7eel802fpc 3jr88853jyfrqh1utp9ch01hmxf6tvot2gksmj0b 24 -2edmr8pueazeih1opyz9tjmn7ircc931gxvvtvk \
bm40qx6v9occ83fw5khhwqbf6b75zlw3hvcf501 1n eijb4ew7qywm2c3vi1utcgyxosjpo6w3kl66xtb7vjwygm4aolvsw77catgjlr74yfuejyciw0os8ovxouohvo34x1sao \
1ruk7d8ksmwpk9gnbc99v1wr246c33a2uvh1eyrgh19wcxjs4q5c00zu7hqde06e0hcbaoag7oefphvfw9olooohflctdn 1w \
-10y73craukpko7ibdpcqnqomg9gqgwqhvw1c6upmru1u7wheeirsg0tn9dynbwur6dt7i46236pc2u2ghwzm3stt5fm70g 0 25 \
-23g8g2qbcdijzxzccb80moidy7wq0yto3bw94u8z1cmv449y7a90s2hon6ksyvmq2f3tfqc1ru1lon7ak3544fjq2v4 0 1x \
-1jlnzod8noqenl97gg5b2ofv49qs7uiql9ptkgvjzcuppwdhcflafx2l4lljo7kiumyh0968ge23mrg0gfajfjppysv95wktncx9b \
1h497kaxuaf9njy3kvyb2bmj6i55avaxdvdym6ffz8bdwa27cjjjteqy47n43bx4jj6t2m0sfqsnrw05dl15grvm7txmbdty4a43p 26 \
1l31osnj3o7swfydy63owzj485k747aeewdpzfi9c0rdw1dmccq8sb2477w76vgtusno5fr5k23i0t4o5g6gprtzgwuc9fsw189xc 0 27 \
-q1hzski4vqdbxktq5m4s5takt08z8dadhhqracdd0f9b8knr7095xg1ngqaxve41awzljrb1mjixhted1zjp3ngnban2s902j4iib65jz28 \
10no2k4b0mgw57klef83xjqmc025jsguyfrdciolmfphng1aw24vc4btd2li2v15x5tz3uvwnq801v9yohbyrv6lhks75kk0mba2f2v8h4pd 5o72ol @95,1 1fnq0w9drzwn 2w89hawiau6tc \
2y68rm0jvv9hd0wh4el ib7swu6jyo5ix3xwl4w @y,1 4tpevf9ufyufnvu46j4bm5wn08dh31bl2ps @u,1 n3huyvve0so38drf8x2scudik1hg3wyivd9mxds0 @q,1 \
ge9j3qr6j3lnygfpv94p5k1y64wlb6nmn2crelfm7mjirbum9zsagskqprardzp4oh7myu5x36fessqp5s2khx74zhqj28 @j,1 \
pj4j2mloi5d32lkbq361tton3523gbmwv9perpkw15l88vso61pvcpni2n9ofojhh9d1lflzpzlx2opmrggdkzwsb42yukblby0q2ghs @f,1 \
28ponbmgsj84nifmf2q3qdhqe3vwbh6wnswrwkth4c2kdl75vjp8r34662de4rzr1zcdp75vn86d5neq4a7in002k16vxv3axhb7nm7kr3y2iha8 \
jxbnq3jquzr7r8jtkcp05ovlty31nwoz1c8rrubor4flyky8rmfefqthfrhu5uatsdd6jjeggr6o0yzgrjykb8cgjcue73ubi0zxrqiysnz7lhf3e1 \
1af1cauzw1ce20ez8xzn1lb9fjn2tn8ly0grbwn57dgbcfqdtbe4fduj70q1w18mbfgua78wcszxoeq1ynhsrnfbq1x7qfnrvpob6pbmnx7jz8690h04kcg @ck,6 -2kbfjr 0 3abz95 0 -2b337 \
tro8w @ck,6 @at,2 3t127l @3f,1 7608lt @4,1 @ck,a 20o9xx @e,1 @ck,1 0 @ck,2 -3aa1v39u0h 5968lffcc1 43mx0ymxhc 0 jidypbn4llylo1n lq582vucn7uqikg \
1mj5w3yxdstvt04x 30mq4ef7r839oku8 2xhvtao9csr69zx3 2ewkwbjdekvey29s 9k3gry4x423jqh5 @7,1 4xwq8b @4d,1 @ca,4 3 5 e9 @ns,3 @8,2 @c,2 1h 0 2g 2 9lav05 @w9,5 \
igtaj @n1,2 @be,3 deh0n @1e,1 @w9,4 2m6oz @np,2 20n00j @l,2 45j5f @wf,2 kql8v @6,2 fs32n 0 1 1kt3v @3f,1 7 81cuv @ce,2 gnlxx @l,2 gnm4j 0 @ce,c 3 @6z,3 \
@l4,3 gjdgw5 @6,2 t @f,3 @jm,j @3,3 13 @1gv,4 @c,6 @26,2 @fh,3 1 @1x,2 9 @6,2 h @c,2 1njcf9 @ew,2 kl @9,2 1h 0 1 j 0 @ov,7 1 @g8,2 @x,4 @r,2 @1c,7 @1l,9 \
@3,j h @1gj,c 3 0 @1hm,4 e 0 1 14 0 1 6q 0 1 gjdgmu 0 1 11 0 @dk,4 @l,3 5 0 @fn,d @d8,t 2h7dad @3k,1 -253psv @37,1 ge5x @jk,1 d4pdh @6,1 1off5l @6,1 \
e08rp @4,1 33fz @c8,3 3n5bc c83iv1 i -484v9r7b 7jnyb5i8 r 489kvo2qcn 93j14n2he8 19 9ppsknp9vnvr3943no1d6ni3uiry2j ljdss9nra4ajhzas4kwfnddmsm2w1kw j \
qp2ekvll5euj 5spy59xmdpds s 3dcnscoj61gp8bah 12u04fj242wvo2rk 1a -inh22gp3zd9050boonoj9w5v7opeda6t53r gjq7ad4vgtm25ts75jgcbmrj0m8wpq7flz4 t \
26bfsy09re6r39lgpy1ct3 hhcgwyv07mt77m40qa2311 12 -304sm3lk54ddw8yyqdc afudd7zyv66ow9eyczt 1b 4yp2qyk1nrx00z0dcn01jsrdjn6asnq5qtmjd9wemz \
tsq6so1rz7dwhkq0o9ddyfng9cufjx9t7l0q14ivm8 1k -3lzebij2q1hdqtsukn4 @6,1 13 -1o48p7bs40jfzuv9q2apkly2jhc9hx1mg3k 16gqaa9pdhu7jzh8sfxhb9e7eggyh4acg09 1c \
e05xdimv2k4ic1qdpeuf2htriswfz85mtaf2pvfdynbq79s1qy88q wkkxic8jlvjd8owih2pjgznksfhi9o4ytpvk94o6jq0ppciozom09 1l 3qfq3s6uu90011uxw2mqgobs4g6gacjzsw \
e5krff8ghy2intqxhb5rr4qgthnhpfg5c3 23 -jg83wafus4nrqxhigyaypvx6xsyfn48s1s @9,1 1d 1o2dlx6thg6xbj6a3aj45slht1yl79j0hcbquupit2mcd60gyggu1hy0wv8d5bn \
42dqt5f0dlnb8ycy1wmxpcd1nevo0jt1n4u7c2ocm57gaasmvo68h3la5ekbn5s 1m -kdbxjjgei4nrtbhdrkp8i6inyl3sivdvmzr6o 31bkwhaabwz7s30c7wbxrzw7ecpl46lbwhmp35 24 \
-1jv53t3ami8of2l2xjshnflbghp715m01wigzk 0 1n 55zbctin6qjshj2fvpku9ums5c43vqroavlzjd8dp2ae9n9bo7jj6643owbwrn5z23tlki0lhxnuamzko8mxzdu6okjk \
cwc3appro1cm14maj2ihmrrgksjprrat5nv76ghwr2qfexlo1tap95lnhxp62a8bced90ksykwu07tzx7yivaepsnl7f 1w \
-9aa6icqnzlq81t744lxdyyjlk4pphxyrjj13fdweisao7macah9ba3s5rvnm1iglntkag75mipcogc20ow4r30brvke8 0 25 \
-oyuqhgcv21hetmjczk11mecw8daxlkatdhhcqt46x6vnhmvgka3pp09k95v13ngk0770nttpqr1tpo28zmz5s7q4g 0 1x \
-283n6rhapqojuvmdv2fjlvji54ekbdk3vqc66uin4faxx35ehfv4mlsza8fju0co5sw3l55mi2c5pyb3gmgr1vzd3jyw6fq642w8 \
2idi7cvyid8ri2y4wlapea2fxrnm7l8ko6n6yo1bloseueb9iynkv0dr7hjqhj7efaitqm7zmtcvarw0yaeoqrws587s0o2tvzqv 26 \
296z25bwryrozcd86gz206c8wq5ysyls5ekcxxclawy49568i8agtqkhb6t3i5ilbgqg7mfwrwvjbvde1pg2iv1b49znsu0pq77k 0 27 \
-n3v8prlb1zm96yfrf0saajzkp3eqfh0to45syiilhi895gg5lilsq83mjws8kif1b7pddl9aovounqkx3a9tyvvhsl4yrbgscggq1dhn28 \
13le477qqmqlfw3b4ttvf4w63988ondmk2jkb5g70xhwui6k6muaa0dx758r9trasgsd0bxbzijmw1nlkylhc2zyp14j2j96nvutd6tudih @1y,1 @23,1 4p2aqld6yv cmwfkg1g5r4 @18,1 \
tle048nwqtnkvlsmh34 @y,1 khvrrb6k40wgap2orjn8a5koobvtplbun7k 1lp4154fgael3tl6g62atrxzwkpi57h9a5az8nn ly2p9uxidflzshh0j4cmqz03upyaexfok4sl1w0 @q,1 \
7ekr2b94c3haksx9601ok90dk6qbmbxcx912hkp3vh0jhp9ixbw5v57ki7yga53byqo2k1k8vlqwuy7frxw88d1sbgmbk @j,1 \
wnxobkdyabp41fncb22x35tgbsrsx6yufg2g76u0ixnawmuv9gl37awjhvtw29t4a0qe713x3x2bru56ox38oxf2elx2qnaykbiixhc @f,1 \
2uzshy7ozaodpbnu9zbmhijljybunubq6vpjq0fj7gknoyazeaq037j9m296uyd1rmmhlyw410pambmxncwdz1uyspfadadp47uhqhohim6awao \
1qi3abiwy2xq7ulwz2rsrjykujderdo3rodkdx6nn3odaidxnkfiwzl9ecqbfr78eciv3v71hazya4b3weij0oleziekch0ufhqntkzivojh8dukor \
46eqat8zwm3f2aan9ktxiu0gx82p3wcsg28zsf5u53j4yt9piwsg7bmma0vyovr5nss7boqnpg9yfqvwsjwtkviu0as6pxyddws3ovcm7en4dbm281jg1s 3 5 0 1 -chi9q9 @6f,1 -2c896l 0 \
-4729nj 0 @4,1 @s,1 97 @ck,3 -af0rjn @6r,2 0 -1scc01 0 @c8,2 9 p @ca,2 0 1 @c6,2 @ca,2 @c8,e 1zxno8sw1aowtsq7 17gag5ropafph14w @c8,4 @by,4 @os,4 b @18h,3 \
@c,2 1b 2s 33 @8b,4 4kzexn 0 @c5,4 @os,3 1gtoqd 0 2 230hih @8q,3 @os,5 ggv91 @8q,2 c9jqr 0 1 3i303 0 1 26wb 2bq2y 1 7ag01 @a8,2 10gagn @f,1 b 2egpsj 0 1 \
2ef8g1 @cb,d @1f,3 a @72,d @ae,5 @an,4 @at,3 @c,2 @bn,3 1 @qy,2 x @6,2 3b 0 1 giugl @f,2 z58hb @c,2 d @f2,3 evu4g 1 l @i,2 d 0 @pv,4 @bz,4 @2i,2 @c2,6 \
@192,4 @c5,9 @2i,4 @9n,h @qg,1 9 @f,c @c2,6 4 0 @bk,4 a 0 1 i 0 1 19 0 1 s @rj,2 gjdgff @rj,2 6g 0 1 5 1i4hwj 1 o @9,2 2 @f,2 9 @t7,3 @s4,b @s7,c @cq,t \
@ie,4 @12x,3 7 @i5,2 gjdgvd @ih,5 @iq,3 @13c,z fyj1qn @52,1 -l8g85 @5p,1 -cj0wb @5u,1 4d6m7 @id,1 bicjj @6,1 h8eql @5o,1 -9gbr5 0 k 9 -1qn4hj 10pzj2c i \
-1becy4ol 1w04gmzk r zfd0vjyiad 6bqptz3wszk j 75yrkca3 6bhc5whw8 s -15y6do6ih3bf 2xt5mu8wpvoz4 t 1t0gxfcb4w4ymt13arml 1oww31vmmrhnopgeurrw 12 \
-68gzk26ftv0idtkw 93eae5pv0zwac077 1k -1nsv746kx3rz74g0 0 13 3yjeft2nxhfi0hkd5skhsqxxuq14w00 13rwd14x2y9u068mgcdy2g8gkslsd3eh 1l \
3j70b6zmgdhqqkahhwwg4ieeqfkedc0 0 23 -exwbam5hv60caqmr3y9q3wszt951uyo 0 1d -1njr742jpuewbjygkeiffogc02lvctg37ayv 6f8e2ep40uwkew49apwd1uf13hzoltw8d5np 1m \
-aqbagu8l5pekdmtmfn2sg51ldqgzx0jniww0 1ynkaqho89fy8jtau9wvzkalc2hwio4uk0q8n 24",
  "636w0zwo9iw8844myxz8qxls74snrb2zpc00 0 1n -g2d6m1lvxwu4ngopes1arkghlw5145zjckbmnwg0 83br801cwm1t7zannsqloplq77q9dejloy6x9pmjd 1w \
-2s3ouvd4ljw3vj0wjiijud8oaw6lc7n6cp6qr92bk 0 25 -2vkhxw7rt46sh52r31xj888ug45llaaz1pa6cua7j 0 1x -bw302vh50izqwe2652fjbt98ae6mqy75n7c8pvjybqurq4tgzr4 \
afxag65t8ec7vs8s5ssv2ev7ceyxdtyyrik1exmqx9k9dq4sjfl 26 4f61z2d4gi7hswkvsix5u22f7mtk87alokw1ib7dj6put3mns3k \
3hb3he1xqss2mlexdxlmcsyeg4zn4lznl66ogz7kz36r4kplih7 27 -rdj63fnz5anmh8hxoez0nuwn7ymx4guyiqp9d4xji683uynneltyw8074 \
10vndlrjm1p5gd8pqme7tl4i6m2khd4rrvsxpmgxun42e0ovoylx25i963 96hvrl @1t,1 5oqejpnb xqmhrv8uylmo @18,1 28mvlw009jend6z28 @14,1 \
4gowzttksit7fajr5hmrvhs08shsjbb4 @u,1 i9sznsdv63md4s70hxdj22rv081gbqs6rvgu8 @q,1 2y867bkku95c0sz6n0fxtyo0cx8jimrmjc6s8tz8cg \
vbrvcihfp70nncqcheel78lm18ws5hwwajo48sw8rsos56edmar 3r9ebiy1ui42yiexf48855knwo7micja8nokfe0pb4ft6cye6xwcg \
7dj2pyb4eqmovg55bofyptp8itbao85jz5scbozkj0ta04z4zpzetwg8f ena2ugjpw5mfsl1g8pu8by8ojg5n07kqno3kyz8aljkr87fv1620hxums87wg \
16al6m6r16pyve6jh74tzjjmvtenawnnm1jbd7iqnv6c2xybbd1ourrp64m6hoh7h 2leaah2e8u1v2071mhbo7h4ao6d52ibr5vg5i2pmj4p5hdvtur5y3g9zyr1yg697cl2io @q1,4 -dfy1fx \
@2p,1 gqfnh @2j,1 3vt6y1 @4,2 @1dz,5 -98502r @8,1 19ca5z @c,1 281ovn 0 3pj0b 5yc1s @q1,a 7se26j @i,1 -a5dn1r @q,1 -2d6yyh @3j,1 -17ap3qskljt 2kj1s18ebkp \
29rv7lre0w0 0 gzv3mlqfxyarf5uf l94qemv2okm8hji8 1ezlavt7btuwa9hj9 2y9no16bdev36fpj4 1p8myzv3v7fqqt3un 16i9gt9q5d58gz30g 494szcu1gd207yxy 5nyd7j8tbbfl51y5 \
2se8ev @3v,1 @12l,8 1h @1dz,5 e p 2h 1 1 @at,2 g50vqv @dh,4 @ae,3 3 1fejhz 0 2 9yztph 0 @c,3 @dt,4 1p280d @ab,2 3cmat @r,2 1eu17 0 1 1db89r @9,2 28b1fb 0 \
1 a1dgj @1mg,2 1f0lxx @q7,2 lcwfn @bk,2 1c017 7fx28 @1mg,e @p7,b @cb,3 7 @f,2 j 0 1 j @13,2 gjdgfj @9,2 r @de,2 7 @9,2 @25b,4 @cw,3 @u,5 @d5,g @pa,s @3,c \
a @pm,6 4 0 1 g 0 1 cbhja8 0 1 47vxl2 0 1 r 0 @dk,4 6 @l,5 @p7,12 @3,3 l 1bomeh gjdgxn 1 31jdaz 3b2ozj 1 3 @6,2 @19,k 1o41rhn @3z,1 -12n995 @4a,1 10jfv \
tro8w 1sncev @6,1 3ssl1r 0 177uq5 @8,1 -2yxkz @6n,1 o 9 52p7b vjf4tx i -dwrwd1ob jgvkbctc r 4pjjs4hn59d 17gtbyls18jk 19 h4hokk76lgylnr1d7e9rqvvxhnt3dhl \
z04ec7erlmh77y2uggesh2er5kwquw3k j 251tf806gf5b5 1l3rfh1njcs3k s b9b7w0if3go7puw9 3bixv5watj6l4s28 1a -6ff38y8j60khpm1gzmi66op3u12bksjf3941pr9 \
5w8bhvdm2dra15vd1ghu7i22pfiscnslyqanim8 t 9gynho4qcq6y9wmpygt7ild pq3gy6o14vzzpf19tji6giy 12 -9auv7nk8mnup3tqf30g0 7oj41zj4e52rtr8d2zgp 1b \
gh7g6mm0cbm5t2tstw1okqh3buwk9lcr6otz4xepmou2df sjqkaythx8qorcxds2qrwv4jt929v0art3dctpiv7uphds 1k -1tm3yppp6qbesi827w1s @6,1 13 \
-1tsc6citnlwvsg8rvs4255ohscqgmqrz0vsw 8mi1emg2fa0y9xf5hxrsgxnt63s8f7hj8z49 1c omeczhqn3gq1dgco2dmzx5jlutzz7ctlwyzpii0f991dat1euaupodwsd \
1foq8cn8jo07u3qnhhr2l0jslv8sved4r87rtbjpxrhblng0y1owxw6bmu 1l hzx4kx5if1p6f2sd70m2pj0ul1afrd7mxvk @6,1 23 -l36a0holwipgpw836bpef6ank2zbdvi4kqo \
yi05mhs9p43t3polzr35vqn8of4xoty4zwh 1d v8h50l7bqh7b606s41crx5ckwa9qko84rsouqfdcpysupof4w1fp1y39f89w8wauknx \
2qu7j5hzef5nzrcaf5e6mc3taee216zzh6etpeahpkg06ohyzft6dkp9u0gxtb0764cg 1m -bwl9wb60bpv3f9zk9f3flddl3za3qqkeitm5gp34 \
17inhc2f7850m80nqy0kjqfj1zvho5xr6e7pjx37j 24 -2n36aroz771amxsqvc5cr3i1hu7ubbez3xen8lxc0 dap6aoqn7hj6sg798e6a12qtlymedtbaycct33zat 1n \
80n2yhyj0sok1revfi33adbfkekv3r3tfuwmvupax5kn65juhcjuxwuqmh9xgjfai5j5xqzkux8asdx1ihs8ibt472gstmiwgxz4 \
z00lwkrdvgoxxhwrpmdbs19tmdp58znwsto4gyybqau1i0omfp1b6fwk8ljy35bvffk0hrhuc9q1pwbnq5kbhzbbu7o031bam8l3 1w \
-7rss8ofo2o1fsu4yvas3952p12f2snhcn9c98v5h73runl0s6te0wklov9ervbrwfhf3odrnj7t9pjqr55crymxeiurojlo1s0 \
e0h24p9e9glbvsmgmswp01pl3nln7yxj1d434hqbki7tnso06a82c964p727pikyvc2eoe7lzn2sdpdwr5j41brq25jdvodqaz 25 \
-a06mrlxnnpy8o4v2junqsy4i2cr86li17q8qgey05p1ujwwahseypyi9es7yefkl5un1ilsb3gnti0g3vrunphm9x2vyxvzsw @6,1 1x \
-2pbut51gli56sb5jcgafyfcb3vxbkwd58jtzxhw5mn5wu61clfnor4b6tlf0hrlafp9wi7ikushjlqwk4zba601ob9qh053yiwg75zpivytc \
2zitwd0g36oomzq2rty40k3olqr42t6znd5k5dpwbc5kyio4ef81egjirek1h7ifdn01vbeu6vy19b0764k62qh8f17w4zyitcbu19e31b0t 26 \
2daw84d8h0ow4m1ckocclztpqkk3d79a7xr3395vz9x0istg9t1h6mpn0dy573l3d6ve435xuuhe108m8be0jmfzphuab7036wxbnnmlq03k 0 27 \
-3gss3w8mqatyfzs0aipcs1zoxi9c3xxw42bunl2b04hm484dpiluert3rqsiggyzrlnzynt1p4ej9vztvlrillk999n5brdj93sm2gmuyt3oaed728 \
5hcz53qu4mll8nd54f6o58pubbcnwhq7yag6bnrku1b5h765rkrfi6x4tj5j5mycmx4n0tuqn7f6hak8idgduyf3x57bb1ybsbi47c68d0ntggoncv @1y,1 @25,1 6f9u39mwbsd 3mefzvtc3pmo \
@18,1 14hevzt2ih4t0436g5hj4 @11,1 u5t59vh14snse0lq4h5kslrr0dmu1k6n1o8w @r,1 1zbk5x9yqo8qxlhfjh9znnpxgo0uzokwh5e23jnls0 @k,1 \
6ido7p35dfh95mzi2x5dk9rh90d1oy5pndzuaypdykzhzdm4vy7tj2c4zqgsq5i5vvq6mo1x94ngmfk9iubvqsfex30ibxfrmou0w @j,1 \
3oyibh57ie6154a9vbdv9vgywpesfa1y5enc1o7dk2mh9s7zq5xk53n4qm6mssjd46w9ioqk3hnhvu3q3l3a4ccvyqppph47bjiem9u7mfj93u2o @f,1 \
crifastigq5fzv6rt9o401yju0a6yl7kv4x1tpn1do1sxgnkxz5enjak14iuzsbgdf3oje7ahty87jmb511xe4dorsxh314u7u0je2l6o644jtcf4dlwiw \
g8h9to63kmp2ro6th1wgx6ytnapr6lsr50lbaqfwucmiqmzj0bcd68on8tf6fh7bmkzv68hxo5o5qjtwkaq1umj3k68yh2u4teyg74yllx6lkdey7tpeuvryj \
15ng9zwgivbvs9og5bijlkaa3yro71vauwjyss1cghhstvsgaffhb3beotjjd7o7ioodvgssbcbg4ddk8cl8b4xi3dtdp93kroq16dfdjxmkiv7kopnyfjdj1lpibk @cb,6 -19ca5z @7k,1 2v274d \
@4,2 @cb,7 -gqfnh @c,1 1kor4z @8a,1 1pouax @4,1 @cb,a xvq13 @e,1 @cb,4 -ciobqmjqb9l hzlqfsb17d5 cx27eow75z4 0 1xkoza3ydt1ol7ddv 22djmvoq6mkmc2zy8 \
5sq2xubv5f51rm45l abvq6efmx4v3oezr4 9q7q1edgog3u6616z 89i6jiqwqiahcbzsw 2x5s2ol63y4gm2efr 7qarx4ftj86qcthjg pcyiil @10,1 @12c,8 1h @8,3 @c,2 e p 18 2 \
at0mev @12c,5 3fwt73 @6,4 1 peyir @1yl,5 741ol @9n,2 11zsf3 0 1 2mcy1 @a2,2 6hobb 0 1 ibvsx @o,2 ibvsz 0 7 hrhkl 0 4 2bn5dt 0 1 agdrx @1eq,d 4 2ijcmw \
@2g7,2 biarnv @2fy,3 @6,2 @2g4,2 1c @jg,4 @jp,2 2 @jy,2 gjdguh @9,2 v @k1,3 @12r,3 @12o,a 11 @1f,7 @u,2 @1az,3 @l7,1 0 1 5 @1oj,6 @13,3 @x,7 98sdd7 @2t,1 \
-1isxd evu4g 85ac7 @2l,1 qeen9 @3b,1 1ko74n @8,1 1fpjbd 0 nw5l 0 o 9 15wc1 evet9 i -4re8vhpp 7520wo00 r 48b7les32e1 amm0ovaeio0 19 \
99z5bk7xi3dys9f44rn9wq1zkpuwev 7wi0lqvzi87ilc3950tutsjewy9dmu0 j c9ugcigc7s1p 55fcpt0w7tds s 2rcvq3t21fagvgi9 1j75zris31fy5a0w 1a \
-i2zuwo9kc64jz210wo3cq8y0d3apky0qgo5r o875nee8ta80rkb4zireq9ij8r47nrbeynig t 7bxjdsvhc16336yjkgn37ob 1w1uu3j9cho0t4iw80p8eww0 12 -26ty65mztnr0o4zfnr4 \
8km0c3eulp4oiffdtcr 1b 17lhp7om7s6brj3q992lgk2nj8xgbzdjlpbb624986i8 5z20s5t360xg6sodawo6cl97gov89m0q2ni0hlaod7g9 1k -z8etoya6jicdr3kbgg \
2uvc414y78dk6554ls9 13 -5fkfs66xdsfitmqg6nnr2whxut3yyfueusum8 4184o6cwiif3smlvl1j5el07zqaxzi27uenq3 1c \
60ybcmrra85isnv85lcsuuho8vr7m9kgov20mx6gzxzxmkictdo213cs1s c357nc0qqy6o5b7vd6e0gp6g9ubvjnj94a9skfq7pizm9ykhkvhptp06zd 1l \
bpa7bkbhskll6p1kz4aeos8fn5t18reopmv4 1cepk24au6519jjaj0idsv02nwrnbu0qm4vwp 23 -p94lcybhshdpybctt3gdnr67j4rjw41u1qtc 0 1d \
710j2uqnvrw80umsucwkukba7rhutyue4dg2pdo44fr5iqhedcost6nwciairlq0d5f gezfq678ufjsez9vxwqq9ubigtp7tzj2e4syfp9gk7t9qots4wcnrmaoo8j5aur34nb 1m \
-1equbgvl5m5xc9mfb90xfts0xsy4dj5b0vvrn8dhxc 7uoxvxcn385nb9st8b6rr5dnjq5bhhyo4c0dep92wn 24 -3zygrh2h0qaduyetudcn9pcw59o1sjzro6i8c88tmo 0 1n \
dv93z3jxqa7y243frjqm8s4ecqcanak8aqp3nq7ibhhngglr34rjw4i96ledt0orpzievsvfq8r82e8vvoatqrzf9mzun57x3shs \
yceo261xc8x2phgnhem6naeng4plan2lrdcjtit6ew05j7yruw2zljkfdak0cnsnrlwz9pxjab7ap049zufkzwl9t873zgis8q6r 1w \
-61apt4bzk45gn8wtjeslbg9hwah63qeeco8azexbi2c6jlzmtkpfm651esebako9t1qbfvepltt68s4bwr3icfo2pn1q01cn788hs \
8l3o0jihc289odd5vcnjntlnv16ebnrnfuc4ydpalq01dszoyq0qwdw3ubn035y5xwh8tfhdtksto912hylw8z5bgb1rzv4p26jor 25 \
-1sx4y9bctz02m7adpyxbn27qjc7erjvid7v6x5y0d7e7vems4n27dqlmwn88ter6ceno9676c7wxr7dqlxavh4xab7whwwnm68 \
2v1806i5s0qr84gdyg7ujxv7yce4rvx7ta41ngkfj8o0glnwbko8ysmpa3vo11zdzatqxt5sluxlw30ctzjaqzprtfolbydkcq6k9 1x \
-6vp93cqxx602ompqhtzasty3lka4cuwqhwll6d7vgt1f55jefdllc3b5z626ah6kagntjepyb6ug9myc49pontjzcnhsyj6m0ucnwi33vqg8 \
82qkt1il3n7i0evj9u3xeipae9m442zk1hcnpjtea8zl8m8h8u12pp4pfpe2njhu4yldpuchr5x1ju8ubizd0w0ify6anvs8i553lto9uzzr 26 \
26rrawh480v2hnlxz8p99zolsuk6in5i1swo22tp1g5wvetih4tb6lrne8h7yedm5w4zcxr1eqjamcs6zzxv4rbeji6n5e1bv2q1jwtf1qm8 \
2owuxoi717qi04yifa1b4u8fgr7ddczuohs7wilsrezv2vetqy0cwkdkh8govuhy1nj4km45x1z0im2y3ubscao65be3jyleu1pp79w3abzx 27 \
-1422x47hr9osmcy3c0s0s9cx8fzyvzea4fazrartyixq7ef0rbu9ok04xs0d8mhp1dkt68hs5sdjt1c39c4uu4w6mc14lj9dzwc90ri5yr1ursw2xclc \
1y3rz8n1dbi9tr6g08rl8kzt4zufotr4n6fs8zn1ulrkmnp4e9lowoe23z23k7pm41hdca4htpn6689i6osbabk0qt80quwfrwgv891o0onky5e60j7d 2w3vor @5e,1 233inetcbt 1phojfbbc00 \
@1e,1 n06b8bgnl2gqm24sjy8 @11,1 nn2ge2xa5tad4j5mh9l5halh1yqgh0a7q4yyo @u,1 2s2nk7pyd03ikfsa1quw2oeedmp44zpefotqr8g8jk0 @n,1 \
3uetago7aui068ef290vv0z9wgql3jzn1gfrnv92ts0tbuecv11a6qgcisacjw7b7qo6lvue138czonpixcaqr3cdkhcg8lnmpaj28 \
wayb862ceku01ni53cfpm2t5l2gggby85xemu79l4zycygxwzc4ausitqtkam5zcjudivddz0no67czda3xg3k21rsp6nj4y0kkefap3fzz \
szqkre8jsuq56z70c5m8ytvlfdm1y1fxsx0xilbkc9z7drlcsz3caklsnrfld6fn4alaipf91e8bk1xh3p59o7jpyzu2ioz97md53vtdnflpts0 @f,1 \
542ogfrivkwmw4f2cy6i8vhlqdd8ccg26789bof8rrjue82u8mcsa2bwt4dn04s3g2km7gzmqbu9146qmfj8ki2zv4hcfcp3xnycrb9n1t3n9kgqpqqhz400 \
dj5ic9ynwfciusok5hf4sbazgr579f5f9uvcupxjwekra9szmnwu3ba0c7zad7zav3rvjv7bfhedo6npyv6bnz9ehev3k6fc5navcnt25j4i45lo493u6oe41v \
xaekjkig52znplnirpe1bq770ot4t5i2ymwxhp3m12s77huxrnfnjcjl0e3loz8wum67zfxf768jfy7kuzdhdj47y00zwk3omm4vx2tmvvcdmqkxgcq96q6ehqadmo @yo,4 -pfl7 h5a8 -2aqjmz \
@o,1 -ghzkn tro8w @4,1 @31,1 @yo,4 -9uz1nn @6,1 -sm5vv @80,1 -30my43 @39,1 5r8bp3 0 @yo,a @8k,e obx382wbua70mzrj evibrxqu4iiv7ssg @8k,4 @8a,4 57 4g @yi,4 \
e9 b4 5v 5k 1 2 4e 1 1wxr7t @7q,2 7u2k4z 0 @8h,4 m0e39 @9,2 d9dr5 0 2 7mh0f 0 2 12kyd9 @1b8,5 @id,4 @1zc,2 1 0 2 3 0 1 l @w6,3 @u,2 hs7b1 @1oa,2 na8nd \
@6,2 9d4kl @o,2 2oeab 0 1 lll2x @9,2 3a8w1 @198,2 6khax @1zi,2 2a4fyr @9,2 2a7m65 0 3 @x3,4 @zc,b 2 gjdgxx 3 @c,a @i1,6 5ighnb 1 1 3b2ozl 1 7 @o,1 1 3 \
@9,2 e @6,2 8 @6,2 1a @6,2 35 0 1 a7 0 1 1403m8 @o,2 qcv21 13owbv 1 2q @i,2 1c 0 1 22 @l,2 e @9,2 s @6,2 4 @l,2 1 @l,2 4 @c,2 2 @9,2 @1f,3 8 @i,2 7 0 1 2 \
@1x,5 @l4,4 @x,3 @6,3 @2f,6 @ja,e @3f,2 @33,5 89oqgz 3 1 gjdgxy @i,5 @9,1 @6,4 3 @c,2 5 0 @1u,4 b 0 1 9 @i,2 x @f,2 23 0 1 3c @9,2 usrxy 0 1 7evy5w 0 1 \
25 0 1 3t @i,2 1x 0 1 j @i,2 p @9,2 @x,3 @16,4 @9,3 0 1 4 @c,3 @9,2 3 @6,2 5 @1u,5 2 @9,2 @5r,6 @29,3 @10u,6 @3,9 @2x,6 @3,a @3r,1 2 @16,4 @4f,2 6 0 1 2j \
@43,2 gjdgd5 0 1 3y @c,2 n 0 1 t @c,2 h 0 @60,4 3 0 @7i,4 @5u,6 @5r,6 @5o,9 @5f,6 @3,l @r4,w @3,c 8cygrz @bt,1 -fdx99 @ba,1 -38lehj @bi,1 1qmja9 0 cz2tn \
@cv,1 2gq3a7 @6,1 -1wdfd @a,1 m 9 -35fyj 10z3ne i -d1czjsaz nghp4uv4 r 32u8pyo2u0b 753vnjvagzk 10 1in7dj hghhdkkhliww j -1do3f4uxjayh e4a2a9x7www s \
-1bu0erx5e30u3vp 9gfyvnvtio0tds 11 5fkm7va5dir ai9qr6jcsqownb4 t 42t14k1stsd652cy0hha735 3vjdd799t5h0oofsgmwe9s8 12 -12fuwem2kpt6m7zxq970t1il \
1q0lxv84cyfkayv0ne6eccjk 1k -15xwcz3rczl9zs7fvuo aezqhga2g9gmaj65tmt 13 190jbhs7u6ujzmhdnuv78auucjn92hc3j7lr 7abdaiw0webu8yxpkllmo38rubrtkz6mqavk 1l \
2pgpvq55qwne720ut96agrwzkocfhk03f9c ge7kwoi20w8n26lujclo07aqn8hlk75x56h 23 -5tfcqeicugabi60v3y724gk1vtnpmgtn0n4 0 1d \
-5vfjqsxayrzo3bhh11g2l7ry3t2flk76mifhi35brcg4igow 11bhcg8a48le6583memnrxb9rzfgvdnde8hiitrgjpvkxs2e9 1m -f4hcsvflzxcv0nohlw6fmso8v21o1mb29zr8ndrzxrqajm8 \
459xdsx4gydkokwehmin3p933xpvhilhkxy23b1u6vibr49l 24 2fywyhg9x3csoc1zicsfprjmjd0grcskokrj71645zuugps 1drb4ln1hngiw6ystvi7p8f11b8mhu75uzbcp3om2ai3x1f7 1n \
-hlwc9bz802phgiuaomy7oucarfqwzaj25yneubrhr1pc5sfz3pg0 ddxocai99qvhsoc2ib9v18njn2930hvjbouwrpoduqbjwspitgs0n 1w \
-me2o3p1siq49oyr7tyg6q9e21uw1sg0m9vn1iwg2323zurl5hf8k9 1uxodpgjacqdgzdocjkdb679q7b9f2hdomgajukdx9nlrjzjm3bw37 25 \
-4lquedb5ox2bv30h6v6bt2x4yl3u3zmhx5w9sonw28ifu92702a89 @6,1 1x -iw72nxamonk9hf777b3l53j41qejl691bd3r2n1ufohsvt5niiewg4bum7m6rox \
hlco7bg6whlxkaiixsecrevw7w0zma517h6m07h6lnbzwreyoj7xq7zdetka0uz 26 l9oghco6981c5495sdd0lvkah2m38colmjrekbpzgdh57cx3wag7kpciyocakp9 0 27 \
-60pqgdss7iewmrq3o482676jonejeerm9tikr8w46h77lf5caq95fmoer6pfccefwt05zoi 97rdqnu7pqgcwfl4k0lxkir2cafhz8963duk2fl7i7x5tybz0293fud6lkwsq4ztwvf5dv5 j01dip \
@1z,1 mvev28vhv xyzyscs701s @15,1 1119axyefcq5e7p1sohs @11,1 29sui0demb9ixt9q7hx19yk87hekhh6foge8 @x,1 46689uqjl5okxgaxvs57606t7hox7lps4ec4ba8fiwh6wmfi8 \
@k,1 3ffqvmstgsggi2mtr5soeeofignivytxk32v53ipnswbkzowf6x6o0 @j,1 1eurcpp4u8qpzrx2w0l733i7at35au0g7g3huhpjfki3hi3nl890e4aikw6gt4kqo @f,1 \
ikbk3ly8et6nxz2lq3nib3pdxnaxtz1hs18xx8cbrbjc7ec1ifwcli3k7fwfy0abnxb6btt301s \
5i1gqkzyqvasyy4yreh7erzdopu6wmi9bxc586thlzu7l3cdgnditu5ouji8mt00s0w9sdedpbxp8h \
bo3dai3hjxu64gxhcogkieoq93t6vit6v9t9mmwrowt3usfsi66gnfce7fook4pk7dtltjlkl6ltv1qt4w 57 4g 0 1 -8q25lt @2v,1 -1 0 xv113 @25g,3 @qs,4 -dfy1fv @8,1 epn27 \
@31,1 10lfjf @ia,1 y4uih 0 qzd jr4 @hs,2 0 1 @i0,2 @2gy,2 1am64b @i,1 -b6s57j @w,1 -zcmir @zb,1 @25c,8 6gsgefdelnkgnrns1 @25c,3 akzfyx @g,1 @hm,4 @hw,4 1 \
2 @a,4 1h 2s 3v 1 @1dh,3 bt1375 @hh,6 tro8w 1 @hh,6 6gag2d @136,5 36abnz @c,1 5 1 0 1 1f @hk,2 @l,3 1193jz 0 1 o0w67 0 1 42h6n @o,2 xo8wh @he,2 48gb7 \
@hn,2 5akd1 @133,2 axnwf @133,2 48prup 0 1 325nb bwo3k 3 @iz,4 @1h2,c gjdgxu 4 @9,7 89oqgx 1 1 5ighna 1 2 @6,2 7 @i,1 1 2 2r88tn 1 9 @c,2 1 6x85f 1 \
4z4ze1 @c,2 1xdevj @c,2 i 0 1 d @f,2 a @r,2 d @f,2 3 @9,2 @x,3 @db,4 @f,2 @9w,4 @13,3 @1o,6 @9b,c @x,2 @ah,14 @ez,1 @l8,7 @296,6 5 @ew,2 c 0 @2tg,4 \
gjdgld @fn,2 2g @c,2 17 @6,2 a @6,2 @146,9 @gn,3 @gk,3 @ge,6 @g2,d @jh,6 @3,1g 3 @xy,3 6 0 1 6a4xds 0 1 1zjt1v 0 1 r @yd,2 b 0 1 3 @i,2 @j8,4 @yp,6 @16,9 \
@3f2,d @3,u 3x4oscp @a2,1 -43sjg7 0 2v4b evu4g 71c9f @ab,1 2tpgo5 @a1,1 4yeeo7 @a,1 -3ts5v @4,1 q 9 sn72 20opa3p i -hv4cbayh mfmgw91s r 5jblugzoe5w1 \
1us6xwk8t6pkw 10 -4n3orl 3pkdvt4hmdf5s 19 9pisll7sy8ugx7vol6kva66h32tckl 744fphlvzaqwf89b19b2dr0g4mt7xukg j wzuz1b0w44kj 5u2tvw3qhx98 s 5b4bxc5j6p4eb0em3 \
lppylvt9ws6vt48w 11 -1impbbsi157 dwauselm6kx7ebcw 1a -2g3vy74juyciww7mirvfgy9qlklo4jep7r6f 1umevn2wbewarttnugnyrx6dzjqf5jx75ibk t \
3kz1hzadt0vm0qnknu1r9r07 5wnk3ee14i5hk94guehxwvnk 12 -gtwjvsv6b1pxqi8oadcic0df btb46ss290az4i8xoszvtrb4 1b 6v9pimqu8mhbdltcihb4x0e94hhd41zvc52ty1pzqsr \
mnk79n78f5r4aqbtjh623h5ct56d5q322bagehm1kxs 1k -c0ph36ao8xjq4o5mi68 1zfogrh25agrlzii8ofd 13 -n1n0j26tu1xvvqbow2v7j33y2jrtkd6j8zt7 \
10ii4zatwhmi37sznhon7epw2v7ah46wvsekk 1c 2pu5hbz1wq7aad4br7cauon0ifok4vw1i1zxnvv72z21yy3a3wzo82o 702dd3gl3ln47aexyfwjpffqwfm3zo65lqlxjj3f6h5yd6q04eiiuz5 \
1l 1ix1050hktvwfv0s5mee7hd2lqhbx4r6483k 94mj8tph4emisy8wvf5suoh0pstma1q7y3n5 23 -58gic6k6xtrhcsqvu66rlj74c9eih1voowsg 0 1d \
4vcfoz7nq1ugmuk9numinjf0s82z2m5kp4i0pd0vffajfs295ilq5hpp9iot6opnk2khdg a24lqkzxz896g9cwk9p40pwfc2khn6ridsfuq80w6nbdy4ma36x3g3qzykjz3hl7t3yz2d 1m \
-ozwn0mjywfce4m9dorrivtisczbybczyl0x49k6domgsene8sg 2mf8rqq63q69faqkufxa92yebnr6i8l9qy7jqivzzgmvigqwjoh 24 \
-vimu0gvsqrmbwiwtv8eqsipqmylo0gko98pgjr24sbo6vzsg74 0 1n \
a2nvdbkd4249jc5ynztyr1wxn2yv4qvk94pvksg273qlmrleougyltfg1ekr697yrz8p1lmb6si431xgtcmtf9hophz1sx53alvo6h34 \
15p3ko4d9qi498enc8861gs04vjw5loarmngm3flwpejiw917a4y9rlbzt177de0um3pson6tor8et746za4h3a9fia6sqps3hcofhw6f 1w \
-oo9qw2mxvo54v80tjd8f24n9bl5kkmgmwrq1tq10c0zo1cdffhlg8gbyqr6eukbx3yssupwzf12x28nkfymfzec4u0x84b2m32uj7bb4 0 25 \
-161lnopsfpjik3ypx7rj4rosg3qql72y88jhtb2nih1kjrwffh580wxf9rnnx0qf04sc3yfz60w800zt01dp9la9qhtbx03uhpukg \
bmwt7kh3jycwpsd7ljuzkl7km784wu810gldp8jic423lk3omx71vz97hb7vcy1wtlytrt2qpbsatwynpr3rdh3gvw58uwb6tyije7b 1x \
-eyq30nusurt9k8y5coq6viocj2ycmlh61bo5nihw3khtdfi41ukgy0kgj8a471cgd9nih4zhdmdw2nhncsar1hamrgzjw258q7yqc1aagdz6e04 \
dzlncn7mx7zmynqofn1mie9a3q6p38cpqp6r8ztb6cbu4c5pciv5epf4yy1hwqfwn7d7p62yxwmbj66sydpi4hthgik0ke05rkzchzjati9g7ix 26 \
5drgydyffpusg808m0g1gu95vu0q4zb6j8si6kgkn0badw2gbuy84afl9cp2z2ow4jkkvmjr4ooft0f9desfxws5y0isnnc1pupdjqbkaa5coow \
4nv7s7qjn2nvnjww57oji4r3d8q8d2s8kwe92zxrq43y1g1wg6adswh1nnchywtavqgeke0znavfue29ngki1hxtti6o6so1x6zs5zuflu35eib 27 \
-om7gba3y69brmfnnxy4rl6731wpeclfqkzr777i2kau4h7o9k3zrvvp9shiru33zb7ow1mu7wylo7rol27c1h3vljuy19dzcvsc0p0ule5j2bpr1pdzuj9c \
xz9k9kry7z8788nh2rwa93lmqwvzoxemjqldhdrpup648kckmpni6tobplx8p9l71u6er0g6wi96wwt9ykq546gpyrxv1n0oa3pgjl4rekk6kys7vz6iimn @24,1 @29,1 ai53e7dxanv \
xe3gya4elcsg @18,1 89v74ur7k1p6h2qcsoow @11,1 1qbyf3nd9nq6ywrxjmhudxo2joi9bvf4mw6ps @u,1 gilkm2gpy34ieqnykht8x2hfa4d1j3vpnmm2hsuydvx8vntperk @q,1 \
c49bbr7bv1omg5w3eeatxglutpbo5jegj1o36ca884krmujz96b4381qftah8rkt0kld186w0q3fw2vx1a9o5ody8zicg1p081705mpkw @g,1 \
tgwb7zhpvielrxqaji6nr7is3hffk7ya8jhmsr2n5kxgb69zqxus1z3i6e1j75e15palbicmqq4ly8noicza25owdylr8ij6k0qr2h932krheyodfk @f,1 \
24622r4nyt1vw32e6hpf2815827rnyocz05wt5t1w80klk0ldxy2whiqmavt1wdtwxs2eqs4nr3cyuy0a9enmelf8s09qt6qpxhq0z5nlp7s3avjdzvyj5cadj40 \
1khumy6b2uj3sgoslo09csn0mjpzita1rlb1np0gb9ngqzfepb61dqbmhuck49a2jx3wh4kfpnjokmh3hmts1q5hy2qk3arbiyzb9sms1utlzhj8shiir2zb793r6bv",
  "3l2wdmph6byxgd6ozkwbgxlpnf1y8egt0kmxi2wxqr1cib8uvox3owesq2b9mi21up2489tyab9kit0vngxut67p0amjyuo64lfuu9yr9ibqlrukobbu7iwom1k9dxuyjnk @gn,6 -epn27 @33,1 \
dn8wr @4,2 @gd,1 @gn,6 @de,2 3vt6y3 @4,1 25ott5 @gn,b 1uysd @gj,1 @gn,4 @1x7,8 1amrcvj8azmn0gph @1x7,3 k8hnyj @w,1 @gd,4 97 b4 57 4g 1 2 @8,2 @179,4 2m 1 \
@ew,3 vitpmt @170,5 @fz,2 5 6fgy2n 0 @9,4 35gll1 @179,2 2t 0 4 js1qj 0 1 15uvt @he,2 1pcwx @xg,2 omy4j @u,2 a4c65 @10,2 k8or3 @6,1 7 14hb 2dqf4 4 2ppkap \
@c,2 2pplqf 0 @cb,5 @17c,b @1gn,3 3 0 @8z,4 2loomc 0 1 dxos9u 0 @qj,4 @2wy,6 @pa,t u @c,9 @2kt,6 9 0 1 u 0 1 lupnz 0 1 fxir5v 0 @2kw,4 e 0 @2kw,1g @c,7 \
@2yv,5 5 @6,2 h 0 1 44ud1w @9,2 5m 0 1 z @r,2 d @46,5 5 @u,3 @1vj,9 @3,3 @1vm,m @3,6 fjw5t3 @6t,1 -2kkqut @6m,1 b3zwz 0 5p5ox @na,1 4gmqb7 @6,1 246785 \
@a,1 66pv 0 o 9 b3zwz 1vmzrtq i -ibcrh6mt kvjhh68w r ac6bhrvg1g7 18qtambc8jcw 19 27vm74d9mo92tq7h9ohdwudkneqxn h5rr6wt1k4of84nwlwuzhxrfwxz8cg j \
3inkdm5vz5zm5 je6yzfmvsl00 s 31wv3nm3lj0uxmzin l63b2nb72afa1s00 1a -580iyyih36jh3esv7dxjl8f945xej2nsq81 4vd3wqy5bq5cuf3ovwv7lw5h70fxq0xtc00 t \
7a3ibgru4atjhchqj1lrq83 ii5w277ko170gnb2p1to70g 12 -17pec98ilcyka7bjc00 1euxbt5c9zl2xj4x7mv 1b 2pgbz9cbvag6286ovnm96flmvmwfekuphbgppmuh1 \
crvc8ctga4w5mhmxxaxvd55bw8fi9apoj4ikncdn4 1k -cnk22ptvwx27xzuo00 @6,1 13 -sl4kb9401y1rqw4p01josjz158kwa8dflr7k is93qflwcvrrrsfsw0an1g7yvc3eummch3jl 1c \
yyy7wz8a7c2u1h1b1ao5vxp9rt9bjwdae24umgkmdrrmyq93t20myo 4swh08xrah6fcfiv60srbtw8d5jfiebf0enu08xmmi13kp8jtc98puj 1l 1yey3emcktiihfyalejrjujzsl7jchrwn75s \
69f18t7asal999h9mo3johenmg14y7jg5p6j 23 -6dpevz0bzgqw8c66k11d3bpaxi9njur1zqww @9,1 1d dumbdc4b1ap1xrr2gj5tlwr9ktnses6dcc8ik56cd7tqz768qeo3drm9qvvscir \
pbvwcrvuqns9bhzu1gi948qsq6o53k26givje9xga6g4tk4iw1ywjtnts1wv97k 1m -ws9u2gt1j1uj7q56w86nfp7bv0zwah93ox6q3uo 4fqu23dbt6zdvnppzr4mbxmibc17qt4g4ksgbhb7 24 \
-29wpo2lj111h64cfr8uz5ezinghbetxk8gcvnsow 0 1n 2a56djvjb8wakrrabbeua7515gm42wlp1epz1yvrri3f61drgh99v9qzgc2ocktj9zalkum9x9vn58xx69eeo145qxa8 \
6lj5ob1zmxtnp9rfvxjcydleuesvuewuac8fav6bhlj669x2xkppa6mhpop1knzqpz3u6eecs9qgzdadx6c993yz9pud 1w \
-4ebvr9aweh1ehv06hluvy0xa9qlnzodn55ghjh3cugfv00lyacq9c1smk391lw7wc5prqor43i3uh5e1onpwdcknk5j4 0 25 \
-ofopjd4xgjzf18676vh43mozfj8hhlo3arbnumwii288kuvrx89v2ujd8mg32q3ti2r4qe2zn5hvn0znh9mntg0lc 0 1x \
-7dw9nhu55raikvdv06c9fdevhpwukmbhvuaed9lu3uk11zw3k9v7rsdhp8sdkb806tz5hdr7we1ipw0tw1dc48qg2jro0b2bk351 \
7tidf3fttste9071i9gzyx2mo1ohtkm1axib7xjraetuuaky32dh1t07l2dpbtc2d9i12r0tpx0v0di860xsweiatj8b9n5nbvgd 26 \
7rc87ps62kjmvg04kwzu6eqweez07k33hlgg0ctggzt5tt8unu3yg90js2wf9v2m4ftke4l68i2sb4senf3tk7sfpd0p0w5pnzeo 0 27 \
-f2w8lokxafp95htgl7ygm2mulix6yfri585k1tcoeor5drd00v6xtp2b5qgb9aht7fz5jl3omph3b07brv0enry3l97xqu4af9tamz8otmo \
nr9p0nirx0v96yiem2kyhepwtbs33trdwrl50stnl055q14s835nntkd2c0zgzfb6befa1u2nrlyzdvdoqjmymca5sl23nhud7ccwfk7cfn xthvwv @27,1 j77me7769xr 1q58oqzqzuvwg @18,1 \
4hzqnz6v7w55bt5hc00 @y,1 5ax8e4kgqkr967xc9egw0oph2s93sxvcsolq8 @u,1 18qhs91ienn8harvik6lvrj4p0alq1t3if7eb3pxc @q,1 \
2ya41wfirtuzpk37bagu0zzvitabgpwj3sirzzy2hvx7vpdzefxexr3m0vchdcvflef9xdr2vluydrxavw7qey7r0hxj4 @j,1 \
1e4nopyvhcwf2k5gff8j5j8zxkbt15z133oido9jgg1ot5ctlc1299x2u6y2sub5wiss8guuw7g26e8pq266njnw82o0g98c4jb190xs @f,1 \
1nes7nw2liyg46s4482ot7j9q14lzcr1mihijvyd96lfm07c8p01ej2yxfnll64gqshfq9wgo0oeq3kkeonp88hp1gxwsskcrr5y986p8z0whyps \
7gwj35h9wa0pzsbpxymw1147jg9aqtyw4zyajj19yq8wbvcsjnvw5c8ac7udf43m0l4iecnop7bsvrp4sena2ttyp97w2szddj12rhuv6wkandba97 \
i1skeemh5g100ka4gvoj8prrnf4e7w6lghi92bks1brda27w0zpyph5bxh932lvueo53vnmrkq663cc73ywghak8uksoc8sl5ich19n2zu5vwyto1badxc @1ax,4 -als7o1 @2r,1 -3z2tfd @o,1 \
-3zfnjx 0 -1zjepp @3h4,3 0 1 -izinof @cq,3 -rp68f @cq,3 @co,2 @cs,2 0 1 @co,2 @cs,2 @cq,e 30ug3gpjl9nzayr1 @2m5,3 @cq,2 @cg,4 @4,2 kx m8 2p @tj,3 @1b9,4 \
51 0 @19c,3 u94dh @1n,2 8infmv @bw,2 1f 0 1 b8u1d @9,2 4t4h 4ng5w 1 @i,3 1ptb @1wj,3 @i,2 1xpr9t @u1,2 2v @i,2 9 ilsnk 1 1 @3j8,3 0 1 15 @2ke,5 4z @6,2 \
gx 0 1 3 @i,2 3rigxz @2jw,5 o7eqb @6,2 pm55t 0 1 6mq9b 0 1 2ex7h @i,2 duewz @f,2 duifv @7b,6 @1v1,5 b @c,6 @l,2 3 @1d0,5 @82,6 2ks5z3 0 1 1t3c7 @2qv,2 \
@2mk,6 e5 0 @2af,5 @30,2 @3wv,3 @6,3 q gjdh0t @bz,4 8 0 @2xj,4 o 0 1 10 0 1 1i 0 @30p,4 3f 0 1 5e 0 1 97 0 1 k1 0 1 2st 0 1 avam3q 0 1 5o2j8t 0 1 3zw 0 1 \
11y 0 1 jv 0 1 ct 0 1 94 0 1 6x 0 1 5h 0 1 4h 0 1 3r 0 1 38 0 1 2s 0 1 2h 0 1 27 0 1 1z 0 1 1s 0 1 1n @23,5 @tm,3 1b 0 1 17 @5l,3 0 1 12 @2o,5 y 0 1 w 0 \
1 v 0 @293,4 s 0 @1yg,4 q 0 1 d 89oqig @4o,4 9 gjdh0w 1 1 117lbb 1 p @6,2 j @f,2 1l @6,2 17 @6,2 1v 0 1 61 @9,2 5b @9,2 b9 0 1 17l 0 1 2u9n @c,2 89n5ph \
@c,2 499 @6,2 45 22f6mm 1 gx @6,2 5l @c,2 43 0 1 6b @9,2 2j @9,2 47 @6,2 3j 0 1 1j @9,2 6 @1u,2 5 z0sj4 1 j 44ud98 1 1 8r74s 1 v @20,5 d @c,2 1d @6,2 19 \
0 1 l @f,2 5 @1l,2 11 @c,2 z 0 1 x 0 1 2 @16,2 f @i,2 t @f,2 7 @x,2 @3l,3 d 0 1 3 3b2p07 1 6 gjdh0z 1 5 @6,2 c 0 1 3q @9,2 98 0 1 yc 0 1 3of8us 0 1 \
cuy409 @2u,3 @l,2 2v @6u,3 @l,2 c vc2sh 1 y @c,2 7 @6,2 30 @c,2 2j 0 1 26 0 1 1w 0 1 c @i,2 1i @f,2 1c 0 @lt,4 @6i,3 2 @u,2 7 @i,2 x @i,2 @6f,6 @6c,6 \
@2f,3 o @i,2 m 0 @3,4 l 0 1 4 @f,2 1 @13,2 i @i,2 i 0 @lb,4 @3,3 g @3,5 @3o,2 g9l0wn @bt,1 -lz1t3 @tk,1 -34055b @bi,1 1p7tqd 0 3yshbt 0 cx89f @dc,1 \
-3suod @8,1 q 9 @c,1 1y7wfkq i -by9te6v9 lo7sd28w r 10i3zmth29 29snniv4rk 10 -1yuw43z 6g9ddwoef4sg 19 fhk6tpo7s1xnvo1u9kpua29oyib722m7xbq86plic8sp \
2xdhd2kd4k3ep76gyasvhy6f2lv0p759s16rd5njq889yy1f28 j -bxg0opygwoh7 1c40x4gchrsg s -g6vhb9del5jvbx 1m06pxnti9co2g 11 1xgq36btuakep eblnqj7qab4lxq8 1a \
-z9f1aufty2bwetobcq6mfs3fsb3inm6lqvnftkfaff0w9b2cft 6hx9j6n61ut8qzwhp5imfg1enbrn6tsztla88bdzgxu8ejlzjrw74 t 5rslarx1l2ovkgnwu5pua7 5vymzhcer8cd63dufbduig \
12 -4vc0ivg9zycotk08q2o4v9t d30z2ujksijh9jirm1arszk 1b -1d1xgq8mxq4pqvyex3iuv2itj2svvpj0gn58ey82tdk7bipwpib76kb3 \
aonti4qjqtr0ursfxnbv64uovt4wrctdm27p1ydu7bnkdfpld32wcnsnxvfw 1k -5a6lrcjt19qll8vv5s 2744c8lp77btcwo65pb 13 hybxz5zrhvjt3zd7z42fe44bc9rn6azm7x \
4ej4dh8ufwxg5hfrg4eg57lloi56dopdu8g 1c -70r82n0rn6a0k6qzbxothnt9bcow1v9c9jrcqarodac2ot72veaicir74nnfpcmb0k8 \
1fs9xbj2jpyuha11k448rzwmi31hs12y6mdp8zhsfo3dn81iyw8qoig1kfmmfg0993bvlxwp 1l iv8005q1wb5lmiv33kvkal2giv5urgagw 1zc7d9k6hym92guhr1zav57x5mkbvcx0tt 23 \
-nnxhxhfuinu87ollndpuscv4oi0zywr9c 0 1d -ffexmur2xo1w796q0xzyvit4j6psyh61kbqynj3xkkvvqnkgicv2k8qf8fu6cbf761j4f4p7ndwxuu3a1dv4 \
4a5k4gjzmrwnwf8113bwu7o16j6atazqgvsnklafbpbosylvyb23b4cd5yw16qcjau5h8z4zfs9w9c72o5vnr 1m -2699ab2eghhdtxfaiwsjs3v4ktd6mucrsgld974a8yphwg \
16h0260agw4f6qcy4fn93z4vuvcwffdc96x3d2cbgb7v3qr 24 2i77t6y97kq246g2gvfneyzxwkusa06j8stx83kr9lfwg 4pw08o15vkhoqxfshql0fwjjfhflpphd0rodg9d9t8vgez 1n \
-164q67dr9r39jmc662lxodxd3t699vtshkgue6ihdrgk1c575m3fnsxkn0gk3fcrimb8cha3gg15j4t7iajel46761wb1wn1gg98w7qat46do7j3ykwmckx8pcjc4y78zynt7wxgxs \
1ty9atjxtc2doflw7v38oeb1779yavfisyvvjs8rkn73ohkmdhknfmqun8gwe3jgmyjy0n6o6u017en54q0m26x2vd052k97u9re8yfcytpnmz95tiefedg35e7xv6ybtuo8ihkr8h5 1w \
-mt3r6qovtwe412ebz30qrgod0j6bo4uy937vseje5wt1ce8sqcva2t5vwfwzrjk4tbf4sx0oa33l7fzqvz4uwirrpxwf92ojbafyhvmpffpnkm2fhdrjpqqewm8d94gs9x81l1yww0 0 25 \
-36bgjmp9siovrx9j50yseuy8zbsduo5e1wrvmuyfh8e1tor4t0tgjn19t37qcr0utxhbvbfk3ea1h4rtbviwti34m7usppzfhyustl28dqsi51rzj98kja4u24u838gty75kj79q80 \
9f6gz2ujmamix34lp0go21kqqr4werxjkeu7yw3xt10ixd8c7niry3u3bhucashszskadlivu00678g5tfikvufu700q2w69gtmlumrkej3dkgqjn77cc7fvmlpeqph49iw2n2yqxb 1x \
-5xwahndld6q2zz3frjyngx6ktwn01bvey29ljtgb3gbaucvoxjrskc9v5bsfci84gmuujya9y57i0fpzdxq7nkz92j446e72xmcq7xxlje7nyl600r60zlvdnfpwc3z12igdx1wzcrze3j8ytbgor \
5wrr4zcdlgaummlb5fk8ewehqmhsy3fz9bu69o5fidbwef9q05zny57mz9icml73dw46wu2mo95j7fiuxyiyfwcd2kbe5vbjz01jwwh0mub2dzj0nxxmw98f2il7nr6s4a7hxv1x3zlsu5fzla46s 26 \
3emoytont398l7aqv6c1niedczdnd82gyogg2y97rizsaykjhb19xglfahwy2gadyz4slfp8artj6qgu1pxkfiwt59qafc2xwj9cnfredeo1weccy3n5vogbpma7wzd7zrkbf2raeqnbssan1hczf \
2ydvkho6sq5fbbankps47g78vb8wh1pzmnx34u2pr6ny77mv02ztz2lthmr6baljoy23gf1bc4krlprfgz9h7y66ja5p2xnrzi0ryg8ibf5j6zribyytg4m7j9altvle253qyxiyjzswf2pzsn23e 27 \
-3u6fu072curq7gjivxrcroar4sq5mopl7boe77aufsa95wzgpwi8guyg6gxkuem0c5w6wp09a0kcjf7uaogwlgzxk4nabek3idy96kqw14lbfbnd2whlcprcaa37wwbq2lhh1o00mx2d7i1yu4ws2drbj\
4c \
658er653bf2d2s1p8a7v5308f3yk7zi7zdlfxaicddz4u1nmx0adej22f2utlxc6ehej8w89c177xjc0v8dx30cyw6ygwmww5fayk936egczskau9c1osquy2xd5cgd8ne05m2myy3hoepgwtxvoul3xly\
j 70sfyh @ew,1 4bvrglmq2v 1silpv2s07bwg @18,1 3esgb7kzcyupov3by0w @11,1 cfbw508jmgkh4zv45o7k7n0pjx7cy5na4g @u,1 \
2wjw3sej879r3dfq8so04r8zi5drjsrnnwhprjwk0c837cw @q,1 \
fmex3w47d2cb83gpvdkbqs1xrfg1hslidbp2t4f2xfsl0mrs4hmkvffvre15c5c95ax54jr4h52f30m79vb50h8izbcm3abxyor9vlmks8u17kgnjusjqml577ngdzgmf9c9rhu4n40 \
1h6xs8u3ed2pnnnbscw23q3mfnmg8iuztbyjkf1cvlbz3ltfi1hwzjawqtdl5naruh11q7ino2adsuvpqhmqlz339n2ujgtvzr0dz8495pkrlhvr5zheq2b3rmnawxsp12jvhgrh9zwg7jczwbj1p \
3h9mj8md95luue7jirj0tq440a1ljdomqsn23mt1u5c5c7xzxb6ulwz4l9xd84nxgyv2ecc8jvscs2qpelmsb7df9mvmf45rnp09thmkg24fcluvo5jf56f0kuci1s9f1kc7qb42m1zrd0v0wa8u4g \
ifp89if9y9738c53ounlf90p9bvonyiny4sbrvj145xei4ywr0v47l6798kgts0j7g7lqoos03lnsm02lp5r912wokvepwqog9wvor9j7d2zdowis052e8ku8s3g1d3py60gu7wwuah184eqhtn2jrbstv\
l \
14evpaq08yxo0l8qwb5yitccu1koxygrcnzt59wm1wk6mq0aj5g6xzyj569i8xyrjuytmqhsb33xpi6os661l38kmdjsj7ivw1js828a651vs22eqxw8isew7so7nsnqjtrgre7i2rgo6cg5vtazfnq7g8\
eoxvy8 \
anbb1f848ntlnljmltbn5v4b3ulrvk2ufe53flsdmaschc55jvr754owflpbrxrhrpclctqrmwqg4kmkm90g7e90eg63v2fc8hiz9ud10klgqz6uw5sftwr65uw4uzn6agybydqzrswbyy45ujin0tufo4\
bkgwcc6h \
ncexgrvmxkqs7ac1fc92ywjcchd4142w8j7o2qbeavc4ee1uvwz4u8mtzilnot4zbuy0uf2vq4daxku9esv2enc7tlkqcmb94buzqk6sh8n28l2nzr9hfuwxxmf3erd59uyq6kxlt17lcxphl7s1r1foyq\
d8cams9t7nr4 @jt,4 @1di,4 -1 @1di,3 @x7,4 -7qycyl @c,1 3p00j @jl,1 zmkkl @4,1 14dvnf 0 @jz,2 c5i9 dpts 0 1 @k9,2 @8,2 c4idl @q,1 -53j191 @41,1 -gcldo1 \
@4,1 -7ssxg5ruzyx d9qc5bj5w2h aqhqwff1n28 0 5cbj2ywv9s1d595ah 63gt229mvqdlf7ri8 g0yl8wqltc43frfvf uhc1abc6envz42tj4 6rjyi9c79kw8xiljt @4,1 \
2xq8qshidcmjnqsxx @7,1 iwc7u7 @e,1 @jv,4 @k5,4 1 2 @a,4 2v 0 2k 1 n @gh,2 1azugsn @1bu,5 @2ec,3 @h8,2 @1d0,4 ktxii5 0 @f,4 1xf0b7 @c,1 @2f9,4 @1di,2 \
@i8,5 @o,2 7dmwz @24d,2 ruqaz @9,2 3xkn7 @f,2 7cat3 @9,2 63jnh @it,2 f8ugz @3j9,2 jik7 @24d,2 46h1ep @i,2 45rtm1 0 @1dl,f 6 @3gi,9 @33g,6 g 0 1 2n 0 1 \
gjdgrr 0 @gh,4 f 0 @tg,7 @vm,z m 1 @2dr,2 @20,9 7 0 @kn,4 94tkhs 0 1 7ejwcu 0 @eb,4 @35d,6 @2g3,12 k @6,3 @4p8,6 2oyo5r 0 1 2rok5b @2g6,2 g @2f,2 6 @1l,v \
1qtypj5 @5t,1 -l8of 2dqf4 pdhn @ck,1 e9wrv @6h,1 iol9 1hl0g 5az5l5 @69,1 -oiop @6,1 q 9 pdhn pyvow7 i -1sidek6c5 285fla15s r 6v2e91yus97 16y4cz4utwcg 10 \
-go4jv ttp10edergn4 19 ykqvm7s2r2zedbkgapx99ej4x63ix 1l6w1sn3tykpb5n8fh7yz3x43l55lu9s j dz535wu28e9wn 109u8v9paxgcg s 2fhd2nqu50i0j5c33 5ed66k3hh3drrnr4 \
11 -fl6ao1p5hhp 1hznptkyuqxtpolj4 1a -v5g6tfbwv4uzwueeogpbueepl07kyxgw1g3 pvrzn8mgje1l3yqejnx7v13naptkh1pli4g t 8kovw02btrcdty6mzszj2g1 \
eev9jjrhw80wkj8d33una8g 12 -qow6y6a9pu70lxkbejzhs8n3 k0nf95g6ur598ipm6bckc7q8 1b 1nl0yc4ou8jlp4kaqhqwzj93ixwb95683t4c5dfdwr \
6inujgv8n7c6qr4ogpnzxka0rn72vqg7m2ytipl404 1k -2emcglo9f6kl0ig8vwu8 dg5zulov2phdijt8qro5 13 -24ltsnctnkoli8wuae1rtmffgx52bov2257vl \
23rd32h0byt67ghjhdji51bvya1c59xzsg6be 1c 1riq37carc86ra6dlsglacccb8o8qa2umlcgd87d1oiez61qyishatc 5t735ecmvsegv1xs2fb2aova06bi5rw28iwlgbhprm3ssaqdoy8cid5 \
1l 1vq8kr5bqqbk6dl199kp2fctfsnj1lxzuy9s 7kqib1p8ea47y1r5c5jtaxl7104tbslkuf15 23 -3rrc1s2i3tsacd4jknbxz9n5megginc0iscg 0 1d \
9rhbfolexpac0uis05ofuduf1wp6cgdy7bkmxnlpqxb871lcc0sw0flyx234haxb14d8 ikb837skx7vy9zqppmrilqdbi2sc5wwd9fnqnv5vxz8d62txazoeuxxwaiba0d2ukz2v 1m \
-16rigxjtscc4xrfdbq0leepx9gu249v55dwwctr63d1hqvx20 4u9ckd1aja850ovaxywv2365mo3py0izi8mhbdwlk2kvwra2z 24 \
-1ygrwilyn5a68wzfk9o6suqy5lnakff97i2zbfz6qrkb5solc 0 1n \
pvucredu976rfnx606ah7j37ajug9l4jp91rkuvub784e3qupsxh2izg90gv6kp2tavqws2beuhzrmz8hfcsykjy3ox19z4h3a3nk \
2orm72d8w3x16awniarlu730rh2lmpmwecgq8jgvyr2tct5v1leja7opbcb2oxshs7sjdjrn4rj58hqylhx7vkshgf7jimecu1jmjr 1w \
-1nkgxrku13xlks8n3cuv3oedywujt8ayyl60c3j5ujd4cv16t5w9g0ckzguatkx0ekcsc5xjlikxjp20jsd117oj5r6kprt2nuchz4 0 25 \
-1cij1s2e6msyizf2a5s97xhhudgo1ukur08r6pbry1yme0nkadeyl3lxxkifazdokdhtoemitxq222ayk57q2uo2rgwxpvtpzj0g 0 1x \
-agncqwmufj1qi0m95govby2ap9jy4ofsk262psom0xz5a8ib1cx5d8w1zti7mdg1viwmvgm9tinrl02yyk1mbz53nkuqhnmgbshe5omy2udeek \
aa49zqcxyn1jve3aix2uc5q7t89or0s55yz5ra9nw0s8dvmyen5llofgak1wvcc6ach2rmdsl5gpiqjzssqp0l3whhgaedyu97q2cc9pqsuqdp 26 \
bsu6jrqydmbamfurgrap14b96dm04rhfrwew3w3ot9wri0wnfxhaqe9d607lqwjunl3dlx47gp4xvu6p5gvkrd1rapkgbgsx2y48r77rkgv8ts 0 27 \
-myuvy74yiiwkpazs6dvopo4hp9yy2biqixtcvdootuoqi1mm8wqg11ni5tdgyw2h1w4asul2qqm0gwhxyv6651dhyoebz3k9ufbhd0zajwrnbt2g4ruw0 \
wntr5uf7kd6diwal6rnhca00fr5rkoj6si8ake2wdf8vhj6rigwpwdwfbfqgjqmcqb77x8pixaeolgq7jfbqm1t65bqe7r9l3hmwdky0d3lj5s5xee785 @24,1 @8t,1 7cfkp1vhs7 1hong7x2jdfk \
@18,1 1ffiys4wnio039wn3zaps @11,1 1vlenj8o8afh3eun0l8ucckpv1neemm0wnvnk @u,1 yp3y0tnsl9u4nmxc1xwb7dy8tti9yt6pcckwso51btnibtb0g \
82aul73qobr3iwpyiwatil92af7sw4wp71e6pmenw98g2fhl4s7lun23y0x82tdhcndm4naxealfph8vshrnmqdgd9mmjv72i4mvn9 \
2sn1n8wf1lfs53xq4y41v81qqf840rtgcdqhrqcbnc5eijhghe9jp5mo4v4ozunoa5dmquyfp94kl1uec4npb8ppn4qomm3ud6xbd34 @j,1 \
dm4l8zp0lu0vygorteh7o7ckiawxw5r1q1t6kr6mydjxojbx2uibulkp39b4an41hz8p9qcfle0i4q4j0n1n1ivcxwwhjspc93sfz83s93i7x0h6o @f,1 \
263zm3m86mhw73e8yz6fd9yz82wan53hdwbte3d1wc2k31776oqjy7xqgdpyvd7al93epedk5swhst4xqhn3uyxxeeoo05lx295jes2akodttytsu06u2bh1q8 \
4cru8itk77qllrwregs1q96anhb7a0ue6hu7dqqc150gjwh2fezyv5knn99i3lf6ixbcx5n8lnt1b0stxi653box2b5x86s9mknmm1pjvklwq5c4hof1tidw1ua1 \
9xc2cf4k8cublhlz7b33dc8t174u8nelrxf8sicha14kr6jab2185vl8apxl1s6vtst94k1amyzic5u35f4dlj5nxdzb38craluo2463e54di052yw4hxinaqn1mm0hs @cq,6 -3p00j @ce,1 -ggoz \
@q,1 @4,1 @9f,1 @cq,6 1 0 1wytob @3d,1 1f7r6n @cq,b f97d @s,1 @cq,4 @wv,8 il84iw1sb0uu49f hdps2b2oikol7nk @wv,2 iawrj1 @cq,5 kx m8 @wp,4 @1qg,4 2v 5k 3r \
1 j @1k,2 14iz7e9 0 @az,4 @33v,3 3 0 @1q8,4 38sjqr @26p,5 50aix ntc74 5 @ua,3 @u7,4 @uj,4 2 oxzyl 0 1 q9hv @uv,2 8e8ft @i,2 reitt 0 1 52kgj @x,2 pcuuh \
@1a0,2 3yck3 0 4 y68lr @d2,2 2q5w3 @1qb,3 @3xb,6 @7b,7 4 1 gjdgxv @9,4 @1mq,6 c 0 1 13 0 1 eyp0lz 0 1 1kog6n 0 @td,4 k 0 @3ii,7 @3g6,f @201,1e @3,3 c \
@1qw,7 @1t5,5 1 @1sn,2 b @f,2 t 0 1 19 @c,2 89oqb4 @i,2 3b @c,2 6 @i,2 h @6,2 @33,9 @1sw,3 @1st,j @1sq,16 @3,7 6 @4ds,7 @4cm,3 0 1 e @c,2 1g 0 1 1sd4q \
1sd4r 1 1h @f,2 z @c,2 5 @6,2 1 1u5hvr 1 2 @6,2 4 @10,3 @c,3 0 1 @4dm,12 @3,i mup9it @9e,1 -3q2fzx @9s,1 85zq9 0 1oa0y3 0 2mk7bp @aj,1 4x1gtj @8,1 -dbr1 \
@1pw,3 85zq9 5af010g i -1dxtvrevh 1mrqob8xs r 1nj41n241kg3 8qwx1pgh3bwg 10 5ql80r 2fh56h2kqxb0g 19 3np4urj6uor1dib2fovzm5g6ch1snx \
4nqptd5qnqphl0ahgr1qi4u68k806o74 j 10kt7d0up0kjgv 2grnqksqx02c0 s f8cq6fhg052pix6pp 13myjxfav24xib400 11 -2q57e9ba7si1 3o4j6ff07j4fp11c0 1a \
-2opb0i0knwvr2xxmfg74a8pdyd04u7h5klzp 2cgc1y92dbikp9cthjyj7aq1esmv4rs69j40 t jebkfp32wvru27k41as6425 12jmjfnkh41cvi01mu0l6fmo 12 \
-3ytk2xgm3sxzjofgh66wutdb 3khf4s6k91gix005g41ylg3k 1b t53p8mep8s1129bogy4erqlr8wg90tlf3mrs5iv80x 3f6sk8svn6b9uj5zhj9cpcizh6e9zyder2kbkutqfsg 1k \
-994r79mfq9ygkdhri80 175sanz4ojk7zf6kh86v 13 -4yyqzw9ellc9qbv4arwfopqyxug557cox0nn 3t4g74csq96d2kax87xvqxrlnpjmcv0qs1fa 1c \
2k08jibfpdfnac1rfbjsj01jd0ed6c12kcq1g16kxui9hv91rro2uo ain1wtsgwxm0etny3fxdqi25frk3or0o7j3ntg3h5qdeqf9ugjc37j 1l sw6ttpv5ylrr2oie0j1ra11297f9dbqygw \
2qq8s60konvxw33jlrbfnpr2mtwuhwexoib 23 -152s3ekt79v8jbflngv3t24l11o609y4phc 0 1d 2obwl45kfx2fjpvb0xvto62tiiopn6gbj3hcre27c3dvn6udtbsy9skrjy1bvltrva6l \
4zpcip0an5fjd98z2ydbjkfserg2z9mq5sk5a2uko533cw7uhck9beqtya4ethyaesdt 1m -s7fwxhe3t2608mxekm0wp5dbjubdujjknfm5rf2duxojcps \
3hvusbdp2hxh28knk5vr90je3ek650wd7t3721jjbn2pb61n 24 -2zs8pjj7zc67ytmendkk7ntq0qb612h3pduxbhcie6cd8a7pc 6iaaap6hnndar5yfuiy3ps038c3jfco8lj4y4svcyny13s91t \
1n lx494x5nslf02y4paurjwibt6pt1ys1k77qa6k9vwfbtq2nvee32io68s98oyccei825poj0q4nss0q3d7u9p5iomaog77372hhc0 \
1zmqduh6szoh0prld3fhw5xax70a9b4bql4h5bvsa3cg0x0hvvvhr91tfb72m5f5ig3exff542sd3sol2uu6xdlk3l8i3gwv2y6d25 1w \
-1dtlv7j4mj0j3j50dy6ppbvay9qtm7p5ereibj4nwcochkmy2tqs5umkmte1ugtdm951r6u4m686jfm08whjl0zenm2f0vcm7ev5ekg \
25lml00mdenifrww56psduf2tylb431opsvukrvfmxmhczrjdjj48isyvl4ntzveyzfp67pejf0q742mu3epi5qcrw07lrblo70w5bf 25 \
-cyki2ddulcfrg830xwrvjlzok800gwv4xwlpummx0x2e1x6m2kelxfp1xwkwphk4gy39ewtyujfjl6ac43wmxav90dfasbrldybk \
pv7j007ggvu59aypq8lgm50xzj3pd0k8lmm6xah7n7hsbx6giideu9nmj1jxzygznt8e2kguh08qdcvm14wi1ws9ao2j93v82caprt 1x \
-bgtlxvojzw4wh4f4rdf3buhwgorsvanggc320x7woen9kjwx0fzvgayd0ysnfg952lzf93x9exmu0nuu026dfzq0393ztqx4s8i3copcgl8q8v",
  "bueyhu4dfclw5d6box778zbdt2rvc59shpx7m9m1iyrntauvpedmg45p74ssfwaazzqn4phhqsio929rcgz6871zufoqafnml3ugsstvfqkk6w 26 \
bk8ns4ccut6xcaky5rluh9c9atbrtda5yy81px4cs6fnjxy96xchr3jyu8pqxsmk4jz1290ezphu7i40d5q981ndu0b9ctuczw8szszho1pju \
anrv1nic30jpc123bmohbol1mkhvsxjm1jqagfumz2hp1666xnqnswjj2tipli99we5z7u4xywv7fcudt82usz5e9e499e39izv0px5aakbaz 27 \
-4di8hhjsf321w7mucs6gk38l3fih73zcj525nla5a6qru8ytabh3oqcgbwijcikb51l5ll5u9p77rzaqexypg53ce9l16lrgdvos8l36mbjbqg5d8yoxio \
6j3flrbb7kkblgqjelwtcnpvmyee32njixatmjbhllmbarc5d2rp4sjvcfu4coznyhy4o382xalnbjgz792mrcp06zrr6ldbnsvg5epwzkvmloizfncy0h 5y7vj5 @ev,1 4skd0z8xw6r \
yzno6ttwdbls @18,1 471a360nqtxc15jpon40 @11,1 q143rb524fe2bfejcl7ii90634a3xqmoutc @r,1 1gc1kuvbwh1q6928qgtlkzzmmnks34ftfcrrh0zkizkhbslgqo @n,1 \
u2gepzl7bimdstmud6u71i2l63ijd2qxs3xpcyq641plfps6brj4w5ajb1b6vwrdnq7su51zl0dfmtyhzjsbp3duzidt7qmo47p6dq8 @g,1 \
dlssx5vqn3qcou2d6v2fi4gcwccy3o87oeocc7kmr79uehayxl2yt9xdmm5gdnuxqjydjrhq3y2h6zk05rrvv91btpbtkrmp5pegw1fohkjs8q0w @f,1 \
g8y2zuoi0ka4kpqfw0125puok5ggpg60pyvdyd1w5fih1zlfisavf1zkc53jj7j4sfqzt88piqasafof79b5ogenwd2ff2gsgk2h94n6eiawgzb223zazmrthc \
ano4e6e09yjg02vy0m6g4dvxtkyh9sw76ryfsa4rfhlj1yewe9x0ws5h39uguv38zcfsjir0qpp6ff7ihmkvk4faa705kx7ouymvio3ko5mbary198crmmql1z8ih \
ot2llbpuc967lnqohuuy7jyxmle0naxdv4qyroibvfla0a1rbuni2bzru0jnhovdsmjaua7m2r4tpwcapk8ydssa7px0bp7tcx4j1jq2ymi0mkwyqkmocpf7ygpjmwg00 kx m8 0 1 -9nx6mx @2v,1 \
-gdd15 @39,1 -z4mix @4,2 @1d6,5 -132zwj @358,2 @a,1 a19x @dg,1 @gb,1 @3f,1 @g9,2 @g5,2 0 @1d6,3 @gd,2 @gb,e 1dkq1ylhtdp9gb3t @1pw,3 @gb,2 @g1,4 @gd,4 1b \
@2ol,3 @8,2 2p 0 4l 0 @s4,3 2l5y5 @fk,2 2gw8d @ek,5 4b40f @fq,2 421s1 0 1 @i,3 n5f6n @5w,5 1up4lb @f8,6 @ge,3 @1bc,5 3 0 2 9 0 1 1l @tj,5 1t11z9 0 2 iw7yn \
0 1 bi3y1 @c,2 2rvq3 0 1 jhdan @f,2 oocnf 0 1 cc6bd @c,1 4 @o,2 7 3z51p @28g,2 27luv7 @3ba,2 7 @274,f 5ighne 2 1 gjdgy6 1 1 89oqh3 @9q,5 0 1 5 @c,2 4 @c,2 \
2 2r88tp @hb,7 1h @f,2 3 f9kqq 1 3t @10,1 1 52u0h 0 1 822gsz @o,2 db @f,2 r @r,2 e @o,5 j @f,2 @9,3 @21d,4 @i,2 5 @x,2 1 19sq86 1 b @l,2 5 @l,2 3 @c,2 \
@1u,3 7 @c,2 @3ox,4 @r,2 1 @2c,5 @264,4 0 1 2 @2i,3 @2u,5 @ch,4 @1f,3 @3o,8 4 gjdgy3 2 @9,6 @o,4 5ighnd @f,3 @2ox,7 a 0 @2r,4 7 @i,2 y @i,2 1n 0 1 3e 0 1 \
a2 0 1 385 0 1 5igg2k @i,2 5z 0 1 5y @l,2 2z 0 1 m @c,2 1a @9,2 y 0 @17o,4 @16,3 @41t,6 d @i,2 b @1r,5 3 @i,2 8 @c,2 7 @26,5 2 @c,2 @69,4 @2l,5 @3,6 \
@2t3,6 @3,6 2 gjdgy9 @2p0,4 @9,3 7 @39,5 t 0 1 1y 0 1 7n 0 1 5igh5z 5ighnf 1 rj @r,1 1 4p 0 1 p @9,2 18 @9,2 a @6,2 m @6,2 h @10,5 4 @c,2 a @c,2 1 1u5hvt \
1 8 @6,2 @2o,4 @f,2 @2o,4 @c,2 @2i,f 1 @o,2 @ib,i @33,2 @q2,d @3,5 2locbb @f6,1 -22cgwz @bj,1 -qfuul @d3,1 1hlrt1 @4,1 82h6x @z8,1 yvj31 @bo,1 -19jm3 \
@z4,3 -hmkke 52mu65 i -1127fh 1z9sgg r fcztv0nw3jz vgnxb77uv9c 10 -3d2hix 2bwfstv8ybcw 19 -27wwcnfv52r 3f2lrbtzf5r63vey2 j -s8bl85u131 6dbksu7zq8 s \
-xap8wh11ta4a5mz 6l19d7tk0zynncw 11 13bmuubv10yx qc51gva83zumlfk 1a o33858pkuzx0kvbd 9np7xz7gmfxw4z4k25kk t 1d6vm3mssjiugiuuueqeh 1jts3n56dp7bhbacrp98g 12 \
-iw16vfomrkh1w6w83f63 18ntoiiji5rgdumom5szk 1b 1pi1z5v2o2grld4ys1ixm 5oq8lueuwkbslfkvy35idfkb57 1k -219w9xox8vx5fa8 gvm9vnh8pykbtcz 13 \
pjyej22vbnweolc13jo3tiko4giatz4x 1839v5gussyeuwolxmha00jyo0yha8vt38 1c 14xy8klriqkwp5lpg9wvhjvncmc1juab1fae4g0 \
3ppakc2f8f5ztpne0fiq2lg29q5zgp2c5rcsai5ingrd 1l 2o9ybexj8a19qhomwyznb86xspxfovxmo b0tgsd7p78lpq65hembi04zo08mbk7y9t 23 -3x8cychonc1jcid5a6qqibh72xmbys0lc \
0 1d -1hzd8nhmyy15m1ppgkyb4zukdvp7897m8g91rcn0axzzcwrfcr82pntm9s aq7zi1l18vbtxwk8wzrr87sudrg85yos6oaag2obu5l2lzwzsjod831w0v 1m \
-2d9vjizhe8gz6xw9e5jed1o4fb84jl7gtqvqitccqrqr82o vu9wown5usitu3c0sf0o6ybz0e3bzfjfmtkrqac9dao283b 24 42513kgbpdjwzau0lbo4an3xmq02uep1f2o84tvot0bqio 0 1n \
-e2jqrrlnxw2qiew5ijfkamfx16pxe4ibah7djagekpjtn2n71bcb5dpnxanxbjz6lfkrcc3k fe35tl2rsey6xvsjy8l8cas79txqfzus0sgjiia0cl0mh6k6u6v7lxx6ylyod1nzuunq9sfr7 1w \
-5f0tpeesubevz93l946jpil6xke44i35bg3zdm0thbngxfkt1dvkq0untfjoajcreuwvtat71 0 25 -5fosdds7ln5wvnxl6voh6xf41p4wxeub5gitu8gee6m3uaruh5vy8dhek7983otw9hgx2c9ml \
0 1x -16qe3ll1xi3diso7nghzmtoz71x8cj4obg0sa16o4lh813xfh89zy84fl9s9we53i1jy816ht2zgzbx9aixo \
15y36gywl7x7aiqc4gxdr700bled86jrpohlef0x84yt7w7yll9izm5o4g26q0599v30rz4kztox996sjnxp 26 \
1br6tc8iiqq9ofbqdgpal14fkzj3d6w3en9oypq3zuyuh9min0frzxi4dd79lnkinv3p4rnf1biai4fmqg80 0 27 \
-2jldmjba6gbdt61xf5jqplf8ylbcbjxndgs42huk4u429aggs80yx8umh0kyta6lpxezpqg8ur9h9pz2rmhyvt9s35r \
45rfdign4i0w9e5cwd7allke90nm194stx0b8tp3j6ytuisit2prs9eoq1fwt1ovqohulhnwasu246t72osxrr3xet4 31kwi3 @2l,1 75ziwfzzp kz3y7gt8ku8 @18,1 1goa2xqkg7zp96v4 \
@11,1 26jnsyvqj6efn8prsm02vvpwown6vuqwao @u,1 3w8bjp4m69tqomzgi05kmli239d1eh4ey2450wwev78pi7ls @q,1 \
4ljsnj93lpuwv7uc1y37jqggr9tavihpprbheag6r1dm7xsbom0ma4h6h8obe3bun1dlmzvj7k @j,1 \
38xp6o9dpi1fb7vvjtcldze7zmvul8c4abcwijewbr4u5cbs03vs3n9vs5tcc8dyz1528xnrb8fuptahnw6io \
ipxf6t2w294169o41netp71s4ky95n3lqmjelpmxwdcqbckcmu7z16c396hlmplyu28bophjclr9iundu3m7yvzocn \
13u48t8mjifoqwbgoiyokgtfp6a8utzj272q0e6d72t2sz7nc3tx92dp18fdofewgtfm1mtg1q97nenfvtli1a8ifs3656o \
efbwlm2scwwd2vbo4g3v090l6apoc0ej7szadbry78dmi9i1wb11grmooy4rlp8n3nj57agajw12af0nk5kc7p22d9p69pmex5 \
vltjawbu2s0qxag9vsbap6vcy2213g96j6ipxnuzml79inpiu4kdchwgkctumnkig1q986761xswiusk1ely31xyyzmke42vvw83k0 @ih,4 -8onz89 @2x,1 1gqkc9 @33,1 1e6dj 0 6lbjj \
@31,1 @z4,4 -7n8gfd @c,1 @2pc,2 27bhb3 @e,1 5bxz7 ntc74 @z4,a u4pn1 @e,1 -42664b @1i,1 -g4quc9 @4,1 @2pc,8 6lvs9xabgdfwy4l3l @2pc,3 946ud 7fx28 @ij,4"
  ]⟩

@[no_expose] def decoded : Array DecodedHalf :=
  GramData.Codec.decodeBlock payload

@[no_expose] def half0003Geometry : SourceModel.GeometryData :=
  (decoded.getD 0 defaultHalf).geometry
@[no_expose] def half0003Rows : Rows :=
  SourceModel.build half0003Geometry HalfCapacityData.lines
def half0003 : Input :=
  mkInput 1 0 .bound
    (18942656663706577096203454749367739152190821103279 / 78124999140625002812499997187500000000000000000000)
    half0003Rows (decoded.getD 0 defaultHalf)

@[no_expose] def half0004Geometry : SourceModel.GeometryData :=
  (decoded.getD 1 defaultHalf).geometry
@[no_expose] def half0004Rows : Rows :=
  SourceModel.build half0004Geometry HalfCapacityData.lines
def half0004 : Input :=
  mkInput 1 1 .bound
    (32330872866990204270232258164968834178846887363317254564824714594089249 / 272187399802262181526496446504278980015436690075000000000000000000000000)
    half0004Rows (decoded.getD 1 defaultHalf)

@[no_expose] def half0005Geometry : SourceModel.GeometryData :=
  (decoded.getD 2 defaultHalf).geometry
@[no_expose] def half0005Rows : Rows :=
  SourceModel.build half0005Geometry HalfCapacityData.lines
def half0005 : Input :=
  mkInput 1 2 .bound
    (32330872866990204270232258164968834178846887363317254564824714594089249 / 272187399802262181526496446504278980015436690075000000000000000000000000)
    half0005Rows (decoded.getD 2 defaultHalf)

@[no_expose] def half0009Geometry : SourceModel.GeometryData :=
  (decoded.getD 3 defaultHalf).geometry
@[no_expose] def half0009Rows : Rows :=
  SourceModel.build half0009Geometry HalfCapacityData.lines
def half0009 : Input :=
  mkInput 3 0 .bound
    (14685081057101366666479312364930293152404473 / 83333332916666667000000000000000000000000000)
    half0009Rows (decoded.getD 3 defaultHalf)

@[no_expose] def half0010Geometry : SourceModel.GeometryData :=
  (decoded.getD 4 defaultHalf).geometry
@[no_expose] def half0010Rows : Rows :=
  SourceModel.build half0010Geometry HalfCapacityData.lines
def half0010 : Input :=
  mkInput 3 1 .bound
    (13387158421207074973177548688456142585768929536195520559055917048400795737993714627 /
      89004036995214988349365841385871428847900212708933673803750000000000000000000000000)
    half0010Rows (decoded.getD 4 defaultHalf)

@[no_expose] def half0011Geometry : SourceModel.GeometryData :=
  (decoded.getD 5 defaultHalf).geometry
@[no_expose] def half0011Rows : Rows :=
  SourceModel.build half0011Geometry HalfCapacityData.lines
def half0011 : Input :=
  mkInput 3 2 .bound
    (1965845933888293537342170856044982682400157856718078657433252521501566341 / 11125504613276368930394361242839567363147959225468750000000000000000000000)
    half0011Rows (decoded.getD 5 defaultHalf)

@[no_expose] def half0012Geometry : SourceModel.GeometryData :=
  (decoded.getD 6 defaultHalf).geometry
@[no_expose] def half0012Rows : Rows :=
  SourceModel.build half0012Geometry HalfCapacityData.lines
def half0012 : Input :=
  mkInput 4 0 .bound
    (332219123064383772067708119217864134494173 / 1666666661666666660000000000000000000000000)
    half0012Rows (decoded.getD 6 defaultHalf)

@[no_expose] def half0013Geometry : SourceModel.GeometryData :=
  (decoded.getD 7 defaultHalf).geometry
@[no_expose] def half0013Rows : Rows :=
  SourceModel.build half0013Geometry HalfCapacityData.lines
def half0013 : Input :=
  mkInput 4 1 .bound
    (550028115480665733674826834108756543929292575893637291357250976910365115623991 /
      4325772724236781942558556647851605405974664787988415000000000000000000000000000)
    half0013Rows (decoded.getD 7 defaultHalf)

@[no_expose] def half0014Geometry : SourceModel.GeometryData :=
  (decoded.getD 8 defaultHalf).geometry
@[no_expose] def half0014Rows : Rows :=
  SourceModel.build half0014Geometry HalfCapacityData.lines
def half0014 : Input :=
  mkInput 4 2 .bound
    (1853826721223604782833884461115576864275247565324751246824353041224981699459 /
      11265033158563352682198112585370342375338668802761687500000000000000000000000)
    half0014Rows (decoded.getD 8 defaultHalf)

@[no_expose] def half0015Geometry : SourceModel.GeometryData :=
  (decoded.getD 9 defaultHalf).geometry
@[no_expose] def half0015Rows : Rows :=
  SourceModel.build half0015Geometry HalfCapacityData.lines
def half0015 : Input :=
  mkInput 5 0 .bound
    (49373038145596004765089593635164001804093 / 260416669531250007812500000000000000000000)
    half0015Rows (decoded.getD 9 defaultHalf)

@[no_expose] def half0016Geometry : SourceModel.GeometryData :=
  (decoded.getD 10 defaultHalf).geometry
@[no_expose] def half0016Rows : Rows :=
  SourceModel.build half0016Geometry HalfCapacityData.lines
def half0016 : Input :=
  mkInput 5 1 .bound
    (14533965862736831090707362789350820970343493225598318808004563623204521284062275263 /
      89004038063263437899200057375944333881010161484007652392500000000000000000000000000)
    half0016Rows (decoded.getD 10 defaultHalf)

@[no_expose] def half0017Geometry : SourceModel.GeometryData :=
  (decoded.getD 11 defaultHalf).geometry
@[no_expose] def half0017Rows : Rows :=
  SourceModel.build half0017Geometry HalfCapacityData.lines
def half0017 : Input :=
  mkInput 5 2 .bound
    (3120778604470966976355257947753110261414949223179326906538043598541205701 / 17800807381242190288630977988543307781036734760750000000000000000000000000)
    half0017Rows (decoded.getD 11 defaultHalf)

@[no_expose] def half0018Geometry : SourceModel.GeometryData :=
  (decoded.getD 12 defaultHalf).geometry
@[no_expose] def half0018Rows : Rows :=
  SourceModel.build half0018Geometry HalfCapacityData.lines
def half0018 : Input :=
  mkInput 6 0 .bound
    (1348508117538868613115177462048159935702808877587148884078210378254846665664888738289 /
      7356362322076950550659670239864043213888366095705866142087250000000000000000000000000)
    half0018Rows (decoded.getD 12 defaultHalf)

@[no_expose] def half0019Geometry : SourceModel.GeometryData :=
  (decoded.getD 13 defaultHalf).geometry
@[no_expose] def half0019Rows : Rows :=
  SourceModel.build half0019Geometry HalfCapacityData.lines
def half0019 : Input :=
  mkInput 6 1 .bound
    (9781047221816797919981752559333105137899821450392506724593453580612567523 / 56962583563012425075793785248418078076296939043000000000000000000000000000)
    half0019Rows (decoded.getD 13 defaultHalf)

@[no_expose] def half0020Geometry : SourceModel.GeometryData :=
  (decoded.getD 14 defaultHalf).geometry
@[no_expose] def half0020Rows : Rows :=
  SourceModel.build half0020Geometry HalfCapacityData.lines
def half0020 : Input :=
  mkInput 6 2 .bound
    (5212955877665171279224935125671484061562281002520114371554029014523661377239652341 /
      29668012628418454428580606821550404168531884223875637699375000000000000000000000000)
    half0020Rows (decoded.getD 14 defaultHalf)

@[no_expose] def half0021Geometry : SourceModel.GeometryData :=
  (decoded.getD 15 defaultHalf).geometry
@[no_expose] def half0021Rows : Rows :=
  SourceModel.build half0021Geometry HalfCapacityData.lines
def half0021 : Input :=
  mkInput 7 0 .bound
    (37134451334112046321457404257938319318332355451739338020829677169147 / 189521981710159285020924741999776555896353000000000000000000000000000)
    half0021Rows (decoded.getD 15 defaultHalf)

def rows : List GramData.Row := [
  ⟨half0003, half0003Geometry⟩,
  ⟨half0004, half0004Geometry⟩,
  ⟨half0005, half0005Geometry⟩,
  ⟨half0009, half0009Geometry⟩,
  ⟨half0010, half0010Geometry⟩,
  ⟨half0011, half0011Geometry⟩,
  ⟨half0012, half0012Geometry⟩,
  ⟨half0013, half0013Geometry⟩,
  ⟨half0014, half0014Geometry⟩,
  ⟨half0015, half0015Geometry⟩,
  ⟨half0016, half0016Geometry⟩,
  ⟨half0017, half0017Geometry⟩,
  ⟨half0018, half0018Geometry⟩,
  ⟨half0019, half0019Geometry⟩,
  ⟨half0020, half0020Geometry⟩,
  ⟨half0021, half0021Geometry⟩]

private theorem rows_checked : rows.all GramData.Row.checkBuilt = true := by
  native_decide

private theorem half0003_accepted : GramData.Row.Accepts ⟨half0003, half0003Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨0, by decide⟩))
theorem half0003_check : half0003.check = true := half0003_accepted.1
theorem half0003_source_check : SourceModel.check half0003Geometry HalfCapacityData.lines half0003Rows = true := half0003_accepted.2.1
theorem half0003_box_check : SourceModel.checkBox half0003Geometry half0003 = true := half0003_accepted.2.2.1
theorem half0003_geometry_check : SourceModel.checkGeometry half0003Geometry = true := half0003_accepted.2.2.2.1
theorem half0003_role_check : RoleBinding.checkInput PartitionData.boxes half0003 = true := half0003_accepted.2.2.2.2
theorem half0003_source_rows : half0003Rows = SourceModel.build half0003Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0003_source_check

private theorem half0004_accepted : GramData.Row.Accepts ⟨half0004, half0004Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨1, by decide⟩))
theorem half0004_check : half0004.check = true := half0004_accepted.1
theorem half0004_source_check : SourceModel.check half0004Geometry HalfCapacityData.lines half0004Rows = true := half0004_accepted.2.1
theorem half0004_box_check : SourceModel.checkBox half0004Geometry half0004 = true := half0004_accepted.2.2.1
theorem half0004_geometry_check : SourceModel.checkGeometry half0004Geometry = true := half0004_accepted.2.2.2.1
theorem half0004_role_check : RoleBinding.checkInput PartitionData.boxes half0004 = true := half0004_accepted.2.2.2.2
theorem half0004_source_rows : half0004Rows = SourceModel.build half0004Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0004_source_check

private theorem half0005_accepted : GramData.Row.Accepts ⟨half0005, half0005Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨2, by decide⟩))
theorem half0005_check : half0005.check = true := half0005_accepted.1
theorem half0005_source_check : SourceModel.check half0005Geometry HalfCapacityData.lines half0005Rows = true := half0005_accepted.2.1
theorem half0005_box_check : SourceModel.checkBox half0005Geometry half0005 = true := half0005_accepted.2.2.1
theorem half0005_geometry_check : SourceModel.checkGeometry half0005Geometry = true := half0005_accepted.2.2.2.1
theorem half0005_role_check : RoleBinding.checkInput PartitionData.boxes half0005 = true := half0005_accepted.2.2.2.2
theorem half0005_source_rows : half0005Rows = SourceModel.build half0005Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0005_source_check

private theorem half0009_accepted : GramData.Row.Accepts ⟨half0009, half0009Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨3, by decide⟩))
theorem half0009_check : half0009.check = true := half0009_accepted.1
theorem half0009_source_check : SourceModel.check half0009Geometry HalfCapacityData.lines half0009Rows = true := half0009_accepted.2.1
theorem half0009_box_check : SourceModel.checkBox half0009Geometry half0009 = true := half0009_accepted.2.2.1
theorem half0009_geometry_check : SourceModel.checkGeometry half0009Geometry = true := half0009_accepted.2.2.2.1
theorem half0009_role_check : RoleBinding.checkInput PartitionData.boxes half0009 = true := half0009_accepted.2.2.2.2
theorem half0009_source_rows : half0009Rows = SourceModel.build half0009Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0009_source_check

private theorem half0010_accepted : GramData.Row.Accepts ⟨half0010, half0010Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨4, by decide⟩))
theorem half0010_check : half0010.check = true := half0010_accepted.1
theorem half0010_source_check : SourceModel.check half0010Geometry HalfCapacityData.lines half0010Rows = true := half0010_accepted.2.1
theorem half0010_box_check : SourceModel.checkBox half0010Geometry half0010 = true := half0010_accepted.2.2.1
theorem half0010_geometry_check : SourceModel.checkGeometry half0010Geometry = true := half0010_accepted.2.2.2.1
theorem half0010_role_check : RoleBinding.checkInput PartitionData.boxes half0010 = true := half0010_accepted.2.2.2.2
theorem half0010_source_rows : half0010Rows = SourceModel.build half0010Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0010_source_check

private theorem half0011_accepted : GramData.Row.Accepts ⟨half0011, half0011Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨5, by decide⟩))
theorem half0011_check : half0011.check = true := half0011_accepted.1
theorem half0011_source_check : SourceModel.check half0011Geometry HalfCapacityData.lines half0011Rows = true := half0011_accepted.2.1
theorem half0011_box_check : SourceModel.checkBox half0011Geometry half0011 = true := half0011_accepted.2.2.1
theorem half0011_geometry_check : SourceModel.checkGeometry half0011Geometry = true := half0011_accepted.2.2.2.1
theorem half0011_role_check : RoleBinding.checkInput PartitionData.boxes half0011 = true := half0011_accepted.2.2.2.2
theorem half0011_source_rows : half0011Rows = SourceModel.build half0011Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0011_source_check

private theorem half0012_accepted : GramData.Row.Accepts ⟨half0012, half0012Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨6, by decide⟩))
theorem half0012_check : half0012.check = true := half0012_accepted.1
theorem half0012_source_check : SourceModel.check half0012Geometry HalfCapacityData.lines half0012Rows = true := half0012_accepted.2.1
theorem half0012_box_check : SourceModel.checkBox half0012Geometry half0012 = true := half0012_accepted.2.2.1
theorem half0012_geometry_check : SourceModel.checkGeometry half0012Geometry = true := half0012_accepted.2.2.2.1
theorem half0012_role_check : RoleBinding.checkInput PartitionData.boxes half0012 = true := half0012_accepted.2.2.2.2
theorem half0012_source_rows : half0012Rows = SourceModel.build half0012Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0012_source_check

private theorem half0013_accepted : GramData.Row.Accepts ⟨half0013, half0013Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨7, by decide⟩))
theorem half0013_check : half0013.check = true := half0013_accepted.1
theorem half0013_source_check : SourceModel.check half0013Geometry HalfCapacityData.lines half0013Rows = true := half0013_accepted.2.1
theorem half0013_box_check : SourceModel.checkBox half0013Geometry half0013 = true := half0013_accepted.2.2.1
theorem half0013_geometry_check : SourceModel.checkGeometry half0013Geometry = true := half0013_accepted.2.2.2.1
theorem half0013_role_check : RoleBinding.checkInput PartitionData.boxes half0013 = true := half0013_accepted.2.2.2.2
theorem half0013_source_rows : half0013Rows = SourceModel.build half0013Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0013_source_check

private theorem half0014_accepted : GramData.Row.Accepts ⟨half0014, half0014Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨8, by decide⟩))
theorem half0014_check : half0014.check = true := half0014_accepted.1
theorem half0014_source_check : SourceModel.check half0014Geometry HalfCapacityData.lines half0014Rows = true := half0014_accepted.2.1
theorem half0014_box_check : SourceModel.checkBox half0014Geometry half0014 = true := half0014_accepted.2.2.1
theorem half0014_geometry_check : SourceModel.checkGeometry half0014Geometry = true := half0014_accepted.2.2.2.1
theorem half0014_role_check : RoleBinding.checkInput PartitionData.boxes half0014 = true := half0014_accepted.2.2.2.2
theorem half0014_source_rows : half0014Rows = SourceModel.build half0014Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0014_source_check

private theorem half0015_accepted : GramData.Row.Accepts ⟨half0015, half0015Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨9, by decide⟩))
theorem half0015_check : half0015.check = true := half0015_accepted.1
theorem half0015_source_check : SourceModel.check half0015Geometry HalfCapacityData.lines half0015Rows = true := half0015_accepted.2.1
theorem half0015_box_check : SourceModel.checkBox half0015Geometry half0015 = true := half0015_accepted.2.2.1
theorem half0015_geometry_check : SourceModel.checkGeometry half0015Geometry = true := half0015_accepted.2.2.2.1
theorem half0015_role_check : RoleBinding.checkInput PartitionData.boxes half0015 = true := half0015_accepted.2.2.2.2
theorem half0015_source_rows : half0015Rows = SourceModel.build half0015Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0015_source_check

private theorem half0016_accepted : GramData.Row.Accepts ⟨half0016, half0016Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨10, by decide⟩))
theorem half0016_check : half0016.check = true := half0016_accepted.1
theorem half0016_source_check : SourceModel.check half0016Geometry HalfCapacityData.lines half0016Rows = true := half0016_accepted.2.1
theorem half0016_box_check : SourceModel.checkBox half0016Geometry half0016 = true := half0016_accepted.2.2.1
theorem half0016_geometry_check : SourceModel.checkGeometry half0016Geometry = true := half0016_accepted.2.2.2.1
theorem half0016_role_check : RoleBinding.checkInput PartitionData.boxes half0016 = true := half0016_accepted.2.2.2.2
theorem half0016_source_rows : half0016Rows = SourceModel.build half0016Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0016_source_check

private theorem half0017_accepted : GramData.Row.Accepts ⟨half0017, half0017Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨11, by decide⟩))
theorem half0017_check : half0017.check = true := half0017_accepted.1
theorem half0017_source_check : SourceModel.check half0017Geometry HalfCapacityData.lines half0017Rows = true := half0017_accepted.2.1
theorem half0017_box_check : SourceModel.checkBox half0017Geometry half0017 = true := half0017_accepted.2.2.1
theorem half0017_geometry_check : SourceModel.checkGeometry half0017Geometry = true := half0017_accepted.2.2.2.1
theorem half0017_role_check : RoleBinding.checkInput PartitionData.boxes half0017 = true := half0017_accepted.2.2.2.2
theorem half0017_source_rows : half0017Rows = SourceModel.build half0017Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0017_source_check

private theorem half0018_accepted : GramData.Row.Accepts ⟨half0018, half0018Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨12, by decide⟩))
theorem half0018_check : half0018.check = true := half0018_accepted.1
theorem half0018_source_check : SourceModel.check half0018Geometry HalfCapacityData.lines half0018Rows = true := half0018_accepted.2.1
theorem half0018_box_check : SourceModel.checkBox half0018Geometry half0018 = true := half0018_accepted.2.2.1
theorem half0018_geometry_check : SourceModel.checkGeometry half0018Geometry = true := half0018_accepted.2.2.2.1
theorem half0018_role_check : RoleBinding.checkInput PartitionData.boxes half0018 = true := half0018_accepted.2.2.2.2
theorem half0018_source_rows : half0018Rows = SourceModel.build half0018Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0018_source_check

private theorem half0019_accepted : GramData.Row.Accepts ⟨half0019, half0019Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨13, by decide⟩))
theorem half0019_check : half0019.check = true := half0019_accepted.1
theorem half0019_source_check : SourceModel.check half0019Geometry HalfCapacityData.lines half0019Rows = true := half0019_accepted.2.1
theorem half0019_box_check : SourceModel.checkBox half0019Geometry half0019 = true := half0019_accepted.2.2.1
theorem half0019_geometry_check : SourceModel.checkGeometry half0019Geometry = true := half0019_accepted.2.2.2.1
theorem half0019_role_check : RoleBinding.checkInput PartitionData.boxes half0019 = true := half0019_accepted.2.2.2.2
theorem half0019_source_rows : half0019Rows = SourceModel.build half0019Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0019_source_check

private theorem half0020_accepted : GramData.Row.Accepts ⟨half0020, half0020Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨14, by decide⟩))
theorem half0020_check : half0020.check = true := half0020_accepted.1
theorem half0020_source_check : SourceModel.check half0020Geometry HalfCapacityData.lines half0020Rows = true := half0020_accepted.2.1
theorem half0020_box_check : SourceModel.checkBox half0020Geometry half0020 = true := half0020_accepted.2.2.1
theorem half0020_geometry_check : SourceModel.checkGeometry half0020Geometry = true := half0020_accepted.2.2.2.1
theorem half0020_role_check : RoleBinding.checkInput PartitionData.boxes half0020 = true := half0020_accepted.2.2.2.2
theorem half0020_source_rows : half0020Rows = SourceModel.build half0020Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0020_source_check

private theorem half0021_accepted : GramData.Row.Accepts ⟨half0021, half0021Geometry⟩ :=
  GramData.Row.sound_of_built rfl (List.all_eq_true.mp rows_checked _ (List.get_mem rows ⟨15, by decide⟩))
theorem half0021_check : half0021.check = true := half0021_accepted.1
theorem half0021_source_check : SourceModel.check half0021Geometry HalfCapacityData.lines half0021Rows = true := half0021_accepted.2.1
theorem half0021_box_check : SourceModel.checkBox half0021Geometry half0021 = true := half0021_accepted.2.2.1
theorem half0021_geometry_check : SourceModel.checkGeometry half0021Geometry = true := half0021_accepted.2.2.2.1
theorem half0021_role_check : RoleBinding.checkInput PartitionData.boxes half0021 = true := half0021_accepted.2.2.2.2
theorem half0021_source_rows : half0021Rows = SourceModel.build half0021Geometry HalfCapacityData.lines :=
  SourceModel.sound _ _ _ half0021_source_check

def actual : List Input := rows.map GramData.Row.input

theorem actual_check : actual.all Input.check = true := by
  simp only [actual, rows, List.map_cons, List.map_nil, List.all_cons, List.all_nil,
    Bool.and_true,
    half0003_check, half0004_check, half0005_check, half0009_check, half0010_check, half0011_check, half0012_check, half0013_check, half0014_check,
    half0015_check, half0016_check, half0017_check, half0018_check, half0019_check, half0020_check, half0021_check]

end DiskCovering.N19.Hexagon.GramData.Block000
