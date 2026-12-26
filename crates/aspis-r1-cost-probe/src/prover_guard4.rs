// Prover-only public coverage predicate. See evidence/pv-guard4-20261117/DESIGN.md.
use super::*;
const OWN:[u32;112]=[
1,2,3,4,5,6,7,8,9,10,11,12,
13,14,15,16,17,18,19,20,21,22,23,24,
25,26,27,28,29,30,31,32,33,34,35,36,
37,38,39,40,41,42,43,44,45,48,64,65,
66,67,68,69,70,71,72,73,74,75,76,77,
78,79,80,81,82,83,84,85,128,129,130,131,
132,133,134,135,136,137,138,139,140,141,142,143,
144,145,146,147,148,149,192,193,194,195,196,197,
198,199,200,201,202,203,204,205,206,207,208,209,
210,211,212,213,
];
const SEMANTIC:[u32;1080]=[
46,47,49,50,51,52,53,54,55,56,57,58,
59,60,61,62,63,86,87,88,89,90,91,92,
93,94,95,96,97,98,99,100,101,102,103,104,
105,106,107,108,109,110,111,112,113,114,115,116,
117,118,119,120,121,122,123,124,125,126,127,150,
151,152,153,154,155,156,157,158,159,160,161,162,
163,164,165,166,167,168,169,170,171,172,173,174,
175,176,177,178,179,180,181,182,183,184,185,186,
187,188,189,190,191,214,215,216,217,218,219,220,
221,222,223,224,225,226,227,228,229,230,231,232,
233,234,235,236,237,238,239,240,241,242,243,244,
245,246,247,248,249,250,251,252,253,254,255,256,
257,258,259,260,261,262,263,264,265,266,267,268,
269,270,271,272,273,274,275,276,277,278,279,280,
281,282,283,284,285,286,287,288,289,290,291,292,
293,294,295,296,297,298,299,300,301,302,303,304,
305,306,307,308,309,310,311,312,313,314,315,316,
317,318,319,320,321,322,323,324,325,326,327,328,
329,330,331,332,333,334,335,336,337,338,339,340,
341,342,343,344,345,346,347,348,349,350,351,352,
353,354,355,356,357,358,359,360,361,362,363,364,
365,366,367,368,369,370,371,372,373,374,375,376,
384,385,386,387,388,389,390,391,392,393,394,395,
396,397,398,399,400,401,402,403,404,405,406,407,
408,409,410,411,412,413,414,415,416,417,418,419,
420,421,422,423,424,425,426,427,428,430,431,432,
448,449,450,451,452,453,454,455,456,458,459,460,
461,462,463,464,468,470,471,472,474,475,476,477,
478,479,480,488,492,494,495,496,512,513,514,515,
516,517,518,519,520,522,523,524,525,526,527,528,
532,534,535,536,538,539,540,541,542,543,544,552,
556,558,559,560,576,592,608,624,640,641,642,643,
644,645,646,647,648,650,651,652,653,654,655,656,
660,662,663,664,666,667,668,669,670,671,672,680,
684,688,704,720,736,752,768,769,770,771,772,773,
774,775,776,778,779,780,781,782,783,784,788,790,
791,792,794,795,796,797,798,799,800,808,812,814,
815,832,848,864,896,897,898,899,900,901,902,903,
904,906,907,908,909,910,911,912,916,918,919,920,
922,923,924,925,926,927,928,936,940,960,976,992,
1070,1071,1073,1074,1075,1076,1077,1078,1079,1080,1081,1082,
1083,1084,1085,1086,1087,1110,1111,1112,1113,1114,1115,1116,
1117,1118,1119,1120,1121,1122,1123,1124,1125,1126,1127,1128,
1129,1130,1131,1132,1133,1134,1135,1136,1137,1138,1139,1140,
1141,1142,1143,1144,1145,1146,1147,1148,1149,1150,1151,1174,
1175,1176,1177,1178,1179,1180,1181,1182,1183,1184,1185,1186,
1187,1188,1189,1190,1191,1192,1193,1194,1195,1196,1197,1198,
1199,1200,1201,1202,1203,1204,1205,1206,1207,1208,1209,1210,
1211,1212,1213,1214,1215,1238,1239,1240,1241,1242,1243,1244,
1248,1249,1250,1251,1252,1264,1280,1281,1282,1283,1284,1285,
1286,1287,1288,1290,1291,1292,1293,1294,1295,1296,1300,1302,
1303,1304,1306,1307,1308,1309,1310,1311,1312,1320,1324,1326,
1327,1328,1332,1344,1345,1346,1347,1360,1376,1392,1408,1409,
1410,1411,1424,1440,1456,1472,1473,1474,1488,1504,1520,1536,
1537,1538,1539,1540,1541,1542,1543,1544,1546,1547,1548,1549,
1550,1551,1552,1556,1558,1559,1560,1562,1563,1564,1565,1566,
1567,1568,1576,1580,1600,1616,1632,1664,1680,1696,1728,1744,
1760,1792,1793,1794,1795,1796,1797,1798,1799,1800,1802,1803,
1804,1805,1806,1807,1808,1812,1814,1815,1816,1818,1819,1820,
1821,1822,1824,1856,1872,1888,1920,1936,1952,1984,2000,2016,
2094,2095,2097,2098,2099,2100,2101,2102,2103,2104,2105,2106,
2107,2108,2109,2110,2111,2134,2135,2136,2137,2138,2139,2140,
2141,2142,2143,2144,2145,2146,2147,2148,2149,2150,2151,2152,
2153,2154,2155,2156,2157,2158,2159,2160,2161,2162,2163,2164,
2165,2166,2167,2168,2169,2170,2171,2172,2173,2174,2175,2198,
2199,2200,2201,2202,2203,2204,2205,2206,2207,2208,2209,2210,
2211,2224,2262,2263,2264,2265,2272,2288,2304,2320,2336,2352,
2368,2384,2400,2416,2432,2448,2464,2480,2496,2512,2528,2544,
2560,2561,2562,2563,2564,2565,2566,2567,2568,2570,2571,2572,
2573,2574,2575,2576,2580,2582,2583,2584,2586,2587,2588,2592,
2624,2640,2656,2688,2704,2720,2752,2768,2784,2816,2832,2848,
2880,2896,2912,2944,2976,3008,3040,3118,3119,3121,3122,3123,
3124,3125,3126,3127,3128,3129,3130,3131,3132,3133,3134,3135,
3158,3159,3160,3161,3162,3163,3164,3165,3166,3167,3168,3169,
3170,3171,3172,3173,3174,3175,3176,3177,3178,3179,3180,3181,
3182,3183,3184,3185,3186,3187,3188,3189,3190,3191,3192,3193,
3194,3195,3196,3222,3248,3286,3312,3344,3376,3408,3424,3440,
3472,3488,3504,3536,3552,3568,3584,3585,3586,3587,3588,3589,
3590,3591,3592,3594,3595,3596,3597,3598,3599,3600,3604,3606,
3607,3608,3616,3648,3664,3680,3712,3728,3744,3776,3792,3808,
3840,3872,3904,3936,3968,4000,4032,4064,4142,4143,4145,4146,
4147,4148,4149,4150,4151,4152,4153,4154,4155,4156,4157,4158,
4159,4182,4183,4184,4185,4186,4192,4193,5166,5167,5169,5170,
5171,5172,5173,5174,5175,5176,5177,5178,5179,5180,5181,5182,
5183,5206,5207,5208,5209,5210,5216,5217,6190,6191,6193,6194,
6195,6196,6197,6198,6199,6200,6201,6202,6203,6204,6205,6206,
6207,6230,6231,6232,6233,6234,6235,6236,6237,6238,6239,6240,
6241,6242,6243,6244,7214,7215,7217,7218,7219,7220,7221,7222,
7223,7224,7225,7226,7227,7228,7229,7230,8238,8239,8241,8242,
8243,8244,8245,8246,8247,8248,8249,8250,8251,8252,8253,8254,
];
const PADDING:[u32;94]=[
1,2,3,4,5,6,7,8,9,10,13,14,
15,16,17,18,19,20,21,22,23,24,25,26,
29,30,31,33,65,66,67,68,69,70,71,72,
73,74,77,78,79,81,82,83,84,85,86,87,
88,89,129,130,131,132,133,134,135,136,137,138,
141,142,143,145,146,147,148,149,150,151,152,153,
193,194,195,196,197,198,199,200,201,202,205,206,
207,209,210,211,212,213,214,215,216,217,
];
const SHIFTS:[u32;16]=[0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15];
fn inactive(active:&[u16;64],r:usize)->bool {active[r/16]&(1u16<<SHIFTS[r%16])==0}
fn own_column(raw:&GuardRaw,active:&[u16;64],r:usize)->GuardColumn {
 let mut v=raw[r];if inactive(active,r){let mut j=0;while j<112{v[j]=v[j].sub(raw[0][j]);j+=1;}}v
}
fn own_k(raw:&GuardRaw,active:&[u16;64],r:usize)->[K;94]{
 let p=own_column(raw,active,r);let mut v=[K::ZERO;94];let mut j=0;while j<6{let at=4*j;v[j]=K{c0:CM31{a:p[at],b:p[at+1]},c1:CM31{a:p[at+2],b:p[at+3]}};j+=1;}while j<94{v[j]=K::from_m31(p[24+j-6]);j+=1;}v
}
fn padding_rank(raw:&GuardRaw,active:&[u16;64])->bool{
 let mut matrix=[[K::ZERO;94];94];
 let mut rank=0;
 for row in 1..1024 {
    if !inactive(active,row) {continue;}
    let mut v=own_k(raw,active,row);
    for p in 0..94 {
        let x=v[p];
        if x==K::ZERO {continue;}
        if matrix[p][p]!=K::ZERO {
            padding_reduce(&mut v,&matrix[p],x,p);
        }else{
            padding_scale(&mut v,x.inv(),p);
            matrix[p]=v;
            rank+=1;
            if rank==94 {return true;}
            break;
        }
    }
 }
 false
}
fn fold_basis(index:usize)->Result<[M31;256],Error>{
 let fi=match r0::domain::FibreIndex::new(index){Ok(v)=>v,Err(_)=>return Err(Error::Rejected)};let mut node=crate::fast_domain::line_node(fi);let mut v=[M31::ZERO;256];v[0]=M31::ONE;let mut n=1;
 while n<256{let mut k=0;while k<n{v[n+k]=v[k].mul(node);k+=1;}node=node.mul(node).double().sub(M31::ONE);n*=2;}Ok(v)
}
fn fold_bases(queries:&[u32;22])->Result<[[M31;256];88],Error>{
 let mut out=[[M31::ZERO;256];88];let mut i=0;let mut ok=true;
 while i<88{let index=4*(queries[i/4] as usize/4)+i%4;match fold_basis(index){Ok(v)=>out[i]=v,Err(_)=>ok=false}i+=1;}if ok{Ok(out)}else{Err(Error::Rejected)}
}
#[cfg(test)] fn coefficient_index(row:usize)->usize{
 // Inverse of the fixed S2 digit permutation, without a narrowing shift cast.
 let shifts=[0u32,2,4,6,8];let mut j=0;let mut d=0;while d<5{j|=((row>>shifts[crate::transport::TAU[d]])&3)<<shifts[d];d+=1;}j
}
#[cfg(test)] fn global_column(row:usize,w:&Weights,public_weights:&[E],w1:&[E],a0:&[E;4],a1:&[E;4],fb:&[[M31;256];88])->[E;167]{
 let j=coefficient_index(row);let mut v=[E::ZERO;167];v[0]=E::from_qm31(w.raw(0,j));let scale=a0[j%4];let mut t=0;
 while t<4{v[1+j%4+PERM[t]]=public_weights[4*(j/4)+t].mul_m31(QUARTER);v[8+(j/4)%4+PERM[t]]=w1[4*(j/16)+t].mul(scale).mul_m31(QUARTER);t+=1;}
 v[15+j/16]=scale.mul(a1[(j/4)%4]);let mut i=0;while i<88{v[79+i]=scale.mul_m31(fb[i][j/4]);i+=1;}v
}
#[cfg(test)]
fn aggregate_rank_dense(raw:&GuardRaw,active:&[u16;64],w:&Weights,public_weights:&[E],alpha0:E,alpha1:E,queries:&[u32;22])->bool{
 let fb=match fold_bases(queries){Ok(v)=>v,Err(_)=>return false};let w1=fold(public_weights,alpha0,true);let a0=crate::weights::powers::<4>(alpha0);let a1=crate::weights::powers::<4>(alpha1);let dep=global_column(0,w,public_weights,&w1,&a0,&a1,&fb);let mut matrix=[[E::ZERO;261];261];let mut r=1;let mut rank=0;let mut ok=true;
 while r<1024 && rank<213 && ok{let mut global=global_column(r,w,public_weights,&w1,&a0,&a1,&fb);if inactive(active,r){let mut k=0;while k<167{global[k]=global[k].sub(dep[k]);k+=1;}}let own=own_k(raw,active,r);let mut v=[E::ZERO;261];let mut k=0;while k<94{v[k]=E::from_qm31(own[k]);k+=1;}while k<261{v[k]=global[k-94];k+=1;}
 let mut p=0;let mut added=false;while p<261 && !added && ok{let x=v[p];if x!=E::ZERO{if matrix[p][p]!=E::ZERO{let mut k=p;while k<261{v[k]=v[k].sub(x.mul(matrix[p][k]));k+=1;}}else{match x.try_inv(){Some(iv)=>{let mut k=p;while k<261{v[k]=v[k].mul(iv);k+=1;}matrix[p]=v;added=true;rank+=1;},None=>ok=false}}}p+=1;}r+=1;}ok && rank==213
}
// Each block is small enough for the pinned translator's array representation.
type SemanticColumn=[[M31;112];10];
type LocalColumn=[[M31;112];11];
type LocalMatrix=[LocalColumn;112];
struct SemanticBasis{columns:[SemanticColumn;1084],used:[bool;1084],rank:usize}
fn semantic_set(v:&mut LocalColumn,j:usize,x:K){let at=112+4*j;let words=[x.c0.a,x.c0.b,x.c1.a,x.c1.b];let mut h=0;while h<4{v[(at+h)/112][(at+h)%112]=words[h];h+=1;}}
fn semantic_dependencies(alpha:&[K;10],lane:usize)->[[K;271];3]{
 let mut m=[K::ZERO;271];let mut g=[K::ZERO;271];let mut d=[K::ZERO;271];
 super::guard3::coverage_semantics(&mut m,alpha,lane,0);super::guard3::coverage_semantics(&mut g,alpha,27,0);super::guard3::coverage_semantics(&mut d,alpha,28,0);[m,g,d]
}
fn semantic_with_dependent(alpha:&[K;10],active:&[u16;64],lane:usize,row:usize,dep:&[K;271])->[K;271]{
 let mut v=[K::ZERO;271];super::guard3::coverage_semantics(&mut v,alpha,lane,row);if inactive(active,row){let mut j=0;while j<271{v[j]=v[j].sub(dep[j]);j+=1;}}v
}
fn compensated_column(raw:&GuardRaw,alpha:&[K;10],active:&[u16;64],lane:usize,row:usize,a:K,b:K,deps:&[[K;271];3])->LocalColumn{
 let m=semantic_with_dependent(alpha,active,lane,row,&deps[0]);let g=semantic_with_dependent(alpha,active,27,row,&deps[1]);let d=semantic_with_dependent(alpha,active,28,row,&deps[2]);let mut v=[[M31::ZERO;112];11];v[0]=own_column(raw,active,row);let mut j=0;while j<271{semantic_set(&mut v,j,m[j].sub(a.mul(g[j])).sub(b.mul(d[j])));j+=1;}v
}
#[cfg(test)]
fn semantic_raw(alpha:&[K;10],active:&[u16;64],lane:usize,row:usize)->[K;271]{
 let mut v=[K::ZERO;271];super::guard3::coverage_semantics(&mut v,alpha,lane,row);if inactive(active,row){let mut dep=[K::ZERO;271];super::guard3::coverage_semantics(&mut dep,alpha,lane,0);let mut j=0;while j<271{v[j]=v[j].sub(dep[j]);j+=1;}}v
}
#[cfg(test)]
fn compensated_column_pin(raw:&GuardRaw,alpha:&[K;10],active:&[u16;64],lane:usize,row:usize,a:K,b:K)->LocalColumn{
 let m=semantic_raw(alpha,active,lane,row);let g=semantic_raw(alpha,active,27,row);let d=semantic_raw(alpha,active,28,row);let mut v=[[M31::ZERO;112];11];v[0]=own_column(raw,active,row);let mut j=0;while j<271{semantic_set(&mut v,j,m[j].sub(a.mul(g[j])).sub(b.mul(d[j])));j+=1;}v
}
fn local_reduce_pivot(v:&mut LocalColumn,pivot:&LocalColumn,x:M31,p:usize){let mut block=0;while block<11{let start=if block==0{p}else{0};guard_reduce_column(&mut v[block],&pivot[block],x,start,112);block+=1;}}
fn local_normalize(v:&mut LocalColumn,iv:M31,p:usize){let mut block=0;while block<11{let start=if block==0{p}else{0};guard_normalize_column(&mut v[block],iv,start,112);block+=1;}}
fn local_reduce(v:&mut LocalColumn,m:&LocalMatrix,end:usize){let mut p=0;while p<end{let x=v[0][p];if x!=M31::ZERO && m[p][0][p]!=M31::ZERO{local_reduce_pivot(v,&m[p],x,p);}p+=1;}}
fn local_chart(raw:&GuardRaw,alpha:&[K;10],active:&[u16;64],lane:usize,a:K,b:K,deps:&[[K;271];3],matrix:&mut LocalMatrix)->bool{
 let mut j=0;let mut ok=true;while j<112 && ok{let mut v=compensated_column(raw,alpha,active,lane,OWN[j] as usize,a,b,deps);local_reduce(&mut v,matrix,112);let mut p=0;while p<112 && v[0][p]==M31::ZERO{p+=1;}ok=p<112;if ok{let iv=v[0][p].inv();local_normalize(&mut v,iv,p);matrix[p]=v;}j+=1;}ok
}
fn semantic_reduce(v:&mut SemanticColumn,pivot:&SemanticColumn,x:M31,p:usize){let mut block=p/112;while block<10{let start=if block==p/112{p%112}else{0};let end=if block==9{76}else{112};guard_reduce_column(&mut v[block],&pivot[block],x,start,end);block+=1;}}
fn semantic_normalize(v:&mut SemanticColumn,iv:M31,p:usize){let mut block=p/112;while block<10{let start=if block==p/112{p%112}else{0};let end=if block==9{76}else{112};guard_normalize_column(&mut v[block],iv,start,end);block+=1;}}
fn semantic_insert(basis:&mut SemanticBasis,v:&mut SemanticColumn)->bool{
 let mut p=0;let mut added=false;while p<1084 && !added{let x=v[p/112][p%112];if x!=M31::ZERO{if basis.used[p]{semantic_reduce(v,&basis.columns[p],x,p);}else{let iv=x.inv();semantic_normalize(v,iv,p);basis.columns[p]=*v;basis.used[p]=true;basis.rank+=1;added=true;}}p+=1;}added
}
fn semantic_rank(raw:&GuardRaw,alpha:&[K;10],active:&[u16;64],gamma:E)->bool{
 let g=gamma.pow(27);let d=gamma.pow(28);let det=g.c0().mul(d.c1()).sub(g.c1().mul(d.c0()));if det==K::ZERO{return false}let iv=det.inv();let mut basis=SemanticBasis{columns:[[[M31::ZERO;112];10];1084],used:[false;1084],rank:0};let mut next=0;let mut lane=16;let mut ok=true;
 while lane<26 && ok{if next<1080 && (SEMANTIC[next]>>10u32) as usize+16==lane{let z=gamma.pow(lane as u64);let a=z.c0().mul(d.c1()).sub(z.c1().mul(d.c0())).mul(iv);let b=g.c0().mul(z.c1()).sub(g.c1().mul(z.c0())).mul(iv);let deps=semantic_dependencies(alpha,lane);let mut local=[[[M31::ZERO;112];11];112];ok=local_chart(raw,alpha,active,lane,a,b,&deps,&mut local);
 while next<1080 && ok && (SEMANTIC[next]>>10u32) as usize+16==lane{let row=(SEMANTIC[next]&1023) as usize;let mut v=compensated_column(raw,alpha,active,lane,row,a,b,&deps);local_reduce(&mut v,&local,112);let mut sem=[[M31::ZERO;112];10];let mut block=0;while block<10{sem[block]=v[1+block];block+=1;}ok=semantic_insert(&mut basis,&mut sem);next+=1;}}lane+=1;}ok && next==1080 && basis.rank==1080
}
fn check_inner(w:&Weights,alpha:&[K;10],public_weights:&[E],gamma:E,alpha0:E,alpha1:E,queries:&[u32;22])->bool{
 let active=match pool_v1_pair_forest_copy_active_row_masks_v1(){Ok(v)=>v,Err(_)=>return false};if !inactive(&active,0){return false}let mut raw=[[M31::ZERO;112];1024];guard_weight_columns(&mut raw,w,7);match guard_query_columns(&mut raw,alpha,queries){Ok(())=>{},Err(_)=>return false}
 let g=gamma.pow(27);
 let d=gamma.pow(28);
 let det=g.c0().mul(d.c1()).sub(g.c1().mul(d.c0()));
 det!=K::ZERO && padding_rank(&raw,&active)
    && aggregate_rank(&raw,&active,w,public_weights,alpha0,alpha1,queries)
    && super::split_rank(w,public_weights,gamma,[alpha0,alpha1],&queries[..17])
}
pub(super) fn check(w:&Weights,alpha:&[K;10],public_weights:&[E],gamma:E,alpha0:E,alpha1:E,queries:&[u32;22])->bool{
 #[cfg(all(test, feature="full-check"))] {let now=std::time::Instant::now();let got=std::thread::scope(|scope|std::thread::Builder::new().stack_size(32*1024*1024).spawn_scoped(scope,||check_inner(w,alpha,public_weights,gamma,alpha0,alpha1,queries)).unwrap().join().unwrap());super::guard4_tests::record_cost(got,now.elapsed().as_secs_f64());got}
 #[cfg(not(all(test, feature="full-check")))] {check_inner(w,alpha,public_weights,gamma,alpha0,alpha1,queries)}
}

#[cfg(test)]
fn fold_bases_pin(queries:&[u32;22])->Result<[[M31;256];88],Error>{
 let mut out=[[M31::ZERO;256];88];let mut i=0;
 while i<88{let index=4*(queries[i/4] as usize/4)+i%4;let fi=match r0::domain::FibreIndex::new(index){Ok(v)=>v,Err(_)=>return Err(Error::Rejected)};let mut node=crate::fast_domain::line_node(fi);let mut v=[M31::ZERO;256];v[0]=M31::ONE;let mut n=1;
 while n<256{let mut k=0;while k<n{v[n+k]=v[k].mul(node);k+=1;}node=node.mul(node).double().sub(M31::ONE);n*=2;}out[i]=v;i+=1;}Ok(out)
}

#[test]
fn fold_bases_differential(){for base in [0u32,1,431,32767,u32::MAX]{let q=core::array::from_fn(|i|base.saturating_add(i as u32));assert_eq!(fold_bases(&q),fold_bases_pin(&q));}}

fn padding_reduce(v:&mut[K;94],b:&[K;94],x:K,start:usize){let mut k=start;while k<94{let next=v[k].sub(x.mul(b[k]));v[k]=next;k+=1;}}
fn padding_scale(v:&mut[K;94],x:K,start:usize){let mut k=start;while k<94{let next=v[k].mul(x);v[k]=next;k+=1;}}
type Tail=[E;21];
type TailTable=[Tail;1024];
struct TailBasis{columns:[Tail;21],used:[bool;21],rank:usize}
fn tail_subtract(v:&mut Tail,b:&Tail,x:E,start:usize){let mut k=start;while k<21{v[k]=v[k].sub(x.mul(b[k]));k+=1;}}
fn tail_subtract_base(v:&mut Tail,b:&Tail,x:M31){let mut k=0;while k<21{v[k]=v[k].sub(b[k].mul_m31(x));k+=1;}}
fn tail_scale(v:&mut Tail,x:E,start:usize){let mut k=start;while k<21{v[k]=v[k].mul(x);k+=1;}}
fn tail_scale_base(v:&mut Tail,x:M31){let mut k=0;while k<21{v[k]=v[k].mul_m31(x);k+=1;}}
fn tail_insert(basis:&mut TailBasis,v:&mut Tail)->bool{
 let mut p=0;let mut added=false;let mut ok=true;while p<21 && !added && ok{let x=v[p];if x!=E::ZERO{if basis.used[p]{tail_subtract(v,&basis.columns[p],x,p);}else{match x.try_inv(){Some(iv)=>{tail_scale(v,iv,p);basis.columns[p]=*v;basis.used[p]=true;basis.rank+=1;added=true;},None=>ok=false}}}p+=1;}ok
}
fn tail_column(raw:&GuardRaw,w:&Weights,public_weights:&[E],w1:&[E],a0:&[E;4],j:usize)->Tail{
 let row=Variant::S2.row(j);let mut v=[E::ZERO;21];v[0]=E::from_qm31(w.raw(0,j));let mut k=0;while k<6{let p=4*k;let x=K{c0:CM31{a:raw[row][p],b:raw[row][p+1]},c1:CM31{a:raw[row][p+2],b:raw[row][p+3]}};v[1+k]=E::from_qm31(x);k+=1;}let mut t=0;while t<4{v[7+j%4+PERM[t]]=public_weights[4*(j/4)+t].mul_m31(QUARTER);v[14+(j/4)%4+PERM[t]]=w1[4*(j/16)+t].mul(a0[j%4]).mul_m31(QUARTER);t+=1;}v
}
fn interpolation_column(fb:&[[M31;256];88],queries:&[u32;22],family:usize,d:usize)->[M31;22]{let mut v=[M31::ZERO;22];let mut q=0;while q<22{v[q]=if family==0{fb[4*q+queries[q] as usize%4][d]}else{fb[4*q][4*d]};q+=1;}v}
fn interpolation_reduce(v:&mut[M31;22],b:&[M31;22],x:M31,start:usize){let mut k=start;while k<22{v[k]=v[k].sub(x.mul(b[k]));k+=1;}}
fn interpolation_scale(v:&mut[M31;22],x:M31,start:usize){let mut k=start;while k<22{v[k]=v[k].mul(x);k+=1;}}
fn family_tail(table:&TailTable,family:usize,channel:usize,d:usize,scale:E)->Tail{
 let at=if family==0{4*d+channel}else{16*d+4*channel};let dep=if family==0{4*d}else{16*d};let mut v=[E::ZERO;21];let mut k=0;while k<21{v[k]=table[at][k].sub(scale.mul(table[dep][k]));k+=1;}v
}
fn interpolation_chart(table:&TailTable,fb:&[[M31;256];88],queries:&[u32;22],family:usize,channel:usize,scale:E,prefix:&mut[[M31;22];22],tails:&mut[Tail;22])->bool{
 let mut d=0;let mut ok=true;while d<22 && ok{let mut v=interpolation_column(fb,queries,family,d);let mut t=family_tail(table,family,channel,d,scale);let mut p=0;while p<d{let x=v[p];interpolation_reduce(&mut v,&prefix[p],x,p);tail_subtract_base(&mut t,&tails[p],x);p+=1;}ok=v[d]!=M31::ZERO;if ok{let iv=v[d].inv();interpolation_scale(&mut v,iv,d);tail_scale_base(&mut t,iv);prefix[d]=v;tails[d]=t;}d+=1;}ok
}
fn family_rank(table:&TailTable,fb:&[[M31;256];88],queries:&[u32;22],family:usize,channel:usize,scale:E,result:&mut TailBasis)->bool{
 let mut prefix=[[M31::ZERO;22];22];let mut tails=[[E::ZERO;21];22];let mut ok=interpolation_chart(table,fb,queries,family,channel,scale,&mut prefix,&mut tails);let n=if family==0{256}else{64};let mut d=22;
 while d<n && result.rank<18 && ok{let mut v=interpolation_column(fb,queries,family,d);let mut t=family_tail(table,family,channel,d,scale);let mut p=0;while p<22{let x=v[p];interpolation_reduce(&mut v,&prefix[p],x,p);tail_subtract_base(&mut t,&tails[p],x);p+=1;}ok=tail_insert(result,&mut t);d+=1;}ok
}
fn aggregate_rank(raw:&GuardRaw,_active:&[u16;64],w:&Weights,public_weights:&[E],alpha0:E,alpha1:E,queries:&[u32;22])->bool{
 let fb=match fold_bases(queries){Ok(v)=>v,Err(_)=>return false};let w1=fold(public_weights,alpha0,true);let a0=crate::weights::powers::<4>(alpha0);let a1=crate::weights::powers::<4>(alpha1);let mut table=[[E::ZERO;21];1024];let mut j=0;while j<1024{table[j]=tail_column(raw,w,public_weights,&w1,&a0,j);j+=1;}let mut result=TailBasis{columns:[[E::ZERO;21];21],used:[false;21],rank:0};let mut family=0;let mut ok=true;
 while family<2 && result.rank<18 && ok{let mut channel=1;while channel<4 && result.rank<18 && ok{let scale=if family==0{a0[channel]}else{a1[channel]};ok=family_rank(&table,&fb,queries,family,channel,scale,&mut result);channel+=1;}family+=1;}ok && result.rank==18 && result.used[0]
}

#[cfg(test)]
fn padding_rank_pin(raw:&GuardRaw,active:&[u16;64])->bool{
 let mut matrix=[[K::ZERO;94];94];let mut j=0;let mut ok=true;
 while j<94 && ok{let row=PADDING[j] as usize;ok=row!=0 && inactive(active,row);let mut v=own_k(raw,active,row);let mut p=0;let mut added=false;
 while p<94 && !added{let x=v[p];if x!=K::ZERO{if matrix[p][p]!=K::ZERO{let mut k=p;while k<94{v[k]=v[k].sub(x.mul(matrix[p][k]));k+=1;}}else{let iv=x.inv();let mut k=p;while k<94{v[k]=v[k].mul(iv);k+=1;}matrix[p]=v;added=true;}}p+=1;}
 ok=ok && added;j+=1;}ok
}
#[cfg(test)]
fn local_reduce_pin(v:&mut LocalColumn,m:&LocalMatrix,end:usize){let mut p=0;while p<end{let x=v[0][p];if x!=M31::ZERO && m[p][0][p]!=M31::ZERO{let mut block=0;while block<11{let mut k=if block==0{p}else{0};while k<112{v[block][k]=v[block][k].sub(x.mul(m[p][block][k]));k+=1;}block+=1;}}p+=1;}}
#[cfg(test)]
fn local_chart_pin(raw:&GuardRaw,alpha:&[K;10],active:&[u16;64],lane:usize,a:K,b:K,matrix:&mut LocalMatrix)->bool{
 let mut j=0;let mut ok=true;while j<112 && ok{let mut v=compensated_column_pin(raw,alpha,active,lane,OWN[j] as usize,a,b);local_reduce(&mut v,matrix,112);let mut p=0;while p<112 && v[0][p]==M31::ZERO{p+=1;}ok=p<112;if ok{let iv=v[0][p].inv();let mut block=0;while block<11{let mut k=if block==0{p}else{0};while k<112{v[block][k]=v[block][k].mul(iv);k+=1;}block+=1;}matrix[p]=v;}j+=1;}ok
}
#[cfg(test)]
fn semantic_insert_pin(basis:&mut SemanticBasis,v:&mut SemanticColumn)->bool{
 let mut p=0;let mut added=false;while p<1084 && !added{let x=v[p/112][p%112];if x!=M31::ZERO{if basis.used[p]{let mut block=p/112;while block<10{let mut k=if block==p/112{p%112}else{0};let end=if block==9{76}else{112};while k<end{v[block][k]=v[block][k].sub(x.mul(basis.columns[p][block][k]));k+=1;}block+=1;}}else{let iv=x.inv();let mut block=p/112;while block<10{let mut k=if block==p/112{p%112}else{0};let end=if block==9{76}else{112};while k<end{v[block][k]=v[block][k].mul(iv);k+=1;}block+=1;}basis.columns[p]=*v;basis.used[p]=true;basis.rank+=1;added=true;}}p+=1;}added
}
#[test]
fn loop_factoring_differential(){std::thread::Builder::new().stack_size(64*1024*1024).spawn(||{
 let mut state=37u64;let next=|s:&mut u64|{*s=s.wrapping_mul(6364136223846793005).wrapping_add(1);M31((*s%2147483647)as u32)};
 let active=pool_v1_pair_forest_copy_active_row_masks_v1().unwrap();let mut raw=[[M31::ZERO;112];1024];assert_eq!(padding_rank(&raw,&active),padding_rank_pin(&raw,&active));for r in &mut raw{for v in r{*v=next(&mut state);}}
 assert_eq!(padding_rank(&raw,&active),padding_rank_pin(&raw,&active));let alpha=core::array::from_fn(|_|K{c0:CM31{a:next(&mut state),b:next(&mut state)},c1:CM31{a:next(&mut state),b:next(&mut state)}});
 let mut a=[[[M31::ZERO;112];11];112];let mut b=a;assert_eq!(local_chart(&raw,&alpha,&active,16,K::ONE,K::ZERO,&semantic_dependencies(&alpha,16),&mut a),local_chart_pin(&raw,&alpha,&active,16,K::ONE,K::ZERO,&mut b));assert!(a==b);
 let mut v=[[M31::ZERO;112];11];for r in &mut v{for w in r{*w=next(&mut state);}}let mut w=v;local_reduce(&mut v,&a,112);local_reduce_pin(&mut w,&b,112);assert!(v==w);
 let mut a=SemanticBasis{columns:[[[M31::ZERO;112];10];1084],used:[false;1084],rank:0};let mut b=SemanticBasis{columns:[[[M31::ZERO;112];10];1084],used:[false;1084],rank:0};for _ in 0..20{let mut v=[[M31::ZERO;112];10];for r in &mut v{for w in r{*w=next(&mut state);}}let mut w=v;assert_eq!(semantic_insert(&mut a,&mut v),semantic_insert_pin(&mut b,&mut w));assert!(v==w);assert!(a.columns==b.columns);assert_eq!(a.used,b.used);assert_eq!(a.rank,b.rank);}
 }).unwrap().join().unwrap();}
#[cfg(test)]
pub(super) fn compare_aggregate(w:&Weights,alpha:&[K;10],public_weights:&[E],gamma:E,alpha0:E,alpha1:E,queries:&[u32;22]){
 std::thread::scope(|scope|std::thread::Builder::new().stack_size(32*1024*1024).spawn_scoped(scope,||{let active=pool_v1_pair_forest_copy_active_row_masks_v1().unwrap();let mut raw=[[M31::ZERO;112];1024];guard_weight_columns(&mut raw,w,7);guard_query_columns(&mut raw,alpha,queries).unwrap();assert_eq!(aggregate_rank(&raw,&active,w,public_weights,alpha0,alpha1,queries),aggregate_rank_dense(&raw,&active,w,public_weights,alpha0,alpha1,queries));assert_eq!(check_inner(w,alpha,public_weights,gamma,alpha0,alpha1,queries),check_inner_pin(w,alpha,public_weights,gamma,alpha0,alpha1,queries));}).unwrap().join().unwrap());
}
#[cfg(feature="full-check")]
#[test]
fn semantic_coefficients_full_domain(){let active=pool_v1_pair_forest_copy_active_row_masks_v1().unwrap();let mut state=739u64;for _ in 0..2{let mut word=||{state=state.wrapping_mul(6364136223846793005).wrapping_add(1);M31((state%2147483647)as u32)};let alpha=core::array::from_fn(|_|K{c0:CM31{a:word(),b:word()},c1:CM31{a:word(),b:word()}});for lane in (16..26).chain([27,28]){let reference=super::guard4_tests::semantic_reference(&alpha,&active,lane);for row in 1..1024{assert_eq!(semantic_raw(&alpha,&active,lane,row).as_slice(),reference[row].as_slice(),"lane={lane} row={row}");}}}}

#[cfg(test)]
fn check_inner_pin(w:&Weights,alpha:&[K;10],public_weights:&[E],gamma:E,alpha0:E,alpha1:E,queries:&[u32;22])->bool{
 let active=match pool_v1_pair_forest_copy_active_row_masks_v1(){Ok(v)=>v,Err(_)=>return false};if !inactive(&active,0){return false}let mut raw=[[M31::ZERO;112];1024];guard_weight_columns(&mut raw,w,7);if guard_query_columns(&mut raw,alpha,queries).is_err(){return false}
 padding_rank(&raw,&active) && aggregate_rank(&raw,&active,w,public_weights,alpha0,alpha1,queries) && semantic_rank(&raw,alpha,&active,gamma)
}

#[cfg(all(test,feature="r1p-check"))]
pub(super) fn profile(w:&Weights,alpha:&[K;10],public_weights:&[E],gamma:E,alpha0:E,alpha1:E,queries:&[u32;22]){
 std::thread::scope(|scope|std::thread::Builder::new().stack_size(32*1024*1024).spawn_scoped(scope,||{
 let now=std::time::Instant::now();let active=pool_v1_pair_forest_copy_active_row_masks_v1().unwrap();let mut raw=[[M31::ZERO;112];1024];guard_weight_columns(&mut raw,w,7);guard_query_columns(&mut raw,alpha,queries).unwrap();let own=now.elapsed().as_secs_f64();
 let now=std::time::Instant::now();assert!(padding_rank(&raw,&active));let padding=now.elapsed().as_secs_f64();
 let now=std::time::Instant::now();assert!(aggregate_rank(&raw,&active,w,public_weights,alpha0,alpha1,queries));let aggregate=now.elapsed().as_secs_f64();
 let now=std::time::Instant::now();assert!(semantic_rank(&raw,alpha,&active,gamma));let semantic=now.elapsed().as_secs_f64();
 std::println!("G4_PROFILE own={own:.9} padding={padding:.9} aggregate={aggregate:.9} semantic={semantic:.9}");
 }).unwrap().join().unwrap());
}

#[test]
fn dependent_coefficients_differential(){std::thread::Builder::new().stack_size(32*1024*1024).spawn(||{
 let active=pool_v1_pair_forest_copy_active_row_masks_v1().unwrap();let raw=[[M31::ZERO;112];1024];let mut state=817u64;
 for _ in 0..2{let mut word=||{state=state.wrapping_mul(6364136223846793005).wrapping_add(1);M31((state%2147483647)as u32)};let mut k=||K{c0:CM31{a:word(),b:word()},c1:CM31{a:word(),b:word()}};let alpha=core::array::from_fn(|_|k());let a=k();let b=k();
 for lane in 16..26{let deps=semantic_dependencies(&alpha,lane);for row in 0..1024{assert!(compensated_column(&raw,&alpha,&active,lane,row,a,b,&deps)==compensated_column_pin(&raw,&alpha,&active,lane,row,a,b),"lane={lane} row={row}");}}}
 }).unwrap().join().unwrap();}
