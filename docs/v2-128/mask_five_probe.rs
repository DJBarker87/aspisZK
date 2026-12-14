use aspis_core::{field::{WideExact as E,M31},digest::LegacyHashFn};
use aspis_prover::{HOST_HASH,r0_fixture};
use aspis_r1_cost_probe::{compact,weights::PointWeights,verifier::{Prepared,View},sampler};
use aspis_r1_cost_probe::mask_five;
fn main(){
    println!("case,spare,selected,active,mask_freedom,guard");
    for name in ["withdrawal","transfer"] {
        let f=r0_fixture::prepare_with_fee(name=="withdrawal",37);
        let bytes=std::fs::read(format!("point-{name}.compact")).unwrap();
        let mut semantic=vec![0;compact::LOGICAL_SEMANTIC];
        compact::expand_semantic(&bytes[compact::OFF_SEMANTIC..compact::OFF_Y1],&mut semantic).unwrap();
        let mut y1=vec![0;29*32];compact::expand_values(&bytes[compact::OFF_Y1..compact::OFF_INACTIVE],&mut y1).unwrap();
        let v=View{variant:aspis_r1_cost_probe::transport::Variant::S2,semantic:&semantic,y1:&y1,
            inactive:E::from_le_bytes(&bytes[compact::OFF_INACTIVE..compact::OFF_INACTIVE+32]).unwrap(),
            round0:&bytes[compact::OFF_ROUND0..compact::OFF_FOLDED_ROOT],
            folded_root:Some(bytes[compact::OFF_FOLDED_ROOT..compact::OFF_FOLDED_ROOT+32].try_into().unwrap()),
            round1:&bytes[compact::OFF_ROUND1..compact::OFF_FINAL],
            final_message:&bytes[compact::OFF_FINAL..compact::OFF_OPENINGS],query_bytes:&[]};let mut g=[E::ZERO;29];
        let p=Prepared::from_point(f.public(),&v,LegacyHashFn(HOST_HASH),&mut g).unwrap();
        assert!(matches!(mask_five::check_compact(f.public(),&bytes,LegacyHashFn(HOST_HASH)),Err(aspis_r1_cost_probe::verifier::Error::Rejected)));
        let point=**p.point_alpha.as_ref().unwrap();
        for case in 0..5 {
            let mut n=0u64;
            let mut draw=||{n+=1;HOST_HASH(&[b"mask-five-random",name.as_bytes(),&(case as u64).to_le_bytes(),&n.to_le_bytes()])};
            let x=if case==0 {point}else{core::array::from_fn(|_|{
                let [a,b,c,d,e,_,_,_]=sampler::ordinary_sample(&draw()).to_limbs();
                E::from_limbs([a%(1<<29),(1<<29)+b%(1<<30),c,d,e%(1<<29),0,0,0]).unwrap()
            })};
            let z=if case==0{p.z}else{[sampler::circle_sample(&draw(),sampler::CircleRow::First),sampler::circle_sample(&draw(),sampler::CircleRow::Second)]};
            let w=PointWeights::new(x,&z).unwrap();
            let gamma=if case==0{p.gamma}else{sampler::gamma_sample(&draw())};
            let kappa=if case==0{p.kappa}else{sampler::ordinary_sample(&draw())};
            let alpha=if case==0{p.alpha}else{[sampler::ordinary_sample(&draw()),sampler::ordinary_sample(&draw())]};
            let queries=if case==0{p.queries}else{core::array::from_fn(|i|{let h=draw();let u=u32::from_le_bytes(h[..4].try_into().unwrap())&((1<<24)-1);(u/17*17+i as u32)% (1<<24)})};
            if case==0 {
                let r=mask_five::round_ranks(&x);
                assert_eq!(r,[542,4,542]);
                eprintln!("{name} initial+all-rounds rank {}, separate-terminals rank {}, stacked rank {}, conditioned rank {}",r[0],r[1],r[2],r[2]-r[1]);
            }
            let r=mask_five::ranks(&w,&w.materialize(kappa),gamma,alpha,&queries);
            println!("{name}-{case},{},{},{},{},{}",r[0],r[1],r[2],560+r[0]-r[1],mask_five::hiding_rank(r));
            assert!(!mask_five::hiding_rank(r));
        }
    }
    let _=compact::MAX_PROOF;let _=M31::ONE;
}
