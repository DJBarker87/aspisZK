// S2 stores the five pairs of Boolean variables in TAU order.
pub struct PointWeights {
    base:Box<Weights>,
    points:[[E;10];3],
}
impl PointWeights {
    pub fn new(alpha:[E;10],z:&[SecureCirclePoint;2])->Result<Self,Error> {
        use aspis_statement::pool_v1::point_poseidon::{successor_point,xor12_point};
        Ok(Self {
            base:Weights::new(Variant::S2,&[K::ZERO;10],z)?,
            points:[alpha,successor_point(&alpha),xor12_point(&alpha)],
        })
    }
    pub fn raw(&self,kind:usize,j:usize)->E {
        match kind {
            1..=3 => {
                let row=Variant::S2.row(j);
                self.points[kind-1].iter().enumerate().fold(E::ONE,|p,(i,x)|{
                    p.mul(if row&(512>>i)==0 {E::ONE.sub(*x)} else {*x})
                })
            }
            4 => {
                if j%16>=14 {return E::ZERO;}
                let i=match j {64..=319=>(j-64)/32,960..=1023=>8+(j-960)/32,_=>return E::ZERO};
                self.points[0][i].pow((j%16+14*((j/16)%2)) as u64)
            }
            _ => E::from_qm31(self.base.raw(kind,j))
        }
    }
    pub fn materialize(&self,kappa:E)->Vec<E> {
        (0..1024).map(|j| kappa_sum(kappa,&core::array::from_fn(|k|self.raw(k,j)))).collect()
    }
    pub fn mle_at(&self,fold:[E;2],kappa:E,r:[E;6])->Result<E,Error>{
        let a=powers::<4>(fold[0]);
        let b=powers::<4>(fold[1]);
        let digits:[[E;4];3]=core::array::from_fn(|d|{
            let x=r[2*d]; let y=r[2*d+1]; let xy=x.mul(y);
            [E::ONE.sub(x).sub(y).add(xy),x.sub(xy),y.sub(xy),xy]
        });
        let eq=core::array::from_fn(|j|digits[0][j&3].mul(digits[1][(j>>2)&3]).mul(digits[2][j>>4]));
        let mut parts=[E::ZERO;7];
        parts[0]=Weights::inactive_tensor(&a,&b,&inactive_groups(&eq))?;
        parts[4]=point_mask_weight(&a,&b,&self.points[0],&eq);
        for k in 0..2 {
            let f=&self.base.factors[3+k];
            parts[5+k]=Weights::scalar_factor(&f[0],&a).mul(Weights::scalar_factor(&f[1],&b))
                .mul(self.base.row_product(3+k,&digits)?);
        }
        // At the first two digits evaluate the bilinear interpolation of
        // the four permuted powers. The other three digits factor by bit.
        let scale=|q:&[E;10],d:usize,p:&[E;4]|{
            let x=q[9-2*TAU[d]]; let y=q[8-2*TAU[d]];
            let lo=E::ONE.add(x.mul(p[3].sub(E::ONE)));
            let hi=p[2].add(x.mul(p[1].sub(p[2])));
            lo.add(y.mul(hi.sub(lo))).mul_m31(QUARTER)
        };
        let factors=r.map(|t|t.add(t).sub(E::ONE));
        for k in 0..2 {
            let q=&self.points[k];
            let mut product=scale(q,0,&a).mul(scale(q,1,&b));
            let mut flipped=E::ZERO;
            for i in 0..6 {
                let x=q[9-2*TAU[2+i/2]-i%2];
                let weight=E::ONE.sub(r[i]).add(x.mul(factors[i]));
                if k==0 && i>=4 {
                    if i==4 {flipped=product;}
                    flipped=flipped.mul(E::ONE.sub(weight));
                }
                product=product.mul(weight);
            }
            parts[1+k]=product;
            if k==0 {parts[3]=flipped;}
        }
        Ok(kappa_sum(kappa,&parts))
    }
}
