// Both modules receive the same candidate ranks. Compare the requested ranges,
// all output fields, and the point at which each implementation stops drawing.
type Plan = Result<Option<Vec<(String, u32, u32)>>, String>;
type Notes = [(String, u32)];

fn run(notes: &Notes, amount: u32, fee: u32, mode: usize, lowered: bool) -> (Plan, Vec<usize>) {
    let mut log = Vec::new();
    let mut choose = |n: usize| {
        log.push(n);
        if mode >= 5 && mode - 4 == log.len() {
            Err("draw failed".to_owned())
        } else {
            Ok((mode + log.len() - 1) % n)
        }
    };
    let p = if lowered {
        indexed::run(notes, amount, fee, &mut choose)
    } else {
        source::run(notes, amount, fee, &mut choose)
    };
    (p, log)
}

fn main() {
    let mut cases = 0;
    let mut plans = 0;
    let mut errors = 0;
    for len in 0..=4 {
        for mut word in 0..5usize.pow(len) {
            let notes: Vec<_> = (0..len).map(|i| {
                let value = [0, 1, 3, 5, u32::MAX][word % 5];
                word /= 5;
                (i.to_string(), value)
            }).collect();
            for fee in [0, 1, 3, u32::MAX] {
                let mut caps: Vec<_> = notes.iter().map(|n| n.1.saturating_sub(fee) as u64).collect();
                caps.sort_unstable_by(|a,b| b.cmp(a));
                for amount in (0..=13).chain([u32::MAX-1, u32::MAX]) {
                    let count = (1..=caps.len()).find(|&k| caps[..k].iter().sum::<u64>() >= amount as u64);
                    for mode in 0..9 {
                        let x = run(&notes,amount,fee,mode,false);
                        let y = run(&notes,amount,fee,mode,true);
                        assert_eq!(x,y);
                        cases += 1;
                        match x.0 {
                            Ok(Some(parts)) => {
                                plans += 1;
                                assert_eq!(Some(parts.len()),count);
                                assert_eq!(parts.iter().map(|p| p.2 as u64).sum::<u64>(),amount as u64);
                                assert!(parts.windows(2).all(|w| w[0].2 >= w[1].2));
                                for (i,p) in parts.iter().enumerate() {
                                    assert!(notes.contains(&(p.0.clone(),p.1)));
                                    assert!(p.2 > 0 && p.2.checked_add(fee).unwrap() <= p.1);
                                    assert!(!parts[..i].iter().any(|q| q.0 == p.0));
                                }
                            }
                            Ok(None) => assert!(amount == 0 || count.is_none()),
                            Err(e) => {assert_eq!(e,"draw failed"); errors += 1;}
                        }
                    }
                }
            }
        }
    }
    println!("cases={cases} plans={plans} errors={errors}");
}
