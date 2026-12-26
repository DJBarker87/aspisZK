
#[cfg(all(test, not(target_arch = "wasm32")))]
mod notice_cost {
    use super::*;
    use std::{hint::black_box, time::Instant};

    fn median_ns<T>(n: u32, mut run: impl FnMut() -> T) -> u128 {
        black_box(run());
        let mut samples = [0u128; 11];
        for elapsed in &mut samples {
            let start = Instant::now();
            for _ in 0..n {
                black_box(run());
            }
            *elapsed = start.elapsed().as_nanos();
        }
        samples.sort_unstable();
        samples[5] / u128::from(n)
    }

    #[test]
    fn native_invoice() {
        let tree = KeyTree::new(KeyScheme::TreeV1, &[9; 32]);
        let id = "11111111111111111111111111111111";
        let d = crate::local_payment_v2::deployment24(&json!({
            "pool": id, "registry": id, "verifier": id, "upload": id
        })).unwrap();
        let pool = d.master().to_bytes();
        let mut saved = json!({});
        let invoices: Vec<_> = (0..HANDLES)
            .map(|_| issue(&tree, &d, &mut saved).unwrap())
            .collect();
        let first = &invoices[0];
        let token = first["notice"].as_str().unwrap();
        let address = first["address"].as_str().unwrap();
        let handle = unhex_fixed(saved["live"][0].as_str().unwrap()).unwrap();
        let sk = tree.notice_key(&handle);
        let send = || seal(token, address, &pool, &d.domain, [0; 40]).unwrap();
        let packet = send();
        let receive = || open(&sk, &pool, &d.domain, &handle, &packet);
        assert_eq!(receive(), Some([0; 40]));
        assert_eq!((packet.len(), token.len(), PAGE), (1176, 2566, 37656));

        let mut page = vec![0; PAGE];
        page[16..24].copy_from_slice(&(SLOTS as u64).to_le_bytes());
        for (i, slot) in page[24..].chunks_exact_mut(PACKET).enumerate() {
            let invoice = &invoices[i % HANDLES];
            let mut cm = [0; 40];
            cm[0] = i as u8;
            slot.copy_from_slice(&seal(invoice["notice"].as_str().unwrap(),
                                      address, &pool, &d.domain, cm).unwrap());
        }
        let full = || poll(&tree, &d, &mut saved.clone(), &page).unwrap();
        assert_eq!(full().len(), SLOTS);
        println!("packet_bytes={} invoice_chars={} page_bytes={}", packet.len(), token.len(), page.len());
        println!("issue_ns={}", median_ns(100, || issue(&tree, &d, &mut json!({})).unwrap()));
        println!("seal_ns={}", median_ns(100, send));
        println!("open_cached_ns={}", median_ns(100, receive));
        println!("poll_ns={}", median_ns(3, full));
    }
}
