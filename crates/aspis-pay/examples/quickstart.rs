//! Quick start: create a devnet wallet in memory and print its address; with `--sync`, also
//! scan the pool through `ASPIS_RPC_URL` (default: the public devnet RPC) and print the balance.
//!
//! cargo run --release --example quickstart [-- --sync]
use aspis_pay::{block_on, Asset, Cluster, Event, SeedMode, Unlock, Wallet};

fn main() -> Result<(), aspis_pay::Error> {
    let rpc = std::env::var("ASPIS_RPC_URL").unwrap_or_else(|_| Cluster::Devnet.public_rpc().unwrap_or_default().to_string());
    block_on(async {
        let (wallet, created) = Wallet::builder()
            .cluster(Cluster::Devnet, Asset::Sol)
            .rpc_url(rpc)
            .memory_store() // nothing is written to disk
            .unlock(Unlock::passphrase("example passphrase")?)
            .on_event(|e| if let Event::Sync { processed, total } = e { eprintln!("sync {processed}/{total}") })
            .create(SeedMode::Random)
            .await?;
        println!("address  {}", created.info.address());
        println!("relayers {:?}", wallet.relayers().await?.urls());
        if std::env::args().any(|a| a == "--sync") {
            wallet.sync().await?;
            println!("balance  {} units", wallet.balance().await?.units(1));
        }
        Ok(())
    })
}
