//! Relayer path: build and prove locally, return the exact bytes for `POST /submit`. The wallet signs nothing here.
use crate::{local_payment::*,rpc_bridge::Bridge};
use aspis_prover::state_only_hiding::StateOnlyMaskNonceStore;
use aspis_statement::pool_v1::*;
use aspis_wallet::relayer::PublicationRequest;
use serde_json::{json,Value};
use wasm_bindgen::prelude::*;

/// Every proof reserves its masking nonce through the page's durable ledger before it is used.
struct Reserver;
impl StateOnlyMaskNonceStore for Reserver {
    fn reserve(&mut self,statement:[u8;32],nonce:[u8;32])->bool {crate::rpc_bridge::reserve_nonce(&statement,&nonce)}
}
fn js(e:impl std::fmt::Debug)->JsValue {JsValue::from_str(&format!("{e:?}"))}
#[wasm_bindgen]
pub struct BrowserPayment { config:Value, request:PoolV1PairForestTerminalRequestV1, body:Vec<u8>, rpc:Bridge }
#[wasm_bindgen]
impl BrowserPayment {
    #[wasm_bindgen(constructor)]
    pub fn new(config:&str)->Result<BrowserPayment,JsValue> {
        let config:Value=serde_json::from_str(config).map_err(js)?;
        let mut rpc=Bridge::new();
        let mut prepared=prepare(&config,&mut rpc).map_err(js)?;
        let request=*prepared.request();
        let upload=p(config.get("deployment").and_then(|d|d["upload"].as_str()).unwrap_or(UPLOAD));
        let artifact=prepared.prove_browser_progress(&mut Reserver,upload,&mut rpc).map_err(js)?;
        let body=PublicationRequest::from_artifact(artifact).map_err(js)?.encode().map_err(js)?;
        Ok(Self {config,request,body,rpc})
    }
    /// The three concatenated binary fields of `POST /submit` (request, proof artifact, ciphertext carrier).
    pub fn body(&self)->Vec<u8> {self.body.clone()}
    pub fn request_hex(&self)->Result<String,JsValue> {Ok(hex(&encode_pool_v1_pair_forest_terminal_request_v1(&self.request).map_err(js)?))}
    /// After the relayer reports success: read the chain and check the settlement (nullifier recorded, output lane, destination).
    pub fn settle(&mut self)->Result<String,JsValue> {
        let settlement=verify(&self.config,&self.request,&mut self.rpc).map_err(js)?;
        Ok(json!({"request":self.request_hex()?,"settlement":settlement,"closed":true}).to_string())
    }
}
