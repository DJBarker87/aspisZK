module
public import Aeneas
@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow Error
namespace AspisX1
/-- [solana_pubkey::Pubkey]
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/solana-pubkey-2.4.0/src/lib.rs', lines 166:0-166:17
    Name pattern: [solana_pubkey::Pubkey]
    Visibility: public -/
@[rust_type "solana_pubkey::Pubkey"]
axiom solana_pubkey.Pubkey : Type

/-- [solana_pubkey::{solana_pubkey::Pubkey}::new_from_array]:
    Source: '/cargo/registry/src/index.crates.io-1949cf8c6b5b557f/solana-pubkey-2.4.0/src/lib.rs', lines 471:4-471:63
    Name pattern: [solana_pubkey::{solana_pubkey::Pubkey}::new_from_array]
    Visibility: public -/
@[rust_fun "solana_pubkey::{solana_pubkey::Pubkey}::new_from_array"]
axiom solana_pubkey.Pubkey.new_from_array
  : Array Std.U8 32#usize → Result solana_pubkey.Pubkey


#check solana_pubkey.Pubkey
#check solana_pubkey.Pubkey.new_from_array
end AspisX1
