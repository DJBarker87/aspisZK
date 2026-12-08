/* tslint:disable */
/* eslint-disable */

export class BrowserPayment {
    free(): void;
    [Symbol.dispose](): void;
    /**
     * The three concatenated binary fields of `POST /submit` (request, proof artifact, ciphertext carrier).
     */
    body(): Uint8Array;
    constructor(config: string);
    request_hex(): string;
    /**
     * After the relayer reports success: read the chain and check the settlement (nullifier recorded, output lane, destination).
     */
    settle(): string;
}

/**
 * A hash; the 32-byte output of a hashing algorithm.
 *
 * This struct is used most often in `solana-sdk` and related crates to contain
 * a [SHA-256] hash, but may instead contain a [blake3] hash.
 *
 * [SHA-256]: https://en.wikipedia.org/wiki/SHA-2
 * [blake3]: https://github.com/BLAKE3-team/BLAKE3
 */
export class Hash {
    free(): void;
    [Symbol.dispose](): void;
    /**
     * Create a new Hash object
     *
     * * `value` - optional hash as a base58 encoded string, `Uint8Array`, `[number]`
     */
    constructor(value: any);
    /**
     * Checks if two `Hash`s are equal
     */
    equals(other: Hash): boolean;
    /**
     * Return the `Uint8Array` representation of the hash
     */
    toBytes(): Uint8Array;
    /**
     * Return the base58 string representation of the hash
     */
    toString(): string;
}

/**
 * wasm-bindgen version of the Instruction struct.
 * This duplication is required until https://github.com/rustwasm/wasm-bindgen/issues/3671
 * is fixed. This must not diverge from the regular non-wasm Instruction struct.
 */
export class Instruction {
    private constructor();
    free(): void;
    [Symbol.dispose](): void;
}

export class Instructions {
    free(): void;
    [Symbol.dispose](): void;
    constructor();
    push(instruction: Instruction): void;
}

/**
 * wasm-bindgen version of the Message struct.
 * This duplication is required until https://github.com/rustwasm/wasm-bindgen/issues/3671
 * is fixed. This must not diverge from the regular non-wasm Message struct.
 */
export class Message {
    private constructor();
    free(): void;
    [Symbol.dispose](): void;
    /**
     * The id of a recent ledger entry.
     */
    recent_blockhash: Hash;
}

/**
 * The address of a [Solana account][acc].
 *
 * Some account addresses are [ed25519] public keys, with corresponding secret
 * keys that are managed off-chain. Often, though, account addresses do not
 * have corresponding secret keys &mdash; as with [_program derived
 * addresses_][pdas] &mdash; or the secret key is not relevant to the operation
 * of a program, and may have even been disposed of. As running Solana programs
 * can not safely create or manage secret keys, the full [`Keypair`] is not
 * defined in `solana-program` but in `solana-sdk`.
 *
 * [acc]: https://solana.com/docs/core/accounts
 * [ed25519]: https://ed25519.cr.yp.to/
 * [pdas]: https://solana.com/docs/core/cpi#program-derived-addresses
 * [`Keypair`]: https://docs.rs/solana-sdk/latest/solana_sdk/signer/keypair/struct.Keypair.html
 */
export class Pubkey {
    free(): void;
    [Symbol.dispose](): void;
    /**
     * Create a new Pubkey object
     *
     * * `value` - optional public key as a base58 encoded string, `Uint8Array`, `[number]`
     */
    constructor(value: any);
    /**
     * Derive a program address from seeds and a program id
     */
    static createProgramAddress(seeds: any[], program_id: Pubkey): Pubkey;
    /**
     * Derive a Pubkey from another Pubkey, string seed, and a program id
     */
    static createWithSeed(base: Pubkey, seed: string, owner: Pubkey): Pubkey;
    /**
     * Checks if two `Pubkey`s are equal
     */
    equals(other: Pubkey): boolean;
    /**
     * Find a valid program address
     *
     * Returns:
     * * `[PubKey, number]` - the program address and bump seed
     */
    static findProgramAddress(seeds: any[], program_id: Pubkey): any;
    /**
     * Check if a `Pubkey` is on the ed25519 curve.
     */
    isOnCurve(): boolean;
    /**
     * Return the `Uint8Array` representation of the public key
     */
    toBytes(): Uint8Array;
    /**
     * Return the base58 string representation of the public key
     */
    toString(): string;
}

export function bridge_hash(bytes: Uint8Array | number[]): Uint8Array;

export function bridge_probe(): string;

export function bridge_public(seed: Uint8Array | number[]): string;

export function bridge_sign(seed: Uint8Array | number[], message: Uint8Array | number[]): Uint8Array;

export function bridge_verify(_public: string, message: Uint8Array | number[], signature: Uint8Array | number[]): boolean;

export function flow_balance(config: string, identity: string, spending: string, transactions: string, markers: string): string;

export function flow_change(value: number, self_key: string, self_owner: string): string;

export function flow_deposit(config: string): string;

export function flow_identity(): string;

/**
 * Identity from a wallet-derived 32-byte seed. Preserves legacy v1 fields and adds v2 PQ keys (`change_key`, `xwing_seed`, `xwing_public`, `address`, `fingerprint`).
 */
export function flow_identity_from_seed(seed: Uint8Array | number[]): string;

export function flow_notes(owner: string, value: number, pay: number, fee: number, self_key: string, self_owner: string): string;

/**
 * Canonical Pool-owned native SOL vault PDA (refused as a withdrawal destination).
 */
export function native_vault_address(pool: string): string;

/**
 * Single WASM export used by the page to validate, canonicalise, and fingerprint
 * an Aspis PQ address via `aspis_pq_notes::PqAddress::decode`.
 */
export function pq_address_inspect(text: string): string;

/**
 * Initialize Javascript logging and panic handler
 */
export function solana_program_init(): void;

export type InitInput = RequestInfo | URL | Response | BufferSource | WebAssembly.Module;

export interface InitOutput {
    readonly memory: WebAssembly.Memory;
    readonly __wbg_browserpayment_free: (a: number, b: number) => void;
    readonly __wbg_get_message_recent_blockhash: (a: number) => number;
    readonly __wbg_hash_free: (a: number, b: number) => void;
    readonly __wbg_instruction_free: (a: number, b: number) => void;
    readonly __wbg_instructions_free: (a: number, b: number) => void;
    readonly __wbg_message_free: (a: number, b: number) => void;
    readonly __wbg_pubkey_free: (a: number, b: number) => void;
    readonly __wbg_set_message_recent_blockhash: (a: number, b: number) => void;
    readonly bridge_hash: (a: number, b: number) => [number, number];
    readonly bridge_probe: () => [number, number, number, number];
    readonly bridge_public: (a: number, b: number) => [number, number, number, number];
    readonly bridge_sign: (a: number, b: number, c: number, d: number) => [number, number, number, number];
    readonly bridge_verify: (a: number, b: number, c: number, d: number, e: number, f: number) => [number, number, number];
    readonly browserpayment_body: (a: number) => [number, number];
    readonly browserpayment_new: (a: number, b: number) => [number, number, number];
    readonly browserpayment_request_hex: (a: number) => [number, number, number, number];
    readonly browserpayment_settle: (a: number) => [number, number, number, number];
    readonly flow_balance: (a: number, b: number, c: number, d: number, e: number, f: number, g: number, h: number, i: number, j: number) => [number, number, number, number];
    readonly flow_change: (a: number, b: number, c: number, d: number, e: number) => [number, number, number, number];
    readonly flow_deposit: (a: number, b: number) => [number, number, number, number];
    readonly flow_identity: () => [number, number, number, number];
    readonly flow_identity_from_seed: (a: number, b: number) => [number, number, number, number];
    readonly flow_notes: (a: number, b: number, c: number, d: number, e: number, f: number, g: number, h: number, i: number) => [number, number, number, number];
    readonly hash_constructor: (a: any) => [number, number, number];
    readonly hash_equals: (a: number, b: number) => number;
    readonly hash_toBytes: (a: number) => [number, number];
    readonly hash_toString: (a: number) => [number, number];
    readonly instructions_constructor: () => number;
    readonly instructions_push: (a: number, b: number) => void;
    readonly native_vault_address: (a: number, b: number) => [number, number, number, number];
    readonly pq_address_inspect: (a: number, b: number) => [number, number];
    readonly pubkey_constructor: (a: any) => [number, number, number];
    readonly pubkey_createProgramAddress: (a: number, b: number, c: number) => [number, number, number];
    readonly pubkey_createWithSeed: (a: number, b: number, c: number, d: number) => [number, number, number];
    readonly pubkey_equals: (a: number, b: number) => number;
    readonly pubkey_findProgramAddress: (a: number, b: number, c: number) => [number, number, number];
    readonly pubkey_isOnCurve: (a: number) => number;
    readonly pubkey_toBytes: (a: number) => [number, number];
    readonly pubkey_toString: (a: number) => [number, number];
    readonly solana_program_init: () => void;
    readonly __wbindgen_export: WebAssembly.Table;
    readonly __wbindgen_malloc: (a: number, b: number) => number;
    readonly __wbindgen_realloc: (a: number, b: number, c: number, d: number) => number;
    readonly __wbindgen_free: (a: number, b: number, c: number) => void;
    readonly __wbindgen_externrefs: WebAssembly.Table;
    readonly __externref_table_dealloc: (a: number) => void;
    readonly __externref_table_alloc: () => number;
    readonly __externref_drop_slice: (a: number, b: number) => void;
    readonly __wbindgen_start: () => void;
}

export type SyncInitInput = BufferSource | WebAssembly.Module;

/**
 * Instantiates the given `module`, which can either be bytes or
 * a precompiled `WebAssembly.Module`.
 *
 * @param {{ module: SyncInitInput }} module - Passing `SyncInitInput` directly is deprecated.
 *
 * @returns {InitOutput}
 */
export function initSync(module: { module: SyncInitInput } | SyncInitInput): InitOutput;

/**
 * If `module_or_path` is {RequestInfo} or {URL}, makes a request and
 * for everything else, calls `WebAssembly.instantiate` directly.
 *
 * @param {{ module_or_path: InitInput | Promise<InitInput> }} module_or_path - Passing `InitInput` directly is deprecated.
 *
 * @returns {Promise<InitOutput>}
 */
export default function __wbg_init (module_or_path?: { module_or_path: InitInput | Promise<InitInput> } | InitInput | Promise<InitInput>): Promise<InitOutput>;
