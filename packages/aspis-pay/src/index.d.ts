// Type declarations for aspis-pay.

export type Units = number | bigint;

export interface Deployment {
  cluster: 'devnet' | 'edgenet' | 'mainnet' | 'localnet' | string;
  genesis_hash?: string;
  pool: string; verifier: string; registry_program: string; upload: string; domain: string;
  mint: string; token_program: string; pool_account: string; vault: string;
  pool_creation_signature: string; asset_id: number; unit: number;
  lanes?: readonly string[];
  decimals?: number; symbol?: string;
}
export const devnet: { readonly sol: Deployment; readonly spl: Deployment };
export const edgenet: { readonly sol: Deployment; readonly spl: Deployment };
export const NATIVE_SOL_MINT: string;
export const EDGENET_GENESIS: string;
export const EDGENET_RPC_URL: string;
export const ML_DSA_44_TYPED_SIG_LEN: number;

/** @solana/kit TransactionPartialSigner shape. */
export interface KitPartialSigner {
  address: string;
  signTransactions(txs: { messageBytes: Uint8Array; signatures: Record<string, Uint8Array | null> }[]): Promise<Record<string, Uint8Array>[]>;
}
/** @solana/kit TransactionModifyingSigner shape. */
export interface KitModifyingSigner {
  address: string;
  modifyAndSignTransactions(txs: { messageBytes: Uint8Array; signatures: Record<string, Uint8Array | null> }[]): Promise<{ messageBytes: Uint8Array; signatures: Record<string, Uint8Array | null> }[]>;
}
/** Wallet Standard wallet and account with the 'solana:signTransaction' feature. */
export interface WalletStandardSigner { wallet: { features: Record<string, any> }; account: { address: string }; chain?: string }
/** wallet-adapter / injected provider (Phantom, Solflare, ...). */
export interface WalletAdapterSigner {
  publicKey: { toBase58(): string } | string;
  signTransaction(tx: any): Promise<{ serialize(): Uint8Array }>;
  signAllTransactions?(txs: any[]): Promise<any[]>;
  signMessage?(message: Uint8Array): Promise<Uint8Array | { signature: Uint8Array }>;
}
/** Plain byte signer: wire bytes with empty signature slots in, signed wire bytes out. */
export interface ByteSigner { address: string; signTransaction(wire: Uint8Array): Promise<Uint8Array>; signMessage?(m: Uint8Array): Promise<Uint8Array> }
export type Signer = KitPartialSigner | KitModifyingSigner | WalletStandardSigner | WalletAdapterSigner | ByteSigner | Keypair | MlDsa44Keypair;

export class Keypair implements KitPartialSigner {
  readonly address: string;
  readonly publicKeyBytes: Uint8Array;
  static generate(): Promise<Keypair>;
  static fromSeed(seed: Uint8Array | number[]): Promise<Keypair>;
  static fromSecretKey(bytes: Uint8Array | number[]): Promise<Keypair>;
  static fromJsonFile(path: string): Promise<Keypair>;
  signBytes(message: Uint8Array): Promise<Uint8Array>;
  signMessage(message: Uint8Array): Promise<Uint8Array>;
  signTransactions(txs: { messageBytes: Uint8Array; signatures: Record<string, Uint8Array | null> }[]): Promise<Record<string, Uint8Array>[]>;
  toSecretKeyArray(): number[];
}

export class MlDsa44Keypair implements KitPartialSigner {
  readonly address: string;
  readonly scheme: 'ml-dsa-44';
  readonly publicKeyBytes: Uint8Array;
  static generate(): Promise<MlDsa44Keypair>;
  static fromSeed(seed: Uint8Array | number[]): Promise<MlDsa44Keypair>;
  static fromFile(path: string): Promise<MlDsa44Keypair>;
  signBytes(message: Uint8Array): Promise<Uint8Array>;
  signTransactions(txs: { messageBytes: Uint8Array; signatures: Record<string, Uint8Array | null> }[]): Promise<Record<string, Uint8Array>[]>;
  toSeedArray(): number[];
}

export type SeedMode =
  | { mode: 'random' }
  | { mode: 'phrase'; phrase: string }
  | { mode: 'password'; signer: Signer; password: string }
  | { mode: 'viewingKey'; key: string };

export interface ProgressEvent {
  op: 'sync' | 'deposit' | 'pay' | 'withdraw';
  stage: 'initializing' | 'scan' | 'checkpoint-wait' | 'proving' | 'submit' | 'upload' | 'settling' | 'settle' | 'sign' | string;
  state?: string; uploaded?: number; total?: number; signature?: string; seconds?: number; waitedMs?: number; message?: string;
}

export interface CreateOptions {
  rpcUrl: string;
  /** Node.js: directory for the wallet's encrypted store (required). Browsers: ignored (OPFS). */
  storage?: string;
  deployment?: Deployment;
  seed?: SeedMode;
  /** Highest relayer fee accepted, in pool units (default 50; Infinity disables the cap). */
  maxRelayerFee?: number;
  /** Pool deposit-limits account mode ('auto' detects from on-chain ProgramData, default 'auto'). */
  depositLimits?: 'auto' | 'on' | 'off';
  relayers?: string[];
  /** Read a withdrawal destination's account from the RPC provider if the relayer cannot (default false). */
  readDestinationFromRpc?: boolean;
  /** How long a spend waits for a checkpoint covering its input note (default 60,000 ms). */
  checkpointWaitMs?: number;
  onProgress?: (e: ProgressEvent) => void;
}

export interface Balance { units: bigint; unit: number; notes: { value: number; status: string; commitment: string | null }[]; allNotes: any[]; warnings: any[]; throughSlot: number | null }
export interface DepositResult {
  signature: string; units: number; lane: number; computeUnits: number | null; commitment: string;
  format?: string; wireBytes?: number;
}
export interface PartResult {
  amount: number; fee: number; signature: string | null; computeUnits: number | null;
  proofBytes: number; proofSeconds: number; proverThreads: number; checkpointWaitMs: number; seconds: number;
  submittedBy: { relayer: string; protocol: string } | { selfSubmitted: true; payer: string; destinationPays: boolean };
  settlement: any; split: { index: number; of: number; remaining: number } | null;
}
export interface PaymentResult { kind: 'payment' | 'withdrawal'; amount: number; to: string; parts: PartResult[]; fallbackReason?: string; destinationCheck?: any }

export class AspisWallet {
  static create(o: CreateOptions): Promise<{ wallet: AspisWallet; backupPhrase?: string }>;
  static restore(o: CreateOptions): Promise<AspisWallet>;
  static generatePassword(words?: number): Promise<string>;
  readonly watchOnly: boolean;
  readonly cluster: string;
  address(): string;
  newAddress(): Promise<{ index: number; address: string; fingerprint: string }>;
  exportFullViewingKey(): Promise<string>;
  exportIncomingViewingKey(o?: { owners?: number; issue?: number }): Promise<string>;
  relayers(): Promise<string[]>;
  setRelayers(urls: string[] | string): Promise<string[]>;
  resetDefaultRelayers(): Promise<string[]>;
  sync(o?: { onProgress?: (e: ProgressEvent) => void }): Promise<Balance>;
  balance(): Promise<Balance>;
  history(): Promise<{ incoming: any[]; outgoing: any[] }>;
  depositLimits(o?: { mode?: 'auto' | 'on' | 'off' }): Promise<{ supports_limits: boolean; source: string; deploy_slot: number | null; elf_sha256: string | null; limits_pda: string; initialized: boolean; paused: boolean; max_deposit: number; max_total: number; vault_spendable: number | null; unit: number }>;
  deposit(o: { amount: Units; signer: Signer; feePayer?: Signer; cosigner?: string; sourceTokenAccount?: string; laneId?: number; depositLimits?: 'auto' | 'on' | 'off'; onProgress?: (e: ProgressEvent) => void }): Promise<DepositResult>;
  pay(o: { to: string; amount: Units; submission?: 'automatic' | 'self'; signer?: Signer; fallbackSigner?: Signer; relayers?: string[]; maxRelayerFee?: number; allowSplit?: boolean; onProgress?: (e: ProgressEvent) => void }): Promise<PaymentResult>;
  withdraw(o: { to: string; amount: Units; mode?: 'automatic' | 'destinationPays' | 'payFromWallet'; signer?: Signer; acknowledgeLinkage?: boolean; relayers?: string[]; maxRelayerFee?: number; allowSplit?: boolean; onProgress?: (e: ProgressEvent) => void }): Promise<PaymentResult>;
  recoverSessions(): Promise<{ recovered: boolean; session?: string; close_sig?: string | null; sweep_sig?: string | null; lamports_returned?: number }>;
}

export const PASSWORD_MODE_MESSAGE: string;
export const DEFAULT_MAX_RELAYER_FEE: number;
export const WASM_DEST_PAYS_TOLERANCE: number;
export function checkDestinationPaysDelta(o: { before: number; after: number; credited: number; cost?: number | null }): { ok: boolean; expected: number; bound: number; shortfall: number; exact: boolean };
export function selectRelayer(resolution: any, o?: { kind?: 'payment' | 'withdrawal'; maxRelayerFee?: number }): { relay?: any; error?: AspisError };
export function defaultRelayers(cluster: string): string[];
export function normalizeSigner(s: Signer): { address: string; kind: string; sign(message: Uint8Array): Promise<{ message: Uint8Array; signatures: (Uint8Array | null)[] }> };
export function parseWire(wire: Uint8Array): { signatures: Uint8Array[]; message: Uint8Array };
export function messageSigners(message: Uint8Array): string[];

export class AspisError extends Error { code: string }
export class RelayerFeeTooHighError extends AspisError { maxRelayerFee: number; offers: { base: string; fee: number }[] }
export class NoRelayerError extends AspisError { tried: any[] }
export class CheckpointPendingError extends AspisError { waitedMs: number }
export class SettlementCheckError extends AspisError {}
export class DepositLimitError extends AspisError {}
