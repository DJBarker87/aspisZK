// Node.js example: deposit SOL into the Aspis devnet pool, then pay privately.
//   ASPIS_RPC_URL=<https devnet endpoint> PAYER=<solana-keygen JSON> TO=<aspis1... address> node examples/pay.mjs
import {AspisWallet, Keypair, devnet} from 'aspis-pay';

const payer = await Keypair.fromJsonFile(process.env.PAYER);
const {wallet, backupPhrase} = await AspisWallet.create({
  rpcUrl: process.env.ASPIS_RPC_URL,
  storage: './aspis-wallet',          // encrypted wallet store (a directory)
  deployment: devnet.sol,             // 1 unit = 0.001 SOL
  seed: process.env.PHRASE ? {mode: 'phrase', phrase: process.env.PHRASE} : {mode: 'random'},
});
if (backupPhrase) console.log('backup phrase (store it safely):', backupPhrase);
console.log('my Aspis address:', wallet.address());

const dep = await wallet.deposit({amount: 30, signer: payer});
console.log('deposit', dep.signature);

const res = await wallet.pay({
  to: process.env.TO, amount: 10,
  onProgress: e => console.log(e.stage, e.uploaded ?? '', e.total ?? ''),
});
for (const p of res.parts) console.log('paid', p.amount, 'fee', p.fee, 'tx', p.signature);
console.log('balance', (await wallet.sync()).units, 'units');
