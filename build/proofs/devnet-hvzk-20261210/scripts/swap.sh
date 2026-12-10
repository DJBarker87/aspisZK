#!/usr/bin/env bash
# Point the live devnet services at the HVZK deployment: relayer 636a30cd, setup_sol a394befe, web with page wasm c1aaff1a,
# relayer.json pool/verifier, demo.json from the setup record. Current files are kept as *.pre-hvzk / web.pre-hvzk.
set -euo pipefail
LIVE=$HOME/.config/aspis-devnet-sol-20261203; W=$HOME/project-offloads/devhvzk-20261210; OUT=$W/out
sha256sum -c - <<SUMS
636a30cd365af21343302df71c568ec8c3f131445a68f5391316c27de4f1b134  $OUT/bin/relayer
a394befe2dad1d260355f4c623e6ef23f8b4ad139f43ecf2acd1c6e28227a1e4  $OUT/bin/setup_sol
a994d589f02a2f2dd5e804f97ea98bda40c60c39e780262f524bc64dc5f33143  $OUT/bin/demo_server.py
c1aaff1a1d560827a295365432709b98fcc5374dd16554af9982079106e3d916  $OUT/web/pkg/demo_solflare_browser_bg.wasm
77a89e428667759608975334d862701bb8d97d6a755bcc678d8b84de39287c82  $OUT/web/pkg/demo_solflare_browser.js
SUMS
python3 -c "import json;d=json.load(open('$W/devnet-record/demo.json'));assert d['pool']=='FWWkFSxs9ZnbxLaqEmvCZYRRE9SZT9SJWV2tDADYr15t' and d['verifier']=='ADhVUQiTAL9uYcWS2qCr7z5dYTGWSAmRasQnE3GJc2iq';print('record ok', d['pool_account'])"
for f in bin/relayer bin/setup_sol svc/relayer.json run/public/demo.json; do test -e "$LIVE/$f.pre-hvzk" || cp -a "$LIVE/$f" "$LIVE/$f.pre-hvzk"; done
test -e "$LIVE/web.pre-hvzk" || cp -a "$LIVE/web" "$LIVE/web.pre-hvzk"
systemctl --user stop aspis-devnet-demo aspis-devnet-relayer
install -m 0755 "$OUT/bin/relayer" "$LIVE/bin/relayer"
install -m 0755 "$OUT/bin/setup_sol" "$LIVE/bin/setup_sol"
python3 - <<PY
import json
p='$LIVE/svc/relayer.json'; r=json.load(open(p))
r['pool']='FWWkFSxs9ZnbxLaqEmvCZYRRE9SZT9SJWV2tDADYr15t'; r['verifier']='ADhVUQiTAL9uYcWS2qCr7z5dYTGWSAmRasQnE3GJc2iq'
open(p,'w').write(json.dumps(r,indent=1)+'\n')
PY
install -m 0600 "$W/devnet-record/demo.json" "$LIVE/run/public/demo.json"
rm -rf "$LIVE/web.new"; cp -a "$OUT/web" "$LIVE/web.new"
mv "$LIVE/web" "$LIVE/web.old-swap" && mv "$LIVE/web.new" "$LIVE/web" && rm -rf "$LIVE/web.old-swap"
systemctl --user start aspis-devnet-relayer aspis-devnet-demo
sleep 3
systemctl --user is-active aspis-devnet-rpc aspis-devnet-relayer aspis-devnet-demo
curl -fsS http://127.0.0.1:24891/fees; echo
curl -fsS -o /dev/null -w "demo %{http_code}\n" http://127.0.0.1:8790/demo/
curl -fsS http://127.0.0.1:8790/demo/pkg/demo_solflare_browser_bg.wasm | sha256sum
sha256sum "$LIVE/bin/relayer" "$LIVE/bin/setup_sol" "$LIVE/web/pkg/demo_solflare_browser_bg.wasm"
grep -E '"(pool|verifier)"' "$LIVE/svc/relayer.json"
echo SWAP-DONE
