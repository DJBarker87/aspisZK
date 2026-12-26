let inst = null;
let sharedMem = null;

self.onmessage = async (e) => {
  const msg = e.data;
  try {
    if (msg.role === "coord_init") {
      sharedMem = msg.memory;
      inst = new WebAssembly.Instance(msg.module, { env: { memory: sharedMem } });
      const exp = inst.exports;
      const st = exp.self_test();
      if (st !== 1) throw new Error(`self_test failed: ${st}`);
      exp.set_threads(msg.threads);

      const tlsSize = exp.__tls_size ? (exp.__tls_size.value >>> 0) : 0;
      const tlsAlign = exp.__tls_align ? (exp.__tls_align.value >>> 0) : 16;
      const STACK_BYTES = 1024 * 1024; // 1 MiB per helper worker
      const workers = [];
      for (let i = 1; i < msg.threads; i++) {
        const stackBase = exp.alloc_aligned(STACK_BYTES, 16) >>> 0;
        const stackTop = (stackBase + STACK_BYTES) >>> 0;
        const tlsPtr = tlsSize > 0 ? (exp.alloc_aligned(tlsSize, tlsAlign) >>> 0) : 0;
        workers.push({ stackTop, tlsPtr });
      }
      self.postMessage({ stage: "allocs", workers });
    } else if (msg.role === "helper") {
      sharedMem = msg.memory;
      inst = new WebAssembly.Instance(msg.module, { env: { memory: sharedMem } });
      const exp = inst.exports;
      exp.__stack_pointer.value = msg.stackTop;
      if (exp.__wasm_init_tls && msg.tlsPtr) {
        exp.__wasm_init_tls(msg.tlsPtr);
      }
      self.postMessage({ stage: "helper_ready" });
      exp.worker_loop();
    } else if (msg.role === "coord_run") {
      const exp = inst.exports;
      const initBytes = sharedMem.buffer.byteLength;
      const t0 = performance.now();
      const rc = msg.kind === "transfer" ? exp.prove_transfer() : exp.prove_withdrawal();
      const wallMs = performance.now() - t0;
      const peakBytes = sharedMem.buffer.byteLength;
      exp.shutdown_pool();
      let sha256 = null;
      let proofBytes = 0;
      if (rc > 0) {
        const ptr = exp.proof_ptr() >>> 0;
        proofBytes = exp.proof_len() >>> 0;
        const slice = new Uint8Array(sharedMem.buffer, ptr, proofBytes).slice();
        const dig = await crypto.subtle.digest("SHA-256", slice);
        sha256 = Array.from(new Uint8Array(dig))
          .map((b) => b.toString(16).padStart(2, "0"))
          .join("");
      }
      self.postMessage({
        stage: "done",
        arity: exp.tree_arity(),
        levels: exp.tree_levels(),
        self_test: 1,
        init_linear_bytes: initBytes,
        peak_linear_bytes: peakBytes,
        wall_ms: wallMs,
        rc,
        proof_bytes: proofBytes,
        sha256,
      });
    }
  } catch (err) {
    self.postMessage({ error: String(err && err.stack ? err.stack : err) });
  }
};
