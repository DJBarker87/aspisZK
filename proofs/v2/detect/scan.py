"""Synthetic local inbox and PIN-5 envelope costs. No file or network inputs."""
import ctypes as c
import hashlib
import hmac
import os
from pathlib import Path
import random
import statistics
import struct
import sys
from time import perf_counter

import cryptography
from cryptography.exceptions import InvalidTag
from cryptography.hazmat.primitives.asymmetric.x25519 import X25519PrivateKey, X25519PublicKey
from cryptography.hazmat.primitives.ciphers.aead import ChaCha20Poly1305

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from f5w24_statement import P, py_permute_24


def commitment(body):
    owner_value_asset_salt = list(struct.unpack("<22I", body[8:]))
    words = owner_value_asset_salt[:10] + owner_value_asset_salt[12:] + owner_value_asset_salt[10:12]
    st = py_permute_24(words[:14] + [0x41530003, 22] + [0]*8)
    for i, v in enumerate(words[14:]):
        st[i] = (st[i] + v) % P
    return struct.pack("<10I", *py_permute_24(st)[:10])


# Only synthetic KEM keys in memory. EVP supplies ML-KEM-768, cryptography X25519.
lib = c.CDLL(sys.argv[1])
ptr, size = c.c_void_p, c.c_size_t
length = c.POINTER(size)


def bind(name, result, *args):
    fn = getattr(lib, name)
    fn.argtypes, fn.restype = args, result
    return fn


version = bind("OpenSSL_version", c.c_char_p, c.c_int)
new = bind("EVP_PKEY_CTX_new_from_name", ptr, ptr, c.c_char_p, ptr)
init = bind("EVP_PKEY_keygen_init", c.c_int, ptr)
generate = bind("EVP_PKEY_generate", c.c_int, ptr, c.POINTER(ptr))
context = bind("EVP_PKEY_CTX_new_from_pkey", ptr, ptr, ptr, ptr)
enc_init = bind("EVP_PKEY_encapsulate_init", c.c_int, ptr, ptr)
dec_init = bind("EVP_PKEY_decapsulate_init", c.c_int, ptr, ptr)
enc = bind("EVP_PKEY_encapsulate", c.c_int, ptr, ptr, length, ptr, length)
dec = bind("EVP_PKEY_decapsulate", c.c_int, ptr, ptr, length, ptr, size)
free_ctx = bind("EVP_PKEY_CTX_free", None, ptr)
free_key = bind("EVP_PKEY_free", None, ptr)


def combine(m, x, ephemeral, public):
    return hashlib.sha3_256(m + x + ephemeral + public + bytes.fromhex("5c2e2f2f5e5c")).digest()


class Endpoint:
    def __init__(self):
        gen = new(None, b"ML-KEM-768", None)
        self.key = ptr()
        assert gen and init(gen) == 1 and generate(gen, c.byref(self.key)) == 1
        free_ctx(gen)
        self.sender = context(None, self.key, None)
        self.receiver = context(None, self.key, None)
        assert self.sender and enc_init(self.sender, None) == 1
        assert self.receiver and dec_init(self.receiver, None) == 1
        self.sk = X25519PrivateKey.generate()
        self.pk = self.sk.public_key().public_bytes_raw()

    def encapsulate(self):
        ct, m = c.create_string_buffer(1088), c.create_string_buffer(32)
        n, k = size(1088), size(32)
        assert enc(self.sender, ct, c.byref(n), m, c.byref(k)) == 1
        assert (n.value, k.value) == (1088, 32)
        ephemeral = X25519PrivateKey.generate()
        e = ephemeral.public_key().public_bytes_raw()
        return ct.raw + e, combine(m.raw, ephemeral.exchange(self.sk.public_key()), e, self.pk)

    def decapsulate(self, ct):
        m, k = c.create_string_buffer(32), size(32)
        assert len(ct) == 1120 and dec(self.receiver, m, c.byref(k), ct[:1088], 1088) == 1
        e = ct[1088:]
        return combine(m.raw, self.sk.exchange(X25519PublicKey.from_public_bytes(e)), e, self.pk)

    def close(self):
        free_ctx(self.sender)
        free_ctx(self.receiver)
        free_key(self.key)


HEADER = b"ASNE" + bytes.fromhex("0201647a0001000300700000")
FORMAT = b"ASPPOOL1" + bytes([2, 2, 1, 3, 1, 20, 8, 1, 1, 2, 2, 1, 1]) + bytes(11)
POOL_DOMAIN = bytes(64)
REC = b"aspis:pq-notes:v2:w24:recipient"
NOTICE = b"aspis:v2:notice:1"


def params(shared, ct, ctx, notice):
    if notice:
        salt_input, info, aad = NOTICE + ctx + ct, NOTICE + b":aead", NOTICE + ctx + ct
    else:
        salt_input, info = REC + b"-kdf-salt" + ctx + ct, REC + b":aead-key-nonce"
        aad = HEADER + ct + ctx
    prk = hmac.digest(hashlib.sha256(salt_input).digest(), shared, "sha256")
    key = hmac.digest(prk, info + b"\x01", "sha256")
    nonce = hmac.digest(prk, key + info + b"\x02", "sha256")[:12]
    return ChaCha20Poly1305(key), nonce, aad


def seal(endpoint, ctx, payload, notice):
    ct, shared = endpoint.encapsulate()
    cipher, nonce, aad = params(shared, ct, ctx, notice)
    return ct + cipher.encrypt(nonce, payload, aad)


def read(endpoint, ctx, packet, notice):
    ct = packet[:1120]
    cipher, nonce, aad = params(endpoint.decapsulate(ct), ct, ctx, notice)
    try:
        return cipher.decrypt(nonce, packet[1120:], aad)
    except InvalidTag:
        return None


def timed(label, fn, expected):
    durations = []
    for _ in range(3):
        before = perf_counter()
        result = fn()
        durations.append(perf_counter() - before)
        assert result == expected
    print(label, "seconds", [round(d, 6) for d in durations],
          "median", round(statistics.median(durations), 6))


def main():
    print(sys.version.split()[0], cryptography.__version__, version(0).decode())
    recipient, stranger, inbox = Endpoint(), Endpoint(), Endpoint()
    rng = random.Random(28)
    # Fixed-size, canonical synthetic commitments. No ledger, hashes or network in the loop.
    rows = [struct.pack("<10I", i, *[rng.randrange(2**31-1) for _ in range(9)])
            for i in range(1_000_000)]
    indices = list(range(177, len(rows), 1000))
    bodies = [b"ASPN\x02\x18\0\0" + bytes(40) + struct.pack("<II", 20, 1) + rows[i] for i in indices]
    for i, body in zip(indices, bodies):
        rows[i] = commitment(body)
    contexts = [b"ASNC\x02\x18\0\0" + FORMAT + POOL_DOMAIN + struct.pack("<Q", 2*i) + rows[i]
                for i in indices]
    packets = [seal(recipient, ctx, body, False) for ctx, body in zip(contexts, bodies)]
    handles = [POOL_DOMAIN + os.urandom(32) for _ in indices]
    notices = [seal(inbox, h, rows[i], True) for i, h in zip(indices, handles)]
    assert len(packets[0]) + len(HEADER) == 1248 and len(notices[0]) == 1176
    assert read(inbox, handles[1], notices[0], True) is None
    assert read(recipient, contexts[1], packets[0], False) is None
    assert read(inbox, handles[0], notices[0][:-1] + bytes([notices[0][-1] ^ 1]), True) is None

    def decrypt_notices():
        return {read(inbox, h, packet, True) for h, packet in zip(handles, notices)}

    assert commitment(read(recipient, contexts[0], packets[0], False)) == rows[177]
    assert commitment(read(recipient, contexts[0], packets[0], False)) != rows[1177]
    # Include fresh hashing for each lookup, with no cache of Python bytes hashes.
    stream = b"".join(b"".join(rows[i:i+10000]) for i in range(0, len(rows), 10000))

    def decrypt_hits():
        return sum(read(recipient, ctx, packet, False) == body
                   for ctx, packet, body in zip(contexts, packets, bodies))

    def lookup(wanted):
        return [i//40 for i in range(0, len(stream), 40) if stream[i:i+40] in wanted]

    targets = {rows[i] for i in indices}
    assert lookup(targets - {rows[177]}) == indices[1:]
    assert lookup(targets | {bytes(40)}) == indices
    assert lookup({rows[177], rows[177]}) == [177]
    timed("1000 notices", decrypt_notices, targets)
    timed("1000000 lookups", lambda: lookup(targets), indices)
    timed("1000 note opens", decrypt_hits, 1000)
    timed("4000 misses", lambda: sum(read(stranger, ctx, packet, False) is None
          for _ in range(4) for ctx, packet in zip(contexts, packets)), 4000)
    for endpoint in (recipient, stranger, inbox):
        endpoint.close()


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled")
    main()
