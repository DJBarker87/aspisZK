#!/usr/bin/env python3
"""Loopback keep-alive forwarder for the relayer's JSON-RPC calls. Tool code, nothing proved.

The relayer spawns one `curl` per RPC call, and each call to the remote HTTPS endpoint paid a new TCP + TLS handshake
(about 0.2-0.3 s of a 0.3-0.4 s call, measured from the build host). This forwarder listens on 127.0.0.1 only, accepts
plain HTTP POSTs from the relayer, and forwards each body unchanged over persistent HTTPS connections (a shared
pool) to the endpoint in the file named on the command line. Bodies and responses are passed through unchanged, so
the forwarder changes no request, commitment level or result. It logs nothing (the endpoint carries a provider key).
Usage: rpc_forwarder.py RPC_URL_FILE PORT
"""
import http.client, http.server, pathlib, queue, sys, urllib.parse

URL = urllib.parse.urlsplit(pathlib.Path(sys.argv[1]).read_text().strip())
assert URL.scheme == 'https'
PATH = (URL.path or '/') + (('?' + URL.query) if URL.query else '')
# Idle persistent connections, shared by all handler threads (the HTTP server starts a thread per incoming connection,
# and curl opens a new incoming connection per call, so a per-thread connection would never be reused).
pool = queue.LifoQueue()

def new_connection():
    return http.client.HTTPSConnection(URL.hostname, URL.port or 443, timeout=60)

def forward(body):
    for attempt in range(2):
        try:
            c = pool.get_nowait() if attempt == 0 else new_connection()
        except queue.Empty:
            c = new_connection()
        try:
            c.request('POST', PATH, body, {'Content-Type': 'application/json', 'Content-Length': str(len(body))})
            r = c.getresponse()
            out = r.status, r.read()
            if not r.will_close:
                pool.put(c)
            return out
        except (http.client.HTTPException, OSError):
            # A kept-alive connection the server closed: reconnect once. JSON-RPC calls here are reads, simulations or
            # sendTransaction of an already signed transaction (resending the same bytes is harmless).
            c.close()
            if attempt == 1:
                raise

class H(http.server.BaseHTTPRequestHandler):
    protocol_version = 'HTTP/1.1'
    def log_message(self, *a): pass
    def do_POST(self):
        try:
            n = int(self.headers.get('Content-Length', '0'))
            if n > 1 << 20 or self.headers.get('Transfer-Encoding'):
                raise ValueError('body')
            status, out = forward(self.rfile.read(n))
        except Exception:
            status, out = 502, b'{"error":"upstream"}'
        self.send_response(status)
        self.send_header('Content-Type', 'application/json')
        self.send_header('Content-Length', str(len(out)))
        self.end_headers()
        self.wfile.write(out)

http.server.ThreadingHTTPServer(('127.0.0.1', int(sys.argv[2])), H).serve_forever()
