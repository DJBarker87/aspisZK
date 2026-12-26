// Every poll requests the same public page. No query string, credentials or referrer.
const options = () => ({
  cache: 'no-store', credentials: 'omit', redirect: 'error', referrerPolicy: 'no-referrer',
  signal: AbortSignal.timeout(10000),
});

export async function broadcast(base, packet) {
  try {
    const response = await fetch(base + '/notices/v1', {
      ...options(), method: 'POST', body: packet,
      headers: {'Content-Type': 'application/octet-stream'},
    });
    return response.status === 200;
  } catch {
    return false;
  }
}

// A missing or oversized response selects a full scan.
export async function mailboxPage(base) {
  try {
    const response = await fetch(base + '/notices/v1', options());
    if (response.status !== 200) return '';
    const reader = response.body.getReader();
    const page = new Uint8Array(37656);
    let used = 0;
    for (;;) {
      const {done, value} = await reader.read();
      if (done) break;
      if (used + value.length > page.length) {
        await reader.cancel();
        return '';
      }
      page.set(value, used);
      used += value.length;
    }
    return used === page.length ? btoa(String.fromCharCode(...page)) : '';
  } catch {
    return '';
  }
}
