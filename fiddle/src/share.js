/**
 * Zero-backend URL hash sharing for E5X Fiddle.
 *
 * Encodes source snippets into `#code=<deflate-raw+base64url>` when
 * `CompressionStream` shrinks the payload, falling back to `#raw=<base64url>`
 * for very short snippets or browsers without `CompressionStream`.
 */

function bytesToBase64Url(bytes) {
  const chunkSize = 0x8000;
  let binary = '';
  for (let i = 0; i < bytes.length; i += chunkSize) {
    binary += String.fromCharCode(...bytes.subarray(i, i + chunkSize));
  }
  return btoa(binary).replace(/\+/g, '-').replace(/\//g, '_').replace(/=+$/, '');
}

function base64UrlToBytes(encoded) {
  const padded = encoded.replace(/-/g, '+').replace(/_/g, '/');
  const padLen = (4 - (padded.length % 4)) % 4;
  const binary = atob(padded + '='.repeat(padLen));
  const bytes = new Uint8Array(binary.length);
  for (let i = 0; i < binary.length; i++) {
    bytes[i] = binary.charCodeAt(i);
  }
  return bytes;
}

async function deflateBytes(bytes) {
  const stream = new Blob([bytes]).stream().pipeThrough(new CompressionStream('deflate-raw'));
  const buffer = await new Response(stream).arrayBuffer();
  return new Uint8Array(buffer);
}

const MAX_INFLATED_BYTES = 512 * 1024;

async function inflateBytes(bytes) {
  const stream = new Blob([bytes]).stream().pipeThrough(new DecompressionStream('deflate-raw'));
  const reader = stream.getReader();
  const chunks = [];
  let total = 0;
  try {
    while (true) {
      const { value, done } = await reader.read();
      if (done) break;
      total += value.byteLength;
      if (total > MAX_INFLATED_BYTES) {
        await reader.cancel();
        throw new RangeError('Shared snippet exceeds maximum decoded size.');
      }
      chunks.push(value);
    }
  } finally {
    reader.releaseLock();
  }
  const out = new Uint8Array(total);
  let offset = 0;
  for (const chunk of chunks) {
    out.set(chunk, offset);
    offset += chunk.byteLength;
  }
  return out;
}

/**
 * Encode E5X source code into a URL hash string (including leading `#`).
 *
 * @param {string} source
 * @returns {Promise<string>}
 */
export async function encodeSourceToHash(source) {
  const rawBytes = new TextEncoder().encode(source);
  const rawEncoded = bytesToBase64Url(rawBytes);

  if (typeof CompressionStream === 'function' && typeof Blob === 'function' && typeof Response === 'function') {
    try {
      const compressed = await deflateBytes(rawBytes);
      const compressedEncoded = bytesToBase64Url(compressed);
      if (compressedEncoded.length < rawEncoded.length) {
        return `#code=${compressedEncoded}`;
      }
    } catch {
      // Fall back to uncompressed UTF-8 encoding.
    }
  }
  return `#raw=${rawEncoded}`;
}

/**
 * Decode E5X source code from a URL hash string (with or without leading `#`).
 * Returns `null` if the hash does not contain a fiddle payload or is invalid.
 *
 * @param {string} hash
 * @returns {Promise<string | null>}
 */
export async function decodeSourceFromHash(hash) {
  if (!hash) return null;
  const cleaned = hash.startsWith('#') ? hash.slice(1) : hash;
  if (!cleaned) return null;

  try {
    if (cleaned.startsWith('code=')) {
      const payload = cleaned.slice(5);
      if (!payload || typeof DecompressionStream !== 'function') return null;
      const bytes = await inflateBytes(base64UrlToBytes(payload));
      return new TextDecoder().decode(bytes);
    }
    if (cleaned.startsWith('raw=')) {
      const payload = cleaned.slice(4);
      if (!payload) return '';
      return new TextDecoder().decode(base64UrlToBytes(payload));
    }
  } catch {
    return null;
  }
  return null;
}
