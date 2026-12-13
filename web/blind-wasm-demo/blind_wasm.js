'use strict';

/**
 * Zero-dependency ES2020 linear-memory bridge for `blind-wasm` (`cdylib`).
 * Works offline with `WebAssembly.instantiateStreaming`, `fetch` fallback, or raw bytes.
 */
class BlindWasm {
  constructor(instance) {
    const exp = instance.exports;
    if (
      !exp ||
      !(exp.memory instanceof WebAssembly.Memory) ||
      typeof exp.blind_wasm_alloc !== 'function' ||
      typeof exp.blind_wasm_dealloc !== 'function' ||
      typeof exp.blind_wasm_dispatch !== 'function'
    ) {
      throw new Error('Invalid blind-wasm module: missing linear-memory ABI exports');
    }
    this._exports = exp;
    this._encoder = new TextEncoder();
    this._decoder = new TextDecoder('utf-8');
  }

  /**
   * Load and instantiate `blind_wasm.wasm` via `instantiateStreaming` with `fetch` fallback.
   * @param {string} url
   * @returns {Promise<BlindWasm>}
   */
  static async load(url = './blind_wasm.wasm') {
    const imports = {};
    if (typeof WebAssembly.instantiateStreaming === 'function') {
      try {
        const res = await fetch(url);
        if (!res.ok) {
          throw new Error(`Failed to fetch ${url} (HTTP ${res.status})`);
        }
        const { instance } = await WebAssembly.instantiateStreaming(res, imports);
        return new BlindWasm(instance);
      } catch (_streamErr) {
        // Fall back to ArrayBuffer instantiation (e.g. non-wasm MIME type).
      }
    }
    const res = await fetch(url);
    if (!res.ok) {
      throw new Error(`Failed to fetch ${url} (HTTP ${res.status})`);
    }
    const bytes = await res.arrayBuffer();
    return BlindWasm.fromBytes(bytes);
  }

  /**
   * Instantiate directly from an ArrayBuffer or Uint8Array (offline file picker).
   * @param {ArrayBuffer | Uint8Array} bytes
   * @returns {Promise<BlindWasm>}
   */
  static async fromBytes(bytes) {
    const { instance } = await WebAssembly.instantiate(bytes, {});
    return new BlindWasm(instance);
  }

  /** @returns {string} */
  version() {
    const ptr = this._exports.blind_wasm_version_ptr();
    const len = this._exports.blind_wasm_version_len();
    const view = new Uint8Array(this._exports.memory.buffer, ptr >>> 0, len >>> 0);
    return this._decoder.decode(view);
  }

  /**
   * Invoke a `blind-wasm` JSON action and return the parsed `report` object.
   * @param {string} action
   * @param {Record<string, unknown>} [params]
   * @returns {unknown}
   */
  call(action, params = {}) {
    const payload = JSON.stringify({ action, ...params });
    const reqBytes = this._encoder.encode(payload);
    const reqLen = reqBytes.length;
    const reqPtr = this._exports.blind_wasm_alloc(reqLen) >>> 0;
    if (reqLen > 0 && reqPtr === 0) {
      throw new Error('blind_wasm_alloc returned null pointer');
    }

    let packed = 0n;
    try {
      if (reqLen > 0) {
        new Uint8Array(this._exports.memory.buffer, reqPtr, reqLen).set(reqBytes);
      }
      packed = this._exports.blind_wasm_dispatch(reqPtr, reqLen);
    } finally {
      if (reqLen > 0) {
        this._exports.blind_wasm_dealloc(reqPtr, reqLen);
      }
    }

    const outPtr = Number((packed >> 32n) & 0xffffffffn) >>> 0;
    const outLen = Number(packed & 0xffffffffn) >>> 0;
    if (outLen === 0) {
      throw new Error('blind_wasm_dispatch returned empty response');
    }

    let raw = '';
    try {
      const slice = new Uint8Array(this._exports.memory.buffer, outPtr, outLen);
      raw = this._decoder.decode(slice);
    } finally {
      this._exports.blind_wasm_dealloc(outPtr, outLen);
    }

    const parsed = JSON.parse(raw);
    if (!parsed || parsed.ok !== true) {
      throw new Error((parsed && parsed.error) || 'blind-wasm call failed');
    }
    return parsed.report;
  }

  /** Convenience helper for checking module health and supported actions. */
  health() {
    return this.call('health');
  }
}

if (typeof globalThis !== 'undefined') {
  globalThis.BlindWasm = BlindWasm;
}
if (typeof module !== 'undefined' && module.exports) {
  module.exports = { BlindWasm };
}
