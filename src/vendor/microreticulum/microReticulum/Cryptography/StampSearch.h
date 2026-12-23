#pragma once

#include <stddef.h>
#include <stdint.h>
#include <string.h>

// The inner loop of the detached stamp search. A stamp of cost 25 takes 2^25
// digests on average, so the loop allocates nothing and hashes only the last
// block, which holds the stamp; the blocks before it never change. Only the
// starting stamp needs to be random: SHA-256 makes consecutive candidates
// independent.

namespace RNS { namespace Cryptography { namespace StampSearch {

	constexpr size_t BLOCK = 64;

	// Longest end of a message that fits one block with its padding
	constexpr size_t MAX_TAIL = 55;

	// Whether the stamp falls entirely in the last block of the message
	inline bool searchable(size_t workblock_size, size_t stamp_size) {
		return stamp_size > 0 && workblock_size % BLOCK + stamp_size <= MAX_TAIL;
	}

	inline uint32_t rotr(uint32_t x, unsigned n) { return (x >> n) | (x << (32 - n)); }

	inline void compress(const uint32_t H[8], const uint32_t block[16], uint32_t out[8]) {
		static const uint32_t K[64] = {
			0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
			0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
			0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
			0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
			0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
			0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
			0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
			0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2,
		};
		uint32_t w[16];
		memcpy(w, block, sizeof(w));
		uint32_t a = H[0], b = H[1], c = H[2], d = H[3], e = H[4], f = H[5], g = H[6], h = H[7];
		for (unsigned i = 0; i < 64; ++i) {
			if (i >= 16) {
				const uint32_t x = w[(i + 1) & 15], y = w[(i + 14) & 15];
				w[i & 15] += (rotr(x, 7) ^ rotr(x, 18) ^ (x >> 3)) + w[(i + 9) & 15] +
					(rotr(y, 17) ^ rotr(y, 19) ^ (y >> 10));
			}
			const uint32_t t1 = h + (rotr(e, 6) ^ rotr(e, 11) ^ rotr(e, 25)) + (g ^ (e & (f ^ g))) + K[i] + w[i & 15];
			const uint32_t t2 = (rotr(a, 2) ^ rotr(a, 13) ^ rotr(a, 22)) + ((a & b) | (c & (a | b)));
			h = g; g = f; f = e; e = d + t1; d = c; c = b; b = a; a = t1 + t2;
		}
		out[0] = H[0] + a; out[1] = H[1] + b; out[2] = H[2] + c; out[3] = H[3] + d;
		out[4] = H[4] + e; out[5] = H[5] + f; out[6] = H[6] + g; out[7] = H[7] + h;
	}

	// Searches from the given stamp, counting up in its last bytes, until a
	// digest does not exceed target (32 bytes, big-endian) or should_stop()
	// is true, asked every `interval` rounds. Returns whether stamp is valid.
	// The sizes must be searchable().
	template <typename Stop>
	bool search(const uint8_t* workblock, size_t workblock_size, uint8_t* stamp, size_t stamp_size,
			const uint8_t* target, uint32_t interval, Stop&& should_stop, uint32_t& rounds) {
		auto load = [](const uint8_t* p) {
			return ((uint32_t)p[0] << 24) | ((uint32_t)p[1] << 16) | ((uint32_t)p[2] << 8) | p[3];
		};
		uint32_t state[8] = {
			0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19,
		};
		uint32_t block[16], limit[8], digest[8];
		const uint64_t bits = (uint64_t)(workblock_size + stamp_size) * 8;
		for (; workblock_size >= BLOCK; workblock += BLOCK, workblock_size -= BLOCK) {
			for (size_t i = 0; i < 16; ++i) block[i] = load(workblock + 4 * i);
			compress(state, block, digest);
			memcpy(state, digest, sizeof(state));
		}

		const size_t size = workblock_size + stamp_size;
		uint8_t message[BLOCK] = {0};
		if (workblock_size > 0) memcpy(message, workblock, workblock_size);
		memcpy(message + workblock_size, stamp, stamp_size);
		message[size] = 0x80;
		for (size_t i = 0; i < 8; ++i) message[BLOCK - 1 - i] = (uint8_t)(bits >> (8 * i));
		for (size_t i = 0; i < 16; ++i) block[i] = load(message + 4 * i);
		for (size_t i = 0; i < 8; ++i) limit[i] = load(target + 4 * i);

		uint32_t since_check = 0;
		while (true) {
			compress(state, block, digest);
			size_t i = 0;
			while (i < 7 && digest[i] == limit[i]) ++i;
			if (digest[i] <= limit[i]) {
				memcpy(stamp, message + workblock_size, stamp_size);
				return true;
			}
			++rounds;
			for (size_t at = size; at-- > workblock_size;) {
				++message[at];
				block[at / 4] = load(message + (at & ~(size_t)3));
				if (message[at] != 0) break;
			}
			if (++since_check >= interval) {
				since_check = 0;
				if (should_stop()) return false;
			}
		}
	}

} } }
