/* All k-ary de Bruijn sequences of order n, and the histogram of their
 * discrepancy
 *     max |s|_a - |s|_c  over the cyclic factors s and the symbols a, c.
 * Each cyclic sequence is counted once, as the rotation that starts with
 * n zeros. The search appends one symbol at a time and never repeats a
 * window.
 *
 *     cc -O2 -o enumerate enumerate.c
 *     ./enumerate 2 6        67108864 sequences, about a minute
 *     ./enumerate 5 2        995328000 sequences, about five minutes
 *
 * All symbols are equally frequent in a de Bruijn sequence, so for one
 * pair of symbols the largest value over the cyclic factors is the range
 * of the running sums of the pair.
 *
 * The program prints the histogram and compares it with nothing.
 * Counter overflow is not checked. Use cases whose number of sequences
 * fits in 64 bits; the cases of the paper do.
 */
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum { MAX_LEN = 1024 };

static unsigned k, n, len;
static uint8_t seq[MAX_LEN];
static uint8_t used[MAX_LEN];
static uint64_t hist[MAX_LEN + 1];
static uint64_t total;
static unsigned least = MAX_LEN + 1, most;
static uint8_t least_seq[MAX_LEN], most_seq[MAX_LEN];

static unsigned
discrepancy (void)
{
	unsigned worst = 0;
	for (unsigned a = 0; a < k; ++a) {
		for (unsigned c = a + 1; c < k; ++c) {
			int h = 0, lo = 0, hi = 0;
			for (unsigned i = 0; i < len; ++i) {
				h += (seq[i] == a) - (seq[i] == c);
				if (h < lo)
					lo = h;
				if (h > hi)
					hi = h;
			}
			if ((unsigned)(hi - lo) > worst)
				worst = (unsigned)(hi - lo);
		}
	}
	return worst;
}

static void
extend (unsigned pos, unsigned window)
{
	if (pos == len) {
		/* The n - 1 windows that wrap around must be new as well. */
		unsigned fresh[16];
		unsigned count = 0;
		unsigned w = window;
		int ok = 1;
		for (unsigned i = 0; i + 1 < n; ++i) {
			w = (w * k + seq[i]) % len;
			if (used[w]) {
				ok = 0;
				break;
			}
			used[w] = 1;
			fresh[count++] = w;
		}
		while (count)
			used[fresh[--count]] = 0;
		if (!ok)
			return;
		unsigned const d = discrepancy();
		++hist[d];
		++total;
		if (d < least) {
			least = d;
			memcpy(least_seq, seq, len);
		}
		if (d > most) {
			most = d;
			memcpy(most_seq, seq, len);
		}
		return;
	}
	for (unsigned x = 0; x < k; ++x) {
		unsigned const w = (window * k + x) % len;
		if (used[w])
			continue;
		used[w] = 1;
		seq[pos] = (uint8_t)x;
		extend(pos + 1, w);
		used[w] = 0;
	}
}

static void
print (char const *name, uint8_t const *s)
{
	printf("  %s: ", name);
	for (unsigned i = 0; i < len; ++i)
		putchar("0123456789abcdefghijklmnopqrstuvwxyz"[s[i]]);
	putchar('\n');
}

int
main (int argc, char **argv)
{
	if (argc != 3)
		return 2;
	k = (unsigned)atoi(argv[1]);
	n = (unsigned)atoi(argv[2]);
	if (k < 2 || k > 36 || n < 1 || n > 16)
		return 2;
	uint64_t words = 1;
	for (unsigned i = 0; i < n; ++i) {
		words *= k;
		if (words > MAX_LEN)
			return 2;
	}
	len = (unsigned)words;
	used[0] = 1;
	extend(n, 0);
	printf("k=%u n=%u: %" PRIu64 " sequences; discrepancy -> count:", k, n, total);
	for (unsigned d = 0; d <= MAX_LEN; ++d)
		if (hist[d])
			printf(" %u:%" PRIu64, d, hist[d]);
	putchar('\n');
	print("a sequence with the least discrepancy", least_seq);
	print("a sequence with the largest discrepancy", most_seq);
	return 0;
}
