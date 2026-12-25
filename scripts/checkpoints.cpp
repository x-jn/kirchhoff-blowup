// Produce proposals for integer comparisons in the proof checker.
#define KIRCHHOFF_WITNESS
#include "../regression/alt/rederive.cpp"

static void record(const State& a, bool full, int k) {
    cout << (full ? 1 : 0) << ' ' << k;
    auto emit = [](const B& b) { cout << ' ' << b.m << ' ' << b.r; };
    for (int j = 0; j < (full ? 8 : 2); ++j) emit(a.q[j]);
    for (int j = 0; j < (full ? 8 : 2); ++j) emit(a.d[j]);
    if (full) for (const B& b : a.integ) emit(b);
    cout << '\n';
}

int main() {
    Input row;
    while (cin >> row[0]) {
        for (int j = 1; j < 7; ++j) test(bool(cin >> row[j]));
        for (bool full : {false, true}) {
            State a = initial(row, full);
            const B dt = coord(row[2]) / steps;
            for (int k = 1; k <= steps; ++k) {
                advance(a, dt, full, longFlight);
                if (k % (full ? 8 : 16) == 0) record(a, full, k);
            }
            const Z rad = a.d[0].size() * 4 + 2;
            const B x = inflate(a.q[0], rad);
            const B y = inflate(a.q[1], 4 * rad);
            const B slope = (0 - x) * (beta + x*x + y*y);
            advance(a, (0 - a.d[0]) * recip(slope), full);
            record(a, full, steps + 1);
        }
    }
    test(cin.eof());
}
