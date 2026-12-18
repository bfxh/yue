"""Run from any directory: python verify.py [M1|M2|M3|M4|CERT|ROUND|RATE|B64|CENTER|TRACE|WIDE|DESIGN]. No pip packages."""
import cmath
import math
import os
import re
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
S = 1 << 30
PI = math.pi
TOL = 2e-12  # double precision comparison only, never a certified interval
CASES = [(1, 2, 32), (3, 5, 32), (2, 1, 16), (6, 8, 17), (5, 2, 1), (1, 9, 128)]


def compile_probe(tmp):
    # Only the offline driver is added. In particular the table is read from
    # Resampler, not recreated by a second quantizer posing as the Rust result.
    subprocess.run(["cargo", "build", "-q", "--locked", "-p", "yue-core",
                    "--target-dir", str(tmp)], cwd=ROOT, check=True)
    source = (ROOT / "crates/yue-resample/src/lib.rs").read_text(encoding="utf-8")
    path = tmp / "probe.rs"
    path.write_text(source + "\n" + (HERE / "probe.rs").read_text(encoding="utf-8"),
                    encoding="utf-8")
    # lib.rs declares `mod cert;`, so the probe crate root needs its sibling.
    (tmp / "cert.rs").write_text(
        (ROOT / "crates/yue-resample/src/cert.rs").read_text(encoding="utf-8"),
        encoding="utf-8")
    exe = tmp / ("probe.exe" if os.name == "nt" else "probe")
    core = tmp / "debug/libyue_core.rlib"
    subprocess.run(["rustc", "--edition=2021", str(path), "--extern",
                    f"yue_core={core}", "-o", str(exe)], cwd=ROOT, check=True)
    return exe


def read_case(exe, case, xs):
    result = subprocess.run([str(exe), *map(str, case)], check=True, text=True,
                            input=" ".join(map(str, xs)), capture_output=True)
    rows = iter(result.stdout.splitlines())
    u, d, k = map(int, next(rows).split())
    tables = []
    for phase in range(u):
        gen, q = [], []
        for _ in range(2*k+1):
            p, w, raw, value = next(rows).split()
            gen.append((float(p), float(w), float(raw)))
            q.append(int(value))
        tables.append((gen, q))
    body = int(next(rows))
    ys = list(map(int, rows))
    assert body == (max(len(xs)-k, 0)*u+d-1)//d
    assert len(ys) == (len(xs)*u+d-1)//d
    return u, d, k, tables, ys


def win(t):
    return 0 if abs(t) >= 1 else 0.42 + 0.5*math.cos(PI*t) + 0.08*math.cos(2*PI*t)


def design(k, a, beta):
    x = [m-a for m in range(-k, k+1)]
    rect = [beta if t == 0 else math.sin(PI*beta*t)/(PI*t) for t in x]
    w = [win(t/(k+1)) for t in x]
    return x, rect, w, [p*b for p, b in zip(rect, w)]


def response(x, h, v):
    z = [c*cmath.exp(1j*v*t) for c, t in zip(h, x)]
    return sum(z), sum(1j*t*y for t, y in zip(x, z))


def envelope(x, h, b, v, r):
    assert max(map(abs, x))*r <= 1
    hv, dv = response(x, h, v)
    m2 = math.fsum(abs(c)*t*t for t, c in zip(x, h))
    return abs(hv-b) + r*abs(dv) + r*r*m2


def m1(exe):
    for k0 in (1, 8, 32, 128):
        for beta0 in (0.125, 0.5, 1.0):
            ts, taps, _, _ = design(k0, 0, beta0)
            c = PI*beta0
            for i in range(-128, 129):
                omega = i*PI/128
                if abs(omega) == c:
                    continue
                gap = abs(c-abs(omega))
                rate = 2/((2*k0+1)*PI)*(1/math.sin((c+abs(omega))/2) + 1/math.sin(gap/2))
                assert abs(response(ts, taps, omega)[0]-int(abs(omega) < c)) <= rate+TOL
    # Rectangular is not the shipped design. Charge the actual window/table
    # difference explicitly before comparing the Q31 output with the ideal tone.
    k, beta = 32, 0.5
    x, rect, _, black = design(k, 0, beta)
    for b, v in [(1, 0.27*PI), (0, 0.77*PI)]:
        r = 1/(8*(k+1))
        bound = envelope(x, rect, b, v, r)
        assert bound < 0.05
        for omega in (v-r, v, v+r):
            xs = [round(S*0.5*math.cos(omega*i)) for i in range(321)]
            _, _, _, tables, ys = read_case(exe, (1, 2, k), xs)
            q = [z/S for z in tables[0][1]]
            assert sum(abs(p-z) for p, z in zip(black, q)) < 1e-4
            gap = sum(abs(p-z) for p, z in zip(rect, q))
            assert abs(response(x, rect, omega)[0]-b) <= bound+TOL
            assert abs(response(x, q, omega)[0]-b) <= bound+gap+TOL
            for n in range(k//2, (len(xs)-k+1)//2):
                diff = abs(ys[n]/S - b*0.5*math.cos(omega*2*n))
                assert diff <= (bound+gap)/2 + (1+sum(map(abs, q)))/(2*S)+TOL
        print(f"M1 target={b} rectangular cell E={bound:.9g}")


def m2(exe):
    k, beta, a = 32, 0.5, 0.0
    xs = [S if i == k else 0 for i in range(2*k+1)]
    _, _, _, tables, ys = read_case(exe, (1, 2, k), xs)
    x, rect, w, h = design(k, a, beta)
    gen, q = tables[0]
    for i, (_, rust_w, _) in enumerate(gen):
        assert abs(w[i]-rust_w) < TOL
        assert -TOL <= w[i] <= 1+TOL
        t = x[i]/(k+1)
        deriv = -PI*math.sin(PI*t)/2 - 4*PI*math.sin(2*PI*t)/25
        assert abs(deriv) <= 33*PI/50
        assert abs(deriv - (win(t+1e-6)-win(t-1e-6))/2e-6) < 1e-8
    assert ys == [q[2*k-2*n] for n in range(k+1)]
    s = PI/(k+1)
    tab = [z/S for z in q]
    diff = sum(abs(p-z) for p, z in zip(h, tab))
    assert diff < 1e-4
    # Equal cells cover each band, not the transition. Rounded estimates of
    # the analytic expression are diagnostics, not directed-rounding proofs.
    for b, lo, hi in [(1, 0, 0.37*PI), (0, 0.63*PI, PI)]:
        count = 512
        r = (hi-lo)/(2*count)
        worst = 0.0
        for i in range(count):
            v = lo+(2*i+1)*r
            bound = envelope(x, h, b, v, r)
            worst = max(worst, bound)
            for omega in (v-r, v, v+r):
                z, dz = response(x, h, omega)
                shift = sum(weight*response(x, rect, omega+j*s)[0] for j, weight in
                            [(-2, .04), (-1, .25), (0, .42), (1, .25), (2, .04)])
                assert abs(z-shift) < TOL
                assert abs(z-b) <= bound+TOL
                if b == 1:
                    m2_abs = sum(abs(c)*t*t for c, t in zip(h, x))
                    cell_slope = (abs(response(x, h, v)[1])+2*r*m2_abs)/(1-bound)
                    assert abs((dz/z).imag) <= cell_slope+TOL
                assert abs(response(x, tab, omega)[0]-b) <= bound+diff+TOL
        assert worst < 0.001
        print(f"M2 target={b} max E={worst:.9g} table L1={diff:.9g}")


def m3(exe):
    for case in CASES + [(160, 147, 16), (147, 160, 32)]:
        beta = min(1, case[0]/case[1])
        tones = [(1, 0.37*beta*PI)]
        if beta < 1:
            tones.append((0, (1+beta)*PI/2))
        for b, omega in tones:
            xs = [round(0.25*S*math.cos(omega*i)) for i in range(713)]
            u, d, k, tables, ys = read_case(exe, case, xs)
            alias = math.remainder(omega*d/u, 2*PI)
            radius = 0.02/(k+1)
            v = omega-radius/2
            ideal, actual, bounds, bridges = [], [], [], []
            for phase, (_, q) in enumerate(tables):
                x, _, _, h = design(k, phase/u, beta)
                tab = [z/S for z in q]
                ideal.append(response(x, h, omega)[0])
                actual.append(response(x, tab, omega)[0])
                bounds.append(envelope(x, h, b, v, radius))
                bridges.append(sum(abs(p-z) for p, z in zip(h, tab)))
            peak = max(bounds)
            excess = max(bridges)
            # Compare every image of the demodulated signal over its period.
            for j in range(u):
                for H, extra in ((ideal, 0), (actual, excess)):
                    bin_value = sum((H[n*d % u]-b)*cmath.exp(-2j*PI*j*n/u)
                                    for n in range(u))/u
                    assert abs(bin_value) <= peak+extra+TOL
            covered = set()
            for n, y in enumerate(ys):
                q, phase = divmod(n*d, u)
                if q < k or q+k >= len(xs):
                    continue  # steady-state theorem; M4 also checks edges
                covered.add(phase)
                carrier = cmath.exp(1j*alias*n)
                z = carrier*actual[phase]
                assert abs(z-b*carrier) <= peak+excess+TOL
                l1 = sum(map(abs, tables[phase][1]))/S
                predicted = max(-1, min(1, 0.25*z.real))
                assert abs(y/S-predicted) <= (1+l1)/(2*S)+TOL
                assert abs(y/S-b*0.25*carrier.real) <= 0.25*(peak+excess)+(1+l1)/(2*S)+TOL
            assert len(covered) == u
            print(f"M3 {u}/{d} target={b} phases={u} peak={peak:.7g} bridge={excess:.7g}")


def nearest(x):
    # Avoid adding 0.5 in binary64 when a tie is approached from below.
    n, d = x.as_integer_ratio()
    return (1 if n >= 0 else -1)*((2*abs(n)+d)//(2*d))


def m4(exe):
    # These three budgets are empirical test thresholds, not formal constants.
    ep, ew, em = 2e-12, 2e-12, 2**-52
    F = ep+(1+ep)*ew+em
    unit = 1/(2*S)
    peak_raw = peak_output = 0.0
    samples = clipped = count = 0
    for case in CASES + [(160, 147, 16), (147, 160, 32), (1, 2**32-1, 128)]:
        case_peak = case_dc = 0.0
        xs = [S, -S, S, -S, -S, S]*11 + [S]*37 + [-S]*37
        xs += [((i*7919+23)**3 % (2*S+1))-S for i in range(413)]
        u, d, k, tables, ys = read_case(exe, case, xs)
        beta = min(1, u/d)
        refs = []
        for phase, (gen, q) in enumerate(tables):
            x, rect, w, h = design(k, phase/u, beta)
            pre = []
            for j, (p, g, raw) in enumerate(gen):
                assert abs(p-rect[j]) <= ep and abs(g-w[j]) <= ew
                # Exact rational check of |raw - p*g| <= 2^-52 on the Rust floats.
                pn, pd = p.as_integer_ratio()
                gn, gd = g.as_integer_ratio()
                rn, rd = raw.as_integer_ratio()
                assert abs(rn*pd*gd-pn*gn*rd)*2**52 <= rd*pd*gd
                peak_raw = max(peak_raw, abs(raw-h[j]))
                assert abs(raw-h[j]) <= F
                z = max(-S, min(S, nearest(raw*S)))
                assert abs(z/S-h[j]) <= F+unit
                pre.append(z)
                count += 1
            center = pre[k]+S-sum(pre)
            pre[k] = max(-(2**31), min(2**31-1, center))
            assert pre == q, (case, phase, "Rust table mismatch")
            loss = abs(pre[k]-center)/S
            assert abs(1-sum(q)/S) == loss
            budget = 2*len(h)*(F+unit)+abs(1-math.fsum(h))+loss
            case_dc = max(case_dc, abs(1-math.fsum(h)))
            l1 = math.fsum(abs(c/S-b) for c, b in zip(q, h))
            assert l1 <= budget+TOL
            refs.append((h, budget))
        for n, y in enumerate(ys):
            center, phase = divmod(n*d, u)
            q = tables[phase][1]
            h, budget = refs[phase]
            s = [xs[i] if 0 <= i < len(xs) else 0 for i in range(center-k, center+k+1)]
            acc = sum(a*b for a, b in zip(q, s))
            shifted = (acc+S//2)//S
            assert 2*abs(shifted*S-acc) <= S
            assert max(-S, min(S, shifted)) == y, (case, n, "Rust output mismatch")
            ideal = math.fsum(z*t/S for z, t in zip(s, h))
            err = abs(y/S-max(-1, min(1, ideal)))
            assert err <= budget+unit+TOL
            peak_output = max(peak_output, err)
            case_peak = max(case_peak, err)
            samples += 1
            clipped += int(abs(shifted) > S)
        print(f"M4 {u}/{d} K={k} max DC bias={case_dc:.12g} max output error={case_peak:.12g}")
        if d == 2**32-1:
            assert case_dc > 0.99 and case_peak > 0.99
    assert clipped > 0
    print(f"M4 taps={count} outputs={samples} clipped={clipped} "
          f"max raw error={peak_raw:.7g} max output error={peak_output:.12g}")


def frozen_taps():
    # Read the literal used by Lean. Deliberately fail closed on a format change.
    src = (HERE / "Fir/Halfband.lean").read_text(encoding="utf-8")
    center = re.search(r"^def halfCenter : ℤ := (-?\d+)$", src, re.M)
    side = re.search(r"^def halfSide : List ℤ :=\s*\[([-0-9,\s]+)\]", src, re.M)
    assert center and side, "expected a literal Lean centre and positive half-table"
    right = [int(n) for n in side[1].split(",")]
    assert len(right) == 32
    return right[::-1] + [int(center[1])] + right


def cert(exe):
    taps = frozen_taps()
    assert sum(taps) == S and sum(map(abs, taps)) == 1817563932
    cases = [(1, 0), (1, 4500), (1, 9000), (0, 15000), (0, 18000), (0, 24000)]
    unit = 1/(2*S)
    worst = count = 0
    for b, hz in cases:
        omega = 2*PI*hz/48000
        xs = [round(S*math.cos(omega*j + 0.27)) for j in range(1025)]
        # A zero third argument asks the probe for the production default plan.
        u, d, k, tables, ys = read_case(exe, (24000, 48000, 0), xs)
        assert (u, d, k) == (1, 2, 32)
        assert tables[0][1] == taps, "Rust table changed; recertify the new integers"
        for n, y in enumerate(ys):
            q = 2*n
            samples = [xs[i] if 0 <= i < len(xs) else 0 for i in range(q-k, q+k+1)]
            acc = sum(a*c for a, c in zip(samples, taps))
            assert y == min(S, max(-S, (acc+S//2)//S))
            if k <= q < len(xs)-k:
                error = abs(y/S-b*math.cos(omega*q+0.27))
                assert error <= 1/3000 + unit*(1+1817563932/S) + TOL
                worst = max(worst, error)
                count += 1
    print(f"CERT default 48000->24000 taps={len(taps)} steady outputs={count} "
          f"max tone error={worst:.9g}")


def arithmetic(exe):
    # Exercise the smallest nonzero argument, the phase cap, both sides of
    # the cutoff branch, the removable zero and nearly boundary window positions.
    eps = 2.0**-44
    total = 0
    smallest = 1.0
    for case in [(2048, 2**32-1, 1), (2048, 2047, 2), (1, 2**32-1, 128), (3, 5, 128)]:
        u, d, k, tables, _ = read_case(exe, case, [S])
        beta = min(1, u/d)
        for phase, (gen, _) in enumerate(tables):
            x, rect, w, h = design(k, phase/u, beta)
            for j, (p, g, raw) in enumerate(gen):
                if x[j] != 0:
                    arg = abs(beta*x[j])
                    smallest = min(smallest, arg)
                    assert arg >= 1/(2**32-1)*(1-1e-12)
                assert abs(rect[j]-p) <= 7000000*eps
                assert abs(w[j]-g) <= 100*eps
                assert abs(raw-h[j]) <= 1/2500000
                total += 1
    assert smallest <= 1.000001/(2**32-1)
    print(f"ROUND taps={total} min nonzero argument={smallest:.12g}")


def frozen_bank(u):
    """Read all rows in the order actually used in the checked Lean expression."""
    name = {147: "down", 160: "up"}[u]
    src = (HERE / f"Fir/Bank{u}.lean").read_text(encoding="utf-8")
    literals = re.findall(rf"^def ({name}Row\d+) : List ℤ := \[([-0-9, ]+)\]$", src, re.M)
    listing = re.search(rf"^def {name}Bank : List \(List ℤ\) := \[([^]]+)\]", src, re.M)
    assert listing and len(literals) == u
    order = [s.strip() for s in listing[1].split(",")]
    assert order == [f"{name}Row{i}" for i in range(u)]
    by_name = {key: [int(n) for n in body.split(",")] for key, body in literals}
    return [by_name[key] for key in order]


def rate(exe):
    for u0, d0, k0, edge, ripple, slope, eps in (
            (147, 160, 32, 18000, 1/3900, 1/225, 1/80),
            (160, 147, 16, 18375, 1/1100, 1/70, 1/24)):
        freq = [0, 1000, -8000, 16000, -edge, edge]
        if u0 == 147:
            freq.extend([23625, -23800, 24000])
        block, amp, phase0 = 641, 0.875, 0.27
        angles = [2*PI*f/(300*d0) for f in freq]
        xs = [round(S*amp*math.cos(w*j+phase0)) for w in angles for j in range(block)]
        u, d, k, tables, ys = read_case(exe, (300*u0, 300*d0, 0), xs)
        assert (u, d, k) == (u0, d0, k0)
        data = frozen_bank(u)
        assert len(data) == len(tables) == u
        for p, (_, row) in enumerate(tables):
            assert data[p] == row, (u, p, "Rust and Lean coefficients differ")
            assert len(row) == 2*k+1 and sum(row) == S
        # Integer output on the entire stream, including every boundary and flush.
        for n, y in enumerate(ys):
            q, p = divmod(n*d, u)
            acc = sum(c*xs[q+j-k] for j, c in enumerate(data[p]) if 0 <= q+j-k < len(xs))
            assert max(-S, min(S, (acc+S//2)//S)) == y, (u, n, "stream mismatch")
        metrics = [0.0]*4
        count = 0
        for i, (hz, w) in enumerate(zip(freq, angles)):
            b = int(abs(hz) <= edge)
            bound = eps if b else 1/100
            alias = math.remainder(w*d/u, 2*PI)
            if not b:
                assert abs(w*d/u) > PI
            gains = []
            for p, row in enumerate(data):
                x = [j-k-p/u for j in range(2*k+1)]
                z, dz = response(x, [a/S for a in row], w)
                gains.append(z)
                assert abs(z-b) <= bound+TOL
                if b:
                    assert abs(abs(z)-1) <= ripple+TOL and abs(dz) <= slope+TOL
                    assert abs((dz/z).imag) <= slope/(1-eps)+TOL
                    metrics[0] = max(metrics[0], abs(abs(z)-1))
                    metrics[1] = max(metrics[1], abs(z-1))
                else:
                    metrics[2] = max(metrics[2], abs(z))
            for m in range(u):
                value = sum(gains[n*d % u]*cmath.exp(-2j*PI*m*n/u) for n in range(u))/u
                assert abs(value - (b if m == 0 else 0)) <= bound+TOL
                if m:
                    metrics[3] = max(metrics[3], abs(value))
            seen = set()
            for n, y in enumerate(ys):
                q, p = divmod(n*d, u)
                if q-k < block*i or q+k >= block*(i+1):
                    continue
                seen.add(p)
                carrier = amp*cmath.exp(1j*(alias*n-w*block*i+phase0))
                rounding = (1+sum(map(abs, data[p]))/S)/(2*S)
                actual = max(-1, min(1, (carrier*gains[p]).real))
                assert abs(y/S-actual) <= rounding+1e-11, (u, n, hz)
                assert abs(y/S-b*carrier.real) <= amp*bound+rounding+1e-11
                count += 1
            assert len(seen) == u
        stop = f"{metrics[2]:.7g}" if u == 147 else "n/a"
        print(f"RATE {u}/{d}: taps={sum(map(len, data))} outputs={len(ys)} steady={count} "
              f"sample ripple={metrics[0]:.7g} complex={metrics[1]:.7g} "
              f"stop={stop} noncarrier={metrics[3]:.7g}")


def binary_round(n, d=1):
    """Nearest-even finite binary64 via integers only. Return a reduced dyadic pair."""
    assert d != 0
    if not n:
        return 0, 1
    sign = -1 if (n < 0) != (d < 0) else 1
    n, d = abs(n), abs(d)
    k = n.bit_length()-d.bit_length()
    if n << max(0, -k) < d << max(0, k):
        k -= 1
    step = max(-1074, k-52)
    num, den = n << max(-step, 0), d << max(step, 0)
    q, r = divmod(num, den)
    if 2*r > den or (2*r == den and q % 2):
        q += 1
    if q == 0:
        return 0, 1
    assert step <= 971 and (step != 971 or q < 2**53), "finite inputs only"
    drop = (q & -q).bit_length()-1
    q >>= drop
    step += drop
    return sign*(q << max(step, 0)), 1 << max(-step, 0)


def add64(x, y):
    return binary_round(x[0]*y[1]+y[0]*x[1], x[1]*y[1])


def mul64(x, y):
    return binary_round(x[0]*y[0], x[1]*y[1])


def div64(x, y):
    return binary_round(x[0]*y[1], x[1]*y[0])


def neg64(x):
    return -x[0], x[1]


# Rounded binary64 literal; no host floating-point operations in the recurrence.
PI64 = (884279719003555, 281474976710656)


def sin_pi64(x):
    n = x[0] // x[1]
    y = add64(x, (-n, 1))
    if 2*y[0] > y[1]:
        y = add64((1, 1), neg64(y))
    z = mul64(PI64, y)
    square = mul64(z, z)
    term = acc = z
    for k in range(1, 12):
        term = div64(mul64(neg64(term), square), (2*k*(2*k+1), 1))
        acc = add64(acc, term)
    return neg64(acc) if n % 2 else acc


def replay_tap(beta, x, k):
    arg = mul64(beta, x)
    tiny = binary_round(1, 10**15)
    if abs(arg[0])*tiny[1] < tiny[0]*arg[1]:
        sinc = (1, 1)
    else:
        sinc = div64(sin_pi64(arg), mul64(PI64, arg))
    p = mul64(beta, sinc)
    t = div64(x, (k+1, 1))
    if -t[1] <= t[0] < t[1]:
        c1 = sin_pi64(add64(t, (1, 2)))
        c2 = sin_pi64(add64(mul64((2, 1), t), (1, 2)))
        w = add64(add64(binary_round(21, 50), mul64((1, 2), c1)),
                  mul64(binary_round(2, 25), c2))
    else:
        w = (0, 1)
    return p, w, mul64(p, w)


def binary64(exe):
    # Halfway at zero, a subnormal, the normal boundary, near 1, and carry into 2.
    assert binary_round(1, 2**1075) == (0, 1)
    assert binary_round(-3, 2**1075) == (-1, 2**1073)
    assert binary_round(2**53-1, 2**1075) == (1, 2**1022)
    assert binary_round(2**53+1, 2**53) == (1, 1)
    assert binary_round(2**54-1, 2**53) == (2, 1)
    assert PI.as_integer_ratio() == PI64
    count = 0
    for case in [(44100, 48000, 0), (48000, 44100, 0), (24000, 48000, 0),
                 (2048, 2**32-1, 1), (1, 2**32-1, 128)]:
        u, d, k, tables, _ = read_case(exe, case, [S])
        cut = (1, 2) if u >= d else div64(mul64((1, 2), (u, 1)), (d, 1))
        beta = mul64((2, 1), cut)
        for phase, (actual, q) in enumerate(tables):
            a = binary_round(phase, u)
            pre = []
            for j, rust in enumerate(actual):
                x = add64((j-k, 1), neg64(a))
                result = replay_tap(beta, x, k)
                assert result == tuple(v.as_integer_ratio() for v in rust), (case, phase, j)
                n, den = result[2]
                # Unlike binary arithmetic, tap rounding breaks ties away from zero.
                value = (1 if n >= 0 else -1)*((2*abs(n)*S+den)//(2*den))
                pre.append(min(S, max(-S, value)))
                count += 1
            pre[k] = max(-(2**31), min(2**31-1, pre[k]+S-sum(pre)))
            assert pre == q, (case, phase, "dyadic replay vs Rust table")
    print(f"B64 taps={count} matched={3*count} finite intermediates, all tables exact")


def fullhistory(u, d, k, tables, xs, ys):
    """Reference with signed unbounded subscripts, without circular storage."""
    for n, y in enumerate(ys):
        q, p = divmod(n*d, u)
        row = tables[p][1]
        s = [xs[i] if 0 <= i < len(xs) else 0 for i in range(q-k, q+k+1)]
        acc = 0
        for j, (x, c) in enumerate(zip(s, row), 1):
            acc += x*c
            assert abs(acc) <= j*(1 << 62)
        expected = min(S, max(-S, (acc+S//2)//S))
        assert y == expected, (u, d, k, n, "full-history mismatch")
        yield n, q, p, s


def trace(exe):
    runs = frames = 0
    cases = [(1, 1, 1, 0), (1, 3, 7, 1), (1, 2, 32, 31), (9, 4, 8, 8),
             (3, 2, 1, 513), (1, 5, 128, 891), (2048, 1, 1, 3),
             (147, 160, 32, 621), (160, 147, 16, 660), (1, 2**32-1, 128, 130)]
    for a, b, half, length in cases:
        xs = [((j+37)**7 % (2*S+1))-S for j in range(length)]
        if xs:
            xs[0], xs[-1] = -S, S
        previous = None
        for chunk in sorted({1, 17, max(1, length)}):
            u, d, k, tables, ys = read_case(exe, (a, b, half, chunk), xs)
            if previous is not None:
                assert previous == ys
            previous = ys
            for n, q, _, _ in fullhistory(u, d, k, tables, xs, ys):
                t = q+k+1
                assert (max(t-1-k, 0)*u+d-1)//d <= n < (max(t-k, 0)*u+d-1)//d
                assert t <= length+k
                frames += 1
            runs += 1
    print(f"TRACE partitions={runs} outputs={frames} all slots and integer prefixes matched")


def centre(exe):
    rows = frames = 0
    worst = maximum = total = 0.0
    cases = CASES + [(160, 147, 16), (147, 160, 32), (1, 2**32-1, 128),
                     (2048, 2**32-1, 2), (127, 128, 128), (2048, 2047, 1)]
    for case in cases:
        xs = [S, -S, S, -S]*70 + [S]*270 + [-S]*270
        u, d, k, tables, ys = read_case(exe, case, xs)
        ref = []
        for p, (gen, row) in enumerate(tables):
            _, _, _, h = design(k, p/u, min(1, u/d))
            init = [min(S, max(-S, nearest(raw*S))) for _, _, raw in gen]
            adjusted = init[k]+S-sum(init)
            assert abs(adjusted) <= 7*S//4 and adjusted == row[k] and sum(row) == S
            h[k] += 1-math.fsum(h)
            assert abs(h[k]) <= 5/3+TOL
            assert math.fsum(abs(a/S-b) for a, b in zip(row, h))+1/(2*S) <= 1/4800+TOL
            maximum = max(maximum, abs(adjusted)/S)
            ref.append(h)
            rows += 1
        for n, _, p, s in fullhistory(u, d, k, tables, xs, ys):
            ideal = max(-1, min(1, math.fsum(x*c/S for x, c in zip(s, ref[p]))))
            err = abs(ys[n]/S-ideal)
            assert err <= 1/4800+TOL
            if min(s) == max(s):
                assert ys[n] == s[0]
            worst = max(worst, err)
            total += err*err
            frames += 1
    assert total <= frames/4800**2+TOL
    print(f"CENTER phases={rows} outputs={frames} largest centre={maximum:.9g} "
          f"max corrected error={worst:.9g} energy={total:.9g}")


def wide(exe):
    # Input spacing 300/N Hz makes z=exp(i*omega*d) an Nth root.
    # Equal residues are coherent, including physically distinct frequencies.
    N = 4
    cases = [(147, [315, 319, 316, -317, 315]), (147, [21, 20, -240, 315, 319]),
             (160, [0, 1, 2, 243]), (160, [0, 4, -245, 245])]
    for u0, bins in cases:
        d0 = {147: 160, 160: 147}[u0]
        ws = [2*PI*z/(N*d0) for z in bins]
        bs = [int(abs(300*z/N) <= (18000 if u0 == 147 else 18375)) for z in bins]
        assert all(b or 23625 <= abs(300*z/N) <= 24000 for b, z in zip(bs, bins))
        radii = [(1/80 if u0 == 147 else 1/24) if b else 1/100 for b in bs]
        amps = [0.85/len(ws)*cmath.exp(1j*0.23*i) for i in range(len(ws))]
        budget = sum(abs(a)*e for a, e in zip(amps, radii))
        length = N*d0+150
        def wave(i):
            return sum(a*cmath.exp(1j*w*i) for a, w in zip(amps, ws))
        xs = [nearest(wave(i).real*S) for i in range(length)]
        u, d, k, tables, ys = read_case(exe, (u0, d0, 0, 7), xs)
        assert [r for _, r in tables] == frozen_bank(u)
        values = [wave(i) for i in range(-k, length+k)]
        residuals = []
        final_energy = charges = 0.0
        for n, q, p, s in fullhistory(u, d, k, tables, xs, ys):
            row = [z/S for z in tables[p][1]]
            conv = sum(c*values[q+j] for j, c in enumerate(row))
            terms = []
            ideal = 0j
            for w, a, b in zip(ws, amps, bs):
                desired = b*cmath.exp(1j*n*math.remainder(w*d/u, 2*PI))
                actual = sum(c*cmath.exp(1j*w*(q+j-k)) for j, c in enumerate(row))
                terms.append(a*(actual-desired))
                ideal += a*desired
            assert abs(conv-ideal-sum(terms)) <= TOL
            assert abs(conv-ideal) <= budget+TOL
            residuals.append(terms)
            charge = sum(abs(c)*(1/(2*S) if 0 <= q+j-k < length else abs(values[q+j].real))
                         for j, c in enumerate(row))
            error = abs(ys[n]/S-max(-1, min(1, ideal.real)))
            assert error <= budget+charge+1/(2*S)+TOL
            final_energy += error**2
            charges += (budget+charge+1/(2*S))**2
        assert final_energy <= charges+TOL
        start = 9
        frame = residuals[start:start+N*u]
        assert len(frame) == N*u
        energy = sum(abs(sum(terms))**2 for terms in frame)
        gram = sum((x*y.conjugate()).real for terms in frame for x in terms for y in terms)
        groups = [[i for i, z in enumerate(bins) if z % N == g] for g in range(N)]
        grouped = N*sum(abs(sum(terms[i] for i in group))**2 for group in groups
                        for terms in frame[:u])
        grouped_budget = N*u*sum(sum(abs(amps[i])*radii[i] for i in g)**2 for g in groups)
        assert abs(energy-gram) <= TOL and abs(energy-grouped) <= TOL
        assert energy <= grouped_budget+TOL <= N*u*budget**2+2*TOL
        if not any(bs):
            assert energy <= N*u*(sum(map(abs, amps))/100)**2+TOL
        print(f"WIDE u={u} classes={sum(map(bool, groups))}/{len(bins)} "
              f"energy={energy:.8g} grouped bound={grouped_budget:.8g} outputs={len(ys)}")


def design_energy(exe):
    # Separate arbitrary-ratio route: normalize the *real* design at the
    # centre and evaluate the explicit Taylor envelopes at offset centres.
    cases = [(3, 5, 32, [(0.1, 1), (0.44, 1), (0.81, 0)]),
             (5, 2, 1, [(-0.2, 1), (0.5, 1)]),
             (7, 11, 17, [(0, 1), (0.37, 1), (-0.93, 0)])]
    for u0, d0, k0, tones in cases:
        amp = [0.8*cmath.exp(0.27j*i)/len(tones) for i in range(len(tones))]
        def wave(i):
            return sum(a*cmath.exp(1j*w*PI*i) for a, (w, _) in zip(amp, tones))
        xs = [nearest(S*wave(i).real) for i in range(237)]
        u, d, k, tables, ys = read_case(exe, (u0, d0, k0, 11), xs)
        beta = min(1, u/d)
        radius = 0.01/(k+1)
        peaks = [0.0]*len(tones)
        for p, (_, q) in enumerate(tables):
            x, _, _, h = design(k, p/u, beta)
            h[k] += 1-math.fsum(h)
            for i, (w, b) in enumerate(tones):
                assert (abs(w) < beta) == bool(b) and abs(w) != beta
                cap = envelope(x, h, b, w*PI-radius/2, radius)+1/4800
                observed = response(x, [c/S for c in q], w*PI)[0]
                assert abs(observed-b) <= cap+TOL
                peaks[i] = max(peaks[i], cap)
        B = sum(abs(a)*r for a, r in zip(amp, peaks))
        energy = total = 0.0
        for n, q, p, _ in fullhistory(u, d, k, tables, xs, ys):
            ideal = sum(a*b*cmath.exp(1j*n*w*PI*d/u) for a, (w, b) in zip(amp, tones))
            err = abs(ys[n]/S-max(-1, min(1, ideal.real)))
            charge = B+1/(2*S)
            for j, c in enumerate(tables[p][1]):
                idx = q+j-k
                eta = 1/(2*S) if 0 <= idx < len(xs) else abs(wave(idx).real)
                charge += eta*abs(c)/S
            assert err <= charge+TOL
            energy += err**2
            total += charge**2
        assert energy <= total+TOL
        print(f"DESIGN {u}/{d} outputs={len(ys)} energy={energy:.9g} upper={total:.9g}")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O: assertions are the test oracle")
    tests = {"M1": m1, "M2": m2, "M3": m3, "M4": m4,
             "CERT": cert, "ROUND": arithmetic, "RATE": rate, "B64": binary64,
             "CENTER": centre, "TRACE": trace, "WIDE": wide, "DESIGN": design_energy}
    with tempfile.TemporaryDirectory(prefix="yue-fir-") as work:
        binary = compile_probe(Path(work))
        for name in sys.argv[1:] or tests:
            tests[name](binary)
            print(name, "OK")
