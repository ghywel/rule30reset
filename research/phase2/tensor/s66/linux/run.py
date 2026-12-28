"""claudeM5 (M380): compile S66 as the portal's LeanLink does, and say how the process ends.

    python3 run.py KIT_LEAN OUT [CASE ...]

KIT_LEAN is the `lean` folder of a kit at 5fb5915 with the imports built. OUT is a new empty folder.
Cases: plain, one-thread, big-stack, literal (rows written out, no elaborator code). Default: all four, one after another.
claudeCloud (K155) added two: sequential (one added line, `set_option Elab.async false` before the checks) and
one-arena (the sealed source, with glibc's malloc held to one arena). On Linux the first four need more than 14 GB."""
import os, re, resource, signal, subprocess, sys, time, zipfile
from pathlib import Path

here = Path(__file__).resolve().parent
kit, out = Path(sys.argv[1]).resolve(), Path(sys.argv[2]).resolve()
cases = sys.argv[3:] or ["plain", "one-thread", "big-stack", "literal"]
out.mkdir(parents=True, exist_ok=True)
tool = Path(os.environ.get("ELAN_HOME", Path.home() / ".elan")) / "toolchains" / "leanprover--lean4---v4.35.0" / "bin" / "lean"
assert tool.exists(), "Lean 4.35.0 is not installed"
source = out / "Rule30Submission.lean"
with zipfile.ZipFile(here.parent / "S66-packet-a.zip") as z:
    name = [n for n in z.namelist() if n.endswith("packet/Rule30Submission.lean")]
    assert len(name) == 1
    source.write_bytes(z.read(name[0]))
env = dict(os.environ, LEAN_PATH=f"{out}{os.pathsep}{kit / '.lake/build/lib/lean'}")
missing = [m for m in re.findall(r"^import (Ruliology\S+)", source.read_text(encoding="utf-8"), re.M)
           if not (kit / ".lake/build/lib/lean" / (m.replace(".", "/") + ".olean")).exists()]
assert not missing, f"build these first: {missing}"

def run(case):
    src, args, before, use_env = source, [], None, env
    if case == "one-thread":
        args = ["-j1"]
    if case == "big-stack":
        hard = resource.getrlimit(resource.RLIMIT_STACK)[1]
        before = lambda: resource.setrlimit(resource.RLIMIT_STACK, (hard, hard))
    if case == "literal":
        gen, rows, src = out / "gen.lean", out / "rows.txt", out / "Literal.lean"
        subprocess.run([sys.executable, here / "literal_rows.py", "gen", source, gen], check=True)
        rows.write_bytes(subprocess.run([tool, gen], check=True, capture_output=True).stdout)
        subprocess.run([sys.executable, here / "literal_rows.py", "lit", source, rows, src], check=True)
    if case == "sequential":
        src, text, first = out / "Sequential.lean", source.read_text(encoding="utf-8"), "private theorem to1 : "
        assert text.count(first) == 1
        src.write_text(text.replace(first, "set_option Elab.async false\n\n" + first), encoding="utf-8")
    if case == "one-arena":
        use_env = dict(env, MALLOC_ARENA_MAX="1")
    t = time.time()
    with open(out / f"{case}.txt", "w+b") as log:
        p = subprocess.Popen([tool, *args, "-o", out / f"{case}.olean", "-R", out, src], env=use_env, cwd=out,
                             stdout=log, stderr=subprocess.STDOUT, preexec_fn=before)
        _, status, use = os.wait4(p.pid, 0)
        code = p.returncode = os.waitstatus_to_exitcode(status)
        log.seek(0)
        text = log.read().decode("utf-8", "replace").strip()
    peak = use.ru_maxrss / (1e9 if sys.platform == "darwin" else 1e6)
    end = f"killed by {signal.Signals(-code).name}" if code < 0 else f"exit {code}"
    print(f"{case}: {end}, {time.time() - t:.0f} s, peak {peak:.2f} GB, message: {text[:400] or 'none'}", flush=True)

for case in cases:
    run(case)
