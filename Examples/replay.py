"""Repeat the two computations and the assumption check of Appendix C."""
from pathlib import Path
import shutil, subprocess, tempfile
base = Path(__file__).resolve().parent
with tempfile.TemporaryDirectory() as dest:
    tmp = Path(dest)
    for v in (base.parent/'Formal').glob('*.v'):
        if not v.name.startswith('Audit'):
            shutil.copyfile(v, tmp/v.name)
    shutil.copyfile(base/'Replay.v', tmp/'Replay.v')
    files = sorted(v.name for v in tmp.glob('*.v'))
    deps = {}
    for row in subprocess.check_output(['coqdep', *files], cwd=tmp, text=True).splitlines():
        if not row.strip() or not row.split()[0].endswith('.vo'):
            continue
        deps[Path(row.split()[0]).stem] = [Path(s).stem for s in row.split(':',1)[1].split() if s.endswith('.vo')]
    done = set()
    def build(mod):
        if mod in done:
            return
        for m in deps[mod]:
            build(m)
        p = subprocess.run(['coqc', '-q', mod+'.v'], cwd=tmp, text=True, stdout=subprocess.PIPE, check=True)
        done.add(mod)
        return p.stdout
    result = build('Replay')
    print(result)
    for term in ('CoconeOnly 2', 'ColimitOfSize 4', 'Closed under the global context'):
        if term not in result:
            raise SystemExit('Unexpected output for '+term)
