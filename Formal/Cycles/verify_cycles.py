"""Independent check of the implication from reachable cycles to the path obstruction."""
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess, hashlib, re, shutil
here=Path(__file__).resolve().parent
with TemporaryDirectory(prefix="drag-cycles-") as t:
    d=Path(t)
    def run(*args):
        return subprocess.run(args,cwd=t,check=True,stdout=subprocess.PIPE,text=True).stdout
    log=['Drag Rewriting  |  Reachable cycles',run('coqc','--version').strip()]
    mod='PushoutCycles'
    for source in [here.parent/(s+'.v') for s in ('Wiring','Sharing','Category','PushoutPaths')]+[here/(mod+'.v')]:
        p=d/source.name
        shutil.copyfile(source,p)
        if re.search(r'\b(Admitted|Abort|admit|Axioms?|Parameters?|Conjectures?|exact_no_check|native_cast_no_check|vm_cast_no_check|Unset (?:Guard|Positivity|Universe) Checking)\b',p.read_text()):
            raise SystemExit("Review unchecked command in "+source.name)
        run('coqc','-q',p.name)
        log.append('PASS  '+p.name+'  SHA256 '+hashlib.sha256(p.read_bytes()).hexdigest())
    proofs=re.findall(r'^prf [0-9]+:[0-9]+ <> (\S+)$',(d/(mod+'.glob')).read_text(),re.M)
    assert 'reachable_cycle_obstruction' in proofs
    assert len(proofs)==sum(r.startswith('prf ') for r in (d/(mod+'.glob')).read_text().splitlines())
    audit='Require PushoutCycles.\nSet Printing Width 104.\n'+''.join(f'Check @{mod}.{p}.\nPrint Assumptions {mod}.{p}.\n' for p in proofs)
    (d/'CycleAudit.v').write_text(audit)
    printed=run('coqc','-q','CycleAudit.v')
    if printed.count('Closed under the global context')!=len(proofs) or 'Axioms:' in printed:
        raise SystemExit('Unexpected assumptions')
    log.append('PASS  %d named proofs closed under the global context.'%len(proofs))
    run('coqchk','-silent',mod,'CycleAudit')
    log.append('PASS  coqchk exit code 0')
    (here/'CycleAudit.v').write_text(audit)
    (here/'Cycle_Statements.txt').write_text(printed)
    (here/'Cycle_Verification.txt').write_text('\n'.join(log)+'\n')
    print('\n'.join(log))
