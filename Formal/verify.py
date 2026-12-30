"""Clean Coq build, assumption audit, and kernel check for this report."""
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
from pathlib import Path
import re, tempfile, shutil, hashlib, os, subprocess
base = Path(__file__).resolve().parent
additions = """AnyRootMap ArbitraryRules ClassWitness DecideIndexed DecideIndexedTests DecisionTests DirectTerm Incomparable IndexedClosure LoopExample NormalClasses NormalDecision OpeningExample ResidualExample SharedMatch StructuralNotes""".split()
modules = sorted(p.stem for p in base.glob("*.v") if not p.stem.startswith("Audit"))
pushouts = ['NoPushout','PushoutPaths']
updates = ["FullRewriting","FullSignature","FullBalance","FullCalculus","FullCounterexample","FullStage",'OccurrenceSignature','BlockBalance', 'BlockConverse', 'BlockCounts', 'BlockLegacy', 'BlockLoads', 'BlockStage', 'BlockTerminal', 'BlockWitness', 'BuildTrace', 'Choices', 'Joint', 'KeyMatch', 'Keys', 'Ledger', 'Occurrence89', 'OccurrenceCalculus', 'OccurrenceDecision', 'OccurrenceFace', 'OccurrenceInner', 'OccurrenceMain', 'OccurrenceNumbers', 'OccurrenceOrders', 'OccurrencePairing', 'OccurrencePresent', 'OccurrenceProduct', 'OccurrenceRelabel', 'OccurrenceRender', 'OccurrenceSound', 'OccurrenceStages', 'OccurrenceTrace', 'OccurrenceUnique', 'OrderBridge', 'PhysicalUnique', 'RowPlan', 'Rows', 'SupportRows']
flags = re.compile(r'\b(Admitted|Abort|admit|Axioms?|Parameters?|Conjectures?|exact_no_check|native_cast_no_check|vm_cast_no_check|Unset (?:Guard|Positivity|Universe) Checking)\b')
supplement = [m for m in modules if m.startswith(("CategoryPlus","TestUpgrade")) or m in ("RootOrbit","RootViews","RootCompare","RootLocal")]
log = []
def say(t):
    log.append(t)
    print(t,flush=True)
def run(*cmd):
    result = subprocess.run(cmd,cwd=tmp,stdout=subprocess.PIPE,
                            stderr=subprocess.PIPE,text=True)
    if result.returncode:
        raise SystemExit(result.stderr + result.stdout[-2000:] + "\nFailed " + " ".join(cmd))
    if result.stderr.strip():
        say(result.stderr.rstrip())
    return result.stdout
def compile_one(name):
    output = run("coqc","-q",name+".v")
    if output.strip():
        say(output.rstrip())
    glob = (tmp/(name+".glob")).read_text()
    found = re.findall(r"^prf [0-9]+:[0-9]+ (\S+) (\S+)$",glob,re.M)
    if len(found)!=sum(x.startswith("prf ") for x in glob.splitlines()):
        raise SystemExit("Unrecognized proof in "+name)
    return [name+"."+("" if m=="<>" else m+".")+n for m,n in found]
with tempfile.TemporaryDirectory(prefix="drag-observations-") as folder:
    tmp = Path(folder)
    say("Drag Rewriting  |  Technical report")
    say(run("coqc","--version").strip())
    say("Clean build from proof sources in an empty directory")
    for mod in modules:
        p=base/(mod+".v")
        src=p.read_text()
        while "(*" in src:
            shorter=re.sub(r"\(\*(?:(?!\(\*|\*\)).)*\*\)"," ",src,flags=re.S)
            if shorter==src: raise SystemExit("Unbalanced comments in "+p.name)
            src=shorter
        if flags.search(src): raise SystemExit("Review unchecked command in "+p.name)
        shutil.copyfile(p,tmp/p.name)
    deps={}
    for row in run("coqdep",*(m+".v" for m in modules)).splitlines():
        if not row.strip() or not row.split()[0].endswith(".vo"): continue
        deps[Path(row.split()[0]).stem]={Path(x).stem for x in row.split(":",1)[1].split() if x.endswith(".vo")}
    if set(deps)!=set(modules): raise SystemExit("Unexpected dependency output")
    jobs=int(os.environ.get("JOBS","3"))
    done,active={},{}
    with ThreadPoolExecutor(max_workers=jobs) as ex:
        while deps or active:
            ready=[m for m in deps if deps[m]<=done.keys()]
            for m in ready[:jobs-len(active)]:
                active[ex.submit(compile_one,m)]=m
                del deps[m]
            if not active: raise SystemExit("Missing or cyclic dependency "+str(deps))
            for f in wait(active,return_when=FIRST_COMPLETED)[0]:
                mod=active.pop(f)
                done[mod]=f.result()
                digest=hashlib.sha256((tmp/(mod+".v")).read_bytes()).hexdigest()
                say("PASS  %-22s SHA256 %s"%(mod+".v",digest))
    say("Compiled %d proof modules including %d for the supplementary observations."%(len(done),len(additions)))
    names=[d for mod in modules for d in done[mod]]
    new=[d for mod in additions for d in done[mod]]
    say("Named proofs added for the observations: %d"%len(new))
    expanded=[d for mod in updates for d in done[mod]]
    say("Occurrence extension: %d modules, %d named proofs."%(len(updates),len(expanded)))
    po=[d for mod in pushouts for d in done[mod]]
    say("Pushouts: %d modules, %d named proofs."%(len(pushouts),len(po)))
    main="""NoPushout.counterexample PushoutPaths.no_weak_pushout PushoutPaths.weak_pushout_bound
    FullSignature.fixed92 FullSignature.signature92 FullRewriting.theorem92 FullRewriting.ordered92
    FullRewriting.soundness93 FullCalculus.completeness91 FullStage.lemma90_total
    FullRewriting.ordered_decision FullRewriting.some_bijection_decision FullCalculus.full_completeness
    OccurrenceSignature.fixed89 OccurrenceSignature.signature89
    OccurrenceMain.theorem89 OccurrenceMain.ordered89 OccurrenceMain.completeness91
    OccurrenceMain.soundness90 OccurrenceMain.some_bijection_decision OccurrenceMain.ordered_decision
    OccurrenceInner.physical_inner OccurrenceCalculus.stages_local OccurrencePairing.sharing_iff_occurrences
    BlockStage.lemma87_occurrences BlockCounts.exact_residual BlockBalance.balanced_parameters BlockLegacy.whole_extension BlockConverse.whole_converse
    PhysicalUnique.physical_uniqueness OrderBridge.indexed_physical_product
    SectionEight.Theorem93 SectionEight.Lemma94 SectionEight.Lemma94_instances
    SectionEight.correspondence""".split()
    for proof in main:
        if proof not in names:raise SystemExit("Missing proof "+proof)
    functions="""DecideIndexed.indexedb NormalDecision.decide_at
    NormalDecision.congruence_dec AnyRootMap.assignments AnyRootMap.valid_map
    AnyRootMap.try_map AnyRootMap.some_map OccurrenceDecision.decide_ordered OccurrenceDecision.try_order OccurrenceDecision.search_orders""".split()
    sup_proofs = [n for m in supplement for n in done[m]]
    sup_functions = "RootCompare.plain RootCompare.decide_once RootCompare.product RootCompare.enumerate".split()
    say("Completeness, root comparisons and category lemmas: %d modules, %d named proofs."%(len(supplement),len(sup_proofs)))
    functions = sup_functions + functions
    focus = [m for m in modules if m.startswith("Col")]
    selected=[n for m in focus for n in done[m]]
    extra="""ColDecision.decide_colimit ColClose.solve_rigid ColRigid.build_quotient ColValues.solve_values
    ColLayer.cutoff_fast
    ColTests.clash_before_values ColTests.clash_after_values ColTests.cycle_detected ColTests.finite_detected
    ColTests.incompatible_operators ColTests.incompatible_values ColTests.forced_cycle ColTests.finite_colimit ColTests.fresh_child""".split()
    for key in """TestUpgradeTotal.total_normal_form TestUpgradeWitness.witness_total TestUpgradeWitness.original_witness
                  TestUpgradeMain.conversion_without_confluence TestUpgradeMain.total_theorem92
                  TestUpgradeDuplicate.closed_criterion RootOrbit.all_bijections RootViews.after_two_paths
                  RootCompare.count_by_classes RootCompare.no_search RootLocal.local_compare
                  ColConclusions.decision_exact ColUniversal.exp_colimit ColObstruction.cycle_bars ColSize.weak_exactly_minimal
                  ColSharpMax.sharp_maximum ColSharpMax.provisional_unique ColMinima.independent_excess""".split():
        if key not in names: raise SystemExit("Missing proof "+key)
    extra=[x for x in extra if x not in names]
    say("Finite colimits: %d modules, %d named proofs, %d additional declarations."%(len(focus),len(selected),len(extra)))
    functions=extra+functions
    names.extend(functions)
    if len(set(names))!=len(names): raise SystemExit("Duplicate name")
    header="Require "+" ".join(modules)+".\nSet Printing Width 104.\n"
    say("Printing types and assumptions for all named proofs and selected computational definitions")
    # Partition the read-only audit into eight parts and retain the original order.
    audits=["AuditPart%d"%k for k in range(8)]
    def check_part(k):
        src=header+"".join("Check @"+n+".\nPrint Assumptions "+n+".\n" for n in names[k::8])
        dest=tmp/(audits[k]+".v")
        dest.write_text(src)
        result=run("coqc","-q",dest.name)
        parts=result.split("Closed under the global context")
        if len(parts)!=len(names[k::8])+1 or parts[-1].strip() or "Axioms:" in result:
            raise SystemExit("Review assumptions in "+dest.name)
        return [x.strip()+"\nClosed under the global context\n" for x in parts[:-1]]
    with ThreadPoolExecutor(max_workers=jobs) as ex:
        groups=list(ex.map(check_part,range(8)))
    results="\n".join(groups[i%8][i//8] for i in range(len(names)))
    closed=results.count("Closed under the global context")
    if closed!=len(names) or "Axioms:" in results:raise SystemExit("Review assumptions")
    say("PASS  %d of %d declarations closed under the global context (%d proofs and %d other declarations)."%(closed,len(names),closed-len(functions),len(functions)))
    parts=results.split("Closed under the global context")
    def view(selected):
        return "\n\n".join(parts[names.index(p)].strip()+"\nClosed under the global context" for p in selected)+"\n"
    (base/"Main_Results.txt").write_text(view(main+functions[-3:]))
    (base/"Appendix_Statements.txt").write_text(view(sup_proofs+sup_functions))
    (base/"Observations.txt").write_text(view(new+functions[len(extra)+len(sup_functions):len(extra)+len(sup_functions)+7]))
    (base/"Integrated_Statements.txt").write_text(view(selected+extra))
    (base/"Pushout_Statements.txt").write_text(view(po))
    (base/"Occurrence_Statements.txt").write_text(view(expanded+functions[-3:]))
    say("Independent kernel check of all modules and the audit")
    cmd=("coqchk","-silent",*modules,*audits)
    say(" ".join(cmd))
    chk=run(*cmd)
    if chk.strip():say(chk.rstrip())
    say("PASS  coqchk exit code 0")
    for m in audits:shutil.copyfile(tmp/(m+".v"),base/(m+".v"))
    (base/"Proof_Statements.txt").write_text(results)
    (base/"Verification.txt").write_text("\n".join(log)+"\n")

# The cycle argument also has an independent five-module build.
import sys
subprocess.run([sys.executable,str(base/'Cycles'/'verify_cycles.py')],check=True)
