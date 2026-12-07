import hashlib,json,pathlib,re,zipfile,posixpath,subprocess
source='db75b63fa2135f2d6f3bd7bcb8cd97ef5cc615ce';tree='feeeb1134089e121504e74fcc7715c6f965c16fa';owner='44b41bfcb907f86c52b3896288aa68059a2f176b';parallel='3647c097f709368390bf6ed0edf19d8a3a4a4bd8'
records=[]
def git_bytes(rev,path):return subprocess.check_output(['git','show',f'{rev}:{path}'])
for label,artifact,size,digest in json.loads(pathlib.Path('Research/ScannerTypedExplicitStream/provider-metadata.json').read_text()):
 p=pathlib.Path(f'Research/ScannerTypedExplicitStream/{label}.zip');data=p.read_bytes();assert len(data)==size and hashlib.sha256(data).hexdigest()==digest
 with zipfile.ZipFile(p) as z:
  entries=z.namelist();assert len(entries)==len(set(entries));files={}
  for name in entries:
   part=pathlib.PurePosixPath(name);assert not part.is_absolute() and '..' not in part.parts
   if not name.endswith('/'):files[name]=z.read(name)
  hashes=0
  for manifest,body in files.items():
   if manifest.endswith('.sha256') or manifest.endswith('/SHA256SUMS'):
    for line in body.decode().splitlines():
     m=re.fullmatch(r'([a-f0-9]{64}) [ *](.+)',line);assert m,(manifest,line)
     if manifest.endswith('/PRODUCTION_FILES.sha256'):
      assert m[2] in ['L4YAML/Proofs/Serialization/TraceOf/Document.lean','L4YAML/Proofs/Serialization/TraceOf/DocBridge.lean','L4YAML/Proofs/Serialization/TraceOf/StreamBridge.lean']
      assert hashlib.sha256(git_bytes(source,m[2])).hexdigest()==m[1]
      hashes+=1;continue
     target=posixpath.normpath(posixpath.join(posixpath.dirname(manifest),m[2]));assert target in files,(manifest,target)
     assert hashlib.sha256(files[target]).hexdigest()==m[1],target;hashes+=1
  out=pathlib.Path(f'/tmp/l4yaml-typed-continuation-{label}');out.mkdir(exist_ok=True)
  for name,body in files.items():
   dest=out/name;dest.parent.mkdir(exist_ok=True,parents=True);dest.write_bytes(body)
  if label=='qualification':
   assert files['results/source-identity.txt'].decode().splitlines()==[source,tree]
   assert files['results/owner.txt'].decode().strip()==owner
   fresh='results/fresh-proof/'
   assert files[fresh+'source-identity.txt']==files['results/source-identity.txt']
   assert files[fresh+'owner.txt']==files['results/owner.txt']
   assert 'Build completed successfully (299 jobs).' in files[fresh+'production-build.log'].decode()
   diagnostic=files[fresh+'diagnostic-exclusion.log'].decode();assert diagnostic=='Required diagnostic filter executed successfully: no error/sorry diagnostics\n'
   full_build=files[fresh+'production-full-build.log'].decode()
   assert re.search(r'Build completed successfully \(\d+ jobs\)\.',full_build),full_build[-400:]
   assert files[fresh+'typed/PRODUCTION_FILES.sha256']==git_bytes(source,'research/scanner-typed-explicit-stream/PRODUCTION_FILES.sha256')
   controls=[n for n in files if n.startswith(fresh+'control-') and n.endswith('-before-proofs.log')];assert len(controls)==23
   leans=[n for n in files if n.startswith(fresh) and n.endswith('.lean')];assert len(leans)==172
   groups=['scanner-current-ownership','scanner-prefix-ownership','scanner-sequence-ownership','scanner-history-ownership','scanner-question-history','scanner-implicit-key-route','scanner-flow-motion','scanner-executed-key-route','scanner-trace-key-conversion']
   prior={}
   for group in groups:
    paths=subprocess.check_output(['git','ls-tree','-r','--name-only',source,'research/'+group]).decode().splitlines()
    for path in paths:
     if path.endswith('.lean'):
      name=pathlib.PurePosixPath(path).name;assert name not in prior;prior[name]=path
   count=0
   for name in leans:
    part=pathlib.PurePosixPath(name);stage=part.parent.name;filename=part.name
    if stage=='prior':rev=source;path=prior[filename]
    elif stage=='runtime':rev=parallel;path='research/scanner-line-span/'+filename
    elif stage=='bridge':rev=source;path=('research/scanner-line-span/' if filename=='LineRead.lean' else 'research/scanner-runtime-key-return/')+filename
    else:
     rev=source;path='research/'+{'fresh':'scanner-fresh-empty-return','origin':'scanner-opening-key-line','paired':'scanner-paired-map-source','geometry':'scanner-question-opening-geometry','same':'scanner-question-same-row','sequence':'scanner-paired-sequence-source','original':'scanner-original-return-context','value':'scanner-value-after-colon','coupled':'scanner-paired-original-retention','physical':'scanner-colon-physical-source','typed':'scanner-typed-explicit-stream'}[stage]+'/'+filename
    assert files[name]==git_bytes(rev,path),name;count+=1
   module_count=0
   for group in groups:module_count+=len(git_bytes(source,'research/'+group+'/ORDER').decode().splitlines())
   for stage in ['runtime','bridge','fresh','origin','paired','geometry','same','sequence','original','value','coupled','physical','typed']:
    order=files.get(fresh+stage+'/ORDER')
    if stage=='bridge':order=git_bytes(source,'research/scanner-runtime-key-return/ORDER')
    module_count+=len(order.decode().splitlines())
   module_count+=2
   assert module_count==148,module_count
   wf=pathlib.Path('/tmp/l4yaml-typed-continuation-workflow.yml').read_text();expected={}
   for line in wf.splitlines():
    m=re.search(r"printf .* ([0-9a-f]{64}) ../evidence/(\S+) \|",line)
    if m:expected[m[2]]=m[1]
   bundles=0
   for line in wf.splitlines():
    m=re.search(r'cp ../evidence/(\S+) ../(results/\S+\.bundle)',line)
    if m:assert hashlib.sha256(files[m[2]]).hexdigest()==expected[m[1]];bundles+=1
   assert bundles==26,bundles
   assert hashlib.sha256(files[fresh+'parallel-source.bundle']).hexdigest()=='01d8583727e0874a6285d86de9f2d1d16f0ff01b041147c8357996f3c8b6f387'
   value=files[fresh+'value/ValueReturnBoundary.log'].decode()
   roots=re.findall(r'Actual-value return profile PASS: (.*); raw=(\d+); replay=(\d+)/(\d+); fresh=(\d+); cached=(\d+)',value)
   assert len(roots)==9,roots
   want=[(2,0),(1,0),(3,0),(54,51),(5,2),(202,199),(210,207),(226,223),(234,231)]
   for (_,raw,replay,total,freshCount,cached),expectedProfile in zip(roots,want):
    assert (int(raw),int(replay))==expectedProfile
    assert replay==total and int(freshCount)+int(cached)==int(replay)
   assert 'every surviving original T owner' in value
   assert 'all3 global R2/B/BF/ScanTraceGap remain OPEN' in value
   assert files[fresh+'control-ValueAfterColonControl-before-proofs.log'].decode().strip()=='Value-after-colon control: inputs=80; accepts=80; actual_value_reads=144; nonempty_ancestor_reads=64; subsequent_marked_colons=64; ownership_or_row_refutations=0'
   value_admission={'profiles':len(roots),'unique_nonstandard_claims':sum(int(r[4]) for r in roots),'admissions':sum(int(r[2]) for r in roots),'cached':sum(int(r[5]) for r in roots),'profiles_raw_replay':want}
   log=files[fresh+'paired/PairedSourceBoundary.log'].decode();profiles=[line for line in log.splitlines() if 'profile PASS:' in line];assert len(profiles)==29
   assert '; raw=49; replay=46/46' in log
   assert 'zero universal retirements' in log
   geometry=files[fresh+'geometry/ActualQuestionBoundary.log'].decode()
   assert geometry.count('profile PASS:')==3 and geometry.count('opening PASS:')==3
   assert 'raw=34; replay=31/31' in geometry and 'raw=44; replay=41/41' in geometry
   assert 'no parent/opening/after-source premise' in geometry
   assert files[fresh+'geometry/rejected-unconditional-push.log']==git_bytes(source,'research/scanner-question-opening-geometry/rejected-unconditional-push.log')
   assert 'root questions=120; failed hypotheses=5; refutations=0' in files[fresh+'control-PairedSourceControl-before-proofs.log'].decode()
   same=files[fresh+'same/SameRowBoundary.log'].decode()
   assert same.count('history standard profile PASS:')==4 and same.count('phase profile PASS:')==3
   assert 'raw=34; replay=31/31' in same and 'raw=36; replay=33/33' in same
   assert 'no after row/context/history premise' in same
   assert 'reached=20; other_or_refused=8; full_accepts=24; history/row refutations=0' in files[fresh+'control-SameRowControl-before-proofs.log'].decode()
   sequence=files[fresh+'sequence/PairedSequenceBoundary.log'].decode()
   assert sequence.count('profile PASS:')==28
   for term in ['QuestionSourcePairs.actual_dash; raw=5; replay=2/2','QuestionSequenceProduced.actual_leaf_live; raw=54; replay=51/51','ActualSequenceExecuted.connected; raw=116; replay=113/113','zero universal retirements']:
    assert term in sequence,term
   assert files[fresh+'sequence/rejected-bound-dependent-replay.txt']==git_bytes(source,'research/scanner-paired-sequence-source/rejected-bound-dependent-replay.txt')
   assert files[fresh+'sequence/owned-control-before-fixtures.txt']==git_bytes(source,'research/scanner-paired-sequence-source/owned-control-before-fixtures.txt')
   assert 'reached=54' in files[fresh+'control-PairedSequenceControl-before-proofs.log'].decode()
   owned=files[fresh+'control-OwnedSequenceControl-before-proofs.log'].decode()
   assert owned.count('Original mark before/after real item:')==2 and 'some true' in owned and 'some false' in owned
   original=files[fresh+'original/OriginalReturnBoundary.log'].decode()
   assert original.count('profile PASS:')==33
   assert 'TraceOwner.value_parent; raw=2; replay=0/0' in original
   assert 'ancestor-source callback through own selection' in original
   for term in ['QuestionTraceOrigins.actual_question_push; raw=5; replay=2/2','QuestionTraceOrigins.actual_dash; raw=5; replay=2/2','SequenceTraceOrigins.actual_leaf_live; raw=54; replay=51/51','TraceOriginsExecuted.connected; raw=148; replay=145/145','zero universal retirements']:
    assert term in original,term
   for name in ['control-before-proofs.txt','question-chain-control-before-proofs.txt','rejected-overbroad-foundation-profile.txt','rejected-disconnected-value-parent.txt']:
    assert files[fresh+'original/'+name]==git_bytes(source,'research/scanner-original-return-context/'+name)
   assert 'inputs=72; full_accepts=72; marked_colon_returns=120; multiple_marks=48; new-mark refutations=0' in files[fresh+'control-AncestorReturnControl-before-proofs.log'].decode()
   assert 'inputs=20; actual_question_pushes=60;' in files[fresh+'control-QuestionOriginChainControl-before-proofs.log'].decode()
   colon=files[fresh+'original/ColonReturnBoundary.log'].decode()
   observed=re.findall(r'Actual-colon return profile PASS: ([^;]+); raw=(\d+); replay=(\d+)/(\d+); fresh=(\d+); cached=(\d+)',colon)
   assert len(observed)==8,len(observed)
   for name,raw,done,total,new,cached in observed:
    raw,done,total,new,cached=map(int,[raw,done,total,new,cached])
    assert done==total==new+cached and done<=raw,(name,raw,done,total,new,cached)
   assert 'zero universal retirements' in colon
   assert 'nested marks[0,2] -> [0]' in colon
   assert files[fresh+'original/colon-audit-resource-limit.txt']==git_bytes(source,'research/scanner-original-return-context/colon-audit-resource-limit.txt')
   coupled=files[fresh+'coupled/PairedOriginalBoundary.log'].decode()
   shared=re.findall(r'Paired-original profile PASS: (.*); raw=(\d+); replay=(\d+)/(\d+); fresh=(\d+); cached=(\d+)',coupled)
   assert len(shared)==3,shared
   for row,want in zip(shared,[(2,0),(3,0),(230,227)]):
    _,raw,replay,total,new,cached=row
    assert (int(raw),int(replay))==want and replay==total and int(new)+int(cached)==int(replay)
   assert 'ONE original question/key/context now retains BOTH S and T owners' in coupled
   assert 'zero' not in coupled or 'universal retirements0' in coupled
   physical=files[fresh+'physical/ColonPhysicalBoundary.log'].decode()
   physical_roots=re.findall(r'Colon-physical profile PASS: (.*); raw=(\d+); replay=(\d+)/(\d+); fresh=(\d+); cached=(\d+)',physical)
   assert len(physical_roots)==13,physical_roots
   wanted=[(2,0),(3,0),(3,0),(3,0),(3,0),(3,0),(5,2),(72,69),(72,69),(202,199),(210,207),(236,233),(244,241)]
   for row,want in zip(physical_roots,wanted):
    _,raw,replay,total,newCount,cached=row
    assert (int(raw),int(replay))==want and replay==total and int(newCount)+int(cached)==int(replay)
   assert 'without caller row/consumed-mark/after-source' in physical
   assert 'all3 global R2/B/BF/ScanTraceGap remain OPEN' in physical
   assert files[fresh+'control-ColonPhysicalControl-before-proofs.log'].decode().strip()=='Colon physical control: inputs=216; accepts=216; selected_colons=360; nonempty_ancestor_outputs=144; metadata_refutations=0'
   physical_admission={'profiles':13,'unique':sum(int(r[4]) for r in physical_roots),'admissions':sum(int(r[2]) for r in physical_roots),'cached':sum(int(r[5]) for r in physical_roots)}
   typed=files[fresh+'typed/TypedContinuationBoundary.log'].decode()
   post=files[fresh+'typed/post-proof-control.log'].decode()
   wanted_typed=[(1,0),(1,0),(1,0),(1,0),(1,0),(1,0),(3,0),(1,0),(3,0),(3,0),(4,1),(4,1),(4,1),(4,1),(5,2)]
   new_roots=re.findall(r'Typed-continuation profile PASS: (.*); raw=(\d+); replay=(\d+)/(\d+)',typed)
   assert len(new_roots)==15,new_roots
   for row,want in zip(new_roots,wanted_typed):
    _,raw,done,total=row
    assert (int(raw),int(done))==want and done==total
   for check in [typed,post]:
    assert 'Typed-continuation admission counts: unique=4;admissions=6;cached=2' in check
    assert 'original P171 still triggers it' in check
    assert 'Universal R2/B/BF/ScanTraceGap remain OPEN' in check
   assert 'scanner/parser/event_count_matches=11; invalid_bare_adjacencies_refused=2; runtime_only=1' in files[fresh+'control-TypedRuntimeControl-before-proofs.log'].decode()
   assert 'original_negative_control_retained=1' in post
   for name in ['local-full-build-exit137.log','local-tag-guard-exit137.log','control-before-proofs.txt','local-validation.txt']:
    assert files[fresh+'typed/'+name]==git_bytes(source,'research/scanner-typed-explicit-stream/'+name)
   new_admission={'profiles':15,'standard_only':10,'unique':4,'admissions':6,'cached':2,'full_default_build':True}
   rec={'lean_sources_matched':count,'modules':module_count,'controls':len(controls),'primary_bundles':bundles,'nested_parallel_bundles':1,'predecessor_paired_source_profiles':len(profiles),'value_admission':value_admission,'physical_admission':physical_admission,'new_admission':new_admission}
  else:
   assert files['publication/original-before.txt']==files['publication/original-after.txt']
   assert files['publication/original-before.txt'].decode().split()[0]=='cd7163c6bbfad4813b00771c1029b7dc8a912a4d'
   assert files['publication/published-source.txt'].decode().split()[0]==source
   assert files['publication/source.tsv'].decode().strip().split('\t')==['research/scanner-typed-explicit-stream-item576-qualified',source,tree]
   rec={'eof_unchanged':True,'published_source':source,'published_tree':tree}
  rec.update(artifact_id=artifact,bytes=len(data),sha256=digest,entries=len(entries),hash_checks=hashes);records.append(rec);print(json.dumps(rec))
pathlib.Path('/tmp/l4yaml-typed-continuation-artifact-verification.json').write_text(json.dumps(records,indent=2)+'\n')