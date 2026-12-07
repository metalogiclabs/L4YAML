import hashlib,json,pathlib,re,zipfile,posixpath,subprocess
source='a40daea68077ce6f64a5e024882525d59a1f63af';tree='1ecb97757cfb1fdea1d4590cac6aaf654d6ab611';owner='25e57c9ba203ef3adf058c237402227c0e841dfb';parallel='3647c097f709368390bf6ed0edf19d8a3a4a4bd8'
records=[]
def git_bytes(rev,path):return subprocess.check_output(['git','show',f'{rev}:{path}'])
for label,artifact,size,digest in json.loads(pathlib.Path('/tmp/l4yaml-original-implicit-history-provider-metadata.json').read_text()):
 p=pathlib.Path(f'/tmp/l4yaml-original-implicit-history-{label}.zip');data=p.read_bytes();assert len(data)==size and hashlib.sha256(data).hexdigest()==digest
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
     target=posixpath.normpath(posixpath.join(posixpath.dirname(manifest),m[2]));assert target in files,(manifest,target)
     assert hashlib.sha256(files[target]).hexdigest()==m[1],target;hashes+=1
  out=pathlib.Path(f'/tmp/l4yaml-original-implicit-history-{label}');out.mkdir(exist_ok=True)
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
   controls=[n for n in files if n.startswith(fresh+'control-') and n.endswith('-before-proofs.log')];assert len(controls)==29
   leans=[n for n in files if n.startswith(fresh) and n.endswith('.lean')];assert len(leans)==244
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
     rev=source;path='research/'+{'fresh':'scanner-fresh-empty-return','origin':'scanner-opening-key-line','paired':'scanner-paired-map-source','geometry':'scanner-question-opening-geometry','same':'scanner-question-same-row','sequence':'scanner-paired-sequence-source','original':'scanner-original-return-context','value':'scanner-value-after-colon','coupled':'scanner-paired-original-retention','physical':'scanner-colon-physical-source','flow':'scanner-original-flow-retention','family':'scanner-completed-owner-family','cycle':'scanner-original-sequence-continuation','nested':'scanner-nested-sequence-return'}[stage]+'/'+filename
    assert files[name]==git_bytes(rev,path),name;count+=1
   module_count=0
   for group in groups:module_count+=len(git_bytes(source,'research/'+group+'/ORDER').decode().splitlines())
   for stage in ['runtime','bridge','fresh','origin','paired','geometry','same','sequence','original','value','coupled','physical','flow','family','cycle','nested']:
    order=files.get(fresh+stage+'/ORDER')
    if stage=='bridge':order=git_bytes(source,'research/scanner-runtime-key-return/ORDER')
    module_count+=len(order.decode().splitlines())
   module_count+=2
   assert module_count==216,module_count
   wf=pathlib.Path('/tmp/l4yaml-original-implicit-history-workflow.yml').read_text();expected={}
   for line in wf.splitlines():
    m=re.search(r"printf .* ([0-9a-f]{64}) ../evidence/(\S+) \|",line)
    if m:expected[m[2]]=m[1]
   bundles=0
   for line in wf.splitlines():
    m=re.search(r'cp ../evidence/(\S+) ../(results/\S+\.bundle)',line)
    if m:assert hashlib.sha256(files[m[2]]).hexdigest()==expected[m[1]];bundles+=1
   assert bundles==34,bundles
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
   flow=files[fresh+'flow/OriginalFlowBoundary.log'].decode()
   new_roots=re.findall(r'Original-flow profile PASS: (.*); raw=(\d+); replay=(\d+)/(\d+); fresh=(\d+); cached=(\d+)',flow)
   wanted_flow=[(2,0),(3,0),(2,0),(3,0),(3,0),(3,0),(76,73),(76,73),(76,73),(76,73),(23,20),(76,73),(130,127),(138,135),(134,131)]
   assert len(new_roots)==15,new_roots
   for row,want in zip(new_roots,wanted_flow):
    _,raw,done,total,newCount,cached=row
    assert (int(raw),int(done))==want and done==total and int(newCount)+int(cached)==int(done)
   assert 'Original-flow admissions:unique=135;admissions=778;cached=643' in flow
   assert 'Exact closeThenBlock.h_vpack payload is produced' in flow
   assert 'universal retirements0' in flow
   assert files[fresh+'control-OriginalFlowControl-before-proofs.log'].decode().strip()=='Original flow control:inputs=120;accepted=120;frozen_inside_steps=500;outer_closes=120;nonempty_proper_ancestor_domains=96;refutations=0'
   for name in ['rejected-standard-flow-step-profile.txt','audit-profile-correction.txt','control-before-proofs.txt','local-audit.txt']:
    assert files[fresh+'flow/'+name]==git_bytes(source,'research/scanner-original-flow-retention/'+name)
   new_admission={'profiles':15,'standard_only':6,'unique':135,'admissions':778,'cached':643}
   family=files[fresh+'family/CommonFamilyBoundary.log'].decode()
   family_roots=re.findall(r'Common-family profile PASS: (.*); raw=(\d+); replay=(\d+)/(\d+); fresh=(\d+); cached=(\d+)',family)
   wanted_family=[(3,0),(3,0),(76,73),(5,2),(72,69),(146,143),(206,203),(206,203),(210,207),(240,237),(246,243),(7,4)]
   assert len(family_roots)==12,family_roots
   for row,want in zip(family_roots,wanted_family):
    _,raw,done,total,newCount,cached=row
    assert (int(raw),int(done))==want and done==total and int(newCount)+int(cached)==int(done)
   assert 'Common-family admissions:unique=243;admissions=1384;cached=1141' in family
   assert 'Nonempty anchor/alias assurance prefix is preserved; erasure is refuted' in family
   assert 'universal retirements0' in family
   control=files[fresh+'control-CommonFamilyControl-before-proofs.log'].decode()
   assert control.count('Actual first close:inside_steps=5;marks=')==4
   assert control.count('Event.defineAnchor "x"')==4 and control.count('Event.useAlias "x"')==4
   assert 'Generic adapter prototype predates this control.' in control
   for name in ['control-before-chain-proofs.txt','local-audit.txt']:
    assert files[fresh+'family/'+name]==git_bytes(source,'research/scanner-completed-owner-family/'+name)
   family_admission={'profiles':12,'standard_only':2,'unique':243,'admissions':1384,'cached':1141}
   cycle=files[fresh+'cycle/SequenceContinueBoundary.log'].decode()
   cycle_roots=re.findall(r'Sequence-continuation profile PASS: (.*); raw=(\d+); replay=(\d+)/(\d+); fresh=(\d+); cached=(\d+)',cycle)
   wanted_cycle=[(2,0),(2,0),(2,0),(3,0),(5,2),(176,173),(196,193),(236,233),(256,253),(260,257),(240,237),(260,257),(272,269)]
   assert len(cycle_roots)==13,cycle_roots
   for row,want in zip(cycle_roots,wanted_cycle):
    _,raw,done,total,newCount,cached=row
    assert (int(raw),int(done))==want and done==total and int(newCount)+int(cached)==int(done)
   assert 'Sequence-continuation admissions:unique=269;admissions=1874;cached=1605' in cycle
   assert 'TWO real following-dash/item cycles' in cycle
   assert 'Exact pendingBlock.h_kslot and pendingBlockContent.h_kslot payloads are produced' in cycle
   assert 'universal retirements0' in cycle
   assert files[fresh+'control-SequenceContinueControl-before-proofs.log'].decode().strip()=='Sequence continuation control:inputs=120;accepts=120;actual_repeated_dashes=360;mapping_kind_sequence_roles=180;proper_ancestor_domains=180;row_or_mark_refutations=0'
   for name in ['control-before-proofs.txt','local-audit.txt']:
    assert files[fresh+'cycle/'+name]==git_bytes(source,'research/scanner-original-sequence-continuation/'+name)
   sequence_admission={'profiles':13,'standard_only':4,'unique':269,'admissions':1874,'cached':1605}
   nested=files[fresh+'nested/NestedReturnBoundary.log'].decode()
   nested_roots=re.findall(r'Nested-return profile PASS: (.*); raw=(\d+); replay=(\d+)/(\d+); fresh=(\d+); cached=(\d+)',nested)
   wanted_nested=[(2, 0), (2, 0), (2, 0), (2, 0), (2, 0), (2, 0), (2, 0), (3, 0), (2, 0), (3, 0), (3, 0), (5, 2), (48, 45), (54, 51), (5, 2), (5, 2), (89, 86), (156, 153), (196, 193), (216, 213), (7, 4), (260, 257), (280, 277), (284, 281), (264, 261), (284, 281), (292, 289)]
   assert len(nested_roots)==27,nested_roots
   for row,want in zip(nested_roots,wanted_nested):
    _,raw,done,total,newCount,cached=row
    assert (int(raw),int(done))==want and done==total and int(newCount)+int(cached)==int(done)
   assert 'Nested-return admissions:unique=289;admissions=2397;cached=2108' in nested
   assert 'actual nested dash,two real inner items and their following dash,then real dedent and enclosing dash/item' in nested
   assert 'Both exact sequence R2 payloads and shared completed-owner family are produced' in nested
   assert 'universal retirements0' in nested
   assert files[fresh+'control-NestedSequenceControl-before-proofs.log'].decode().strip()=='Nested sequence control:inputs=96;accepts=96;dash_pushes=288;same_column_dashes=144;dedented_sequence_returns=240;mapping_kind_returns=48;proper_ancestor_returns=120;row_or_mark_refutations=0'
   for name in ['control-before-proofs.txt','local-audit.txt','initial-profile-e3a2ec26.txt','rejected-scan-shape-obstruction.txt']:
    assert files[fresh+'nested/'+name]==git_bytes(source,'research/scanner-nested-sequence-return/'+name)
   nested_admission={'profiles':27,'standard_only':11,'unique':289,'admissions':2397,'cached':2108}
   frame=files[fresh+'nested/OriginalSequenceFrameProfile.log'].decode()
   frame_roots=re.findall(r'Original-frame profile PASS: (.*); raw=(\d+); replay=(\d+)/(\d+); fresh=(\d+); cached=(\d+)',frame)
   wanted_frames=[(1, 0), (1, 0), (1, 0), (1, 0), (2, 0), (2, 0), (2, 0), (0, 0), (2, 0), (2, 0), (2, 0), (2, 0), (2, 0), (3, 0), (2, 0), (3, 0), (3, 0), (3, 0), (3, 0), (3, 0), (3, 0), (3, 0), (3, 0), (3, 0), (3, 0), (3, 0), (3, 0), (5, 2), (54, 51), (5, 2), (5, 2), (56, 53), (72, 69), (73, 70), (15, 12), (15, 12), (15, 12), (23, 20), (23, 20), (140, 137), (140, 137), (140, 137), (140, 137), (140, 137), (148, 145)]
   assert len(frame_roots)==45,frame_roots
   for row,want in zip(frame_roots,wanted_frames):
    _,raw,done,total,newCount,cached=row
    assert (int(raw),int(done))==want and done==total and int(newCount)+int(cached)==int(done)
   assert 'Original-frame admissions:unique=145;admissions=1155;cached=1010' in frame
   assert 'arbitrary finite proper-sequence push/read/matching-row histories' in frame
   assert 'Four depth3 executions use the induction through TWO enclosing returns' in frame
   assert 'no current-source field or after-semantic premise' in frame
   assert 'universal retirements0' in frame
   for name in ['frame-profile.txt','indexed-api-profile.txt','full-audit-9f37de99.txt']:
    assert files[fresh+'nested/'+name]==git_bytes(source,'research/scanner-nested-sequence-return/'+name)
   frame_admission={'profiles':45,'standard_only':27,'unique':145,'admissions':1155,'cached':1010}
   ancestor=files[fresh+'nested/OriginalFramesColonBoundary.log'].decode()
   ancestor_roots=re.findall(r'Frame-colon profile PASS: (.*); raw=(\d+); replay=(\d+)/(\d+); fresh=(\d+); cached=(\d+)',ancestor)
   wanted_ancestors=[(94, 91), (154, 151), (154, 151), (154, 151), (154, 151), (164, 161)]
   assert len(ancestor_roots)==6,ancestor_roots
   for row,want in zip(ancestor_roots,wanted_ancestors):
    _,raw,done,total,newCount,cached=row
    assert (int(raw),int(done))==want and done==total and int(newCount)+int(cached)==int(done)
   assert 'Frame-colon admissions:unique=161;admissions=856;cached=695' in ancestor
   assert 'ONE colon/value producer through two ancestor returns' in ancestor
   assert 'no after-row/layout/owner/consumption premise' in ancestor
   assert 'universal retirements0' in ancestor
   assert files[fresh+'nested/frame-colon-profile.txt']==git_bytes(source,'research/scanner-nested-sequence-return/frame-colon-profile.txt')
   ancestor_admission={'profiles':6,'standard_only':0,'unique':161,'admissions':856,'cached':695}
   empty=files[fresh+'nested/EmptyFramesBoundary.log'].decode()
   empty_roots=re.findall(r'Empty-frame profile PASS: (.*); raw=(\d+); replay=(\d+)/(\d+); fresh=(\d+); cached=(\d+)',empty)
   wanted_empty=[(15, 12), (15, 12), (19, 16), (136, 133), (136, 133), (136, 133), (136, 133), (136, 133), (94, 91), (150, 147), (150, 147), (150, 147), (150, 147), (164, 161)]
   assert len(empty_roots)==14,empty_roots
   for row,want in zip(empty_roots,wanted_empty):
    _,raw,done,total,newCount,cached=row
    assert (int(raw),int(done))==want and done==total and int(newCount)+int(cached)==int(done)
   assert 'Empty-frame admissions:unique=161;admissions=1545;cached=1384' in empty
   assert 'All THREE exact R2 consumer payloads and shared original family derive in this empty-entry class' in empty
   assert 'no new owner/current-source field or after-semantic premise' in empty
   assert 'universal retirements0' in empty
   assert files[fresh+'control-EmptySequenceControl-before-proofs.log'].decode().strip()=='Empty sequence control:inputs=24;accepts=24;refused=0;empty_dashes=48;same_column=24;enclosing_returns=24;empty_key_colons=24;row_or_mark_refutations=0'
   assert files[fresh+'control-MixedSequenceMapControl-before-proofs.log'].decode().strip()=='Mixed sequence-map control:inputs=8;accepts=8;actual_question_pushes=16;new_marks_above_original_sequence_root=16;new_mapping_rows=16;original_sequence_returns=8;physical_mismatches=0'
   for name in ['empty-frame-profile.txt','empty-control-before-proofs.txt','mixed-control-before-proofs.txt','empty-local-audit-resource-limit.txt']:
    assert files[fresh+'nested/'+name]==git_bytes(source,'research/scanner-nested-sequence-return/'+name)
   empty_admission={'profiles':14,'standard_only':0,'unique':161,'admissions':1545,'cached':1384}
   extra_admission={}
   for module,prefix,stored,total,standard_only in [
     ('SequenceMapSourceBoundary','Sequence-map source profile PASS:','sequence-map-source-profile.txt',7,5),
     ('OriginalSequenceMapFrameBoundary','Mapping-frame profile PASS:','mapping-frame-profile.txt',18,11),
     ('SequenceMapKeyBoundary','Mapping-key profile PASS:','mapping-key-profile.txt',8,2),
     ('MixedHistoryBoundary','Mixed-history profile PASS:','mixed-frame-profile.txt',30,5),
     ('ImplicitScalarKeyBoundary','Implicit-key profile PASS:','implicit-key-profile.txt',9,2),
     ('OriginalImplicitBoundary','Original-implicit profile PASS:','original-implicit-profile.txt',32,5)]:
    expected_log=git_bytes(source,'research/scanner-nested-sequence-return/'+stored)
    assert files[fresh+'nested/'+stored]==expected_log
    actual_log=files[fresh+'nested/'+module+'.log']
    assert actual_log==expected_log,(module,'independent full profile differs from frozen local profile')
    rows=re.findall(re.escape(prefix)+r'(.*);raw=(\d+);replay=(\d+)/(\d+)(?:;fresh=(\d+);cached=(\d+))?',actual_log.decode())
    assert len(rows)==total,(module,rows)
    assert sum(int(r[2])==0 for r in rows)==standard_only
    for row in rows:
     name,raw,done,allclaims,newCount,cached=row
     assert done==allclaims
     if newCount:assert int(newCount)+int(cached)==int(done)
    totals=re.search(r'admissions:unique=(\d+);admissions=(\d+);cached=(\d+)',actual_log.decode())
    extra_admission[module]={'profiles':total,'standard_only':standard_only,'raw_matrix':[(r[0],int(r[1]),int(r[2])) for r in rows]}
    if totals:extra_admission[module].update(zip(['unique','admissions','cached'],map(int,totals.groups())))
   general=files[fresh+'nested/GeneralReaderBoundary.log']
   assert general==git_bytes(source,'research/scanner-nested-sequence-return/implicit-reader-profile.txt')
   general_rows=re.findall(r'(?:Implicit-geometry|General-reader) profile PASS:([^;]+);raw=(\d+);replay=(\d+)/(\d+)',general.decode())
   assert [(int(r[1]),int(r[2])) for r in general_rows]==[(3,0),(3,0),(54,51)]
   extra_admission['GeneralReaderBoundary']={'profiles':3,'standard_only':2,'raw_matrix':general_rows}
   implicit=files[fresh+'nested/OriginalImplicitBoundary.log'].decode()
   expected_implicit=[(3,0)]*5+[(54,51),(54,51),(54,51),(54,51),(25,22),(54,51),(23,20),(76,73),(76,73),(136,133),(144,141),(144,141),(51,48),(51,48)]+[(144,141)]*6+[(168,165)]*4+[(188,185),(19,16),(11,8)]
   implicit_roots=re.findall(r'Original-implicit profile PASS:([^;]+);raw=(\d+);replay=(\d+)/(\d+);fresh=(\d+);cached=(\d+)',implicit)
   assert len(expected_implicit)==32 and len(implicit_roots)==32
   assert [(int(r[1]),int(r[2])) for r in implicit_roots]==expected_implicit
   assert 'Original-implicit admissions:roots=32;standardOnly=5;unique=209;admissions=2669;cached=2460' in implicit
   assert files[fresh+'control-ImplicitSequenceMapControl-before-proofs.log'].decode().strip()=='Implicit sequence-map control:inputs=24;accepts=24;actual_implicit_map_pushes=48;saved_key_rows=48;colons_right_of_key=48;value_slots_beyond_row_plus_one=48;original_marks_preserved=48;original_sequence_returns=24;physical_mismatches=0'
   assert 'all3 GLOBAL R2/B/BF/ScanTraceGap OPEN;retirements0' in implicit
   for name in ['implicit-rejected-boundaries.txt']:
    assert files[fresh+'nested/'+name]==git_bytes(source,'research/scanner-nested-sequence-return/'+name)
   for name in ['mixed-initial-profile-classification.txt']:
    assert files[fresh+'nested/'+name]==git_bytes(source,'research/scanner-nested-sequence-return/'+name)
   assert 'Scoped mixed finite induction disconnected' in git_bytes(source,'research/scanner-nested-sequence-return/MixedHistoryBoundary.lean').decode()
   mixed=files[fresh+'nested/MixedHistoryBoundary.log'].decode()
   for required in ['no depth/step bound','all3 exact outer-root R2 packets','ancestor colon/value returns','all3 GLOBAL R2/B/BF/ScanTraceGap OPEN;retirements0']:
    assert required in mixed,required
   rec={'lean_sources_matched':count,'modules':module_count,'controls':len(controls),'primary_bundles':bundles,'nested_parallel_bundles':1,'predecessor_paired_source_profiles':len(profiles),'value_admission':value_admission,'physical_admission':physical_admission,'new_admission':new_admission,'family_admission':family_admission,'sequence_admission':sequence_admission,'nested_admission':nested_admission,'frame_history_admission':frame_admission,'ancestor_return_admission':ancestor_admission,'empty_admission':empty_admission,'extra_admission':extra_admission,'cohort_profiles':305,'standard_only':116}
  else:
   assert files['publication/original-before.txt']==files['publication/original-after.txt']
   assert files['publication/original-before.txt'].decode().split()[0]=='cd7163c6bbfad4813b00771c1029b7dc8a912a4d'
   assert files['publication/published-source.txt'].decode().split()[0]==source
   assert files['publication/source.tsv'].decode().strip().split('\t')==['research/scanner-implicit-frame-history-item578-qualified',source,tree]
   rec={'eof_unchanged':True,'published_source':source,'published_tree':tree}
  rec.update(artifact_id=artifact,bytes=len(data),sha256=digest,entries=len(entries),hash_checks=hashes);records.append(rec);print(json.dumps(rec))
pathlib.Path('/tmp/l4yaml-original-implicit-history-artifact-verification.json').write_text(json.dumps(records,indent=2)+'\n')
