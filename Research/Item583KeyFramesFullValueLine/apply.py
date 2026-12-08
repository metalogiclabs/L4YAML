"""Pinned actual KeyFrames bottom migration, plus three existing landing spends.
Run from pinned owner checkout. route isolates the type migration;
spend additionally consumes the richer route on all three production lanes.
Legacy singleton routes remain explicit controls.
"""
import json, pathlib, runpy, sys
mode = sys.argv[1]
assert mode in ("route", "spend")
p = pathlib.Path("L4YAML/Proofs/Production/StreamAccum.lean")
runpy.run_path(str(pathlib.Path(__file__).resolve().parent.parent / "Item583FullExplicitRoute" / "apply.py"))
s = p.read_text()
def rep(a,b,n=1):
    global s
    assert s.count(a)==n, (a[:120],s.count(a),n)
    s=s.replace(a,b)
# The two actual own-key births keep ksF from the producer.
for a,b,n in json.loads("[[\"/-- **The enclosing sequence's own remaining tail**\",\"/-- Retain one lower-frame list before any hypothetical value-line syntax.\\n    The old singleton view is a projection, never the stored route. -/\\ndef FullExplValueLine (sp_start : SurfPos) (nv : Nat) (sp_e : SurfPos) : Prop :=\\n  ∃ ks : List FrameLevel, (∀ fr ∈ ks, fr.width ≤ nv) ∧\\n    ∀ sp_i sp_c : SurfPos, SIndent nv sp_e sp_i → GLit ':' sp_i sp_c →\\n    ∀ sp_w : SurfPos, SBlockIndented nv .blockOut sp_c sp_w →\\n    ResumeFrames (SLYamlStream sp_start) (FrameLevel.map nv :: ks) sp_w\\n\\nlemma FullExplValueLine.ofLegacy {sp_start sp_e : SurfPos} {nv : Nat}\\n    (h : ExplValueLine sp_start nv sp_e) : FullExplValueLine sp_start nv sp_e :=\\n  ⟨[], fun _ hm => absurd hm List.not_mem_nil, h⟩\\n\\nlemma FullExplValueLine.toLegacy {sp_start sp_e : SurfPos} {nv : Nat}\\n    (h : FullExplValueLine sp_start nv sp_e) : ExplValueLine sp_start nv sp_e := by\\n  obtain ⟨ks, _, route⟩ := h\\n  intro sp_i sp_c h_iv h_lit sp_w h_sbi\\n  exact ResumeFrames.one (fun sp_end h_tail =>\\n    ((route sp_i sp_c h_iv h_lit sp_w h_sbi).level_inv sp_end h_tail).close)\\n\\nlemma KeyFrames.legacyValueBottom {sp_start : SurfPos} {nv : Nat}\\n    (sp : SurfPos) (h : ExplValueLine sp_start nv sp) :\\n    KeyFrames (FullExplValueLine sp_start nv) [] sp :=\\n  KeyFrames.bottom sp (FullExplValueLine.ofLegacy h)\\n\\n/-- **The enclosing sequence's own remaining tail**\",1],[\"KeyFrames (ExplValueLine\",\"KeyFrames (FullExplValueLine\",49],[\"KeyFrames.bottom sp_e\",\"KeyFrames.legacyValueBottom sp_e\",3],[\"KeyFrames.bottom sp_mid (fun sp_i\",\"KeyFrames.legacyValueBottom sp_mid (fun sp_i\",2],[\"exact resumeFrameRouteK h_ind contV\",\"exact fun sp_v h_entry => (resumeFrameRouteK h_ind contV sp_v h_entry).toLegacy\",2],[\"Or.inl ⟨nv, fun sp_m h_node sp_e h_tail => (cont sp_m h_node sp_e h_tail).close⟩\",\"Or.inl ⟨nv, fun sp_m h_node sp_e h_tail => (cont sp_m h_node sp_e h_tail).close.toLegacy⟩\",1],[\"(fV sp_m h_ssl_m).close sp_i\",\"(fV sp_m h_ssl_m).close.toLegacy sp_i\",1],[\"(closeFV sp_m h_ssl_m sp_m (SCompactSeqTail.nil n sp_m)).close\",\"(closeFV sp_m h_ssl_m sp_m (SCompactSeqTail.nil n sp_m)).close.toLegacy\",1],[\"sp_m (SCompactSeqTail.nil n sp_m)).close sp_i\",\"sp_m (SCompactSeqTail.nil n sp_m)).close.toLegacy sp_i\",1],[\"KeyFrames.bottom sp_v\\n                        (fun sp_i sp_c h_iv h_colon sp_w h_sbi =>\\n                          ResumeFrames.one (h_route51F sp_w\\n                            (SBlockMapEntry.explicit nv sp_ind sp_scan' sp_v sp_i sp_c sp_w h_lit\\n                              (SBlockIndented.node nv .blockOut sp_scan' sp_v\\n                                (SBlockNode_blockIn_to_blockOut h_node))\\n                              h_iv h_colon h_sbi)))⟩\",\"KeyFrames.bottom sp_v\\n                        ⟨ksF, h_ltF, fun sp_i sp_c h_iv h_colon sp_w h_sbi =>\\n                          h_routeOwnF sp_w\\n                            (SBlockMapEntry.explicit nv sp_ind sp_scan' sp_v sp_i sp_c sp_w h_lit\\n                              (SBlockIndented.node nv .blockOut sp_scan' sp_v\\n                                (SBlockNode_blockIn_to_blockOut h_node))\\n                              h_iv h_colon h_sbi)⟩⟩\",1],[\"KeyFrames.bottom sp_m\\n                        (fun sp_i sp_c h_iv h_colon sp_w h_sbi =>\\n                          ResumeFrames.one (h_route51F sp_w\\n                            (SBlockMapEntry.explicit nv sp_ind sp_scan' sp_m sp_i sp_c sp_w h_lit\\n                              (SBlockIndented.empty nv .blockOut sp_scan' sp_m h_ssl)\\n                              h_iv h_colon h_sbi)))⟩\",\"KeyFrames.bottom sp_m\\n                        ⟨ksF, h_ltF, fun sp_i sp_c h_iv h_colon sp_w h_sbi =>\\n                          h_routeOwnF sp_w\\n                            (SBlockMapEntry.explicit nv sp_ind sp_scan' sp_m sp_i sp_c sp_w h_lit\\n                              (SBlockIndented.empty nv .blockOut sp_scan' sp_m h_ssl)\\n                              h_iv h_colon h_sbi)⟩⟩\",1]]"):
    rep(a,b,n)
if mode == "spend":
    # The actual landing's sp_mid is fixed BEFORE the hypothetical future value.
    # The other three callers retain their original singleton proofs as controls.
    a=s.index("lemma colon_open_map_explicit ")
    b=s.index("/-- **A compact ",a)
    t=s[a:b]
    old="""    (hvp : ∀ sp_m sp_i sp_c : SurfPos,
      SSLComments sp_scan sp_m → SIndent nv sp_m sp_i → GLit ':' sp_i sp_c →"""
    new="""    (hvp : ∀ sp_i sp_c : SurfPos,
      SIndent nv sp_mid sp_i → GLit ':' sp_i sp_c →"""
    assert t.count(old)==1
    t=t.replace(old,new)
    old="hvp sp_mid sp_ind sp_scan' h_ssl h_ind h_lit"
    assert t.count(old)==3
    t=t.replace(old,"hvp sp_ind sp_scan' h_ind h_lit")
    s=s[:a]+t+s[b:]
    # Each local h_explicitFull is built from the exact existing opener call
    # and keeps its measured scanner premises unchanged. Its legacy wrapper
    # supplies the original singleton continuation at this actual landing.
    lanes=[
      ("accum_block_on_closeThenBlock","hvp","h_mapFV",
       "obtain ⟨_, _, closeFV⟩ := hall k hm",
       "(closeFV sp_mid h_ssl).close",
       "hvp sp_mid sp_i sp_c h_ssl h_iv h_lit sp_v h_sbi"),
      ("accum_block_on_pendingBlockContent","kslot","h_closeFV_old",
       "obtain ⟨_, _, _, closeFV⟩ := hall k hm",
       "(closeFV sp_mid h_ssl sp_mid (SCompactSeqTail.nil n sp_mid)).close",
       "kslot sp_mid h_ssl sp_mid (SCompactSeqTail.nil n sp_mid) sp_i sp_c h_iv h_lit sp_v h_sbi"),
      ("accum_block_on_pendingBlock","kslot","h_closeFV_old",
       "obtain ⟨_, _, _, closeFV⟩ := hall k hm",
       "(closeFV sp_mid (SBlockIndented.empty n .blockIn sp_scan sp_mid h_ssl) sp_mid (SCompactSeqTail.nil n sp_mid)).close",
       "kslot sp_mid (SBlockIndented.empty n .blockIn sp_scan sp_mid h_ssl) sp_mid (SCompactSeqTail.nil n sp_mid) sp_i sp_c h_iv h_lit sp_v h_sbi")]
    for name,arg,carrier,unpack,spend,legacy in lanes:
        # isolate the exact declaration; do not accidentally edit similarly named twins
        import re
        i=s.index("lemma "+name+(" {" if name!="accum_block_on_pendingBlock" else "\n"))
        m=re.search(r"(?m)^lemma ",s[i+6:])
        assert m
        j=i+6+m.start()
        t=s[i:j]
        match=re.search(r"(?m)^( +)have h_explicit := fun \("+arg+r" :",t)
        assert match
        indent=match.group(1)
        begin=match.start()
        call=t.index("colon_open_map_explicit ",begin)
        # The current wrapper ends before the next same-indented comment or have.
        endmatch=re.search(r"(?m)^"+indent+r"(?:--|have |by_cases )",t[call:])
        assert endmatch
        end=call+endmatch.start()
        block=t[begin:end]
        signature=block[:block.index("colon_open_map_explicit ")]
        # signature ends in whitespace before the colon call
        signature=signature.rstrip()+"\n"
        calltext=block[block.index("colon_open_map_explicit "):].rstrip()
        # Replace the preceding singleton choice and adapt the legacy argument.
        assert calltext.count("[] (by simp) (Or.inr trivial)")==1
        calltext=calltext.replace("[] (by simp) (Or.inr trivial)","ksF h_ltF h_covF")
        if arg=="hvp":
            assert calltext.count("h_covF hvp h_ssl")==1
            calltext=calltext.replace("h_covF hvp h_ssl","h_covF full h_ssl")
        else:
            a=calltext.index("(fun sp_m sp_i sp_c h_ssl_m")
            b=calltext.index("h_ssl hcol_mid h_ind",a)
            calltext=calltext[:a]+"full\n"+indent+"    "+calltext[b:]
        fullheader=indent+"""have h_explicitFull := fun (ksF : List FrameLevel)
"""+indent+"""    (h_ltF : ∀ fr ∈ ksF, fr.width ≤ k)
"""+indent+"""    (h_covF : (∃ lo : Nat, IndentStackCover.Floor lo k (FrameLevel.map k :: ksF) ∧
"""+indent+"""      IndentStackCover.Covered lo (FrameLevel.map k :: ksF) s') ∨ True)
"""+indent+"""    (full : ∀ sp_i sp_c : SurfPos, SIndent k sp_mid sp_i → GLit ':' sp_i sp_c →
"""+indent+"""      ∀ sp_v : SurfPos, SBlockIndented k .blockOut sp_c sp_v →
"""+indent+"""      ResumeFrames (SLYamlStream sp_start) (FrameLevel.map k :: ksF) sp_v) =>
"""
        newblock=fullheader+indent+"  "+calltext+"\n"+signature+indent+"  h_explicitFull [] (by simp) (Or.inr trivial)\n"+indent+"    (fun sp_i sp_c h_iv h_lit sp_v h_sbi => "+legacy+")\n"
        t=t[:begin]+newblock+t[end:]
        # Spend only a real held route, never an assumed frame membership.
        # Coverage is independently decided on the actual post-dispatch state;
        # its failure is retained as a decline, not disguised as a proof.
        x=t.index(indent+"by_cases h_src :",begin)
        # Determine end of the colon alternative by the next sibling bullet.
        suffix=t[x:]
        match_end=re.search(r"(?m)^"+indent[:-2]+r"· ",suffix)
        # The final pendingBlock branch can reach end of declaration directly.
        y=x+match_end.start() if match_end else len(t.rstrip("\n"))
        # Only reindent the old colon proof, not trailing documentation.
        old=t[x:y].rstrip("\n")
        fullbranch=indent+"have h_full : FullExplValueLine sp_start k sp_mid ∨ True := by\n"+indent+"  rcases "+carrier+" with hall | _\n"+indent+"  · by_cases hm : k ∈ RegisterWitness.markedCols sc\n"+indent+"    · "+unpack+"\n"+indent+"      exact Or.inl "+spend+"\n"+indent+"    · exact Or.inr trivial\n"+indent+"  · exact Or.inr trivial\n"+indent+"rcases h_full with full | _\n"+indent+"· obtain ⟨ksF, h_ltF, route⟩ := full\n"+indent+"  exact h_explicitFull ksF h_ltF\n"+indent+"    ((Classical.em (∃ lo : Nat, IndentStackCover.Floor lo k (FrameLevel.map k :: ksF) ∧\n"+indent+"      IndentStackCover.Covered lo (FrameLevel.map k :: ksF) s')).imp id (fun _ => trivial)) route\n"+indent+"· "+old[len(indent):].split("\n")[0]+"\n"+"\n".join("  "+line for line in old.split("\n")[1:])+"\n"
        t=t[:x]+fullbranch+t[y:]
        s=s[:i]+t+s[j:]
p.write_text(s)
print("exact migration anchors:", 11, "mode:", mode)
