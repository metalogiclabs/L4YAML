"""Production interface probe on exact Item 583 owner. No new admission/grammar assumptions.
The question producer can name the original route; the explicit value opener
can retain its entire supplied stack. Legacy callers stay singleton until
their value-line carrier is migrated. Ordinary/strict checks price that boundary.
"""
import pathlib, subprocess
p=pathlib.Path("L4YAML/Proofs/Production/StreamAccum.lean")
assert subprocess.check_output(["git","hash-object",str(p)],text=True).strip()=="0a8194eaef81229d12306ef6ed4a9279978aceab"
s=p.read_text()
def rep(s,a,b,n=1):
    assert s.count(a)==n, (a[:100],s.count(a),n)
    return s.replace(a,b)
i=s.index("lemma colon_open_map_explicit ")
j=s.index("/-- **A compact ",i)
t=s[i:j]
t=rep(t,"    (h_stream_mid : SLYamlStream sp_start sp_mid)\n    (hvp :", """    (h_stream_mid : SLYamlStream sp_start sp_mid)
    (ksF : List FrameLevel)
    (h_ltF : ∀ fr ∈ ksF, fr.width ≤ nv)
    (h_covF : (∃ lo : Nat, IndentStackCover.Floor lo nv (FrameLevel.map nv :: ksF) ∧
      IndentStackCover.Covered lo (FrameLevel.map nv :: ksF) s') ∨ True)
    (hvp :""")
t=rep(t,"ResumeFrames (SLYamlStream sp_start) [FrameLevel.map nv] sp_v)","ResumeFrames (SLYamlStream sp_start) (FrameLevel.map nv :: ksF) sp_v)")
t=rep(t,"(Or.inl ⟨[], fun _ h => absurd h List.not_mem_nil, Or.inr trivial,\n               fun sp_m h_node => hvp","(Or.inl ⟨ksF, h_ltF, h_covF,\n               fun sp_m h_node => hvp")
t=rep(t,"(Or.inl ⟨[FrameLevel.map nv], Or.inr trivial,\n               fun sp_m h_ssl' => hvp","(Or.inl ⟨FrameLevel.map nv :: ksF, h_covF,\n               fun sp_m h_ssl' => hvp")
s=s[:i]+t+s[j:]
s=rep(s,"sp_scan' h_stream_new hvp h_ssl hcol_mid h_ind hcorr_prep hcorr_result","sp_scan' h_stream_new [] (by simp) (Or.inr trivial) hvp h_ssl hcol_mid h_ind hcorr_prep hcorr_result")
s=rep(s,"colon_open_map_explicit sp_start sp_gram sp_mid _ k s_prep s'\n              sp_scan' (h_close_pending h_nd_land h_ui_land _ h_ssl)\n              (fun","colon_open_map_explicit sp_start sp_gram sp_mid _ k s_prep s'\n              sp_scan' (h_close_pending h_nd_land h_ui_land _ h_ssl) [] (by simp) (Or.inr trivial)\n              (fun")
s=rep(s,"colon_open_map_explicit sp_start sp_scan sp_mid _ k s_prep s'\n            sp_scan' (h_close_pending h_nd_land h_ui_land _ h_ssl)\n            (fun","colon_open_map_explicit sp_start sp_scan sp_mid _ k s_prep s'\n            sp_scan' (h_close_pending h_nd_land h_ui_land _ h_ssl) [] (by simp) (Or.inr trivial)\n            (fun")
a="""  have h_route51F : ∀ sp_k, SBlockMapEntry k sp_ind sp_k →
      ∀ sp_e, SCompactMapTail k sp_k sp_e → SLYamlStream sp_start sp_e :=
    fun sp_k h_entry sp_e h_tail => (h_routeF sp_k h_entry sp_e h_tail).close"""
b="""  -- The real source already supplies the full route, before it is projected
  -- onto the legacy stream-bottomed value-line carrier.
  have h_routeOwnF : ∀ sp_k, SBlockMapEntry k sp_ind sp_k →
      ResumeFrames (SLYamlStream sp_start) (FrameLevel.map k :: ksF) sp_k :=
    fun sp_k h_entry => ResumeFrames.level k ksF sp_k h_ltF (h_routeF sp_k h_entry)
  have h_route51F : ∀ sp_k, SBlockMapEntry k sp_ind sp_k →
      ∀ sp_e, SCompactMapTail k sp_k sp_e → SLYamlStream sp_start sp_e :=
    fun sp_k h_entry sp_e h_tail => ((h_routeOwnF sp_k h_entry).level_inv sp_e h_tail).close"""
s=rep(s,a,b)
p.write_text(s)
