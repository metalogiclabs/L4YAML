from pathlib import Path
import hashlib
p=Path('L4YAML/Proofs/Production/StreamAccum.lean')
s=p.read_text()
assert hashlib.sha256(s.encode()).hexdigest()=='0bf0abc33170f219a90979d142a8eff9cce8f5c7cb7d4ea7d65b0e0b56cb95f2'
needle='          have packetExists := R2PacketRouteGeneric.packets provedRoute h_sound block x oldMark\n'
assert s.count(needle)==2
parts=s.split(needle)
domains=[('SSLComments sp_gram m','h_ssl'),('SBlockIndented n .blockIn sp_scan m','(SBlockIndented.empty n .blockIn sp_scan sp_mid h_ssl)')]
out=parts[0]
for i,chunk in enumerate(parts[1:]):
    domain,item=domains[i]
    end=chunk.index('first | contradiction | assumption')+len('first | contradiction | assumption')
    fallback=needle+chunk[:end]
    pre=f'''          by_cases carried : ∃ ks : List FrameLevel, FrameLevel.map k ∈ ks ∧
              (∀ m, {domain} → ∀ e, SCompactSeqTail n m e → KeyFrames (ExplValueLine sp_start x) ks e)
          · obtain ⟨ks,member,finish⟩ := carried
            obtain ⟨_,_,resume⟩ := (finish sp_mid {item} sp_mid (SCompactSeqTail.nil n sp_mid)).resumeAtMap member
            exact (resume e complete).close
          · have missingOriginal : ∀ ks : List FrameLevel,
                (∀ m, {domain} → ∀ e, SCompactSeqTail n m e → KeyFrames (ExplValueLine sp_start x) ks e) →
                FrameLevel.map k ∉ ks := fun ks finish member => carried ⟨ks,member,finish⟩
            have noCoveredLanding : ¬ ∃ (ks : List FrameLevel) (lo : Nat),
                (∀ m, {domain} → ∀ e, SCompactSeqTail n m e → KeyFrames (ExplValueLine sp_start x) ks e) ∧
                IndentStackCover.Covered lo ks sc ∧ lo ≤ s_prep.col ∧
                s_prep.currentIndent = (s_prep.col : Int) ∧ s_prep.col = k := by
              rintro ⟨ks,lo,finish,cover,low,sibling,col⟩
              exact missingOriginal ks finish (landing_frame_of_cover h_dispatch (noflow_disp_of_noflow h_noflow)
                ((IndentStackCover.preprocess_cover h_preprocess cover).of_indents_eq (by split <;> rfl))
                (by split <;> exact col) (by split <;> exact low)
                (by split <;> exact sibling) (Or.inl rfl))
'''
    out+=pre+'\n'.join('  '+line if line else line for line in fallback.split('\n'))+chunk[end:]
assert hashlib.sha256(out.encode()).hexdigest()=='de27095794155edfaf411809b69bfd81be01f36157b30000e2c7dcff5ccb7c08'
p.write_text(out)
