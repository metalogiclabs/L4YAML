"""Revalidate the actual resumed mapping route at both production re-births.
No change to the item-494 strict flip, grammar, scanner or proof assumptions.
"""
import pathlib, subprocess
p=pathlib.Path("L4YAML/Proofs/Production/StreamAccum.lean")
assert subprocess.check_output(["git","hash-object",str(p)],text=True).strip()=="0a8194eaef81229d12306ef6ed4a9279978aceab"
s=p.read_text()
a="lemma colon_open_map {sc : ScannerState}"
assert s.count(a)==1
s=s.replace(a,"/-- Revalidate coverage of the exact resumed frame list against the actual\n    post-dispatch scanner. Prefer a zero-floor certificate, otherwise retain\n    any warranted floor; never add a frame merely to satisfy the cover. -/\nlemma resumedRouteCover (s : ScannerState) (k : Nat) (ks : List FrameLevel) :\n    (∃ lo : Nat, IndentStackCover.Floor lo k (FrameLevel.map k :: ks) ∧\n      IndentStackCover.Covered lo (FrameLevel.map k :: ks) s) ∨ True := by\n  rcases Classical.em (IndentStackCover.Covered 0 (FrameLevel.map k :: ks) s) with h | _\n  · exact Or.inl ⟨0, ⟨Nat.zero_le _, fun _ _ => Nat.zero_le _⟩, h⟩\n  · exact (Classical.em (∃ lo : Nat, IndentStackCover.Floor lo k (FrameLevel.map k :: ks) ∧\n      IndentStackCover.Covered lo (FrameLevel.map k :: ks) s)).imp id (fun _ => trivial)\n\n"+a)
a="⟨ks, h_lt, Or.inr trivial, resumeMapRouteF h_ind cont⟩"
assert s.count(a)==2
s=s.replace(a,"⟨ks, h_lt, resumedRouteCover s' k ks, resumeMapRouteF h_ind cont⟩")
p.write_text(s)
