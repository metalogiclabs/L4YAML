import L4YAML.Proofs.Production.StreamAccum

/-! Coverage of an open key is coverage of both sides of its value-line bottom.
The lower list must be chosen before any future upper tail or value syntax.
These lemmas are conditional on the actual coupled witness, not a claim that
all PendingNode producers supply it. -/
set_option autoImplicit false
namespace L4YAML.Proofs.StreamAccum.Item583ComposedKeyCover
open L4YAML L4YAML.Scanner L4YAML.Surface
open L4YAML.Proofs.StreamAccum
open L4YAML.Proofs.IndentStackCover (FrameLevel)

/-- The key line has not yet been paid. Retain its original lower frames. -/
def FixedLine (sp_start : SurfPos) (nv : Nat) (lower : List FrameLevel)
    (sp_e : SurfPos) : Prop :=
  ∀ sp_i sp_c : SurfPos, SIndent nv sp_e sp_i → GLit ':' sp_i sp_c →
    ∀ sp_v : SurfPos, SBlockIndented nv .blockOut sp_c sp_v →
      ResumeFrames (SLYamlStream sp_start) (FrameLevel.map nv :: lower) sp_v

/-- ONE witness for the actual grammatical stack and scanner coverage.
The upper and lower bounds express the location of the open key, not
membership manufactured from the scanner. -/
def Joint (s : ScannerState) (sp_start : SurfPos) (nv : Nat)
    (sp : SurfPos) : Prop :=
  ∃ upper lower : List FrameLevel,
    (∀ fr ∈ upper, nv ≤ fr.width) ∧
    (∀ fr ∈ lower, fr.width ≤ nv) ∧
    IndentStackCover.Covered 0 (upper ++ FrameLevel.map nv :: lower) s ∧
    KeyFrames (FixedLine sp_start nv lower) upper sp

/-- Above the open key the demanded mapping is in the upper stack. -/
theorem above_mem {upper lower : List FrameLevel} {nv k : Nat}
    (hlo : ∀ fr ∈ lower, fr.width ≤ nv) (hk : nv < k)
    (hm : FrameLevel.map k ∈ upper ++ FrameLevel.map nv :: lower) :
    FrameLevel.map k ∈ upper := by
  rcases List.mem_append.mp hm with hu | hb
  · exact hu
  · rcases List.mem_cons.mp hb with he | hl
    · exact (Nat.ne_of_gt hk (FrameLevel.map_inj.mp he)).elim
    · have h := hlo _ hl
      simp only [FrameLevel.width_map] at h
      omega

/-- Below the open key the demanded mapping is in its lower continuation. -/
theorem below_mem {upper lower : List FrameLevel} {nv k : Nat}
    (hup : ∀ fr ∈ upper, nv ≤ fr.width) (hk : k < nv)
    (hm : FrameLevel.map k ∈ upper ++ FrameLevel.map nv :: lower) :
    FrameLevel.map k ∈ lower := by
  rcases List.mem_append.mp hm with hu | hb
  · have h := hup _ hu
    simp only [FrameLevel.width_map] at h
    omega
  · rcases List.mem_cons.mp hb with he | hl
    · exact (Nat.ne_of_lt hk (FrameLevel.map_inj.mp he)).elim
    · exact hl

/-- The exact pop of the upper stack preserves every surviving covered
mapping in the combined witness. No need to re-choose the lower list. -/
theorem cover_after_upper_pop {s : ScannerState}
    {upper upper' lower : List FrameLevel} {k nv : Nat}
    (hmono : IndentStackMono.Mono s)
    (htop : s.currentIndent ≤ (k : Int))
    (hw : ResumeWidths upper upper' k)
    (hc : IndentStackCover.Covered 0 (upper ++ FrameLevel.map nv :: lower) s) :
    IndentStackCover.Covered 0
      ((FrameLevel.map k :: upper') ++ FrameLevel.map nv :: lower) s := by
  apply IndentStackCover.Covered.pop_to hmono htop _ hc
  intro fr hf hlt
  rcases List.mem_append.mp hf with hu | hl
  · exact List.mem_append_left _ (hw.keep fr hu hlt)
  · exact List.mem_append_right _ hl

/-- A mapped landing above the key spends the real KeyFrames route and
retains the bottom's original list and the new state's full coverage. -/
theorem resume_above {sc s_prep : ScannerState} {c : Char}
    {sp_start sp : SurfPos} {nv k : Nat}
    (h : Joint sc sp_start nv sp)
    (hpre : scanNextToken_preprocess sc = .ok (some (s_prep, c)))
    (hmono : IndentStackMono.Mono sc)
    (htop : s_prep.currentIndent ≤ (k : Int))
    (hk : nv < k)
    (e : IndentEntry) (he : e ∈ s_prep.indents)
    (hmap : e.isSequence = false) (hcol : e.column = (k : Int)) :
    ∃ upper' lower : List FrameLevel,
      IndentStackCover.Covered 0
        ((FrameLevel.map k :: upper') ++ FrameLevel.map nv :: lower) s_prep ∧
      ∀ sp_end, SCompactMapTail k sp sp_end →
        KeyFrames (FixedLine sp_start nv lower) upper' sp_end := by
  obtain ⟨upper, lower, _, hlo, hc, hr⟩ := h
  have hc' := IndentStackCover.preprocess_cover hpre hc
  have hm := hc' e he hmap (by rw [hcol]; omega)
  rw [hcol, Int.toNat_natCast] at hm
  obtain ⟨upper', hw, route⟩ := hr.resumeAtMap (above_mem hlo hk hm)
  exact ⟨upper', lower, cover_after_upper_pop
    (IndentStackMono.preprocess_mono hpre hmono) htop hw hc', route⟩

/-- At the actual value line, upper levels close and the fixed lower route
survives every admissible value completion. This is NOT a lower landing
before the still-open key has been completed. -/
theorem complete_key {sc : ScannerState} {sp_start sp : SurfPos} {nv : Nat}
    (h : Joint sc sp_start nv sp) :
    ∃ lower : List FrameLevel, (∀ fr ∈ lower, fr.width ≤ nv) ∧
      FixedLine sp_start nv lower sp := by
  obtain ⟨_, lower, _, hlo, _, hr⟩ := h
  exact ⟨lower, hlo, hr.close⟩

/-- A mapped width below the key cannot be supplied by the upper frames.
After the key/value completes, the SAME chosen lower route can resume it. -/
theorem resume_below_after_value {sc : ScannerState}
    {sp_start sp : SurfPos} {nv k : Nat}
    (h : Joint sc sp_start nv sp) (hk : k < nv)
    (e : IndentEntry) (he : e ∈ sc.indents)
    (hmap : e.isSequence = false) (hcol : e.column = (k : Int)) :
    ∃ lower : List FrameLevel, FrameLevel.map k ∈ lower ∧
      ∀ sp_i sp_c : SurfPos, SIndent nv sp sp_i → GLit ':' sp_i sp_c →
      ∀ sp_v : SurfPos, SBlockIndented nv .blockOut sp_c sp_v →
        ∃ ks', ResumeWidths (FrameLevel.map nv :: lower) ks' k ∧
          ∀ sp_end, SCompactMapTail k sp_v sp_end →
            ResumeFrames (SLYamlStream sp_start) ks' sp_end := by
  obtain ⟨upper, lower, hup, _, hc, hr⟩ := h
  have hm := hc e he hmap (by rw [hcol]; omega)
  rw [hcol, Int.toNat_natCast] at hm
  have hl := below_mem hup hk hm
  exact ⟨lower, hl, fun sp_i sp_c hi hlit sp_v hv =>
    (hr.close sp_i sp_c hi hlit sp_v hv).resumeAt (List.mem_cons_of_mem _ hl)⟩

#print axioms above_mem
#print axioms below_mem
#print axioms cover_after_upper_pop
#print axioms resume_above
#print axioms complete_key
#print axioms resume_below_after_value
end L4YAML.Proofs.StreamAccum.Item583ComposedKeyCover
